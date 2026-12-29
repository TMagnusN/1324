"""Reconstruct or verify the packed integer vector for the 1324 upper bound.

Use --verify-only to check the committed tables without floating-point search.
By default, reconstruct a candidate from Automaton.lean and check both vectors
if they differ. The Lean proof runs independently of this script.
"""
from argparse import ArgumentParser
from math import ldexp
from pathlib import Path
import re
import sys

import numpy as np

ROOT = Path(__file__).resolve().parents[1] / "lean" / "StackBound" / "Strong"
H, S, Q = 13, 768, 80
NUM, DEN = 12477359, 1000000
PACK, BITS = 112, 80
SHARD = 8
HEX = re.compile(r"0x[0-9a-fA-F]+")


def machine():
    source = (ROOT / "Automaton.lean").read_text(encoding="utf-8")
    numbers = [int(w, 16) for w in HEX.findall(source)]
    if len(numbers) != 2*S*(H+1)//64 + 2:
        raise ValueError("unexpected table shape")
    steps = np.array([(w >> (16*i)) & 65535
                      for w in numbers[:-2] for i in range(64)], dtype=np.int64)
    words = np.array([[(w >> (8*i)) & 255 for i in range(Q*(H+1))]
                      for w in numbers[-2:]], dtype=np.int64)
    if steps.max() > S or words.max() >= Q:
        raise ValueError("out-of-range automaton transition")
    return steps.reshape(2, S, H+1), words.reshape(2, H+1, Q)


def make_operator(step, push):
    from scipy.sparse import csr_matrix

    row = np.arange(S)[:, None, None]*Q + push
    col = step[:, :, None]*Q + np.arange(Q)
    keep = col < S*Q
    weights = (2/3)**(np.arange(H+1) - 1.)
    weights[-1] /= 1 - 2/3
    vals = np.broadcast_to(weights[None, :, None], col.shape)
    return csr_matrix((vals[keep], (row[keep], col[keep])), shape=(S*Q, S*Q))


def iterate(steps, words, iterations):
    blue, red = [make_operator(t, w) for t, w in zip(steps, words)]
    p = np.ones((S, Q, Q))
    for i in range(1, iterations+1):
        a = blue.dot(p.reshape(-1, Q)).reshape(p.shape)
        b = red.dot(p.transpose(0, 2, 1).reshape(-1, Q)).reshape(p.shape).transpose(0, 2, 1)
        np.sqrt(a, out=a)
        np.sqrt(b, out=b)
        a += b
        a *= a
        a += 1e-16 * a.max()
        if i % 50 == 0 or i == iterations:
            print(f"Iteration {i:3d}  max ratio {np.max(a/p):.12f}", flush=True)
        p = a/a.flat[0]
    scaled = np.array([max(1, round(ldexp(float(u), BITS-1))) for u in (p/p.max()).ravel()],
                      dtype=object)
    return scaled.reshape(p.shape)


def check(steps, words, p):
    """Check the strict integer inequalities using bounded temporary arrays."""
    if p.min() <= 0 or p.max() >= 1 << BITS:
        raise ValueError(f"vector entries must be positive and below 2^{BITS}")

    def multiply(t, w, v):
        a = np.zeros((len(t), Q, Q), dtype=object)
        for d in range(H+1):
            weight = 3 * 2**d * 3**(H-d) * (3 if d == H else 1)
            for k in range(Q):
                a[:, w[d, k], :] += weight*v[t[:, d], k, :]
        return a

    # State S is the rejecting sink. A batch can refer to any state, so only
    # the output rows are sliced. Both colours share the same padded input.
    v = np.concatenate((p, np.zeros_like(p[:1])))
    for start in range(0, S, SHARD):
        batch = slice(start, start + SHARD)
        a = DEN * multiply(steps[0, batch], words[0], v)
        b = DEN * multiply(steps[1, batch], words[1], v.transpose(0, 2, 1)).transpose(0, 2, 1)
        gap = NUM * 2 * 3**H * p[batch] - a - b
        failed = (gap <= 0) | (gap * gap <= 4 * a * b)
        if failed.any():
            s, i, j = np.argwhere(failed)[0]
            raise ValueError(f"strict integer test failed at ({start + s}, {i}, {j})")
    print(f"Checked {p.size:,} integer inequalities for {NUM}/{DEN}.")


def lookup(seq, start):
    if len(seq) == 1:
        return f'0x{seq[0]:x}'
    k = len(seq)//2
    return (f'(if x < {start+k} then ' + lookup(seq[:k], start)
            + ' else ' + lookup(seq[k:], start+k) + ')')


def render(p, shard):
    def pack(row):
        return int.from_bytes(b''.join(n.to_bytes(PACK//8, 'little') for n in row), 'little')

    def table(arr):
        return lookup([pack(row) for row in arr.reshape(-1, Q)], shard * SHARD * Q)

    chunk = p[shard * SHARD:(shard + 1) * SHARD]
    parent = f"public import StackBound.Strong.Values{shard-4:02d}" if shard >= 4 else ""
    return f"""module
{parent}
@[expose] public section
namespace StackBound.Strong

def rows{shard:02d} (x : Nat) : Nat :=
  {table(chunk)}

def cols{shard:02d} (x : Nat) : Nat :=
  {table(chunk.transpose(0, 2, 1))}

end StackBound.Strong
"""


def committed():
    """Read the packed vector without performing a floating-point search."""
    p = np.empty((S, Q, Q), dtype=object)
    mask = (1 << PACK) - 1
    rows_per_file = SHARD * Q
    for shard in range(S // SHARD):
        path = ROOT / f'Values{shard:02d}.lean'
        text = path.read_text(encoding='utf-8')
        literals = HEX.findall(text)
        if len(literals) != 2 * rows_per_file:
            raise ValueError(f'{path.name}: unexpected table shape')
        for n, token in enumerate(literals[:rows_per_file]):
            s, i = divmod(n, Q)
            packed = int(token, 16)
            p[SHARD * shard + s, i] = [(packed >> (PACK * j)) & mask for j in range(Q)]
        # Regenerating the full file also checks the transpose and lookup indices.
        if render(p, shard) != text:
            raise ValueError(f'{path.name}: inconsistent row/column data or layout')
    return p


def main(argv=None):
    ap = ArgumentParser(description=__doc__)
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument('--iterations', type=int, default=320)
    mode.add_argument('--verify-only', action='store_true',
                      help='Read and check the committed Lean tables without power iteration.')
    ap.add_argument('--out', type=Path, help='Write reconstructed tables to an empty directory.')
    args = ap.parse_args(argv)
    if args.verify_only and args.out:
        ap.error('--out cannot be combined with --verify-only')
    steps, words = machine()
    if args.verify_only:
        print("Checking the committed vector.")
        check(steps, words, committed())
        return
    p = iterate(steps, words, args.iterations)
    print("Checking the reconstructed vector.")
    check(steps, words, p)
    if args.out:
        args.out.mkdir(parents=True, exist_ok=True)
        if any(args.out.iterdir()):
            raise ValueError("choose an empty directory for experimental values")
    different = 0
    for shard in range(S // SHARD):
        data = render(p, shard)
        name = f'Values{shard:02d}.lean'
        if data != (ROOT/name).read_text(encoding="utf-8"):
            different += 1
        if args.out:
            (args.out/name).write_bytes(data.encode("utf-8"))
    if different:
        print(f"Reconstruction differs in {different} of {S // SHARD} files.")
        print("Checking the committed vector separately.")
        del p
        check(steps, words, committed())
    else:
        print(f"All {S // SHARD} value files match the supplied Lean sources.")


if __name__ == '__main__':
    try:
        main()
    except (OSError, ValueError) as exc:
        sys.exit(f"Certificate check failed: {exc}")
