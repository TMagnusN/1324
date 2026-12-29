"""Optional numerical discovery tool for the strong upper certificate.

The only input is the finite machine in StackBound/Strong/Automaton.lean.
Reconstruct the integer vector by power iteration, check the candidate with
integer arithmetic, and compare each packed digit with the Lean source. With
--out PATH, write a new Values*.lean set to an empty directory for experiments.
The proof itself is a Lean build and never imports this program.
"""
from argparse import ArgumentParser
from pathlib import Path
from math import ldexp
import re
import numpy as np
from scipy.sparse import csr_matrix

ROOT = Path(__file__).resolve().parents[1] / "lean" / "StackBound" / "Strong"
H, S, Q = 13, 768, 80
NUM, DEN = 12477359, 1000000
PACK, BITS = 112, 80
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
    return steps.reshape(2, S, H+1), words.reshape(2, H+1, Q)


def make_operator(step, push):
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
    def multiply(t, w, v):
        v = np.concatenate((v, np.zeros_like(v[:1])))
        a = np.zeros_like(v[:-1])
        for d in range(H+1):
            weight = 3 * 2**d * 3**(H-d) * (3 if d == H else 1)
            for k in range(Q):
                a[:, w[d, k], :] += weight*v[t[:, d], k, :]
        return a

    a = DEN*multiply(steps[0], words[0], p)
    b = DEN*multiply(steps[1], words[1], p.transpose(0, 2, 1)).transpose(0, 2, 1)
    gap = NUM*2*3**H*p - a - b
    if p.min() <= 0 or p.max() >= 1 << BITS or gap.min() <= 0 or (gap*gap-4*a*b).min() <= 0:
        raise ValueError("candidate fails the strict integer test")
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
        return lookup([pack(row) for row in arr.reshape(-1, Q)], shard*8*Q)

    chunk = p[shard*8:(shard+1)*8]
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


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('--iterations', type=int, default=320)
    ap.add_argument('--out', type=Path)
    args = ap.parse_args()
    steps, words = machine()
    p = iterate(steps, words, args.iterations)
    check(steps, words, p)
    if args.out:
        args.out.mkdir(parents=True, exist_ok=True)
        if any(args.out.iterdir()):
            raise ValueError("choose an empty directory for experimental values")
    different = 0
    for shard in range(S//8):
        data = render(p, shard)
        name = f'Values{shard:02d}.lean'
        if data != (ROOT/name).read_text(encoding="utf-8"):
            different += 1
        if args.out:
            (args.out/name).write_bytes(data.encode("utf-8"))
    if different:
        print(f"{different} tables differ. Floating-point search can vary across platforms.")
    else:
        print(f"All {S//8} value files match the supplied Lean sources.")


if __name__ == '__main__':
    main()
