"""Optional heuristic search for the automata. No generated numbers are trusted by Lean.

Run from the repository root with python search/design.py. The search compares
its output against the supplied machine and does not write any project file.
The deterministic seed does not remove platform-specific floating-point effects.
"""
from ast import literal_eval
import os
import re
import time

os.environ['OPENBLAS_NUM_THREADS'] = '1'
os.environ['MKL_NUM_THREADS'] = '1'

import numpy as np
from scipy.sparse import csr_matrix
from reconstruct import machine, ROOT


def automaton(h):
    """Uncompressed window of outstanding child slots (bit one) and red roots (zero)."""
    w = np.arange(1 << h)[:, None]
    degree = np.arange(h + 1)[None, :]
    blue = ((((w & (w - 1)) >> 1) + 1) << degree) - 1
    red = (w >> degree) << 1
    mask = (1 << h) - 1
    return blue & mask, np.where(w % (1 << degree) == 0, red & mask, 1 << h)


def unary(length, h):
    """Initial reverse word automaton using a prefix of the unary degree codes."""
    n = 1 << length
    return np.array([((((np.arange(n) << 1) + 1) << d) - 1) & (n - 1) for d in range(h + 1)])


def trans(step, prefix, x):
    """Build a sparse one-colour operator with geometric weights and a tail bucket."""
    h, N = prefix.shape
    S = len(step)
    rows = np.arange(S)[:, None, None] * N + prefix
    cols = step[:, :, None] * N + np.arange(N)
    wt = x ** (np.arange(h) - 1.0)
    wt[-1] /= 1 - x
    vals = np.broadcast_to(wt[None, :, None], (S, h, N))
    good = cols < S * N
    return csr_matrix((vals[good], (rows[good], cols[good])), shape=(S * N, S * N))


def pf(words, stacks, x=0.65, y=0.66, n=100, eps=1e-07, start=None):
    """Power iterations on a nonlinear operator and its adjoint linearization."""
    b, r = stacks
    u, v = words
    S = len(b)
    N, M = (u.shape[1], v.shape[1])
    B = trans(b, u, x)
    R = trans(r, v, y)

    def blue(A, T=B):
        return T.dot(A.reshape(-1, M)).reshape(S, N, M)

    def red(A, T=R):
        return T.dot(A.transpose(0, 2, 1).reshape(-1, N)).reshape(S, M, N).transpose(0, 2, 1)
    P = np.ones((S, N, M)) if start is None else start[0]
    for i in range(n):
        p = blue(P)
        q = red(P)
        np.sqrt(p, out=p)
        np.sqrt(q, out=q)
        Z = (p + q) ** 2
        if (i + 1) % 10 == 0 or i == n - 1:
            a = Z / (P + 1e-260)
            val = (a.min() + a.max()) * 0.5
            if a.max() - a.min() < eps:
                break
        P = Z / Z.max()
    w = (p + q) / (p + 1e-150)
    z = (p + q) / (q + 1e-150)
    Bt = B.T.tocsr()
    Rt = R.T.tocsr()
    Q = np.ones_like(P) if start is None else start[1]
    for i in range(n):
        V = blue(Q * w, Bt) + red(Q * z, Rt)
        if (i + 1) % 10 == 0 or i == n - 1:
            err = abs(V - val * Q).sum() / V.sum()
            if err < eps:
                break
        Q = V / V.max()
    Q = Q / np.sum(Q * P)
    return (val, P, Q, Q * w, Q * z)


def costs(T, P, D, x):
    """Estimate the marginal cost of routing a word transition to each state."""
    h = T.shape[1] - 1
    S, N, M = P.shape
    P0 = np.zeros((S + 1, N, M))
    P0[:S] = P
    V = np.ascontiguousarray(D.transpose(1, 0, 2)).reshape(N, -1)
    C = np.empty((h + 1, N, N))
    for d in range(h + 1):
        t = x ** (d - 1) if d < h else x ** (d - 1) / (1 - x)
        C[d] = P0[T[:, d]].transpose(1, 0, 2).reshape(N, -1) @ V.T * t
    return C


def permute(C, pref, ratio, rng):
    """Move a random subset of the transitions estimated to improve the objective."""
    cur = np.take_along_axis(C, pref[:, :, None], 2)[:, :, 0]
    mn = C.min(2)
    gain = cur - mn
    mask = (gain > 1e-14) & (rng.random(gain.shape) < ratio)
    out = np.where(mask, C.argmin(2), pref)
    return (out, gain.sum(), mask.sum())


def trim(T):
    """Drop word states without predecessors until the state set stabilizes."""
    n = T.shape[1]
    used = np.ones(n, dtype=bool)
    while True:
        present = np.bincount(T[:, used].ravel(), minlength=n) > 0
        if (present == used).all():
            break
        used = present
    return (np.cumsum(used) - 1)[T[:, used]]


def rel(states, h):
    """Count the visible slots in each prefix."""
    R = np.arange(h, dtype=np.int64)
    return np.cumsum(states[:, None] >> R & 1, axis=1, dtype=np.int16)


def system(states, h):
    """Collect exact successor masks of the retained states."""
    exact = [t[states] for t in automaton(h)]
    return exact


def replacement(states, h, score):
    """Find a cheap weaker state by moving a one right or deleting the last one."""
    S = len(states)
    best = np.full(1 << h, S, dtype=int)
    score = np.append(score, np.inf)
    for i, ss in enumerate(states):
        best[ss] = i
    allm = np.arange(1, 1 << h)
    rank = rel(allm, h).sum(1)
    for val in range(1, h * (h + 1) // 2 + 1):
        x = allm[rank == val]
        y = x & ~(x >> 1)
        dest = (x[:, None] + ((1 << np.arange(h)) & y[:, None])) % (1 << h)
        cand = score[best[dest]]
        ids = best[dest[np.arange(len(x)), cand.argmin(1)]]
        best[x] = np.where(score[ids] < score[best[x]], ids, best[x])
    return np.append(best, S)


def replacetwo(states, h, score):
    """Keep both a best state and a strict relaxation for sensitivity estimates."""
    S = len(states)
    best = np.full(1 << h, S, dtype=int)
    score = np.append(score, np.inf)
    best[states] = np.arange(S)
    allm = np.arange(1, 1 << h)
    rank = rel(allm, h).sum(1)
    second = np.full(1 << h, S, dtype=int)
    for val in range(1, h * (h + 1) // 2 + 1):
        x = allm[rank == val]
        y = x & ~(x >> 1)
        dest = (x[:, None] + ((1 << np.arange(h)) & y[:, None])) % (1 << h)
        cand = score[best[dest]]
        cand[dest == x[:, None]] = np.inf
        ids = best[dest[np.arange(len(x)), cand.argmin(1)]]
        second[x] = ids
        best[x] = np.where(score[ids] < score[best[x]], ids, best[x])
    return (np.append(best, S), second[states])


def pad(uv, h):
    """Extend a capped degree alphabet by reusing the last transition."""
    return tuple((np.pad(t[:h + 1], ((0, max(0, h + 1 - len(t))), (0, 0)), mode='edge') for t in uv))


def prune(h=11, L=2, sizes=(1024, 512, 256, 128, 64, 32), verbose=False):
    """Prune stack states, then optimize their outgoing transitions."""
    uv = tuple((unary(L, h) for _ in range(2)))
    states = np.arange(1 << h)
    stacks = automaton(h)
    result = {}
    for size in sizes:
        while len(states) > size:
            lam, P, Q, A, B = pf(uv, stacks, 2 / 3, 2 / 3, n=150, eps=1e-07)
            score = P.sum((1, 2))
            _, second = replacetwo(states, h, score)
            cost = np.maximum(((P[second % len(states)] - P) * Q).sum((1, 2)), 0)
            cost[0] = np.inf
            keep = max(size, int(len(states) * 0.8))
            which = np.sort(np.argsort(-cost)[:keep])
            states = states[which]
            nxt = replacement(states, h, score[which])
            stacks = tuple((nxt[T] for T in system(states, h)))
            if verbose:
                print(size, len(states), lam, time.process_time(), flush=True)
        for i in range(12):
            lam, P, Q, A, B = pf(uv, stacks, 2 / 3, 2 / 3, n=170, eps=1e-07)
            nxt = replacement(states, h, P.sum((1, 2)))
            upd = tuple((nxt[T] for T in system(states, h)))
            if all(((t == u).all() for t, u in zip(upd, stacks))):
                break
            stacks = upd
        result[size] = (states.copy(), stacks)
    return result


def split(T, P, D, x, U, maxN, ratio=0.3):
    """Propose new word states by clustering incoming distributions."""
    h = T.shape[1] - 1
    S, N, M = P.shape
    P0 = np.zeros((S + 1, N, M))
    P0[:S] = P
    W = x ** (np.arange(h + 1) - 1.0)
    W[-1] /= 1 - x
    trials = []
    for i in range(N):
        d, k = np.where(U == i)
        if len(d) < 2:
            continue
        A = P0[T[:, d].T, k[:, None]] * D[None, :, i, :] * W[d, None, None]
        A = A.reshape(len(d), -1)
        mass = A.sum(1) + 1e-160
        Y = np.sqrt(A / mass[:, None])

        def center(m):
            return mass[m] @ Y[m] / (1e-160 + mass[m].sum())
        C = center(np.arange(len(d)))
        mask = (mass * ((Y - C) ** 2).sum(1)).argmax() == np.arange(len(d))
        for _ in range(12):
            c0 = center(~mask)
            c1 = center(mask)
            B = Y @ (c1 - c0) > 0.5 * (c1 @ c1 - c0 @ c0)
            if (mask == B).all() or B.all() or (not B.any()):
                break
            mask = B
        val = mass[mask].sum() * mass[~mask].sum() / mass.sum() * np.sum((c1 - c0) ** 2)
        trials.append((val, i, d[mask], k[mask]))
    u = U.copy()
    kmax = min(maxN - N, int(N * ratio) + 1)
    if kmax <= 0:
        return u
    idx = []
    for val, i, d, k in sorted(trials, reverse=True)[:kmax]:
        u[d, k] = N + len(idx)
        idx.append(i)
    return np.concatenate([u, u[:, idx]], axis=1)


def optimize_words(uv, stacks, maxN, maxM=None, x=2 / 3, y=2 / 3, iters=50, n=55, verbose=True, ratio=0.2, frac=0.4, seed=51):
    """Alternate splits and stochastic reassignment of reverse transitions."""
    if maxM is None:
        maxM = maxN
    rng = np.random.default_rng(seed)
    start = None
    best = None
    for it in range(iters + 1):
        val, P, Q, A, B = pf(uv, stacks, x, y, n=n, start=start)
        start = (P, Q)
        val = np.sum(Q * (np.sqrt(trans(stacks[0], uv[0], x).dot(P.reshape(-1, P.shape[2])).reshape(P.shape)) + np.sqrt(trans(stacks[1], uv[1], y).dot(P.transpose(0, 2, 1).reshape(-1, P.shape[1])).reshape(P.shape[0], P.shape[2], P.shape[1]).transpose(0, 2, 1))) ** 2)
        if best is None or best[0] > val:
            best = (val, uv)
        if it == iters:
            break
        if it % 3 == 0 and (P.shape[1] < maxN or P.shape[2] < maxM):
            U = split(stacks[0], P, A, x, uv[0], maxN, frac)
            V = split(stacks[1], P.transpose(0, 2, 1), B.transpose(0, 2, 1), y, uv[1], maxM, frac)
        else:
            U, a, i = permute(costs(stacks[0], P, A, x), uv[0], ratio, rng)
            V, b, j = permute(costs(stacks[1], P.transpose(0, 2, 1), B.transpose(0, 2, 1), y), uv[1], ratio, rng)
            if a + b < 1e-11 and P.shape[1] == maxN and (P.shape[2] == maxM):
                break
        if verbose:
            print(it, P.shape, val, flush=True)
        uv = (trim(U), trim(V))
        if P.shape[1] != uv[0].shape[1] or P.shape[2] != uv[1].shape[1]:
            start = None
    return (best[1], best[0])


def design():
    training = prune(11, 2, [1024, 512, 384, 256, 192, 128, 96, 64, 48, 32])
    print('Stack training masks selected.', flush=True)
    states, steps = prune(13, 1, [1024, 768, 512, 384])[384]
    print('Final stack masks selected.', flush=True)
    words = tuple(unary(1, 6) for _ in range(2))
    for size in [4, 6, 8, 10, 12, 16, 20, 24, 32, 40, 48, 64]:
        words, _ = optimize_words(words, automaton(6), size, n=40, iters=15, verbose=False, ratio=.32)
    words, _ = optimize_words(pad(words, 11), training[32][1], 64, n=42, iters=28,
                         verbose=False, ratio=.24)
    for size in [64, 72, 80]:
        words, _ = optimize_words(words, training[48][1], size, n=42, iters=16,
                             verbose=False, ratio=.32, frac=.2)
        print('Reverse word state target', size, flush=True)
    return states, np.array(steps), np.array(pad(words, 13))


if __name__ == '__main__':
    masks, steps, words = design()
    reference_steps, reference_words = machine()
    line = next(line for line in (ROOT/'Automaton.lean').read_text(encoding='utf-8').splitlines()
                if line.startswith('  view :='))
    labels = [literal_eval(x) for x in re.findall(r'\[[^]]*\]', line)]
    reference_masks = [sum(1 << (b+r-1) for b, r in row) for row in labels]
    print('Stack views match', np.array_equal(masks, reference_masks))
    print('Stack transitions match', np.array_equal(steps, reference_steps))
    print('Reverse transitions match', np.array_equal(words, reference_words))
