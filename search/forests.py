"""Recreate the small-forest integer data for the lower-bound certificate.

Optional, standard library only. The authoritative checks are the Lean modules
in Av1324C30aLB. Interval endpoints use the same scale as IntervalCore.lean.
"""
import argparse
from fractions import Fraction as F
from functools import lru_cache
from math import ceil, floor
from pathlib import Path
import re
from typing import NamedTuple

def read_inputs(root):
    """Use the parameters in the Lean files and no precomputed witness values."""
    def get(file, pattern):
        text = (root / (file + ".lean")).read_text(encoding="utf8")
        match = re.search(pattern, text)
        if not match:
            raise ValueError(f"missing parameter in {file}.lean")
        return tuple(int(v) for v in match.groups())

    def rational(name):
        return F(*get("Parameters", rf"def {name} .*?\(\((\d+) : ℝ\) / (\d+)\)"))

    scale, = get("IntervalCore", r"def S_INT : Int := (\d+)")
    critical = get("CertSmallDualData", r"def qRhoIvData : Iv := \((\d+), (\d+)\)")
    limit, = get("CertSmallCheck", r"F\.size ≤ (\d+) → ∀ k")
    return scale, critical, limit, rational("qVal"), rational("vVal")


def ceil_div(a, b):
    return -((-a) // b)


class Iv(NamedTuple):
    lo: int
    hi: int

    def __neg__(a):
        return Iv(-a.hi, -a.lo)

    def __add__(a, b):
        return Iv(a.lo + b.lo, a.hi + b.hi)

    def __sub__(a, b):
        return a + (-b)

    def __mul__(a, b):
        values = [x*y for x in a for y in b]
        return Iv(min(values) // SCALE, ceil_div(max(values), SCALE))

    def __truediv__(a, b):
        if b.lo <= 0:
            raise ArithmeticError("interval denominator must be positive")
        return Iv(min(x*SCALE // y for x in a for y in b),
                  max(ceil_div(x*SCALE, y) for x in a for y in b))

    def clamp(self):
        return Iv(max(0, self.lo), max(0, self.hi))


def iv(x):
    return Iv(floor(x*SCALE), ceil(x*SCALE))


def convolution(a, b, degree):
    return [sum((a[j]*b[i-j] for j in range(i+1)), ZERO) for i in range(degree+1)]


def kernel_series(series, r, bseries, degree):
    inner = [series[i] + ((r-ONE)*r)*series[i+1]
             + ((r-ONE)*series[i] if i else ZERO) for i in range(degree+1)]
    return convolution(bseries, inner, degree)


def wl_kernel():
    q, v = Q, V
    r = 1/(1-q)
    br = 1/(1-q*r)
    bser = [iv(br*(q*br)**j) for j in range(N+1)]
    bv, c = iv(1/(1-q*v)), iv((r-1)*v/(v-r))
    rm, rmr = iv(r-1), iv((r-1)*r)

    def apply(node, d):
        value, series = node
        inner = [series[j] + rmr*series[j+1] + (rm*series[j] if j else ZERO)
                 for j in range(d+1)]
        return bv * (value+c*(value-series[0]).clamp()), convolution(bser, inner, d)

    return apply


def dual_kernel():
    q = Iv(*CRITICAL)
    r = ONE / (ONE-q)
    br = ONE / (ONE-q*r)
    bser = [br]
    for _ in range(N):
        bser.append(bser[-1]*(q*br))
    v = iv(F(3, 2))
    b = ONE / (ONE-q*v)
    db = q*(b*b)
    c = ((r-ONE)*v)/(v-r)
    dc = -(((r-ONE)*r)/((v-r)*(v-r)))

    def apply(node, d):
        value, deriv, series = node
        diff = value - series[0]
        u = value + c*diff
        du = deriv + dc*diff + c*deriv
        return b*u, b*du+db*u, kernel_series(series, r, bser, d)

    return apply, r


def initial_series(r):
    t, dom = iv(F(4, 27)), iv(F(27, 16))
    a = [ONE/(r-ONE)]
    for _ in range(N):
        a.append(a[-1]*-a[0])
    b = [t*(r*a[i]+(a[i-1] if i else ZERO)) for i in range(N+1)]
    h = [ZERO] + [-(t*((r*r)*a[i]+(r+r)*a[i-1]+(a[i-2] if i >= 2 else ZERO)))
                  for i in range(1, N+1)]
    p = [u + (t*dom)*w for u, w in zip(h, b)]
    w = [dom/r]
    denom = (t+t)*w[0]-p[0]
    for k in range(1, N+1):
        val = -h[k]
        for i in range(1, k):
            val -= t*(w[i]*w[k-i])
        for i in range(1, k+1):
            val += p[i]*w[k-i]
        w.append(val/denom)
    w[0] -= ONE
    return w


def mul_wl(a, b, d):
    return a[0]*b[0], convolution(a[1], b[1], d)


def mul_dual(a, b, d):
    return a[0]*b[0], a[0]*b[1]+a[1]*b[0], convolution(a[2], b[2], d)


def generate():
    wl = wl_kernel()
    dual, r = dual_kernel()
    unit = [ONE] + [ZERO]*N
    primal = [[(ONE, unit)]]
    critical = [[(ONE, ZERO, unit)]]
    marked = [[(iv(F(1, 2)), ONE, initial_series(r))]]
    forests = [[()]]
    recurrences = [
        (primal, [], primal, wl, mul_wl),
        (critical, [], critical, dual, mul_dual),
        (marked, [], critical, dual, mul_dual),
    ]
    for m in range(N):
        d = N-m-1
        for table, shifted, right, op, mul in recurrences:
            shifted.append([op(a, d) for a in table[m]])
            table.append([mul(left, child, d) for j in range(m+1)
                          for left in shifted[j] for child in right[m-j]])
        forests.append([left + (child,) for j in range(m+1)
                        for left in forests[j] for child in forests[m-j]])

    @lru_cache(None)
    def mirror(trees):
        return tuple(mirror(t) for t in trees[::-1])

    for m, row in enumerate(forests):
        y = [ceil_div(series[0].hi*SCALE, val.lo) for val, series in primal[m]]
        factor = iv(F(4, 27)**m)
        density = [max(0, (factor*(iv(F(5, 9))*v+iv(F(1, 6))*d)).lo)
                   for v, d, _ in marked[m]]
        index = {t: i for i, t in enumerate(row)}
        ids = [index[mirror(t)] for t in row]
        yield m, y, density, [density[i] for i in ids], [divmod(i, 32) for i in ids]


def read_groups(source, name, m):
    pattern = rf'def {name}R{m}_(\d+) : [^=]+:= forest(?:Ints|Locs)% "([^"]*)"'
    parts = re.findall(pattern, source)
    if [int(k) for k, _ in parts] != list(range(len(parts))):
        raise ValueError(f"nonconsecutive chunks in {name} row {m}")
    flat = [int(value) for _, text in parts for value in text.split()]
    if name == "mirLocsData":
        if len(flat) % 2:
            raise ValueError("incomplete page index")
        return list(zip(flat[::2], flat[1::2]))
    return flat


def check(root):
    fields = ("y0TableData", "rhoTableData", "rhoMirTableData", "mirLocsData")
    sources = {}
    for key in fields:
        file = "Forest" + key[0].upper() + key[1:] + "Page.lean"
        sources[key] = (root / file).read_text(encoding="utf8")
    total = 0
    for m, y, rho, rho_mirror, locations in generate():
        for key, values in zip(fields, (y, rho, rho_mirror, locations)):
            if read_groups(sources[key], key, m) != values:
                raise ValueError(f"disagreement at {key}, size {m}")
        total += len(y)
        print(f"size {m:2d}     {len(y):6d} forests    matched")
    print(f"Reproduced all four tables for {total:,} forests.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, default=Path(__file__).resolve().parents[1] / "lean")
    root = parser.parse_args().lean / "Av1324C30aLB"
    SCALE, CRITICAL, N, Q, V = read_inputs(root)
    ZERO, ONE = iv(0), iv(1)
    check(root)
