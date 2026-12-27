"""Deterministic finite calculations for pointwise robust confidence intervals.

Run with Python 3.10+ and the standard library. No files, random draws or
network connections are needed. The variance examples use p = 2.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from itertools import accumulate, combinations
from math import (asin, ceil, comb, exp, expm1, factorial, fsum, isclose, log,
                  log1p, pi, sqrt)
from statistics import NormalDist


def require(condition: bool, description: str) -> None:
    if not condition:
        raise ArithmeticError(description)


# Part A. Retain c-b mass in an observed histogram with c=1-e.
# Integral comparisons and candidate placement are exact for rational inputs.
# Only the final conversion to signed square roots uses binary64.


@dataclass(frozen=True)
class Label:
    scale: F
    mark: F
    extra: F


@dataclass(frozen=True)
class Bounds:
    lower: float
    upper: float
    left_source: str
    right_source: str


def inside_signed_root(left: F, right: F, sign: int, square: F) -> bool:
    """Check left <= sign * sqrt(square) <= right by integer comparisons."""
    if sign < 0:
        left, right = -right, -left
    return right >= 0 and max(F(0), left) ** 2 <= square <= right ** 2


def retained_interval(histogram: dict[F, int], label: Label,
                      enlargement: F = F(0)) -> Bounds | None:
    """Return the hull of compatible means, or None for an empty projection.

    Keys are rational observations. Values are positive integer counts.
    With enlargement zero this computes the population projection.
    """
    require(bool(histogram) and all(m > 0 for m in histogram.values()),
            "A nonempty histogram with positive counts is required")
    c = 1 - label.mark
    b = label.extra + enlargement
    require(0 < c <= 1 and b >= 0 and label.scale >= 0, "Invalid parameters")
    if b >= c:
        return Bounds(float("-inf"), float("inf"), "unbounded", "unbounded")
    n = sum(histogram.values())
    length = c - b
    r = b / c
    tau = 1 - r
    variance = label.scale ** 2
    cells = sorted((F(value), F(count, n)) for value, count in histogram.items())
    cuts = [F(0)] + list(accumulate(weight for _, weight in cells))
    knots = sorted({v for q in cuts for v in (q, q - length)
                    if 0 <= v <= 1 - length})

    def prefix(times):
        """Return first and second moment integrals up to sorted ranks."""
        j, sx, sy = 0, F(0), F(0)
        for t in times:
            while j + 1 < len(cells) and t >= cuts[j + 1]:
                x, weight = cells[j]
                sx += weight * x
                sy += weight * x * x
                j += 1
            x = cells[j][0]
            rest = t - cuts[j]
            yield sx + rest * x, sy + rest * x * x

    lower, upper = float("inf"), float("-inf")
    lsrc = rsrc = ""

    def add(lo: float, hi: float, source: str) -> None:
        nonlocal lower, upper, lsrc, rsrc
        if lo < lower:
            lower, lsrc = lo, source
        if hi > upper:
            upper, rsrc = hi, source

    previous = None
    for (x0, y0), (x1, y1) in zip(prefix(knots),
                                  prefix(t + length for t in knots)):
        z = (x1 - x0) / length
        # The interval is z +/- sqrt(r * g), provided g >= 0.
        g = variance / tau - (y1 - y0) / length + z * z
        if g >= 0:
            radius = sqrt(float(r * g))
            add(float(z) - radius, float(z) + radius, "rank")
        if previous is not None:
            u, gu = previous
            require(z >= u, "Retained means must be nondecreasing")
            if z > u:
                # Along a single segment g(v) = (v-mid)^2 + offset.
                mid = (u + z - (g - gu) / (z - u)) / 2
                offset = gu - (u - mid) ** 2
                if offset < 0:
                    for sign in (-1, 1):
                        a, b0 = u - mid, z - mid
                        if inside_signed_root(a, b0, sign, -offset):
                            root = float(mid) + sign * sqrt(float(-offset))
                            add(root, root, "zero")
                        square = -offset / tau
                        if r and inside_signed_root(a, b0, sign, square):
                            step = sqrt(float(square))
                            center = float(mid) + sign * step
                            add(center - float(r) * step,
                                center + float(r) * step, "stationary")
            else:
                require(g == gu, "Fixed retained means must have fixed moments")
        previous = z, g
    return None if lower > upper else Bounds(lower, upper, lsrc, rsrc)


def inflation(n: int, delta: float) -> F:
    """Use a 12-decimal upper rounding of the empirical tolerance."""
    gamma = sqrt(2 * log(4 * (n + 1) ** 2 / delta) / n)
    return F(ceil(gamma * 10**12) + 1, 10**12)


def empirical_hull(histogram: dict[F, int], labels: list[Label],
                   delta: float) -> tuple[float, float]:
    gamma = inflation(sum(histogram.values()), delta)
    results = [retained_interval(histogram, law, gamma) for law in labels]
    results = [b for b in results if b is not None]
    if not results:
        return (0.0, 0.0)
    return min(b.lower for b in results), max(b.upper for b in results)


def verify_interval() -> None:
    print("A1  Compatible means with a variance cap")
    a = F(1, 20)
    symmetric = {-a: 1536, a: 1536}
    for e, b in [(F(1, 64), F(0)), (F(0), F(1, 64)),
                 (F(1, 64), F(1, 64))]:
        label = Label(F(1), e, b)
        actual = retained_interval(symmetric, label)
        c = 1 - e
        tau = (c - b) / c
        u = a * (e + b) / c
        target = float(u / tau) + sqrt(float(
            b / (c - b) * (1 - tau * a**2 + u**2 / tau)))
        require(actual is not None and abs(actual.upper - target) < 1e-13
                and abs(actual.lower + target) < 1e-13,
                "Binary population endpoints disagree")
        lo, hi = empirical_hull(symmetric, [label], 0.05)
        print(f"  e={str(e):>4}  b={str(b):>4}  population width={2*target:.9f}"
              f"  empirical 95% interval=[{lo:.9f}, {hi:.9f}]")

    # For this binary histogram the retained fraction of the upper atom is v.
    # Its variance is v(1-v), so one can optimize in v without a rank scan.
    mixed = Label(F(1, 8), F(1, 64), F(1, 64))
    binary = {F(0): 63, F(1): 1}
    computed = retained_interval(binary, mixed)
    tau = F(62, 63)
    offset = mixed.scale**2 / tau - F(1, 4)
    optimum = 0.5 - sqrt(float(-offset / tau))
    expected = optimum + sqrt(float((1 - tau)) *
                              (float(mixed.scale**2 / tau) - optimum*(1-optimum)))
    require(computed is not None and computed.right_source == "stationary"
            and abs(computed.upper - expected) < 1e-12,
            "An interior optimum was lost")
    require(retained_interval({F(-1): 1, F(1): 1}, mixed) is None,
            "An impossible variance cap was accepted")
    clean = Label(F(1), F(0), F(0))
    exact = retained_interval({F(0): 3, F(1): 1}, clean)
    require(exact is not None and exact.lower == exact.upper == 0.25,
            "The no-contamination singleton was lost")
    print(f"  interior optimum on a binary population={computed.upper:.9f}")

    data = {F(-3): 11, F(-7, 10): 750, F(-1, 5): 1150, F(1, 10): 1165,
            F(3, 5): 900, F(5): 120}
    labels = [Label(F(11, 20), F(1, 64), F(1, 128)),
              Label(F(3, 5), F(1, 128), F(0))]
    n = sum(data.values())
    lo, hi = empirical_hull(data, labels, 0.05)
    # Translation, reflection and label order provide independent invariants.
    mirrored = {2-x: count for x, count in data.items()}
    left, right = empirical_hull(mirrored, labels[::-1], 0.05)
    require(lo < hi and isclose(2 - left, hi, abs_tol=1e-13)
            and isclose(2 - right, lo, abs_tol=1e-13),
            "Multi-label hull failed a reflection check")
    print(f"  n={n}  gamma={float(inflation(n, 0.05)):.9f}"
          f"  two-label 95% interval=[{lo:.9f}, {hi:.9f}]")


def verify_interval_direction() -> None:
    # On {-1,0,1} let P = delta_0, Q = (1,62,1)/64.
    # Enumerating all consecutive supports suffices for all real intervals.
    difference = [-1, 2, -1]  # 64*(P-Q)
    values = [sum(difference[i:j]) for i in range(4) for j in range(i, 4)]
    require(max(values) == 2 and -min(values) == 1,
            "The interval direction check failed")
    projected = retained_interval({F(-1): 1, F(0): 62, F(1): 1},
                                  Label(F(0), F(0), F(1, 64)))
    require(projected is None, "The zero-variance projection must be empty")
    print("  interval test max(P-Q)=2/64, complement test max(P-Q)=1/64")



def verify_projection_grid() -> None:
    # Exhaust every pair of six-count histograms on four support points.
    # P need only pass interval tests. Its total variation may be too large.
    c, b = F(63, 64), F(1, 6)
    support = [-2, 0, 1, 3]
    family = [(i, j, k, 6-i-j-k) for i in range(7)
              for j in range(7-i) for k in range(7-i-j)]
    verified, outside = 0, 0
    for clean in family:
        mu = F(sum(x*m for x, m in zip(support, clean)), 6)
        variance = sum((x-mu)**2 * m for x, m in zip(support, clean))/6
        sd = F(ceil(sqrt(float(variance))*10**9), 10**9)
        require(sd**2 >= variance, "Variance rounding lost a feasible law")
        label = Label(sd, 1-c, b)
        for observed in family:
            diff = [63*i - 64*j for i, j in zip(clean, observed)]
            gap = max(sum(diff[i:j]) for i in range(4) for j in range(i+1, 5))
            if gap > 64:
                continue
            outside += int(sum(max(0, x) for x in diff) > 64)
            hist = {F(x): m for x, m in zip(support, observed) if m}
            interval = retained_interval(hist, label)
            require(interval is not None and interval.lower - 2e-12 <= float(mu)
                    <= interval.upper + 2e-12, "Projected mean was lost")
            verified += 1
    require(outside > 0, "Grid did not separate the two test classes")
    print(f"  interval-feasible pairs={verified}/{len(family)**2}"
          f"  failing a general set test={outside}")


# Part A. Counts use integer masses on a common denominator.


def binomial_weights(n: int, p: int, base: int) -> list[int]:
    return [comb(n, j) * p**j * (base - p)**(n-j) for j in range(n+1)]


def coupling(n: int, mark: int, deficit: int, budget: int,
             base: int = 128) -> tuple[F, F, F]:
    """Use rates e=mark/base, d=deficit/base, b=budget/base.

    Return the exact success probability, marginal CDF gap, and conditional
    overrun probability under a rotation of the conditional quantile.
    """
    require(0 < deficit <= budget <= mark and mark * 64 <= base, "Invalid rates")
    k = n * budget // base
    total = base**n
    safe = base - mark - deficit
    # First sample the marked count j. Of the remaining n-j positions,
    # exactly t have the compulsory extra label. Keep only t <= k.
    rows = [comb(n, j) * mark**j * sum(
        comb(n-j, t) * deficit**t * safe**(n-j-t)
        for t in range(min(n-j, k)+1)) for j in range(n+1)]
    success = sum(rows)
    require(success == sum(binomial_weights(n, deficit, base)[:k+1]),
            "Trinomial and binomial success masses differ")
    raw = list(accumulate(binomial_weights(n, mark, base)))
    target = binomial_weights(n, mark + deficit, base)
    goals = list(accumulate(target))
    require(raw[-1] == goals[-1] == total, "Invalid binomial normalization")
    gap = max(raw[j] - goals[min(n, j+k)] for j in range(n+1))
    require(all(x * total <= y * success
                for x, y in zip(accumulate(rows), raw)),
            "The conditional marked count failed stochastic dominance")

    # A point V in [0,mesh) lies in row j of the conditional marked count.
    # U=(V-shift) mod mesh must have the target binomial marginal.
    # All intersections use integer endpoints, including a partial wrap.
    mesh = success * total
    shift = gap * success
    row_sums = [0] * (n+1)
    col_sums = [0] * (n+1)
    overrun = 0
    for offset in (shift-mesh, shift):
        j = m = 0
        left_j, right_j = 0, rows[0] * total
        left_m, right_m = offset, offset + target[0] * success
        while j <= n and m <= n:
            lo, hi = max(left_j, left_m), min(right_j, right_m)
            if lo < hi:
                weight = hi - lo
                row_sums[j] += weight
                col_sums[m] += weight
                if m > j + k:
                    require(hi <= shift, "Overrun outside the wrap region")
                    overrun += weight
                else:
                    # Required extra changes are max(T, M-B).
                    require(max(min(k, n-j), m-j) <= k, "Budget check failed")
            old_j, old_m = right_j, right_m
            if old_j <= old_m:
                j += 1
                if j <= n:
                    left_j, right_j = old_j, old_j + rows[j] * total
            if old_m <= old_j:
                m += 1
                if m <= n:
                    left_m, right_m = old_m, old_m + target[m] * success
    require(row_sums == [x * total for x in rows], "Row marginal mismatch")
    require(col_sums == [x * success for x in target], "Column marginal mismatch")
    require(0 <= overrun <= shift, "Conditional failure exceeds its CDF bound")
    return F(success, total), F(gap, total), F(overrun, mesh)


def subsets(n: int, size: int) -> list[int]:
    return [sum(1 << j for j in chosen) for chosen in combinations(range(n), size)]


def verify_slots(n: int = 6) -> int:
    """Exhaust the exchangeability identity for both refill branches.

    This check concerns the selection rule conditional on counts, independent
    of a choice of rates or of the probability assigned to any count.
    """
    masks = [subsets(n, j) for j in range(n+1)]
    tested = 0
    for count in range(n+1):
        for compulsory in range(n-count+1):
            refill_size = count + compulsory
            for m in range(n+1):
                totals = {residual: 0 for residual in masks[m]}
                for marks in masks[count]:
                    for extra in masks[compulsory]:
                        if marks & extra:
                            continue
                        refill = marks | extra
                        for residual in totals:
                            if (refill & residual).bit_count() != min(refill_size, m):
                                continue
                            changed = refill | residual
                            require((changed & ~marks).bit_count()
                                    == max(compulsory, m-count),
                                    "Slot-level cost formula failed")
                            totals[residual] += 1
                require(min(totals.values()) > 0 and len(set(totals.values())) == 1,
                        "Residual slots were not uniform conditional on counts")
                tested += 1
    return tested


def simultaneous_success(n: int) -> F:
    """Disjoint compulsory labels, both with probability 1/64."""
    k = n // 64
    numerator = sum(comb(n, i) * comb(n-i, j) * 62**(n-i-j)
                    for i in range(k+1) for j in range(k+1))
    return F(numerator, 64**n)


def verify_coupling() -> None:
    print("A2  Hard budgets and conditional count coupling")
    print(f"  exhaustive slot cases={verify_slots()}")
    print("  e=b=1/64   n    d      success     CDF gap     overrun   pair bound")
    for n, deficit in ((127, 2), (128, 2), (512, 2), (512, 1)):
        success, gap, overrun = coupling(n, 2, deficit, 2)
        pair = 1 - 2 * (F(1, 20) / success + gap)
        require(pair > F(1, 20), "Pair bound is too weak at delta=0.05")
        print(f"           {n:4d}  {str(F(deficit,128)):>5}"
              f"  {float(success):10.7f}  {float(gap):10.3e}"
              f"  {float(overrun):10.3e}  {float(pair):10.7f}")
    q0 = 0.25 - asin(1/63)/(2*pi)
    print(f"  disjoint labels, simultaneous success at n=1024"
          f" is {float(simultaneous_success(1024)):.7f}, limit={q0:.7f}")


# Part B. Fixed point-mass benchmark, unit variance cap, e=1/64.
# Tail probabilities use stable recurrences outwards from the nearer tail.


@lru_cache(maxsize=None)
def log_choose(n: int, k: int) -> float:
    return fsum(log((n-i+1)/i) for i in range(1, k+1))


def binom_cdf(n: int, k: int, d: float) -> float:
    """Pr(Bin(n,d) <= k), with 0 <= k < n."""
    if d <= 0:
        return 1.0
    if d >= 1:
        return 0.0
    downward = (n+1)*d >= k+1
    j = k if downward else k+1
    logp = log_choose(n, j) + j*log(d) + (n-j)*log1p(-d)
    term, partial = 1.0, 1.0
    if downward:
        odds = (1-d)/d
        while j > 0 and term > 1e-17 * partial:
            term *= j/(n-j+1) * odds
            partial += term
            j -= 1
    else:
        odds = d/(1-d)
        while j < n and term > 1e-17 * partial:
            term *= (n-j)/(j+1) * odds
            partial += term
            j += 1
    logtail = min(0.0, logp + log(partial))
    return exp(logtail) if downward else -expm1(logtail)


def inverse_decreasing(function, target: float, upper: float) -> float:
    require(function(upper) <= target <= function(0), "Inverse outside bracket")
    lo, hi = 0.0, upper
    for _ in range(58):
        mid = (lo+hi)/2
        if function(mid) > target:
            lo = mid
        else:
            hi = mid
    return (lo+hi)/2


C = 63/64
DELTA = 0.05


def h(d: float) -> float:
    return sqrt(d/(C-d))


def threshold(n: int, k: int, tail: float) -> float:
    d = inverse_decreasing(lambda x: binom_cdf(n, k, x), tail, C/4)
    return h(d)


def false_atom_bound(n: int) -> float:
    # Hoeffding bounds for excessive marks and a nonmajority clean value
    # occupying at least 3n/4 slots. Union over the n possible representatives.
    return (exp(-2*n*(1/8-1/64)**2)
            + n*exp(-2*(3*n/4-1-(n-1)/2)**2/(n-1)))


def asymptotic_width(n: int, k: int, u: float) -> float:
    if k in (0, 3):
        def probability(lam):
            return exp(-lam)*fsum(lam**j/factorial(j) for j in range(k+1))
        root = inverse_decreasing(probability, u, 32.0)
        return 2*sqrt(root/(C*n))
    b = 1/64
    require(k == n//64, "Only the fixed b=1/64 comparison is configured")
    derivative = h(b)*(1/b + 1/(C-b))/2
    return (2*h(b) + 2*derivative*sqrt(b*(1-b)/n)
            * NormalDist().inv_cdf(1-u))


@dataclass(frozen=True)
class AtomInterval:
    n: int
    k: int
    allowance: float
    support: float
    width: float

    @classmethod
    def build(cls, n: int, k: int, anchored: bool = False) -> AtomInterval:
        # An illustrative conservative procedure reserves n^-2 for nonconstant inputs and
        # n^-3 for constant inputs caused by any nonmajority atom.
        allowance = DELTA
        if not anchored:
            require(false_atom_bound(n) < n**-3, "False-atom allowance too small")
            allowance -= n**-3 + n**-2
        beta = allowance/(1-DELTA)
        require(0 < 2*beta < 0.5 and binom_cdf(n, k, C/4) < beta,
                "The p=2 midpoint shortcut is outside its verified regime")
        support = threshold(n, k, beta)
        width = 2*threshold(n, k, 2*beta)
        require(support <= width and support <= 1/sqrt(3),
                "The interval cannot use the midpoint shortcut")
        return cls(n, k, allowance, support, width)

    def masquerade(self, t: float) -> float:
        return binom_cdf(self.n, self.k, C*t*t/(1+t*t))

    def q(self, t: float) -> float:
        if t >= self.support:
            return 0.0
        return max(0.0, 1 - self.allowance/((1-DELTA)*self.masquerade(t)))

    def right_end(self, u: float) -> float:
        """Relative right endpoint on the short branch, for U uniform."""
        if u >= self.q(0.0):
            return 0.0
        tail = self.allowance/((1-DELTA)*(1-u))
        return threshold(self.n, self.k, tail)

    def draw(self, z: float, seed: float) -> tuple[float, float]:
        """Evaluate a randomized interval on z^n using a uniform seed."""
        if seed < DELTA:
            return float("-inf"), float("inf")
        r = self.right_end((seed-DELTA)/(1-DELTA))
        return z+r-self.width, z+r


def verify_randomization(a: AtomInterval) -> None:
    # At t>0 the right coverage is q(t). On the left it is 1-q(w-t)
    # when t <= w. The atom at R=0 is included in this expression.
    limit = a.width
    worst = 0.0
    for j in range(1, 2049):
        t = limit*j/2048
        right, left = a.q(t), 1-a.q(limit-t)
        require(left + 1e-10 >= right, "Left coverage below target")
        joint = (1-DELTA) * a.masquerade(t) * (1-min(left, right))
        worst = max(worst, joint)
    require(abs(worst-a.allowance) < 5e-10, "Joint risk calibration failed")

    # A second route enumerates a stratified grid of seeds and checks the
    # endpoints produced by the inverse CDF against the two target functions.
    count = 640
    values = [a.draw(0.0, (i+0.5)/count) for i in range(count)]
    require(sum(hi == float("inf") for _, hi in values) == int(count*DELTA),
            "Wrong mass on the unbounded branch")
    for j in range(1, 65):
        t = limit*j/65
        for x, target in ((t, a.q(t)), (-t, 1-a.q(limit-t))):
            found = sum(lo <= x <= hi for lo, hi in values)/count
            expected = DELTA + (1-DELTA)*target
            require(abs(found-expected) <= 2/count, "Seed quadrature mismatch")
    lo, hi = a.draw(0.0, 0.37)
    print(f"  n={a.n} k={a.k:2d}  seed=0.37 interval=[{lo:.8f}, {hi:.8f}]"
          f"  joint risk max on grid={worst:.9f}")



def certify_width(n: int, k: int, width: float, target: F) -> None:
    """Bracket 2*A_n^{-1}(target) by integer comparisons, within 2e-10."""
    scale = 10**10

    def compare(w: int) -> int:
        # t = w/(2*scale), so h^{-1}(t) = 63*w^2 / (64*(4*scale^2+w^2)).
        numerator = 63*w*w
        denominator = 64*(4*scale*scale + w*w)
        remainder = denominator - numerator
        mass = remainder**(n-k) * sum(
            comb(n, j) * numerator**j * remainder**(k-j) for j in range(k+1))
        return target.denominator*mass - target.numerator*denominator**n

    center = round(width*scale)
    require(compare(center-1) >= 0 and compare(center+1) <= 0,
            "Integer bracket for a width threshold failed")


def verify_atom() -> None:
    print("B   Point-mass benchmark, delta=0.05, e=1/64, variance cap=1")
    for n, k in [(128, 2), (1024, 16)]:
        for p in (1, 2, 3):
            # Exact rationals in the small denominators test both tails.
            weights = binomial_weights(n, p, 128)
            exact = F(sum(weights[:k+1]), 128**n)
            require(abs(binom_cdf(n, k, p/128)-float(exact)) < 2e-13,
                    "Tail recurrence disagrees with integer arithmetic")
    for k in (0, 3, 16):
        verify_randomization(AtomInterval.build(1024, k))
    print("  integer threshold certificates at n=1024 cover all four columns")
    print("  n        k    det anchor   det padded  rand anchor  rand padded"
          "   rand leading approximation")
    for n in (1024, 16384, 262144):
        for k in (0, 3, n//64):
            a = AtomInterval.build(n, k)
            det_lo = 2*threshold(n, k, DELTA)
            det_hi = 2*threshold(n, k, a.allowance)
            u = 2*DELTA/(1-DELTA)
            rnd_lo = AtomInterval.build(n, k, anchored=True).width
            rnd_hi = a.width
            require(rnd_lo <= rnd_hi + 1e-13 < det_lo <= det_hi + 1e-13,
                    "The confidence-width brackets are inconsistent")
            if n == 1024:
                allowance = F(1, 20) - F(1, n**2) - F(1, n**3)
                certify_width(n, k, det_lo, F(1, 20))
                certify_width(n, k, det_hi, allowance)
                certify_width(n, k, rnd_lo, F(2, 19))
                certify_width(n, k, rnd_hi, 2*allowance/F(19, 20))
            prediction = asymptotic_width(n, k, u)
            print(f"  {n:6d} {k:5d}  {det_lo:11.9f}  {det_hi:11.9f}"
                  f"  {rnd_lo:11.9f}  {rnd_hi:11.9f}  {prediction:15.9f}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--only", choices=("interval", "coupling", "atom"))
    part = parser.parse_args().only
    if part in (None, "interval"):
        verify_interval()
        verify_interval_direction()
        verify_projection_grid()
    if part in (None, "coupling"):
        verify_coupling()
    if part in (None, "atom"):
        verify_atom()
    print("All requested checks passed.")


if __name__ == "__main__":
    main()
