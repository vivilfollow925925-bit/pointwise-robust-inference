"""Extremely small all-center gaps, with sign checks by integer arithmetic.

The displayed widths assume p=2, s=1, delta=1/20. For each trial
configuration we isolate the anchor and all-center roots in x=1-P{z}.
Decimal arithmetic proposes the roots. Integer arithmetic certifies the
two signs independently. A width difference is evaluated by a stable
formula and bounded by rational square-root enclosures.
"""
from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
from math import comb, isqrt


def require(test, reason):
    if not test:
        raise ArithmeticError(reason)


def bin_tail(n, k, a, b):
    """Mass with at most k trials of weight a, the others of weight b."""
    return sum(comb(n, i)*a**i*b**(n-i) for i in range(k+1))


def beta_terms(n, k, v, q, model):
    # The argument x=v/q may have a very large denominator.
    e = 0 if model == "pure" else 1
    base = 64*q
    marks = e*q
    d = (64-e)*v
    z = (64-e)*(q-v)
    anchor = bin_tail(n, k, d, base-d)
    if model == "mixture":
        require(k == 0, "independent mixture has no extra edits")
        return anchor, d**n, 0, base**n
    other = bin_tail(n, k, z, base-z)
    common = sum(comb(n, i)*comb(n-i, j)*d**i*z**j*marks**(n-i-j)
                 for i in range(k+1) for j in range(k+1)) if e else 0
    return anchor, other, common, base**n


def margin(n, k, v, q, model, rand, all_centers):
    a, b, j, den = beta_terms(n, k, v, q, model)
    if all_centers:
        a += (2 if rand else 1)*b-j
    return 19*a-2*den if rand else 20*a-den


def propose(n, k, model, rand, all_centers, digits):
    # Bisection locates a crossing. Uniqueness follows from the paper.
    with localcontext() as ctx:
        ctx.prec = digits+28
        e = D(int(model != "pure"))/64
        c = 1-e
        left, right = D(0), D(1)/4
        target = D(2)/19 if rand else D(1)/20
        for _ in range(4*digits+14):
            x = (left+right)/2
            d, z = c*x, c*(1-x)
            a = bin_tail(n, k, d, 1-d)
            if all_centers:
                b = d**n if model == "mixture" else bin_tail(n, k, z, 1-z)
                j = sum(comb(n, i)*comb(n-i, r)*d**i*z**r*e**(n-i-r)
                        for i in range(k+1) for r in range(k+1)) if model == "marked" else 0
                a += (2 if rand else 1)*b-j
            if a > target:
                left = x
            else:
                right = x
        base = 10**digits
        k0 = int(left*base)
    require(margin(n, k, k0-1, base, model, rand, all_centers) > 0,
            "left integer sign")
    require(margin(n, k, k0+2, base, model, rand, all_centers) < 0,
            "right integer sign")
    return Q(k0-1, base), Q(k0+2, base)


def width_bracket(x, digits):
    v = 4*x/(1-x)
    base = 10**digits
    a = isqrt((v.numerator*base**2)//v.denominator)
    return Q(a, base), Q(a+1, base)


def cell(n, k, model, rand, digits):
    bounds = []
    for all_centers in [False, True]:
        l, r = propose(n, k, model, rand, all_centers, digits)
        bounds.append((width_bracket(l, digits)[0], width_bracket(r, digits)[1]))
    (lo, hi), (L, H) = bounds
    require(lo < hi < L < H, "intervals must be disjoint")
    low, high = L-hi, H-lo
    require(high-low < low/10**9, "not enough resolved digits in the gap")
    with localcontext() as ctx:
        ctx.prec = 16
        out = D(low.numerator)/D(low.denominator)
    print(f"{model:8} k={k} {'rand' if rand else 'det ':4}   width={float(lo):.10f}   gap={out:.8E}")


if __name__ == "__main__":
    for m, k in (("mixture", 0), ("marked", 0), ("marked", 1), ("pure", 1)):
        for rand in (False, True):
            cell(100, k, m, rand, 206)
    print("PASS: 16 decimal root brackets and 8 positive gaps, signs certified by integers.")
