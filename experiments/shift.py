"""Numerical stress tests for the all-center random interval and asymptotics.

No packages required. The integer checks in centers.py address root
separation. Here the emphasis is the actual probability of missing a
shifted mean and the direction of the analytic bounds.
"""
from math import comb, exp, factorial, fsum, lgamma, log, log1p, sqrt
from statistics import NormalDist


def require(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def tail(n, k, d):
    if d <= 0:
        return 1.
    if d >= 1:
        return 0.
    # A stable starting point at the upper summand, then sum backwards.
    term = exp(lgamma(n+1)-lgamma(n-k+1)-lgamma(k+1)
               + k*log(d)+(n-k)*log1p(-d))
    total = [term]
    for j in range(k, 0, -1):
        term *= (1-d)*j/(d*(n-j+1))
        total.append(term)
    return fsum(total)


def bisect(f, lower, upper):
    require(f(lower) > 0 > f(upper), "bracket")
    for _ in range(68):
        mid = (lower+upper)/2
        if f(mid) > 0:
            lower = mid
        else:
            upper = mid
    return (lower+upper)/2


def coverage(n, k, e, model, delta):
    c = 1-e
    beta = delta/(1-delta)

    def prob(x):
        a = tail(n, k, c*x)
        if model == 'mixture':
            return a, (c*x)**n
        b = tail(n, k, c*(1-x))
        # If there are at most 2k unmarked observations, the two
        # events may overlap. Condition on their total m directly.
        j = fsum(comb(n, m)*c**m*e**(n-m)*
                 fsum(comb(m, i)*x**i*(1-x)**(m-i)
                      for i in range(max(m-k, 0), min(k, m)+1))
                 for m in range(2*k+1))
        return a-j, b

    def eq(x):
        d, b = prob(x)
        return d/2+b-beta

    x0 = bisect(eq, 0., 1/4)
    require(0 < x0 < 1/6, "crossing")
    # Derivatives via a symmetric difference only for stress testing.
    def g(x):
        d, b = prob(x)
        return (beta-b)/d

    step = x0*1e-5
    derivative = (g(x0+step)-g(x0-step))/(2*step)
    rows = [(x, *prob(x)) for x in [i/1600 for i in range(801)]+[x0]]
    checked = 0
    for p in (1.0001, 1.02, 1.25, 1.7, 2.):
        def h(x):
            return ((1-x)+x**(1-p)*(1-x)**p)**(-1/p) if x else 0.
        t0 = h(x0)
        dh = (h(x0+step)-h(x0-step))/(2*step)
        span = dh/(2*derivative)
        require(0 < span < t0, "uniform shift too large")
        for x, d, b in rows:
            t = h(x)
            # The realized center shift lies between -span and span.
            # Positive and negative shifts use opposite interval ends.
            for direction in (1, -1):
                lo, hi = direction*t-t0, direction*t+t0
                overlap = max(0., min(hi, span)-max(lo, -span))
                miss = 1-overlap/(2*span)
                risk = miss*d+b
                if model == 'mixture':
                    risk = max(risk, miss*(c*(1-x))**n+(e+c*x)**n)
                require(risk <= beta*(1+2e-7), (n, k, p, x, risk, beta))
                if x == x0:
                    require(abs(risk-beta) < 3e-10*beta, "contact")
                checked += 1
    return checked


def expansion(delta):
    b = 1/64
    for u in (delta, 2*delta/(1-delta)):
        z = NormalDist().inv_cdf(1-u)
        for residue in (0, 17, 63):
            earlier = 1.
            for base in (4096, 16384, 65536):
                n = base+residue
                k = n//64
                q = bisect(lambda t: tail(n, k, t)-u, b, b+5*sqrt(b/n))
                leading = b+sqrt(b*(1-b)/n)*z
                correction = 1-b-(n*b-k)+(1-2*b)*(z*z-1)/3
                err = abs(n*(q-leading)-correction)
                require(err < earlier and err*sqrt(n) < 20, (u, n, err))
                earlier = err
        for k in (0, 1, 3):
            lam = bisect(lambda t: exp(-t)*sum(t**j/factorial(j) for j in range(k+1))-u, 0., 30.)
            for n in (1024, 4096, 16384):
                q = bisect(lambda t: tail(n, k, t)-u, 0., 30/n)
                remainder = n**3*abs(q-lam/n-lam*(k-lam)/(2*n*n))
                require(remainder < 300, (n, k, u, remainder))


if __name__ == "__main__":
    cases = [(100, 0, 1/64, "mixture"), (100, 0, 1/64, "marked"),
             (100, 1, 1/64, "marked"), (100, 1, 0., "pure"),
             (250, 3, 1/64, "marked"), (512, 8, 1/64, "marked")]
    count = sum(coverage(*row, delta) for row in cases
                for delta in (1/8, 1/20, exp(-row[0]/10)))
    print("PASS: finite shift checks including contact", count)
    expansion(1/20)
    print("PASS: fixed fraction with three rounding offsets and three fixed budgets.")
