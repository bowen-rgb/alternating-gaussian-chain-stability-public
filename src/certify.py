"""Exact rational enclosures for the reported four-site computations."""
from fractions import Fraction as Q

ONE = Q(1)
SCALE = 10**42


def outward(lo, hi):
    return Q((lo * SCALE) // 1, SCALE), Q(-((-hi * SCALE) // 1), SCALE)


def exp_neg(x):
    """Enclose exp(-x), x >= 0, by alternating Taylor and squaring."""
    halves = 0
    while x > 1:
        x /= 2
        halves += 1
    term = total = ONE
    for k in range(1, 43):
        term *= -x / k
        total += term
    lo, hi = outward(total - term*x/43, total)
    for _ in range(halves):
        lo, hi = outward(lo**2, hi**2)
    return lo, hi


def atan_bounds(x):
    terms = [(-1)**k*x**(2*k+1)/(2*k+1) for k in range(35)]
    high = sum(terms)
    return high - x**71/71, high


def log_bounds(x):
    y = (x-1)/(x+1)
    n = 130
    lo = 2*sum(y**(2*k+1)/(2*k+1) for k in range(n))
    return lo, lo + 2*y**(2*n+1)/((2*n+1)*(1-y*y))


def pi_bounds():
    # Machin's identity, obtained by the tangent addition formula.
    a, b = atan_bounds(Q(1, 5))
    c, d = atan_bounds(Q(1, 239))
    return outward(16*a-4*d, 16*b-4*c)


def add(*bounds):
    return sum(lo for lo, _ in bounds), sum(hi for _, hi in bounds)


def scale(value, bounds):
    left, right = (value*x for x in bounds)
    return min(left, right), max(left, right)


def kernel(s, x, order=0, cutoff=3):
    terms = []
    for k in range(-cutoff, cutoff+1):
        y = x + k
        weight = 1 if order == 0 else 4*s*s*y*y-2*s
        terms.append(scale(weight, exp_neg(s*y*y)))
    lo, hi = add(*terms)
    weight = 1 if order == 0 else 4*s*s*(cutoff+2)**2+2*s
    first = exp_neg(s*cutoff**2)[1]
    ratio = 4*exp_neg(s*(2*cutoff+1))[1]
    tail = 2*weight*first/(1-ratio)
    return lo-tail, hi+tail


def energy(s, positions):
    return add((ONE, ONE), *(scale(Q(-(-1)**(i+j), len(positions)), kernel(s, x-y))
        for i, x in enumerate(positions) for j, y in enumerate(positions)))


def gap_fourier(s):
    p0, p1 = pi_bounds()
    q0 = exp_neg(p1*p1/s)[0]
    q1 = exp_neg(p0*p0/s)[1]
    values = []
    for n in range(1, 13):
        coefficient = -n*n if n % 2 else 2*n*n if n % 4 == 2 else 0
        values.append(scale(coefficient, (q0**(n*n), q1**(n*n))))
    ratio = 2*q1**27
    tail = 2*13**2*q1**169/(1-ratio)
    lo, hi = add(*values)
    return lo-tail, hi+tail


def certify_bounds():
    lower = Q("14.50521474381882200269244964336952")
    upper = Q("14.50521474381882200269244964336954")
    assert gap_fourier(lower)[1] < 0 < gap_fourier(upper)[0]
    # An independent enclosure from the periodized real-space images.
    def real_gap(s):
        return add(kernel(s, Q(1, 4), 2), scale(-1, kernel(s, Q(1, 2), 2)))
    assert real_gap(lower)[1] < 0 < real_gap(upper)[0]

    uniform = [Q(i, 4) for i in range(4)]
    trial = [Q(x) for x in ("0", ".49", ".50", ".51")]
    endpoint = Q(18)
    a = kernel(endpoint, Q(1, 4), 2)
    b = kernel(endpoint, Q(1, 2), 2)
    results = {
        "a-b at 18": (add(a, scale(-1, b)), "8.2383442774051447519", "8.2383442774051447520"),
        "2a at 18": (scale(2, a), "29.2742525668654562716", "29.2742525668654562718"),
        "uniform at 18": (energy(endpoint, uniform), ".62716704177626164149", ".62716704177626164150"),
        "trial at 18": (energy(endpoint, trial), ".51321796823287464989", ".51321796823287464990"),
    }
    p0, p1 = pi_bounds()
    for x, label, low, high in (
        (Q(4), "upstream cutoff", "7.1194146624937527", "7.1194146624937528"),
        (Q(3), "PR 1 infimum cutoff", "8.9837010771604084", "8.9837010771604085"),
        (Q(5, 3), "metastability cutoff", "19.3208874847097065", "19.3208874847097066"),
    ):
        l0, l1 = log_bounds(x)
        results[label] = ((p0*p0/l1, p1*p1/l0), low, high)
    for label, (enclosure, low, high) in results.items():
        assert Q(low) < enclosure[0] <= enclosure[1] < Q(high), label
    for s, positive in ((Q("21.7708499258290585"), True), (Q("21.7708499258290586"), False)):
        negative_dipole = add((-ONE, -ONE),
            scale(Q(1, 2), add(kernel(s, Q(0)), scale(-1, kernel(s, Q(1, 2))))))
        lo, hi = add(energy(s, uniform), negative_dipole)
        assert lo > 0 if positive else hi < 0
    q = Q(3, 5)
    assert 81*q**8/(1-8*q**16) < 3
    assert 4*q**12 < 1
    assert 32*q**3/(1-q**32) < 7
    q = Q(1, 2)
    assert 8*q**4/(1-9*q**32)-q-9*q**9 < 0
    q = Q(13, 25)
    assert 8*q**4-q-9*q**9/(1-3*q**16) > 0
    assert 4+324*q**8/(1-8*q**16)-10 < 0
    print("Spectral root in (14.50521474381882200269244964336952, 14.50521474381882200269244964336954)")
    print("Dipole crossing in (21.7708499258290585, 21.7708499258290586)")
    for label, (_, low, high) in results.items():
        print(f"{label} in ({low}, {high})")


if __name__ == "__main__":
    certify_bounds()
