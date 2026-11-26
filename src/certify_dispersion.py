"""Rational root brackets and elementary constants for the lattice proofs."""
from fractions import Fraction as Q
from math import factorial

from src.certify import add, scale, exp_neg, pi_bounds


def cos_bounds(x):
    # Here 0 <= x <= 2, with decreasing terms after degree 2.
    total = sum((-1)**k*x**(2*k)/factorial(2*k) for k in range(31))
    return total-x**62/factorial(62), total


def cos_mode(period):
    if period is None:
        return Q(1), Q(1)
    p0, p1 = pi_bounds()
    return cos_bounds(2*p1/period)[0], cos_bounds(2*p0/period)[1]


def divided_symbol_bounds(t, z_bounds):
    z_low, z_high = z_bounds
    z = (z_low+z_high)/2
    # T_k(z) at the midpoint, then use the analytic P_j derivative bound.
    cheb = [Q(1), z]
    for _ in range(2, 12):
        cheb.append(2*z*cheb[-1]-cheb[-2])
    terms = []
    for j in range(1, 13):
        p = j+2*sum((j-k)*cheb[k] for k in range(1, j))
        err = Q(j*j*(j*j-1), 6)*(z_high-z)
        p_low, p_high = max(p-err, 0), p+err
        e_low, e_high = exp_neg(t*j*j)
        terms.append(scale((-1)**(j+1)*(4*t*t*j*j-2*t), (p_low*e_low, p_high*e_high)))

    n = 13
    tail = 4*t*t*n**4*exp_neg(t*n*n)[1] / (1-2*exp_neg(t*(2*n+1))[1])
    lo, hi = add(*terms)
    return lo-tail, hi+tail


def exp_lower(x, degree):
    return sum(x**k/factorial(k) for k in range(degree+1))


def exp_upper(x, degree):
    return exp_lower(x, degree)+x**(degree+1)/factorial(degree+1)/(1-x/(degree+2))


def certify_constants():
    q = Q(9, 20)
    r = Q(37, 100)
    assert pi_bounds()[0] > Q(31, 10)
    assert exp_lower(Q(4, 5), 5) > 1/q
    assert exp_lower(Q(12, 5), 4) > 9
    assert 648*q**5/(20*(1-6*q**7)) < 2
    assert 31*405*q**5/(100*(1-8*q**7)) < 3
    assert exp_lower(Q(9, 4), 5)/4 > Q(9, 4)
    assert Q(4, 9)*exp_lower(Q(5, 3), 4) > Q(9, 4)
    assert exp_lower(Q(18, 5), 6)*Q(7, 43) > 5
    assert Q(3, 10)*81*q**5/(1-4*q**7) < 1
    assert exp_lower(Q(1), 4) > 1/r
    assert exp_upper(Q(3), 10) < Q(81, 4)
    assert Q(81, 28)+Q(3, 10)*36*r**5+Q(3, 10)*256*r**12/(1-3*r**9) < 3
    assert exp_upper(Q(18, 5), 10) < 38
    assert 4*3**8*r**8/(1-60*r**16) < Q(19, 2)
    q = Q(7, 10)
    assert 9*q**8/(1-3*q**16) < 3
    assert exp_lower(Q(25, 16), 4) > Q(50, 11)
    assert exp_lower(Q(25, 2), 3) > 100
    assert exp_lower(Q(31, 10)**2/25, 2) > Q(10, 7)
    assert exp_lower(Q(15, 4), 8) > 40
    assert exp_lower(Q(30), 3) > 3000
    for power in (2, 4):
        assert 2*Q(3, 4)**power/40/(1-Q(1, 100)) < Q(1, 20)
    assert Q(3, 16)*(Q(1, 2)-Q(1, 20))-Q(1, 20) > 0
    assert Q(7)-Q(11, 81)-Q(5, 729) > 6


def certify_thresholds():
    certify_constants()
    for period, low, high in (
        (4, ".90657592148867637516827810", ".90657592148867637516827811"),
        (6, "1.00601705058935126108333553", "1.00601705058935126108333554"),
        (8, "1.03960718761026290151970104", "1.03960718761026290151970105"),
        (16, "1.07137426025323158256672804", "1.07137426025323158256672805"),
        (64, "1.08117486202671363457637263", "1.08117486202671363457637264"),
        (None, "1.08182608715035840872943982", "1.08182608715035840872943983"),
    ):
        z = cos_mode(period)
        assert divided_symbol_bounds(Q(low), z)[1] < 0 < divided_symbol_bounds(Q(high), z)[0]
        print(f"N={period or 'infinity'}: ({low}, {high})")


if __name__ == "__main__":
    certify_thresholds()
