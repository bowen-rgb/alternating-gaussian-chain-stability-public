"""Independent Arb certificates. All input decimals are parsed as balls."""
from flint import arb, ctx

J = 18


def symmetric(radius):
    return arb(0, abs(radius).upper())


def gaussian_tail(t, start, degree, shift=0):
    """Upper bound on sum n^degree exp(-t (n-shift)^2), n >= start."""
    ratio = (arb(start+1)/start)**degree * (-t*(2*(start-shift)+1)).exp()
    assert ratio < 1
    return start**degree * (-t*(start-shift)**2).exp() / (1-ratio)


def real_kernel(s, x, order=0):
    assert abs(x) <= 1
    terms = []
    for k in range(-J, J+1):
        y = x+k
        square = y*y
        if order == 0:
            p = arb(1)
        elif order == 2:
            p = 4*s*s*square-2*s
        elif order == 4:
            p = 16*s**4*square**2-48*s**3*square+12*s*s
        else:
            raise ValueError("unsupported derivative")
        terms.append(p*(-s*square).exp())
    # For n >= J+1, |x ± n| is between n-1 and n+1 <= 2n.
    factor, degree = {
        0: (arb(1), 0), 2: (16*s*s+2*s, 2),
        4: (256*s**4+192*s**3+12*s*s, 4),
    }[order]
    return sum(terms) + symmetric(2*factor*gaussian_tail(s, J+1, degree, 1))


def energy(s, sites):
    return 1-sum((-1)**(i+j)*real_kernel(s, x-y)
                 for i, x in enumerate(sites) for j, y in enumerate(sites))/len(sites)


def four_gap(s):
    return real_kernel(s, arb(1)/4, 2)-real_kernel(s, arb(1)/2, 2)


def four_gap_fourier(s):
    pi = arb.pi()
    p = pi*pi/s
    coeff = lambda n: -n*n if n % 2 else 2*n*n if n % 4 == 2 else 0
    value = sum(coeff(n)*(-p*n*n).exp() for n in range(1, J+1))
    return 8*pi*pi*(pi/s).sqrt()*(value+symmetric(2*gaussian_tail(p, J+1, 2)))


def dipole_gap(s):
    return 2*real_kernel(s, arb(1)/4)-real_kernel(s, arb(0))/2-3*real_kernel(s, arb(1)/2)/2


def lattice_sum(t, weights, kind="second"):
    weights_at, bound_factor, bound_degree = weights
    if kind == "second":
        polynomial = lambda j: 4*t*t*j*j-2*t
        p_factor, p_degree = 4*t*t+2*t, 2
    elif kind == "parameter":
        polynomial = lambda j: 10*t*j*j-2-4*t*t*j**4
        p_factor, p_degree = 10*t+2+4*t*t, 4
    elif kind == "fourth":
        polynomial = lambda j: 16*t**4*j**4-48*t**3*j*j+12*t*t
        p_factor, p_degree = 16*t**4+48*t**3+12*t*t, 4
    else:
        raise ValueError("unsupported sum")
    series = sum((-1)**(j+1)*polynomial(j)*(-t*j*j).exp()*weights_at(j)
                 for j in range(1, J+1))
    return series + symmetric(p_factor*bound_factor *
                              gaussian_tail(t, J+1, p_degree+bound_degree))


def mode(t, angle=None, kind="second"):
    if angle is None:
        return lattice_sum(t, (lambda j: j*j, 1, 2), kind)
    denominator = (angle/2).sin()
    return lattice_sum(t, (lambda j: ((j*angle/2).sin()/denominator)**2, 1, 2), kind)


def enclosure(low, high, func):
    lo, hi = arb(low), arb(high)
    assert func(lo) < 0 < func(hi), (low, high)
    return lo.union(hi)


def root_scan(angle):
    """Get certified brackets for individual modes, using the divided lattice symbol."""
    lo, hi = arb(1)/8, arb(5)/4
    assert mode(lo, angle) < 0 < mode(hi, angle)
    for _ in range(40):
        mid = (lo+hi)/2
        value = mode(mid, angle)
        if value < 0:
            lo = mid
        elif value > 0:
            hi = mid
        else:
            raise ArithmeticError("undecidable endpoint sign")
    return lo.union(hi)


def certify_positive_on(low, high, func):
    stack = [(arb(low), arb(high), 0)]
    accepted = 0
    while stack:
        left, right, depth = stack.pop()
        if func(left.union(right)) > 0:
            accepted += 1
            continue
        assert depth < 20, (left, right)
        mid = (left+right)/2
        stack.extend(((left, mid, depth+1), (mid, right, depth+1)))
    return accepted


def verify_constants():
    q, r, p = arb(9)/20, arb(37)/100, arb(3)/5
    assert (-arb(4)/5).exp() < q
    assert (arb(12)/5).exp() > 9
    assert 648*q**5/(20*(1-6*q**7)) < 2
    assert 31*405*q**5/(100*(1-8*q**7)) < 3
    assert 3*81*q**5/(10*(1-4*q**7)) < 1
    assert 4*3**8*r**8/(1-60*r**16) < arb(19)/2
    assert (arb(18)/5).exp() < 38
    assert arb(3).exp() < arb(81)/4
    assert arb(-1).exp() < r
    assert (arb(18)/5).exp()*(arb(7)/43) > 5
    assert arb.pi() > arb(31)/10
    assert 2/(1-9*arb(-24).exp()) < arb(9)/4
    assert 4*arb(-9).exp()/(1-4*arb(-36).exp()) < 1
    assert (arb(4)/3)**4*(arb(15)/8) < 6
    assert (arb(4)/3)**4*(arb(12)/5) < 8
    assert (arb(5)/3)**4 < 8 and (arb(5)/3)**8 < 60
    assert 7-arb(11)/81-arb(5)/729 > 6
    assert arb(81)/28+arb(3)/10*36*r**5+arb(3)/10*256*r**12/(1-3*r**9) < 3
    assert (arb(9)/4).exp()/4 > arb(9)/4
    assert (arb(5)/3).exp()*4/9 > arb(9)/4
    assert 30*(-arb(30)).exp() < arb(1)/100
    assert (arb(15)/4).exp() > 40
    for d in (2, 4):
        assert 2*(arb(3)/4)**d/40/(1-arb(1)/100) < arb(1)/20
    assert arb(3)/16*(arb(1)/2-arb(1)/20) > arb(1)/20
    assert 4*p**12 < 1 and 81*p**8/(1-8*p**16) < 3
    assert 81*arb(-32).exp() < 1 and 18*arb(-3).exp() < 1
    assert (-arb.pi()**2/16).exp() < p and (-arb.pi()**2/25).exp() < arb(7)/10
    assert 32*p**3/(1-p**32) < 7
    assert 8*(arb.pi()/16).cos()**2 > arb(15)/2
    q = arb(13)/25
    assert 4+324*q**8/(1-8*q**16) < 10
    assert 8*q**4-q-9*q**9/(1-3*q**16) > 0
    q = arb(1)/2
    assert 8*q**4/(1-9*q**32)-q-9*q**9 < 0
    q = arb(7)/10
    assert 9*q**8/(1-3*q**16) < 3
    assert 2*(-arb(25)/16).exp()/(1-(-arb(25)/2).exp()) < arb(1)/2


def primitive(i, width):
    if i <= 0:
        return arb(0)
    if i >= width:
        return arb(1)
    x = arb(i)/width
    return x**4*(35+x*(-84+x*(70-20*x)))


def critical_wave(t, width):
    amplitude = (arb(width).sqrt().sqrt()**3)**-1
    profile = [amplitude*(-primitive(2*i, width)+primitive(i-2*width, width))
               for i in range(3*width+1)]
    assert all(abs(x) < 1 for x in profile)
    u = [arb(0)]*J + profile + [arb(0)]*J
    value = arb(0)
    for j in range(1, J+1):
        total = arb(0)
        for i in range(len(u)-j):
            dx = u[i+j]-u[i]
            total += (-t*(j+dx)**2).exp()-(-t*j*j).exp()
        value += 2*(-1)**(j+1)*total
    # For each j, only pairs with at least one endpoint in the support matter.
    tail = 8*len(profile)*gaussian_tail(t, J+1, 0, 2)
    return value+symmetric(tail)


def certify():
    with ctx.workprec(240):
        verify_constants()
        s_bounds = ("14.50521474381882200269244964336952",
                    "14.50521474381882200269244964336954")
        sc = enclosure(*s_bounds, four_gap)
        enclosure(*s_bounds, four_gap_fourier)
        sd = enclosure("21.7708499258290585", "21.7708499258290586", lambda s: -dipole_gap(s))
        assert sc < sd
        for cutoff, expected in (
            (arb.pi()**2/arb(4).log(), "7.1194146624937527"),
            (arb.pi()**2/arb(3).log(), "8.9837010771604084"),
            (arb.pi()**2/(arb(5)/3).log(), "19.3208874847097065"),
        ):
            assert arb(expected) < cutoff < arb(expected)+arb("1e-16")
        x4 = [arb(i)/4 for i in range(4)]
        x = [arb(0), arb(15)/32, arb(1)/2, arb(17)/32]
        y = [arb(i)/100 for i in (0, 49, 50, 51)]
        for trial in (x, y):
            assert energy(arb(18), trial) < energy(arb(18), x4)
        assert arb("0.62716704177626164149") < energy(arb(18), x4) < arb("0.62716704177626164150")
        assert arb("0.51321796823287464989") < energy(arb(18), y) < arb("0.51321796823287464990")
        assert arb("8.2383442774051447519") < four_gap(arb(18)) < arb("8.2383442774051447520")
        assert arb("29.2742525668654562716") < 2*real_kernel(arb(18), arb(1)/4, 2) < arb("29.2742525668654562718")
        for name, trial, high in (("fixed", x, "19.321"),
                                  ("separated dipole", [arb(0), arb(4999)/10000,
                                    arb(1)/2, arb(5001)/10000], "21.7")):
            count = certify_positive_on("14.505", high,
                                        lambda s: energy(s, x4)-energy(s, trial))
            print(f"{name} trial gap certified on [14.505, {high}] with {count} balls")
        quartic4 = (real_kernel(sc, arb(1)/4, 4)-4*real_kernel(sc, arb(1)/2, 4))/12
        assert quartic4 < 0
        print("s_c:", sc, "s_d:", sd, "four-site quartic:", quartic4)
        previous = arb(0)
        for n, low, high in (
            (4, ".90657592148867637516827810", ".90657592148867637516827811"),
            (6, "1.00601705058935126108333553", "1.00601705058935126108333554"),
            (8, "1.03960718761026290151970104", "1.03960718761026290151970105"),
            (10, "1.05493228026572453741445064", "1.05493228026572453741445065"),
            (16, "1.07137426025323158256672804", "1.07137426025323158256672805"),
            (32, "1.07921957514654497545253967", "1.07921957514654497545253968"),
            (64, "1.08117486202671363457637263", "1.08117486202671363457637264"),
            (128, "1.08166330605007786109762278", "1.08166330605007786109762279"),
            (1024, "1.08182354382476735980570822", "1.08182354382476735980570823"),
        ):
            theta = 2*arb.pi()/n
            bound = enclosure(low, high, lambda t: mode(t, theta))
            assert previous < bound and mode(bound, theta, "parameter") > 0
            assert mode(bound, arb.pi()) > 0
            if n >= 6:
                quartic = lattice_sum(bound, (lambda j: (1-(j*theta).cos())**2, 4, 0),
                                      "fourth")/8
                assert quartic < 0
            for m in range(2, n//2):
                assert mode(bound, m*theta) > 0
            previous = bound
            print("t_"+str(n)+":", bound)
        for n in (6, 12):
            roots = [root_scan(2*arb.pi()*m/n) for m in range(1, n//2)]
            assert all(a > b for a, b in zip(roots, roots[1:]))
        limit = enclosure("1.08182608715035840872943982",
                          "1.08182608715035840872943983", mode)
        slope = mode(limit, kind="parameter")
        z_slope = lattice_sum(limit, (lambda j: arb(j*j*(j*j-1))/6, 1, 4))
        d_fourth = lattice_sum(limit, (lambda j: -arb(j**4)/24, 1, 4))
        assert previous < limit < sd/16 and slope > 0 and z_slope < 0 and d_fourth > 0
        assert (d_fourth+z_slope/4).contains(0)
        cubic = 2*limit*slope
        assert cubic > 0
        coef = -2*arb.pi()**2*z_slope/slope
        assert arb("2.66686802619") < coef < arb("2.66686802620")
        print("t_infty:", limit, "D quartic:", d_fourth, "Hessian quartic:", 4*d_fourth)
        print("finite-size coefficient:", coef, "critical cubic strain moment:", cubic)
        for width in (16, 32, 64, 128, 256, 512, 1024):
            change = critical_wave(limit, width)
            assert change > 0 if width < 64 else change < 0
            print(f"critical compact wave, width {width}:", change)


if __name__ == "__main__":
    certify()
