"""Compute finite-period thresholds and their long-wave limit."""
import mpmath as mp


def weight(t, j):
    return (4*t*t*j*j - 2*t)*mp.exp(-t*j*j)


def symbol(t, theta):
    return mp.fsum((-1)**(j+1)*weight(t, j)*(1-mp.cos(j*theta))
                   for j in range(1, 28))


def poisson_symbol(t, theta):
    def alias_sum(y):
        return mp.fsum((k+y)**2*mp.exp(-mp.pi**2*(k+y)**2/t)
                       for k in range(-18, 19))
    y = mp.mpf(1)/2-theta/(2*mp.pi)
    return 2*mp.pi**2*mp.sqrt(mp.pi/t)*(alias_sum(mp.mpf(1)/2)-alias_sum(y))


def divided_symbol(t, theta):
    return mp.fsum((-1)**(j+1)*weight(t, j) *
                   ((mp.sin(j*theta/2)/mp.sin(theta/2))**2 if theta else j*j)
                   for j in range(1, 28))


def threshold(period=None):
    theta = 2*mp.pi/period if period else 0
    return mp.findroot(lambda t: divided_symbol(t, theta), (mp.mpf(".9"), mp.mpf("1.2")))


def quartic(t, period):
    theta = 2*mp.pi/period
    return mp.fsum((-1)**(j+1)*4*t*t*(4*t*t*j**4-12*t*j*j+3)
                   * mp.exp(-t*j*j)*(1-mp.cos(j*theta))**2
                   for j in range(1, 28))/8


def main():
    mp.mp.dps = 55
    limit = threshold()
    slope = mp.diff(lambda t: divided_symbol(t, 0), limit)
    z_slope = mp.fsum((-1)**(j+1)*weight(limit, j)*j*j*(j*j-1)/6
                      for j in range(1, 28))
    coef = -2*mp.pi**2*z_slope/slope
    print("N, threshold in unit-gap coordinates, N^2 times the difference from the limit")
    for period in (4, 6, 8, 10, 16, 32, 64, 128, 1024):
        root = threshold(period)
        print(period, mp.nstr(root, 29), mp.nstr(period**2*(limit-root), 13))
    print("limit:", mp.nstr(limit, 42))
    print("N^-2 coefficient:", mp.nstr(coef, 28))
    print("quartic coefficient for N=6:", mp.nstr(quartic(threshold(6), 6), 20))


if __name__ == "__main__":
    main()
