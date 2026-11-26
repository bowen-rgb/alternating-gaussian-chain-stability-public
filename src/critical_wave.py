"""Illustrate infinite-chain critical descent with finite-support profiles."""
from math import exp, expm1, fsum, sqrt

import mpmath as mp

from src.dispersion import threshold


def primitive(x):
    """Integral of 140*x^3*(1-x)^3 on [0,1], extended by constants."""
    if x <= 0:
        return 0.0
    if x >= 1:
        return 1.0
    return x**4*(35+x*(-84+x*(70-20*x)))


def wave_energy(t, width):
    amplitude = width**(-.75)
    cutoff = 12
    profile = [amplitude*(-primitive(2*i/width)+primitive(i/width-2))
               for i in range(3*width+1)]
    u = [0.0]*cutoff + profile + [0.0]*cutoff
    changes = []
    for j in range(1, cutoff+1):
        delta = (u[i+j]-u[i] for i in range(len(u)-j))
        # Linear terms sum to zero. Cancel them before summing the small differences.
        residual = fsum(expm1(-t*d*(2*j+d))+2*t*j*d for d in delta)
        changes.append(2*(-1)**(j+1)*exp(-t*j*j)*residual)
    return sqrt(fsum(value*value for value in profile)), fsum(changes)


def main():
    with mp.workdps(55):
        t = float(threshold())
    print("profile width, displacement l2 norm, total energy change (floating point)")
    for width in (16, 32, 64, 128, 256, 512, 1024):
        norm, change = wave_energy(t, width)
        print(width, f"{norm:.10g}", f"{change:.10g}")


if __name__ == "__main__":
    main()
