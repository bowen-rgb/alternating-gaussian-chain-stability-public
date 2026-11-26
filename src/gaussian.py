"""Numerical reproduction using two representations of the Gaussian."""
import mpmath as mp


def kernel(s, x, derivative=0, cutoff=12):
    values = (x + k for k in range(-cutoff, cutoff + 1))
    if derivative == 2:
        return mp.fsum((4 * s**2 * y**2 - 2 * s) * mp.exp(-s * y**2) for y in values)
    if derivative != 0:
        raise ValueError("supported derivative orders are 0 and 2")
    return mp.fsum(mp.exp(-s * y**2) for y in values)


def energy(s, positions):
    size = len(positions)
    return 1 - mp.fsum(
        (-1)**(i + j) * kernel(s, x - y)
        for i, x in enumerate(positions) for j, y in enumerate(positions)
    ) / size


def hessian(s, positions):
    size = len(positions)
    matrix = mp.matrix(size)
    for i, x in enumerate(positions):
        for j, y in enumerate(positions):
            if i != j:
                matrix[i, j] = 2 * (-1)**(i + j) * kernel(s, x - y, 2) / size
        matrix[i, i] = -mp.fsum(matrix[i, j] for j in range(size) if i != j)
    return matrix


def fourier_gap(s):
    q = mp.exp(-mp.pi**2 / s)
    a = mp.fsum(n**2 * q**(n*n) for n in range(2, 51, 4))
    b = mp.fsum(n**2 * q**(n*n) for n in range(1, 52, 2))
    return 8 * mp.pi**2 * mp.sqrt(mp.pi / s) * (2 * a - b)


def dipole_energy(s):
    return 1 - (kernel(s, 0) - kernel(s, mp.mpf(1)/2)) / 2


def main():
    mp.mp.dps = 70
    uniform = [mp.mpf(i) / 4 for i in range(4)]
    trial = list(map(mp.mpf, ("0", ".49", ".50", ".51")))
    root = mp.findroot(fourier_gap, (14, 15))
    real_root = mp.findroot(lambda s: kernel(s, mp.mpf(1)/4, 2)
                            - kernel(s, mp.mpf(1)/2, 2), (14, 15))
    for name, value in (
        ("upstream curvature cutoff", mp.pi**2 / mp.log(4)),
        ("PR 1 infimum cutoff", mp.pi**2 / mp.log(3)),
        ("Fourier root", root),
        ("real-space root", real_root),
        ("sufficient metastability cutoff", mp.pi**2 / mp.log(mp.mpf(5)/3)),
        ("PR 1 trial crossing", mp.findroot(
            lambda s: energy(s, uniform) - dipole_energy(s), (21, 22))),
        ("uniform energy at 18", energy(18, uniform)),
        ("trial energy at 18", energy(18, trial)),
    ):
        print(name, mp.nstr(value, 40))
    for s in (14, root, 15, 16, 18, 19):
        a = kernel(s, mp.mpf(1)/4, 2)
        b = kernel(s, mp.mpf(1)/2, 2)
        print("s, a-b, 2a:", *(mp.nstr(value, 22) for value in (s, a-b, 2*a)))


if __name__ == "__main__":
    main()
