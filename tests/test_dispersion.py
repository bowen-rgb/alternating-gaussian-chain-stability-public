import unittest

import mpmath as mp

from src.certify_dispersion import certify_thresholds
from src.dispersion import poisson_symbol, quartic, symbol, threshold
from src.gaussian import energy, hessian


class DispersionTests(unittest.TestCase):
    def test_rational_certificates(self):
        certify_thresholds()

    def test_symbol_representations(self):
        with mp.workdps(55):
            for t in map(mp.mpf, (".21", ".8", "1.08", "2.1")):
                for theta in (mp.pi/3, mp.pi/2, mp.pi*mp.mpf(".78"), mp.pi):
                    self.assertLess(abs(symbol(t, theta)-poisson_symbol(t, theta)),
                                    mp.mpf("1e-47"))

    def test_hessian_against_lattice_symbol(self):
        with mp.workdps(50):
            t = mp.mpf("1.04")
            for n in (6, 8):
                uniform = [mp.mpf(j)/n for j in range(n)]
                actual = mp.eigsy(hessian(t*n*n, uniform), eigvals_only=True)
                expected = sorted(4*n*symbol(t, 2*mp.pi*m/n) for m in range(n))
                for eigenvalue, reference in zip(actual, expected, strict=True):
                    self.assertLess(abs(eigenvalue-reference), mp.mpf("1e-44"))

    def test_examples_of_finite_critical_quartic_descent(self):
        with mp.workdps(50):
            limit = threshold()
            for n in (6, 8, 16, 64):
                root = threshold(n)
                self.assertLess(root, limit)
                self.assertLess(quartic(root, n), 0)
                self.assertLess(abs(symbol(root, 2*mp.pi/n)), mp.mpf("1e-45"))

    def test_individual_modes_cross_below_and_above_the_overlap(self):
        with mp.workdps(50):
            roots = []
            for fraction in (".25", ".5", ".75", ".875", ".99"):
                theta = mp.pi * mp.mpf(fraction)
                lo, hi = mp.mpf(".1"), mp.mpf("1.2")
                self.assertLess(poisson_symbol(lo, theta), 0)
                self.assertGreater(poisson_symbol(hi, theta), 0)
                for _ in range(55):
                    mid = (lo + hi) / 2
                    if poisson_symbol(mid, theta) > 0:
                        hi = mid
                    else:
                        lo = mid
                roots.append((lo+hi)/2)
            self.assertEqual(roots, sorted(roots, reverse=True))
            self.assertGreater(roots[0], mp.mpf(".8"))
            self.assertLess(roots[-1], mp.mpf(".8"))

    def test_finite_critical_quartic_against_direct_pair_energy(self):
        with mp.workdps(55):
            n = 6
            t = threshold(n)
            epsilon = mp.mpf("1e-5")
            uniform = [mp.mpf(j)/n for j in range(n)]
            disturbed = [(j+epsilon*mp.cos(j*2*mp.pi/n))/n for j in range(n)]
            direct = (energy(t*n*n, disturbed) - energy(t*n*n, uniform))/epsilon**4
            self.assertLess(abs(direct-quartic(t, n)), mp.mpf("1e-8"))
