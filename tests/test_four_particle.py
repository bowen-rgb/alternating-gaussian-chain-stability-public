import unittest

import mpmath as mp

from src.certify import certify_bounds
from src.gaussian import hessian, kernel, fourier_gap


class FourParticleTests(unittest.TestCase):
    def test_exact_certificates(self):
        certify_bounds()

    def test_matrix_diagonalization_against_fourier_series(self):
        with mp.workdps(50):
            uniform = [mp.mpf(i)/4 for i in range(4)]
            for s in (8, 14, 18, 22):
                eigenvalues = mp.eigsy(hessian(s, uniform), eigvals_only=True)
                gap = fourier_gap(s)
                reference = sorted([0, gap, gap, 2*kernel(s, mp.mpf(1)/4, 2)])
                for actual, expected in zip(eigenvalues, reference, strict=True):
                    self.assertLess(abs(actual - expected), mp.mpf("1e-44"))
