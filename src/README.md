# Reproduction

From the repository root with Python 3.12:

```sh
python -m src.certify
python -m src.gaussian
python -m src.symbolic
python -m src.certify_dispersion
python -m src.dispersion
python -m src.critical_wave
python -m unittest discover -s tests -v
```

Both certificate commands need only the standard library. The numeric and symbolic commands use the versions listed in [requirements.txt](../requirements.txt). The Gaussian numerical driver computes in real space and in Fourier space at 70 decimal digits. The symbolic script checks the pair-energy expansion and all four Hessian modes.

The certificate uses exact rational arithmetic. It encloses π using Machin's identity, the exponential using an alternating Taylor series and outward-rounded repeated squaring, and the logarithm using the positive odd-power series in $y=(x-1)/(x+1)$. Each printed enclosure is checked using strict rational comparisons.

In the Fourier cutoff at 12, the unsigned coefficients of the omitted terms are bounded by $2n^2$. Their consecutive majorant ratio for $n\ge13$ is at most $2q^{27}$. In real space, for $|x|\le1$ and image indices of magnitude $n\ge M+1$, the kernel's absolute term is bounded by $e^{-s(n-1)^2}$. For the second derivative multiply that bound by $4s^2(n+1)^2+2s$. Each successive majorant ratio is bounded by $4e^{-s(2M+1)}$, which is below one for all certified inputs. The energy bounds sum those per-kernel errors with their directed-pair weights. The computed brackets for the unique spectral zero are independently certified in real and Fourier space. The dipole crossing certificate proves existence inside the printed interval via opposite endpoint signs. Its uniqueness follows from the linked analytic proof.

The lattice certificate forms the Chebyshev polynomial weight at the midpoint of an interval for the cosine. It propagates angular error with the uniform bound on its derivative in the proof. Beyond image index 12, the terms are bounded by $4t^2j^4e^{-tj^2}$ with consecutive ratio at most $2e^{-27t}$. The infinite limit and selected finite-period roots are certified with rational signs. The numerical lattice driver also estimates the coefficient of the inverse-square correction.

The critical-wave driver evaluates the compact two-lobe profile with a polynomial bump, truncating the pair separations at 12. Its floating-point wave energies illustrate the proof of nonlinear descent and the shrinking displacement norm.
