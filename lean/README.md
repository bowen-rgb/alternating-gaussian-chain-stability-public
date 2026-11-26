# Lean verification

Lean 4.28.0 and Mathlib v4.28.0 are pinned in the project and manifest. Run from this directory.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

On Windows, working from a short physical path avoids long Mathlib artifact paths. If the ProofWidgets archive extractor reports non-UTF-8 output, use Git for Windows' tar with LC_ALL=C before fetching the cache. The project files and package pins are identical in the short-path build.

The Lean sources define the image-sum model, establish its Poisson representation and two spatial derivatives, connect the real Gaussian energy's directional second derivative to the four-site matrix, and verify a spanning eigenbasis, positive quadratic form under the spectral sign conditions, the ordered trial, selected analytic bounds, and the existence, uniqueness and sign transition of the four-site spectral threshold. See the [theorem coverage report](../verification/lean-coverage.md) for model-specific results still awaiting formalization.
