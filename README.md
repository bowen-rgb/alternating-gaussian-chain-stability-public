# Alternating Gaussian Chain Stability

[![Research verification](https://github.com/bowen-rgb/alternating-gaussian-chain-stability-public/actions/workflows/verification.yml/badge.svg?branch=main)](https://github.com/bowen-rgb/alternating-gaussian-chain-stability-public/actions/workflows/verification.yml)

**Research contributor:** [bowen-rgb](https://github.com/bowen-rgb). OpenAI ChatGPT and OpenAI Codex assisted with problem formulation, derivations, code, Lean formalization, computational checks and research exposition.

This AI-assisted research has not yet undergone independent peer review.

## Research summary

For an ordered one-dimensional chain of alternating species with Gaussian interactions, the uniformly spaced state has a unique local stability threshold in every even cell with at least four sites. The nontranslation modes have strictly ordered crossings. At the finite-cell threshold, a fourth-order energy variation is strictly negative. At the infinite-chain threshold, the quadratic energy is nonnegative and has quartic dispersion, while compactly supported displacements of arbitrarily small displacement norm strictly decrease the energy through a cubic strain term. An explicit comparison with an antipodal dipole yields a sufficient interval of strict four-site metastability.

## 中文摘要

对一维有序交替高斯粒子链，每个至少含四个粒子的偶数周期都有唯一的局部稳定阈值，非平移模态的过零参数可严格排序。有限周期在自身临界点存在四阶降能方向。无限链在谱临界点的二次能量非负，长波色散为四阶，但可以构造位移范数任意小的紧支撑扰动，借助三阶应变项严格降低总能量。四粒子的对径偶极比较还给出严格亚稳态的充分区间。

## Results and sources

| Result | Evidence |
| --- | --- |
| Arbitrarily small compactly supported descent at the infinite critical point | [Analytical proof](proofs/infinite-chain.md#nonlinear-instability-at-the-infinite-threshold), [Arb examples](verification/arb-output.txt) and [figure](figures/critical-descent.svg) |
| Modal crossing classification and finite critical energy descent | [Modal crossings](proofs/mode-crossings.md) · [Even periods](proofs/even-periods.md) · [Modal threshold figure](figures/modal-thresholds.svg) |
| Four-site spectral root, negative quartic variation and strict metastability | [Four sites](proofs/four-particle.md) · [Dipole comparison](proofs/dipole-comparison.md) · [Energy comparison figure](figures/dipole-comparison.svg) |
| Threshold order, limit and inverse-square asymptotic | [Proof](proofs/even-periods.md#stability-threshold-and-its-limit) · [Threshold figure](figures/finite-period-limit.svg) · [Asymptotic figure](figures/inverse-square-convergence.svg) |

Related public work includes the parent repository's Gaussian counterexample and PR #4's long-wave spectral threshold, quartic dispersion and inverse-square correction. The compactly supported nonlinear descent concerns the actual energy at that threshold. PR #9 treats a global energy comparison. [Detailed overlap](references/overlap.md) · [Pinned source credits](references/upstream-records.md)

## Reproduce the checks

From the repository root with Python 3.12:

    python -m pip install -r requirements-verification.txt
    python -m unittest discover -s tests -v
    python -m src.symbolic
    python -m src.verify_arb

For the plots, install requirements-paper.txt and run python -m src.manuscript_figures. For Lean, run the following from the lean directory:

    lake exe cache get
    lake build
    lake env lean Audit.lean > axiom-audit.log
    python ../src/check_lean_audit.py audit-expected.txt axiom-audit.log

[Lean coverage](verification/lean-coverage.md) lists the machine-checked four-site results and dispersion lemmas. The proof of infinite-chain nonlinear descent is analytical. The Arb calculations certify numerical constants and selected examples.

## Citation

Cite the fixed research snapshot using GitHub contributor identifier **bowen-rgb**:

> bowen-rgb (research contributor). *Alternating Gaussian Chain Stability*. GitHub, commit 6b58a5c14086f2f6760d4dde25ed74fdea6ca190.

[Archived Git version](https://github.com/bowen-rgb/alternating-gaussian-chain-stability-public/tree/6b58a5c14086f2f6760d4dde25ed74fdea6ca190)
