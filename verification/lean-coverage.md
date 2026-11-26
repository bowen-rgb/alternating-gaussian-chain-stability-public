# Lean 定理覆盖表

使用 Lean 4.28.0、Lake 5.0.0 与固定 Mathlib v4.28.0。核心清单和原始输出逐名匹配。允许的逻辑公理为 propext、Classical.choice 和 Quot.sound。[预期清单](../lean/audit-expected.txt) · [原始输出](lean-axioms.txt)

| 课题 | 已通过 Lean 的主要定理 | 解析证明覆盖的其余部分 |
| --- | --- | --- |
| 实际能量和四粒子 Hessian | energy_translate、image_series_summable、uniform_four_stationary、four_gaussian_second_derivative、modes_span、positive_form | 任意偶数周期 Hessian 的完整离散 Fourier 对角化 |
| 四粒子临界值 | fourHessianGap_existsUnique、critical_nome_range、spectral_positive_above、spectral_negative_below | 认证小数以 Arb 和有理数证书给出 |
| 严格局部极小 | four_strict_local_min_above，从实际 Hessian 正定到去平移后的严格能量不等式 |  |
| 临界非线性下降 | gaussianJet_iteratedDeriv、energyLine_iteratedDeriv、four_critical_fourth_derivative、four_critical_quartic_negative、four_critical_taylor、four_critical_arbitrarily_small_descent | Lean 使用正向小振幅的五阶 Lagrange 余项。解析证明还给出双侧偶展开及六阶误差量级 |
| 严格亚稳态 | four_trial_gap_formula、metastableTrial_ordered、four_trial_better、four_strict_metastability_above_threshold 证明 \(s_c<s\le16\) | 基于固定竞争构型的另一充分区间一直到 \(\pi^2/\log(5/3)\) |
| 偶极比较 | four_dipole_gap_fourier、four_dipole_crossing_existsUnique、four_dipole_gap_positive_below、four_strict_metastability_until_dipole 证明 \(s_c<s<s_d\) | 全局相变另有独立工作，见相关工作说明 |
| Chebyshev 与关键级数界 | dividedChebyshev_fejer、dividedChebyshev_derivative_bound、dispersion_chebyshev、dividedDispersion_long_wave、dividedDispersion_summable、geometric_ratio_tail、oddFourierMajorant_tail | 低参数 Poisson 像和界以及全部高阶临界角尾界 |
| \(K\) 单调性和临界模态 | normalizedDispersion_eq、normalizedDispersion_strictAnti、normalizedDispersion_strictMono、first_mode_root_unique、first_mode_critical_angles、first_mode_threshold_order、first_mode_threshold_lt_long_wave、long_wave_root_unique、first_mode_threshold_tendsto | 低参数单模态分类，阈值收敛的精确 \(N^{-2}\) 展开 |
| 无限链 | 共享色散长波延拓和长波根 | 紧支撑能量、统一应变控制、临界紧支撑非线性下降及块拼接 |

对应的 CI 脚本还拒绝出现 sorry、admit、native_decide 和自定义公理声明。
