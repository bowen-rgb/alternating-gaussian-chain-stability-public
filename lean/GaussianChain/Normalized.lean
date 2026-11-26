import GaussianChain.Fejer
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.Polynomial

open scoped BigOperators
open Set Polynomial Polynomial.Chebyshev

namespace GaussianChain

private noncomputable def Q : ℝ := 9/20

private theorem Q_pos : 0 < Q := by norm_num [Q]
private theorem Q_lt_one : Q < 1 := by norm_num [Q]

private theorem exp_minus_lower_parameter : Real.exp (-(4/5 : ℝ)) < Q := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 4/5) 6
  norm_num [Finset.sum_range_succ] at h
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) Q_pos]
  norm_num [Q]
  linarith

noncomputable def weightRatio (j : ℝ) (t : ℝ) : ℝ :=
  ((2*t*j^2-1)/(8*t-1))*Real.exp (-(j^2-4)*t)

private theorem weightRatio_upper {j t : ℝ} (hj : 3 ≤ j) (ht : 4/5 ≤ t) :
    0 ≤ weightRatio j t ∧ weightRatio j t ≤ (3/10)*j^2*Real.exp (-(j^2-4)*t) := by
  have hj2 : 9 ≤ j^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hj) (show 0 ≤ j+3 by linarith)]
  have ht0 : 0 < t := by linarith
  have hden : 0 < 8*t-1 := by linarith
  have hnum : 0 ≤ 2*t*j^2-1 := by
    nlinarith [mul_nonneg ht0.le (sub_nonneg.mpr hj2)]
  unfold weightRatio
  refine ⟨mul_nonneg (div_nonneg hnum hden.le) (Real.exp_pos _).le, ?_⟩
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  apply (div_le_iff₀ hden).2
  have h : 0 ≤ ((2/5 : ℝ)*t-3/10)*j^2 := by
    exact mul_nonneg (by linarith) (sq_nonneg _)
  nlinarith

private theorem exp_lattice_bound (n : ℕ) {t : ℝ} (ht : 4/5 ≤ t) :
    Real.exp (-(((n : ℝ)+3)^2-4)*t) ≤ Q^((n+3)^2-4) := by
  have hn : 0 ≤ ((n : ℝ)+3)^2-4 := by
    nlinarith [show (0:ℝ) ≤ n by positivity, sq_nonneg (n : ℝ)]
  have hc : (((n+3)^2-4 : ℕ) : ℝ) = ((n : ℝ)+3)^2-4 := by
    have hx : 4 ≤ (n+3)^2 := by
      have hy : 2 ≤ n+3 := by omega
      exact pow_le_pow_left' hy 2
    rw [Nat.cast_sub hx]
    push_cast
    rfl
  calc
    _ ≤ Real.exp (-(((n : ℝ)+3)^2-4)*(4/5)) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hn (sub_nonneg.mpr ht)])
    _ = Real.exp (-(4/5):ℝ)^((n+3)^2-4) := by
      rw [← Real.exp_nat_mul, hc]
      congr 1
      ring
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le exp_minus_lower_parameter.le _

private theorem weightRatio_lattice_bound (n : ℕ) {t : ℝ} (ht : 4/5 ≤ t) :
    0 ≤ weightRatio ((n : ℝ)+3) t ∧
      weightRatio ((n : ℝ)+3) t ≤ (3/10)*((n : ℝ)+3)^2 * Q^((n+3)^2-4) := by
  have h := weightRatio_upper (show 3 ≤ (n : ℝ)+3 by linarith [show (0:ℝ) ≤ n by positivity]) ht
  exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_left (exp_lattice_bound n ht) (by positivity))⟩

private noncomputable def momentTail (d : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ)+3)^4 * (((n : ℝ)+3)^2-d) * Q^((n+3)^2-4)

private theorem momentTail_bound (d C : ℝ) (hd : d = 1 ∨ d = 4)
    (hC : (4/3 : ℝ)^4*((16-d)/(9-d)) ≤ C) (hC0 : 0 ≤ C)
    (hC1 : C*Q^7 < 1) :
    Summable (momentTail d) ∧ (∑' n, momentTail d n) ≤ 81*(9-d)*Q^5/(1-C*Q^7) := by
  have hd4 : d ≤ 4 := by rcases hd with rfl | rfl <;> norm_num
  have hQ : 0 ≤ Q := Q_pos.le
  have h0 (j : ℝ) (hj : 3 ≤ j) : 0 ≤ j^2-d := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hj) (show 0 ≤ j+3 by linarith)]
  have hM (n : ℕ) : 0 ≤ momentTail d n := by
    unfold momentTail
    have h := h0 ((n : ℝ)+3) (by linarith [show (0:ℝ) ≤ n by positivity])
    positivity
  have hstep (n : ℕ) : momentTail d (n+1) ≤ (C*Q^7)*momentTail d n := by
    let j : ℝ := (n : ℝ)+3
    have hj : 3 ≤ j := by dsimp [j]; linarith [show (0:ℝ) ≤ n by positivity]
    have hA : (j+1)^4 ≤ (4/3)^4*j^4 := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by linarith)
      linarith
    have hB : (j+1)^2-d ≤ ((16-d)/(9-d))*(j^2-d) := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ (show 0 < 9-d by linarith)).mpr
      rcases hd with rfl | rfl
      · nlinarith [mul_nonneg (sub_nonneg.mpr hj) (show 0 ≤ 7*j+5 by linarith)]
      · nlinarith [mul_nonneg (sub_nonneg.mpr hj) (show 0 ≤ 7*j+11 by linarith)]
    have hp : (j+1)^4*((j+1)^2-d) ≤ C*(j^4*(j^2-d)) := by
      calc
        _ ≤ ((4/3)^4*j^4)*(((16-d)/(9-d))*(j^2-d)) :=
          mul_le_mul hA hB (h0 _ (by linarith)) (by positivity)
        _ = ((4/3)^4*((16-d)/(9-d)))*(j^4*(j^2-d)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hC (mul_nonneg (by positivity) (h0 j hj))
    have he : (n+1+3)^2-4 = ((n+3)^2-4)+7+2*n := by
      have h1 : (n+1+3)^2 = (n+3)^2+7+2*n := by ring
      have h2 : 4 ≤ (n+3)^2 := by
        have h3 : 2 ≤ n+3 := by omega
        exact pow_le_pow_left' h3 2
      omega
    have hpow : Q^((n+1+3)^2-4) ≤ Q^((n+3)^2-4)*Q^7 := by
      rw [he, pow_add, pow_add]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hQ Q_lt_one.le)
    unfold momentTail
    push_cast
    rw [show (n : ℝ)+1+3 = j+1 by dsimp [j]; ring]
    change (j+1)^4*((j+1)^2-d)*Q^((n+1+3)^2-4) ≤
      (C*Q^7)*(j^4*(j^2-d)*Q^((n+3)^2-4))
    calc
      _ ≤ (C*(j^4*(j^2-d)))*(Q^((n+3)^2-4)*Q^7) :=
        mul_le_mul hp hpow (by positivity) (mul_nonneg hC0 (mul_nonneg (by positivity) (h0 j hj)))
      _ = _ := by ring
  have h := geometric_ratio_tail (momentTail d) (C*Q^7) (by positivity) hC1 hM hstep
  norm_num [momentTail] at h
  exact h

private theorem angular_majorant :
    Summable (fun n => momentTail 1 n / 20) ∧ (∑' n, momentTail 1 n / 20) < 2 := by
  have h := momentTail_bound 1 6 (Or.inl rfl) (by norm_num) (by norm_num) (by norm_num [Q])
  refine ⟨h.1.div_const _, ?_⟩
  rw [tsum_div_const]
  have h0 := div_le_div_of_nonneg_right h.2 (show (0:ℝ) ≤ 20 by norm_num)
  exact h0.trans_lt (by norm_num [Q])

private noncomputable def tailTerm (t z : ℝ) (n : ℕ) : ℝ :=
  (-1 : ℝ)^n * weightRatio ((n : ℝ)+3) t * (dividedChebyshev (n+3)).eval z

noncomputable def normalizedDispersion (t z : ℝ) : ℝ :=
  weightRatio 1 t - 2*(1+z) + ∑' n, tailTerm t z n

private theorem tailTerm_bound (n : ℕ) {t z : ℝ} (ht : 4/5 ≤ t) (hz : z ∈ Icc (-1) 1) :
    ‖tailTerm t z n‖ ≤ momentTail 1 n / 20 := by
  obtain ⟨hw0, hw⟩ := weightRatio_lattice_bound n ht
  obtain ⟨hp0, hp⟩ := dividedChebyshev_bounds (n+3) hz
  push_cast at hp
  rw [Real.norm_eq_abs]
  unfold tailTerm
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hw0, abs_of_nonneg hp0]
  have h := mul_le_mul hw hp hp0 (mul_nonneg (by positivity) (pow_nonneg Q_pos.le _))
  refine h.trans ?_
  unfold momentTail
  have hn : (9:ℝ) ≤ ((n : ℝ)+3)^2 := by
    nlinarith [sq_nonneg (n : ℝ), show (0:ℝ) ≤ n by positivity]
  have hn' : 0 ≤ (((n : ℝ)+3)^2-1)/20 - 3/10 := by linarith
  have hx := mul_nonneg hn' (show 0 ≤ ((n : ℝ)+3)^4 * Q^((n+3)^2-4) from
    mul_nonneg (by positivity) (pow_nonneg Q_pos.le _))
  linarith [show ((3/10)*((n : ℝ)+3)^2*Q^((n+3)^2-4))*((n : ℝ)+3)^2 =
    (3/10)*(((n : ℝ)+3)^4*Q^((n+3)^2-4)) by ring,
    show (((n : ℝ)+3)^2-1)/20*(((n : ℝ)+3)^4*Q^((n+3)^2-4)) =
    ((n : ℝ)+3)^4*(((n : ℝ)+3)^2-1)*Q^((n+3)^2-4)/20 by ring]

theorem normalizedDispersion_continuousOn_angle {t : ℝ} (ht : 4/5 ≤ t) :
    ContinuousOn (normalizedDispersion t) (Icc (-1) 1) := by
  have hc : ContinuousOn (fun z => ∑' n, tailTerm t z n) (Icc (-1) 1) := by
    refine continuousOn_tsum (fun n => ?_) angular_majorant.1 (fun n z hz => tailTerm_bound n ht hz)
    exact (continuous_const.mul (dividedChebyshev (n+3)).continuous).continuousOn
  exact (continuousOn_const.sub (continuousOn_const.mul
    (continuousOn_const.add continuousOn_id))).add hc

theorem normalizedDispersion_strictAnti {t : ℝ} (ht : 4/5 ≤ t) :
    StrictAntiOn (normalizedDispersion t) (Icc (-1) 1) := by
  let g : ℕ → ℝ → ℝ := fun n z => tailTerm t z n
  let derivG : ℕ → ℝ → ℝ := fun n z => (-1 : ℝ)^n * weightRatio ((n : ℝ)+3) t *
    (dividedChebyshev (n+3)).derivative.eval z
  have hc : ContinuousOn (fun z => ∑' n, g n z) (Icc (-1) 1) := by
    refine continuousOn_tsum (fun n => ?_) angular_majorant.1 (fun n z hz => tailTerm_bound n ht hz)
    exact (continuous_const.mul (dividedChebyshev (n+3)).continuous).continuousOn
  have hD (n : ℕ) (z : ℝ) : HasDerivAt (g n) (derivG n z) z :=
    ((dividedChebyshev (n+3)).hasDerivAt z).const_mul _
  have hbound (n : ℕ) (z : ℝ) (hz : z ∈ Ioo (-1) 1) :
      ‖derivG n z‖ ≤ momentTail 1 n / 20 := by
    obtain ⟨hw0, hw⟩ := weightRatio_lattice_bound n ht
    have hp := dividedChebyshev_derivative_bound (n+3) hz
    push_cast at hp
    rw [Real.norm_eq_abs]
    unfold derivG
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hw0]
    have hm := mul_le_mul hw hp (abs_nonneg _) (mul_nonneg (by positivity) (pow_nonneg Q_pos.le _))
    exact hm.trans_eq (by unfold momentTail; ring)
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · unfold normalizedDispersion
    exact (continuousOn_const.sub (continuousOn_const.mul
      (continuousOn_const.add continuousOn_id))).add hc
  · intro z hz
    rw [interior_Icc] at hz
    have hsum := Summable.of_norm_bounded angular_majorant.1 (fun n => tailTerm_bound n ht
      (show (0:ℝ) ∈ Icc (-1) 1 by norm_num))
    have hd := hasDerivAt_tsum_of_isPreconnected angular_majorant.1 isOpen_Ioo
      (convex_Ioo (-1:ℝ) 1).isPreconnected (fun n y _ => hD n y) hbound
      (show (0:ℝ) ∈ Ioo (-1) 1 by norm_num) hsum hz
    have hd' : HasDerivAt (normalizedDispersion t) (-2 + ∑' n, derivG n z) z := by
      have h := (hasDerivAt_const z (weightRatio 1 t)).sub
        (((hasDerivAt_id z).const_add 1).const_mul 2)
      convert h.add hd using 1
      norm_num
    rw [hd'.deriv]
    have hs := (Summable.of_norm_bounded angular_majorant.1 (fun n => hbound n z hz)).norm
    have hle := hs.tsum_le_tsum (fun n => hbound n z hz) angular_majorant.1
    have htotal : (∑' n, derivG n z) ≤ ∑' n, ‖derivG n z‖ := by
      exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs)
    linarith [angular_majorant.2]


theorem weightRatio_eq_div {j t : ℝ} (ht : 4/5 ≤ t) :
    weightRatio j t = gaussianSecond t j / gaussianSecond t 2 := by
  have ht0 : 0 < t := by linarith
  have hden : 0 < 8*t-1 := by linarith
  have hex : Real.exp (-(j^2-4)*t) =
      Real.exp (-t*j^2) / Real.exp (-t*(2:ℝ)^2) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  unfold weightRatio gaussianSecond gaussian
  rw [hex]
  field_simp [ht0.ne', hden.ne']
  ring

private theorem dividedChebyshev_two (z : ℝ) :
    (dividedChebyshev 2).eval z = 2*(1+z) := by
  have hpoly : dividedChebyshev 2 = 2*(1+X) := by
    have h := dividedChebyshev_mul 2
    have hn : (X-C (1:ℝ)) ≠ 0 := X_sub_C_ne_zero _
    apply mul_left_cancel₀ hn
    rw [h]
    norm_num [T_two]
    ring
  simp [hpoly]

theorem normalizedDispersion_eq {t z : ℝ} (ht : 4/5 ≤ t) (hz : z ∈ Icc (-1) 1) :
    normalizedDispersion t z = dividedDispersion t z / gaussianSecond t 2 := by
  have hw : 0 < gaussianSecond t 2 := by
    unfold gaussianSecond gaussian
    have h : 0 < 2*t*(8*t-1) := mul_pos (by linarith) (by linarith)
    exact mul_pos (by norm_num; nlinarith) (Real.exp_pos _)
  unfold dividedDispersion
  rw [← (dividedDispersion_summable (by linarith) hz).sum_add_tsum_nat_add 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    one_mul, latticeWeight, Nat.cast_zero, Nat.cast_one, zero_add]
  rw [dividedChebyshev_one, eval_one, mul_one]
  norm_num only [Nat.reduceAdd, dividedChebyshev_two, neg_mul, one_mul]
  rw [add_div, add_div, neg_div, show gaussianSecond t 2 * (2*(1+z)) /
    gaussianSecond t 2 = 2*(1+z) by field_simp [hw.ne']]
  rw [← weightRatio_eq_div ht, ← tsum_div_const]
  unfold normalizedDispersion
  rw [sub_eq_add_neg]
  congr 1
  apply tsum_congr
  intro n
  have hcast : ((n+2 : ℕ) : ℝ)+1 = (n : ℝ)+3 := by push_cast; ring
  rw [hcast, tailTerm, weightRatio_eq_div ht, show n+2+1 = n+3 by omega, pow_add]
  norm_num
  ring



private noncomputable def weightRatioDerivative (j t : ℝ) : ℝ :=
  -(j^2-4) * (1+2/((8*t-1)*(2*t*j^2-1))) * weightRatio j t

private theorem weightRatio_hasDerivAt (j t : ℝ) (ht : 8*t-1 ≠ 0) (hj : 2*t*j^2-1 ≠ 0) :
    HasDerivAt (weightRatio j) (weightRatioDerivative j t) t := by
  have h1 := (((hasDerivAt_id t).const_mul 2).mul_const (j^2)).sub_const 1
  have h2 := ((hasDerivAt_id t).const_mul 8).sub_const 1
  have h3 := (((hasDerivAt_id t).const_mul (-(j^2-4)))).exp
  have h := (h1.div h2 ht).mul h3
  convert h using 1
  unfold weightRatioDerivative weightRatio
  simp only [id_eq, Pi.div_apply, mul_one]
  rcases eq_or_ne (j^2) 4 with hj4 | hj4
  · simp [hj4]
    ring
  · set A : ℝ := 2*t*j^2-1
    set B : ℝ := 8*t-1
    have hnum : 2*j^2*B-A*8 = -2*(j^2-4) := by
      dsimp [A, B]
      ring
    rw [hnum]
    field_simp [ht, hj]
    ring

private theorem ratio_factor_bound {j t : ℝ} (hj : 3 ≤ j) (ht : 4/5 ≤ t) :
    0 < 1+2/((8*t-1)*(2*t*j^2-1)) ∧ 1+2/((8*t-1)*(2*t*j^2-1)) ≤ 31/30 := by
  have hden₁ : 27/5 ≤ 8*t-1 := by linarith
  have hj2 : 9 ≤ j^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hj) (show 0 ≤ j+3 by linarith)]
  have hden₂ : 67/5 ≤ 2*t*j^2-1 := by
    nlinarith [mul_nonneg (show 0 ≤ t by linarith) (sub_nonneg.mpr hj2)]
  have hp : (60:ℝ) ≤ (8*t-1)*(2*t*j^2-1) := by
    have h := mul_le_mul hden₁ hden₂ (by norm_num) (by linarith : 0 ≤ 8*t-1)
    linarith
  have hp0 : 0 < (8*t-1)*(2*t*j^2-1) := by linarith
  refine ⟨by positivity, ?_⟩
  have h := (div_le_iff₀ hp0).2 (show (2:ℝ) ≤ (1/30)*((8*t-1)*(2*t*j^2-1)) by linarith)
  linarith

private theorem parameter_majorant :
    Summable (fun n => (31/100 : ℝ)*momentTail 4 n) ∧
      (∑' n, (31/100 : ℝ)*momentTail 4 n) < 3 := by
  have h := momentTail_bound 4 8 (Or.inr rfl) (by norm_num) (by norm_num) (by norm_num [Q])
  refine ⟨h.1.mul_left _, ?_⟩
  rw [tsum_mul_left]
  have h0 := mul_le_mul_of_nonneg_left h.2 (show (0:ℝ) ≤ 31/100 by norm_num)
  exact h0.trans_lt (by norm_num [Q])

private theorem weightRatio_one_derivative_gt {t : ℝ} (ht : 4/5 ≤ t) :
    3 < weightRatioDerivative 1 t := by
  have hden : 0 < 8*t-1 := by linarith
  have hnum : 0 < 2*t-1 := by linarith
  have hratio : (1/9:ℝ) ≤ (2*t-1)/(8*t-1) := (le_div_iff₀ hden).mpr (by linarith)
  have hex : (9:ℝ) < Real.exp (12/5) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 12/5) 5
    norm_num [Finset.sum_range_succ] at h
    linarith
  have hex' : Real.exp (12/5) ≤ Real.exp (3*t) := Real.exp_le_exp.mpr (by linarith)
  have hw : 1 < weightRatio 1 t := by
    unfold weightRatio
    norm_num
    have h := mul_le_mul hratio hex' (Real.exp_pos _).le (by positivity)
    linarith
  unfold weightRatioDerivative
  norm_num
  have h : 1 ≤ (1:ℝ)+2/((8*t-1)*(2*t-1)) := by
    have hp : 0 ≤ (2:ℝ)/((8*t-1)*(2*t-1)) := by positivity
    linarith
  have h' := mul_le_mul_of_nonneg_right h (le_of_lt (show 0 < weightRatio 1 t by linarith))
  nlinarith

theorem normalizedDispersion_strictMono {z : ℝ} (hz : z ∈ Icc (-1) 1) :
    StrictMonoOn (fun t => normalizedDispersion t z) (Ici (4/5)) := by
  let g : ℕ → ℝ → ℝ := fun n t => tailTerm t z n
  let derivG : ℕ → ℝ → ℝ := fun n t => (-1 : ℝ)^n * weightRatioDerivative ((n : ℝ)+3) t *
    (dividedChebyshev (n+3)).eval z
  have hden {t : ℝ} (ht : 4/5 ≤ t) : 8*t-1 ≠ 0 := ne_of_gt (by linarith)
  have hnum {t : ℝ} (ht : 4/5 ≤ t) (n : ℕ) : 2*t*((n : ℝ)+3)^2-1 ≠ 0 := by
    have hn : 9 ≤ ((n : ℝ)+3)^2 := by
      nlinarith [sq_nonneg (n : ℝ), show (0:ℝ) ≤ n by positivity]
    exact ne_of_gt (by nlinarith [mul_nonneg (show 0 ≤ t by linarith) (sub_nonneg.mpr hn)])
  have hD (n : ℕ) (t : ℝ) (ht : 4/5 ≤ t) : HasDerivAt (g n) (derivG n t) t :=
    ((weightRatio_hasDerivAt _ _ (hden ht) (hnum ht n)).const_mul _).mul_const _
  have hD1 (t : ℝ) (ht : 4/5 ≤ t) : HasDerivAt (weightRatio 1) (weightRatioDerivative 1 t) t :=
    weightRatio_hasDerivAt _ _ (hden ht) (by norm_num; exact ne_of_gt (by linarith))
  have hbound (n : ℕ) (t : ℝ) (ht : 4/5 ≤ t) : ‖derivG n t‖ ≤ (31/100)*momentTail 4 n := by
    let j : ℝ := (n : ℝ)+3
    have hj : 3 ≤ j := by dsimp [j]; linarith [show (0:ℝ) ≤ n by positivity]
    have hj' : 0 ≤ j^2-4 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hj) (show 0 ≤ j+3 by linarith)]
    obtain ⟨hw0, hw⟩ := weightRatio_lattice_bound n ht
    obtain ⟨hF0, hF⟩ := ratio_factor_bound hj ht
    obtain ⟨hP0, hP⟩ := dividedChebyshev_bounds (n+3) hz
    push_cast at hP
    rw [Real.norm_eq_abs]
    unfold derivG weightRatioDerivative
    simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [abs_of_nonneg hP0, abs_of_nonneg hj', abs_of_nonneg hF0.le, abs_of_nonneg hw0]
    have hA := mul_le_mul_of_nonneg_left hF hj'
    have hB := mul_le_mul hA hw hw0 (mul_nonneg hj' (by norm_num : (0:ℝ) ≤ 31/30))
    have hC := mul_le_mul hB hP hP0
      (mul_nonneg (mul_nonneg hj' (by norm_num)) (mul_nonneg (by positivity) (pow_nonneg Q_pos.le _)))
    exact hC.trans_eq (by unfold momentTail; dsimp [j]; ring)
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · have hcont : ContinuousOn (fun t => ∑' n, g n t) (Ici (4/5)) :=
      continuousOn_tsum (fun n t ht => (hD n t ht).continuousAt.continuousWithinAt)
        angular_majorant.1 (fun n t ht => tailTerm_bound n ht hz)
    have h1 : ContinuousOn (weightRatio 1) (Ici (4/5)) :=
      fun t ht => (hD1 t ht).continuousAt.continuousWithinAt
    exact (h1.sub continuousOn_const).add hcont
  · intro t ht
    rw [interior_Ici] at ht
    have hsum := Summable.of_norm_bounded angular_majorant.1
      (fun n => tailTerm_bound n (show (4/5:ℝ) ≤ 1 by norm_num) hz)
    have hd := hasDerivAt_tsum_of_isPreconnected parameter_majorant.1 isOpen_Ioi
      (convex_Ioi (4/5:ℝ)).isPreconnected
      (fun n y hy => hD n y hy.le) (fun n y hy => hbound n y hy.le)
      (show (1:ℝ) ∈ Ioi (4/5) by norm_num) hsum ht
    have hd' : HasDerivAt (fun t => normalizedDispersion t z)
        (weightRatioDerivative 1 t + ∑' n, derivG n t) t := by
      simpa [normalizedDispersion, g] using ((hD1 t ht.le).sub_const (2*(1+z))).add hd
    rw [hd'.deriv]
    have hs := (Summable.of_norm_bounded parameter_majorant.1 (fun n => hbound n t ht.le)).norm
    have hle := hs.tsum_le_tsum (fun n => hbound n t ht.le) parameter_majorant.1
    have htotal : |∑' n, derivG n t| ≤ ∑' n, ‖derivG n t‖ := by
      simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs
    linarith [parameter_majorant.2, weightRatio_one_derivative_gt ht.le, neg_le_abs (∑' n, derivG n t)]



theorem normalizedDispersion_continuousOn {z : ℝ} (hz : z ∈ Icc (-1) 1) :
    ContinuousOn (fun t => normalizedDispersion t z) (Ici (4/5)) := by
  have hr (j : ℝ) : ContinuousOn (weightRatio j) (Ici (4/5)) := by
    have hnum : Continuous (fun t : ℝ => 2*t*j^2-1) := by fun_prop
    have hden : Continuous (fun t : ℝ => 8*t-1) := by fun_prop
    have hex : Continuous (fun t : ℝ => Real.exp (-(j^2-4)*t)) := by fun_prop
    exact (hnum.continuousOn.div hden.continuousOn (fun t ht => ne_of_gt
      (by have h : 4/5 ≤ t := ht; linarith))).mul hex.continuousOn
  have htail : ContinuousOn (fun t => ∑' n, tailTerm t z n) (Ici (4/5)) :=
    continuousOn_tsum
      (fun n => (continuousOn_const.mul (hr ((n : ℝ)+3))).mul continuousOn_const)
      angular_majorant.1 (fun n t ht => tailTerm_bound n ht hz)
  exact ((hr 1).sub continuousOn_const).add htail

private theorem normalized_tail_lt {t z : ℝ} (ht : 4/5 ≤ t) (hz : z ∈ Icc (-1) 1) :
    |∑' n, tailTerm t z n| < 31/50 := by
  have h := momentTail_bound 1 6 (Or.inl rfl) (by norm_num) (by norm_num) (by norm_num [Q])
  have hx := div_le_div_of_nonneg_right h.2 (show (0:ℝ) ≤ 20 by norm_num)
  have hs := (Summable.of_norm_bounded angular_majorant.1 (fun n => tailTerm_bound n ht hz)).norm
  have hsum := hs.tsum_le_tsum (fun n => tailTerm_bound n ht hz) angular_majorant.1
  rw [tsum_div_const] at hsum
  have habs : |∑' n, tailTerm t z n| ≤ ∑' n, ‖tailTerm t z n‖ := by
    simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs
  exact (habs.trans (hsum.trans hx)).trans_lt (by norm_num [Q])

theorem normalized_low_sign {z : ℝ} (hz : z ∈ Icc 0 1) :
    normalizedDispersion (4/5) z < 0 := by
  have htail := normalized_tail_lt (by norm_num : (4:ℝ)/5 ≤ 4/5)
    (show z ∈ Icc (-1) 1 from ⟨by linarith [hz.1], hz.2⟩)
  have he : Real.exp (12/5) < 49/4 := by
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp 1 ≤ 68/25 := by linarith
    have h3 : Real.exp (12/5)^2 < Real.exp 5 := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_lt_exp.mpr
      norm_num
    have h4 : Real.exp 5 = Real.exp 1^5 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h4] at h3
    have h5 : (Real.exp 1)^5 ≤ (68/25)^5 := pow_le_pow_left₀ (Real.exp_pos _).le h2 _
    have h6 : (68/25 : ℝ)^5 < (49/4)^2 := by norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) (h3.trans (h5.trans_lt h6))
  have hratio : weightRatio 1 (4/5) = Real.exp (12/5)/9 := by
    unfold weightRatio
    norm_num
    ring
  unfold normalizedDispersion
  rw [hratio]
  linarith [le_abs_self (∑' n, tailTerm (4/5) z n), hz.1]

private theorem normalized_high_sign {z : ℝ} (hz : z ∈ Icc (-1) 1) :
    0 < normalizedDispersion (6/5) z := by
  have htail := normalized_tail_lt (by norm_num : (4:ℝ)/5 ≤ 6/5) hz
  have he : (5:ℝ) < weightRatio 1 (6/5) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 18/5) 7
    norm_num [Finset.sum_range_succ] at h
    unfold weightRatio
    norm_num
    linarith
  unfold normalizedDispersion
  linarith [neg_le_abs (∑' n, tailTerm (6/5) z n), hz.2]

theorem normalized_threshold_existsUnique {z : ℝ} (hz : z ∈ Icc 0 1) :
    ∃! t, t ∈ Icc (4/5) (6/5) ∧ normalizedDispersion t z = 0 := by
  have hz' : z ∈ Icc (-1) 1 := ⟨by linarith [hz.1], hz.2⟩
  have hcont := (normalizedDispersion_continuousOn hz').mono
    (fun t ht => (ht : t ∈ Icc (4/5:ℝ) (6/5)).1)
  obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc
    (by norm_num : (4:ℝ)/5 ≤ 6/5) hcont
    ⟨(normalized_low_sign hz).le, (normalized_high_sign hz').le⟩
  refine ⟨t, ⟨ht, hzero⟩, fun u hu => ?_⟩
  exact (normalizedDispersion_strictMono hz').injOn hu.1.1 ht.1 (hu.2.trans hzero.symm)

theorem normalized_threshold_lt_of_angle_cos_lt {z₁ z₂ t₁ t₂ : ℝ}
    (hz₁ : z₁ ∈ Icc (-1) 1) (hz₂ : z₂ ∈ Icc (-1) 1) (hz : z₁ < z₂)
    (ht₁ : 4/5 ≤ t₁) (ht₂ : 4/5 ≤ t₂)
    (h₁ : normalizedDispersion t₁ z₁ = 0) (h₂ : normalizedDispersion t₂ z₂ = 0) :
    t₁ < t₂ := by
  have ht := normalizedDispersion_strictAnti ht₁ hz₁ hz₂ hz
  rw [h₁] at ht
  by_contra! h
  have hc := (normalizedDispersion_strictMono hz₂).monotoneOn ht₂ ht₁ h
  linarith

theorem gaussianSecond_two_pos {t : ℝ} (ht : 4/5 ≤ t) : 0 < gaussianSecond t 2 := by
  unfold gaussianSecond gaussian
  have h : 0 < 2*t*(8*t-1) := mul_pos (by linarith) (by linarith)
  exact mul_pos (by norm_num; nlinarith) (Real.exp_pos _)

theorem normalizedDispersion_times_weight {t z : ℝ} (ht : 4/5 ≤ t) (hz : z ∈ Icc (-1) 1) :
    normalizedDispersion t z * gaussianSecond t 2 = dividedDispersion t z :=
  (eq_div_iff (gaussianSecond_two_pos ht).ne').mp (normalizedDispersion_eq ht hz)

end GaussianChain
