import GaussianChain.Fourier
import GaussianChain.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

open scoped BigOperators
open Polynomial Polynomial.Chebyshev

namespace GaussianChain

noncomputable def dividedChebyshev (j : ℕ) : ℝ[X] :=
  (T ℝ (j : ℤ) - 1) /ₘ (X - C 1)

theorem dividedChebyshev_mul (j : ℕ) :
    (X - C 1) * dividedChebyshev j = T ℝ (j : ℤ) - 1 := by
  have hm := monic_X_sub_C (1 : ℝ)
  have hd : (X - C (1 : ℝ)) ∣ T ℝ (j : ℤ) - 1 := by
    apply dvd_iff_isRoot.mpr
    simp [IsRoot, T_eval_one]
  have hz := (modByMonic_eq_zero_iff_dvd hm).mpr hd
  have h := modByMonic_add_div (T ℝ (j : ℤ) - 1) hm
  rw [hz, zero_add] at h
  exact h

theorem dividedChebyshev_cos (j : ℕ) (θ : ℝ) :
    (1 - Real.cos θ) * (dividedChebyshev j).eval (Real.cos θ) =
      1 - Real.cos (j * θ) := by
  have h := congrArg (eval (Real.cos θ)) (dividedChebyshev_mul j)
  simp [T_real_cos] at h
  linarith

theorem dividedChebyshev_at_one (j : ℕ) :
    (dividedChebyshev j).eval 1 = (j : ℝ)^2 := by
  have h := congrArg (fun p : ℝ[X] => p.derivative.eval 1) (dividedChebyshev_mul j)
  simpa [derivative_mul, derivative_T_eval_one] using h

noncomputable def latticeWeight (t : ℝ) (n : ℕ) : ℝ := gaussianSecond t (n+1)

noncomputable def dispersion (t θ : ℝ) : ℝ :=
  ∑' n : ℕ, (-1 : ℝ)^n * latticeWeight t n * (1 - Real.cos ((n+1 : ℕ) * θ))

noncomputable def dividedDispersion (t z : ℝ) : ℝ :=
  ∑' n : ℕ, (-1 : ℝ)^n * latticeWeight t n * (dividedChebyshev (n+1)).eval z

theorem dispersion_chebyshev (t θ : ℝ) :
    dispersion t θ = (1 - Real.cos θ) * dividedDispersion t (Real.cos θ) := by
  unfold dispersion dividedDispersion
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [← dividedChebyshev_cos (n+1) θ]
  ring

theorem dispersion_zero_angle (t : ℝ) : dispersion t 0 = 0 := by
  rw [dispersion_chebyshev]
  simp

theorem dividedDispersion_long_wave (t : ℝ) :
    dividedDispersion t 1 =
      ∑' n : ℕ, (-1 : ℝ)^n * latticeWeight t n * ((n+1 : ℕ) : ℝ)^2 := by
  unfold dividedDispersion
  simp only [dividedChebyshev_at_one]



theorem sin_nat_mul_bound (j : ℕ) (θ : ℝ) :
    |Real.sin (j * θ)| ≤ (j : ℝ) * |Real.sin θ| := by
  induction j with
  | zero => simp
  | succ j ih =>
    push_cast
    rw [add_mul, one_mul, Real.sin_add]
    calc
      _ ≤ |Real.sin (j*θ) * Real.cos θ| + |Real.cos (j*θ) * Real.sin θ| := abs_add_le _ _
      _ ≤ (j : ℝ)*|Real.sin θ| + |Real.sin θ| := by
        rw [abs_mul, abs_mul]
        apply add_le_add
        · exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans ih
        · exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
      _ = _ := by ring

theorem dividedChebyshev_bounds (j : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (-1) 1) :
    0 ≤ (dividedChebyshev j).eval z ∧ (dividedChebyshev j).eval z ≤ (j : ℝ)^2 := by
  rcases eq_or_lt_of_le hz.2 with rfl | hlt
  · rw [dividedChebyshev_at_one]
    exact ⟨sq_nonneg _, le_rfl⟩
  let θ := Real.arccos z
  have hcos : Real.cos θ = z := Real.cos_arccos hz.1 hz.2
  have he := dividedChebyshev_cos j θ
  rw [hcos] at he
  have hp : 0 < 1-z := sub_pos.mpr hlt
  have hpos : 0 ≤ 1-Real.cos (j*θ) := sub_nonneg.mpr (Real.cos_le_one _)
  refine ⟨nonneg_of_mul_nonneg_right (he ▸ hpos) hp, ?_⟩
  have hsin := sin_nat_mul_bound j (θ/2)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hsin 2
  rw [sq_abs, mul_pow, sq_abs, show (j : ℝ)*(θ/2) = (j*θ)/2 by ring] at hsq
  have hd (x : ℝ) : 1-Real.cos x = 2*(Real.sin (x/2))^2 := by
    nth_rw 1 [show x = 2*(x/2) by ring]
    rw [Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (x/2)]
  apply le_of_mul_le_mul_left _ hp
  rw [he, ← hcos, hd, hd]
  nlinarith

theorem dividedChebyshev_derivative_at_one (j : ℕ) :
    (dividedChebyshev j).derivative.eval 1 = (j : ℝ)^2 * ((j : ℝ)^2-1) / 6 := by
  have h := congrArg (fun p : ℝ[X] => p.derivative.derivative.eval 1) (dividedChebyshev_mul j)
  have ht := iterate_derivative_T_eval_one_eq_div (𝔽 := ℝ) (j : ℤ) 2
  norm_num [Function.iterate_succ_apply', Finset.prod_range_succ] at ht
  simp [derivative_mul, derivative_add] at h
  linarith

theorem lattice_dispersion_tail {t θ : ℝ} (ht : 0 < t) (m : ℕ) :
    let r := Real.exp (-t * (2*(m : ℝ)+3))
    |∑' n : ℕ, (-1 : ℝ)^(n+m) *
        gaussian t ((n+m : ℕ)+1) * (1-Real.cos (((n+m : ℕ)+1) * θ))| ≤
      2*gaussian t ((m : ℝ)+1)/(1-r) := by
  let r := Real.exp (-t * (2*(m : ℝ)+3))
  let a : ℕ → ℝ := fun n => gaussian t ((n+m : ℕ)+1)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr : r < 1 := by
    dsimp [r]
    rw [Real.exp_lt_one_iff]
    nlinarith [mul_pos ht (show 0 < 2*(m : ℝ)+3 by positivity)]
  have hstep (n : ℕ) : a (n+1) ≤ r*a n := by
    unfold a gaussian r
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    push_cast
    have hn : (0 : ℝ) ≤ n := by positivity
    have hm : (0 : ℝ) ≤ m := by positivity
    have he : ((n : ℝ)+1+m+1)^2 - ((n : ℝ)+m+1)^2 = 2*(n : ℝ)+2*m+3 := by ring
    linarith [mul_nonneg ht.le (show 0 ≤ 2*(n : ℝ) by positivity),
      congrArg (fun x : ℝ => t*x) he]
  have ha : ∀ n, 0 ≤ a n := fun n => (Real.exp_pos _).le
  obtain ⟨haSum, haBound⟩ := geometric_ratio_tail a r hr0 hr ha hstep
  let f : ℕ → ℝ := fun n => (-1 : ℝ)^(n+m) * a n * (1-Real.cos (((n+m : ℕ)+1) * θ))
  have hf (n : ℕ) : ‖f n‖ ≤ 2*a n := by
    rw [Real.norm_eq_abs]
    dsimp only [f]
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (ha n),
      abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
    nlinarith [mul_nonneg (ha n) (show 0 ≤ 1+Real.cos (((n+m : ℕ)+1) * θ) by
      linarith [Real.neg_one_le_cos (((n+m : ℕ)+1) * θ)])]
  have hs : Summable f := Summable.of_norm_bounded (haSum.mul_left 2) hf
  change |∑' n, f n| ≤ _
  calc
    _ ≤ ∑' n, ‖f n‖ := by simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs.norm
    _ ≤ ∑' n, 2*a n := hs.norm.tsum_le_tsum hf (haSum.mul_left 2)
    _ ≤ _ := by
      rw [tsum_mul_left]
      have h := mul_le_mul_of_nonneg_left haBound (show (0 : ℝ) ≤ 2 by norm_num)
      simpa [a, r, mul_div_assoc] using h

theorem dividedDispersion_summable {t z : ℝ} (ht : 0 < t) (hz : z ∈ Set.Icc (-1) 1) :
    Summable (fun n : ℕ => (-1 : ℝ)^n * latticeWeight t n * (dividedChebyshev (n+1)).eval z) := by
  let g : ℤ → ℝ := fun k => (4*t^2)* (|(k : ℝ)|^4*gaussian t k) +
    (2*t)*(|(k : ℝ)|^2*gaussian t k)
  have hg : Summable g := ((gaussian_moment_summable ht 4).mul_left _).add
    ((gaussian_moment_summable ht 2).mul_left _)
  have hinj : Function.Injective (fun n : ℕ => ((n+1 : ℕ) : ℤ)) := by
    intro i j hij
    exact Nat.add_right_cancel (Int.ofNat_injective hij)
  refine Summable.of_norm_bounded (hg.comp_injective hinj) (fun n => ?_)
  obtain ⟨h0, h1⟩ := dividedChebyshev_bounds (n+1) hz
  push_cast at h1
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg h0, latticeWeight, gaussianSecond, abs_mul,
    abs_of_pos (show 0 < gaussian t (↑n+1) from Real.exp_pos _)]
  change _ ≤ g ((n+1 : ℕ) : ℤ)
  have hn : 0 ≤ (n : ℝ)+1 := by positivity
  have hcast : (((n+1 : ℕ) : ℤ) : ℝ) = (n : ℝ)+1 := by push_cast; rfl
  dsimp only [g]
  rw [hcast, abs_of_nonneg hn]
  have hp : |4*t^2*((n : ℝ)+1)^2-2*t| ≤ 4*t^2*((n : ℝ)+1)^2+2*t := by
    apply abs_le.mpr
    constructor <;> nlinarith [mul_nonneg (sq_nonneg t) (sq_nonneg ((n : ℝ)+1))]
  calc
    _ ≤ (|4*t^2*((n : ℝ)+1)^2-2*t| * gaussian t ((n : ℝ)+1)) * ((n : ℝ)+1)^2 :=
      mul_le_mul_of_nonneg_left h1 (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
    _ ≤ ((4*t^2*((n : ℝ)+1)^2+2*t)*gaussian t ((n : ℝ)+1)) * ((n : ℝ)+1)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le) (sq_nonneg _)
    _ = _ := by ring

end GaussianChain
