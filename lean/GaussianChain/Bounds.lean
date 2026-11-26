import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

namespace GaussianChain

theorem fourier_quartic_constant :
    (4 : ℚ) + 324 * (13/25)^8 / (1-8*(13/25)^16) < 10 := by norm_num

theorem fourier_slope_constant :
    (81 : ℚ) * (3/5)^8 / (1-8*(3/5)^16) < 3 := by norm_num

theorem metastable_uniform_bound :
    (32 : ℚ) * (3/5)^3 / (1-(3/5)^32) < 7 := by norm_num

theorem angular_tail_constant :
    (648 : ℚ) * (9/20)^5 / (20*(1-6*(9/20)^7)) < 2 := by norm_num

theorem parameter_tail_constant :
    (31 : ℚ)*405*(9/20)^5/(100*(1-8*(9/20)^7)) < 3 := by norm_num

theorem finite_quartic_tail_constant :
    (4 : ℚ)*3^8*(37/100)^8/(1-60*(37/100)^16) < 19/2 := by norm_num

theorem dipole_slope_constant :
    (9 : ℚ)*(7/10)^8/(1-3*(7/10)^16) < 3 := by norm_num

theorem geometric_majorant (u : ℕ → ℝ) (M r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (h : ∀ n, |u n| ≤ M * r^n) :
    Summable u ∧ |∑' n, u n| ≤ M/(1-r) := by
  have summ : Summable (fun n : ℕ => M * r^n) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left M
  have su : Summable u := Summable.of_norm_bounded summ (by simpa [Real.norm_eq_abs] using h)
  refine ⟨su, ?_⟩
  have h₁ : |∑' n, u n| ≤ ∑' n, |u n| := by
    simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm su.norm
  have h₂ := su.norm.tsum_le_tsum (by simpa [Real.norm_eq_abs] using h) summ
  have h₃ : (∑' n : ℕ, M * r^n) = M/(1-r) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
  rw [← h₃]
  exact h₁.trans (by simpa [Real.norm_eq_abs] using h₂)

theorem geometric_ratio_tail (u : ℕ → ℝ) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hu : ∀ n, 0 ≤ u n) (step : ∀ n, u (n+1) ≤ r * u n) :
    Summable u ∧ (∑' n, u n) ≤ u 0 / (1-r) := by
  have major (n : ℕ) : u n ≤ u 0 * r^n := by
    induction n with
    | zero => simp
    | succ n hn =>
      calc
        u (n+1) ≤ r * u n := step n
        _ ≤ r * (u 0 * r^n) := mul_le_mul_of_nonneg_left hn hr0
        _ = u 0 * r^(n+1) := by rw [pow_succ]; ring
  obtain ⟨hs, hb⟩ := geometric_majorant u (u 0) r hr0 hr1
    (fun n => by simpa [abs_of_nonneg (hu n)] using major n)
  exact ⟨hs, (le_abs_self _).trans hb⟩

noncomputable def oddFourierMajorant (q : ℝ) (n : ℕ) : ℝ :=
  (2*(n : ℝ)+3)^4 * q^(4*n^2+12*n+8)

theorem oddFourierMajorant_step (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) :
    oddFourierMajorant q (n+1) ≤ 8*q^16*oddFourierMajorant q n := by
  let e := 4*n^2+12*n+8
  have he : 4*(n+1)^2+12*(n+1)+8 = e+16+8*n := by dsimp [e]; ring
  have hn : (2*((n+1 : ℕ) : ℝ)+3) ≤ (5/3)*(2*(n : ℝ)+3) := by
    push_cast
    linarith [(show (0 : ℝ) ≤ n by positivity)]
  have hh : (2*((n+1 : ℕ) : ℝ)+3)^4 ≤ 8*(2*(n : ℝ)+3)^4 := by
    calc
      _ ≤ ((5/3)*(2*(n : ℝ)+3))^4 := by gcongr
      _ = (5/3)^4*(2*(n : ℝ)+3)^4 := by rw [mul_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  unfold oddFourierMajorant
  rw [he, pow_add, pow_add]
  calc
    _ ≤ (8*(2*(n : ℝ)+3)^4)*(q^e*q^16) := by
      rw [mul_assoc]
      apply mul_le_mul hh _ (by positivity) (by positivity)
      rw [← mul_assoc]
      exact mul_le_of_le_one_right (mul_nonneg (pow_nonneg hq0 _) (pow_nonneg hq0 _)) (pow_le_one₀ hq0 hq1)
    _ = _ := by ring

theorem oddFourierMajorant_tail (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 3/5) :
    Summable (oddFourierMajorant q) ∧
      (∑' n, oddFourierMajorant q n) ≤ 81*q^8/(1-8*q^16) := by
  have hq : q ≤ 1 := hq1.trans (by norm_num)
  have hr : 8*q^16 < 1 := by
    calc
      _ ≤ 8*(3/5 : ℝ)^16 := by gcongr
      _ < _ := by norm_num
  have h := geometric_ratio_tail (oddFourierMajorant q) (8*q^16) (by positivity) hr
      (fun n => by unfold oddFourierMajorant; positivity) (oddFourierMajorant_step q hq0 hq)
  have h0 : oddFourierMajorant q 0 = 81*q^8 := by norm_num [oddFourierMajorant]
  rw [h0] at h
  exact h

end GaussianChain
