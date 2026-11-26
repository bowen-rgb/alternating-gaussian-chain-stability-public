import GaussianChain.Consequences
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

open scoped BigOperators

namespace GaussianChain

private noncomputable def halfMajorant (s : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ)+1/2)^2 * Real.exp (-s*((n : ℝ)+1/2)^2)

private theorem halfMajorant_step {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    halfMajorant s (n+1) ≤ (9*Real.exp (-2*s))*halfMajorant s n := by
  unfold halfMajorant
  push_cast
  let x : ℝ := (n : ℝ)+1/2
  have hx : (1/2 : ℝ) ≤ x := by
    dsimp [x]
    linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
  have h₁ : (x+1)^2 ≤ 9*x^2 := by
    have hl : x+1 ≤ 3*x := by linarith
    calc
      _ ≤ (3*x)^2 := pow_le_pow_left₀ (by linarith) hl 2
      _ = _ := by ring
  have h₂ : Real.exp (-s*(x+1)^2) ≤ Real.exp (-s*x^2) * Real.exp (-2*s) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := mul_nonneg hs (show 0 ≤ 2*x-1 by linarith)
    nlinarith
  have h := mul_le_mul h₁ h₂ (Real.exp_pos _).le (by positivity : 0 ≤ 9*x^2)
  have heq : (n : ℝ)+1+1/2 = x+1 := by dsimp [x]; ring
  rw [heq]
  change (x+1)^2 * Real.exp (-s*(x+1)^2) ≤ (9*Real.exp (-2*s))*(x^2*Real.exp (-s*x^2))
  exact h.trans_eq (by ring)

private theorem half_split {s : ℝ} (hs : 0 < s) :
    periodicSecondSeries s (1/2) =
      2 * ∑' n : ℕ, gaussianSecond s ((n : ℝ)+1/2) := by
  let f : ℤ → ℝ := fun k => gaussianSecond s (1/2+(k : ℝ))
  let g : ℕ ⊕ ℕ → ℝ := f ∘ Equiv.intEquivNatSumNat.symm
  have hf : Summable f := (image_series_summable hs (1/2)).2.2
  have hl : g ∘ Sum.inl = fun n : ℕ => gaussianSecond s ((n : ℝ)+1/2) := by
    funext n
    change gaussianSecond s (1/2+((n : ℤ) : ℝ)) = _
    push_cast
    congr 1
    ring
  have hr : g ∘ Sum.inr = fun n : ℕ => gaussianSecond s ((n : ℝ)+1/2) := by
    funext n
    change gaussianSecond s (1/2+(Int.negSucc n : ℝ)) = _
    simp only [Int.cast_negSucc, gaussianSecond, gaussian]
    push_cast
    rw [show (1/2+(-((n : ℝ)+1)))^2 = ((n : ℝ)+1/2)^2 by ring]
  have sl : Summable (g ∘ Sum.inl) := hf.comp_injective
    (Equiv.intEquivNatSumNat.symm.injective.comp Sum.inl_injective)
  have sr : Summable (g ∘ Sum.inr) := hf.comp_injective
    (Equiv.intEquivNatSumNat.symm.injective.comp Sum.inr_injective)
  calc
    periodicSecondSeries s (1/2) = ∑' k, f k := rfl
    _ = ∑' k, g k := (Equiv.intEquivNatSumNat.symm.tsum_eq f).symm
    _ = (∑' k, (g ∘ Sum.inl) k) + (∑' k, (g ∘ Sum.inr) k) := Summable.tsum_sum sl sr
    _ = _ := by rw [hl, hr, two_mul]

private theorem half_ratio_small {s : ℝ} (hs : 16 ≤ s) :
    9*Real.exp (-2*s) < 1/9 := by
  have h32 : (81 : ℝ) < Real.exp 32 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 32) 3
    norm_num [Finset.sum_range_succ] at h
    linarith
  have hex : (81 : ℝ) < Real.exp (2*s) :=
    h32.trans_le (Real.exp_le_exp.mpr (by linarith))
  rw [show -2*s = -(2*s) by ring, Real.exp_neg, ← div_eq_mul_inv]
  apply (div_lt_iff₀ (Real.exp_pos _)).2
  linarith

theorem periodicSecond_half_upper {s : ℝ} (hs : 16 ≤ s) :
    periodicSecondSeries s (1/2) < (9/4)*s^2*Real.exp (-s/4) := by
  have hp : 0 < s := by linarith
  let r := 9*Real.exp (-2*s)
  have hr : r < 1/9 := half_ratio_small hs
  have hr1 : r < 1 := hr.trans (by norm_num)
  obtain ⟨hu, ht⟩ := geometric_ratio_tail (halfMajorant s) r (by dsimp [r]; positivity)
    hr1 (fun n => by unfold halfMajorant; positivity) (halfMajorant_step hp.le)
  have hf : Summable (fun n : ℕ => gaussianSecond s ((n : ℝ)+1/2)) := by
    apply ((image_series_summable hp (1/2)).2.2.comp_injective Int.ofNat_injective).congr
    intro n
    change gaussianSecond s (1/2+((n : ℤ) : ℝ)) = gaussianSecond s ((n : ℝ)+1/2)
    push_cast
    rw [add_comm]
  have hmajor : (∑' n : ℕ, gaussianSecond s ((n : ℝ)+1/2)) ≤
      (4*s^2)*∑' n : ℕ, halfMajorant s n := by
    rw [← tsum_mul_left]
    refine hf.tsum_le_tsum ?_ (hu.mul_left (4*s^2))
    intro n
    unfold gaussianSecond gaussian halfMajorant
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have ht₀ : halfMajorant s 0 = (1/4)*Real.exp (-s/4) := by
    unfold halfMajorant
    push_cast
    norm_num
    ring
  rw [ht₀] at ht
  rw [half_split hp]
  calc
    _ ≤ 2*((4*s^2)*((1/4)*Real.exp (-s/4)/(1-r))) :=
      mul_le_mul_of_nonneg_left (hmajor.trans (mul_le_mul_of_nonneg_left ht (by positivity))) (by norm_num)
    _ = (2*s^2/(1-r))*Real.exp (-s/4) := by ring
    _ < _ := by
      apply mul_lt_mul_of_pos_right _ (Real.exp_pos _)
      apply (div_lt_iff₀ (sub_pos.mpr hr1)).2
      have h := mul_pos (sq_pos_of_pos hp) (sub_pos.mpr hr)
      nlinarith

theorem large_parameter_spectral_sign {s : ℝ} (hs : 16 ≤ s) :
    0 < periodicSecondSeries s (1/4) ∧
      periodicSecondSeries s (1/2) < periodicSecondSeries s (1/4) := by
  have hp : 0 < s := by linarith
  have hlo := periodicSecond_quarter_lower hs
  refine ⟨lt_of_lt_of_le (by positivity) hlo, ?_⟩
  have h3 : (18 : ℝ) < Real.exp 3 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 6
    norm_num [Finset.sum_range_succ] at h
    linarith
  have hratio : 18*Real.exp (-3*s/16) < 1 := by
    have hm : Real.exp (-3*s/16) ≤ Real.exp (-3) :=
      Real.exp_le_exp.mpr (by linarith)
    calc
      _ ≤ 18*Real.exp (-3) := mul_le_mul_of_nonneg_left hm (by norm_num)
      _ < _ := by rw [Real.exp_neg, ← div_eq_mul_inv]; exact (div_lt_one (Real.exp_pos _)).2 h3
  calc
    _ < (9/4)*s^2*Real.exp (-s/4) := periodicSecond_half_upper hs
    _ = (s^2/8)*Real.exp (-s/16)*(18*Real.exp (-3*s/16)) := by
      rw [show -s/4 = -s/16 + (-3*s/16) by ring, Real.exp_add]
      ring
    _ ≤ _ := (mul_le_of_le_one_right (by positivity) hratio.le).trans hlo

theorem large_parameter_positive_second_variation {s : ℝ} (hs : 16 ≤ s)
    (v : V4) (mean : v 0 + v 1 + v 2 + v 3 = 0) (nonzero : v ≠ 0) :
    0 < deriv (deriv (energyLine (periodicGaussian s) (uniform 4) v)) 0 := by
  rw [four_gaussian_second_derivative (by linarith : 0 < s)]
  obtain ⟨ha, hab⟩ := large_parameter_spectral_sign hs
  exact positive_form _ _ ha hab v mean nonzero

end GaussianChain
