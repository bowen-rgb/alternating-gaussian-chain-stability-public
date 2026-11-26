import GaussianChain.Bounds
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Normed.Group.FunctionSeries

namespace GaussianChain

def oddExponent (n : ℕ) : ℕ := 4*n^2+12*n+5

noncomputable def oddTerm (q : ℝ) (n : ℕ) : ℝ :=
  (2*(n : ℝ)+3)^2 * q^oddExponent n

private noncomputable def oddTermDerivative (q : ℝ) (n : ℕ) : ℝ :=
  (2*(n : ℝ)+3)^2 * (oddExponent n : ℝ) * q^(oddExponent n-1)

noncomputable def normalizedOddHessianSeries (q : ℝ) : ℝ :=
  (q^3)⁻¹ + ∑' n, oddTerm q n

private theorem oddTerm_hasDerivAt (q : ℝ) (n : ℕ) :
    HasDerivAt (fun x => oddTerm x n) (oddTermDerivative q n) q := by
  simpa [oddTerm, oddTermDerivative, mul_assoc] using
    (hasDerivAt_pow (oddExponent n) q).const_mul ((2*(n : ℝ)+3)^2)

private theorem oddTermDerivative_nonneg {q : ℝ} (hq : 0 ≤ q) (n : ℕ) :
    0 ≤ oddTermDerivative q n := by unfold oddTermDerivative; positivity

private theorem oddTermDerivative_bound (q r : ℝ) (hq : 0 ≤ q) (hqr : q ≤ r)
    (hr : 0 < r) (n : ℕ) :
    oddTermDerivative q n ≤ (r^4)⁻¹*oddFourierMajorant r n := by
  have ne : 0 ≤ (oddExponent n : ℝ) := by positivity
  have he : (oddExponent n : ℝ) ≤ (2*(n : ℝ)+3)^2 := by
    unfold oddExponent
    push_cast
    nlinarith
  have hex : oddExponent n-1+4 = 4*n^2+12*n+8 := by unfold oddExponent; omega
  unfold oddTermDerivative oddFourierMajorant
  calc
    _ ≤ (2*(n : ℝ)+3)^4 * r^(oddExponent n-1) := by
      rw [show (2*(n : ℝ)+3)^4 = (2*(n : ℝ)+3)^2*(2*(n : ℝ)+3)^2 by ring]
      gcongr
    _ = _ := by
      rw [← hex, pow_add]
      field_simp

private theorem oddTerm_summable {q : ℝ} (hq : 0 < q) (hr : q ≤ 3/5) :
    Summable (oddTerm q) := by
  have hs := (oddFourierMajorant_tail q hq.le hr).1.mul_left (q^4)⁻¹
  refine Summable.of_norm_bounded hs (fun n => ?_)
  have hn : 0 ≤ oddTerm q n := by unfold oddTerm; positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hn]
  refine le_trans ?_ (oddTermDerivative_bound q q hq.le le_rfl hq n)
  have hq1 : q ≤ 1 := hr.trans (by norm_num)
  have he : 1 ≤ oddExponent n := by unfold oddExponent; omega
  have hne : (1 : ℝ) ≤ oddExponent n := by exact_mod_cast he
  unfold oddTerm oddTermDerivative
  rw [show oddExponent n = (oddExponent n-1)+1 by omega, pow_succ]
  -- Only the exponent in the left-hand power needs to be split.
  simp only [Nat.add_sub_cancel]
  have hpower : q ^ (oddExponent n - 1) * q ≤ q ^ (oddExponent n - 1) :=
    mul_le_of_le_one_right (by positivity) hq1
  have hscale : (2*(n : ℝ)+3)^2 ≤ (2*(n : ℝ)+3)^2*((oddExponent n - 1 + 1 : ℕ) : ℝ) := by
    have ho : oddExponent n-1+1 = oddExponent n := by omega
    rw [ho]
    exact le_mul_of_one_le_right (by positivity) hne
  exact mul_le_mul hscale hpower (by positivity) (by positivity)

private theorem normalizedOdd_hasDerivAt {q : ℝ} (hq : q ∈ Set.Ioo 0 (3/5)) :
    HasDerivAt normalizedOddHessianSeries
      (-3/(q^4) + ∑' n, oddTermDerivative q n) q := by
  have hq0 : 0 < q := hq.1
  have hc : 0 < (3/5 : ℝ) := by norm_num
  let u : ℕ → ℝ := fun n => ((3/5 : ℝ)^4)⁻¹ * oddFourierMajorant (3/5) n
  have hu : Summable u := (oddFourierMajorant_tail (3/5) hc.le le_rfl).1.mul_left _
  have htail : HasDerivAt (fun x => ∑' n, oddTerm x n) (∑' n, oddTermDerivative q n) q :=
    hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo (convex_Ioo _ _).isPreconnected
      (fun n x _ => oddTerm_hasDerivAt x n)
      (fun n x hx => by
        rw [Real.norm_eq_abs, abs_of_nonneg (oddTermDerivative_nonneg hx.1.le n)]
        exact oddTermDerivative_bound x (3/5) hx.1.le hx.2.le hc n)
      hq (oddTerm_summable hq0 hq.2.le) hq
  have hpower : HasDerivAt (fun x : ℝ => (x^3)⁻¹) (-3/q^4) q := by
    convert (hasDerivAt_pow 3 q).inv (pow_ne_zero 3 (ne_of_gt hq0)) using 1
    field_simp
    norm_num
  exact hpower.add htail

theorem normalizedOdd_deriv_neg {q : ℝ} (hq : q ∈ Set.Ioo 0 (3/5)) :
    deriv normalizedOddHessianSeries q < 0 := by
  have hq0 : 0 < q := hq.1
  have hq4 : 0 < q^4 := by positivity
  have hr : q ≤ 3/5 := hq.2.le
  have hDen : 0 < 1-8*q^16 := by
    have hh : 8*q^16 ≤ 8*(3/5 : ℝ)^16 := by gcongr
    norm_num at hh
    linarith
  have hA := oddFourierMajorant_tail q hq0.le hr
  have hs := hA.1.mul_left (q^4)⁻¹
  have bound (n : ℕ) :
      oddTermDerivative q n ≤ (q^4)⁻¹*oddFourierMajorant q n :=
    oddTermDerivative_bound q q hq0.le le_rfl hq0 n
  have hd : Summable (oddTermDerivative q) := Summable.of_norm_bounded hs (fun n => by
    rw [Real.norm_eq_abs, abs_of_nonneg (oddTermDerivative_nonneg hq0.le n)]
    exact bound n)
  have hsum := hd.tsum_le_tsum bound hs
  rw [tsum_mul_left] at hsum
  have hRat : 81*q^8/(1-8*q^16) ≤ 81*(3/5 : ℝ)^8/(1-8*(3/5 : ℝ)^16) := by
    gcongr
  have hc : (81 : ℝ)*(3/5)^8/(1-8*(3/5)^16) < 3 := by norm_num
  have ht : (∑' n, oddTermDerivative q n) < (q^4)⁻¹*3 :=
    hsum.trans_lt (mul_lt_mul_of_pos_left (hA.2.trans_lt (hRat.trans_lt hc)) (by positivity))
  rw [(normalizedOdd_hasDerivAt hq).deriv]
  linarith only [ht, show -3/q^4 = -(q^4)⁻¹*3 by ring]

theorem normalizedOdd_strictAnti : StrictAntiOn normalizedOddHessianSeries (Set.Ioo 0 (3/5)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
  · exact fun q hq => (normalizedOdd_hasDerivAt hq).continuousAt.continuousWithinAt
  · simp only [interior_Ioo]
    exact fun q hq => normalizedOdd_deriv_neg hq

theorem squared_power_step {q a b c : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (h : b^2 ≤ c*a^2) (e d j : ℕ) :
    b^2*q^(e+d+j) ≤ (c*q^d)*(a^2*q^e) := by
  rw [pow_add, pow_add]
  calc
    _ ≤ b^2*(q^e*q^d) := mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hq0 hq1)) (sq_nonneg _)
    _ ≤ (c*a^2)*(q^e*q^d) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring

noncomputable def evenTerm (q : ℝ) (n : ℕ) : ℝ :=
  (4*(n : ℝ)+2)^2 * q^(16*n^2+16*n)

private theorem evenTerm_tail {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 3/5) :
    Summable (evenTerm q) ∧ (∑' n, evenTerm q n) ≤ 4/(1-9*q^32) := by
  have hq1 := hq.trans (by norm_num : (3/5 : ℝ) ≤ 1)
  have hr : 9*q^32 < 1 := by
    calc
      _ ≤ 9*(3/5 : ℝ)^32 := by gcongr
      _ < 1 := by norm_num
  have h := geometric_ratio_tail (evenTerm q) (9*q^32) (by positivity) hr
    (fun n => by unfold evenTerm; positivity) (fun n => by
      unfold evenTerm
      push_cast
      have he : 16*(n+1)^2+16*(n+1) = (16*n^2+16*n)+32+32*n := by ring
      rw [he]
      apply squared_power_step hq0 hq1
      have hc : 4*((n : ℝ)+1)+2 ≤ 3*(4*(n : ℝ)+2) := by
        linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
      calc
        _ ≤ (3*(4*(n : ℝ)+2))^2 := pow_le_pow_left₀ (by positivity) hc 2
        _ = _ := by ring)
  norm_num [evenTerm] at h ⊢
  exact h

private theorem oddTerm_tail {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 3/5) :
    Summable (oddTerm q) ∧ (∑' n, oddTerm q n) ≤ 9*q^5/(1-3*q^16) := by
  have hq1 := hq.trans (by norm_num : (3/5 : ℝ) ≤ 1)
  have hr : 3*q^16 < 1 := by
    calc
      _ ≤ 3*(3/5 : ℝ)^16 := by gcongr
      _ < 1 := by norm_num
  have h := geometric_ratio_tail (oddTerm q) (3*q^16) (by positivity) hr
    (fun n => by unfold oddTerm; positivity) (fun n => by
      unfold oddTerm
      push_cast
      have he : oddExponent (n+1) = oddExponent n+16+8*n := by unfold oddExponent; ring
      rw [he]
      apply squared_power_step hq0 hq1
      have hc : 2*((n : ℝ)+1)+3 ≤ (5/3)*(2*(n : ℝ)+3) := by
        linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
      calc
        _ ≤ ((5/3)*(2*(n : ℝ)+3))^2 := pow_le_pow_left₀ (by positivity) hc 2
        _ = (5/3)^2*(2*(n : ℝ)+3)^2 := by rw [mul_pow]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  norm_num [oddTerm, oddExponent] at h ⊢
  exact h

noncomputable def normalizedFourierGap (q : ℝ) : ℝ :=
  2*(∑' n, evenTerm q n) - normalizedOddHessianSeries q

theorem normalizedFourierGap_strictMono :
    StrictMonoOn normalizedFourierGap (Set.Ioo 0 (3/5)) := by
  intro a ha b hb hab
  have hEven : (∑' n, evenTerm a n) ≤ ∑' n, evenTerm b n :=
    (evenTerm_tail ha.1.le ha.2.le).1.tsum_le_tsum
      (fun n => by unfold evenTerm; gcongr; exact ha.1.le) (evenTerm_tail hb.1.le hb.2.le).1
  have ho := normalizedOdd_strictAnti ha hb hab
  unfold normalizedFourierGap
  linarith

private theorem normalizedFourierGap_continuous :
    ContinuousOn normalizedFourierGap (Set.Ioo 0 (3/5)) := by
  have hEven : ContinuousOn (fun q : ℝ => ∑' n, evenTerm q n) (Set.Ioo 0 (3/5)) := by
    refine continuousOn_tsum ?_ (evenTerm_tail (by norm_num : (0 : ℝ) ≤ 3/5) le_rfl).1 ?_
    · intro n
      unfold evenTerm
      fun_prop
    · intro n q hq
      have hn : 0 ≤ evenTerm q n := by unfold evenTerm; exact mul_nonneg (sq_nonneg _) (pow_nonneg hq.1.le _)
      rw [Real.norm_eq_abs, abs_of_nonneg hn]
      unfold evenTerm
      gcongr <;> first | exact hq.1.le | exact hq.2.le
  have hOdd : ContinuousOn normalizedOddHessianSeries (Set.Ioo 0 (3/5)) := by
    intro q hq
    exact (normalizedOdd_hasDerivAt hq).continuousAt.continuousWithinAt
  unfold normalizedFourierGap
  exact (continuousOn_const.mul hEven).sub hOdd

private theorem evenTerm_lower {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 3/5) :
    (4 : ℝ) ≤ ∑' n, evenTerm q n := by
  have h := (evenTerm_tail hq0 hq).1.sum_le_tsum ({0} : Finset ℕ)
    (fun n _ => by unfold evenTerm; positivity)
  norm_num [evenTerm] at h ⊢
  exact h

private theorem oddTerm_lower {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 3/5) :
    9*q^5 ≤ ∑' n, oddTerm q n := by
  have h := (oddTerm_tail hq0 hq).1.sum_le_tsum ({0} : Finset ℕ)
    (fun n _ => by unfold oddTerm; positivity)
  norm_num [oddTerm, oddExponent] at h ⊢
  exact h

theorem normalizedFourierGap_endpoint_signs :
    normalizedFourierGap (1/2) < 0 ∧ 0 < normalizedFourierGap (13/25) := by
  have h₁ : normalizedFourierGap (1/2) < 0 := by
    have he := (evenTerm_tail (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).2
    have ho := oddTerm_lower (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
    norm_num at he ho
    unfold normalizedFourierGap normalizedOddHessianSeries
    norm_num
    linarith
  have h₂ : 0 < normalizedFourierGap (13/25) := by
    have he := evenTerm_lower (by norm_num : (0 : ℝ) ≤ 13/25) (by norm_num)
    have ho := (oddTerm_tail (by norm_num : (0 : ℝ) ≤ 13/25) (by norm_num)).2
    norm_num at he ho
    unfold normalizedFourierGap normalizedOddHessianSeries
    norm_num
    linarith
  exact ⟨h₁, h₂⟩

theorem normalizedFourierGap_existsUnique :
    ∃! q, q ∈ Set.Ioo 0 (3/5) ∧ normalizedFourierGap q = 0 := by
  obtain ⟨h₁, h₂⟩ := normalizedFourierGap_endpoint_signs
  have hsub : Set.Icc (1/2 : ℝ) (13/25) ⊆ Set.Ioo 0 (3/5) := by
    intro q hq
    exact ⟨lt_of_lt_of_le (by norm_num) hq.1, lt_of_le_of_lt hq.2 (by norm_num)⟩
  have hv := intermediate_value_Icc (by norm_num : (1/2 : ℝ) ≤ 13/25)
    (normalizedFourierGap_continuous.mono hsub)
  obtain ⟨q, hq, hz⟩ := hv ⟨h₁.le, h₂.le⟩
  exact ⟨q, ⟨hsub hq, hz⟩, fun z hz' =>
    normalizedFourierGap_strictMono.injOn hz'.1 (hsub hq) (hz'.2.trans hz.symm)⟩

end GaussianChain
