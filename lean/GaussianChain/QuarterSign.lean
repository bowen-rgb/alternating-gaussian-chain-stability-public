import GaussianChain.GapIdentification

namespace GaussianChain

open Real
open scoped BigOperators Matrix

private noncomputable def quarterTail (q : ℝ) (n : ℕ) : ℝ :=
  ((n+3 : ℕ) : ℝ)^2 * q^((n+3)^2)

private theorem quarterTail_bound {q : ℝ} (hq0 : 0 < q) (hq : q ≤ 3/5) :
    Summable (quarterTail q) ∧ (∑' n, quarterTail q n) < 4*q^4 := by
  have hq1 := hq.trans (by norm_num : (3/5 : ℝ) ≤ 1)
  have hr : (2*q^7 : ℝ) < 1 := by
    calc
      _ ≤ 2*(3/5 : ℝ)^7 := by gcongr
      _ < 1 := by norm_num
  have ht := geometric_ratio_tail (quarterTail q) (2*q^7) (by positivity) hr
    (fun n => by unfold quarterTail; positivity) (fun n => by
      unfold quarterTail
      push_cast
      have he : (n+1+3)^2 = (n+3)^2+7+2*n := by ring
      rw [he]
      apply squared_power_step hq0.le hq1
      have h₁ : (n : ℝ)+1+3 ≤ (4/3)*((n : ℝ)+3) := by
        linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
      calc
        _ ≤ ((4/3)*((n : ℝ)+3))^2 := pow_le_pow_left₀ (by positivity) h₁ 2
        _ = (4/3)^2*((n : ℝ)+3)^2 := by rw [mul_pow]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  have h0 : quarterTail q 0 = 9*q^9 := by norm_num [quarterTail]
  rw [h0] at ht
  refine ⟨ht.1, ht.2.trans_lt ?_⟩
  have hRat : 9*q^5/(1-2*q^7) < 4 := by
    calc
      _ ≤ 9*(3/5 : ℝ)^5/(1-2*(3/5 : ℝ)^7) := by gcongr
      _ < _ := by norm_num
  convert mul_lt_mul_of_pos_right hRat (pow_pos hq0 4) using 1
  ring

set_option maxHeartbeats 600000 in
private theorem quarter_positive_of_nome {a : ℝ} (ha : 0 < a)
    (hq : gaussianNome (π*a) ≤ 3/5) : 0 < periodicSecondSeries (π*a) (1/4) := by
  let q := gaussianNome (π*a)
  have hq0 : 0 < q := exp_pos _
  let f : ℤ → ℝ := fun k =>
    (k : ℝ)^2 * gaussian (π/a) k * cos (π*(k : ℝ)/2)
  have hf : Summable f := by
    refine Summable.of_norm_bounded (gaussian_weighted_integer_summable (div_pos pi_pos ha) 2 le_rfl)
      (fun k => ?_)
    have hl : 0 ≤ (k : ℝ)^2*gaussian (π/a) k := mul_nonneg (sq_nonneg _) (exp_pos _).le
    dsimp [f]
    rw [abs_mul, abs_of_nonneg hl, sq_abs]
    exact mul_le_of_le_one_right hl (abs_cos_le_one _)
  have hfEven : f.Even := by
    intro k
    simp only [f, Int.cast_neg, neg_sq, gaussian, mul_neg, neg_div, cos_neg]
  have h0 : f 0 = 0 := by norm_num [f]
  let fn : ℕ → ℝ := fun n => f (n : ℤ)
  have hfn : Summable fn := hf.comp_injective Int.ofNat_injective
  have hfull : (∑' k : ℤ, f k) = 2*∑' n, fn n := symmetric_int_tsum_nat hf hfEven h0
  have hpow (n : ℕ) : gaussian (π/a) (n : ℝ) = q^(n^2) := by
    unfold gaussian
    change exp (-(π/a)*(n : ℝ)^2) = exp (-π^2/(π*a))^(n^2)
    rw [← exp_nat_mul]
    congr 1
    push_cast
    field_simp [pi_ne_zero]
  have hfn_eq (n : ℕ) : fn n = (n : ℝ)^2*q^(n^2)*cos (π*n/2) := by
    simp only [fn, f, Int.cast_natCast, hpow]
  have h₁ : fn 1 = 0 := by
    rw [hfn_eq]
    norm_num [cos_pi_div_two]
  have h₂ : fn 2 = -4*q^4 := by
    rw [hfn_eq]
    norm_num [show π*2/2 = π by ring, cos_pi]
  have tailSummable : Summable (fun n => fn (n+3)) :=
    hfn.comp_injective (by intro x y h; change x+3=y+3 at h; omega)
  obtain ⟨hTail, hbound⟩ := quarterTail_bound hq0 hq
  have hu : (∑' n, fn (n+3)) ≤ ∑' n, quarterTail q n := by
    refine tailSummable.tsum_le_tsum (fun n => ?_) hTail
    rw [hfn_eq]
    exact mul_le_of_le_one_right (by positivity) (cos_le_one _)
  have hfn_neg : (∑' n, fn n) < 0 := by
    rw [← hfn.sum_add_tsum_nat_add 3]
    have h0n : fn 0 = 0 := h0
    norm_num [Finset.sum_range_succ, h0n, h₁, h₂]
    linarith [hu.trans_lt hbound]
  have hSeries :
      periodicSecondSeries (π*a) (1/4) =
        (-(4*π^2)/a^(1/2 : ℝ))*∑' k : ℤ, f k := by
    rw [periodicSecond_cosine ha]
    have h :
        (∑' k : ℤ, -(2*π*(k : ℝ))^2 * gaussian (π/a) k * cos (2*π*(k : ℝ)*(1/4))) =
        (-(4*π^2))*∑' k : ℤ, f k := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro k
      dsimp [f]
      rw [show 2*π*(k : ℝ)*(1/4) = π*k/2 by ring]
      ring
    rw [h]
    ring
  rw [hSeries, hfull]
  apply mul_pos_of_neg_of_neg _ (mul_neg_of_pos_of_neg (by norm_num) hfn_neg)
  exact div_neg_of_neg_of_pos (by nlinarith [sq_pos_of_pos pi_pos]) (by positivity)

theorem periodicSecond_quarter_positive {s : ℝ} (hs : 0 < s) :
    0 < periodicSecondSeries s (1/4) := by
  by_cases h : s < 16
  · have he : π*(s/π) = s := by field_simp [pi_ne_zero]
    have hp := quarter_positive_of_nome (a := s/π) (div_pos hs pi_pos)
      (by rw [he]; exact (gaussianNome_in_range hs h).2.le)
    rwa [he] at hp
  · exact (large_parameter_spectral_sign (le_of_not_gt h)).1

theorem spectral_positive_above {s c : ℝ} (hc : 0 < c) (h : c < s)
    (hzero : fourHessianGap c = 0)
    (v : V4) (mean : v 0 + v 1 + v 2 + v 3 = 0) (nonzero : v ≠ 0) :
    0 < deriv (deriv (energyLine (periodicGaussian s) (uniform 4) v)) 0 := by
  have hs := hc.trans h
  rw [four_gaussian_second_derivative hs]
  exact positive_form _ _ (periodicSecond_quarter_positive hs)
    (sub_pos.mp (fourHessianGap_positive_above hc h hzero)) v mean nonzero

theorem spectral_negative_below {s c : ℝ} (hs : 0 < s) (h : s < c)
    (hzero : fourHessianGap c = 0) :
    deriv (deriv (energyLine (periodicGaussian s) (uniform 4) firstCos)) 0 < 0 := by
  rw [four_gaussian_second_derivative hs, firstCos_eigen]
  have hg := fourHessianGap_negative_below hs h hzero
  unfold fourHessianGap at hg
  simp [firstCos, dotProduct, Fin.sum_univ_succ]
  linarith

end GaussianChain
