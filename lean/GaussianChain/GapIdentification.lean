import GaussianChain.Fourier
import GaussianChain.SmallParameter
import GaussianChain.LargeParameter
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.Real.Pi.Bounds

namespace GaussianChain

open Real

private theorem odd_cos_gap (n : ℕ) :
    cos (π*((2*n+1 : ℕ) : ℝ))-cos (π*((2*n+1 : ℕ) : ℝ)/2) = -1 := by
  have h₁ : cos (π*((2*n+1 : ℕ) : ℝ)) = -1 := by
    rw [show π*((2*n+1 : ℕ) : ℝ) = (n : ℤ) * (2*π)+π by push_cast; ring,
      cos_int_mul_two_pi_add_pi]
  have h₂ : cos (π*((2*n+1 : ℕ) : ℝ)/2) = 0 := by
    rw [show π*((2*n+1 : ℕ) : ℝ)/2 = (n : ℝ)*π+π/2 by push_cast; ring,
      cos_add_pi_div_two, sin_nat_mul_pi, neg_zero]
  rw [h₁, h₂, sub_zero]

private theorem four_cos_gap (n : ℕ) :
    cos (π*((4*n : ℕ) : ℝ))-cos (π*((4*n : ℕ) : ℝ)/2) = 0 := by
  have h₁ : cos (π*((4*n : ℕ) : ℝ)) = 1 := by
    rw [show π*((4*n : ℕ) : ℝ) = ((2*n : ℕ) : ℤ) * (2*π) by push_cast; ring,
      cos_int_mul_two_pi]
  have h₂ : cos (π*((4*n : ℕ) : ℝ)/2) = 1 := by
    rw [show π*((4*n : ℕ) : ℝ)/2 = (n : ℤ)*(2*π) by push_cast; ring,
      cos_int_mul_two_pi]
  rw [h₁, h₂, sub_self]

private theorem two_cos_gap (n : ℕ) :
    cos (π*((4*n+2 : ℕ) : ℝ))-cos (π*((4*n+2 : ℕ) : ℝ)/2) = 2 := by
  have h₁ : cos (π*((4*n+2 : ℕ) : ℝ)) = 1 := by
    rw [show π*((4*n+2 : ℕ) : ℝ) = ((2*n+1 : ℕ) : ℤ) * (2*π) by push_cast; ring,
      cos_int_mul_two_pi]
  have h₂ : cos (π*((4*n+2 : ℕ) : ℝ)/2) = -1 := by
    rw [show π*((4*n+2 : ℕ) : ℝ)/2 = (n : ℤ)*(2*π)+π by push_cast; ring,
      cos_int_mul_two_pi_add_pi]
  rw [h₁, h₂]
  norm_num

noncomputable def gaussianNome (s : ℝ) : ℝ := exp (-π^2/s)

noncomputable def fourHessianGap (s : ℝ) : ℝ :=
  periodicSecondSeries s (1/4)-periodicSecondSeries s (1/2)

theorem symmetric_int_tsum_nat {f : ℤ → ℝ} (hf : Summable f)
    (hEven : Function.Even f) (h0 : f 0 = 0) :
    (∑' k : ℤ, f k) = 2*∑' n : ℕ, f (n : ℤ) := by
  let fn : ℕ → ℝ := fun n => f (n : ℤ)
  have hfn : Summable fn := hf.comp_injective Int.ofNat_injective
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat hEven hf, h0, zero_add]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  congr 1
  change (∑' n : ℕ+, fn (n : ℕ)) = ∑' n, fn n
  rw [tsum_pnat_eq_tsum_succ, hfn.tsum_eq_zero_add]
  change (∑' n : ℕ, f ((n+1 : ℕ) : ℤ)) = f 0 + _
  rw [h0, zero_add]

set_option maxHeartbeats 800000 in
theorem fourHessianGap_fourier {a : ℝ} (ha : 0 < a) :
    fourHessianGap (π*a) =
      (8*π^2/a^(1/2 : ℝ))*(gaussianNome (π*a))^4*
        normalizedFourierGap (gaussianNome (π*a)) := by
  let q := gaussianNome (π*a)
  have hq0 : 0 < q := exp_pos _
  have ha0 : 0 < π/a := div_pos pi_pos ha
  let w : ℤ → ℝ := fun k => (k : ℝ)^2 * gaussian (π/a) k
  let f : ℤ → ℝ := fun k => w k*(cos (π*(k : ℝ))-cos (π*(k : ℝ)/2))
  have hS (x : ℝ) : Summable (fun k => w k * cos (2*π*(k : ℝ)*x)) := by
    refine Summable.of_norm_bounded (gaussian_weighted_integer_summable ha0 2 le_rfl) (fun k => ?_)
    have hw : 0 ≤ w k := by
      unfold w
      exact mul_nonneg (sq_nonneg _) (exp_pos _).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw, sq_abs]
    exact mul_le_of_le_one_right hw (abs_cos_le_one _)
  have hkernel (x : ℝ) : periodicSecondSeries (π*a) x =
      (-(4*π^2)/a^(1/2 : ℝ))*∑' k, w k*cos (2*π*(k : ℝ)*x) := by
    rw [periodicSecond_cosine ha]
    have h :
        (∑' k : ℤ, -(2*π*(k : ℝ))^2 * gaussian (π/a) k * cos (2*π*(k : ℝ)*x)) =
        (-(4*π^2))*∑' k, w k*cos (2*π*(k : ℝ)*x) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro k
      dsimp [w]
      ring
    rw [h]
    ring
  have hpoint (k : ℤ) : f k =
      w k*cos (2*π*(k : ℝ)*(1/2))-w k*cos (2*π*(k : ℝ)*(1/4)) := by
    dsimp [f]
    rw [show 2*π*(k : ℝ)*(1/2) = π*k by ring,
      show 2*π*(k : ℝ)*(1/4) = π*k/2 by ring]
    ring
  have hf : Summable f := ((hS (1/2)).sub (hS (1/4))).congr (fun k => (hpoint k).symm)
  have hgap : fourHessianGap (π*a) = (4*π^2/a^(1/2 : ℝ))*∑' k, f k := by
    unfold fourHessianGap
    rw [hkernel, hkernel, show - (4*π^2)/a^(1/2 : ℝ) = -(4*π^2/a^(1/2 : ℝ)) by ring]
    rw [show ∀ x y z : ℝ, -x*y - -x*z = x*(z-y) by intros; ring]
    rw [← (hS (1/2)).tsum_sub (hS (1/4))]
    congr 1
    exact tsum_congr (fun k => (hpoint k).symm)
  have f_even : f.Even := by
    intro k
    simp only [f, w, Int.cast_neg, neg_sq, gaussian, mul_neg, neg_div, cos_neg]
  have f_zero : f 0 = 0 := by norm_num [f, w]
  let fn : ℕ → ℝ := fun n => f (n : ℤ)
  have hfn : Summable fn := hf.comp_injective Int.ofNat_injective
  have hfull : (∑' k : ℤ, f k) = 2*∑' n, fn n := symmetric_int_tsum_nat hf f_even f_zero
  have hpow (n : ℕ) : gaussian (π/a) ((n : ℕ) : ℝ) = q^(n^2) := by
    unfold gaussian
    change exp (-(π/a)*(n : ℝ)^2) = exp (-π^2/(π*a))^(n^2)
    rw [← exp_nat_mul]
    congr 1
    push_cast
    field_simp [pi_ne_zero]
  have hfn_eq (n : ℕ) : fn n = (n : ℝ)^2*q^(n^2)*
      (cos (π*n)-cos (π*n/2)) := by
    simp only [fn, f, w, Int.cast_natCast, hpow]
  have heven (n : ℕ) : fn (4*n+2) = (2*q^4)*evenTerm q n := by
    rw [hfn_eq, two_cos_gap, show (4*n+2)^2 = (16*n^2+16*n)+4 by ring, pow_add]
    unfold evenTerm
    push_cast
    ring
  have hfour (n : ℕ) : fn (4*n) = 0 := by rw [hfn_eq, four_cos_gap, mul_zero]
  have hodd (n : ℕ) : fn (2*(n+1)+1) = -q^4*oddTerm q n := by
    rw [hfn_eq, odd_cos_gap, show (2*(n+1)+1)^2 = oddExponent n+4 by unfold oddExponent; ring, pow_add]
    unfold oddTerm
    push_cast
    ring
  have h₁ : fn 1 = -q := by rw [hfn_eq]; norm_num [cos_pi, cos_pi_div_two]
  have injE : Function.Injective (fun n : ℕ => 2*n) := by
    intro x y h
    change 2*x = 2*y at h
    omega
  have injO : Function.Injective (fun n : ℕ => 2*n+1) := by
    intro x y h
    change 2*x+1 = 2*y+1 at h
    omega
  have hfE : Summable (fun n => fn (2*n)) := hfn.comp_injective injE
  have hfO : Summable (fun n => fn (2*n+1)) := hfn.comp_injective injO
  have hsumE : (∑' n, fn (2*n)) = (2*q^4)*∑' n, evenTerm q n := by
    rw [← tsum_even_add_odd (f := fun n : ℕ => fn (2*n))
      (hfE.comp_injective injE) (hfE.comp_injective injO)]
    have hh₀ (n : ℕ) : fn (2*(2*n)) = 0 := by
      rw [show 2*(2*n)=4*n by omega, hfour]
    have hh₁ (n : ℕ) : fn (2*(2*n+1)) = (2*q^4)*evenTerm q n := by
      rw [show 2*(2*n+1)=4*n+2 by omega, heven]
    simp_rw [hh₀, hh₁, tsum_zero, zero_add, tsum_mul_left]
  have hsumO : (∑' n, fn (2*n+1)) = -q^4*normalizedOddHessianSeries q := by
    rw [hfO.tsum_eq_zero_add]
    have hh : fn (2*0+1) = -q := h₁
    rw [hh]
    simp_rw [hodd, tsum_mul_left, normalizedOddHessianSeries]
    field_simp [hq0.ne']
    ring
  have hsNat : (∑' n, fn n) = q^4*normalizedFourierGap q := by
    rw [← tsum_even_add_odd hfE hfO, hsumE, hsumO, normalizedFourierGap]
    ring
  rw [hgap, hfull, hsNat]
  change (4*π^2/a^(1/2 : ℝ))*(2*(q^4*normalizedFourierGap q)) =
    (8*π^2/a^(1/2 : ℝ))*q^4*normalizedFourierGap q
  ring

theorem gaussianNome_strictMono : StrictMonoOn gaussianNome (Set.Ioi 0) := by
  intro s hs t ht hst
  unfold gaussianNome
  apply exp_lt_exp.mpr
  have h := div_lt_div_of_pos_left (sq_pos_of_pos pi_pos) hs hst
  simpa only [neg_div] using neg_lt_neg h

private theorem nome_at_16_lt : gaussianNome 16 < 3/5 := by
  have hex : (5/3 : ℝ) < exp (9/16) := by
    have h := sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 9/16) 3
    norm_num [Finset.sum_range_succ] at h
    linarith
  have hp : (9/16 : ℝ) < π^2/16 := by nlinarith [pi_gt_three, sq_nonneg (π-3)]
  have h := hex.trans (exp_lt_exp.mpr hp)
  unfold gaussianNome
  rw [neg_div, exp_neg, ← one_div]
  exact (div_lt_iff₀ (exp_pos _)).2 (by linarith)

theorem gaussianNome_in_range {s : ℝ} (hs : 0 < s) (h : s < 16) :
    gaussianNome s ∈ Set.Ioo 0 (3/5) := by
  refine ⟨exp_pos _, ?_⟩
  have hm := gaussianNome_strictMono (show s ∈ Set.Ioi 0 from hs)
    (by norm_num : (16 : ℝ) ∈ Set.Ioi 0) h
  exact hm.trans nome_at_16_lt

theorem fourHessianGap_fourier_at_s {s : ℝ} (hs : 0 < s) :
    fourHessianGap s =
      (8*π^2/(s/π)^(1/2 : ℝ))*(gaussianNome s)^4*normalizedFourierGap (gaussianNome s) := by
  have hw := fourHessianGap_fourier (a := s/π) (div_pos hs pi_pos)
  rw [show π*(s/π) = s by field_simp [pi_ne_zero]] at hw
  exact hw

private theorem gap_prefactor_pos {s : ℝ} (hs : 0 < s) :
    0 < (8*π^2/(s/π)^(1/2 : ℝ))*(gaussianNome s)^4 := by
  unfold gaussianNome
  positivity

private theorem fourHessianGap_zero_iff {s : ℝ} (hs : 0 < s) :
    fourHessianGap s = 0 ↔ normalizedFourierGap (gaussianNome s) = 0 := by
  rw [fourHessianGap_fourier_at_s hs]
  constructor
  · intro h
    exact (mul_eq_zero.mp h).resolve_left (gap_prefactor_pos hs).ne'
  · intro h
    rw [h, mul_zero]

private theorem root_lt_16 {s : ℝ} (h : fourHessianGap s = 0) : s < 16 := by
  by_contra! hl
  exact (sub_pos.mpr (large_parameter_spectral_sign hl).2).ne' h

theorem fourHessianGap_existsUnique : ∃! s, 0 < s ∧ fourHessianGap s = 0 := by
  obtain ⟨q, ⟨hq, hqz⟩, hu⟩ := normalizedFourierGap_existsUnique
  have hq1 : q < 1 := hq.2.trans (by norm_num)
  have hlog : log q < 0 := log_neg hq.1 hq1
  let s := π^2/(-log q)
  have hs : 0 < s := div_pos (sq_pos_of_pos pi_pos) (by linarith)
  have hnome : gaussianNome s = q := by
    have hpow : π^2 ≠ 0 := pow_ne_zero _ pi_ne_zero
    have he : -π^2/s = log q := by
      unfold s
      field_simp [hpow]
    rw [gaussianNome, he, exp_log hq.1]
  have hsz : fourHessianGap s = 0 :=
    (fourHessianGap_zero_iff hs).2 (by rwa [hnome])
  refine ⟨s, ⟨hs, hsz⟩, ?_⟩
  intro t ht
  have htq := gaussianNome_in_range ht.1 (root_lt_16 ht.2)
  have htqz := (fourHessianGap_zero_iff ht.1).1 ht.2
  have htqe : gaussianNome t = q := hu _ ⟨htq, htqz⟩
  exact gaussianNome_strictMono.injOn (show t ∈ Set.Ioi 0 from ht.1)
    (show s ∈ Set.Ioi 0 from hs) (htqe.trans hnome.symm)

theorem fourHessianGap_negative_below {s c : ℝ} (hs : 0 < s) (h : s < c)
    (hzero : fourHessianGap c = 0) : fourHessianGap s < 0 := by
  have hc := hs.trans h
  have hc16 := root_lt_16 hzero
  have hm := gaussianNome_strictMono (show s ∈ Set.Ioi 0 from hs)
    (show c ∈ Set.Ioi 0 from hc) h
  have hg := normalizedFourierGap_strictMono (gaussianNome_in_range hs (h.trans hc16))
    (gaussianNome_in_range hc hc16) hm
  rw [(fourHessianGap_zero_iff hc).1 hzero] at hg
  rw [fourHessianGap_fourier_at_s hs]
  exact mul_neg_of_pos_of_neg (gap_prefactor_pos hs) hg

theorem fourHessianGap_positive_above {s c : ℝ} (hc : 0 < c) (h : c < s)
    (hzero : fourHessianGap c = 0) : 0 < fourHessianGap s := by
  by_cases h16 : s < 16
  · have hs := hc.trans h
    have hm := gaussianNome_strictMono (show c ∈ Set.Ioi 0 from hc)
      (show s ∈ Set.Ioi 0 from hs) h
    have hg := normalizedFourierGap_strictMono (gaussianNome_in_range hc (root_lt_16 hzero))
      (gaussianNome_in_range hs h16) hm
    rw [(fourHessianGap_zero_iff hc).1 hzero] at hg
    rw [fourHessianGap_fourier_at_s hs]
    exact mul_pos (gap_prefactor_pos hs) hg
  · exact sub_pos.mpr (large_parameter_spectral_sign (le_of_not_gt h16)).2

theorem critical_nome_range {s : ℝ} (hs : 0 < s) (hz : fourHessianGap s = 0) :
    gaussianNome s ∈ Set.Ioo (1/2) (13/25) := by
  have hr := gaussianNome_in_range hs (root_lt_16 hz)
  have h0 := (fourHessianGap_zero_iff hs).mp hz
  obtain ⟨hl, hu⟩ := normalizedFourierGap_endpoint_signs
  refine ⟨?_, ?_⟩
  · by_contra! h
    have hm := normalizedFourierGap_strictMono.monotoneOn hr (by norm_num) h
    linarith
  · by_contra! h
    have hm := normalizedFourierGap_strictMono.monotoneOn (by norm_num) hr h
    linarith

end GaussianChain
