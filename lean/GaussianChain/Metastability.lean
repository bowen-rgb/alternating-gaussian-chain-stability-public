import GaussianChain.LocalMin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

open scoped BigOperators

namespace GaussianChain

private theorem gaussian_even (s x : ℝ) : gaussian s (-x) = gaussian s x := by
  simp [gaussian]

private theorem kernel_split {s : ℝ} (hs : 0 < s) (x : ℝ) :
    periodicGaussian s x =
      gaussian s x + gaussian s (x-1) +
        ((∑' n : ℕ, gaussian s (x+((n : ℝ)+1))) +
         (∑' n : ℕ, gaussian s (x-((n : ℝ)+2)))) := by
  let f : ℤ → ℝ := fun k => gaussian s (x+k)
  let g : ℕ ⊕ ℕ → ℝ := f ∘ Equiv.intEquivNatSumNat.symm
  have hf : Summable f := (image_series_summable hs x).1
  have hl : g ∘ Sum.inl = fun n : ℕ => gaussian s (x+n) := by
    funext n
    change gaussian s (x+((n : ℤ) : ℝ)) = _
    push_cast
    rfl
  have hr : g ∘ Sum.inr = fun n : ℕ => gaussian s (x-((n : ℝ)+1)) := by
    funext n
    change gaussian s (x+(Int.negSucc n : ℝ)) = _
    simp only [Int.cast_negSucc, sub_eq_add_neg, Nat.cast_add, Nat.cast_one]
  have sl : Summable (g ∘ Sum.inl) := hf.comp_injective
    (Equiv.intEquivNatSumNat.symm.injective.comp Sum.inl_injective)
  have sr : Summable (g ∘ Sum.inr) := hf.comp_injective
    (Equiv.intEquivNatSumNat.symm.injective.comp Sum.inr_injective)
  calc
    periodicGaussian s x = ∑' k, f k := rfl
    _ = ∑' k, g k := (Equiv.intEquivNatSumNat.symm.tsum_eq f).symm
    _ = (∑' n : ℕ, gaussian s (x+n)) + (∑' n : ℕ, gaussian s (x-((n : ℝ)+1))) := by
      rw [Summable.tsum_sum sl sr]
      change (∑' n, (g ∘ Sum.inl) n) + (∑' n, (g ∘ Sum.inr) n) = _
      rw [hl, hr]
    _ = _ := by
      rw [hl] at sl
      rw [hr] at sr
      rw [← sl.sum_add_tsum_nat_add 1, ← sr.sum_add_tsum_nat_add 1]
      simp [Nat.cast_add]
      ring_nf

theorem image_tail {s x : ℝ} (hs : 14 ≤ s) (hx : 0 ≤ x) (hy : x ≤ 1/2) :
    periodicGaussian s x < gaussian s x + gaussian s (x-1) + 1/1000 := by
  let q := Real.exp (-14)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq : q < 1/3000 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 14) 6
    norm_num [Finset.sum_range_succ] at h
    dsimp [q]
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num : (0:ℝ) < 1/3000)]
    norm_num
    linarith
  have hq1 : q < 1 := hq.trans (by norm_num)
  have hbound (n : ℕ) (y : ℝ) (hy : (n : ℝ)+1 ≤ |y|) :
      |gaussian s y| ≤ q * q^n := by
    rw [abs_of_pos (show 0 < gaussian s y from Real.exp_pos _), ← pow_succ']
    dsimp [q]
    rw [← Real.exp_nat_mul]
    unfold gaussian
    apply Real.exp_le_exp.mpr
    push_cast
    have hn : 0 ≤ (n : ℝ) := by positivity
    have h1 := sq_le_sq' (show -|y| ≤ (n : ℝ)+1 by linarith [abs_nonneg y]) hy
    rw [sq_abs] at h1
    nlinarith [mul_nonneg (show 0 ≤ s - 14 by linarith) (sq_nonneg y), sq_nonneg (n : ℝ)]
  have hl := (geometric_majorant (fun n : ℕ => gaussian s (x+((n : ℝ)+1))) q q hq0 hq1
    (fun n => hbound n _ (by linarith [le_abs_self (x+((n : ℝ)+1))]))).2
  have hr := (geometric_majorant (fun n : ℕ => gaussian s (x-((n : ℝ)+2))) q q hq0 hq1
    (fun n => hbound n _ (by linarith [neg_le_abs (x-((n : ℝ)+2))]))).2
  have hsmall : 2*(q/(1-q)) < 1/1000 := by
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (sub_pos.mpr hq1)).2
    linarith
  rw [kernel_split (by linarith) x]
  linarith [le_abs_self (∑' n : ℕ, gaussian s (x+((n : ℝ)+1))),
    le_abs_self (∑' n : ℕ, gaussian s (x-((n : ℝ)+2)))]

theorem image_lower {s : ℝ} (hs : 0 < s) (x : ℝ) :
    gaussian s x ≤ periodicGaussian s x := by
  have h := (image_series_summable hs x).1.sum_le_tsum ({0} : Finset ℤ)
    (fun b _ => show 0 ≤ gaussian s (x+b) from (Real.exp_pos _).le)
  simpa [periodicGaussian] using h

theorem four_trial_gap_formula (s : ℝ) :
    energy s (uniform 4) - energy s metastableTrial =
      2*periodicGaussian s (1/4) - periodicGaussian s (15/32) -
      periodicGaussian s (1/32) - periodicGaussian s (1/2)/2 +
      periodicGaussian s (1/16)/2 := by
  let G := periodicGaussian s
  have even (x : ℝ) : G (-x) = G x := periodicGaussian_even s x
  have wrap (x : ℝ) : G (1-x) = G x := by
    rw [sub_eq_neg_add]
    exact (periodicGaussian_periodic s (-x)).trans (even x)
  have hq : G (3/4) = G (1/4) := by convert wrap (1/4) using 2; norm_num
  have ht : G (17/32) = G (15/32) := by convert wrap (15/32) using 2; norm_num
  have hnq := even (1/4)
  have hnh := even (1/2)
  have hnt : G (-(3/4)) = G (1/4) := (even _).trans hq
  have hnx := even (15/32)
  have hny := even (1/32)
  have hnz := even (1/16)
  have hnr : G (-(17/32)) = G (15/32) := (even _).trans ht
  change energyWith G (uniform 4) - energyWith G metastableTrial = _
  change _ = 2*G (1/4) - G (15/32) - G (1/32) - G (1/2)/2 + G (1/16)/2
  norm_num [energyWith, uniform, metastableTrial, charge, Fin.sum_univ_succ,
    hq, ht, hnq, hnh, hnt, hnx, hny, hnz, hnr]
  ring

private theorem exp_neg_three_lt : Real.exp (-3) < 1/20 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 3) 10
  norm_num [Finset.sum_range_succ] at h
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num : (0:ℝ) < 1/20)]
  norm_num
  linarith

private theorem exp_neg_three_half_lt : Real.exp (-(7/2)) < 1/25 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 7/2) 7
  norm_num [Finset.sum_range_succ] at h
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num : (0:ℝ) < 1/25)]
  norm_num
  linarith

theorem four_trial_better {s : ℝ} (hl : 14 ≤ s) (hu : s ≤ 16) :
    energy s metastableTrial < energy s (uniform 4) := by
  have hs : 0 < s := by linarith
  have hQ := image_lower hs (1/4)
  have hE := image_lower hs (1/16)
  have hg (x b : ℝ) (h : b ≤ 14*x^2) : gaussian s x ≤ Real.exp (-b) := by
    unfold gaussian
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sq_nonneg x)]
  have h1 : 9/25 < gaussian s (1/4) := by
    have h := Real.exp_one_lt_d9
    have he : (9/25 : ℝ) < Real.exp (-1) := by
      rw [Real.exp_neg, lt_inv_comm₀ (by norm_num : (0:ℝ) < 9/25) (Real.exp_pos _)]
      norm_num
      linarith
    exact he.trans_le (Real.exp_le_exp.mpr (by norm_num; linarith))
  have h2 : 15/16 ≤ gaussian s (1/16) := by
    unfold gaussian
    have h := Real.add_one_le_exp (-s*(1/16 : ℝ)^2)
    linarith
  have h3 := image_tail hl (x := 15/32) (by norm_num) (by norm_num)
  have h4 := image_tail hl (x := 1/32) (by norm_num) (by norm_num)
  have h5 := image_tail hl (x := 1/2) (by norm_num) (by norm_num)
  have h31 := (hg (15/32) 3 (by norm_num)).trans_lt exp_neg_three_lt
  have h32 := (hg (15/32-1) 3 (by norm_num)).trans_lt exp_neg_three_lt
  have h41 : gaussian s (1/32) ≤ 1 := by simpa using hg (1/32) 0 (by norm_num)
  have h42 := (hg (1/32-1) (7/2) (by norm_num)).trans_lt exp_neg_three_half_lt
  have h51 := (hg (1/2) (7/2) (by norm_num)).trans_lt exp_neg_three_half_lt
  have h52 := (hg (1/2-1) (7/2) (by norm_num)).trans_lt exp_neg_three_half_lt
  have hh := four_trial_gap_formula s
  linarith

def StrictMetastable (s : ℝ) : Prop :=
  StrictLocalMinModTranslation s ∧ ∃ x : V4, Ordered x ∧ energy s x < energy s (uniform 4)

theorem four_strict_metastability {s c : ℝ} (hc : 0 < c) (hz : fourHessianGap c = 0)
    (hcs : c < s) (hl : 14 ≤ s) (hu : s ≤ 16) : StrictMetastable s :=
  ⟨four_strict_local_min_above hc hcs hz, metastableTrial, metastableTrial_ordered,
    four_trial_better hl hu⟩

theorem four_strict_metastability_interval :
    ∃ b : ℝ, b < 16 ∧ ∀ s ∈ Set.Ioo b 16, StrictMetastable s := by
  obtain ⟨c, ⟨hc, hz⟩, _⟩ := fourHessianGap_existsUnique
  have h16 : c < 16 := by
    by_contra! h
    have hp : 0 < fourHessianGap c := sub_pos.mpr (large_parameter_spectral_sign h).2
    linarith
  refine ⟨max 14 c, max_lt (by norm_num) h16, fun s hs => ?_⟩
  exact four_strict_metastability hc hz ((le_max_right _ _).trans_lt hs.1)
    ((le_max_left _ _).trans hs.1.le) hs.2.le



theorem four_critical_parameter_gt_14 {c : ℝ} (hc : 0 < c) (hz : fourHessianGap c = 0) :
    14 < c := by
  have hq := (critical_nome_range hc hz).1
  have h14 : gaussianNome 14 < 1/2 := by
    have hp : (7/10 : ℝ) < Real.pi^2/14 := by
      have hb := Real.pi_gt_d2
      nlinarith [sq_nonneg (Real.pi - 3.14)]
    have he := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 7/10) 5
    norm_num [Finset.sum_range_succ] at he
    have h : (2:ℝ) < Real.exp (Real.pi^2/14) := lt_trans (by linarith) (Real.exp_lt_exp.mpr hp)
    unfold gaussianNome
    rw [neg_div, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num : (0:ℝ) < 1/2)]
    norm_num
    exact h
  by_contra! hl
  have hm := gaussianNome_strictMono.monotoneOn (show c ∈ Set.Ioi 0 from hc)
    (by norm_num : (14:ℝ) ∈ Set.Ioi 0) hl
  linarith

theorem four_strict_metastability_above_threshold {s c : ℝ} (hc : 0 < c)
    (hz : fourHessianGap c = 0) (hcs : c < s) (hu : s ≤ 16) :
    StrictMetastable s :=
  four_strict_metastability hc hz hcs ((four_critical_parameter_gt_14 hc hz).trans hcs).le hu

end GaussianChain
