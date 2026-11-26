import GaussianChain.Metastability

open scoped BigOperators Topology
open Filter

namespace GaussianChain

noncomputable def antipodalDipole : V4 := ![0, 1/2, 1/2, 1/2]

noncomputable def separatedDipole (u : ℝ) : V4 := ![0, 1/2-u, 1/2, 1/2+u]

theorem separatedDipole_ordered {u : ℝ} (hu : 0 < u) (hu' : u < 1/2) :
    Ordered (separatedDipole u) := by
  constructor
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [separatedDipole] at * <;> linarith
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [separatedDipole] <;> linarith

theorem four_dipole_gap_formula (s : ℝ) :
    energy s (uniform 4) - energy s antipodalDipole =
      2*periodicGaussian s (1/4) - periodicGaussian s 0/2 -
        3*periodicGaussian s (1/2)/2 := by
  let G := periodicGaussian s
  have even (x : ℝ) : G (-x) = G x := periodicGaussian_even s x
  have hq := even (1/4)
  have hh := even (1/2)
  have hw : G (3/4) = G (1/4) := by
    have h := periodicGaussian_periodic s (-(1/4))
    rw [show -(1/4:ℝ)+1 = 3/4 by norm_num] at h
    exact h.trans hq
  have hn : G (-(3/4)) = G (1/4) := (even _).trans hw
  change energyWith G (uniform 4) - energyWith G antipodalDipole =
    2*G (1/4) - G 0/2 - 3*G (1/2)/2
  norm_num [energyWith, uniform, antipodalDipole, charge, Fin.sum_univ_succ, hq, hh, hw, hn]
  ring

theorem four_admissible_competitor_of_dipole_gap {s : ℝ} (hs : 0 < s)
    (hgap : energy s antipodalDipole < energy s (uniform 4)) :
    ∃ x : V4, Ordered x ∧ energy s x < energy s (uniform 4) := by
  have hG : Continuous (periodicGaussian s) :=
    continuous_iff_continuousAt.mpr (fun x => (periodicGaussian_hasDerivAt hs x).continuousAt)
  have hcoord (i : Fin 4) : Continuous (fun u => separatedDipole u i) := by
    fin_cases i
    · change Continuous (fun _ : ℝ => (0:ℝ))
      exact continuous_const
    · change Continuous (fun u : ℝ => 1/2-u)
      fun_prop
    · change Continuous (fun _ : ℝ => (1/2:ℝ))
      exact continuous_const
    · change Continuous (fun u : ℝ => 1/2+u)
      fun_prop
  have hcont : Continuous (fun u => energy s (separatedDipole u)) := by
    unfold energy energyWith
    fun_prop
  have h0 : separatedDipole 0 = antipodalDipole := by
    ext i
    fin_cases i <;> norm_num [separatedDipole, antipodalDipole]
  have hnear : ∀ᶠ u in 𝓝 (0:ℝ), energy s (separatedDipole u) < energy s (uniform 4) :=
    hcont.continuousAt.eventually (gt_mem_nhds (by simpa [h0] using hgap))
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hnear
  let u := min r (1/2) / 2
  have hu : 0 < u := by dsimp [u]; positivity
  have hru : u < r := by dsimp [u]; linarith [min_le_left r (1/2 : ℝ)]
  have hhalf : u < 1/2 := by dsimp [u]; linarith [min_le_right r (1/2 : ℝ)]
  refine ⟨separatedDipole u, separatedDipole_ordered hu hhalf, hb ?_⟩
  simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hu] using hru

theorem four_strict_metastability_of_dipole_gap {s c : ℝ}
    (hc : 0 < c) (hcs : c < s) (hz : fourHessianGap c = 0)
    (hgap : energy s antipodalDipole < energy s (uniform 4)) : StrictMetastable s :=
  ⟨four_strict_local_min_above hc hcs hz,
    four_admissible_competitor_of_dipole_gap (hc.trans hcs) hgap⟩



private theorem gaussian_neg_rational {s x b : ℝ} (h : b ≤ s*x^2) :
    gaussian s x ≤ Real.exp (-b) := Real.exp_le_exp.mpr (by linarith)

private theorem exp_neg_14_lt : Real.exp (-14) < 1/3000 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 14) 6
  norm_num [Finset.sum_range_succ] at h
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num : (0:ℝ) < 1/3000)]
  norm_num
  linarith

theorem four_dipole_gap_positive_at_16 :
    0 < energy 16 (uniform 4) - energy 16 antipodalDipole := by
  let s : ℝ := 16
  have hs : 0 < s := by norm_num [s]
  have hs' : 14 ≤ s := by norm_num [s]
  have hq := image_lower hs (1/4)
  have hq0 : 9/25 < gaussian s (1/4) := by
    have h := Real.exp_one_lt_d9
    change (9/25:ℝ) < Real.exp (-s*(1/4)^2)
    norm_num [s]
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num : (0:ℝ) < 9/25) (Real.exp_pos _)]
    norm_num
    linarith
  have h0 := image_tail hs' (x := 0) (by norm_num) (by norm_num)
  have hh := image_tail hs' (x := 1/2) (by norm_num) (by norm_num)
  have he0 : gaussian s 0 = 1 := by simp [gaussian]
  have he1 := (gaussian_neg_rational (s:=s) (x:=0-1) (b:=14) (by norm_num [s])).trans_lt exp_neg_14_lt
  have hb (x : ℝ) (hx : x^2 = 1/4) : gaussian s x < 1/25 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 4) 6
    norm_num [Finset.sum_range_succ] at h
    unfold gaussian
    rw [hx, show -s*(1/4) = -4 by norm_num [s],
      Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num : (0:ℝ) < 1/25)]
    norm_num
    linarith
  change 0 < energy s (uniform 4) - energy s antipodalDipole
  rw [four_dipole_gap_formula]
  linarith [hb (1/2) (by norm_num), hb (1/2-1) (by norm_num)]

theorem four_dipole_gap_negative_large {s : ℝ} (hs : 25 ≤ s) :
    energy s (uniform 4) - energy s antipodalDipole < 0 := by
  have hq := image_tail (show 14 ≤ s by linarith) (x := 1/4) (by norm_num) (by norm_num)
  have h0 := image_lower (show 0 < s by linarith) 0
  have hh := image_lower (show 0 < s by linarith) (1/2)
  have he0 : gaussian s 0 = 1 := by simp [gaussian]
  have he1 : gaussian s (1/4) < 11/50 := by
    apply (gaussian_neg_rational (b:=25/16) (by norm_num; linarith)).trans_lt
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 25/16) 5
    norm_num [Finset.sum_range_succ] at h
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num : (0:ℝ) < 11/50)]
    norm_num
    linarith
  have he2 := (gaussian_neg_rational (s:=s) (x:=1/4-1) (b:=14)
    (by norm_num; linarith)).trans_lt exp_neg_14_lt
  rw [four_dipole_gap_formula]
  linarith [show 0 < gaussian s (1/2) from Real.exp_pos _]

theorem periodicGaussian_parameter_continuousOn (x : ℝ) {a : ℝ} (ha : 0 < a) :
    ContinuousOn (fun s => periodicGaussian s x) (Set.Ici a) := by
  unfold periodicGaussian
  refine continuousOn_tsum (fun n => ?_) (image_series_summable ha x).1 (fun n s hs => ?_)
  · exact (show Continuous (fun s : ℝ => gaussian s (x+(n : ℝ))) by
      unfold gaussian
      fun_prop).continuousOn
  · rw [Real.norm_eq_abs, abs_of_pos (show 0 < gaussian s (x+(n : ℝ)) from Real.exp_pos _)]
    unfold gaussian
    apply Real.exp_le_exp.mpr
    have ht : a ≤ s := hs
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg (x+(n:ℝ)))]

theorem four_dipole_crossing_exists :
    ∃ s ∈ Set.Ioo (16:ℝ) 25, energy s (uniform 4) = energy s antipodalDipole := by
  let f := fun s => -(energy s (uniform 4) - energy s antipodalDipole)
  have hc' : ContinuousOn f (Set.Ici 16) := by
    have hg (x : ℝ) := periodicGaussian_parameter_continuousOn x (by norm_num : (0:ℝ) < 16)
    have he : f = fun s => -(2*periodicGaussian s (1/4) - periodicGaussian s 0/2 -
        3*periodicGaussian s (1/2)/2) :=
      funext (fun s => congrArg Neg.neg (four_dipole_gap_formula s))
    rw [he]
    exact (((continuousOn_const.mul (hg (1/4))).sub ((hg 0).div_const _)).sub
      ((continuousOn_const.mul (hg (1/2))).div_const _)).neg
  have h16 : f 16 < 0 := neg_neg_of_pos four_dipole_gap_positive_at_16
  have h25 : 0 < f 25 := neg_pos_of_neg (four_dipole_gap_negative_large le_rfl)
  obtain ⟨s, hs, hz⟩ := intermediate_value_Icc (by norm_num : (16:ℝ) ≤ 25)
    (hc'.mono (fun x (hx : x ∈ Set.Icc (16:ℝ) 25) => hx.1)) ⟨h16.le, h25.le⟩
  have hslo : 16 < s := by
    rcases hs.1.eq_or_lt with h | h
    · subst s
      linarith
    · exact h
  have hshi : s < 25 := by
    rcases hs.2.eq_or_lt with h | h
    · subst s
      linarith
    · exact h
  exact ⟨s, ⟨hslo,hshi⟩, by dsimp [f] at hz; linarith⟩

end GaussianChain
