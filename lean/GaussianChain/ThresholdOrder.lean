import GaussianChain.Normalized

open scoped Topology
open Set Filter

namespace GaussianChain

noncomputable def firstAngle (N : ℕ) : ℝ := 2*Real.pi/N

private theorem firstAngle_pos {N : ℕ} (hN : 4 ≤ N) : 0 < firstAngle N := by
  unfold firstAngle
  have : (0:ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  positivity

private theorem firstAngle_le_half_pi {N : ℕ} (hN : 4 ≤ N) :
    firstAngle N ≤ Real.pi/2 := by
  have h : (4:ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hp : (0:ℝ) < N := by linarith
  unfold firstAngle
  apply (div_le_iff₀ hp).2
  nlinarith [mul_nonneg (sub_nonneg.mpr h) Real.pi_pos.le]

private theorem first_cos_range {N : ℕ} (hN : 4 ≤ N) :
    Real.cos (firstAngle N) ∈ Icc 0 1 :=
  ⟨Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [firstAngle_pos hN, Real.pi_pos]) (firstAngle_le_half_pi hN), Real.cos_le_one _⟩

private theorem cosine_range (θ : ℝ) : Real.cos θ ∈ Icc (-1) 1 :=
  ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

theorem first_mode_root_unique {N : ℕ} (hN : 4 ≤ N) :
    ∃! t, t ∈ Icc (4/5) (6/5) ∧ normalizedDispersion t (Real.cos (firstAngle N)) = 0 :=
  normalized_threshold_existsUnique (first_cos_range hN)

theorem long_wave_root_unique :
    ∃! t, t ∈ Icc (4/5) (6/5) ∧ normalizedDispersion t 1 = 0 :=
  normalized_threshold_existsUnique (by norm_num)

theorem first_mode_threshold_order {N M : ℕ} {tN tM : ℝ} (hN : 4 ≤ N) (hNM : N < M)
    (htN : 4/5 ≤ tN) (htM : 4/5 ≤ tM)
    (hN0 : normalizedDispersion tN (Real.cos (firstAngle N)) = 0)
    (hM0 : normalizedDispersion tM (Real.cos (firstAngle M)) = 0) :
    tN < tM := by
  have hM : 4 ≤ M := hN.trans hNM.le
  have hLT : firstAngle M < firstAngle N := by
    unfold firstAngle
    apply div_lt_div_of_pos_left (by positivity : 0 < 2*Real.pi)
    · exact_mod_cast (show 0 < N by omega)
    · exact_mod_cast hNM
  have hZ := Real.strictAntiOn_cos
    ⟨(firstAngle_pos hM).le, le_trans (firstAngle_le_half_pi hM) (by linarith [Real.pi_pos])⟩
    ⟨(firstAngle_pos hN).le, le_trans (firstAngle_le_half_pi hN) (by linarith [Real.pi_pos])⟩ hLT
  exact normalized_threshold_lt_of_angle_cos_lt (cosine_range _) (cosine_range _) hZ htN htM hN0 hM0

theorem first_mode_threshold_lt_long_wave {N : ℕ} {tN tInf : ℝ} (hN : 4 ≤ N)
    (htN : 4/5 ≤ tN) (htInf : 4/5 ≤ tInf)
    (hN0 : normalizedDispersion tN (Real.cos (firstAngle N)) = 0)
    (hInf : normalizedDispersion tInf 1 = 0) :
    tN < tInf := by
  have hZ := Real.strictAntiOn_cos
    (show (0:ℝ) ∈ Icc 0 Real.pi from ⟨le_rfl, Real.pi_pos.le⟩)
    ⟨(firstAngle_pos hN).le, le_trans (firstAngle_le_half_pi hN) (by linarith [Real.pi_pos])⟩
    (firstAngle_pos hN)
  rw [Real.cos_zero] at hZ
  exact normalized_threshold_lt_of_angle_cos_lt (cosine_range _) (by norm_num)
    hZ htN htInf hN0 hInf

theorem normalized_critical_angles {N : ℕ} {t θ : ℝ} (hN : 4 ≤ N) (ht : 4/5 ≤ t)
    (h0 : normalizedDispersion t (Real.cos (firstAngle N)) = 0)
    (hθ : θ ∈ Icc (firstAngle N) Real.pi) :
    0 ≤ normalizedDispersion t (Real.cos θ) ∧
      (normalizedDispersion t (Real.cos θ) = 0 ↔ θ = firstAngle N) := by
  rcases hθ.1.eq_or_lt with h | h
  · subst θ
    simp [h0]
  · have hcos := Real.strictAntiOn_cos
      ⟨(firstAngle_pos hN).le, h.le.trans hθ.2⟩ ⟨(firstAngle_pos hN).le.trans h.le, hθ.2⟩ h
    have hp := normalizedDispersion_strictAnti ht (cosine_range _) (cosine_range _) hcos
    rw [h0] at hp
    exact ⟨hp.le, iff_of_false hp.ne' h.ne'⟩

theorem first_mode_critical_angles {N : ℕ} {t θ : ℝ} (hN : 4 ≤ N) (ht : 4/5 ≤ t)
    (h0 : normalizedDispersion t (Real.cos (firstAngle N)) = 0)
    (hθ : θ ∈ Icc (firstAngle N) Real.pi) :
    0 ≤ dispersion t θ ∧ (dispersion t θ = 0 ↔ θ = firstAngle N) := by
  have hz := normalized_critical_angles hN ht h0 hθ
  have hcos : Real.cos θ < 1 := by
    have hc := Real.strictAntiOn_cos
      (show (0:ℝ) ∈ Icc 0 Real.pi from ⟨le_rfl, Real.pi_pos.le⟩)
      ⟨(firstAngle_pos hN).le.trans hθ.1, hθ.2⟩ ((firstAngle_pos hN).trans_le hθ.1)
    simpa using hc
  rw [dispersion_chebyshev, ← normalizedDispersion_times_weight ht (cosine_range _)]
  have hw := gaussianSecond_two_pos ht
  refine ⟨mul_nonneg (sub_pos.mpr hcos).le (mul_nonneg hz.1 hw.le), ?_⟩
  simp only [mul_eq_zero, (sub_pos.mpr hcos).ne', hw.ne', or_false, false_or, hz.2]



theorem firstAngle_tendsto_zero : Tendsto firstAngle atTop (𝓝 0) := by
  have h := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop (a := 2*Real.pi)
  simpa [firstAngle] using h

theorem first_mode_threshold_tendsto {t : ℕ → ℝ} {tInf : ℝ}
    (ht : ∀ N ≥ 4, 4/5 ≤ t N ∧ normalizedDispersion (t N) (Real.cos (firstAngle N)) = 0)
    (hInf : 4/5 ≤ tInf) (hInf0 : normalizedDispersion tInf 1 = 0) :
    Tendsto t atTop (𝓝 tInf) := by
  have hlt : 4/5 < tInf := by
    rcases hInf.eq_or_lt with h | h
    · have hn := normalized_low_sign (show (1:ℝ) ∈ Icc 0 1 by norm_num)
      rw [h, hInf0] at hn
      exact (lt_irrefl _ hn).elim
    · exact h
  have hcos : Tendsto (fun n => Real.cos (firstAngle n)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      (Real.continuous_cos.continuousAt (x := 0)).tendsto.comp firstAngle_tendsto_zero
  have hcosWithin : Tendsto (fun n => Real.cos (firstAngle n)) atTop (𝓝[Icc (-1) 1] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨hcos, Eventually.of_forall (fun n => cosine_range _)⟩
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    let b := (max a (4/5) + tInf)/2
    have hB : max a (4/5) < tInf := max_lt ha hlt
    have hb0 : 4/5 ≤ b := by dsimp [b]; linarith [le_max_right a (4/5:ℝ)]
    have hb1 : b < tInf := by dsimp [b]; linarith
    have hab : a < b := by dsimp [b]; linarith [le_max_left a (4/5:ℝ)]
    have hn := normalizedDispersion_strictMono (show (1:ℝ) ∈ Icc (-1) 1 by norm_num) hb0 hInf hb1
    change normalizedDispersion b 1 < normalizedDispersion tInf 1 at hn
    rw [hInf0] at hn
    have hnd := ((normalizedDispersion_continuousOn_angle hb0) 1 (by norm_num)).tendsto.comp hcosWithin
    filter_upwards [eventually_ge_atTop 4, hnd.eventually (gt_mem_nhds hn)] with N hN hneg
    obtain ⟨ht0, hz⟩ := ht N hN
    change normalizedDispersion b (Real.cos (firstAngle N)) < 0 at hneg
    have hbt : b < t N := by
      by_contra! h
      have hl := (normalizedDispersion_strictMono (cosine_range (firstAngle N))).monotoneOn ht0 hb0 h
      change normalizedDispersion (t N) (Real.cos (firstAngle N)) ≤
        normalizedDispersion b (Real.cos (firstAngle N)) at hl
      linarith
    exact hab.trans hbt
  · intro a ha
    filter_upwards [eventually_ge_atTop 4] with N hN
    obtain ⟨ht0, hz⟩ := ht N hN
    exact (first_mode_threshold_lt_long_wave hN ht0 hInf hz hInf0).trans ha

end GaussianChain
