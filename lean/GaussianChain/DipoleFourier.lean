import GaussianChain.Dipole
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

open Real Filter Set

namespace GaussianChain

private theorem kernel_cosine {a : ℝ} (ha : 0 < a) (x : ℝ) :
    periodicGaussian (π*a) x =
      (1/a^(1/2 : ℝ)) * ∑' k : ℤ, gaussian (π/a) k * cos (2*π*(k : ℝ)*x) := by
  have hs : 0 < π/a := div_pos pi_pos ha
  let f : ℤ → ℂ := fun k => (gaussian (π/a) k : ℂ) * fourier k (x : UnitAddCircle)
  have hsum : Summable f := by
    refine Summable.of_norm_bounded (gaussian_weighted_integer_summable hs 0 (by omega)) ?_
    intro k
    have hφ : ‖fourier k (x : UnitAddCircle)‖ = 1 := by rw [fourier_apply, Circle.norm_coe]
    dsimp only [f]
    rw [norm_mul, hφ, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (show 0 < gaussian (π/a) k from exp_pos _), pow_zero, one_mul]
  have hc : (1 : ℂ)/(a : ℂ)^(1/2 : ℂ) = ((1/a^(1/2 : ℝ) : ℝ) : ℂ) := by
    push_cast [Complex.ofReal_cpow ha.le]
    norm_num
  rw [← gaussianJet_zero ha, gaussianJet, hc, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  simp only [differentiatedFourierTerm, pow_zero, mul_one]
  congr 1
  change Complex.reCLM (∑' k, f k) = _
  rw [Complex.reCLM.map_tsum hsum]
  apply tsum_congr
  intro k
  have hφ : fourier k (x : UnitAddCircle) = Complex.exp (((2*π*(k : ℝ)*x : ℝ) : ℂ)*Complex.I) := by
    rw [fourier_coe_apply]
    norm_num
    congr 1
    ring
  dsimp only [f, Complex.reCLM_apply]
  rw [hφ, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re]

noncomputable def dipoleEven (q : ℝ) (n : ℕ) : ℝ := q^((4*n+2)^2)
noncomputable def dipoleOdd (q : ℝ) (n : ℕ) : ℝ := q^((2*n+1)^2)

private theorem even_cos_full (n : ℕ) : cos (π*((2*n : ℕ) : ℝ)) = 1 := by
  rw [show π*((2*n : ℕ) : ℝ) = (n : ℤ)*(2*π) by push_cast; ring, cos_int_mul_two_pi]

private theorem odd_cos_full (n : ℕ) : cos (π*((2*n+1 : ℕ) : ℝ)) = -1 := by
  rw [show π*((2*n+1 : ℕ) : ℝ) = (n : ℤ)*(2*π)+π by push_cast; ring,
    cos_int_mul_two_pi_add_pi]

private theorem odd_cos_half (n : ℕ) : cos (π*((2*n+1 : ℕ) : ℝ)/2) = 0 := by
  rw [show π*((2*n+1 : ℕ) : ℝ)/2 = (n : ℝ)*π+π/2 by push_cast; ring,
    cos_add_pi_div_two, sin_nat_mul_pi, neg_zero]

theorem four_dipole_gap_fourier {a : ℝ} (ha : 0 < a) :
    energy (π*a) (uniform 4) - energy (π*a) antipodalDipole =
      (2/a^(1/2 : ℝ)) * ((∑' n, dipoleOdd (gaussianNome (π*a)) n) -
        4*(∑' n, dipoleEven (gaussianNome (π*a)) n)) := by
  let q := gaussianNome (π*a)
  let g : ℤ → ℝ := fun k => gaussian (π/a) k
  let f : ℤ → ℝ := fun k => g k * (2*cos (π*k/2)-1/2-3*cos (π*k)/2)
  have hg : Summable g := by simpa [g] using gaussian_weighted_integer_summable (div_pos pi_pos ha) 0 (by omega)
  have hc (x : ℝ) : Summable (fun k : ℤ => g k * cos (2*π*k*x)) := by
    refine Summable.of_norm_bounded hg (fun k => ?_)
    have hp : 0 < g k := exp_pos _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp]
    exact mul_le_of_le_one_right hp.le (abs_cos_le_one _)
  let qtr : ℕ → ℝ := fun n => f (n : ℤ)
  have hpoint (k : ℤ) : 2*(g k * cos (2*π*k*(1/4))) - g k/2 -
      3*(g k * cos (2*π*k*(1/2)))/2 = f k := by
    rw [show 2*π*(k : ℝ)*(1/4) = π*k/2 by ring, show 2*π*(k : ℝ)*(1/2) = π*k by ring]
    dsimp [f]
    ring
  have hf : Summable f := (((hc (1/4)).mul_left 2).sub (hg.div_const 2) |>.sub
    (((hc (1/2)).mul_left 3).div_const 2)).congr hpoint
  have hsplit : (∑' k : ℤ, f k) = 2*∑' n, qtr n := by
    refine symmetric_int_tsum_nat hf (fun k => ?_) (by norm_num [f])
    simp [f, g, gaussian, mul_neg, neg_div]
  have hq (n : ℕ) : g (n : ℤ) = q^(n^2) := by
    unfold g gaussian q gaussianNome
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    field_simp [pi_ne_zero, ha.ne']
  have hodd (n : ℕ) : qtr (2*n+1) = dipoleOdd q n := by
    simp only [qtr, f, hq, Int.cast_natCast, dipoleOdd, odd_cos_full, odd_cos_half]
    ring
  have hfour (n : ℕ) : qtr (2*(2*n)) = 0 := by
    change f ((2*(2*n) : ℕ) : ℤ) = 0
    have h1 : cos (π*((2*(2*n) : ℕ) : ℝ)/2) = 1 := by
      rw [show π*((2*(2*n) : ℕ) : ℝ)/2 = (n : ℤ)*(2*π) by push_cast; ring, cos_int_mul_two_pi]
    simp only [f, Int.cast_natCast, even_cos_full, h1]
    ring
  have htwo (n : ℕ) : qtr (2*(2*n+1)) = -4*dipoleEven q n := by
    have h1 : cos (π*((2*(2*n+1) : ℕ) : ℝ)/2) = -1 := by
      rw [show π*((2*(2*n+1) : ℕ) : ℝ)/2 = (n : ℤ)*(2*π)+π by push_cast; ring,
         cos_int_mul_two_pi_add_pi]
    simp only [qtr, f, hq, Int.cast_natCast, even_cos_full, h1, dipoleEven]
    rw [show 2*(2*n+1) = 4*n+2 by omega]
    ring
  have hi : Function.Injective (fun n : ℕ => 2*n) := fun i j h => Nat.mul_left_cancel (by norm_num) h
  have hj : Function.Injective (fun n : ℕ => 2*n+1) := fun i j h => hi (Nat.add_right_cancel h)
  have hn : Summable qtr := hf.comp_injective Int.ofNat_injective
  have hnE := hn.comp_injective hi
  have hnO := hn.comp_injective hj
  have hevenSum : (∑' n, qtr (2*n)) = -4 * ∑' n, dipoleEven q n := by
    rw [← tsum_even_add_odd (f := fun n : ℕ => qtr (2*n)) (hnE.comp_injective hi) (hnE.comp_injective hj)]
    simp_rw [hfour, htwo, tsum_zero, zero_add, tsum_mul_left]
  have hfull : (∑' k : ℤ, f k) = 2*((∑' n, dipoleOdd q n)-4*(∑' n, dipoleEven q n)) := by
    rw [hsplit, ← tsum_even_add_odd hnE hnO, hevenSum]
    simp_rw [hodd]
    ring
  rw [four_dipole_gap_formula, kernel_cosine ha, kernel_cosine ha, kernel_cosine ha]
  have hre : (2*(∑' k : ℤ, g k * cos (2*π*k*(1/4))) - (∑' k : ℤ, g k)/2 -
        3*(∑' k : ℤ, g k * cos (2*π*k*(1/2)))/2) = ∑' k, f k := by
    rw [← (hc (1/4)).tsum_mul_left, ← tsum_div_const, ← (hc (1/2)).tsum_mul_left,
      ← tsum_div_const,
      ← ((hc (1/4)).mul_left 2).tsum_sub (hg.div_const 2),
      ← (((hc (1/4)).mul_left 2).sub (hg.div_const 2)).tsum_sub (((hc (1/2)).mul_left 3).div_const 2)]
    exact tsum_congr hpoint
  simp only [mul_zero, cos_zero, mul_one]
  change 2*((1/a^(1/2 : ℝ))*∑' k : ℤ, g k*cos (2*π*k*(1/4))) -
      ((1/a^(1/2 : ℝ))*∑' k : ℤ, g k)/2 -
      3*((1/a^(1/2 : ℝ))*∑' k : ℤ, g k*cos (2*π*k*(1/2)))/2 = _
  calc
    _ = (1/a^(1/2 : ℝ))*(∑' k : ℤ, f k) := by rw [← hre]; ring
    _ = _ := by rw [hfull]; ring



private noncomputable def oddSlopeMajorant (q : ℝ) (n : ℕ) : ℝ :=
  (2*(n : ℝ)+3)^2*q^(4*n^2+12*n+8)

private theorem oddSlopeMajorant_bound {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 7/10) :
    Summable (oddSlopeMajorant q) ∧ (∑' n, oddSlopeMajorant q n) ≤ 9*q^8/(1-3*q^16) := by
  have hq1 : q ≤ 1 := by linarith
  have hr : 3*q^16 < 1 := by
    calc
      _ ≤ 3*(7/10 : ℝ)^16 := by gcongr
      _ < _ := by norm_num
  have h := geometric_ratio_tail (oddSlopeMajorant q) (3*q^16) (by positivity) hr
    (fun n => by unfold oddSlopeMajorant; positivity) (fun n => by
      unfold oddSlopeMajorant
      push_cast
      have he : 4*(n+1)^2+12*(n+1)+8 = (4*n^2+12*n+8)+16+8*n := by ring
      rw [he]
      apply squared_power_step hq hq1
      have hl : 2*((n : ℝ)+1)+3 ≤ (5/3)*(2*(n : ℝ)+3) := by
        linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
      calc
        _ ≤ ((5/3)*(2*(n : ℝ)+3))^2 := pow_le_pow_left₀ (by positivity) hl 2
        _ = (5/3)^2*(2*(n : ℝ)+3)^2 := by rw [mul_pow]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  norm_num [oddSlopeMajorant] at h
  exact h

private noncomputable def dipoleOddTail (q : ℝ) (n : ℕ) : ℝ := q^oddExponent n
private noncomputable def dipoleOddSlope (q : ℝ) (n : ℕ) : ℝ :=
  (oddExponent n : ℝ)*q^(oddExponent n-1)
private noncomputable def dipoleOddNormalized (q : ℝ) : ℝ :=
  (q^3)⁻¹ + ∑' n, dipoleOddTail q n
private noncomputable def dipoleEvenNormalized (q : ℝ) (n : ℕ) : ℝ :=
  q^(16*n^2+16*n)

private theorem normalizedOddSlope_bound {q r : ℝ} (hq : 0 ≤ q) (hqr : q ≤ r)
    (hr : 0 < r) (n : ℕ) : dipoleOddSlope q n ≤ (r^4)⁻¹*oddSlopeMajorant r n := by
  have he : (oddExponent n : ℝ) ≤ (2*(n : ℝ)+3)^2 := by
    unfold oddExponent
    push_cast
    nlinarith
  have hpow : oddExponent n-1+4 = 4*n^2+12*n+8 := by unfold oddExponent; omega
  unfold dipoleOddSlope oddSlopeMajorant
  calc
    _ ≤ (2*(n : ℝ)+3)^2*r^(oddExponent n-1) := by gcongr
    _ = _ := by rw [← hpow, pow_add]; field_simp

private theorem dipoleOddTail_summable {q : ℝ} (hq : 0 < q) (hr : q ≤ 7/10) :
    Summable (dipoleOddTail q) := by
  refine Summable.of_norm_bounded ((oddSlopeMajorant_bound hq.le hr).1.mul_left ((q^4)⁻¹)) (fun n => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ dipoleOddTail q n from pow_nonneg hq.le _)]
  apply le_trans _ (normalizedOddSlope_bound hq.le le_rfl hq n)
  have he : 1 ≤ oddExponent n := by unfold oddExponent; omega
  have hne : (1 : ℝ) ≤ oddExponent n := by exact_mod_cast he
  have hq1 : q ≤ 1 := by linarith
  unfold dipoleOddTail dipoleOddSlope
  rw [show oddExponent n = (oddExponent n-1)+1 by omega, pow_succ]
  simp only [Nat.add_sub_cancel]
  have hpower : q^(oddExponent n-1)*q ≤ q^(oddExponent n-1) :=
    mul_le_of_le_one_right (by positivity) hq1
  exact hpower.trans (le_mul_of_one_le_left (by positivity) (by simpa [show oddExponent n-1+1 = oddExponent n by omega] using hne))

private theorem dipoleOddNormalized_hasDerivAt {q : ℝ} (hq : q ∈ Ioo 0 (7/10)) :
    HasDerivAt dipoleOddNormalized (-3/q^4 + ∑' n, dipoleOddSlope q n) q := by
  let r : ℝ := 7/10
  have hr : 0 < r := by norm_num [r]
  let u : ℕ → ℝ := fun n => (r^4)⁻¹*oddSlopeMajorant r n
  have hu : Summable u := (oddSlopeMajorant_bound hr.le le_rfl).1.mul_left _
  have htail : HasDerivAt (fun x => ∑' n, dipoleOddTail x n) (∑' n, dipoleOddSlope q n) q :=
    hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo (convex_Ioo _ _).isPreconnected
      (fun n x _ => hasDerivAt_pow (oddExponent n) x)
      (fun n x hx => by
        change ‖dipoleOddSlope x n‖ ≤ u n
        rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ dipoleOddSlope x n from
          mul_nonneg (by positivity) (pow_nonneg hx.1.le _))]
        exact normalizedOddSlope_bound hx.1.le hx.2.le hr n)
      hq (dipoleOddTail_summable hq.1 hq.2.le) hq
  have hp : HasDerivAt (fun x : ℝ => (x^3)⁻¹) (-3/q^4) q := by
    convert (hasDerivAt_pow 3 q).inv (pow_ne_zero 3 hq.1.ne') using 1
    field_simp [hq.1.ne']
    norm_num
  exact hp.add htail

private theorem dipoleOddNormalized_strictAnti :
    StrictAntiOn dipoleOddNormalized (Ioo 0 (7/10)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
  · exact fun q hq => (dipoleOddNormalized_hasDerivAt hq).continuousAt.continuousWithinAt
  · rw [interior_Ioo]
    intro q hq
    have hA := oddSlopeMajorant_bound hq.1.le hq.2.le
    have hs := hA.1.mul_left ((q^4)⁻¹)
    have hbound (n : ℕ) := normalizedOddSlope_bound hq.1.le le_rfl hq.1 n
    have hd : Summable (dipoleOddSlope q) := Summable.of_norm_bounded hs (fun n => by
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ dipoleOddSlope q n from
        mul_nonneg (by positivity) (pow_nonneg hq.1.le _))]
      exact hbound n)
    have ht := hd.tsum_le_tsum hbound hs
    rw [tsum_mul_left] at ht
    have hRat : 9*q^8/(1-3*q^16) ≤ 9*(7/10 : ℝ)^8/(1-3*(7/10 : ℝ)^16) := by
      gcongr <;> first | exact hq.1.le | exact hq.2.le
    have hc : (9 : ℝ)*(7/10)^8/(1-3*(7/10)^16) < 3 := by norm_num
    have hsum := ht.trans_lt (mul_lt_mul_of_pos_left (hA.2.trans_lt (hRat.trans_lt hc))
      (inv_pos.mpr (pow_pos hq.1 4)))
    rw [(dipoleOddNormalized_hasDerivAt hq).deriv]
    linarith only [hsum, show -3/q^4 = - (q^4)⁻¹ * 3 by ring]

private theorem normalizedDipoleEven_summable {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    Summable (dipoleEvenNormalized q) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one hq hq') ?_
  intro n
  have he : n ≤ 16*n^2+16*n := by omega
  unfold dipoleEvenNormalized
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hq _)]
  exact pow_le_pow_of_le_one hq hq'.le he

noncomputable def normalizedDipoleGap (q : ℝ) : ℝ :=
  dipoleOddNormalized q - 4*∑' n, dipoleEvenNormalized q n

theorem normalizedDipoleGap_strictAnti : StrictAntiOn normalizedDipoleGap (Ioo 0 (7/10)) := by
  intro a ha b hb hab
  have hA := normalizedDipoleEven_summable ha.1.le (ha.2.trans (by norm_num : (7/10 : ℝ) < 1))
  have hB := normalizedDipoleEven_summable hb.1.le (hb.2.trans (by norm_num : (7/10 : ℝ) < 1))
  have hmono := hA.tsum_le_tsum (fun n => by unfold dipoleEvenNormalized; gcongr; exact ha.1.le) hB
  have ho := dipoleOddNormalized_strictAnti ha hb hab
  unfold normalizedDipoleGap
  linarith

private theorem normalizedDipoleGap_factor {q : ℝ} (hq : q ∈ Ioo 0 (7/10)) :
    (∑' n, dipoleOdd q n) - 4*(∑' n, dipoleEven q n) = q^4*normalizedDipoleGap q := by
  have he (n : ℕ) : dipoleEven q n = q^4*dipoleEvenNormalized q n := by
    unfold dipoleEven dipoleEvenNormalized
    rw [← pow_add]
    congr 1
    ring
  have ho (n : ℕ) : dipoleOdd q (n+1) = q^4*dipoleOddTail q n := by
    unfold dipoleOdd dipoleOddTail oddExponent
    rw [← pow_add]
    congr 1
    ring
  have hs : Summable (dipoleOdd q) :=
    (summable_nat_add_iff 1).mp (((dipoleOddTail_summable hq.1 hq.2.le).mul_left (q^4)).congr (fun n => (ho n).symm))
  rw [hs.tsum_eq_zero_add]
  simp_rw [ho, he, tsum_mul_left]
  unfold normalizedDipoleGap dipoleOddNormalized
  norm_num [dipoleOdd]
  field_simp [hq.1.ne']

private theorem gaussianNome_25_lt : gaussianNome 25 < 7/10 := by
  have hpi := Real.pi_gt_d2
  have hπ : (19/50:ℝ) < π^2/25 := by
    nlinarith [sq_nonneg (π-3.14)]
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 19/50) 3
  norm_num [Finset.sum_range_succ] at h
  have hex : (10/7:ℝ) < exp (π^2/25) := (show (10/7:ℝ) < exp (19/50) by linarith).trans
    (exp_lt_exp.mpr hπ)
  unfold gaussianNome
  rw [neg_div, exp_neg, inv_lt_comm₀ (exp_pos _) (by norm_num : (0:ℝ) < 7/10)]
  norm_num
  exact hex

private theorem dipoleGap_formula_at_s {s : ℝ} (hs : 0 < s) (hs' : s ≤ 25) :
    energy s (uniform 4)-energy s antipodalDipole =
      ((2/(s/π)^(1/2 : ℝ))*(gaussianNome s)^4)*normalizedDipoleGap (gaussianNome s) := by
  let a := s/π
  have ha : 0 < a := div_pos hs pi_pos
  have hsa : π*a = s := by dsimp [a]; field_simp [pi_ne_zero]
  have h := four_dipole_gap_fourier ha
  rw [hsa] at h
  have hq : gaussianNome s ∈ Ioo 0 (7/10) := by
    refine ⟨exp_pos _, ?_⟩
    have hm := gaussianNome_strictMono.monotoneOn (show s ∈ Ioi 0 from hs)
      (by norm_num : (25:ℝ) ∈ Ioi 0) hs'
    exact hm.trans_lt gaussianNome_25_lt
  rw [h, normalizedDipoleGap_factor hq]
  ring

theorem four_dipole_crossing_existsUnique :
    ∃! s, 0 < s ∧ energy s (uniform 4) = energy s antipodalDipole := by
  obtain ⟨d, hd, he⟩ := four_dipole_crossing_exists
  have hd0 : 0 < d := by linarith [hd.1]
  refine ⟨d, ⟨hd0, he⟩, fun s ⟨hs, hse⟩ => ?_⟩
  have hs25 : s < 25 := by
    by_contra! h
    have hh := four_dipole_gap_negative_large h
    linarith
  have hzero {t : ℝ} (ht : 0 < t) (ht' : t < 25) (hEq : energy t (uniform 4) = energy t antipodalDipole) :
      normalizedDipoleGap (gaussianNome t) = 0 := by
    have hp : 0 < (2/(t/π)^(1/2 : ℝ))*(gaussianNome t)^4 := by unfold gaussianNome; positivity
    have h := dipoleGap_formula_at_s ht ht'.le
    rw [hEq, sub_self, eq_comm] at h
    exact (mul_eq_zero.mp h).resolve_left hp.ne'
  have hmem {t : ℝ} (ht : 0 < t) (h25 : t < 25) : gaussianNome t ∈ Ioo 0 (7/10) :=
    ⟨exp_pos _, (gaussianNome_strictMono (show t ∈ Ioi 0 from ht)
      (by norm_num : (25:ℝ) ∈ Ioi 0) h25).trans gaussianNome_25_lt⟩
  exact gaussianNome_strictMono.injOn (show s ∈ Ioi 0 from hs) (show d ∈ Ioi 0 from hd0)
    (normalizedDipoleGap_strictAnti.injOn (hmem hs hs25) (hmem hd0 hd.2)
      ((hzero hs hs25 hse).trans (hzero hd0 hd.2 he).symm))



theorem four_dipole_gap_positive_below {s d : ℝ} (hs : 0 < s) (hsd : s < d)
    (hd : energy d (uniform 4) = energy d antipodalDipole) :
    0 < energy s (uniform 4) - energy s antipodalDipole := by
  have hd0 := hs.trans hsd
  have hd25 : d < 25 := by
    by_contra! h
    have hp := four_dipole_gap_negative_large h
    linarith
  have hs25 := hsd.trans hd25
  have range {t : ℝ} (ht : 0 < t) (h25 : t < 25) : gaussianNome t ∈ Ioo 0 (7/10) :=
    ⟨exp_pos _, (gaussianNome_strictMono (show t ∈ Ioi 0 from ht)
      (by norm_num : (25:ℝ) ∈ Ioi 0) h25).trans gaussianNome_25_lt⟩
  have hp (t : ℝ) (ht : 0 < t) : 0 < (2/(t/π)^(1/2 : ℝ))*(gaussianNome t)^4 := by
    unfold gaussianNome
    positivity
  have hdZ := dipoleGap_formula_at_s hd0 hd25.le
  rw [hd, sub_self, eq_comm] at hdZ
  have hdz := (mul_eq_zero.mp hdZ).resolve_left (hp d hd0).ne'
  have hq := normalizedDipoleGap_strictAnti (range hs hs25) (range hd0 hd25)
    (gaussianNome_strictMono (show s ∈ Ioi 0 from hs) (show d ∈ Ioi 0 from hd0) hsd)
  rw [hdz] at hq
  rw [dipoleGap_formula_at_s hs hs25.le]
  exact mul_pos (hp s hs) hq

theorem four_strict_metastability_until_dipole {s c d : ℝ}
    (hc : 0 < c) (hz : fourHessianGap c = 0) (hcs : c < s) (hsd : s < d)
    (hd : energy d (uniform 4) = energy d antipodalDipole) :
    StrictMetastable s :=
  four_strict_metastability_of_dipole_gap hc hcs hz
    (sub_pos.mp (four_dipole_gap_positive_below (hc.trans hcs) hsd hd))

end GaussianChain
