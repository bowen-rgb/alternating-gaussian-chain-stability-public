import GaussianChain.Variation
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.PSeries

open scoped Matrix

namespace GaussianChain

noncomputable def gaussianFirst (s x : ℝ) : ℝ := (-2 * s * x) * gaussian s x

noncomputable def periodicFirstSeries (s x : ℝ) : ℝ :=
  ∑' k : ℤ, gaussianFirst s (x + k)

private theorem base_envelopes {s : ℝ} (hs : 0 < s) (y : ℝ) :
    gaussian s y ≤ Real.exp (-s*y^2/2) ∧
      y^2 * gaussian s y ≤ (2/s)*Real.exp (-s*y^2/2) ∧
      |y| * gaussian s y ≤ (1+2/s)*Real.exp (-s*y^2/2) := by
  have hmono : gaussian s y ≤ Real.exp (-s*y^2/2) := by
    unfold gaussian
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hs.le (sq_nonneg y)]
  have hsq : y^2 * gaussian s y ≤ (2/s)*Real.exp (-s*y^2/2) := by
    have h := Real.add_one_le_exp (s*y^2/2)
    have hv : y^2 ≤ (2/s)*Real.exp (s*y^2/2) := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hs).2
      nlinarith only [h]
    calc
      y^2 * gaussian s y ≤ ((2/s)*Real.exp (s*y^2/2))*gaussian s y :=
        mul_le_mul_of_nonneg_right hv (Real.exp_pos _).le
      _ = (2/s)*Real.exp (-s*y^2/2) := by
        rw [mul_assoc, gaussian, ← Real.exp_add]
        congr 2
        ring
  refine ⟨hmono, hsq, ?_⟩
  have habs : |y| ≤ y^2+1 := by
    nlinarith [sq_nonneg (|y|-1), sq_abs y]
  calc
    |y| *gaussian s y ≤ (y^2+1)*gaussian s y :=
      mul_le_mul_of_nonneg_right habs (Real.exp_pos _).le
    _ ≤ (1+2/s)*Real.exp (-s*y^2/2) := by
      rw [add_mul, one_mul, add_mul, one_mul]
      linarith

private noncomputable def commonConstant (s : ℝ) : ℝ := 1+2*s*(1+2/s)+4*s^2*(2/s)+2*s

private theorem base_majorant {s : ℝ} (hs : 0 < s) (y : ℝ) :
    ‖gaussian s y‖ ≤ commonConstant s * Real.exp (-s*y^2/2) ∧
    ‖gaussianFirst s y‖ ≤ commonConstant s * Real.exp (-s*y^2/2) ∧
    ‖gaussianSecond s y‖ ≤ commonConstant s * Real.exp (-s*y^2/2) := by
  obtain ⟨hG, h2, h1⟩ := base_envelopes hs y
  have hpos : 0 < gaussian s y := Real.exp_pos _
  have hc1 : 0 ≤ 2*s*(1+2/s) := by positivity
  have hc2 : 0 ≤ 4*s^2*(2/s) := by positivity
  have hle (c : ℝ) (hc : c ≤ commonConstant s) :
      c * Real.exp (-s*y^2/2) ≤ commonConstant s * Real.exp (-s*y^2/2) :=
    mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.norm_eq_abs, abs_of_pos hpos]
    exact hG.trans (by simpa using hle 1 (by unfold commonConstant; linarith))
  · rw [Real.norm_eq_abs, gaussianFirst, abs_mul, abs_of_pos hpos, abs_mul,
      abs_of_nonpos (show -2*s ≤ 0 by linarith), show -(-2*s) = 2*s by ring, mul_assoc]
    calc
      2*s * (|y| * gaussian s y) ≤ (2*s*(1+2/s))*Real.exp (-s*y^2/2) := by
        have h := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2*s by positivity)
        convert h using 1; ring
      _ ≤ _ := hle _ (by unfold commonConstant; linarith)
  · rw [Real.norm_eq_abs, gaussianSecond, abs_mul, abs_of_pos hpos]
    have hpoly : |4*s^2*y^2-2*s| ≤ 4*s^2*y^2+2*s := by
      calc
        _ ≤ |4*s^2*y^2|+|2*s| := abs_sub _ _
        _ = _ := by rw [abs_of_nonneg (show 0 ≤ 4*s^2*y^2 by positivity),
          abs_of_nonneg (show 0 ≤ 2*s by positivity)]
    calc
      |4*s^2*y^2-2*s| * gaussian s y ≤ (4*s^2*y^2+2*s)*gaussian s y :=
        mul_le_mul_of_nonneg_right hpoly hpos.le
      _ ≤ (4*s^2*(2/s)+2*s)*Real.exp (-s*y^2/2) := by
        rw [add_mul, add_mul, mul_assoc (4*s^2), mul_assoc (4*s^2)]
        exact add_le_add (mul_le_mul_of_nonneg_left h2 (by positivity))
          (mul_le_mul_of_nonneg_left hG (by positivity))
      _ ≤ _ := hle _ (by unfold commonConstant; linarith)

private noncomputable def imageBound (s R : ℝ) (k : ℤ) : ℝ :=
  (commonConstant s * Real.exp (s*(R+1)/2))*(Real.exp (-s/2))^k.natAbs

private theorem imageBound_summable {s : ℝ} (hs : 0 < s) (R : ℝ) :
    Summable (imageBound s R) := by
  have hq : Real.exp (-s/2) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hgeom := (summable_geometric_of_lt_one (Real.exp_pos _).le hq).mul_left
    (commonConstant s*Real.exp (s*(R+1)/2))
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa [imageBound] using hgeom

private theorem image_majorant {s : ℝ} (hs : 0 < s) {R x : ℝ} (hx : |x| ≤ R) (k : ℤ) :
    commonConstant s * Real.exp (-s*(x+k)^2/2) ≤ imageBound s R k := by
  have habs : (k.natAbs : ℝ) ≤ (x+(k : ℝ))^2+1+R := by
    have h := abs_sub (x+(k : ℝ)) x
    have h₁ : x+(k : ℝ)-x = (k : ℝ) := by ring
    rw [h₁] at h
    rw [Nat.cast_natAbs, Int.cast_abs]
    have h₂ : |x+(k : ℝ)| ≤ (x+(k : ℝ))^2+1 := by
      nlinarith [sq_nonneg (|x+(k : ℝ)|-1), sq_abs (x+(k : ℝ))]
    linarith
  unfold imageBound
  rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by unfold commonConstant; positivity)
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left habs hs.le]

private theorem image_bounds {s : ℝ} (hs : 0 < s) {R x : ℝ} (hx : |x| ≤ R) (k : ℤ) :
    ‖gaussian s (x+k)‖ ≤ imageBound s R k ∧
    ‖gaussianFirst s (x+k)‖ ≤ imageBound s R k ∧
    ‖gaussianSecond s (x+k)‖ ≤ imageBound s R k := by
  obtain ⟨h0, h1, h2⟩ := base_majorant hs (x+k)
  have h := image_majorant hs hx k
  exact ⟨h0.trans h, h1.trans h, h2.trans h⟩

theorem image_series_summable {s : ℝ} (hs : 0 < s) (x : ℝ) :
    (Summable fun k : ℤ => gaussian s (x+k)) ∧
    (Summable fun k : ℤ => gaussianFirst s (x+k)) ∧
    (Summable fun k : ℤ => gaussianSecond s (x+k)) := by
  have h := imageBound_summable hs |x|
  exact ⟨.of_norm_bounded h (fun k => (image_bounds hs le_rfl k).1),
    .of_norm_bounded h (fun k => (image_bounds hs le_rfl k).2.1),
    .of_norm_bounded h (fun k => (image_bounds hs le_rfl k).2.2)⟩

theorem gaussian_weighted_integer_summable {s : ℝ} (hs : 0 < s) (d : ℕ) (hd : d ≤ 2) :
    Summable (fun k : ℤ => |(k : ℝ)|^d * gaussian s k) := by
  have hc1 : 0 ≤ 2*s*(1+2/s) := by positivity
  have hc2 : 0 ≤ 4*s^2*(2/s) := by positivity
  -- A separate fixed constant is allowed for each degree.
  have hr : Summable (fun k : ℤ => Real.exp (-s*(k : ℝ)^2/2)) := by
    refine Summable.of_norm_bounded (imageBound_summable hs 0) (fun k => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hk := image_majorant hs (R := 0) (x := 0) (by simp) k
    simp only [zero_add] at hk
    have hc : 1 ≤ commonConstant s := by unfold commonConstant; linarith
    have hg : Real.exp (-s*(k : ℝ)^2/2) ≤
        commonConstant s * Real.exp (-s*(k : ℝ)^2/2) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hc (Real.exp_pos (-s*(k : ℝ)^2/2)).le
    exact hg.trans hk
  have h0 : Summable (fun k : ℤ => gaussian s k) := by
    simpa using (image_series_summable hs 0).1
  have hfirst : Summable (fun k : ℤ => |(k : ℝ)| * gaussian s k) :=
    Summable.of_norm_bounded (hr.mul_left (1+2/s)) (fun k => by
      have hg : 0 ≤ gaussian s k := (Real.exp_pos _).le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) hg)]
      exact (base_envelopes hs (k : ℝ)).2.2)
  have hsecond : Summable (fun k : ℤ => |(k : ℝ)|^2 * gaussian s k) :=
    Summable.of_norm_bounded (hr.mul_left (2/s)) (fun k => by
      have hg : 0 ≤ gaussian s k := (Real.exp_pos _).le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hg), sq_abs]
      exact (base_envelopes hs (k : ℝ)).2.1)
  interval_cases d
  · simpa using h0
  · simpa using hfirst
  · exact hsecond

theorem periodicGaussian_hasDerivAt {s : ℝ} (hs : 0 < s) (x : ℝ) :
    HasDerivAt (periodicGaussian s) (periodicFirstSeries s x) x := by
  let R := |x|+1
  have hx : x ∈ Set.Ioo (-R) R := by
    exact abs_lt.mp (by dsimp [R]; linarith)
  exact hasDerivAt_tsum_of_isPreconnected (imageBound_summable hs R) isOpen_Ioo
    (convex_Ioo (-R) R).isPreconnected
    (fun k y _ => HasDerivAt.comp_add_const y (k : ℝ) (gaussian_hasDerivAt s (y+k)))
    (fun k y hy => (image_bounds hs (abs_le.mpr ⟨hy.1.le, hy.2.le⟩) k).2.1)
    hx (image_series_summable hs x).1 hx

theorem periodicFirst_hasDerivAt {s : ℝ} (hs : 0 < s) (x : ℝ) :
    HasDerivAt (periodicFirstSeries s) (periodicSecondSeries s x) x := by
  let R := |x|+1
  have hx : x ∈ Set.Ioo (-R) R := by
    exact abs_lt.mp (by dsimp [R]; linarith)
  exact hasDerivAt_tsum_of_isPreconnected (imageBound_summable hs R) isOpen_Ioo
    (convex_Ioo (-R) R).isPreconnected
    (fun k y _ => HasDerivAt.comp_add_const y (k : ℝ) (gaussianFirst_hasDerivAt s (y+k)))
    (fun k y hy => (image_bounds hs (abs_le.mpr ⟨hy.1.le, hy.2.le⟩) k).2.2)
    hx (image_series_summable hs x).2.1 hx

theorem periodicSecond_even (s : ℝ) : Function.Even (periodicSecondSeries s) := by
  intro x
  unfold periodicSecondSeries
  rw [← (Equiv.neg ℤ).tsum_eq (fun k : ℤ => gaussianSecond s (x + k))]
  apply tsum_congr
  intro k
  simp only [Equiv.neg_apply, Int.cast_neg, gaussianSecond, gaussian]
  rw [show (-x + (k : ℝ))^2 = (x- k)^2 by ring]
  simp [sub_eq_add_neg]

theorem periodicSecond_periodic (s : ℝ) : Function.Periodic (periodicSecondSeries s) 1 := by
  intro x
  unfold periodicSecondSeries
  rw [← (Equiv.addRight (1 : ℤ)).tsum_eq (fun k : ℤ => gaussianSecond s (x+k))]
  apply tsum_congr
  intro k
  change gaussianSecond s (x+1+(k : ℝ)) = gaussianSecond s (x+((k+1 : ℤ) : ℝ))
  push_cast
  congr 1
  ring

theorem four_gaussian_second_derivative {s : ℝ} (hs : 0 < s) (v : V4) :
    deriv (deriv (energyLine (periodicGaussian s) (uniform 4) v)) 0 =
      v ⬝ᵥ (fourMatrix (periodicSecondSeries s (1/4))
          (periodicSecondSeries s (1/2)) *ᵥ v) := by
  rw [second_derivative_energyLine _ _ _ (periodicGaussian_hasDerivAt hs)
    (periodicFirst_hasDerivAt hs)]
  exact uniform_four_secondVariation _ (periodicSecond_even s) (periodicSecond_periodic s) v

end GaussianChain
