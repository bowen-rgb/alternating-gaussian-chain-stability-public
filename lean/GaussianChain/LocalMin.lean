import GaussianChain.QuarterSign
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Group.Constructions

open scoped BigOperators Topology
open Filter Set Metric

namespace GaussianChain

def zeroMean (v : V4) : Prop := v 0 + v 1 + v 2 + v 3 = 0

/-- A strict local minimum on the zero-mean displacement slice. -/
def StrictLocalMinModTranslation (s : ℝ) : Prop :=
  ∃ r > 0, ∀ v : V4, zeroMean v → v ≠ 0 → ‖v‖ < r →
    energy s (uniform 4) < energy s (uniform 4 + v)

private theorem secondVariation_continuous (g : ℝ → ℝ) (hg : Continuous g) :
    Continuous (fun p : V4 × V4 => secondVariationWith g p.1 p.2) := by
  unfold secondVariationWith
  fun_prop

private theorem secondVariation_smul (g : ℝ → ℝ) (x v : V4) (r : ℝ) :
    secondVariationWith g x (r • v) = r^2 * secondVariationWith g x v := by
  simp only [secondVariationWith, Pi.smul_apply, smul_eq_mul]
  have h (i j : Fin 4) :
      charge i * charge j * g (x i - x j) * (r * v i - r * v j)^2 =
      r^2 * (charge i * charge j * g (x i - x j) * (v i - v j)^2) := by ring
  simp_rw [h, ← Finset.mul_sum]
  ring

private theorem positive_in_ball {s c : ℝ} (hc : 0 < c) (hs : c < s)
    (hz : fourHessianGap c = 0) :
    ∃ r > 0, ∀ x : V4, ‖x - uniform 4‖ < r →
      ∀ v : V4, zeroMean v → v ≠ 0 → 0 < secondVariationWith (periodicSecondSeries s) x v := by
  let U := uniform 4
  let g := periodicSecondSeries s
  have hsp := hc.trans hs
  have hg : Continuous g :=
    continuous_iff_continuousAt.mpr (fun x => by
      exact (periodicSecond_continuousAt hsp x))
  let K : Set V4 := sphere 0 1 ∩ {v | zeroMean v}
  have hm : Continuous (fun v : V4 => v 0 + v 1 + v 2 + v 3) := by fun_prop
  have hK : IsCompact K :=
    (isCompact_sphere (0 : V4) 1).inter_right (isClosed_eq hm continuous_const)
  have hpos : ∀ᶠ x in 𝓝 U, ∀ v ∈ K, 0 < secondVariationWith g x v := by
    apply hK.eventually_forall_of_forall_eventually
    intro v hv
    have hvn : ‖v‖ = 1 := by simpa [dist_eq_norm] using hv.1
    have hv0 : v ≠ 0 := by
      intro h
      simp [h] at hvn
    have h := spectral_positive_above hc hs hz v hv.2 hv0
    rw [second_derivative_energyLine _ _ _ (periodicGaussian_hasDerivAt hsp)
      (periodicFirst_hasDerivAt hsp)] at h
    exact (secondVariation_continuous g hg).continuousAt.eventually
      (lt_mem_nhds (show 0 < secondVariationWith g U v from h))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hpos
  refine ⟨r, hr, fun x hx v hv hv0 => ?_⟩
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let w : V4 := ‖v‖⁻¹ • v
  have hw : w ∈ K := by
    constructor
    · simp [w, norm_smul, hnv.ne']
    · change zeroMean w
      unfold zeroMean at *
      simp only [w, Pi.smul_apply, smul_eq_mul]
      calc
        _ = ‖v‖⁻¹ * (v 0 + v 1 + v 2 + v 3) := by ring
        _ = 0 := by rw [hv, mul_zero]
  have hp := hball (show x ∈ ball U r by simpa [dist_eq_norm] using hx) w hw
  change 0 < secondVariationWith g (x : V4) (‖v‖⁻¹ • v) at hp
  rw [secondVariation_smul] at hp
  exact pos_of_mul_pos_right hp (sq_nonneg _)

theorem four_strict_local_min_above {s c : ℝ} (hc : 0 < c) (hs : c < s)
    (hz : fourHessianGap c = 0) : StrictLocalMinModTranslation s := by
  obtain ⟨r, hr, hball⟩ := positive_in_ball hc hs hz
  refine ⟨r, hr, fun v hm hv hvn => ?_⟩
  let U := uniform 4
  have hsp := hc.trans hs
  let F := energyLine (periodicGaussian s) U v
  let J := energyLineFirst (periodicFirstSeries s) U v
  have hF (u : ℝ) : HasDerivAt F (J u) u :=
    energyLine_hasDerivAt _ _ (periodicGaussian_hasDerivAt hsp) _ _ _
  have hJ (u : ℝ) : HasDerivAt J
      (secondVariationWith (periodicSecondSeries s) (U + u • v) v) u :=
    energyLineFirst_hasDerivAt_general _ _ (periodicFirst_hasDerivAt hsp) _ _ _
  have hsmall (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : ‖U + u • v - U‖ < r := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hu.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu.2.le).trans_lt hvn
  have hmonoJ : StrictMonoOn J (Icc (0 : ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun x _ => (hJ x).continuousAt.continuousWithinAt)
    intro u hu
    rw [interior_Icc] at hu
    rw [(hJ u).deriv]
    exact hball _ (hsmall u hu) v hm hv
  have hJ0 : J 0 = 0 := by
    exact uniform_four_firstVariation _ (periodicFirst_odd s) (periodicFirst_periodic s) v
  have hmonoF : StrictMonoOn F (Icc (0 : ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun x _ => (hF x).continuousAt.continuousWithinAt)
    intro u hu
    rw [interior_Icc] at hu
    rw [(hF u).deriv, ← hJ0]
    exact hmonoJ (by simp) ⟨hu.1.le, hu.2.le⟩ hu.1
  have h : F 0 < F 1 := hmonoF (by simp) (by simp) zero_lt_one
  simpa [F, U, energyLine, energy, Pi.add_apply] using h

end GaussianChain
