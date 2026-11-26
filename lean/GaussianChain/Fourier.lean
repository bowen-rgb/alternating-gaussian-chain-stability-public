import GaussianChain.Images
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv

open scoped Real FourierTransform Topology
open Asymptotics Filter

namespace GaussianChain

theorem periodicGaussian_fourier {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (periodicGaussian (Real.pi*a) x : ℂ) =
      (1/(a : ℂ)^(1/2 : ℂ)) * (∑' k : ℤ,
        Complex.exp (-(Real.pi : ℂ)/(a : ℂ)*(k : ℂ)^2) * fourier k (x : UnitAddCircle)) := by
  let f : ℝ → ℂ := fun y => Complex.exp (-(Real.pi : ℂ)*(a : ℂ)*(y : ℂ)^2)
  have haC : 0 < (a : ℂ).re := by simpa using ha
  have hfCont : Continuous f := by
    apply Complex.continuous_exp.comp
    exact continuous_const.mul (Complex.continuous_ofReal.pow 2)
  have hF : 𝓕 f = fun y : ℝ =>
      (1/(a : ℂ)^(1/2 : ℂ))*Complex.exp (-(Real.pi : ℂ)/(a : ℂ)*(y : ℂ)^2) :=
    fourier_gaussian_pi haC
  have hF1 : 0 < ((Real.pi*a : ℝ) : ℂ).re := by simpa using mul_pos Real.pi_pos ha
  have hF2 : 0 < ((Real.pi/a : ℝ) : ℂ).re := by simpa using div_pos Real.pi_pos ha
  have fd : f =O[cocompact ℝ] (fun y : ℝ => |y|^(-2 : ℝ)) := by
    simpa [f, Complex.ofReal_mul, neg_mul] using
      (isLittleO_exp_neg_mul_sq_cocompact hF1 (-2)).isBigO
  have fFd : (𝓕 f) =O[cocompact ℝ] (fun y : ℝ => |y|^(-2 : ℝ)) := by
    rw [hF]
    simpa [Complex.ofReal_div, neg_div] using
      ((isLittleO_exp_neg_mul_sq_cocompact hF2 (-2)).isBigO.const_mul_left
        (1/(a : ℂ)^(1/2 : ℂ)))
  have h := Real.tsum_eq_tsum_fourier_of_rpow_decay hfCont
    (show (1 : ℝ) < 2 by norm_num) fd fFd x
  unfold periodicGaussian
  rw [Complex.ofReal_tsum]
  simp_rw [hF] at h
  rw [← tsum_mul_left]
  simpa [f, gaussian, Complex.ofReal_exp, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_intCast, mul_assoc, neg_mul] using h

noncomputable def angularFrequency (k : ℤ) : ℂ :=
  ((2*Real.pi*(k : ℝ) : ℝ) : ℂ)*Complex.I

noncomputable def differentiatedFourierTerm (a : ℝ) (d : ℕ) (k : ℤ) (x : ℝ) : ℂ :=
  (gaussian (Real.pi/a) k : ℂ) * angularFrequency k ^ d * fourier k (x : UnitAddCircle)

private theorem fourier_term_norm (a : ℝ) (d : ℕ) (k : ℤ) (x : ℝ) :
    ‖differentiatedFourierTerm a d k x‖ =
      (2*Real.pi)^d * (|(k : ℝ)|^d * gaussian (Real.pi/a) k) := by
  have hG : 0 < gaussian (Real.pi/a) k := Real.exp_pos _
  have hω : ‖angularFrequency k‖ = (2*Real.pi)*|(k : ℝ)| := by
    simp [angularFrequency, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  have hφ : ‖fourier k (x : UnitAddCircle)‖ = 1 := by
    rw [fourier_apply, Circle.norm_coe]
  simp only [differentiatedFourierTerm, norm_mul, norm_pow, hφ, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hG, hω, mul_pow]
  ring

private theorem differentiated_term_hasDerivAt (a : ℝ) (d : ℕ) (k : ℤ) (x : ℝ) :
    HasDerivAt (differentiatedFourierTerm a d k) (differentiatedFourierTerm a (d+1) k x) x := by
  have h := (hasDerivAt_fourier 1 k x).const_mul
     ((gaussian (Real.pi/a) k : ℂ) * angularFrequency k ^ d)
  unfold differentiatedFourierTerm
  simpa [angularFrequency, pow_succ, Complex.ofReal_mul,
    Complex.ofReal_intCast, mul_assoc, mul_comm, mul_left_comm] using h

theorem fourier_sum_hasDerivAt {a : ℝ} (ha : 0 < a) (d : ℕ) (hd : d+1 ≤ 2) (x : ℝ) :
    HasDerivAt (fun z => ∑' k, differentiatedFourierTerm a d k z)
      (∑' k, differentiatedFourierTerm a (d+1) k x) x := by
  have hs : 0 < Real.pi/a := div_pos Real.pi_pos ha
  have major (m : ℕ) (hm : m ≤ 2) :
      Summable (fun k : ℤ => (2*Real.pi)^m * (|(k : ℝ)|^m * gaussian (Real.pi/a) k)) :=
    (gaussian_weighted_integer_summable hs m hm).mul_left _
  have h0 : Summable (fun k => differentiatedFourierTerm a d k (0 : ℝ)) :=
    Summable.of_norm_bounded (major d (by omega)) (fun k => (fourier_term_norm a d k 0).le)
  exact hasDerivAt_tsum (major (d+1) hd) (differentiated_term_hasDerivAt a d)
    (fun k z => (fourier_term_norm a (d+1) k z).le) h0 x

theorem periodicSecond_fourier {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (periodicSecondSeries (Real.pi*a) x : ℂ) =
      (1/(a : ℂ)^(1/2 : ℂ)) * ∑' k, differentiatedFourierTerm a 2 k x := by
  let c : ℂ := 1/(a : ℂ)^(1/2 : ℂ)
  have hs : 0 < Real.pi*a := mul_pos Real.pi_pos ha
  have hbase : (fun y : ℝ => (periodicGaussian (Real.pi*a) y : ℂ)) =
      fun y => c * ∑' k, differentiatedFourierTerm a 0 k y := by
    funext y
    simpa [c, differentiatedFourierTerm, gaussian, Complex.ofReal_exp, Complex.ofReal_div,
      Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_intCast, neg_div]
      using periodicGaussian_fourier ha y
  have hfirst : (fun y : ℝ => (periodicFirstSeries (Real.pi*a) y : ℂ)) =
      fun y => c * ∑' k, differentiatedFourierTerm a 1 k y := by
    funext y
    have h := (periodicGaussian_hasDerivAt hs y).ofReal_comp
    rw [hbase] at h
    exact h.unique ((fourier_sum_hasDerivAt ha 0 (by norm_num) y).const_mul c)
  have hx := (periodicFirst_hasDerivAt hs x).ofReal_comp
  rw [hfirst] at hx
  exact hx.unique ((fourier_sum_hasDerivAt ha 1 (by norm_num) x).const_mul c)

theorem periodicSecond_cosine {a : ℝ} (ha : 0 < a) (x : ℝ) :
    periodicSecondSeries (Real.pi*a) x =
      (1/a^(1/2 : ℝ)) * ∑' k : ℤ,
        -(2*Real.pi*(k : ℝ))^2 * gaussian (Real.pi/a) k *
          Real.cos (2*Real.pi*(k : ℝ)*x) := by
  have hs : 0 < Real.pi/a := div_pos Real.pi_pos ha
  have hsum : Summable (fun k => differentiatedFourierTerm a 2 k x) :=
    Summable.of_norm_bounded ((gaussian_weighted_integer_summable hs 2 le_rfl).mul_left
      ((2*Real.pi)^2)) (fun k => (fourier_term_norm a 2 k x).le)
  have hc : (1 : ℂ)/(a : ℂ)^(1/2 : ℂ) = ((1/a^(1/2 : ℝ) : ℝ) : ℂ) := by
    push_cast [Complex.ofReal_cpow ha.le]
    norm_num
  have hx := congrArg Complex.re (periodicSecond_fourier ha x)
  rw [hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.ofReal_re] at hx
  rw [hx]
  congr 1
  change Complex.reCLM (∑' k, differentiatedFourierTerm a 2 k x) = _
  rw [Complex.reCLM.map_tsum hsum]
  apply tsum_congr
  intro k
  have hω : angularFrequency k^2 = ((-(2*Real.pi*(k : ℝ))^2 : ℝ) : ℂ) := by
    rw [angularFrequency, mul_pow, Complex.I_sq, Complex.ofReal_neg, Complex.ofReal_pow]
    ring
  have hφ : fourier k (x : UnitAddCircle) =
      Complex.exp (((2*Real.pi*(k : ℝ)*x : ℝ) : ℂ)*Complex.I) := by
    rw [fourier_coe_apply]
    norm_num
    congr 1
    ring
  simp only [Complex.reCLM_apply, differentiatedFourierTerm, hω, hφ,
    ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
  ring

theorem periodicSecond_continuousAt {s : ℝ} (hs : 0 < s) (x : ℝ) :
    ContinuousAt (periodicSecondSeries s) x := by
  let a := s / Real.pi
  have ha : 0 < a := div_pos hs Real.pi_pos
  have hsa : Real.pi * a = s := by dsimp [a]; field_simp [Real.pi_ne_zero]
  have hc : Continuous (fun y : ℝ => ∑' k, differentiatedFourierTerm a 2 k y) := by
    refine continuous_tsum ?_ ((gaussian_weighted_integer_summable
      (div_pos Real.pi_pos ha) 2 le_rfl).mul_left ((2*Real.pi)^2)) ?_
    · exact fun k => continuous_iff_continuousAt.mpr fun y =>
        (differentiated_term_hasDerivAt a 2 k y).continuousAt
    · exact fun k y => (fourier_term_norm a 2 k y).le
  have he (y : ℝ) : periodicSecondSeries s y =
      (1/(a : ℂ)^(1/2 : ℂ) * ∑' k, differentiatedFourierTerm a 2 k y).re := by
    have h := congrArg Complex.re (periodicSecond_fourier ha y)
    simpa [hsa] using h
  rw [funext he]
  exact (Complex.continuous_re.comp (continuous_const.mul hc)).continuousAt



theorem gaussian_moment_summable {s : ℝ} (hs : 0 < s) (d : ℕ) :
    Summable (fun k : ℤ => |(k : ℝ)|^d * gaussian s k) := by
  have hp : 0 < s/2 := by positivity
  have hsum : Summable (fun k : ℤ => gaussian (s/2) k) := by
    simpa using (image_series_summable hp 0).1
  have hlim : Tendsto (fun k : ℤ => |(k : ℝ)|^d * gaussian (s/2) k) cofinite (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_natCast, gaussian] using
      (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact hp (d : ℝ)).comp Int.tendsto_coe_cofinite
  apply hsum.of_norm_bounded_eventually
  filter_upwards [hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with k hk
  change |(k : ℝ)|^d * gaussian (s/2) k < 1 at hk
  have he : gaussian s k = gaussian (s/2) k * gaussian (s/2) k := by
    unfold gaussian
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_abs]
  rw [abs_of_pos (show 0 < gaussian s k from Real.exp_pos _), he, ← mul_assoc]
  simpa using mul_le_mul_of_nonneg_right hk.le
    (show 0 ≤ gaussian (s/2) k from (Real.exp_pos _).le)

theorem fourier_sum_hasDerivAt_all {a : ℝ} (ha : 0 < a) (d : ℕ) (x : ℝ) :
    HasDerivAt (fun z => ∑' k, differentiatedFourierTerm a d k z)
      (∑' k, differentiatedFourierTerm a (d+1) k x) x := by
  have hs : 0 < Real.pi/a := div_pos Real.pi_pos ha
  have major (m : ℕ) :
      Summable (fun k : ℤ => (2*Real.pi)^m * (|(k : ℝ)|^m * gaussian (Real.pi/a) k)) :=
    (gaussian_moment_summable hs m).mul_left _
  have h0 : Summable (fun k => differentiatedFourierTerm a d k (0 : ℝ)) :=
    Summable.of_norm_bounded (major d) (fun k => (fourier_term_norm a d k 0).le)
  exact hasDerivAt_tsum (major (d+1)) (differentiated_term_hasDerivAt a d)
    (fun k z => (fourier_term_norm a (d+1) k z).le) h0 x

noncomputable def gaussianJet (a : ℝ) (d : ℕ) (x : ℝ) : ℝ :=
  (1/(a : ℂ)^(1/2 : ℂ) * ∑' k, differentiatedFourierTerm a d k x).re

theorem gaussianJet_hasDerivAt {a : ℝ} (ha : 0 < a) (d : ℕ) (x : ℝ) :
    HasDerivAt (gaussianJet a d) (gaussianJet a (d+1) x) x := by
  have h := (fourier_sum_hasDerivAt_all ha d x).const_mul (1/(a : ℂ)^(1/2 : ℂ))
  convert (Complex.reCLM.hasFDerivAt.comp x h.hasFDerivAt).hasDerivAt using 1
  simp [gaussianJet]

theorem gaussianJet_zero {a : ℝ} (ha : 0 < a) :
    gaussianJet a 0 = periodicGaussian (Real.pi*a) := by
  funext x
  have h := congrArg Complex.re (periodicGaussian_fourier ha x)
  simpa [gaussianJet, differentiatedFourierTerm, gaussian, Complex.ofReal_exp,
    Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_intCast, neg_div] using h.symm

theorem gaussianJet_iteratedDeriv {a : ℝ} (ha : 0 < a) (d : ℕ) :
    iteratedDeriv d (periodicGaussian (Real.pi*a)) = gaussianJet a d := by
  induction d with
  | zero => simpa using (gaussianJet_zero ha).symm
  | succ d ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext (fun x => (gaussianJet_hasDerivAt ha d x).deriv)

theorem gaussianJet_contDiff {a : ℝ} (ha : 0 < a) (n d : ℕ) :
    ContDiff ℝ n (gaussianJet a d) := by
  induction n generalizing d with
  | zero => exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr
      fun x => (gaussianJet_hasDerivAt ha d x).continuousAt)
  | succ n ih =>
    push_cast
    apply contDiff_succ_iff_deriv.mpr
    refine ⟨fun x => (gaussianJet_hasDerivAt ha d x).differentiableAt, by simp, ?_⟩
    rw [show deriv (gaussianJet a d) = gaussianJet a (d+1) from
      funext (fun x => (gaussianJet_hasDerivAt ha d x).deriv)]
    exact ih (d+1)



theorem gaussianJet_four_cosine {a : ℝ} (ha : 0 < a) (x : ℝ) :
    gaussianJet a 4 x = (1/a^(1/2 : ℝ)) * ∑' k : ℤ,
      (2*Real.pi*(k : ℝ))^4 * gaussian (Real.pi/a) k * Real.cos (2*Real.pi*(k : ℝ)*x) := by
  have hs : 0 < Real.pi/a := div_pos Real.pi_pos ha
  have hsum : Summable (fun k => differentiatedFourierTerm a 4 k x) :=
    Summable.of_norm_bounded ((gaussian_moment_summable hs 4).mul_left ((2*Real.pi)^4))
      (fun k => (fourier_term_norm a 4 k x).le)
  have hc : (1 : ℂ)/(a : ℂ)^(1/2 : ℂ) = ((1/a^(1/2 : ℝ) : ℝ) : ℂ) := by
    push_cast [Complex.ofReal_cpow ha.le]
    norm_num
  rw [gaussianJet, hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  congr 1
  change Complex.reCLM (∑' k, differentiatedFourierTerm a 4 k x) = _
  rw [Complex.reCLM.map_tsum hsum]
  apply tsum_congr
  intro k
  have hI : Complex.I^4 = 1 := by
    rw [show (4:ℕ) = 2*2 by norm_num, pow_mul, Complex.I_sq]
    norm_num
  have hω : angularFrequency k^4 = (((2*Real.pi*(k : ℝ))^4 : ℝ) : ℂ) := by
    rw [angularFrequency, mul_pow, hI, mul_one, Complex.ofReal_pow]
  have hφ : fourier k (x : UnitAddCircle) =
      Complex.exp (((2*Real.pi*(k : ℝ)*x : ℝ) : ℂ)*Complex.I) := by
    rw [fourier_coe_apply]
    norm_num
    congr 1
    ring
  simp only [Complex.reCLM_apply, differentiatedFourierTerm, hω, hφ,
    ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
  ring

end GaussianChain
