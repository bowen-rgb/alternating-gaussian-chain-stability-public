import GaussianChain.Images
import GaussianChain.Bounds

open scoped BigOperators Matrix

namespace GaussianChain

theorem periodicFirst_odd (s : ℝ) : Function.Odd (periodicFirstSeries s) := by
  intro x
  unfold periodicFirstSeries
  rw [← tsum_neg]
  rw [← (Equiv.neg ℤ).tsum_eq (fun k : ℤ => -gaussianFirst s (x+k))]
  apply tsum_congr
  intro k
  simp only [Equiv.neg_apply, Int.cast_neg, gaussianFirst, gaussian]
  rw [show (-x+(k : ℝ))^2 = (x+ -(k : ℝ))^2 by ring]
  ring

theorem periodicFirst_periodic (s : ℝ) : Function.Periodic (periodicFirstSeries s) 1 := by
  intro x
  unfold periodicFirstSeries
  rw [← (Equiv.addRight (1 : ℤ)).tsum_eq (fun k : ℤ => gaussianFirst s (x+k))]
  apply tsum_congr
  intro k
  change gaussianFirst s (x+1+(k : ℝ)) = gaussianFirst s (x+((k+1 : ℤ) : ℝ))
  push_cast
  congr 1
  ring

theorem uniform_four_stationary {s : ℝ} (hs : 0 < s) (v : V4) :
    HasDerivAt (energyLine (periodicGaussian s) (uniform 4) v) 0 0 := by
  have h := energyLine_hasDerivAt _ _ (periodicGaussian_hasDerivAt hs) (uniform 4) v 0
  rw [uniform_four_firstVariation _ (periodicFirst_odd s) (periodicFirst_periodic s)] at h
  exact h

theorem periodicSecond_quarter_lower {s : ℝ} (hs : 16 ≤ s) :
    (s^2/8)*Real.exp (-s/16) ≤ periodicSecondSeries s (1/4) := by
  have hp : 0 < s := by linarith
  have nonneg (k : ℤ) : 0 ≤ gaussianSecond s (1/4+(k : ℝ)) := by
    have hsq : (1/4 : ℝ)^2 ≤ (1/4+(k : ℝ))^2 := by
      by_cases h : 0 ≤ k
      · have h' : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h
        have hq : (1/4 : ℝ) ≤ 1/4+(k : ℝ) := by linarith
        exact pow_le_pow_left₀ (by norm_num) hq 2
      · have h' : (k : ℝ) ≤ (-1 : ℝ) := by
          have hh : k ≤ -1 := by omega
          exact_mod_cast hh
        have hq : (1/4 : ℝ) ≤ -(1/4+(k : ℝ)) := by linarith
        calc
          _ ≤ (-(1/4+(k : ℝ)))^2 := pow_le_pow_left₀ (by norm_num) hq 2
          _ = _ := by ring
    have hh : 4*s^2*(1/4+(k : ℝ))^2 ≥ 4*s^2*((1/4 : ℝ)^2) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have hs2 := mul_le_mul_of_nonneg_left hs hp.le
    have hcoef : 0 ≤ 4*s^2*(1/4+(k : ℝ))^2-2*s := by nlinarith
    exact mul_nonneg hcoef (Real.exp_pos _).le
  have hsum := (image_series_summable hp (1/4)).2.2
  have hterm := hsum.sum_le_tsum ({0} : Finset ℤ) (fun k _ => nonneg k)
  have hbase : gaussianSecond s (1/4) ≤ periodicSecondSeries s (1/4) := by
    simpa [periodicSecondSeries] using hterm
  apply le_trans _ hbase
  unfold gaussianSecond gaussian
  rw [show -s*(1/4 : ℝ)^2 = -s/16 by ring]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  nlinarith [mul_le_mul_of_nonneg_left hs hp.le]

end GaussianChain
