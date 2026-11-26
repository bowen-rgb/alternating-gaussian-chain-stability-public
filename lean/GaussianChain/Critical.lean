import GaussianChain.LocalMin
import Mathlib.Analysis.Calculus.Taylor

open scoped BigOperators Topology Matrix
open Filter Set

namespace GaussianChain

noncomputable def energyJet {n : ℕ} (a : ℝ) (d : ℕ) (x v : Cell n) (u : ℝ) : ℝ :=
  (if d = 0 then 1 else 0) - (∑ i, ∑ j, charge i * charge j *
    gaussianJet a d (x i - x j + u * (v i - v j)) * (v i - v j)^d) / n

theorem energyJet_zero {a : ℝ} (ha : 0 < a) {n : ℕ} (x v : Cell n) :
    energyJet a 0 x v = energyLine (periodicGaussian (Real.pi*a)) x v := by
  funext u
  simp only [energyJet, gaussianJet_zero ha, energyLine, energyWith, pow_zero, mul_one]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [show x i - x j + u * (v i-v j) = x i + u*v i - (x j + u*v j) by ring]

theorem energyJet_hasDerivAt {a : ℝ} (ha : 0 < a) {n : ℕ} (d : ℕ) (x v : Cell n) (u : ℝ) :
    HasDerivAt (energyJet a d x v) (energyJet a (d+1) x v u) u := by
  have h (i j : Fin n) :=
    ((gaussianJet_hasDerivAt ha d (x i - x j + u*(v i-v j))).comp u
      (((hasDerivAt_id u).mul_const (v i-v j)).const_add (x i-x j)))
        |>.const_mul (charge i * charge j) |>.mul_const ((v i-v j)^d)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => h i j))
  convert (hsum.div_const (n : ℝ)).const_sub (if d = 0 then 1 else 0) using 1
  simp only [energyJet, Nat.succ_ne_zero, if_false, zero_sub, pow_succ]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem energyLine_iteratedDeriv {a : ℝ} (ha : 0 < a) {n : ℕ} (d : ℕ) (x v : Cell n) :
    iteratedDeriv d (energyLine (periodicGaussian (Real.pi*a)) x v) = energyJet a d x v := by
  induction d with
  | zero => simpa using (energyJet_zero ha x v).symm
  | succ d ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun u => (energyJet_hasDerivAt ha d x v u).deriv

theorem energyLine_contDiff {a : ℝ} (ha : 0 < a) {n : ℕ} (d : ℕ) (x v : Cell n) :
    ContDiff ℝ d (energyLine (periodicGaussian (Real.pi*a)) x v) := by
  unfold energyLine energyWith
  rw [← gaussianJet_zero ha]
  have hg := gaussianJet_contDiff ha d 0
  fun_prop

theorem gaussianJet_periodic {a : ℝ} (ha : 0 < a) (d : ℕ) :
    Function.Periodic (gaussianJet a d) 1 := by
  rw [← gaussianJet_iteratedDeriv ha]
  intro x
  have h : (fun y => periodicGaussian (Real.pi*a) (y+1)) = periodicGaussian (Real.pi*a) :=
    funext (periodicGaussian_periodic _)
  have hx := congrFun (congrArg (iteratedDeriv d) h) x
  rw [iteratedDeriv_comp_add_const] at hx
  exact hx

theorem gaussianJet_parity {a : ℝ} (ha : 0 < a) (d : ℕ) (x : ℝ) :
    gaussianJet a d (-x) = (-1)^d * gaussianJet a d x := by
  rw [← gaussianJet_iteratedDeriv ha]
  have h : (fun y => periodicGaussian (Real.pi*a) (-y)) = periodicGaussian (Real.pi*a) :=
    funext (periodicGaussian_even _)
  have hx := iteratedDeriv_comp_neg d (periodicGaussian (Real.pi*a)) (-x)
  rw [h, neg_neg, smul_eq_mul] at hx
  exact hx

private theorem quarter_four {a : ℝ} (ha : 0 < a) :
    gaussianJet a 4 (- (1/4)) = gaussianJet a 4 (1/4) ∧
    gaussianJet a 4 (- (1/2)) = gaussianJet a 4 (1/2) ∧
    gaussianJet a 4 (3/4) = gaussianJet a 4 (1/4) ∧
    gaussianJet a 4 (- (3/4)) = gaussianJet a 4 (1/4) := by
  have he (x : ℝ) : gaussianJet a 4 (-x) = gaussianJet a 4 x := by
    have h := gaussianJet_parity ha 4 x
    norm_num at h
    exact h
  have hw := gaussianJet_periodic ha 4 (-(1/4))
  rw [show -(1/4 : ℝ)+1 = 3/4 by norm_num, he] at hw
  exact ⟨he _, he _, hw, (he _).trans hw⟩

theorem four_critical_fourth_derivative {a : ℝ} (ha : 0 < a) :
    iteratedDeriv 4 (energyLine (periodicGaussian (Real.pi*a)) (uniform 4) firstCos) 0 =
      2 * (gaussianJet a 4 (1/4) - 4 * gaussianJet a 4 (1/2)) := by
  obtain ⟨hq, hh, hw, hn⟩ := quarter_four ha
  rw [energyLine_iteratedDeriv ha]
  simp [energyJet, uniform, charge, firstCos, Fin.sum_univ_succ]
  norm_num [hq, hh, hw, hn]
  ring

theorem four_critical_third_derivative {a : ℝ} (ha : 0 < a) :
    iteratedDeriv 3 (energyLine (periodicGaussian (Real.pi*a)) (uniform 4) firstCos) 0 = 0 := by
  have ho (x : ℝ) : gaussianJet a 3 (-x) = -gaussianJet a 3 x := by
    have h := gaussianJet_parity ha 3 x
    norm_num at h
    exact h
  have hh := gaussianJet_periodic ha 3 (-(1/2))
  rw [show -(1/2 : ℝ)+1 = 1/2 by norm_num, ho] at hh
  have h0 : gaussianJet a 3 (1/2) = 0 := by linarith
  have hw := gaussianJet_periodic ha 3 (-(1/4))
  rw [show -(1/4 : ℝ)+1 = 3/4 by norm_num, ho] at hw
  have hnq := ho (1/4)
  have hnh : gaussianJet a 3 (-(1/2)) = 0 := by rw [ho,h0,neg_zero]
  have hnt : gaussianJet a 3 (-(3/4)) = gaussianJet a 3 (1/4) := by rw [ho, hw, neg_neg]
  rw [energyLine_iteratedDeriv ha]
  simp [energyJet, uniform, charge, firstCos, Fin.sum_univ_succ]
  norm_num [h0, hw, hnq, hnh, hnt]
  ring



private noncomputable def quarticFrequency (q : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ)^4 * q^(n^2) * (Real.cos (Real.pi*n/2) - 4*Real.cos (Real.pi*n))

private theorem quarticFrequency_negative {q : ℝ} (hq : q ∈ Ioo (1/2) (13/25))
    (hsum : Summable (quarticFrequency q)) :
    (∑' n : ℕ, quarticFrequency q n) < 0 := by
  have hq0 : 0 < q := by linarith [hq.1]
  have hq1 : q ≤ 1 := by linarith [hq.2]
  let u : ℕ → ℝ := fun n => 5*((n : ℝ)+3)^4 * q^((n+3)^2-1)
  have hr : 4*q^7 < 1 := by
    calc
      _ ≤ 4*(13/25 : ℝ)^7 := by gcongr; exact hq.2.le
      _ < _ := by norm_num
  have hu : ∀ n, 0 ≤ u n := fun n => by dsimp [u]; positivity
  have step (n : ℕ) : u (n+1) ≤ (4*q^7)*u n := by
    have he : (n+1+3)^2-1 = ((n+3)^2-1)+7+2*n := by
      have h₁ : (n+1+3)^2 = (n+3)^2+7+2*n := by ring
      have h₂ : 1 ≤ (n+3)^2 := by nlinarith
      omega
    have hl : ((n : ℝ)+1+3)^4 ≤ 4*((n : ℝ)+3)^4 := by
      have hp : (n : ℝ)+1+3 ≤ (4/3)*((n : ℝ)+3) := by linarith [show (0:ℝ) ≤ n by positivity]
      calc
        _ ≤ ((4/3)*((n : ℝ)+3))^4 := by gcongr
        _ ≤ _ := by rw [mul_pow]; gcongr; norm_num
    dsimp [u]
    rw [he, pow_add, pow_add]
    push_cast
    calc
      _ ≤ (5*(4*((n : ℝ)+3)^4)) * (q^((n+3)^2-1)*q^7) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hl (by norm_num)) _ (by positivity) (by positivity)
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hq0.le hq1)
      _ = _ := by ring
  have hmajor := geometric_ratio_tail u (4*q^7) (by positivity) hr hu step
  have htail : (∑' n : ℕ, quarticFrequency q (n+3)) ≤
      q*(405*q^8/(1-4*q^7)) := by
    calc
      _ ≤ ∑' n, q*u n := by
        refine (hsum.comp_injective (fun i j h => Nat.add_right_cancel h : Function.Injective (fun n : ℕ => n+3))).tsum_le_tsum
          (fun n => ?_) (hmajor.1.mul_left q)
        have hc : Real.cos (Real.pi*(n+3 : ℕ)/2) - 4*Real.cos (Real.pi*(n+3 : ℕ)) ≤ 5 := by
          linarith [Real.cos_le_one (Real.pi*(n+3 : ℕ)/2), Real.neg_one_le_cos (Real.pi*(n+3 : ℕ))]
        have he : (n+3)^2 = ((n+3)^2-1)+1 := by
          have : 1 ≤ (n+3)^2 := by
            have hv : 1 ≤ n+3 := by omega
            exact one_le_pow₀ hv
          omega
        unfold quarticFrequency
        calc
          _ ≤ ((n+3 : ℕ) : ℝ)^4 * q^((n+3)^2) * 5 :=
            mul_le_mul_of_nonneg_left hc (by positivity)
          _ = q*u n := by
            rw [he, pow_succ]
            push_cast
            unfold u
            ring
      _ ≤ _ := by
        rw [tsum_mul_left]
        exact mul_le_mul_of_nonneg_left (by simpa [u, show (5 : ℝ)*3^4 = 405 by norm_num] using hmajor.2) hq0.le
  have hconst : 405*q^8/(1-4*q^7) < 6 := by
    calc
      _ ≤ 405*(13/25 : ℝ)^8/(1-4*(13/25 : ℝ)^7) := by
        apply div_le_div₀ (by positivity) _ (by norm_num) _
        · gcongr; exact hq.2.le
        · gcongr; exact hq.2.le
      _ < _ := by norm_num
  have hqcube : (1/2 : ℝ)^3 ≤ q^3 := pow_le_pow_left₀ (by norm_num) hq.1.le _
  rw [← hsum.sum_add_tsum_nat_add 3]
  have h2 : Real.cos (Real.pi*2) = 1 := by rw [mul_comm, Real.cos_two_pi]
  have h2' : Real.cos (Real.pi*2/2) = -1 := by rw [show Real.pi*2/2 = Real.pi by ring, Real.cos_pi]
  have hf0 : quarticFrequency q 0 = 0 := by norm_num [quarticFrequency]
  have hf1 : quarticFrequency q 1 = 4*q := by norm_num [quarticFrequency, Real.cos_pi_div_two, Real.cos_pi]; ring
  have hf2 : quarticFrequency q 2 = -80*q^4 := by norm_num [quarticFrequency, h2, h2']; ring
  norm_num [Finset.sum_range_succ, hf0, hf1, hf2]
  have hneg := mul_le_mul_of_nonneg_left hqcube (show 0 ≤ 80*q by positivity)
  have ht := mul_lt_mul_of_pos_left hconst hq0
  linarith [show 80*q*q^3 = 80*q^4 by ring]

theorem four_critical_quartic_negative {a : ℝ} (ha : 0 < a)
    (hz : fourHessianGap (Real.pi*a) = 0) :
    gaussianJet a 4 (1/4) - 4*gaussianJet a 4 (1/2) < 0 := by
  let q := gaussianNome (Real.pi*a)
  have hq := critical_nome_range (mul_pos Real.pi_pos ha) hz
  let w : ℤ → ℝ := fun k => (2*Real.pi*(k : ℝ))^4 * gaussian (Real.pi/a) k
  let f : ℤ → ℝ := fun k => w k * (Real.cos (Real.pi*k/2) - 4*Real.cos (Real.pi*k))
  have hs (x : ℝ) : Summable (fun k : ℤ => w k * Real.cos (2*Real.pi*k*x)) := by
    refine Summable.of_norm_bounded
      ((gaussian_moment_summable (div_pos Real.pi_pos ha) 4).mul_left ((2*Real.pi)^4)) ?_
    intro k
    have hw : 0 ≤ w k := by dsimp [w]; exact mul_nonneg (by positivity) (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
    calc
      _ ≤ w k := mul_le_of_le_one_right hw (Real.abs_cos_le_one _)
      _ = _ := by
        dsimp [w]
        rw [mul_pow, ← abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ)^4)]
        ring
  have hφ (k : ℤ) :
      w k * Real.cos (2*Real.pi*k*(1/4)) - 4*(w k * Real.cos (2*Real.pi*k*(1/2))) = f k := by
    rw [show 2*Real.pi*(k : ℝ)*(1/4) = Real.pi*k/2 by ring,
      show 2*Real.pi*(k : ℝ)*(1/2) = Real.pi*k by ring]
    dsimp [f]
    ring
  have hfs : Summable f := ((hs (1/4)).sub ((hs (1/2)).mul_left 4)).congr hφ
  have hf_even : Function.Even f := by
    intro k
    simp only [f, w, Int.cast_neg, mul_neg, neg_div, Real.cos_neg, gaussian, neg_sq]
    ring
  have hf_0 : f 0 = 0 := by norm_num [f, w]
  have hfn (n : ℕ) : f (n : ℤ) = (2*Real.pi)^4*quarticFrequency q n := by
    have hp : gaussian (Real.pi/a) ((n : ℕ) : ℝ) = q^(n^2) := by
      unfold gaussian q gaussianNome
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      field_simp [Real.pi_ne_zero, ha.ne']
    simp only [f, w, Int.cast_natCast, quarticFrequency, hp]
    ring
  have hsq : Summable (quarticFrequency q) := by
    have hp : (2*Real.pi)^4 ≠ 0 := by positivity
    have h := ((hfs.comp_injective Int.ofNat_injective).congr hfn).mul_left ((2*Real.pi)^4)⁻¹
    refine h.congr (fun n => ?_)
    change ((2*Real.pi)^4)⁻¹ * ((2*Real.pi)^4*quarticFrequency q n) = _
    rw [← mul_assoc, inv_mul_cancel₀ hp, one_mul]
  have hsign := quarticFrequency_negative hq hsq
  have hsum : (∑' k : ℤ, f k) = 2*(2*Real.pi)^4*(∑' n : ℕ, quarticFrequency q n) := by
    rw [symmetric_int_tsum_nat hfs hf_even hf_0]
    simp_rw [hfn, tsum_mul_left]
    ring
  rw [gaussianJet_four_cosine ha, gaussianJet_four_cosine ha]
  change (1/a^(1/2 : ℝ)) * (∑' k : ℤ, w k*Real.cos (2*Real.pi*k*(1/4))) -
    4*((1/a^(1/2 : ℝ)) * (∑' k : ℤ, w k*Real.cos (2*Real.pi*k*(1/2)))) < 0
  have he : (∑' k : ℤ, w k*Real.cos (2*Real.pi*k*(1/4))) -
      4*(∑' k : ℤ, w k*Real.cos (2*Real.pi*k*(1/2))) = ∑' k : ℤ, f k := by
    rw [← tsum_mul_left, ← (hs (1/4)).tsum_sub ((hs (1/2)).mul_left 4)]
    exact tsum_congr hφ
  calc
    _ = (1/a^(1/2 : ℝ)) * (∑' k : ℤ, f k) := by rw [← he]; ring
    _ < _ := by rw [hsum]; exact mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg (by positivity) hsign)



noncomputable def criticalLine (s : ℝ) : ℝ → ℝ :=
  energyLine (periodicGaussian s) (uniform 4) firstCos

private theorem criticalLine_derivatives {s : ℝ} (hs : 0 < s) (hz : fourHessianGap s = 0) :
    iteratedDeriv 1 (criticalLine s) 0 = 0 ∧
    iteratedDeriv 2 (criticalLine s) 0 = 0 ∧
    iteratedDeriv 3 (criticalLine s) 0 = 0 := by
  have h1 := (uniform_four_stationary hs firstCos).deriv
  have h2 : deriv (deriv (criticalLine s)) 0 = 0 := by
    unfold criticalLine
    rw [four_gaussian_second_derivative hs, firstCos_eigen]
    unfold fourHessianGap at hz
    rw [hz, zero_smul]
    simp
  let a := s / Real.pi
  have ha : 0 < a := div_pos hs Real.pi_pos
  have hsa : Real.pi*a = s := by dsimp [a]; field_simp [Real.pi_ne_zero]
  have h3 := four_critical_third_derivative ha
  rw [hsa] at h3
  exact ⟨by simpa [criticalLine] using h1, by simpa [iteratedDeriv_succ] using h2, h3⟩

private theorem criticalLine_contDiff {s : ℝ} (hs : 0 < s) (n : ℕ) :
    ContDiff ℝ n (criticalLine s) := by
  let a := s / Real.pi
  have h := energyLine_contDiff (div_pos hs Real.pi_pos) n (uniform 4) firstCos
  rwa [show Real.pi*(s/Real.pi) = s by field_simp [Real.pi_ne_zero]] at h

private theorem criticalLine_fourth_negative {s : ℝ} (hs : 0 < s) (hz : fourHessianGap s = 0) :
    iteratedDeriv 4 (criticalLine s) 0 < 0 := by
  let a := s / Real.pi
  have ha : 0 < a := div_pos hs Real.pi_pos
  have hsa : Real.pi*a = s := by dsimp [a]; field_simp [Real.pi_ne_zero]
  have h := four_critical_fourth_derivative ha
  rw [hsa] at h
  have hn := four_critical_quartic_negative ha (by rwa [hsa])
  unfold criticalLine
  rw [h]
  linarith

private theorem criticalLine_taylor3 {s u : ℝ} (hs : 0 < s) (hz : fourHessianGap s = 0)
    (hu : 0 < u) : taylorWithinEval (criticalLine s) 3 (Icc 0 u) 0 u = criticalLine s 0 := by
  obtain ⟨h1, h2, h3⟩ := criticalLine_derivatives hs hz
  have hd (n : ℕ) : iteratedDerivWithin n (criticalLine s) (Icc 0 u) 0 =
      iteratedDeriv n (criticalLine s) 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hu)
      (criticalLine_contDiff hs n).contDiffAt ⟨le_rfl, hu.le⟩
  norm_num [show (3:ℕ) = 2+1 by rfl, show (2:ℕ) = 1+1 by rfl,
    show (1:ℕ) = 0+1 by rfl, taylorWithinEval_succ, hd, h1, h2, h3]

theorem four_critical_taylor {s u : ℝ} (hs : 0 < s) (hz : fourHessianGap s = 0) (hu : 0 < u) :
    ∃ ξ ∈ Ioo 0 u,
      criticalLine s u - criticalLine s 0 =
        iteratedDeriv 4 (criticalLine s) 0 * u^4 / 24 +
          iteratedDeriv 5 (criticalLine s) ξ * u^5 / 120 := by
  obtain ⟨ξ, hξ, h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 4) hu
    (criticalLine_contDiff hs 5).contDiffOn
  have hd : iteratedDerivWithin 4 (criticalLine s) (Icc 0 u) 0 =
      iteratedDeriv 4 (criticalLine s) 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hu)
      (criticalLine_contDiff hs 4).contDiffAt ⟨le_rfl, hu.le⟩
  rw [show (4:ℕ) = 3+1 by rfl, taylorWithinEval_succ, criticalLine_taylor3 hs hz hu] at h
  norm_num [hd, Nat.factorial] at h
  refine ⟨ξ, hξ, ?_⟩
  linarith

private theorem firstCos_ordered {u : ℝ} (hu : 0 < u) (hr : u < 1/8) :
    Ordered (uniform 4 + u • firstCos) := by
  constructor
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      norm_num [uniform, firstCos, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at * <;> linarith
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [uniform, firstCos, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> linarith

theorem four_critical_arbitrarily_small_descent {s : ℝ}
    (hs : 0 < s) (hz : fourHessianGap s = 0) :
    ∀ r : ℝ, 0 < r → ∃ u : ℝ, 0 < u ∧ u < r ∧ Ordered (uniform 4 + u • firstCos) ∧
      energy s (uniform 4 + u • firstCos) < energy s (uniform 4) := by
  have hd : ∀ᶠ x in 𝓝 (0:ℝ), iteratedDeriv 4 (criticalLine s) x < 0 :=
    ((criticalLine_contDiff hs 4).continuous_iteratedDeriv' 4).continuousAt.eventually
      (gt_mem_nhds (criticalLine_fourth_negative hs hz))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hd
  intro r hr
  let u := min (min δ r) (1/8) / 2
  have hu : 0 < u := div_pos (lt_min (lt_min hδ hr) (by norm_num)) (by norm_num)
  have hδu : u < δ := by
    dsimp [u]
    linarith [(min_le_left (min δ r) (1/8)).trans (min_le_left δ r)]
  have hru : u < r := by
    dsimp [u]
    linarith [(min_le_left (min δ r) (1/8)).trans (min_le_right δ r)]
  have h₈ : u < 1/8 := by
    dsimp [u]
    linarith [min_le_right (min δ r) (1/8 : ℝ)]
  obtain ⟨ξ, hξ, h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 3) hu
    (criticalLine_contDiff hs 4).contDiffOn
  have hξn := hball (show ξ ∈ Metric.ball (0:ℝ) δ by
    simpa [Real.dist_eq, abs_of_pos hξ.1] using hξ.2.trans hδu)
  rw [criticalLine_taylor3 hs hz hu] at h
  norm_num [Nat.factorial] at h
  have hneg : iteratedDeriv 4 (criticalLine s) ξ * u^4 / 24 < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hξn (by positivity)) (by norm_num)
  refine ⟨u, hu, hru, firstCos_ordered hu h₈, ?_⟩
  have hh : criticalLine s u < criticalLine s 0 := by linarith
  simpa [criticalLine, energy, energyLine, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hh

end GaussianChain
