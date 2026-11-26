import GaussianChain.Dispersion

open scoped BigOperators
open Polynomial Polynomial.Chebyshev

namespace GaussianChain

private theorem dividedChebyshev_zero : dividedChebyshev 0 = 0 := by
  simp [dividedChebyshev, T_zero]

theorem dividedChebyshev_one : dividedChebyshev 1 = 1 := by
  have h := dividedChebyshev_mul 1
  norm_num [T_one] at h
  have hn : (X - 1 : ℝ[X]) ≠ 0 := by
    simpa using (X_sub_C_ne_zero (1:ℝ))
  apply mul_left_cancel₀ hn
  simpa using h

private theorem dividedChebyshev_recurrence (j : ℕ) :
    dividedChebyshev (j+2) - dividedChebyshev (j+1) =
      dividedChebyshev (j+1) - dividedChebyshev j + 2 * T ℝ ((j : ℤ)+1) := by
  have hn : (X - C (1:ℝ)) ≠ 0 := X_sub_C_ne_zero _
  apply mul_left_cancel₀ hn
  simp only [mul_sub, mul_add, dividedChebyshev_mul]
  push_cast
  rw [T_add_two]
  simp only [C_1]
  ring

private theorem dividedChebyshev_step (j : ℕ) :
    dividedChebyshev (j+1) - dividedChebyshev j =
      1 + 2*∑ k ∈ Finset.range j, T ℝ ((k : ℤ)+1) := by
  induction j with
  | zero => simp [dividedChebyshev_one, dividedChebyshev_zero]
  | succ j ih =>
    rw [dividedChebyshev_recurrence, ih, Finset.sum_range_succ]
    ring

private noncomputable def fejerPolynomial (j : ℕ) : ℝ[X] :=
  C (j : ℝ) + 2 * ∑ k ∈ Finset.range j, C ((j : ℝ)-(k+1 : ℕ)) * T ℝ ((k : ℤ)+1)

theorem dividedChebyshev_fejer (j : ℕ) : dividedChebyshev j = fejerPolynomial j := by
  induction j with
  | zero => simp [fejerPolynomial, dividedChebyshev_zero]
  | succ j ih =>
    have h := dividedChebyshev_step j
    rw [ih] at h
    rw [sub_eq_iff_eq_add] at h
    rw [h]
    unfold fejerPolynomial
    rw [Finset.sum_range_succ]
    have hdiff (k : ℕ) :
        C (((j+1 : ℕ) : ℝ)-(k+1 : ℕ)) * T ℝ ((k : ℤ)+1) =
          C ((j : ℝ)-(k+1 : ℕ)) * T ℝ ((k : ℤ)+1) + T ℝ ((k : ℤ)+1) := by
      have he : (((j+1 : ℕ) : ℝ)-(k+1 : ℕ)) = ((j : ℝ)-(k+1 : ℕ))+1 := by
        push_cast
        ring
      rw [he, C_add, C_1, add_mul, one_mul]
    simp only [sub_self, map_zero, zero_mul, add_zero, hdiff, Finset.sum_add_distrib]
    simp only [Nat.cast_add, Nat.cast_one, C_add, C_1]
    ring

private theorem abs_derivative_cheb (k : ℕ) {z : ℝ} (hz : z ∈ Set.Ioo (-1) 1) :
    |(T ℝ ((k : ℤ)+1)).derivative.eval z| ≤ ((k : ℝ)+1)^2 := by
  let θ := Real.arccos z
  have hcos : Real.cos θ = z := Real.cos_arccos hz.1.le hz.2.le
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi
    (Real.arccos_pos.mpr hz.2) (Real.arccos_lt_pi.mpr hz.1)
  have hU := U_real_cos θ (k : ℤ)
  rw [hcos] at hU
  have hbound := sin_nat_mul_bound (k+1) θ
  push_cast at hbound hU
  rw [← hU, abs_mul, abs_of_pos hs] at hbound
  have hle : |(U ℝ (k : ℤ)).eval z| ≤ (k : ℝ)+1 :=
    le_of_mul_le_mul_right hbound hs
  rw [T_derivative_eq_U, add_sub_cancel_right, eval_mul, eval_intCast, abs_mul]
  push_cast
  rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ (k : ℝ)+1)]
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left hle (by positivity)

private theorem fejer_moment (j : ℕ) :
    2 * (∑ k ∈ Finset.range j, ((j : ℝ)-(k+1 : ℕ))*((k : ℝ)+1)^2) =
      (j : ℝ)^2 * ((j : ℝ)^2-1) / 6 := by
  have hs (n : ℕ) : (∑ k ∈ Finset.range n, ((k : ℝ)+1)^2) =
      (n : ℝ)*((n : ℝ)+1)*(2*(n : ℝ)+1)/6 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have hsum :
        (∑ k ∈ Finset.range j, (((j+1 : ℕ) : ℝ)-(k+1 : ℕ))*((k : ℝ)+1)^2) =
          (∑ k ∈ Finset.range j, ((j : ℝ)-(k+1 : ℕ))*((k : ℝ)+1)^2) +
            ∑ k ∈ Finset.range j, ((k : ℝ)+1)^2 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      push_cast
      ring
    rw [hsum, sub_self, zero_mul, add_zero, mul_add, ih, hs]
    push_cast
    ring

theorem dividedChebyshev_derivative_bound (j : ℕ) {z : ℝ} (hz : z ∈ Set.Ioo (-1) 1) :
    |(dividedChebyshev j).derivative.eval z| ≤ (j : ℝ)^2 * ((j : ℝ)^2-1) / 6 := by
  rw [dividedChebyshev_fejer, fejerPolynomial, ← fejer_moment]
  have htwo : derivative (2 : ℝ[X]) = 0 := by
    rw [show (2 : ℝ[X]) = 1+1 by norm_num, derivative_add, derivative_one, add_zero]
  simp only [derivative_add, derivative_C, zero_add, derivative_mul, htwo,
    zero_mul, derivative_sum, eval_mul, eval_ofNat, eval_finset_sum, eval_C]
  rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ ∑ k ∈ Finset.range j, |((j : ℝ)-(k+1 : ℕ)) * (T ℝ ((k : ℤ)+1)).derivative.eval z| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro k hk
      have hkj : (k+1 : ℕ) ≤ j := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
      have hc : 0 ≤ (j : ℝ)-(k+1 : ℕ) := sub_nonneg.mpr (by exact_mod_cast hkj)
      rw [abs_mul, abs_of_nonneg hc]
      exact mul_le_mul_of_nonneg_left (abs_derivative_cheb k hz) hc

end GaussianChain
