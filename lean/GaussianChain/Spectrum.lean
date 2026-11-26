import GaussianChain.Model
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul

open scoped BigOperators Matrix

namespace GaussianChain

abbrev V4 := Cell 4

noncomputable def fourMatrix (a b : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(2*a-b)/2, -a/2, b/2, -a/2;
     -a/2, (2*a-b)/2, -a/2, b/2;
     b/2, -a/2, (2*a-b)/2, -a/2;
     -a/2, b/2, -a/2, (2*a-b)/2]

def translation : V4 := ![1, 1, 1, 1]
def firstCos : V4 := ![1, 0, -1, 0]
def alternating : V4 := ![1, -1, 1, -1]
def firstSin : V4 := ![0, 1, 0, -1]

theorem translation_eigen (a b : ℝ) : fourMatrix a b *ᵥ translation = 0 := by
  ext i
  fin_cases i <;> simp [fourMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, translation] <;> ring

theorem firstCos_eigen (a b : ℝ) : fourMatrix a b *ᵥ firstCos = (a-b) • firstCos := by
  ext i
  fin_cases i <;> simp [fourMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, firstCos] <;> ring

theorem alternating_eigen (a b : ℝ) : fourMatrix a b *ᵥ alternating = (2*a) • alternating := by
  ext i
  fin_cases i <;> simp [fourMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, alternating] <;> ring

theorem firstSin_eigen (a b : ℝ) : fourMatrix a b *ᵥ firstSin = (a-b) • firstSin := by
  ext i
  fin_cases i <;> simp [fourMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, firstSin] <;> ring

theorem modes_span (v : V4) :
    v = ((v 0+v 1+v 2+v 3)/4) • translation + ((v 0-v 2)/2) • firstCos +
      ((v 0-v 1+v 2-v 3)/4) • alternating + ((v 1-v 3)/2) • firstSin := by
  ext i
  fin_cases i <;> simp [translation, firstCos, alternating, firstSin] <;> ring

noncomputable def secondVariationWith {n : ℕ} (g₂ : ℝ → ℝ) (x v : Cell n) : ℝ :=
  -(∑ i, ∑ j, charge i * charge j * g₂ (x i - x j) * (v i - v j)^2) / n

theorem uniform_four_secondVariation (g₂ : ℝ → ℝ) (even : Function.Even g₂)
    (period : Function.Periodic g₂ 1) (v : V4) :
    secondVariationWith g₂ (uniform 4) v =
      v ⬝ᵥ (fourMatrix (g₂ (1/4)) (g₂ (1/2)) *ᵥ v) := by
  have wrap : g₂ (3/4) = g₂ (1/4) := by
    have h := period (-(1/4))
    have eq : -(1/4 : ℝ)+1 = 3/4 := by norm_num
    rw [eq, even] at h
    exact h
  have negQuarter : g₂ (-(1/4)) = g₂ (1/4) := even _
  have negHalf : g₂ (-(1/2)) = g₂ (1/2) := even _
  have negThree : g₂ (-(3/4)) = g₂ (1/4) := (even _).trans wrap
  simp [secondVariationWith, uniform, charge, Fin.sum_univ_succ, fourMatrix, Matrix.mulVec,
    dotProduct]
  norm_num [wrap, negQuarter, negHalf, negThree]
  ring

theorem positive_form (a b : ℝ) (ha : 0 < a) (hb : b < a) (v : V4)
    (mean : v 0 + v 1 + v 2 + v 3 = 0) (nonzero : v ≠ 0) :
    0 < v ⬝ᵥ (fourMatrix a b *ᵥ v) := by
  let p := (v 0-v 2)/2
  let q := (v 1-v 3)/2
  let r := (v 0-v 1+v 2-v 3)/4
  have h : v ⬝ᵥ (fourMatrix a b *ᵥ v) =
      2*(a-b)*(p^2+q^2)+8*a*r^2 := by
    simp [fourMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, p, q, r]
    ring
  have nz : 0 < p^2+q^2+r^2 := by
    by_contra! hn
    have hp : p = 0 := by nlinarith [sq_nonneg p, sq_nonneg q, sq_nonneg r]
    have hq : q = 0 := by nlinarith [sq_nonneg p, sq_nonneg q, sq_nonneg r]
    have hr : r = 0 := by nlinarith [sq_nonneg p, sq_nonneg q, sq_nonneg r]
    apply nonzero
    rw [modes_span v, mean]
    change (0 / 4 : ℝ) • translation + p • firstCos + r • alternating + q • firstSin = 0
    simp [hp, hq, hr]
  rw [h]
  rcases lt_or_ge 0 (p^2+q^2) with h₁ | h₁
  · exact add_pos_of_pos_of_nonneg
      (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hb)) h₁)
      (mul_nonneg (by positivity) (sq_nonneg r))
  · have h₂ : 0 < r^2 := by linarith
    exact add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hb.le)) (by positivity)) (mul_pos (by positivity) h₂)

end GaussianChain
