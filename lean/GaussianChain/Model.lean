import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Tactic

open scoped BigOperators

namespace GaussianChain

abbrev Cell (n : ℕ) := Fin n → ℝ

noncomputable def gaussian (s x : ℝ) : ℝ := Real.exp (-s * x ^ 2)

noncomputable def gaussianSecond (s x : ℝ) : ℝ :=
  (4 * s ^ 2 * x ^ 2 - 2 * s) * gaussian s x

noncomputable def periodicGaussian (s x : ℝ) : ℝ :=
  ∑' k : ℤ, gaussian s (x + k)

noncomputable def periodicSecondSeries (s x : ℝ) : ℝ :=
  ∑' k : ℤ, gaussianSecond s (x + k)

noncomputable def charge {n : ℕ} (i : Fin n) : ℝ := (-1 : ℝ) ^ i.val

noncomputable def energyWith {n : ℕ} (g : ℝ → ℝ) (x : Cell n) : ℝ :=
  1 - (∑ i, ∑ j, charge i * charge j * g (x i - x j)) / n

noncomputable def energy {n : ℕ} (s : ℝ) (x : Cell n) : ℝ :=
  energyWith (periodicGaussian s) x

def Ordered {n : ℕ} (x : Cell n) : Prop :=
  StrictMono x ∧ ∀ i j, x i < x j + 1

noncomputable def uniform (n : ℕ) : Cell n := fun i => (i.val : ℝ) / n

theorem gaussian_hasDerivAt (s x : ℝ) :
    HasDerivAt (gaussian s) ((-2 * s * x) * gaussian s x) x := by
  have h := ((hasDerivAt_pow 2 x).const_mul (-s)).exp
  convert h using 1
  simp only [gaussian]
  ring

theorem gaussianFirst_hasDerivAt (s x : ℝ) :
    HasDerivAt (fun y => (-2 * s * y) * gaussian s y) (gaussianSecond s x) x := by
  have h := ((hasDerivAt_id x).const_mul (-2 * s)).mul (gaussian_hasDerivAt s x)
  convert h using 1
  simp only [gaussianSecond, id_eq]
  ring

theorem energy_translate {n : ℕ} (s a : ℝ) (x : Cell n) :
    energy s (fun i => x i + a) = energy s x := by
  simp only [energy, energyWith, add_sub_add_right_eq_sub]

theorem ordered_translate {n : ℕ} (x : Cell n) (a : ℝ) :
    Ordered (fun i => x i + a) ↔ Ordered x := by
  constructor
  · rintro ⟨h, h'⟩
    refine ⟨fun i j hij => ?_, fun i j => ?_⟩
    · exact (add_lt_add_iff_right a).mp (h hij)
    · specialize h' i j
      dsimp at h'
      linarith
  · rintro ⟨h, h'⟩
    refine ⟨fun i j hij => ?_, fun i j => ?_⟩
    · exact (add_lt_add_iff_right a).mpr (h hij)
    · have := h' i j
      dsimp
      linarith

theorem periodicGaussian_even (s : ℝ) : Function.Even (periodicGaussian s) := by
  intro x
  unfold periodicGaussian
  rw [← (Equiv.neg ℤ).tsum_eq (fun k : ℤ => gaussian s (x + k))]
  apply tsum_congr
  intro k
  simp only [Equiv.neg_apply, Int.cast_neg, gaussian]
  congr 1
  ring

theorem periodicGaussian_periodic (s : ℝ) : Function.Periodic (periodicGaussian s) 1 := by
  intro x
  unfold periodicGaussian
  rw [← (Equiv.addRight (1 : ℤ)).tsum_eq (fun k : ℤ => gaussian s (x + k))]
  apply tsum_congr
  intro k
  change gaussian s (x+1+(k : ℝ)) = gaussian s (x+((k+1 : ℤ) : ℝ))
  push_cast
  congr 1
  ring

noncomputable def metastableTrial : Cell 4 := ![0, 15/32, 1/2, 17/32]

theorem metastableTrial_ordered : Ordered metastableTrial := by
  constructor
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [metastableTrial] at *
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [metastableTrial]

end GaussianChain
