import GaussianChain.Spectrum

open scoped BigOperators

namespace GaussianChain

private noncomputable def valueAlong {n : ℕ} (x v : Cell n)
    (i j : Fin n) (u : ℝ) : ℝ := x i-x j+u*(v i-v j)

private theorem pair_deriv {n : ℕ} (g g₁ : ℝ → ℝ)
    (h : ∀ y, HasDerivAt g (g₁ y) y) (x v : Cell n) (i j : Fin n) (u : ℝ) :
    HasDerivAt (fun τ => g (valueAlong x v i j τ))
      (g₁ (valueAlong x v i j u) * (v i-v j)) u := by
  have hd := ((hasDerivAt_id u).mul_const (v i-v j)).const_add (x i-x j)
  simpa [valueAlong, id_eq] using (h (valueAlong x v i j u)).comp u hd

noncomputable def energyLine {n : ℕ} (g : ℝ → ℝ) (x v : Cell n) (u : ℝ) : ℝ :=
  energyWith g (fun i => x i+u*v i)

noncomputable def energyLineFirst {n : ℕ} (g₁ : ℝ → ℝ) (x v : Cell n) (u : ℝ) : ℝ :=
  -(∑ i, ∑ j, charge i * charge j *
    g₁ (valueAlong x v i j u) * (v i-v j)) / n

theorem energyLine_hasDerivAt {n : ℕ} (g g₁ : ℝ → ℝ)
    (h : ∀ y, HasDerivAt g (g₁ y) y) (x v : Cell n) (u : ℝ) :
    HasDerivAt (energyLine g x v) (energyLineFirst g₁ x v u) u := by
  have hd (i j : Fin n) :=
    (pair_deriv g g₁ h x v i j u).const_mul (charge i * charge j)
  have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hd i j))
  convert (hs.div_const (n : ℝ)).const_sub 1 using 1
  · funext τ
    simp only [energyLine, energyWith, valueAlong]
    congr 1
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    congr 2
    ring
  · simp only [energyLineFirst, valueAlong]
    simp only [mul_assoc, neg_div]

theorem energyLineFirst_hasDerivAt {n : ℕ} (g₁ g₂ : ℝ → ℝ)
    (h : ∀ y, HasDerivAt g₁ (g₂ y) y) (x v : Cell n) :
    HasDerivAt (energyLineFirst g₁ x v) (secondVariationWith g₂ x v) 0 := by
  have hd (i j : Fin n) :=
    ((pair_deriv g₁ g₂ h x v i j 0).const_mul (charge i * charge j)).mul_const (v i-v j)
  have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hd i j))
  convert hs.neg.div_const (n : ℝ) using 1
  simp only [secondVariationWith, valueAlong, zero_mul, add_zero, pow_two, mul_assoc]

theorem energyLineFirst_hasDerivAt_general {n : ℕ} (g₁ g₂ : ℝ → ℝ)
    (h : ∀ y, HasDerivAt g₁ (g₂ y) y) (x v : Cell n) (u : ℝ) :
    HasDerivAt (energyLineFirst g₁ x v) (secondVariationWith g₂ (x + u • v) v) u := by
  have hd (i j : Fin n) :=
    ((pair_deriv g₁ g₂ h x v i j u).const_mul (charge i * charge j)).mul_const (v i-v j)
  have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hd i j))
  convert hs.neg.div_const (n : ℝ) using 1
  simp only [secondVariationWith, valueAlong, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [show x i + u * v i - (x j + u * v j) = x i - x j + u * (v i - v j) by ring]
  ring

theorem second_derivative_energyLine {n : ℕ} (g g₁ g₂ : ℝ → ℝ)
    (h₁ : ∀ y, HasDerivAt g (g₁ y) y)
    (h₂ : ∀ y, HasDerivAt g₁ (g₂ y) y) (x v : Cell n) :
    deriv (deriv (energyLine g x v)) 0 = secondVariationWith g₂ x v := by
  have h : deriv (energyLine g x v) = energyLineFirst g₁ x v :=
    funext fun u => (energyLine_hasDerivAt g g₁ h₁ x v u).deriv
  rw [h, (energyLineFirst_hasDerivAt g₁ g₂ h₂ x v).deriv]

theorem uniform_four_firstVariation (g : ℝ → ℝ) (odd : Function.Odd g)
    (period : Function.Periodic g 1) (v : V4) :
    energyLineFirst g (uniform 4) v 0 = 0 := by
  have h0 : g 0 = 0 := by
    have h := odd (0 : ℝ)
    simp only [neg_zero] at h
    linarith
  have hhalf : g (1/2) = 0 := by
    have h := period (-(1/2))
    rw [show -(1/2 : ℝ)+1 = 1/2 by norm_num, odd] at h
    linarith
  have hwrap : g (3/4) = -g (1/4) := by
    have h := period (-(1/4))
    rw [show -(1/4 : ℝ)+1 = 3/4 by norm_num, odd] at h
    exact h
  have hnq : g (-(1/4)) = -g (1/4) := odd _
  have hnh : g (-(1/2)) = 0 := by rw [odd, hhalf, neg_zero]
  have hnt : g (-(3/4)) = g (1/4) := by rw [odd, hwrap, neg_neg]
  simp [energyLineFirst, valueAlong, uniform, charge, Fin.sum_univ_succ]
  norm_num [h0, hhalf, hwrap, hnq, hnh, hnt]
  ring

end GaussianChain
