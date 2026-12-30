-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import FirstShell.Defs

@[expose] public section

noncomputable section

namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

private theorem binary_phase_bound {κ : Type} [Fintype κ] (p u v : κ → ℝ)
    (hp : ∀ k, 0 ≤ p k) (h1 : ∑ k, p k = 1)
    (hu : ∀ k, u k = -1 ∨ u k = 1) (hv : ∀ k, v k = -1 ∨ v k = 1)
    (a b : ℝ) (ha : a = -1 ∨ a = 1) (hb : b = -1 ∨ b = 1) :
    0 ≤ 1 + a * (∑ k, p k * u k) + b * (∑ k, p k * v k) +
      a * b * (∑ k, p k * u k * v k) := by
  have hsign : ∀ x y : ℝ, (x = -1 ∨ x = 1) → (y = -1 ∨ y = 1) →
      0 ≤ 1 + x * y := by
    rintro x y (rfl | rfl) (rfl | rfl) <;> norm_num
  rw [← h1, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun k _ => ?_
  calc
    0 ≤ p k * (1 + a * u k) * (1 + b * v k) :=
      mul_nonneg (mul_nonneg (hp k) (hsign a (u k) ha (hu k)))
        (hsign b (v k) hb (hv k))
    _ = _ := by ring

theorem binary_phase_ineq {κ : Type} [Fintype κ] (p u v : κ → ℝ)
    (hp : ∀ k, 0 ≤ p k) (h1 : ∑ k, p k = 1)
    (hu : ∀ k, u k = -1 ∨ u k = 1) (hv : ∀ k, v k = -1 ∨ v k = 1)
    (hm : ∑ k, p k * u k * v k = 0) :
    |∑ k, p k * u k| + |∑ k, p k * v k| ≤ 1 := by
  have h := binary_phase_bound p u v hp h1 hu hv
  rcases le_total 0 (∑ k, p k * u k) with hx | hx <;>
    rcases le_total 0 (∑ k, p k * v k) with hy | hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy]
    linarith only [hm, h (-1) (-1) (Or.inl rfl) (Or.inl rfl)]
  · rw [abs_of_nonneg hx, abs_of_nonpos hy]
    linarith only [hm, h (-1) 1 (Or.inl rfl) (Or.inr rfl)]
  · rw [abs_of_nonpos hx, abs_of_nonneg hy]
    linarith only [hm, h 1 (-1) (Or.inr rfl) (Or.inl rfl)]
  · rw [abs_of_nonpos hx, abs_of_nonpos hy]
    linarith only [hm, h 1 1 (Or.inr rfl) (Or.inr rfl)]

theorem binary_phase_sat {κ : Type} [Fintype κ] (p u v : κ → ℝ)
    (hp : ∀ k, 0 ≤ p k) (h1 : ∑ k, p k = 1)
    (hu : ∀ k, u k = -1 ∨ u k = 1) (hv : ∀ k, v k = -1 ∨ v k = 1)
    (hm : |∑ k, p k * u k| = 1) :
    |∑ k, p k * u k * v k| = |∑ k, p k * v k| := by
  have h := binary_phase_bound p u v hp h1 hu hv
  rcases le_total 0 (∑ k, p k * u k) with hx | hx
  · rw [abs_of_nonneg hx] at hm
    have heq : (∑ k, p k * u k * v k) = ∑ k, p k * v k := by
      linarith only [hm, h (-1) 1 (Or.inl rfl) (Or.inr rfl),
        h (-1) (-1) (Or.inl rfl) (Or.inl rfl)]
    rw [heq]
  · rw [abs_of_nonpos hx] at hm
    have heq : (∑ k, p k * u k * v k) = -(∑ k, p k * v k) := by
      linarith only [hm, h 1 1 (Or.inr rfl) (Or.inr rfl),
        h 1 (-1) (Or.inr rfl) (Or.inl rfl)]
    rw [heq, abs_neg]

end ShellRigidity

end

end
