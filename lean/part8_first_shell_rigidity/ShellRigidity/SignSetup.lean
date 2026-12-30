-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Frequencies
public import FirstShell.Proofs.UnitGapBasics

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell MeasureTheory Filter FourierTransform
open scoped Classical InnerProductSpace Topology ENNReal SchwartzMap

/-! # Sampling at frequencies shorter than one -/

open FirstShell.UnitGapBasics

def weight (X : CountingMeasure) (T : ℝ) (p : E4) : ℝ :=
  2 * ((X.mult p : ℝ) * ((T ^ 4)⁻¹ * stdKernel (T⁻¹ • p)))

def SiteSpan (X : CountingMeasure) : Prop :=
  ∀ v : E4, (∀ p q, X.mult p ≠ 0 → X.mult q ≠ 0 → ⟪v,p-q⟫_ℝ = 0) → v = 0

def signAt (o p v : E4) : ℝ := (phase v (p-o)).re

structure BinaryLabels (X : CountingMeasure) (o : E4) (H : Type) [AddCommGroup H]
    [Fintype H] where
  label : phaseGroup X →+ H
  size : Fintype.card H ≤ 16
  twice : ∀ a : H, a + a = 0
  surj : Function.Surjective label
  constant : ∀ v w : phaseGroup X, label v = label w →
    ∀ p, X.mult p ≠ 0 → signAt o p v = signAt o p w

theorem weight_sum {X : CountingMeasure} (hx : X.UnitGap) {T : ℝ} (ht : 1 ≤ T) :
    HasSum (weight X T) 1 := by
  unfold weight
  simpa only [sub_zero, show (2:ℝ) * (1/2) = 1 by norm_num]
    using (unitGap_stdKernel_hasSum hx ht (0:E4)).mul_left 2

theorem weight_nonneg (X : CountingMeasure) (T : ℝ) (p : E4) : 0 ≤ weight X T p :=
  mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (by positivity) (stdKernel_nonneg _)))

theorem has_site {X : CountingMeasure} (hx : X.UnitGap) : ∃ p, X.mult p ≠ 0 := by
  by_contra! hn
  have h := (weight_sum hx le_rfl).tsum_eq
  simp [weight, hn] at h

end ShellRigidity
