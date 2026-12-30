-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Binary
public import ShellRigidity.Reflection
public import ShellRigidity.Definitions

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell MeasureTheory Filter FourierTransform
open scoped Classical InnerProductSpace Topology ENNReal SchwartzMap

/-! # Spectra of periodic fields and real signs at the sites -/

def phase (v p : E4) : ℂ :=
  Complex.exp ((2 * Real.pi * ⟪v,p⟫_ℝ : ℝ) * Complex.I)

def band (V : Finset E4) (c : E4 → ℂ) (f : Field) : Prop :=
  (∀ v ∈ V, ‖v‖ = 1) ∧ (∀ v ∈ V, c v ≠ 0) ∧
  ∀ p, (f p : ℂ) = ∑ v ∈ V, c v * phase v p

def flatSites (X : CountingMeasure) (f : Field) : Prop :=
  ∀ p, X.mult p ≠ 0 → f p = 24 ∧ ∀ x : E4, f (p+x) = f (p-x)

def phaseGroup (X : CountingMeasure) : AddSubgroup E4 where
  carrier := {v | ∀ p q, X.mult p ≠ 0 → X.mult q ≠ 0 →
    ∃ k : ℤ, ⟪v, (2:ℝ) • (p-q)⟫_ℝ = k}
  zero_mem' := by intro p q _ _; exact ⟨0, by simp⟩
  add_mem' := by
    intro a b ha hb p q hp hq
    obtain ⟨i,hi⟩ := ha p q hp hq
    obtain ⟨j,hj⟩ := hb p q hp hq
    exact ⟨i+j, by rw [inner_add_left, hi, hj, Int.cast_add]⟩
  neg_mem' := by
    intro a ha p q hp hq
    obtain ⟨i,hi⟩ := ha p q hp hq
    exact ⟨-i, by rw [inner_neg_left, hi, Int.cast_neg]⟩

theorem mem_phaseGroup {X : CountingMeasure} {f : Field} {V : Finset E4} {c : E4 → ℂ}
    (hs : flatSites X f) (hb : band V c f) : ∀ v ∈ V, v ∈ phaseGroup X := by
  intro v hv p q hp hq
  have hpq := period_of_reflections (F := fun y => (f y : ℝ)) (X := X)
    (fun s h => (hs s h).2) p q hp hq
  apply period_integer_phase hb.2.1 _ v hv
  intro x
  change (∑ u ∈ V, c u * phase u (x + (2:ℝ) • (p-q))) = ∑ u ∈ V, c u * phase u x
  rw [← hb.2.2, ← hb.2.2]
  exact congrArg Complex.ofReal (hpq x)

/-- A finite model of the relative phases, with the normalization and exact short
frequency cancellation obtained by sampling the Fourier gap. -/
structure SignModel (X : CountingMeasure) (H κ : Type) [AddCommGroup H]
    [Fintype H] [Fintype κ] where
  label : phaseGroup X →+ H
  point : κ → E4
  start : E4
  prob : κ → ℝ
  sign : H → κ → ℝ
  size : Fintype.card H ≤ 16
  twice : ∀ a : H, a+a = 0
  support : ∀ k, X.mult (point k) ≠ 0
  nonneg : ∀ k, 0 ≤ prob k
  total : ∑ k, prob k = 1
  binary : ∀ a k, sign a k = -1 ∨ sign a k = 1
  mult : ∀ a b k, sign (a+b) k = sign a k * sign b k
  realization : ∀ v : phaseGroup X, ∀ k,
    phase v (point k) = phase v start * (sign (label v) k : ℂ)
  gap : ∀ v : phaseGroup X, (v:E4) ≠ 0 → ‖(v:E4)‖ < 1 →
    ∑ k, prob k * sign (label v) k = 0

def HasSigns (X : CountingMeasure) : Prop :=
  ∃ (H κ : Type) (G : AddCommGroup H) (fH : Fintype H) (fκ : Fintype κ),
    Nonempty (@SignModel X H κ G fH fκ)

end ShellRigidity
