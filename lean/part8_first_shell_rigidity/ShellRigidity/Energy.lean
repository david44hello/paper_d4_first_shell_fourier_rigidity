-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Waves
public import ShellRigidity.SignSetup

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell MeasureTheory Filter FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

/-! # A fixed lower semicontinuous spatial average, exact on suitably separated spectra -/

open FirstShell.UnitGapBasics

def decayWeight (x : E4) := (1 + ‖x‖) ^ (-(6:ℤ))

def weightedMass (f : Field) : ℝ≥0∞ :=
  ∫⁻ x : E4, ENNReal.ofReal (decayWeight x * f x ^ 2) ∂volume

def weightMass : ℝ≥0∞ := ∫⁻ x : E4, ENNReal.ofReal (decayWeight x) ∂volume

def averagedEnergy (f : Field) : ℝ≥0∞ :=
  ∫⁻ y : E4, ∫⁻ x : E4,
    ENNReal.ofReal (stdKernel x * decayWeight y * f (x+y) ^ 2) ∂volume ∂volume

def base : Set CountingMeasure :=
  {X | X.TranslationBounded ∧ X.UnitGap ∧ ¬X.IsRigidD4}

def level (m : ℕ) : Set Field := {f | mono f ∧ weightedMass f ≤ m}

def loss (B : 𝓢(E4, ℂ)) (a : Marked) : ℝ :=
  localSquare B a - 48 * siteValue a + 24 ^ 2

def good (B : 𝓢(E4, ℂ)) (r : ℕ) (δ : ℝ) : Set Sample :=
  {ω | ∀ p : E4, ‖p‖ < r → ω.1.mult p ≠ 0 → loss B (ω,p) ≤ δ}

def normalized (J : Measure Sample) : Prop :=
  ∃ P : Measure CountingMeasure, StationaryUnitGapLaw P ∧ nonChecker P ∧
    joint P J ∧ moment J = 24

end ShellRigidity
