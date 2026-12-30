-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Definitions
public import FirstShell.Proofs.CampbellDiffraction

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell MeasureTheory Filter FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

def shellTest (f : 𝓢(E4, ℂ)) : Prop :=
  (∀ ξ : E4, ‖ξ‖ ^ 2 = 1 → f ξ = 1) ∧
  ∀ ξ : E4, ∀ n : ℕ, ‖ξ‖ ^ 2 = (n:ℝ) → n ≠ 1 → f ξ = 0

def cubeCount (X : CountingMeasure) : ℝ :=
  (FirstShell.CampbellDiffraction.countingMeasureOf X).real unitCube

def CheckerMass : Prop :=
  ∀ (P : Measure CountingMeasure) (η : Measure E4),
    StationaryUnitGapLaw P → IsDiffraction P η → checkerboards P → shellMass η = 24

end ShellRigidity
