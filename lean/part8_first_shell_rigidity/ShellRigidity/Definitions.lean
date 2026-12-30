-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell MeasureTheory Filter FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

/-- For a stationary unit-gap law and a jointly stationary monochromatic field of finite second moment, the correlation agrees for any two multipliers of the same admissible kernel. -/
def ExtensionIndependent : Prop :=
  ∀ (h : ℝ → ℝ) (B C : 𝓢(E4, ℂ)) (P : Measure CountingMeasure) (J : Measure Sample),
    admissible h → multiplier h B → multiplier h C →
    StationaryUnitGapLaw P → joint P J → Integrable (fun ω => ω.2 0 ^ 2) J →
    correlation B J = correlation C J

end ShellRigidity
