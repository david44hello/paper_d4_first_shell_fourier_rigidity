-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Definitions

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell MeasureTheory Filter FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

/-- Vague convergence on real continuous compactly supported functions. -/
def vague (μ : ℕ → Measure E4) (ν : Measure E4) : Prop :=
  ∀ f : E4 → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun n => ∫ x, f x ∂μ n) atTop (𝓝 (∫ x, f x ∂ν))

def allowedLaw (P : Measure CountingMeasure) (η : Measure E4) : Prop :=
  StationaryUnitGapLaw P ∧ nonChecker P ∧ IsDiffraction P η

/-- Sequential compactness of diffractions of noncheckerboard stationary unit-gap laws,
from Part III of The first diffraction shell and the high-density Gaussian problem
in four dimensions. The closedness assertion there invokes the one-ball theorem. -/
def CompactDiffractions : Prop :=
  ∀ (P : ℕ → Measure CountingMeasure) (η : ℕ → Measure E4),
    (∀ n, allowedLaw (P n) (η n)) →
    ∃ (Q : Measure CountingMeasure) (ν : Measure E4) (φ : ℕ → ℕ),
      allowedLaw Q ν ∧ StrictMono φ ∧ vague (η ∘ φ) ν

/-- Local finiteness of the positive tempered diffraction in Part I. -/
def LocalFiniteness : Prop :=
  ∀ (P : Measure CountingMeasure) (η : Measure E4),
    StationaryUnitGapLaw P → IsDiffraction P η → IsFiniteMeasureOnCompacts η

end ShellRigidity
