-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Claims
public import FirstShell.Proofs.GaussianComparison

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell MeasureTheory Filter FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

/-- The small-parameter consequence of the sharp theorem uses a zero matrix. -/
theorem gaussian_of_sharp (h : SharpBound)
    {P : Measure CountingMeasure} {η : Measure E4} {A : Set ℝ}
    (hp : StationaryUnitGapLaw P) (hn : nonChecker P)
    (hη : IsDiffraction P η) (ha : prescribed A) (hr : restrictedRadii η A) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a < a₀ →
      ∃ Y : CountingMeasure, Y.Simple ∧ Y.HalfDensity ∧
        Y.gaussianEnergy a < ENNReal.ofReal (energyD4 a) := by
  obtain ⟨hle,heq⟩ := h P η A hp hη ha hr
  have hlt : shellMass η < 24 := by
    apply lt_of_le_of_ne hle
    intro he
    haveI := hp.1
    obtain ⟨X,hX,hno⟩ := ((heq.mp he).and hn).exists
    exact hno hX
  apply FirstShell.GaussianComparison.gaussian_improvement_of_reweighted_mass_lt_24
    P hp η hη 0 (by simp [Matrix.IsSymm]) (by simp)
  simpa [shellMass] using hlt

end ShellRigidity
