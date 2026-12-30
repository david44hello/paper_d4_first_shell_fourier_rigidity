-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Rigidity
public import Cell.Energy
public import Cell.FiniteDiffraction
public import Cell.Diffraction

@[expose] public section
noncomputable section
namespace Cell
open MeasureTheory Metric Filter Set FourierTransform
open scoped ENNReal Topology RealInnerProductSpace Classical

theorem energyFormula : EnergyFormula := by
  have he : kernelSquare = fun z => ‖K z‖^2 := by
    funext z
    rw [kernelSquare, K, div_eq_inv_mul]
  intro γ ν hp
  rw [he]
  exact ⟨hp.integrable_K_sq, hp.energy_identity.symm⟩

/-- Theorem 1, vanishing excess. Only positivity, the common Fourier scale,
the two unit lower bounds at the origin, and translation boundedness are required. -/
theorem equality_case : EqualityCase := equality_from_energy energyFormula

theorem all_directions {Φ W : X → ℝ} (k : IsPhaseKernel Φ W)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1/10) :
    ∃ C : ℝ, 0 < C ∧ ∀ γ ν : Measure X, Pair γ ν → ∀ u ∈ U,
      1 - C * (E ν + Real.sqrt (E ν * totalPhaseCost γ W)) ≤ ν.real (closedBall u r) :=
  recovery energyFormula k hr hr'

/-- A single uniform phase estimate suffices for both deviation integrals. -/
theorem stability_of_kernel {Φ W : X → ℝ} (k : IsPhaseKernel Φ W)
    {C : ℝ} (hC : 0 < C) (h : ∀ γ ν, Pair γ ν → totalPhaseCost γ W ≤ C * E ν) :
    Stability := by
  obtain ⟨c, hc, hl⟩ := k.lower
  exact stability_from_phase hc hl (fun _ _ hp => k.integrable hp)
    (fun _ _ hp => hp.physical_atom) hC h

/-- Every vague autocorrelation limit along a sequence of the stated density has
a unique positive translation-bounded Fourier partner. -/
theorem positive_diffraction {μ γ : Measure X} {a : ℕ → X} {R : ℕ → ℝ}
    (hμ : Counting μ) (hd : Density μ a R) (hl : Limit μ a R γ) :
    TB γ ∧ Measure.dirac 0 ≤ γ ∧ ∃! ν : Measure X, TB ν ∧ FourierPair γ ν := by
  refine ⟨hl.translationBounded hd hμ.1, hl.dirac_le hd hμ, ?_⟩
  obtain ⟨ν, ht, hp⟩ := hl.exists_spectrum hμ.1 hd finite_diffraction
  refine ⟨ν, ⟨ht, hp⟩, ?_⟩
  rintro τ ⟨ht', hp'⟩
  let := ht.locallyFinite
  let := ht'.locallyFinite
  exact hp'.unique hp

end Cell
