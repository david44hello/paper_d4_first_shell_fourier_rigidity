-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Packing

@[expose] public section
noncomputable section
namespace Cell
open MeasureTheory Metric Filter Set FourierTransform
open scoped ENNReal Topology RealInnerProductSpace Classical

/-- Each lattice position at distance at most two from a chosen site
carries one occurrence within the prescribed tolerance. -/
def PatchMass : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1/4 → ∀ r : ℝ, 0 < r → ∃ m : ℝ, r+3 ≤ m ∧ m⁻¹ < δ ∧
  ∀ (μ : Measure X) (O : Orientation) (a : X), Counting μ → Gap μ →
    (∀ x ∈ closedBall a m, 0 < μ {x} →
      ∀ y ∈ closedBall a m, 0 < μ {y} → infDist (O.symm (x - y)) L < m⁻¹) →
    ∀ p ∈ closedBall a r, 0 < μ {p} →
    ∀ v ∈ L, ‖v‖ ≤ 2 → μ (closedBall (p + O v) δ) = 1

end Cell
