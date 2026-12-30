-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Reduction
public import Cell.VertexGeometry
public import Cell.VertexTaylor
public import Cell.SmoothExpansion

@[expose] public section
noncomputable section
namespace Cell
open MeasureTheory Metric Filter Set FourierTransform
open scoped ENNReal Topology RealInnerProductSpace Classical

/-- Linear stability on every fixed closed ball, with a constant
independent of the positive normalized Fourier pair. -/
theorem stability : Stability :=
  stability_from_local_estimates Slice.axial_tangential (vertex_smoothing vertex_h)

/-- Theorem 1, including equality and optimal linear order. -/
theorem theorem_one : TheoremOne :=
  ⟨stability, equality_case, fun D _ => sharp D⟩

/-- Theorem 2 given the one-regular-ball theorem. The unconditional
limit, support, and density conclusions also stand in diffraction_limits. -/
theorem theorem_two (regular : OneBall) : TheoremTwo :=
  theorem_two_of_stability stability regular

end Cell
