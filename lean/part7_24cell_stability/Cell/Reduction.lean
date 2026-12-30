-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Main
public import Cell.Assembly
public import Cell.LocalMoments
public import Cell.Expansion
public import Cell.FacetControl

@[expose] public section
noncomputable section
namespace Cell
open MeasureTheory Metric Filter Set FourierTransform
open scoped ENNReal Topology RealInnerProductSpace Classical

theorem stability_from_local_estimates (hf : AxialTangential) (hv : Estimates.VertexEstimate) :
    Stability :=
  Estimates.assemble Estimates.mass_estimate (facet_control hf) hv

theorem consequences (hf : AxialTangential) (hv : Estimates.VertexEstimate) :
    TheoremOne ∧ (OneBall → TheoremTwo) := by
  have hs := stability_from_local_estimates hf hv
  exact ⟨theorem_one_of_stability hs, theorem_two_of_stability hs⟩

end Cell
