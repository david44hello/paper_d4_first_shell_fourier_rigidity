-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Octahedron
public import Cell.Slicing
public import Cell.Sections
public import Cell.Strip

@[expose] public section
noncomputable section
namespace Cell
open MeasureTheory Metric Filter Set FourierTransform
open scoped ENNReal Topology RealInnerProductSpace Classical

namespace Slice

/-- The octahedral slice model has a uniform second-order volume error.
Its edge strips account for every point removed by the cube restrictions. -/
theorem section_estimate : ∃ A B C : ℝ, 0 < A ∧ 0 < B ∧ 0 < C ∧ SectionEstimate A B C := by
  obtain ⟨A, B, C, ha, hb, hc, hm⟩ := model_volume
  obtain ⟨D, hd, hs⟩ := strip_volume
  refine ⟨A, B, D+C, ha, hb, add_pos hd hc, ?_⟩
  intro a l b hl hal hr
  have h1 := section_error a l b hl hal hr (isCompact_model a l b) (isCompact_strip _)
  have h2 := hs _ (add_nonneg (hl.trans hal) (norm_nonneg _)) hr
  rw [add_mul]
  exact (abs_sub_le _ (volume.real (model a l b)) _).trans
    (add_le_add (h1.trans h2) (hm a l b hl hal hr))

/-- Equation (12) with a cubic bound on the actual normalized overlap. -/
theorem expansion : ∃ A B C : ℝ, 0 < A ∧ 0 < B ∧ 0 < C ∧ Expansion A B C := by
  obtain ⟨A, B, C, ha, hb, hc, he⟩ := section_estimate
  have hr : 0 < rho := by norm_num [rho]
  exact ⟨_, _, _, div_pos ha hr, div_pos hb hr, div_pos hc hr, expansion_of_sections hc he⟩

end Slice
end Cell
