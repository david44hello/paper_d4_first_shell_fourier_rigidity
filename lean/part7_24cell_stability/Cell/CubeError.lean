-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Basic
public import Cell.Slice
public import Cell.Sections

@[expose] public section
namespace Cell

/-! # The cube restrictions in the facet expansion

Before imposing the two cube constraints, a section is the intersection of
two octahedra. The excluded points lie near the six vertices of the original
octahedron of radius one half. The volume loss is cubic, uniformly in the
slice depth.
-/

open MeasureTheory Metric Set
noncomputable section
namespace Slice

/-- The two octahedral constraints in the section at depth `l`. -/
def uncut (a l : ℝ) (b : FacetSpace) : Set FacetSpace :=
  {w | normOne w ≤ 1/2 + l ∧ normOne (w - b) ≤ 1/2 + a - l}

/-- The six vertices of the octahedron of radius one half. -/
def octahedronVertex (p : Fin 3 × Bool) : FacetSpace :=
  WithLp.toLp 2 fun j => if j = p.1 then signValue p.2 / 2 else 0

private theorem norm_le_normOne (w : FacetSpace) : ‖w‖ ≤ normOne w := by
  unfold normOne
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _

/-- Beyond a cube face, subtracting its center decreases the one-norm
by exactly one half. -/
private theorem near_vertex {w : FacetSpace} {i : Fin 3} (hi : 1/2 < |w i|) :
    ∃ s : Bool, dist w (octahedronVertex (i, s)) ≤ normOne w - 1/2 := by
  obtain ⟨s, hs⟩ : ∃ s : Bool, w i = signValue s * |w i| := by
    rcases le_total 0 (w i) with h | h
    · exact ⟨true, by simp [signValue, abs_of_nonneg h]⟩
    · exact ⟨false, by simp [signValue, abs_of_nonpos h]⟩
  have hd : |w i - signValue s / 2| = |w i| - 1/2 := by
    have he : w i - signValue s / 2 = signValue s * (|w i| - 1/2) := by
      rw [mul_sub, ← hs]
      ring
    rw [he, abs_mul, abs_signValue, one_mul, abs_of_nonneg (sub_nonneg.mpr hi.le)]
  have hc (j : Fin 3) : |(w - octahedronVertex (i, s)) j| =
      |w j| - (if j = i then 1/2 else 0) := by
    by_cases h : j = i
    · subst j
      simpa [octahedronVertex] using hd
    · simp [octahedronVertex, h]
  refine ⟨s, ?_⟩
  rw [dist_eq_norm]
  refine (norm_le_normOne _).trans_eq ?_
  simp only [normOne, hc, Finset.sum_sub_distrib]
  simp

/-- The six balls can be centered at the original vertices even for a cut
by the translated cube. Translation increases the required radius by at
most `‖b‖`. -/
theorem uncut_sdiff_sectionSet_subset (a l : ℝ) (b : FacetSpace)
    (hl : 0 ≤ l) (ha : l ≤ a) :
    uncut a l b \ sectionSet a l b ⊆
      ⋃ p : Fin 3 × Bool, closedBall (octahedronVertex p) (a + ‖b‖) := by
  rintro w ⟨⟨hw, hwb⟩, hnot⟩
  by_cases h : ∀ i, |w i| ≤ 1/2
  · have h' : ¬ ∀ i, |(w - b) i| ≤ 1/2 := fun h' => hnot ⟨hw, hwb, h, h'⟩
    obtain ⟨i, hi⟩ := not_forall.mp h'
    obtain ⟨s, hs⟩ := near_vertex (lt_of_not_ge hi)
    refine mem_iUnion.mpr ⟨(i, s), mem_closedBall.mpr ?_⟩
    refine (dist_triangle w (w - b) _).trans ?_
    rw [dist_eq_norm w (w - b), sub_sub_cancel]
    linarith only [hs, hwb, hl]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    obtain ⟨s, hs⟩ := near_vertex (lt_of_not_ge hi)
    refine mem_iUnion.mpr ⟨(i, s), mem_closedBall.mpr (hs.trans ?_)⟩
    linarith only [hw, ha, norm_nonneg b]

/-- In the sections for (12), the loss from the two cube constraints is
at most six unit ball volumes times the cube of the displacement scale.
No smallness condition on the displacement is needed. -/
theorem uncut_sdiff_sectionSet_volume_le (a l : ℝ) (b : FacetSpace)
    (hl : 0 ≤ l) (ha : l ≤ a) :
    volume.real (uncut a l b \ sectionSet a l b) ≤
      6 * volume.real (ball (0 : FacetSpace) 1) * (a + ‖b‖)^3 := by
  have hr := add_nonneg (hl.trans ha) (norm_nonneg b)
  have hc : IsCompact (⋃ p : Fin 3 × Bool, closedBall (octahedronVertex p) (a + ‖b‖)) :=
    isCompact_iUnion fun _ => isCompact_closedBall _ _
  refine (measureReal_mono (uncut_sdiff_sectionSet_subset a l b hl ha)
    (hc.measure_lt_top (μ := volume)).ne).trans ?_
  refine (measureReal_iUnion_fintype_le _).trans ?_
  apply le_of_eq
  simp [Measure.addHaar_real_closedBall _ _ hr]
  ring

/-- A single positive constant works simultaneously for all sections. -/
theorem cube_error : ∃ C : ℝ, 0 < C ∧ ∀ (a l : ℝ) (b : FacetSpace), 0 ≤ l → l ≤ a →
    volume.real (uncut a l b \ sectionSet a l b) ≤ C * (a + ‖b‖)^3 := by
  have hv : 0 < volume.real (ball (0 : FacetSpace) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  exact ⟨_, mul_pos (by norm_num : (0 : ℝ) < 6) hv, uncut_sdiff_sectionSet_volume_le⟩

/-- The same cubic estimate controls the change in the section volume
when both cube constraints are imposed. -/
theorem sectionSet_volume_sub_uncut_le (a l : ℝ) (b : FacetSpace)
    (hl : 0 ≤ l) (ha : l ≤ a) :
    |volume.real (sectionSet a l b) - volume.real (uncut a l b)| ≤
      6 * volume.real (ball (0 : FacetSpace) 1) * (a + ‖b‖)^3 := by
  have hs : sectionSet a l b ⊆ uncut a l b := fun _ hw => ⟨hw.1, hw.2.1⟩
  have hb : uncut a l b ⊆ closedBall (0 : FacetSpace) (1/2 + l) := by
    intro w hw
    rw [mem_closedBall, dist_zero_right]
    exact (norm_le_normOne w).trans hw.1
  have hf := (measure_lt_top_mono (μ := volume) hb measure_closedBall_lt_top).ne
  have hc : IsClosed (sectionSet a l b) := by
    simp only [sectionSet, normOne, ofPred_and, ofPred_forall]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
    · exact isClosed_le (by fun_prop) continuous_const
    · exact isClosed_le (by fun_prop) continuous_const
    · exact isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const
    · exact isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (measureReal_mono hs hf)),
    ← measureReal_sdiff hs hc.measurableSet hf]
  exact uncut_sdiff_sectionSet_volume_le a l b hl ha

end Slice
end
end Cell
