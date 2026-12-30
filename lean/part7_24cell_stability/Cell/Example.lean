-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Main

@[expose] public section
noncomputable section
namespace Cell
open MeasureTheory Metric Filter Set FourierTransform
open scoped ENNReal Topology RealInnerProductSpace Classical

/-- The checkerboard is a counting measure with the exact open unit gap.
The statement permits repetitions, although the reference lattice is simple. -/
theorem checkerboard_counting_gap : Counting (comb L) ∧ Gap (comb L) := by
  have hc : Countable L := ((Set.countable_coe_iff.mp countable_dual).mono L_subset_dual).to_subtype
  constructor
  · exact ⟨lattice_pair.tbγ, L, hc, Subtype.val, by simpa using comb_diracs L⟩
  · intro f hf
    let : Countable dual := countable_dual
    rw [comb_fourier f, comb_integral, tsum_eq_single (⟨0,zero_mem_dual⟩ : dual)]
    · intro p hp
      apply image_eq_zero_of_notMem_tsupport
      intro hm
      have hlt := hf.2 hm
      rw [mem_ball, dist_zero_right] at hlt
      exact (one_le_norm_of_mem_dual p.property (fun h => hp (Subtype.ext h))).not_gt hlt

/-- A concrete configuration for the antecedent of the cited implication.
The reference checkerboard qualifies for every allowed tolerance and radius. -/
theorem checkerboard_regular (e r : ℝ) (he : 0 < e) (he' : e ≤ 1) (hr : 0 < r) :
    Counting (comb L) ∧ Gap (comb L) ∧ RegularBall (comb L) e r ∧ IsCheckerboard (comb L) := by
  obtain ⟨hc,hg⟩ := checkerboard_counting_gap
  obtain ⟨m,hm,h⟩ := patch_recognition e r he he' hr
  have site (x : X) (hx : 0 < comb L {x}) : x ∈ L := by
    by_contra hn
    rw [comb, Measure.restrict_apply (measurableSet_singleton _),
      singleton_inter_eq_empty.mpr hn, measure_empty] at hx
    exact lt_irrefl _ hx
  refine ⟨hc,hg,h _ (LinearIsometryEquiv.refl ℝ X) hc hg ?_, IsometryEquiv.refl X, ?_⟩
  · refine ⟨0, ?_⟩
    intro x _ hx y _ hy
    change infDist (x-y) L < m⁻¹
    rw [infDist_zero_of_mem (sub_mem_L (site _ hx) (site _ hy))]
    exact inv_pos.mpr (by linarith)
  · exact Measure.map_id.symm

end Cell
