-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Statements
public import Cell.Main
public import Cell.Cover
public import Cell.Energy
public import Cell.Symmetry

/-! # Excess of orthogonal images of the checkerboard

The open double cell lies strictly inside the sphere through its vertices.
Thus even after an arbitrary orthogonal transformation, only the unit
vectors of the dual lattice can contribute to the excess.
-/

@[expose] public section
namespace Cell
open MeasureTheory Metric Set
open scoped RealInnerProductSpace Classical

/-- The overlap vanishes on the entire sphere through the second shell
and everywhere outside it. -/
theorem h_eq_zero_of_two_le_norm_sq {x : X} (hx : 2 ≤ ‖x‖ ^ 2) : h x = 0 := by
  by_contra hn
  obtain ⟨hc, hs⟩ := h_pos_iff.mp (lt_of_le_of_ne (h_nonneg x) (Ne.symm hn))
  apply hx.not_gt
  rw [EuclideanSpace.norm_sq_eq]
  refine lt_of_le_of_lt (Finset.sum_le_sum ?_) hs
  intro i _
  rw [Real.norm_eq_abs, sq]
  exact mul_le_of_le_one_right (abs_nonneg _) (hc i).le

/-- Removing the atom at zero leaves exactly the sum over the 24 normals. -/
theorem rotated_excess_eq_sum (O : Orientation) :
    E ((comb dual).map O) = ∑ u ∈ finite_unitDirections.toFinset, h (O u) := by
  have hp := lattice_pair.oriented O
  let := hp.tbν.locallyFinite
  have hi : Integrable h ((comb dual).map O) :=
    continuous_h.integrable_of_hasCompactSupport hasCompactSupport_h
  have : Countable dual := countable_dual
  have hs : (∫ x, h x ∂(comb dual).map O) =
      h 0 + ∑ u ∈ finite_unitDirections.toFinset, h (O u) := by
    rw [(orientation_embedding O).integral_map, comb_diracs,
      integral_sum_dirac (fun _ => ENNReal.one_ne_top)]
    simp only [ENNReal.toReal_one, one_smul]
    rw [tsum_subtype dual (fun p => h (O p)),
      tsum_eq_sum (s := insert 0 finite_unitDirections.toFinset)]
    · rw [Finset.sum_insert (by simp [U]), indicator_of_mem zero_mem_dual, map_zero]
      congr 1
      exact Finset.sum_congr rfl fun u hu =>
        indicator_of_mem (finite_unitDirections.mem_toFinset.mp hu).1 _
    · intro p hp
      by_cases hd : p ∈ dual
      · simp only [Finset.mem_insert, Set.Finite.mem_toFinset, not_or] at hp
        rw [indicator_of_mem hd]
        apply h_eq_zero_of_two_le_norm_sq
        rw [O.norm_map]
        exact two_le_norm_sq_of_nonunit_dual hd hp.1 hp.2
      · exact indicator_of_notMem hd _
  exact add_right_cancel ((excess_add hp.originν hi).trans (hs.trans (add_comm _ _)))

/-- The normal distance from a rotated unit to its original supporting
hyperplane is half the squared chord length. -/
theorem h_rotated_unit_le (O : Orientation) {u : X} (hu : u ∈ U) :
    h (O u) ≤ 8 * ‖O u - u‖ ^ 2 := by
  let d := ‖O u - u‖ ^ 2 / 2
  have hd : 0 ≤ d := by unfold d; positivity
  have he : ⟪O u + d • u, u⟫ = 1 := by
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu.2]
    unfold d
    rw [norm_sub_sq_real, O.norm_map, hu.2]
    ring
  have hz : h (O u + d • u) = 0 := by
    apply h_eq_zero_of_notMem_interior
    intro hx
    exact (mem_interior_two_smul_V_iff_inner_lt.mp hx u hu).ne he
  have hle := abs_h_sub_le (O u + d • u) (O u)
  rw [hz, zero_sub, abs_neg, abs_of_nonneg (h_nonneg _), add_sub_cancel_left,
    norm_smul, Real.norm_of_nonneg hd, hu.2, mul_one] at hle
  exact hle.trans_eq (by unfold d; ring)

/-- A uniform quadratic bound, with no restriction on the size of the rotation. -/
theorem rotated_excess_le {t : ℝ} (O : Orientation)
    (hO : ∀ x : X, ‖O x - x‖ ≤ 4 * t * ‖x‖) :
    E ((comb dual).map O) ≤ 3072 * t ^ 2 := by
  rw [rotated_excess_eq_sum]
  calc
    _ ≤ ∑ _u ∈ finite_unitDirections.toFinset, 8 * (4 * t) ^ 2 := by
      refine Finset.sum_le_sum fun u hu => ?_
      have hu' := finite_unitDirections.mem_toFinset.mp hu
      have hb := hO u
      rw [hu'.2, mul_one] at hb
      exact (h_rotated_unit_le O hu').trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2) (by norm_num))
    _ = _ := by
      rw [Finset.sum_const, ← Set.ncard_eq_toFinset_card _ finite_unitDirections, ncard_U,
        nsmul_eq_mul]
      ring

/-- Positive physical deviation rules out zero reciprocal excess by the equality case. -/
theorem rotated_pos {O : Orientation} {D : ℝ} (h : 0 < dev D L ((comb L).map O)) :
    0 < E ((comb dual).map O) := by
  refine lt_of_le_of_ne (E_nonneg _) fun he => ?_
  have hL := ((equality_case _ _ (lattice_pair.oriented O)).mp he.symm).1
  rw [hL] at h
  apply h.ne'
  unfold dev
  apply integral_eq_zero_of_ae
  have hm : ∀ᵐ x ∂comb L, x ∈ L := ae_restrict_mem isClosed_L.measurableSet
  filter_upwards [ae_restrict_of_ae hm] with x hx
  simp [(isClosed_L.mem_iff_infDist_zero ⟨0, zero_mem_L⟩).mp hx]

end Cell
