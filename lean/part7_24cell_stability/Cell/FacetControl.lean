-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Statements
public import Cell.Cover
public import Cell.Energy
public import Cell.Symmetry
public import Cell.Sections
public import Cell.Slice

@[expose] public section
namespace Cell

/-! # From the two losses at one facet to uniform facet control

Move an inward point to the facet plane, paying for the displacement with
the unsmoothed overlap. Coordinate monotonicity then gives both comparisons
in (10). The symmetries preserve these comparisons and the two losses in (11).
-/

open Absorption
open Ridge (v v_mem_U)

/-- The axial and tangential estimates (11) at the first coordinate vector. -/
def AxialTangential : Prop :=
  ∃ k r ε₀ : ℝ, 0 < k ∧ 0 < r ∧ 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    (∀ t : ℝ, 0 ≤ t →
      k * min t ε ≤ Estimates.H ε v - Estimates.H ε (v + t • v)) ∧
    (∀ b : FacetSpace, ‖b‖ ≤ r * ε →
      k * ‖b‖^2 ≤ Estimates.H ε v - Estimates.H ε (Slice.point 0 b))

private theorem normal_v (x : X) : normal v x = x 0 - 1 := by
  rw [normal, real_inner_comm, Ridge.inner_v]
  simp [Symmetry.v_apply]

private theorem tangent_point (x : X) :
    x - normal v x • v = Slice.point 0 (facetTail x) := by
  ext i
  cases i using Fin.cases <;> simp [normal_v, Symmetry.v_apply, Slice.point, facetTail]

private theorem facet_dist_sq (x : X) :
    ‖x - v‖^2 = normal v x ^ 2 + ‖facetTail x‖^2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp [normal_v, Symmetry.v_apply, facetTail, Real.norm_eq_abs]

private theorem facetTail_le_dist (x : X) : ‖facetTail x‖ ≤ ‖x - v‖ := by
  nlinarith only [facet_dist_sq x, sq_nonneg (normal v x), norm_nonneg (x - v)]

/-- Within 1/100 of v, sixteen times the inward depth is at most 300 h(x).
-/
private theorem inward_cost {x : X} (hx : ‖x - v‖ ≤ 1/100) :
    16 * max (-normal v x) 0 ≤ 300 * h x := by
  have ha := (neg_le_abs (normal v x)).trans ((normal_le v_mem_U x).trans hx)
  have hb := (facetTail_le_dist x).trans hx
  have he : Slice.point (-normal v x) (facetTail x) = x := by
    ext i
    cases i using Fin.cases <;> simp [Slice.point, facetTail, normal_v]
  have hl := Slice.h_point_lower _ _ ha hb
  rw [he] at hl
  rcases max_choice (-normal v x) 0 with hm | hm <;>
    rw [hm] <;> linarith only [hl, h_nonneg x]

private theorem facet_comparisons {ε : ℝ} (hε : 0 < ε) {x : X} (hx : ‖x - v‖ ≤ 1/100) :
    Estimates.H ε x ≤ Estimates.H ε (v + max (normal v x) 0 • v) + 300 * h x ∧
    Estimates.H ε x ≤ Estimates.H ε (x - normal v x • v) + 300 * h x := by
  let y := x + max (-normal v x) 0 • v
  have hy : y 0 = 1 + max (normal v x) 0 := by
    simp [y, normal_v, Symmetry.v_apply]
    simp only [max_def]
    split_ifs <;> linarith
  have hy₁ : 1 ≤ y 0 := by rw [hy]; exact le_add_of_nonneg_right (le_max_right _ _)
  have hdist : ‖x - y‖ = max (-normal v x) 0 := by
    simp [y, norm_smul, v_mem_U.2, Real.norm_of_nonneg (le_max_right _ _)]
  have hxy : Estimates.H ε x - Estimates.H ε y ≤ 300 * h x := by
    apply (le_abs_self _).trans
    refine le_trans ?_ (inward_cost hx)
    simpa [Estimates.H, Real.dist_eq, dist_eq_norm, hdist] using
      (lipschitzWith_smoothH_dilate hε).dist_le_mul x y
  have hm : CoordinateAntitone (Estimates.H ε) := coordinateAntitone_smoothH_dilate hε
  have ha : Estimates.H ε y ≤ Estimates.H ε (v + max (normal v x) 0 • v) := by
    apply hm.le_of_abs_le
    intro i
    cases i using Fin.cases with
    | zero => simp [Symmetry.v_apply, hy]
    | succ i => simp [Symmetry.v_apply]
  have ht : Estimates.H ε y ≤ Estimates.H ε (x - normal v x • v) := by
    rw [tangent_point]
    apply hm.le_of_abs_le
    intro i
    cases i using Fin.cases with
    | zero => simpa [Slice.point] using hy₁.trans (le_abs_self _)
    | succ i => simp [Slice.point, facetTail, y, Symmetry.v_apply]
  exact ⟨by linarith only [hxy, ha], by linarith only [hxy, ht]⟩

private theorem facet_map {d : Tests} (hd : Estimates.Concrete d) {ε : ℝ} (hε : 0 < ε)
    {u : X} (f : Facet d ε u) {O : Orientation} (hO : Symmetry.Preserves O) :
    Facet d ε (O u) := by
  have hH (x : X) : d.H ε (O x) = d.H ε x := by
    rw [hd.smooth]
    exact smoothH_dilate_invariant hε O hO.overlap x
  have hn (x : X) : normal (O u) (O x) = normal u x := by
    rw [normal, normal, ← map_sub, O.inner_map_map]
  constructor
  · rw [hH]
    exact f.value
  · intro x
    obtain ⟨y, rfl⟩ := O.surjective x
    simpa only [hn, ← map_sub, O.norm_map, hO.overlap] using f.inward y
  · intro a
    simpa only [← map_smul, ← map_add, hH] using f.axial a
  · intro x
    obtain ⟨y, rfl⟩ := O.surjective x
    simpa only [hn, ← map_smul, ← map_sub, O.norm_map, hH] using f.transverse y
  · intro x
    obtain ⟨y, rfl⟩ := O.surjective x
    simpa only [hn, ← map_smul, ← map_add, ← map_sub, O.norm_map, hH, hO.overlap]
      using f.compare_axial y
  · intro x
    obtain ⟨y, rfl⟩ := O.surjective x
    simpa only [hn, ← map_smul, ← map_sub, O.norm_map, hH, hO.overlap]
      using f.compare_transverse y

/-- The two losses at `v` suffice for the facet estimates at every unit
normal, uniformly under enlargement of the upper constant and reduction
of the lower constant, tangential radius and smoothing scale. -/
theorem facet_control (losses : AxialTangential) :
    ∃ A c c₀ ε₀ : ℝ, 0 < A ∧ 0 < c ∧ 0 < c₀ ∧ 0 < ε₀ ∧
      ∀ d : Absorption.Tests, Estimates.Concrete d → A ≤ d.A → d.c ≤ c →
        d.c₀ ≤ c₀ → d.ε₀ ≤ ε₀ → ∀ ε : ℝ, 0 < ε → ε < d.ε₀ →
          ∀ u ∈ d.units, Absorption.Facet d ε u := by
  obtain ⟨k, r, ε₀, hk, hr, h₀, hkr⟩ := losses
  refine ⟨300, k / 4, r, ε₀, by norm_num, by positivity, hr, h₀, ?_⟩
  intro d hd hA hc hc₀ hε₀ ε hε hsmall u hu
  obtain ⟨ha, ht⟩ := hkr ε hε (hsmall.trans_le hε₀)
  obtain ⟨O, hO, rfl⟩ := Symmetry.transitive v_mem_U ((d.unit_iff u).mp hu)
  refine facet_map hd hε ?_ hO
  have hbudget (x : X) := mul_le_mul_of_nonneg_right hA (h_nonneg x)
  constructor
  · have hv : v ≠ 0 := norm_pos_iff.mp (by rw [v_mem_U.2]; norm_num)
    rw [hd.smooth, Estimates.H, abs_of_nonneg (smoothH_dilate_mem_Icc hε v).1]
    exact (smoothH_dilate_le_of_mem_dual hε v_mem_U.1 hv).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hA]) hε.le)
  · intro x hx
    linarith only [inward_cost hx, hbudget x, le_max_right (-normal v x) 0]
  · intro t ht₀
    rw [hd.smooth]
    exact (mul_le_mul_of_nonneg_right (by linarith only [hc] : 4 * d.c ≤ k)
      (le_min ht₀ hε.le)).trans (ha t ht₀)
  · intro x hx
    have hb := (facetTail_le_dist x).trans (hx.trans (mul_le_mul_of_nonneg_right hc₀ hε.le))
    rw [hd.smooth, facet_dist_sq, add_sub_cancel_left, tangent_point]
    exact (mul_le_mul_of_nonneg_right (by linarith only [hc, d.c_pos] : 2 * d.c ≤ k)
      (sq_nonneg _)).trans (ht _ hb)
  · intro x hx
    rw [hd.smooth]
    exact (facet_comparisons hε hx).1.trans (add_le_add le_rfl (hbudget x))
  · intro x hx
    rw [hd.smooth]
    exact (facet_comparisons hε hx).2.trans (add_le_add le_rfl (hbudget x))

end Cell
