-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Levels
public import ShellRigidity.WeightMass
public import ShellRigidity.BadCube
public import ShellRigidity.SiteInvariant

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem loss_move (B : 𝓢(E4, ℂ)) (a : Marked) (t : E4) :
    loss B (move t a) = loss B a := by
  have hv : siteValue (move t a) = siteValue a := by
    change a.1.2 (a.2 + t - t) = a.1.2 a.2
    rw [add_sub_cancel_right]
  have hs : localSquare B (move t a) = localSquare B a := by
    let F : E4 → ℝ := fun z =>
      ((𝓕⁻ B) (z - a.2)).re * a.1.2 z ^ 2
    change (∫ z : E4, ((𝓕⁻ B) (z - (a.2 + t))).re *
      a.1.2 (z - t) ^ 2 ∂volume) = ∫ z : E4, F z ∂volume
    refine Eq.trans ?_ (MeasureTheory.integral_sub_right_eq_self
      (μ := volume) F t)
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have he : z - (a.2 + t) = z - t - a.2 := by abel
    simp only [F, he]
  unfold loss
  rw [hs, hv]

theorem window_bad {J : Measure Sample} {B : 𝓢(E4, ℂ)} {δ : ℝ}
    (hδ : 0 < δ) (hn : normalized J)
    (hl : Integrable (loss B) (cubeSites J))
    (hp : 0 ≤ᵐ[cubeSites J] loss B) (r : ℕ) :
    J (good B r δ)ᶜ ≤ (((2*r+1)^4 : ℕ) : ℝ≥0∞) *
      (ENNReal.ofReal (∫ a, loss B a ∂cubeSites J) / ENNReal.ofReal δ) := by
  obtain ⟨P, _, _, hj, _⟩ := hn
  let bound : ℝ≥0∞ :=
    ENNReal.ofReal (∫ a, loss B a ∂cubeSites J) / ENNReal.ofReal δ
  let bad : Set Sample :=
    {ω | ∃ p, p ∈ unitCube ∧ ω.1.mult p ≠ 0 ∧ δ < loss B (ω,p)}
  let hull := toMeasurable J bad
  have hhull : MeasurableSet hull := measurableSet_toMeasurable _ _
  have hbound : J hull ≤ bound := by
    calc
      J hull = J bad := measure_toMeasurable _
      _ ≤ bound := cube_bad hδ hl hp
  let grid : Finset (Fin 4 → ℤ) :=
    Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(r : ℤ)) (r : ℤ)
  have hcard : grid.card = (2 * r + 1) ^ 4 := by
    dsimp only [grid]
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    congr 1
    rw [Int.card_Icc]
    omega
  let events : ↥grid → Set Sample := fun z =>
    shift (-intVec z.val) ⁻¹' hull
  have hevents (z : ↥grid) : J (events z) ≤ bound := by
    calc
      J (events z) = (J.map (shift (-intVec z.val))) hull :=
        (Measure.map_apply (measurable_shift (-intVec z.val)) hhull).symm
      _ = J hull := by rw [hj.2.2.1 (-intVec z.val)]
      _ ≤ bound := hbound
  have hcover : (good B r δ)ᶜ ⊆ ⋃ z : ↥grid, events z := by
    intro ω hω
    change ω ∉ good B r δ at hω
    by_contra hnone
    apply hω
    intro p hpr hmult
    apply le_of_not_gt
    intro hloss
    let z : Fin 4 → ℤ := fun i => ⌊p i⌋
    have hz : z ∈ grid := by
      refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
      have hi : |p i| ≤ (r : ℝ) := by
        rw [← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le p i).trans hpr.le
      change -(r : ℤ) ≤ ⌊p i⌋ ∧ ⌊p i⌋ ≤ (r : ℤ)
      constructor
      · exact Int.le_floor.mpr (by simpa using (abs_le.mp hi).1)
      · exact (Int.cast_le (R := ℝ)).mp (by
          simpa using (Int.floor_le (p i)).trans (abs_le.mp hi).2)
    have hc : p - intVec z ∈ unitCube := by
      intro i
      change 0 ≤ p i - (⌊p i⌋ : ℝ) ∧ p i - (⌊p i⌋ : ℝ) < 1
      exact ⟨sub_nonneg.mpr (Int.floor_le _),
        sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩
    apply hnone
    refine Set.mem_iUnion.mpr ⟨⟨z, hz⟩, ?_⟩
    change shift (-intVec z) ω ∈ hull
    apply subset_toMeasurable J bad
    refine ⟨p + (-intVec z), ?_, ?_, ?_⟩
    · rw [← sub_eq_add_neg]
      exact hc
    · change ω.1.mult (p + (-intVec z) - (-intVec z)) ≠ 0
      rw [add_sub_cancel_right]
      exact hmult
    · change δ < loss B (move (-intVec z) (ω,p))
      rw [loss_move]
      exact hloss
  calc
    J (good B r δ)ᶜ ≤ J (⋃ z : ↥grid, events z) :=
      measure_mono hcover
    _ ≤ ∑' z : ↥grid, J (events z) := measure_iUnion_le events
    _ = ∑ z : ↥grid, J (events z) := by rw [tsum_fintype]
    _ ≤ ∑ _z : ↥grid, bound :=
      Finset.sum_le_sum fun z _ => hevents z
    _ = (((2*r+1)^4 : ℕ) : ℝ≥0∞) * bound := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        hcard, nsmul_eq_mul]

end ShellRigidity

end

end
