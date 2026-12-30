-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Statements
public import Cell.Slice

@[expose] public section
noncomputable section
namespace Cell
open MeasureTheory Metric Set
open scoped ENNReal

namespace Slice

/-! ## Volume of the strips along the edges of an octahedron

For each choice of a small coordinate, project onto a plane containing its axis.
The projection fits in a rectangle of area `32 * r`, and the fibers have length
at most `32 * r`. Summing over the three coordinate planes gives `3072 * r^2`.
-/

private def piece (r : ℝ) (i : Fin 3) : Set FacetSpace :=
  {w | |w i| ≤ 8 * r ∧ |normOne w - 1/2| ≤ 8 * r}

private theorem isClosed_piece (r : ℝ) (i : Fin 3) : IsClosed (piece r i) := by
  unfold piece normOne
  rw [ofPred_and]
  exact (isClosed_le (by fun_prop) continuous_const).inter
    (isClosed_le (by fun_prop) continuous_const)

private theorem strip_eq_iUnion (r : ℝ) : strip r = ⋃ i, piece r i := by
  ext w
  simp only [strip, piece, mem_ofPred_eq, mem_iUnion, exists_and_right]

/-- The strip is a closed subset of a bounded octahedron. -/
theorem isCompact_strip (r : ℝ) : IsCompact (strip r) := by
  have hc : IsClosed (strip r) := by
    rw [strip_eq_iUnion]
    exact isClosed_iUnion_of_finite (isClosed_piece r)
  apply (isCompact_closedBall (0 : FacetSpace) (1/2 + 8*r)).of_isClosed_subset hc
  intro w hw
  rw [mem_closedBall, dist_zero_right]
  have hn : ‖w‖ ≤ normOne w := by
    unfold normOne
    apply le_of_sq_le_sq _ (by positivity)
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
  linarith [(abs_le.mp hw.2).2]

/-- Either sign of the transverse coordinate gives an interval of length at most
`16 * r`. The two intervals may overlap. -/
private theorem band_volume (a r : ℝ) (hr : 0 ≤ r) :
    volume {t : ℝ | |abs t + a - 1/2| ≤ 8*r} ≤ ENNReal.ofReal (32*r) := by
  let c := 1/2 - a
  have hs : {t : ℝ | |abs t + a - 1/2| ≤ 8*r} ⊆
      Icc (c - 8*r) (c + 8*r) ∪ Icc (-c - 8*r) (-c + 8*r) := by
    intro t ht
    rw [mem_ofPred_eq] at ht
    obtain ⟨hl, hu⟩ := abs_le.mp ht
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h] at hl hu
      left
      unfold c
      constructor <;> linarith
    · rw [abs_of_nonpos h] at hl hu
      right
      unfold c
      constructor <;> linarith
  refine (measure_mono hs).trans ((measure_union_le _ _).trans ?_)
  rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by linarith) (by linarith)]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

private def base (r : ℝ) (k : Fin 2) : Set (Fin 2 → ℝ) :=
  univ.pi fun l => if l = k then Icc (-(8*r)) (8*r) else Icc (-1) 1

private theorem measurableSet_base (r : ℝ) (k : Fin 2) : MeasurableSet (base r k) := by
  apply MeasurableSet.univ_pi
  intro l
  split <;> exact measurableSet_Icc

private theorem base_volume (r : ℝ) (hr : 0 ≤ r) (k : Fin 2) :
    volume (base r k) = ENNReal.ofReal (32*r) := by
  unfold base
  rw [show (volume : Measure (Fin 2 → ℝ)) = Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ))
    from rfl, Measure.pi_pi, Fin.prod_univ_two]
  have he : volume (Icc (-(8*r)) (8*r)) * volume (Icc (-1 : ℝ) 1) =
      ENNReal.ofReal (32*r) := by
    rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith)]
    congr 1
    ring
  fin_cases k
  · exact he
  · exact (mul_comm _ _).trans he

/-- Insert the transverse coordinate at position `j`. -/
private def insertCoord (j : Fin 3) (p : ℝ × (Fin 2 → ℝ)) : FacetSpace :=
  WithLp.toLp 2 (j.insertNth (α := fun _ => ℝ) p.1 p.2)

private theorem insertCoord_preserving (j : Fin 3) :
    MeasurePreserving (insertCoord j) volume volume :=
  (PiLp.volume_preserving_toLp (Fin 3)).comp (MeasurePreserving.symm _
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) j))

private theorem insertCoord_mem (r t : ℝ) (j : Fin 3) (k : Fin 2) (y : Fin 2 → ℝ) :
    insertCoord j (t, y) ∈ piece r (j.succAbove k) ↔
      |y k| ≤ 8*r ∧ |abs t + (∑ l, |y l|) - 1/2| ≤ 8*r := by
  unfold piece normOne insertCoord
  rw [mem_ofPred_eq, Fin.sum_univ_succAbove _ j]
  simp only [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]

private theorem mem_base {r t : ℝ} (hr : r ≤ 1/100) {j : Fin 3} {k : Fin 2}
    {y : Fin 2 → ℝ} (ht : insertCoord j (t, y) ∈ piece r (j.succAbove k)) :
    y ∈ base r k := by
  obtain ⟨hk, hb⟩ := (insertCoord_mem _ _ _ _ _).mp ht
  apply mem_univ_pi.mpr
  intro l
  split_ifs with h
  · exact abs_le.mp (h.symm ▸ hk)
  · have hl : |y l| ≤ ∑ i, |y i| :=
      Finset.single_le_sum (f := fun i => |y i|) (fun i _ => abs_nonneg _) (Finset.mem_univ l)
    exact abs_le.mp (by linarith [(abs_le.mp hb).2, abs_nonneg t])

private theorem piece_volume (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1/100) (i : Fin 3) :
    volume.real (piece r i) ≤ 1024 * r^2 := by
  obtain ⟨j, hj⟩ := exists_ne i
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj.symm
  have hm := (isClosed_piece r (j.succAbove k)).measurableSet
  have hp := insertCoord_preserving j
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  rw [← hp.measure_preimage hm.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply_symm (hm.preimage hp.measurable)]
  refine le_trans (b := ∫⁻ y : Fin 2 → ℝ,
    (base r k).indicator (fun _ => ENNReal.ofReal (32*r)) y) ?_ ?_
  · apply lintegral_mono
    intro y
    let s := {t : ℝ | insertCoord j (t, y) ∈ piece r (j.succAbove k)}
    change volume s ≤ _
    by_cases hy : y ∈ base r k
    · rw [indicator_of_mem hy]
      refine (measure_mono ?_).trans (band_volume (∑ l, |y l|) r hr)
      exact fun t ht => ((insertCoord_mem _ _ _ _ _).mp ht).2
    · have hs : s = ∅ := Set.eq_empty_of_forall_notMem fun t ht => hy (mem_base hr' ht)
      rw [hs, measure_empty, indicator_of_notMem hy]
  · rw [lintegral_indicator (measurableSet_base _ _), setLIntegral_const, base_volume r hr,
      ← ENNReal.ofReal_mul (by positivity)]
    exact le_of_eq (congrArg ENNReal.ofReal (by ring))

/-- The part of a thin octahedral shell near the coordinate planes has
quadratically small volume. -/
theorem strip_volume : ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 ≤ r → r ≤ 1/100 →
    volume.real (strip r) ≤ C*r^2 := by
  refine ⟨3072, by norm_num, fun r hr hr' => ?_⟩
  rw [strip_eq_iUnion]
  refine (measureReal_iUnion_fintype_le _).trans
    ((Finset.sum_le_sum fun i _ => piece_volume r hr hr' i).trans ?_)
  rw [Fin.sum_univ_three]
  exact le_of_eq (by ring)

end Slice
end Cell
