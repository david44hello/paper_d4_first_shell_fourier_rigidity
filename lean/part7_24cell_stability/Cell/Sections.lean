-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Statements
public import Cell.Slice
public import Cell.Geometry

@[expose] public section

/-! # Comparing the overlap sections with their orthant simplices

Each orthant supplies one necessary supporting inequality for the translated
octahedron. It is sufficient away from the coordinate planes. The cube cuts
and the changes of orthant can only remove points close to the boundary of
the original octahedron.
-/

noncomputable section
namespace Cell
namespace Slice

open MeasureTheory Set

private theorem abs_signs_eq_one (s : FacetSigns) (i : Fin 3) : |signs s i| = 1 := by
  fin_cases i <;> simp [signs, abs_signValue]

private theorem signed_coord_abs (s : FacetSigns) (w : FacetSpace) (i : Fin 3) :
    |signs s i * w i| = |w i| := by
  rw [abs_mul, abs_signs_eq_one, one_mul]

private theorem exists_orthant (w : FacetSpace) :
    ∃ s : FacetSigns, ∀ i, 0 ≤ signs s i * w i := by
  have hsign (x : ℝ) : 0 ≤ signValue (decide (0 ≤ x)) * x := by
    by_cases hx : 0 ≤ x
    · simp [signValue, hx]
    · simpa [signValue, hx] using (le_of_not_ge hx)
  refine ⟨(decide (0 ≤ w 0), decide (0 ≤ w 1), decide (0 ≤ w 2)), ?_⟩
  intro i
  fin_cases i
  · exact hsign (w 0)
  · exact hsign (w 1)
  · exact hsign (w 2)

private theorem signDot_sum (s : FacetSigns) (w : FacetSpace) :
    signDot s w = ∑ i, signs s i * w i := by
  rw [Fin.sum_univ_three]
  rfl

private theorem signDot_le (s : FacetSigns) (w : FacetSpace) :
    signDot s w ≤ normOne w := by
  rw [signDot_sum]
  exact Finset.sum_le_sum fun i _ => (le_abs_self _).trans_eq (signed_coord_abs s w i)

private theorem signDot_of_orthant {s : FacetSigns} {w : FacetSpace}
    (hw : ∀ i, 0 ≤ signs s i * w i) : signDot s w = normOne w := by
  rw [signDot_sum]
  exact Finset.sum_congr rfl fun i _ =>
    (abs_of_nonneg (hw i)).symm.trans (signed_coord_abs s w i)

/-- Keeping the supporting inequality of the orthant containing each point
gives an outer approximation to the section. -/
theorem sectionSet_subset_model (a l : ℝ) (b : FacetSpace) :
    sectionSet a l b ⊆ model a l b := by
  intro w hw
  obtain ⟨s, hs⟩ := exists_orthant w
  refine mem_iUnion.mpr ⟨s, hs, ?_⟩
  have hsub := (signDot_le s (w - b)).trans hw.2.1
  rw [signDot_sub, signDot_of_orthant hs] at hsub
  rw [offset, ← sub_le_iff_le_add']
  exact le_min (by linarith [hw.1]) (by linarith)

private theorem coord_bound (w : FacetSpace) (i : Fin 3) : |w i| ≤ ‖w‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le w i

private theorem coord_le_sum (w : FacetSpace) (i : Fin 3) : |w i| ≤ normOne w :=
  Finset.single_le_sum (f := fun j => |w j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

private theorem coord_sub_bound (w b : FacetSpace) (i : Fin 3) :
    |(w - b) i| ≤ |w i| + ‖b‖ := by
  rw [PiLp.sub_apply, sub_eq_add_neg]
  exact (abs_add_le _ _).trans (by rw [abs_neg]; gcongr; exact coord_bound b i)

private theorem normOne_sub_bound (w b : FacetSpace) :
    normOne (w - b) ≤ normOne w + 3 * ‖b‖ := by
  apply (Finset.sum_le_sum (s := Finset.univ) fun i _ => coord_sub_bound w b i).trans
  simp [Finset.sum_add_distrib, normOne]

private theorem coord_margin {w : FacetSpace} {t : ℝ} (h : ∀ j, t ≤ |w j|) (i : Fin 3) :
    |w i| + t ≤ normOne w := by
  obtain ⟨j, hji⟩ := exists_ne i
  calc
    _ ≤ |w i| + |w j| := by gcongr; exact h j
    _ = ∑ k ∈ ({i, j} : Finset (Fin 3)), |w k| := by simp [Ne.symm hji]
    _ ≤ normOne w := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun k _ _ => abs_nonneg _)

private theorem section_of_small_norm {a l : ℝ} {b w : FacetSpace}
    (hl : 0 ≤ l) (ha : l ≤ a) (hw : normOne w + 3 * ‖b‖ ≤ 1/2) :
    w ∈ sectionSet a l b := by
  have h₁ : normOne w ≤ 1/2 := by linarith [norm_nonneg b]
  have h₂ := (normOne_sub_bound w b).trans hw
  exact ⟨by linarith, by linarith, fun i => (coord_le_sum w i).trans h₁,
    fun i => (coord_le_sum (w - b) i).trans h₂⟩

private theorem section_away_from_planes {a l : ℝ} {b w : FacetSpace}
    (hl : 0 ≤ l) (ha : l ≤ a) (hw : w ∈ model a l b)
    (hfar : ∀ i, 8 * (a + ‖b‖) ≤ |w i|) : w ∈ sectionSet a l b := by
  obtain ⟨s, hs, hw⟩ := mem_iUnion.mp hw
  have h₁ := hw.trans (add_le_add_right (min_le_left l (a - l + signDot s b)) (1/2))
  have h₂ := hw.trans (add_le_add_right (min_le_right l (a - l + signDot s b)) (1/2))
  have hnorm := norm_nonneg b
  have hs' (i : Fin 3) : 0 ≤ signs s i * (w - b) i := by
    have hw' := signed_coord_abs s w i
    rw [abs_of_nonneg (hs i)] at hw'
    have hb := (le_abs_self _).trans_eq (signed_coord_abs s b i)
    rw [PiLp.sub_apply, mul_sub]
    linarith [hfar i, coord_bound b i]
  have hcube (i : Fin 3) : |w i| + ‖b‖ ≤ 1/2 := by
    linarith [coord_margin hfar i]
  refine ⟨h₁, ?_, fun i => by linarith [hcube i],
    fun i => (coord_sub_bound w b i).trans (hcube i)⟩
  rw [← signDot_of_orthant hs', signDot_sub, signDot_of_orthant hs]
  linarith

/-- The discrepancy lies both near a coordinate plane and near the
octahedral boundary. No smallness assumption on the displacement is needed. -/
theorem model_sdiff_sectionSet_subset_strip (a l : ℝ) (b : FacetSpace)
    (hl : 0 ≤ l) (ha : l ≤ a) :
    model a l b \ sectionSet a l b ⊆ strip (a + ‖b‖) := by
  rintro w ⟨hw, hnot⟩
  constructor
  · by_contra! hfar
    exact hnot (section_away_from_planes hl ha hw fun i => (hfar i).le)
  · have hlow : 1/2 < normOne w + 3 * ‖b‖ :=
      lt_of_not_ge fun h => hnot (section_of_small_norm hl ha h)
    obtain ⟨s, _, hbound⟩ := mem_iUnion.mp hw
    have hoff : offset a l b s ≤ l := min_le_left _ _
    exact abs_le.mpr ⟨by linarith [norm_nonneg b], by linarith [norm_nonneg b]⟩

/-- The outer approximation overestimates the section by at most the
volume of the strip along the octahedron's edges. -/
theorem section_error (a l : ℝ) (b : FacetSpace) (hl : 0 ≤ l) (ha : l ≤ a)
    (hr : a + ‖b‖ ≤ 1/100) (hm : IsCompact (model a l b))
    (hs : IsCompact (strip (a + ‖b‖))) :
    |volume.real (sectionSet a l b) - volume.real (model a l b)| ≤
      volume.real (strip (a + ‖b‖)) := by
  -- The comparison itself is independent of the scale of the expansion.
  have _ := hr
  have hsm := sectionSet_subset_model a l b
  have hf := hm.measure_lt_top (μ := volume)
  have hle := measureReal_mono hsm hf.ne
  have hcover : model a l b ⊆ sectionSet a l b ∪ strip (a + ‖b‖) := by
    intro w hw
    by_cases h : w ∈ sectionSet a l b
    · exact Or.inl h
    · exact Or.inr (model_sdiff_sectionSet_subset_strip a l b hl ha ⟨hw, h⟩)
  have hfin := measure_union_lt_top (measure_lt_top_mono hsm hf) hs.measure_lt_top
  have hvol := (measureReal_mono hcover hfin.ne).trans (measureReal_union_le _ _)
  rw [abs_of_nonpos (sub_nonpos.mpr hle)]
  linarith

/-! ## A uniform lower bound for inward displacements -/

private def inwardBox (a : ℝ) : Set X :=
  {x | x 0 ∈ Ico (1/2 - a) (1/2) ∧ ∀ i : Fin 3, x i.succ ∈ Ico (-(3/20)) (3/20)}

private theorem mem_V_of_box_bounds {x : X} (hx : |x 0| ≤ 1/2)
    (ht : ∀ i : Fin 3, |x i.succ| ≤ 1/6) : x ∈ V := by
  constructor
  · intro i
    cases i using Fin.cases with
    | zero => exact hx
    | succ i => linarith [ht i]
  · rw [Fin.sum_univ_succ, Fin.sum_univ_three]
    linarith [ht 0, ht 1, ht 2]

private theorem inwardBox_subset (a : ℝ) (b : FacetSpace)
    (ha : a ≤ 1/100) (hb : ‖b‖ ≤ 1/100) :
    inwardBox a ⊆ {x | x ∈ V ∧ x - point a b ∈ V} := by
  rintro x ⟨⟨hlo, hhi⟩, ht⟩
  have htail (i : Fin 3) : |x i.succ| ≤ 3/20 := abs_le.mpr ⟨(ht i).1, (ht i).2.le⟩
  constructor
  · exact mem_V_of_box_bounds (abs_le.mpr ⟨by linarith, hhi.le⟩)
      (fun i => by linarith [htail i])
  · apply mem_V_of_box_bounds
    · change |x 0 - (1 - a)| ≤ 1/2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · intro i
      simp only [PiLp.sub_apply, point, Fin.cons_succ]
      obtain ⟨hx₁, hx₂⟩ := abs_le.mp (htail i)
      obtain ⟨hb₁, hb₂⟩ := abs_le.mp ((coord_bound b i).trans hb)
      exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem volume_inwardBox (a : ℝ) (ha : 0 ≤ a) :
    volume.real (inwardBox a) = 27/1000 * a := by
  let lo (i : Fin 4) : ℝ := if i = 0 then 1/2 - a else -(3/20)
  let hi (i : Fin 4) : ℝ := if i = 0 then 1/2 else 3/20
  have he : inwardBox a = (WithLp.ofLp : X → (Fin 4 → ℝ)) ⁻¹'
      univ.pi (fun i => Ico (lo i) (hi i)) := by
    ext x
    simp [inwardBox, mem_pi, Fin.forall_fin_succ, lo, hi]
  have hm : MeasurableSet (univ.pi (fun i => Ico (lo i) (hi i))) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  rw [measureReal_def, he, (PiLp.volume_preserving_ofLp (Fin 4)).measure_preimage
    hm.nullMeasurableSet, Real.volume_pi_Ico, Fin.prod_univ_four]
  norm_num [lo, hi, ENNReal.toReal_ofReal ha]
  ring

/-- For 0 ≤ a ≤ 1/100 and ‖b‖ ≤ 1/100, each section at depth in [0,a] contains a fixed
cube of side 3/10. Normalization by `rho` doubles its volume.
-/
theorem h_point_lower (a : ℝ) (b : FacetSpace) (ha : a ≤ 1/100) (hb : ‖b‖ ≤ 1/100) :
    27/500 * a ≤ h (point a b) := by
  rcases le_total a 0 with ha₀ | ha₀
  · exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) ha₀).trans (h_nonneg _)
  have hf := measure_lt_top_mono (μ := volume)
    (show {x | x ∈ V ∧ x - point a b ∈ V} ⊆ V from fun _ hx => hx.1)
    isCompact_V.measure_lt_top
  have hvol := measureReal_mono (inwardBox_subset a b ha hb) hf.ne
  rw [volume_inwardBox a ha₀] at hvol
  unfold h rho
  linarith

end Slice
end Cell
