-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Statements
public import Cell.Slice
public import Cell.Geometry

@[expose] public section
noncomputable section
namespace Cell
namespace Slice
open MeasureTheory Set Filter
open scoped ENNReal

/-! # Slicing the overlap at a coordinate facet

Depth is measured from the supporting hyperplane of the first cell. In these
coordinates the two normal constraints cut out the interval `[0, a]`.
-/

private def slicePoint (p : ℝ × FacetSpace) : X :=
  WithLp.toLp 2 (Fin.cons (1/2 - p.1) p.2.ofLp)

private theorem volume_preserving_slicePoint :
    MeasurePreserving slicePoint (volume.prod volume) volume := by
  have hs := MeasurePreserving.symm _
    (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0)
  have hd := (Measure.measurePreserving_sub_left volume (1/2 : ℝ)).prod
    (PiLp.volume_preserving_ofLp (Fin 3))
  have he : slicePoint = WithLp.toLp 2 ∘
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm ∘
      Prod.map (fun l : ℝ => 1/2 - l) WithLp.ofLp := by
    funext p
    simp only [slicePoint, Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply]
    change _ = WithLp.toLp 2 (Fin.insertNth (α := fun _ : Fin 4 => ℝ) 0
      (1/2 - p.1) p.2.ofLp)
    simp
  rw [he]
  exact (PiLp.volume_preserving_toLp (Fin 4)).comp (hs.comp hd)

private theorem mem_cell_iff (x : X) :
    x ∈ V ↔ (|x 0| ≤ 1/2 ∧ ∀ i : Fin 3, |x i.succ| ≤ 1/2) ∧
      |x 0| + normOne (facetTail x) ≤ 1 := by
  rw [V, mem_ofPred_eq, Fin.forall_fin_succ, Fin.sum_univ_succ]
  rfl

private theorem mem_overlap_iff {a : ℝ} (ha : a ≤ 1/100) (l : ℝ) (b w : FacetSpace) :
    slicePoint (l, w) ∈ V ∧ slicePoint (l, w) - point a b ∈ V ↔
      l ∈ Icc 0 a ∧ w ∈ sectionSet a l b := by
  rw [mem_cell_iff, mem_cell_iff]
  have ht : facetTail (slicePoint (l, w)) = w := by
    ext i
    simp [facetTail, slicePoint]
  have ht' : facetTail (slicePoint (l, w) - point a b) = w - b := by
    ext i
    simp [facetTail, slicePoint, point]
  rw [ht, ht']
  simp only [slicePoint, point, PiLp.sub_apply, WithLp.ofLp_toLp, Fin.cons_zero,
    Fin.cons_succ, sectionSet, mem_ofPred_eq, mem_Icc]
  constructor
  · rintro ⟨⟨⟨h₀, hw⟩, h₁⟩, ⟨⟨h₂, hb⟩, h₃⟩⟩
    have h₄ := le_abs_self (1/2 - l)
    have h₅ := neg_le_abs (1/2 - l - (1 - a))
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith, hw, hb⟩
  · rintro ⟨⟨hl, hla⟩, h₁, h₂, hw, hb⟩
    rw [abs_of_nonneg (by linarith : 0 ≤ 1/2 - l),
      abs_of_nonpos (by linarith : 1/2 - l - (1 - a) ≤ 0)]
    exact ⟨⟨⟨by linarith, hw⟩, by linarith⟩, ⟨⟨by linarith, hb⟩, by linarith⟩⟩

private theorem section_fubini {a : ℝ} (ha : a ≤ 1/100) (b : FacetSpace) :
    IntegrableOn (fun l => volume.real (sectionSet a l b)) (Icc 0 a) ∧
    h (point a b) = (∫ l in Icc (0 : ℝ) a, volume.real (sectionSet a l b)) / rho := by
  let S := {x : X | x ∈ V ∧ x - point a b ∈ V}
  let T := slicePoint ⁻¹' S
  have hS : MeasurableSet S :=
    measurableSet_V.inter (measurableSet_V.preimage (measurable_id.sub measurable_const))
  have hT : MeasurableSet T := hS.preimage volume_preserving_slicePoint.measurable
  have hfin : (volume.prod volume) T < ⊤ := by
    rw [show T = slicePoint ⁻¹' S from rfl,
      volume_preserving_slicePoint.measure_preimage hS.nullMeasurableSet]
    exact measure_lt_top_mono (show S ⊆ V from fun _ hx => hx.1) isCompact_V.measure_lt_top
  have hi : Integrable (T.indicator (1 : ℝ × FacetSpace → ℝ)) (volume.prod volume) :=
    (integrable_indicator_iff hT).mpr (integrableOn_const hfin.ne)
  have hf : (fun l => ∫ w : FacetSpace, T.indicator (1 : ℝ × FacetSpace → ℝ) (l, w)) =
      (Icc 0 a).indicator (fun l => volume.real (sectionSet a l b)) := by
    funext l
    have hm : MeasurableSet (Prod.mk l ⁻¹' T) := hT.preimage (by fun_prop)
    change (∫ w : FacetSpace, (Prod.mk l ⁻¹' T).indicator 1 w) = _
    rw [integral_indicator_one hm]
    have hfiber (w : FacetSpace) : w ∈ Prod.mk l ⁻¹' T ↔
        l ∈ Icc 0 a ∧ w ∈ sectionSet a l b := mem_overlap_iff ha l b w
    by_cases hl : l ∈ Icc 0 a
    · rw [indicator_of_mem hl, show Prod.mk l ⁻¹' T = sectionSet a l b by
        ext w; simp only [hfiber, hl, true_and]]
    · rw [indicator_of_notMem hl, show Prod.mk l ⁻¹' T = ∅ by
        ext w; simp [hfiber, hl], measureReal_empty]
  constructor
  · rw [← integrable_indicator_iff measurableSet_Icc, ← hf]
    exact hi.integral_prod_left
  · change volume.real S / rho = _
    rw [← volume_preserving_slicePoint.measureReal_preimage hS.nullMeasurableSet,
      ← integral_indicator_one hT, integral_prod _ hi, hf, integral_indicator measurableSet_Icc]

/-- The exact overlap integral in depth coordinates. The tangential displacement
is arbitrary, and negative depth gives an empty intersection. -/
theorem h_point_eq_integral {a : ℝ} (ha : |a| ≤ 1/100) (b : FacetSpace) :
    h (point a b) = (∫ l in (0 : ℝ)..max a 0, volume.real (sectionSet a l b)) / rho := by
  rw [(section_fubini (le_trans (le_abs_self a) ha) b).2]
  rcases le_or_gt 0 a with h | h
  · rw [max_eq_left h, intervalIntegral.integral_of_le h, integral_Icc_eq_integral_Ioc]
  · simp [max_eq_right h.le, Icc_eq_empty_of_lt h]

private theorem integral_offsets (A B a : ℝ) (b : FacetSpace) :
    (∫ l in (0 : ℝ)..max a 0, A + B * ∑ s : FacetSigns, offset a l b s) =
      A * max a 0 + B * F a b := by
  have hc : Continuous (fun l => B * ∑ s : FacetSigns, offset a l b s) := by
    unfold offset
    fun_prop
  have hs (s : FacetSigns) : Continuous (fun l => offset a l b s) := by
    unfold offset
    fun_prop
  rw [intervalIntegral.integral_add intervalIntegrable_const (hc.intervalIntegrable _ _),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm _ A,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (f := fun s l => offset a l b s)
      (fun s _ => (hs s).intervalIntegrable _ _)]
  rfl

/-- The uniform quadratic error in a section integrates to a cubic error in
the normalized overlap, giving the expansion in (12). -/
theorem expansion_of_sections {A B C : ℝ} (hC : 0 < C) (hsec : SectionEstimate A B C) :
    Expansion (A/rho) (B/rho) (C/rho) := by
  intro a b hab
  have ha : |a| ≤ 1/100 := (le_add_of_nonneg_right (norm_nonneg b)).trans hab
  have hr : 0 < rho := by norm_num [rho]
  have hi : IntervalIntegrable (fun l => volume.real (sectionSet a l b)) volume 0 (max a 0) := by
    rcases le_total 0 a with h | h
    · rw [max_eq_left h, intervalIntegrable_iff_integrableOn_Icc_of_le h]
      exact (section_fubini ((le_abs_self a).trans ha) b).1
    · rw [max_eq_right h]
  have hc : Continuous (fun l => A + B * ∑ s : FacetSigns, offset a l b s) := by
    unfold offset
    fun_prop
  have herr : |∫ l in (0 : ℝ)..max a 0, volume.real (sectionSet a l b) -
      (A + B * ∑ s : FacetSigns, offset a l b s)| ≤
      C * (|a| + ‖b‖)^2 * |max a 0 - 0| := by
    rw [← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro l hl
    rw [uIoc_of_le (le_max_right a 0)] at hl
    have hla : l ≤ a := (le_max_iff.mp hl.2).resolve_right (not_le.mpr hl.1)
    rw [Real.norm_eq_abs, abs_of_nonneg (hl.1.le.trans hla)]
    exact hsec a l b hl.1.le hla ((add_le_add_left (le_abs_self a) _).trans hab)
  rw [intervalIntegral.integral_sub hi (hc.intervalIntegrable _ _), integral_offsets,
    sub_zero, abs_of_nonneg (le_max_right a 0)] at herr
  have hlen : max a 0 ≤ |a| + ‖b‖ :=
    (max_le (le_abs_self a) (abs_nonneg a)).trans (le_add_of_nonneg_right (norm_nonneg b))
  rw [h_point_eq_integral ha b,
    show A/rho * max a 0 + B/rho * F a b = (A * max a 0 + B * F a b)/rho by ring,
    ← sub_div, abs_div, abs_of_pos hr]
  calc
    _ ≤ C * (|a| + ‖b‖)^2 * (|a| + ‖b‖) / rho :=
      div_le_div_of_nonneg_right (herr.trans (mul_le_mul_of_nonneg_left hlen
        (by positivity))) hr.le
    _ = _ := by ring

end Slice
end Cell
