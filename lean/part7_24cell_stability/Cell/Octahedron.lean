-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Statements
public import Cell.Slice

@[expose] public section
namespace Cell

/-! # Volume of the octahedral model for a facet section

Each orthant contributes a dilate of the same unit simplex. The coordinate
planes are null, so the eight radii give an exact cubic volume formula.
Its linear part is the first variation used in the section estimate for (12).
-/

open MeasureTheory Metric Set
open scoped ENNReal Pointwise
noncomputable section
namespace Slice

private theorem norm_le_one_norm (x : FacetSpace) : ‖x‖ ≤ normOne x := by
  unfold normOne
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs]
  nlinarith only [mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1)),
    mul_nonneg (add_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1))) (abs_nonneg (x 2))]

private theorem simplex_compact (s : FacetSigns) (r : ℝ) : IsCompact (simplex s r) := by
  have hc : IsClosed (simplex s r) := by
    simp only [simplex, normOne, ofPred_and, ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_le (by fun_prop) continuous_const)
  apply (isCompact_closedBall (0 : FacetSpace) r).of_isClosed_subset hc
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  exact (norm_le_one_norm x).trans hx.2

/-- Compactness holds even when some of the orthant pieces are empty. -/
theorem isCompact_model (a l : ℝ) (b : FacetSpace) : IsCompact (model a l b) :=
  isCompact_iUnion fun s => simplex_compact s _

private theorem abs_sign_coord (s : FacetSigns) (i : Fin 3) : |signs s i| = 1 := by
  fin_cases i <;> simp [signs, abs_signValue]

private theorem signs_injective : Function.Injective signs := by
  have hinj : Function.Injective signValue := by
    intro a b
    cases a <;> cases b <;> norm_num [signValue]
  intro s t h
  exact Prod.ext (hinj (congrFun h 0)) (Prod.ext (hinj (congrFun h 1)) (hinj (congrFun h 2)))

private theorem coordinate_plane_null (i : Fin 3) :
    volume {x : FacetSpace | x i = 0} = 0 := by
  let f : FacetSpace →ₗ[ℝ] ℝ :=
    { toFun := fun x => x i
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have h : LinearMap.ker f ≠ ⊤ := by
    intro he
    have hx : (WithLp.toLp 2 (fun _ : Fin 3 => (1 : ℝ))) ∈ LinearMap.ker f := by
      rw [he]
      trivial
    exact one_ne_zero (LinearMap.mem_ker.mp hx)
  exact volume.addHaar_submodule (LinearMap.ker f) h

private theorem simplex_aeDisjoint {s t : FacetSigns} (hst : s ≠ t) (r u : ℝ) :
    AEDisjoint volume (simplex s r) (simplex t u) := by
  have hne : signs s ≠ signs t := fun h => hst (signs_injective h)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  refine measure_mono_null ?_ (coordinate_plane_null i)
  intro x hx
  by_contra h
  apply hi
  apply mul_right_cancel₀ (show x i ≠ 0 from h)
  rw [← abs_of_nonneg (hx.1.1 i), ← abs_of_nonneg (hx.2.1 i), abs_mul, abs_mul,
    abs_sign_coord, abs_sign_coord]

private theorem volume_orthants (r : FacetSigns → ℝ) :
    volume.real (⋃ s, simplex s (r s)) = ∑ s, volume.real (simplex s (r s)) := by
  have hd : Pairwise (Function.onFun (AEDisjoint volume) (fun s => simplex s (r s))) :=
    fun _ _ h => simplex_aeDisjoint h _ _
  rw [measureReal_def, measure_iUnion₀ hd
    (fun s => (simplex_compact s _).measurableSet.nullMeasurableSet), tsum_fintype,
    ENNReal.toReal_sum (fun s _ => (simplex_compact s _).measure_lt_top.ne)]
  rfl

/-! ## A common volume coefficient -/

private abbrev positiveOrthant : FacetSigns := (true, true, true)

private theorem positive_sign (i : Fin 3) : signs positiveOrthant i = 1 := by
  fin_cases i <;> simp [signs, signValue]

private theorem unit_simplex_pos : 0 < volume.real (simplex positiveOrthant 1) := by
  let U := {x : FacetSpace | (∀ i, 0 < x i) ∧ normOne x < 1}
  have ho : IsOpen U := by
    simp only [U, normOne, ofPred_and, ofPred_forall]
    exact (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by fun_prop)).inter
      (isOpen_lt (by fun_prop) continuous_const)
  have hu : U.Nonempty := by
    refine ⟨WithLp.toLp 2 (fun _ => (1 / 4 : ℝ)), ?_⟩
    norm_num [U, normOne]
  have hs : U ⊆ simplex positiveOrthant 1 := by
    intro x hx
    exact ⟨fun i => by rw [positive_sign, one_mul]; exact (hx.1 i).le, hx.2.le⟩
  exact ENNReal.toReal_pos ((ho.measure_pos volume hu).trans_le (measure_mono hs)).ne'
    (simplex_compact _ _).measure_lt_top.ne

private theorem sign_cancel (s : FacetSigns) (i : Fin 3) (a : ℝ) :
    signs s i * (signs s i * a) = a := by
  rw [← mul_assoc, ← sq, ← sq_abs, abs_sign_coord, one_pow, one_mul]

/-- The coordinate sign change taking the positive orthant to the orthant of `s`. -/
private def signChange (s : FacetSigns) : FacetSpace ≃ₗᵢ[ℝ] FacetSpace where
  toFun x := WithLp.toLp 2 fun i => signs s i * x i
  invFun x := WithLp.toLp 2 fun i => signs s i * x i
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp [mul_left_comm]
  left_inv x := by ext i; exact sign_cancel s i (x i)
  right_inv x := by ext i; exact sign_cancel s i (x i)
  norm_map' x := by
    change ‖(WithLp.toLp 2 (fun i => signs s i * x i) : FacetSpace)‖ = ‖x‖
    simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, abs_mul, abs_sign_coord, one_mul]

private theorem volume_unit_simplex (s : FacetSigns) :
    volume.real (simplex s 1) = volume.real (simplex positiveOrthant 1) := by
  have he : signChange s ⁻¹' simplex positiveOrthant 1 = simplex s 1 := by
    have hcoord (x : FacetSpace) (i : Fin 3) : signChange s x i = signs s i * x i := rfl
    ext x
    simp only [mem_preimage, simplex, mem_ofPred_eq, positive_sign, one_mul, normOne,
      hcoord, abs_mul, abs_sign_coord]
  rw [measureReal_def, measureReal_def,
    ← (signChange s).measurePreserving.measure_preimage
      (simplex_compact positiveOrthant 1).measurableSet.nullMeasurableSet, he]

private theorem simplex_dilate (s : FacetSigns) {r : ℝ} (hr : 0 < r) :
    simplex s r = r • simplex s 1 := by
  have scale (x : FacetSpace) (t : ℝ) :
      r • x ∈ simplex s (r * t) ↔ x ∈ simplex s t := by
    have hsign (i : Fin 3) : signs s i * (r * x i) = r * (signs s i * x i) :=
      mul_left_comm _ _ _
    simp only [simplex, mem_ofPred_eq, normOne, PiLp.smul_apply, smul_eq_mul, hsign,
      abs_mul, abs_of_pos hr, ← Finset.mul_sum, mul_le_mul_iff_right₀ hr,
      mul_nonneg_iff_of_pos_left hr]
  have mem (x : FacetSpace) : r • x ∈ simplex s r ↔ x ∈ simplex s 1 := by
    simpa only [mul_one] using scale x 1
  ext x
  constructor
  · intro hx
    refine ⟨r⁻¹ • x, (mem _).mp ?_, smul_inv_smul₀ hr.ne' _⟩
    rwa [smul_inv_smul₀ hr.ne']
  · rintro ⟨y, hy, rfl⟩
    exact (mem y).mpr hy

private theorem volume_simplex (s : FacetSigns) (r : ℝ) :
    volume.real (simplex s r) = (max r 0) ^ 3 * volume.real (simplex positiveOrthant 1) := by
  rcases lt_or_ge 0 r with hr | hr
  · rw [max_eq_left hr.le, simplex_dilate s hr, measureReal_def,
      Measure.addHaar_smul_of_nonneg _ hr.le,
      show Module.finrank ℝ FacetSpace = 3 by simp [FacetSpace], ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ← measureReal_def, volume_unit_simplex]
  · have hnull : volume (simplex s r) = 0 := by
      refine measure_mono_null ?_ (coordinate_plane_null 0)
      intro x hx
      have hx0 := norm_le_zero_iff.mp ((norm_le_one_norm x).trans (hx.2.trans hr))
      simp [hx0]
    simp [max_eq_right hr, measureReal_def, hnull]

/-- The exact volume, with nonpositive radii contributing zero. -/
theorem model_volume_eq (a l : ℝ) (b : FacetSpace) :
    volume.real (model a l b) = volume.real (simplex (true, true, true) 1) *
      ∑ s : FacetSigns, (max (1 / 2 + offset a l b s) 0) ^ 3 := by
  rw [model, volume_orthants, mul_comm, Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => volume_simplex s _

/-! ## First variation -/

private theorem sum_offset_sq {a l : ℝ} (b : FacetSpace) (hl : 0 ≤ l) (hla : l ≤ a) :
    ∑ s : FacetSigns, offset a l b s ^ 2 ≤ 8 * (a + ‖b‖) ^ 2 := by
  calc
    _ ≤ ∑ s : FacetSigns, (a ^ 2 + signDot s b ^ 2) := by
      refine Finset.sum_le_sum fun s _ => ?_
      rcases le_total 0 (offset a l b s) with hp | hn
      · have hu : offset a l b s ≤ a := (min_le_left _ _).trans hla
        exact (pow_le_pow_left₀ hp hu 2).trans (le_add_of_nonneg_right (sq_nonneg _))
      · have hd : -|signDot s b| ≤ offset a l b s :=
          le_min (by linarith [abs_nonneg (signDot s b)]) (by linarith [neg_abs_le (signDot s b)])
        have habs : |offset a l b s| ≤ |signDot s b| := by
          rw [abs_of_nonpos hn]
          linarith
        exact (sq_le_sq.mpr habs).trans (le_add_of_nonneg_left (sq_nonneg _))
    _ = 8 * a ^ 2 + 8 * ‖b‖ ^ 2 := by
      rw [Finset.sum_add_distrib, sum_signDot_sq]
      norm_num [FacetSigns]
    _ ≤ _ := by nlinarith only [mul_nonneg (hl.trans hla) (norm_nonneg b)]

private theorem cubic_error (d : FacetSigns → ℝ) (hd : ∑ s, d s ^ 2 ≤ 1 / 4) :
    |(∑ s, (max (1 / 2 + d s) 0) ^ 3) - (1 + 3 / 4 * ∑ s, d s)| ≤
      2 * ∑ s, d s ^ 2 := by
  have hlin : ∑ s, (1 / 8 + 3 / 4 * d s) = 1 + 3 / 4 * ∑ s, d s := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    norm_num [FacetSigns]
  rw [← hlin, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  have hs : d s ^ 2 ≤ 1 / 4 :=
    (Finset.single_le_sum (f := fun i => d i ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ s)).trans hd
  have hb : |d s| ≤ 1 / 2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs]
    linarith
  obtain ⟨hl, hu⟩ := abs_le.mp hb
  rw [max_eq_left (by linarith : 0 ≤ 1 / 2 + d s),
    show (1 / 2 + d s) ^ 3 - (1 / 8 + 3 / 4 * d s) = (3 / 2 + d s) * d s ^ 2 by ring,
    abs_mul, abs_of_nonneg (sq_nonneg (d s))]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (sq_nonneg _)

/-- The linear term is the sum of the eight offsets times a common positive
coefficient. The quadratic error bound is uniform in the section depth. -/
theorem model_volume : ∃ A B C : ℝ, 0 < A ∧ 0 < B ∧ 0 < C ∧
    ∀ (a l : ℝ) (b : FacetSpace), 0 ≤ l → l ≤ a → a + ‖b‖ ≤ 1/100 →
      |volume.real (model a l b) - (A + B * ∑ s : FacetSigns, offset a l b s)| ≤
        C * (a + ‖b‖)^2 := by
  let v := volume.real (simplex (true, true, true) 1)
  have hv : 0 < v := unit_simplex_pos
  refine ⟨v, v * (3 / 4), v * 16, hv, by positivity, by positivity, ?_⟩
  intro a l b hl hla hsmall
  have hs := sum_offset_sq b hl hla
  have hd : ∑ s, offset a l b s ^ 2 ≤ 1 / 4 := by
    have hq := pow_le_pow_left₀ (add_nonneg (hl.trans hla) (norm_nonneg b)) hsmall 2
    linarith
  have hlin (x : ℝ) : v + v * (3 / 4) * x = v * (1 + 3 / 4 * x) := by ring
  rw [model_volume_eq, hlin, ← mul_sub, abs_mul, abs_of_pos hv, mul_assoc v 16]
  apply mul_le_mul_of_nonneg_left _ hv.le
  exact (cubic_error (offset a l b) hd).trans (by linarith)

end Slice
end
end Cell
