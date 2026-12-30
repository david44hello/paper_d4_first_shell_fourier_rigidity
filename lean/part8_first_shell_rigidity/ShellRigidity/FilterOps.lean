-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Filters
public import ShellRigidity.Isometry
public import ShellRigidity.ProbeConstant
public import ShellRigidity.Normalize

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FirstShell.UnitGapBasics FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem filter_sub {X : CountingMeasure} (ht : X.TranslationBounded) (hx : X.UnitGap)
    {g f : 𝓢(E4, ℂ)} (hg : probe g) (hf : probe f) :
    filtered (g - f) X 0 = filtered g X 0 - filtered f X 0 := by
  have hs (u : 𝓢(E4, ℂ)) :
      Summable (fun p : E4 => (X.mult p : ℝ) * profile u p) := by
    obtain ⟨_, _, hu⟩ := profile_bound u
    refine Summable.of_norm ((hu X ht hx).1.congr fun p => ?_)
    rw [norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs]
  rw [filtered_profile (probe_sub hg hf), filtered_profile hg, filtered_profile hf]
  unfold aggregate
  rw [← (hs g).tsum_sub (hs f)]
  refine tsum_congr fun p => ?_
  have hF (u : 𝓢(E4, ℂ)) : (𝓕 u) p =
      ∫ ξ : E4, Real.fourierChar (-(inner ℝ ξ p)) • u ξ ∂volume :=
    congrFun (SchwartzMap.fourier_coe u) p
  have hi (u : 𝓢(E4, ℂ)) :
      Integrable (fun ξ : E4 => Real.fourierChar (-(inner ℝ ξ p)) • u ξ) volume := by
    have hc : Continuous (fun ξ : E4 => Real.fourierChar (-(inner ℝ ξ p)) • u ξ) :=
      (Real.continuous_fourierChar.comp (by fun_prop)).smul u.continuous
    refine u.integrable.norm.mono' hc.aestronglyMeasurable
      (Eventually.of_forall fun ξ => ?_)
    simp only [Circle.norm_smul, le_refl]
  have hsub : (𝓕 (g - f)) p = (𝓕 g) p - (𝓕 f) p := by
    rw [hF (g - f), hF g, hF f, ← integral_sub (hi g) (hi f)]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    change Real.fourierChar (-(inner ℝ ξ p)) • (g ξ - f ξ) =
      Real.fourierChar (-(inner ℝ ξ p)) • g ξ -
        Real.fourierChar (-(inner ℝ ξ p)) • f ξ
    simp only [Circle.smul_def, smul_eq_mul, mul_sub]
  simp only [profile, hsub, Complex.sub_re, mul_sub]

theorem filter_bound {g : 𝓢(E4, ℂ)} (hg : probe g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : CountingMeasure, X.TranslationBounded → X.UnitGap →
      |filtered g X 0| ≤ C := by
  obtain ⟨C, hC, h⟩ := profile_bound g
  refine ⟨C, hC, fun X ht hx => ?_⟩
  obtain ⟨hs, hb⟩ := h X ht hx
  have hnorm (p : E4) :
      ‖(X.mult p : ℝ) * profile g p‖ = (X.mult p : ℝ) * |profile g p| := by
    rw [norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs]
  rw [filtered_profile hg, ← Real.norm_eq_abs]
  unfold aggregate
  calc
    _ ≤ ∑' p : E4, ‖(X.mult p : ℝ) * profile g p‖ :=
      norm_tsum_le_tsum_norm (hs.congr fun p => (hnorm p).symm)
    _ ≤ C := by
      simp_rw [hnorm]
      exact hb

theorem measurable_filter (g : 𝓢(E4, ℂ)) :
    Measurable (fun X => filtered g X 0) := by
  let f : E4 → ℝ := fun p => 2 * ((𝓕⁻ g) (0 - p)).re
  have hf : Continuous f :=
    continuous_const.mul (Complex.continuous_re.comp
      ((𝓕⁻ g).continuous.comp (continuous_const.sub continuous_id)))
  let s : Set CountingMeasure :=
    {X | (∫⁻ p, ‖f p‖ₑ ∂countingMeasureOf X) < ⊤}
  have hs : MeasurableSet s := by
    have ho : IsOpen (Set.Iio (⊤ : ℝ≥0∞)) := isOpen_Iio
    exact ho.measurableSet.preimage
      ((Measure.measurable_lintegral hf.measurable.enorm).comp
        measurable_countingMeasureOf)
  let pos (u : E4 → ℝ) (X : CountingMeasure) :=
    (∫⁻ p, ENNReal.ofReal (u p) ∂countingMeasureOf X).toReal
  have hpos (u : E4 → ℝ) (hu : Measurable u) : Measurable (pos u) :=
    ENNReal.measurable_toReal.comp
      ((Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hu)).comp
        measurable_countingMeasureOf)
  have he : (fun X => filtered g X 0) =
      s.indicator (fun X => pos f X - pos (fun p => -f p) X) := by
    funext X
    let a (p : E4) : ℝ := (X.mult p : ℝ) * f p
    have ha : Function.support a ⊆ {p : E4 | X.mult p ≠ 0} := by
      intro p hp
      change X.mult p ≠ 0
      intro h
      exact hp (by simp [a, h])
    have hsum : filtered g X 0 = ∑' p : E4, a p := by
      unfold filtered
      refine tsum_congr fun p => ?_
      dsimp only [a, f]
      ring
    rw [hsum, ← tsum_subtype_eq_of_support_subset ha]
    by_cases hX : X ∈ s
    · rw [Set.indicator_of_mem hX]
      have hi : Integrable f (countingMeasureOf X) :=
        ⟨hf.aestronglyMeasurable, hX⟩
      refine Eq.trans ?_ (integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi)
      unfold countingMeasureOf at hi ⊢
      rw [integral_sum_measure hi]
      refine tsum_congr fun p => ?_
      dsimp only [a]
      rw [integral_smul_measure, ENNReal.toReal_natCast, smul_eq_mul,
        integral_dirac' _ _ hf.stronglyMeasurable]
    · rw [Set.indicator_of_notMem hX]
      apply tsum_eq_zero_of_not_summable
      intro h
      apply hX
      change (∫⁻ p, ‖f p‖ₑ ∂countingMeasureOf X) < ⊤
      rw [countingMeasureOf, lintegral_sum_measure]
      have hterm (p : {x : E4 // X.mult x ≠ 0}) :
          (∫⁻ x, ‖f x‖ₑ ∂((X.mult p.1 : ℝ≥0∞) • Measure.dirac p.1)) =
            ENNReal.ofReal ‖a p.1‖ := by
        dsimp only [a]
        rw [lintegral_smul_measure, smul_eq_mul, lintegral_dirac,
          eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
          norm_mul (X.mult p.1 : ℝ) (f p.1), Real.norm_of_nonneg (Nat.cast_nonneg _),
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      simp_rw [hterm]
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun p : {x : E4 // X.mult x ≠ 0} => norm_nonneg (a p.1)) h.norm]
      exact ENNReal.ofReal_lt_top
  rw [he]
  exact ((hpos f hf.measurable).sub
    (hpos (fun p => -f p) hf.measurable.neg)).indicator hs

end ShellRigidity
