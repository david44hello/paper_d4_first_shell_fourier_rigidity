-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Transport
public import ShellRigidity.Tags

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem filtered_at_sites (B : 𝓢(E4, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ω : Sample, ω.1.TranslationBounded → ω.1.UnitGap →
      ∀ y : ℝ,
        Integrable (fun a : Marked => ((𝓕⁻ B) (-a.2)).re * y) (tagged ω) ∧
        (∫ a, ((𝓕⁻ B) (-a.2)).re * y ∂tagged ω) = filtered B ω.1 0 * y ∧
        (∫ a, |((𝓕⁻ B) (-a.2)).re * y| ∂tagged ω) ≤ C * |y| := by
  let f : 𝓢(E4, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) (𝓕⁻ B)
  let g : E4 → ℝ := fun p => ((𝓕⁻ B) (-p)).re
  have hg : Continuous g :=
    Complex.continuous_re.comp ((𝓕⁻ B).continuous.comp continuous_neg)
  have hgval (p : E4) : g p = (f p).re := rfl
  obtain ⟨C, hC, hmass⟩ := schwartz_mass f
  refine ⟨2 * C, by positivity, ?_⟩
  intro ω ht hx y
  obtain ⟨hs, hb⟩ := hmass ω.1 ht hx
  have hdom (p : E4) :
      (ω.1.mult p : ℝ) * |g p| ≤ (ω.1.mult p : ℝ) * ‖f p‖ := by
    rw [hgval]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (Nat.cast_nonneg _)
  have hsum : Summable (fun p : E4 => (ω.1.mult p : ℝ) * |g p|) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hdom hs
  have hbound : (∑' p : E4, (ω.1.mult p : ℝ) * |g p|) ≤ C :=
    (hsum.tsum_le_tsum hdom hs).trans hb
  have hi : Integrable g (countingMeasureOf ω.1) := by
    refine ⟨hg.aestronglyMeasurable, ?_⟩
    have henorm (x : ℝ) : ‖x‖ₑ = ENNReal.ofReal |x| := by
      rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Real.norm_eq_abs]
    rw [HasFiniteIntegral, countingMeasureOf, lintegral_sum_measure]
    have hterm (p : {x : E4 // ω.1.mult x ≠ 0}) :
        (∫⁻ x, ‖g x‖ₑ ∂((ω.1.mult p.1 : ℝ≥0∞) • Measure.dirac p.1)) =
          ENNReal.ofReal ((ω.1.mult p.1 : ℝ) * |g p.1|) := by
      rw [lintegral_smul_measure, smul_eq_mul, lintegral_dirac, henorm,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    simp_rw [hterm]
    have hs' : Summable (fun p : {x : E4 // ω.1.mult x ≠ 0} =>
        (ω.1.mult p.1 : ℝ) * |g p.1|) := hsum.subtype _
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun _ => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) hs']
    exact ENNReal.ofReal_lt_top
  have hgm : Measurable (fun a : Marked => g a.2) :=
    hg.measurable.comp measurable_snd
  have hgi : Integrable (fun a : Marked => g a.2) (tagged ω) := by
    refine ⟨hgm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, tagged_lintegral ω hgm.enorm]
    exact ENNReal.mul_lt_top (by norm_num) hi.hasFiniteIntegral
  have htag (u : E4 → ℝ) (hu : Continuous u)
      (hiu : Integrable u (countingMeasureOf ω.1)) :
      (∫ a, u a.2 ∂tagged ω) = 2 * ∑' p : E4, (ω.1.mult p : ℝ) * u p := by
    have hm : Measurable (Prod.mk ω : E4 → Marked) :=
      measurable_const.prodMk measurable_id
    have hmu : Measurable (fun a : Marked => u a.2) :=
      hu.measurable.comp measurable_snd
    have htwo : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by
      norm_num
    rw [tagged, integral_map hm.aemeasurable hmu.aestronglyMeasurable,
      integral_smul_measure, smul_eq_mul, htwo]
    change 2 * (∫ p, u p ∂countingMeasureOf ω.1) = _
    congr 1
    have hsupport : Function.support (fun p : E4 => (ω.1.mult p : ℝ) * u p) ⊆
        {p : E4 | ω.1.mult p ≠ 0} := by
      intro p hp
      change ω.1.mult p ≠ 0
      intro hzero
      exact hp (by simp [hzero])
    unfold countingMeasureOf at hiu ⊢
    rw [integral_sum_measure hiu, ← tsum_subtype_eq_of_support_subset hsupport]
    refine tsum_congr fun p => ?_
    rw [integral_smul_measure, ENNReal.toReal_natCast, smul_eq_mul,
      integral_dirac' _ _ hu.stronglyMeasurable]
  have hfiltered : (∫ a, g a.2 ∂tagged ω) = filtered B ω.1 0 := by
    rw [htag g hg hi, filtered, ← tsum_mul_left]
    refine tsum_congr fun p => ?_
    dsimp only [g]
    rw [zero_sub, mul_assoc]
  change Integrable (fun a : Marked => g a.2 * y) (tagged ω) ∧
    (∫ a, g a.2 * y ∂tagged ω) = filtered B ω.1 0 * y ∧
    (∫ a, |g a.2 * y| ∂tagged ω) ≤ 2 * C * |y|
  refine ⟨hgi.mul_const y, ?_, ?_⟩
  · rw [integral_mul_const, hfiltered]
  · simp_rw [abs_mul]
    rw [integral_mul_const, htag (fun p => |g p|) hg.abs hi.abs]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hbound (by norm_num)) (abs_nonneg y)

end ShellRigidity
