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

theorem sites_bind {J : Measure Sample} {f : Marked → ℝ}
    (hf : Measurable f) (hi : Integrable f (sites J)) :
    Integrable (fun ω => ∫ a, f a ∂tagged ω) J ∧
      (∫ a, f a ∂sites J) = ∫ ω, (∫ a, f a ∂tagged ω) ∂J := by
  unfold sites at hi ⊢
  have hm : AEMeasurable tagged J := measurable_tagged.aemeasurable
  have henorm (r : ℝ) : ‖r‖ₑ = ENNReal.ofReal ‖r‖ := by
    rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
  have hnorm : Measurable (fun a => ‖f a‖ₑ) := by
    simp only [henorm]
    exact ENNReal.measurable_ofReal.comp hf.norm
  have hae : ∀ᵐ ω ∂J, Integrable f (tagged ω) := by
    have hfin : (∫⁻ ω, ∫⁻ a, ‖f a‖ₑ ∂tagged ω ∂J) < ⊤ := by
      rw [← Measure.lintegral_bind hm hnorm.aemeasurable]
      exact hi.hasFiniteIntegral
    exact (ae_lt_top'
      ((Measure.measurable_lintegral hnorm).comp_aemeasurable hm)
      hfin.ne).mono fun ω hω => ⟨hf.aestronglyMeasurable, hω⟩
  let pos (g : Marked → ℝ) (μ : Measure Marked) :=
    (∫⁻ a, ENNReal.ofReal (g a) ∂μ).toReal
  have hpos (g : Marked → ℝ) (hg : Measurable g)
      (hgi : Integrable g (J.bind tagged)) :
      Integrable (fun ω => pos g (tagged ω)) J ∧
      (∫ ω, pos g (tagged ω) ∂J) = pos g (J.bind tagged) := by
    have hu : Measurable (fun a => ENNReal.ofReal (g a)) :=
      ENNReal.measurable_ofReal.comp hg
    have hmeas : Measurable (fun ω =>
        ∫⁻ a, ENNReal.ofReal (g a) ∂tagged ω) :=
      (Measure.measurable_lintegral hu).comp measurable_tagged
    have hfin : (∫⁻ a, ENNReal.ofReal (g a) ∂(J.bind tagged)) < ⊤ := by
      have hn := hgi.hasFiniteIntegral
      rw [HasFiniteIntegral] at hn
      refine lt_of_le_of_lt ?_ hn
      refine lintegral_mono fun a => ?_
      rw [henorm, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    unfold pos
    rw [Measure.lintegral_bind hm hu.aemeasurable] at hfin ⊢
    refine ⟨⟨(ENNReal.measurable_toReal.comp hmeas).aestronglyMeasurable, ?_⟩,
      integral_toReal hmeas.aemeasurable (ae_lt_top' hmeas.aemeasurable hfin.ne)⟩
    rw [HasFiniteIntegral]
    refine lt_of_le_of_lt ?_ hfin
    refine lintegral_mono fun ω => ?_
    rw [henorm, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  obtain ⟨hip, hep⟩ := hpos f hf hi
  obtain ⟨hin, hen⟩ := hpos (fun a => -f a) hf.neg hi.neg
  have he :
      (fun ω => pos f (tagged ω) - pos (fun a => -f a) (tagged ω)) =ᵐ[J]
      fun ω => ∫ a, f a ∂tagged ω :=
    hae.mono fun ω hω =>
      (integral_eq_lintegral_pos_part_sub_lintegral_neg_part hω).symm
  refine ⟨(hip.sub hin).congr he, ?_⟩
  rw [← integral_congr_ae he, integral_sub hip hin, hep, hen]
  exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi

theorem sites_integrable {J : Measure Sample} {f : Marked → ℝ}
    (hf : Measurable f) (ha : ∀ᵐ ω ∂J, Integrable f (tagged ω))
    (hi : Integrable (fun ω => ∫ a, ‖f a‖ ∂tagged ω) J) :
    Integrable f (sites J) := by
  have henorm (r : ℝ) : ‖r‖ₑ = ENNReal.ofReal ‖r‖ := by
    rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
  have hm : Measurable (fun a => ENNReal.ofReal ‖f a‖) :=
    ENNReal.measurable_ofReal.comp hf.norm
  have he :
      (fun ω => ∫⁻ a, ENNReal.ofReal ‖f a‖ ∂tagged ω) =ᵐ[J]
      fun ω => ENNReal.ofReal (∫ a, ‖f a‖ ∂tagged ω) :=
    ha.mono fun ω hω =>
      (ofReal_integral_eq_lintegral_ofReal hω.norm
        (Eventually.of_forall fun _ => norm_nonneg _)).symm
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, sites]
  simp only [henorm]
  rw [Measure.lintegral_bind measurable_tagged.aemeasurable hm.aemeasurable,
    lintegral_congr_ae he,
    ← ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _)]
  exact ENNReal.ofReal_lt_top

end ShellRigidity
