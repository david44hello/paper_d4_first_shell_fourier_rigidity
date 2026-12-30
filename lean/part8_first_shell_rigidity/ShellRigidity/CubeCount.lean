-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.CheckerTests

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

private theorem mean_toReal {P : Measure CountingMeasure}
    {g : CountingMeasure → ℝ≥0∞} (hm : Measurable g)
    (hfin : (∫⁻ X, g X ∂P) < ⊤) :
    Integrable (fun X => (g X).toReal) P ∧
      (∫ X, (g X).toReal ∂P) = (∫⁻ X, g X ∂P).toReal := by
  refine ⟨⟨(ENNReal.measurable_toReal.comp hm).aestronglyMeasurable, ?_⟩,
    integral_toReal hm.aemeasurable (ae_lt_top' hm.aemeasurable hfin.ne)⟩
  rw [HasFiniteIntegral]
  refine lt_of_le_of_lt ?_ hfin
  refine lintegral_mono fun X => ?_
  rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
    Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal_le

theorem cube_mean {P : Measure CountingMeasure} (hp : StationaryUnitGapLaw P) :
    Integrable cubeCount P ∧ ∫ X, cubeCount X ∂P = 1 / 2 := by
  have hm : Measurable (fun X : CountingMeasure => countingMeasureOf X unitCube) :=
    (Measure.measurable_coe unitCube_measurableSet).comp measurable_countingMeasureOf
  have hmean := congrArg (fun μ : Measure E4 => μ unitCube)
    (meanIntensity_eq_half_volume P hp)
  simp only [Measure.smul_apply, volume_unitCube, smul_eq_mul, mul_one] at hmean
  unfold meanIntensity at hmean
  rw [Measure.bind_apply unitCube_measurableSet
    measurable_countingMeasureOf.aemeasurable] at hmean
  have hfin : (∫⁻ X, countingMeasureOf X unitCube ∂P) < ⊤ := by
    rw [hmean]
    norm_num
  obtain ⟨hi, he⟩ := mean_toReal hm hfin
  refine ⟨hi, ?_⟩
  unfold cubeCount Measure.real
  rw [he, hmean]
  norm_num

open MeasureTheory.Measure in
theorem pair_bind {P : Measure CountingMeasure} {f : 𝓢(E4, ℂ)}
    (hf : Integrable (fun x => f x) (autocorr P)) :
    ∫ x, f x ∂autocorr P = ∫ X, (∫ x, f x ∂pairDiffMeasure X) ∂P := by
  unfold autocorr at hf ⊢
  have hm : AEMeasurable pairDiffMeasure P :=
    measurable_pairDiffMeasure.aemeasurable
  have hfm : Measurable (fun x : E4 => f x) := f.continuous.measurable
  first
  | apply integral_bind <;>
      first
      | exact hm
      | exact hf
      | exact hfm
      | exact measurable_pairDiffMeasure
      | exact hfm.stronglyMeasurable
      | exact hfm.aemeasurable
  | have hae : ∀ᵐ X ∂P, Integrable (fun x => f x) (pairDiffMeasure X) := by
      have hfin : (∫⁻ X, ∫⁻ x, ‖f x‖ₑ ∂pairDiffMeasure X ∂P) < ⊤ := by
        rw [← Measure.lintegral_bind hm hfm.enorm.aemeasurable]
        exact hf.hasFiniteIntegral
      exact (ae_lt_top'
        ((Measure.measurable_lintegral hfm.enorm).comp_aemeasurable hm)
        hfin.ne).mono fun X hX => ⟨hfm.aestronglyMeasurable, hX⟩
    let pos (g : E4 → ℝ) (μ : Measure E4) :=
      (∫⁻ x, ENNReal.ofReal (g x) ∂μ).toReal
    have hpos (g : E4 → ℝ) (hg : Measurable g)
        (hi : Integrable g (P.bind pairDiffMeasure)) :
        Integrable (fun X => pos g (pairDiffMeasure X)) P ∧
          (∫ X, pos g (pairDiffMeasure X) ∂P) = pos g (P.bind pairDiffMeasure) := by
      have hu : Measurable (fun x => ENNReal.ofReal (g x)) :=
        ENNReal.measurable_ofReal.comp hg
      have hfin : (∫⁻ x, ENNReal.ofReal (g x) ∂(P.bind pairDiffMeasure)) < ⊤ := by
        have hn := hi.hasFiniteIntegral
        rw [HasFiniteIntegral] at hn
        refine lt_of_le_of_lt ?_ hn
        refine lintegral_mono fun x => ?_
        rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
          Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal (le_abs_self _)
      unfold pos
      rw [Measure.lintegral_bind hm hu.aemeasurable] at hfin ⊢
      exact mean_toReal
        ((Measure.measurable_lintegral hu).comp measurable_pairDiffMeasure) hfin
    have hreal (g : E4 → ℝ) (hg : Measurable g)
        (hi : Integrable g (P.bind pairDiffMeasure))
        (ha : ∀ᵐ X ∂P, Integrable g (pairDiffMeasure X)) :
        Integrable (fun X => ∫ x, g x ∂pairDiffMeasure X) P ∧
          (∫ x, g x ∂(P.bind pairDiffMeasure)) =
            ∫ X, (∫ x, g x ∂pairDiffMeasure X) ∂P := by
      obtain ⟨hip, hep⟩ := hpos g hg hi
      obtain ⟨hin, hen⟩ := hpos (fun x => -g x) hg.neg hi.neg
      have he :
          (fun X => pos g (pairDiffMeasure X) -
            pos (fun x => -g x) (pairDiffMeasure X)) =ᵐ[P]
          fun X => ∫ x, g x ∂pairDiffMeasure X :=
        ha.mono fun X hX =>
          (integral_eq_lintegral_pos_part_sub_lintegral_neg_part hX).symm
      refine ⟨(hip.sub hin).congr he, ?_⟩
      rw [← integral_congr_ae he, integral_sub hip hin, hep, hen]
      exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi
    obtain ⟨hir, her⟩ := hreal (fun x => (f x).re)
      (Complex.continuous_re.measurable.comp hfm) hf.re
      (hae.mono fun X hX => hX.re)
    obtain ⟨hii, hei⟩ := hreal (fun x => (f x).im)
      (Complex.continuous_im.measurable.comp hfm) hf.im
      (hae.mono fun X hX => hX.im)
    have hsplit (μ : Measure E4) (hi : Integrable (fun x => f x) μ) :
        (∫ x, f x ∂μ) =
          ((∫ x, (f x).re ∂μ : ℝ) : ℂ) +
          ((∫ x, (f x).im ∂μ : ℝ) : ℂ) * Complex.I := by
      have hr : (∫ x, (f x).re ∂μ) = (∫ x, f x ∂μ).re :=
        Complex.reCLM.integral_comp_comm hi
      have hj : (∫ x, (f x).im ∂μ) = (∫ x, f x ∂μ).im :=
        Complex.imCLM.integral_comp_comm hi
      rw [hr, hj, Complex.re_add_im]
    have hcast (g : CountingMeasure → ℝ) (hi : Integrable g P) :
        (∫ X, (g X : ℂ) ∂P) = ((∫ X, g X ∂P : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hi
    have hr : Integrable
        (fun X => ((∫ x, (f x).re ∂pairDiffMeasure X : ℝ) : ℂ)) P :=
      Complex.ofRealCLM.integrable_comp hir
    have hj : Integrable
        (fun X => ((∫ x, (f x).im ∂pairDiffMeasure X : ℝ) : ℂ)) P :=
      Complex.ofRealCLM.integrable_comp hii
    rw [hsplit _ hf, her, hei,
      integral_congr_ae (hae.mono fun X hX => hsplit (pairDiffMeasure X) hX),
      integral_add hr (hj.mul_const Complex.I), integral_mul_const,
      hcast _ hir, hcast _ hii]

end ShellRigidity
