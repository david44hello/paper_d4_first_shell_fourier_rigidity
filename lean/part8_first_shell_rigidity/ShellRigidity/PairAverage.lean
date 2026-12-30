-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Filters
public import ShellRigidity.PairProfile

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FirstShell.UnitGapBasics FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem pair_average {P : Measure CountingMeasure} (hp : StationaryUnitGapLaw P)
    {f : E4 → ℝ} (hc : Continuous f)
    (hb : ∃ C : ℝ, ∀ᵐ X ∂P,
      Summable (fun p : E4 => (X.mult p : ℝ) * |f p|) ∧
      aggregate (fun p => |f p|) X ≤ C) :
    Integrable (fun X => aggregate f X ^ 2) P ∧
      (∫ X, aggregate f X ^ 2 ∂P) =
        ∫ x, (∫ p, pairFn f (p, x) ∂volume) ∂autocorr P := by
  haveI : IsProbabilityMeasure P := hp.1
  haveI : SigmaFinite (autocorr P) := autocorr_sigmaFinite P hp
  obtain ⟨C, hC⟩ := hb
  have hk : Continuous (pairFn f) :=
    (hc.comp continuous_fst).mul (hc.comp (continuous_fst.sub continuous_snd))
  have hm : Measurable (pairFn f) := hk.measurable
  have hprod : P.bind pairMeasureOf = volume.prod (autocorr P) :=
    meanPairMeasure_eq_prod P hp
  have henorm (r : ℝ) : ‖r‖ₑ = ENNReal.ofReal ‖r‖ := by
    rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
  have hae : ∀ᵐ X ∂P,
      Integrable (pairFn f) (pairMeasureOf X) ∧
      (∫ px, pairFn f px ∂pairMeasureOf X) = aggregate f X ^ 2 ∧
      (∫ px, ‖pairFn f px‖ ∂pairMeasureOf X) ≤ C ^ 2 := by
    filter_upwards [hC] with X hX
    obtain ⟨hi, he, hn⟩ := pair_profile hc hX.1
    refine ⟨hi, he, ?_⟩
    rw [hn]
    refine pow_le_pow_left₀ ?_ hX.2 2
    unfold aggregate
    exact tsum_nonneg fun p => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  have hmean : Integrable (pairFn f) (P.bind pairMeasureOf) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    simp only [henorm]
    rw [Measure.lintegral_bind measurable_pairMeasureOf.aemeasurable
      (show Measurable (fun x => ENNReal.ofReal ‖pairFn f x‖) from
        ENNReal.measurable_ofReal.comp hk.norm.measurable).aemeasurable]
    calc
      _ ≤ ∫⁻ _, ENNReal.ofReal (C ^ 2) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with X hX
        change (∫⁻ px, ENNReal.ofReal ‖pairFn f px‖ ∂pairMeasureOf X) ≤
          ENNReal.ofReal (C ^ 2)
        rw [← ofReal_integral_eq_lintegral_ofReal hX.1.norm
          (Eventually.of_forall fun _ => norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal hX.2.2
      _ = ENNReal.ofReal (C ^ 2) := by simp
      _ < ⊤ := ENNReal.ofReal_lt_top
  have integral_bind :
      Integrable (fun X => ∫ px, pairFn f px ∂pairMeasureOf X) P ∧
      (∫ px, pairFn f px ∂(P.bind pairMeasureOf)) =
        ∫ X, (∫ px, pairFn f px ∂pairMeasureOf X) ∂P := by
    let pos (g : E4 × E4 → ℝ) (μ : Measure (E4 × E4)) :=
      (∫⁻ px, ENNReal.ofReal (g px) ∂μ).toReal
    have hpos (g : E4 × E4 → ℝ) (hg : Measurable g)
        (hi : Integrable g (P.bind pairMeasureOf)) :
        Integrable (fun X => pos g (pairMeasureOf X)) P ∧
        (∫ X, pos g (pairMeasureOf X) ∂P) = pos g (P.bind pairMeasureOf) := by
      have hu : Measurable (fun px => ENNReal.ofReal (g px)) :=
        ENNReal.measurable_ofReal.comp hg
      have hmeas : Measurable (fun X =>
          ∫⁻ px, ENNReal.ofReal (g px) ∂pairMeasureOf X) :=
        (Measure.measurable_lintegral hu).comp measurable_pairMeasureOf
      have hfin : (∫⁻ px, ENNReal.ofReal (g px) ∂(P.bind pairMeasureOf)) < ⊤ := by
        have hf := hi.hasFiniteIntegral
        rw [HasFiniteIntegral] at hf
        refine lt_of_le_of_lt ?_ hf
        refine lintegral_mono fun px => ?_
        rw [henorm, Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal (le_abs_self _)
      unfold pos
      rw [Measure.lintegral_bind measurable_pairMeasureOf.aemeasurable
        hu.aemeasurable] at hfin ⊢
      refine ⟨⟨(ENNReal.measurable_toReal.comp hmeas).aestronglyMeasurable, ?_⟩,
        integral_toReal hmeas.aemeasurable (ae_lt_top' hmeas.aemeasurable hfin.ne)⟩
      rw [HasFiniteIntegral]
      refine lt_of_le_of_lt ?_ hfin
      refine lintegral_mono fun X => ?_
      rw [henorm, Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal_le
    obtain ⟨hip, hep⟩ := hpos (pairFn f) hm hmean
    obtain ⟨hin, hen⟩ := hpos (fun px => -pairFn f px) hm.neg hmean.neg
    have he :
        (fun X => pos (pairFn f) (pairMeasureOf X) -
          pos (fun px => -pairFn f px) (pairMeasureOf X)) =ᵐ[P]
        fun X => ∫ px, pairFn f px ∂pairMeasureOf X :=
      hae.mono fun X hX =>
        (integral_eq_lintegral_pos_part_sub_lintegral_neg_part hX.1).symm
    refine ⟨(hip.sub hin).congr he, ?_⟩
    rw [← integral_congr_ae he, integral_sub hip hin, hep, hen]
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hmean
  have hsq : (fun X => ∫ px, pairFn f px ∂pairMeasureOf X) =ᵐ[P]
      fun X => aggregate f X ^ 2 :=
    hae.mono fun X hX => hX.2.1
  refine ⟨integral_bind.1.congr hsq, ?_⟩
  rw [← integral_congr_ae hsq, ← integral_bind.2, hprod]
  rw [hprod] at hmean
  exact integral_prod_symm (pairFn f) hmean

end ShellRigidity
