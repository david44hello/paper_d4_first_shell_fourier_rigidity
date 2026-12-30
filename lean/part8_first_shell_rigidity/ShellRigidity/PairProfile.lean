-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Filters

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FirstShell.UnitGapBasics FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem pair_profile {f : E4 → ℝ} (hc : Continuous f) {X : CountingMeasure}
    (hs : Summable (fun p : E4 => (X.mult p : ℝ) * |f p|)) :
    Integrable (pairFn f) (pairMeasureOf X) ∧
    (∫ px, pairFn f px ∂pairMeasureOf X) = aggregate f X ^ 2 ∧
    (∫ px, ‖pairFn f px‖ ∂pairMeasureOf X) = aggregate (fun p => |f p|) X ^ 2 := by
  haveI := countingMeasureOf_sigmaFinite X
  have hf : Integrable f (countingMeasureOf X) := by
    refine ⟨hc.aestronglyMeasurable, ?_⟩
    have henorm (x : ℝ) : ‖x‖ₑ = ENNReal.ofReal |x| := by
      rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Real.norm_eq_abs]
    rw [HasFiniteIntegral, countingMeasureOf, lintegral_sum_measure]
    have hterm (p : {x : E4 // X.mult x ≠ 0}) :
        (∫⁻ x, ‖f x‖ₑ ∂((X.mult p.1 : ℝ≥0∞) • Measure.dirac p.1)) =
          ENNReal.ofReal ((X.mult p.1 : ℝ) * |f p.1|) := by
      rw [lintegral_smul_measure, smul_eq_mul, lintegral_dirac, henorm,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    simp_rw [hterm]
    have hs' : Summable (fun p : {x : E4 // X.mult x ≠ 0} =>
        (X.mult p.1 : ℝ) * |f p.1|) := hs.subtype _
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun _ => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) hs']
    exact ENNReal.ofReal_lt_top
  have hmap : Measurable (fun pq : E4 × E4 => (pq.1, pq.1 - pq.2)) :=
    continuous_fst.measurable.prodMk (continuous_fst.sub continuous_snd).measurable
  have hpair (g : E4 → ℝ) (hg : Continuous g) (hi : Integrable g (countingMeasureOf X)) :
      Integrable (pairFn g) (pairMeasureOf X) ∧
      (∫ px, pairFn g px ∂pairMeasureOf X) = aggregate g X ^ 2 := by
    have hsum : (∫ p, g p ∂countingMeasureOf X) = aggregate g X := by
      unfold countingMeasureOf at hi ⊢
      rw [integral_sum_measure hi]
      calc
        _ = ∑' p : {x : E4 // X.mult x ≠ 0}, (X.mult p.1 : ℝ) * g p.1 := by
          refine tsum_congr fun p => ?_
          rw [integral_smul_measure, ENNReal.toReal_natCast, smul_eq_mul,
            integral_dirac' _ _ hg.stronglyMeasurable]
        _ = aggregate g X :=
          tsum_subtype_eq_of_support_subset
            (f := fun p : E4 => (X.mult p : ℝ) * g p)
            (s := {p : E4 | X.mult p ≠ 0}) fun p hp => by
              intro h0
              exact hp (by simp [h0])
    have hcont : Continuous (pairFn g) :=
      (hg.comp continuous_fst).mul (hg.comp (continuous_fst.sub continuous_snd))
    have hprod : Integrable (fun pq : E4 × E4 => g pq.1 * g pq.2)
        ((countingMeasureOf X).prod (countingMeasureOf X)) :=
      hi.mul_prod hi
    rw [pairMeasureOf_eq_prod_map X,
      integrable_map_measure hcont.aestronglyMeasurable hmap.aemeasurable,
      integral_map hmap.aemeasurable hcont.aestronglyMeasurable]
    simp only [Function.comp_def, pairFn, sub_sub_cancel]
    refine ⟨hprod, ?_⟩
    rw [integral_prod _ hprod]
    simp_rw [integral_const_mul]
    rw [integral_mul_const, hsum, sq]
  obtain ⟨hint, heq⟩ := hpair f hc hf
  refine ⟨hint, heq, ?_⟩
  simpa only [pairFn, Real.norm_eq_abs, abs_mul] using
    (hpair (fun p => |f p|) hc.abs hf.abs).2

end ShellRigidity
