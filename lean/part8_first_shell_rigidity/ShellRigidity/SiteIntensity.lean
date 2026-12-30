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

theorem sites_density {P : Measure CountingMeasure} {J : Measure Sample}
    (hp : StationaryUnitGapLaw P) (hj : joint P J)
    {A : Set E4} (hA : MeasurableSet A) :
    sites J (Prod.snd ⁻¹' A) = volume A := by
  have hpre : MeasurableSet ((Prod.snd : Marked → E4) ⁻¹' A) :=
    hA.preimage measurable_snd
  have htag (ω : Sample) :
      tagged ω (Prod.snd ⁻¹' A) = 2 * countingMeasureOf ω.1 A := by
    have hm : Measurable (Prod.mk ω : E4 → Marked) :=
      measurable_const.prodMk measurable_id
    have heq : Prod.mk ω ⁻¹' ((Prod.snd : Marked → E4) ⁻¹' A) = A := rfl
    rw [tagged, Measure.map_apply hm hpre, heq, Measure.smul_apply, smul_eq_mul]
  have hm : Measurable (fun X : CountingMeasure => countingMeasureOf X A) :=
    (Measure.measurable_coe hA).comp measurable_countingMeasureOf
  have hf : Measurable (Prod.fst : Sample → CountingMeasure) := measurable_fst
  have hm' : Measurable (fun ω : Sample => countingMeasureOf ω.1 A) :=
    hm.comp hf
  have hmean := congrArg (fun μ : Measure E4 => μ A)
    (meanIntensity_eq_half_volume P hp)
  unfold meanIntensity at hmean
  rw [Measure.bind_apply hA measurable_countingMeasureOf.aemeasurable,
    Measure.smul_apply, smul_eq_mul] at hmean
  have hhalf : (2 : ℝ≥0∞) * (1 / 2) = 1 := by
    rw [one_div]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  rw [sites, Measure.bind_apply hpre measurable_tagged.aemeasurable]
  simp_rw [htag]
  rw [lintegral_const_mul _ hm', ← lintegral_map hm hf, hj.2.1,
    hmean, ← mul_assoc, hhalf, one_mul]

theorem sites_sigma {P : Measure CountingMeasure} {J : Measure Sample}
    (hp : StationaryUnitGapLaw P) (hj : joint P J) :
    SigmaFinite (sites J) := by
  have hS : (sites J).FiniteSpanningSetsIn {s | MeasurableSet s} := by
    refine ⟨fun n => Prod.snd ⁻¹' Metric.ball (0 : E4) (n : ℝ), ?_, ?_, ?_⟩
    · intro n
      exact Metric.isOpen_ball.measurableSet.preimage measurable_snd
    · intro n
      rw [sites_density hp hj Metric.isOpen_ball.measurableSet]
      exact measure_ball_lt_top
    · refine Set.eq_univ_of_forall fun a => ?_
      obtain ⟨n, hn⟩ := exists_nat_gt (dist a.2 (0 : E4))
      exact Set.mem_iUnion.mpr ⟨n, Metric.mem_ball.mpr hn⟩
  exact hS.sigmaFinite

theorem cube_probability {P : Measure CountingMeasure} {J : Measure Sample}
    (hp : StationaryUnitGapLaw P) (hj : joint P J) :
    IsProbabilityMeasure (cubeSites J) := by
  refine ⟨?_⟩
  rw [cubeSites, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    sites_density hp hj unitCube_measurableSet, volume_unitCube]

end ShellRigidity
