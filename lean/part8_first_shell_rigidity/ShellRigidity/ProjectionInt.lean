-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Filters
public import ShellRigidity.Isometry
public import ShellRigidity.ProbeConstant
public import ShellRigidity.Normalize
public import ShellRigidity.FilterOps
public import ShellRigidity.FilterDistance
public import ShellRigidity.ProjectionMoment
public import ShellRigidity.ProjectionApprox

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FirstShell.UnitGapBasics FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem projection_moment_int {P : Measure CountingMeasure} {η : Measure E4}
    {S : Set E4} {J : Measure Sample}
    (hp : StationaryUnitGapLaw P) (hη : IsDiffraction P η)
    (hj : projection P η S J) :
    Integrable (fun ω => ω.2 0 ^ 2) J := by
  obtain ⟨g, K, hK, hg, _, _, heJ, _⟩ := hj.2
  have hg0 : probe (g 0) :=
    ⟨HasCompactSupport.of_support_subset_isCompact hK
      ((subset_tsupport (g 0)).trans (hg 0).1), (hg 0).2⟩
  have hi := (spectral_isometry P η (g 0) hp hη hg0).1
  rw [← hj.1.2.1] at hi
  have hmap : AEMeasurable (Prod.fst : Sample → CountingMeasure) J :=
    measurable_fst.aemeasurable
  have hiJ : Integrable (fun ω : Sample => filtered (g 0) ω.1 0 ^ 2) J :=
    (integrable_map_measure hi.aestronglyMeasurable hmap).mp hi
  have hc : Continuous (fun f : C(E4, ℝ) => f 0 ^ 2) := by fun_prop
  have hm : Measurable (fun ω : Sample => ω.2 0 ^ 2) :=
    hc.measurable.comp measurable_snd
  refine ((hiJ.const_mul 2).add ((heJ 0).const_mul 2)).mono'
    hm.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  change ‖ω.2 0 ^ 2‖ ≤
    2 * filtered (g 0) ω.1 0 ^ 2 + 2 * (filtered (g 0) ω.1 0 - ω.2 0) ^ 2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith only [sq_nonneg (2 * filtered (g 0) ω.1 0 - ω.2 0)]

theorem projection_approximants {P : Measure CountingMeasure} {η : Measure E4}
    {S : Set E4} (hp : StationaryUnitGapLaw P) (hη : IsDiffraction P η)
    (hs : selection S) :
    ∃ (g : ℕ → 𝓢(E4, ℂ)) (K : Set E4), IsCompact K ∧
      (∀ n, tsupport (g n) ⊆ K ∧ probe (g n)) ∧
      (∀ n, Integrable
        (fun ξ => ‖g n ξ - S.indicator (fun _ => (1 : ℂ)) ξ‖ ^ 2) η) ∧
      ∀ n : ℕ, (∫ ξ, ‖g n ξ - S.indicator (fun _ => (1 : ℂ)) ξ‖ ^ 2 ∂η) ≤
        (1 / 4 : ℝ) ^ n := by
  haveI : IsFiniteMeasureOnCompacts η := local_finiteness P η hp hη
  have hneg : ∀ s : Set E4, MeasurableSet s → η (Neg.neg ⁻¹' s) = η s :=
    ((autocorr_and_diffraction_props P hp).2.2 η hη).2.2
  obtain ⟨f, K, hK, hf, hi, ht⟩ := select_approx hneg hs
  have hsmall (n : ℕ) : ∃ k : ℕ,
      (∫ ξ, ‖f k ξ - S.indicator (fun _ => (1 : ℂ)) ξ‖ ^ 2 ∂η) <
        (1 / 4 : ℝ) ^ n := by
    have hpos : 0 < (1 / 4 : ℝ) ^ n := by positivity
    exact (ht.eventually (Iio_mem_nhds hpos)).exists
  choose k hk using hsmall
  exact ⟨fun n => f (k n), K, hK, fun n => hf (k n),
    fun n => hi (k n), fun n => (hk n).le⟩

end ShellRigidity
