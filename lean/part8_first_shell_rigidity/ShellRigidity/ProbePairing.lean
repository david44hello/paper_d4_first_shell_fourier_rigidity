-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Filters
public import ShellRigidity.Isometry
public import ShellRigidity.ProbeConstant
public import ShellRigidity.Normalize
public import ShellRigidity.FilterOps
public import ShellRigidity.SiteBase
public import ShellRigidity.SiteLift
public import ShellRigidity.TransportProof
public import ShellRigidity.SpatialAverage

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FirstShell.UnitGapBasics FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem projected_site_pair {P : Measure CountingMeasure} {J : Measure Sample}
    (hp : StationaryUnitGapLaw P) (hj : joint P J)
    (hi : Integrable (fun ω => ω.2 0 ^ 2) J)
    {B : 𝓢(E4, ℂ)} (hb : probe B)
    (hr : ∀ f : Field, mono f → temperate f → ∀ p,
      (∫ z : E4, ((𝓕⁻ B) (z-p)).re * f z ∂volume) = f p) :
    meanSite J = ∫ ω, filtered B ω.1 0 * ω.2 0 ∂J := by
  haveI : IsProbabilityMeasure J := hj.1
  have hfirst : Integrable (fun ω => ω.2 0) J := by
    have hev : Continuous (fun f : C(E4, ℝ) => f 0) := by fun_prop
    have hm : Measurable (fun ω : Sample => ω.2 0) :=
      hev.measurable.comp measurable_snd
    have hone : Integrable (fun _ : Sample => (1 : ℝ)) J := integrable_const _
    refine (hone.add hi).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    change ‖ω.2 0‖ ≤ 1 + ω.2 0 ^ 2
    rw [Real.norm_eq_abs]
    have hs := sq_nonneg (|ω.2 0| - 1)
    rw [sub_sq, sq_abs] at hs
    linarith only [hs, sq_nonneg (ω.2 0)]
  obtain ⟨hlocal, _, hpair⟩ := transport B id hp hj continuous_id hfirst
  have hgood : ∀ᵐ ω ∂J, mono ω.2 ∧ temperate ω.2 :=
    hj.2.2.2.and (temperate_ae hj hi)
  have hsites : ∀ᵐ a ∂sites J, localSignal B id a = siteValue a := by
    filter_upwards [lift_ae hgood] with a ha
    exact hr a.1.2 ha.1 ha.2 a.2
  have heq : localSignal B id =ᵐ[cubeSites J] siteValue := by
    unfold cubeSites
    exact ae_restrict_of_ae hsites
  calc
    meanSite J = ∫ a, siteValue a ∂cubeSites J :=
      (site_value_mean (hlocal.congr heq)).2.symm
    _ = ∫ a, localSignal B id a ∂cubeSites J :=
      integral_congr_ae heq.symm
    _ = ∫ ω, filtered B ω.1 0 * ω.2 0 ∂J := hpair

end ShellRigidity
