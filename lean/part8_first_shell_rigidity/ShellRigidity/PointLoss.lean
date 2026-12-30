-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Levels
public import ShellRigidity.WeightMass
public import ShellRigidity.Pointwise
public import ShellRigidity.SiteLift
public import ShellRigidity.SpatialAverage
public import ShellRigidity.SiteIntensity
public import ShellRigidity.TransportProof
public import ShellRigidity.SiteBase

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem loss_rule {B : 𝓢(E4, ℂ)} (h : PointRule B) (a : Marked)
    (hm : mono a.1.2) (ht : temperate a.1.2) :
    (siteValue a - 24) ^ 2 ≤ loss B a ∧
      (loss B a ≤ 0 → siteValue a = 24 ∧
        ∀ x, a.1.2 (a.2 + x) = a.1.2 (a.2 - x)) := by
  have hp : siteValue a ^ 2 ≤ localSquare B a ∧
      (localSquare B a = siteValue a ^ 2 →
        ∀ x, a.1.2 (a.2 + x) = a.1.2 (a.2 - x)) := by
    simpa only [siteValue, localSquare, localSignal, quadratic,
      Complex.norm_real, Real.norm_eq_abs, sq_abs] using h a.1.2 hm ht a.2
  have he : loss B a = (siteValue a - 24) ^ 2 +
      (localSquare B a - siteValue a ^ 2) := by
    unfold loss
    ring
  have hd : 0 ≤ localSquare B a - siteValue a ^ 2 :=
    sub_nonneg.mpr hp.1
  have hs := sq_nonneg (siteValue a - 24)
  rw [he]
  refine ⟨le_add_of_nonneg_right hd, fun hz => ?_⟩
  have hv : (siteValue a - 24) ^ 2 = 0 :=
    le_antisymm ((le_add_of_nonneg_right hd).trans hz) hs
  have hq : localSquare B a - siteValue a ^ 2 = 0 :=
    le_antisymm ((le_add_of_nonneg_left hs).trans hz) hd
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hv), hp.2 (sub_eq_zero.mp hq)⟩

theorem loss_integral {J : Measure Sample} (hn : normalized J)
    {B : 𝓢(E4, ℂ)} (h : PointRule B) :
    Integrable (loss B) (cubeSites J) ∧
      0 ≤ᵐ[cubeSites J] loss B ∧
      (∫ a, loss B a ∂cubeSites J) =
        correlation B J - 48 * meanSite J + 24 ^ 2 := by
  obtain ⟨P, hp, _, hj, hm⟩ := hn
  haveI : IsProbabilityMeasure (cubeSites J) := cube_probability hp hj
  have hi : Integrable (fun ω : Sample => ω.2 0 ^ 2) J := by
    by_contra hni
    have hz : (24 : ℝ) = 0 := hm.symm.trans (integral_undef hni)
    norm_num at hz
  obtain ⟨hlocal, _, hcorr⟩ :=
    transport B (fun x => x ^ 2) hp hj (by fun_prop) hi
  change Integrable (localSquare B) (cubeSites J) at hlocal
  change (∫ a, localSquare B a ∂cubeSites J) = correlation B J at hcorr
  have hbound : ∀ᵐ a ∂cubeSites J,
      (siteValue a - 24) ^ 2 ≤ loss B a := by
    unfold cubeSites
    apply ae_restrict_of_ae
    filter_upwards [lift_ae hj.2.2.2, lift_ae (temperate_ae hj hi)] with a ha ht
    exact (loss_rule h a ha ht).1
  have hsq : ∀ᵐ a ∂cubeSites J, siteValue a ^ 2 ≤ localSquare B a := by
    filter_upwards [hbound] with a ha
    unfold loss at ha
    rw [sub_sq] at ha
    linarith only [ha]
  have hv : Measurable siteValue := by
    have heval : Continuous (fun p : C(E4, ℝ) × E4 => p.1 p.2) := by
      fun_prop
    have hpair : Measurable (fun a : Marked => (a.1.2, a.2)) :=
      (measurable_snd.comp measurable_fst).prodMk measurable_snd
    exact heval.measurable.comp hpair
  have hvi : Integrable siteValue (cubeSites J) := by
    have hone : Integrable (fun _ : Marked => (1 : ℝ)) (cubeSites J) :=
      integrable_const _
    refine (hlocal.add hone).mono' hv.aestronglyMeasurable ?_
    filter_upwards [hsq] with a ha
    change ‖siteValue a‖ ≤ localSquare B a + 1
    rw [Real.norm_eq_abs]
    have hs := sq_nonneg (|siteValue a| - 1)
    rw [sub_sq, sq_abs] at hs
    linarith only [hs, ha, abs_nonneg (siteValue a)]
  have hmean := (site_value_mean hvi).2
  have h48 : Integrable (fun a => 48 * siteValue a) (cubeSites J) :=
    hvi.const_mul 48
  have hdiff : Integrable
      (fun a => localSquare B a - 48 * siteValue a) (cubeSites J) :=
    hlocal.sub h48
  have hc : Integrable (fun _ : Marked => (24 : ℝ) ^ 2) (cubeSites J) :=
    integrable_const _
  refine ⟨hdiff.add hc, ?_, ?_⟩
  · filter_upwards [hbound] with a ha
    exact (sq_nonneg (siteValue a - 24)).trans ha
  · unfold loss
    rw [integral_add hdiff hc, integral_sub hlocal h48, integral_const_mul,
      hcorr, hmean, integral_const]
    simp

end ShellRigidity

end

end
