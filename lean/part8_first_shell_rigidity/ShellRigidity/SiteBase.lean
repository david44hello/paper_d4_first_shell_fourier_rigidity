-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Transport
public import ShellRigidity.Tags
public import ShellRigidity.SiteBind

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

set_option maxHeartbeats 800000 in
theorem site_value_mean {J : Measure Sample}
    (hi : Integrable siteValue (cubeSites J)) :
    Integrable site J ∧ (∫ a, siteValue a ∂cubeSites J) = meanSite J := by
  let s : Set Marked := Prod.snd ⁻¹' unitCube
  have hs : MeasurableSet s :=
    unitCube_measurableSet.preimage measurable_snd
  have hv : Measurable siteValue := by
    have heval : Continuous (fun p : C(E4, ℝ) × E4 => p.1 p.2) := by
      fun_prop
    have hpair : Measurable (fun a : Marked => (a.1.2, a.2)) :=
      (measurable_snd.comp measurable_fst).prodMk measurable_snd
    exact heval.measurable.comp hpair
  let f : Marked → ℝ := s.indicator siteValue
  have hf : Measurable f := hv.indicator hs
  have hfi : Integrable f (sites J) := by
    change Integrable (s.indicator siteValue) (sites J)
    rw [integrable_indicator_iff hs]
    exact hi
  obtain ⟨houter, hbind⟩ := sites_bind hf hfi
  have hm : AEMeasurable tagged J := measurable_tagged.aemeasurable
  have hfin : (∫⁻ ω, ∫⁻ a, ‖f a‖ₑ ∂tagged ω ∂J) < ⊤ := by
    rw [← Measure.lintegral_bind hm hf.enorm.aemeasurable]
    exact hfi.hasFiniteIntegral
  have hae : ∀ᵐ ω ∂J, Integrable f (tagged ω) :=
    (ae_lt_top'
      ((Measure.measurable_lintegral hf.enorm).comp_aemeasurable hm)
      hfin.ne).mono fun ω hω => ⟨hf.aestronglyMeasurable, hω⟩
  have heq : (fun ω : Sample => ∫ a, f a ∂tagged ω) =ᵐ[J] site := by
    filter_upwards [hae] with ω hω
    have hmk : Measurable (Prod.mk ω : E4 → Marked) :=
      measurable_const.prodMk measurable_id
    let g : E4 → ℝ := fun p => f (ω, p)
    have hg : Measurable g := hf.comp hmk
    have htwo : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    have htop : (2 : ℝ≥0∞) ≠ ⊤ := by simp
    have hgi : Integrable g (countingMeasureOf ω.1) := by
      rw [tagged, integrable_map_measure hf.aestronglyMeasurable hmk.aemeasurable,
        integrable_smul_measure htwo htop] at hω
      exact hω
    let b (p : E4) : ℝ :=
      if p ∈ unitCube then 2 * (ω.1.mult p : ℝ) * ω.2 p else 0
    have hb : Function.support b ⊆ {p : E4 | ω.1.mult p ≠ 0} := by
      intro p hp
      change ω.1.mult p ≠ 0
      intro h
      exact hp (by simp [b, h])
    have hreal : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by
      simpa only [Nat.cast_ofNat] using ENNReal.toReal_natCast 2
    change (∫ a, f a ∂tagged ω) = site ω
    rw [tagged, integral_map hmk.aemeasurable hf.aestronglyMeasurable,
      integral_smul_measure, hreal, smul_eq_mul]
    change 2 * (∫ p, g p ∂countingMeasureOf ω.1) = ∑' p : E4, b p
    unfold countingMeasureOf at hgi ⊢
    rw [← tsum_subtype_eq_of_support_subset hb, integral_sum_measure hgi,
      ← tsum_mul_left]
    refine tsum_congr fun p => ?_
    rw [integral_smul_measure, ENNReal.toReal_natCast, smul_eq_mul,
      integral_dirac' _ _ hg.stronglyMeasurable]
    by_cases hp : p.1 ∈ unitCube <;>
      simp [g, f, s, Set.indicator, siteValue, b, hp, mul_assoc]
  refine ⟨houter.congr heq, ?_⟩
  change (∫ a in s, siteValue a ∂sites J) = ∫ ω, site ω ∂J
  rw [← integral_indicator hs]
  exact hbind.trans (integral_congr_ae heq)

end ShellRigidity
