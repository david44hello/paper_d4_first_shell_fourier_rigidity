-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Energy
public import ShellRigidity.SiteBind
public import ShellRigidity.SiteFiltered
public import ShellRigidity.SiteSwitch

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.UnitGapBasics FourierTransform
open scoped Classical RealInnerProductSpace InnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

set_option maxHeartbeats 800000 in
theorem transport : Transport := by
  intro P J B r hp hj hr hri
  haveI : SigmaFinite (sites J) := sites_sigma hp hj
  have hgap : ∀ᵐ ω ∂J, ω.1.TranslationBounded ∧ ω.1.UnitGap := by
    have hm : ∀ᵐ X ∂(J.map Prod.fst), X.TranslationBounded ∧ X.UnitGap := by
      rw [hj.2.1]
      exact hp.2.1
    exact ae_of_ae_map measurable_fst.aemeasurable hm
  let f : Marked → ℝ := fun a =>
    ((𝓕⁻ B) (-a.2)).re * r (a.1.2 0)
  have hv : Measurable (fun a : Marked => r (a.1.2 0)) := by
    have heval : Continuous (fun F : C(E4, ℝ) => F 0) := by
      fun_prop
    have hm : Measurable (fun a : Marked => a.1.2) :=
      measurable_snd.comp measurable_fst
    exact hr.measurable.comp (heval.measurable.comp hm)
  have hf : Measurable f := by
    have hk : Measurable (fun x : E4 => ((𝓕⁻ B) x).re) :=
      (Complex.continuous_re.comp (𝓕⁻ B).continuous).measurable
    have hs : Measurable (fun a : Marked => -a.2) :=
      measurable_snd.neg
    exact (hk.comp hs).mul hv
  have htag (ω : Sample) :
      f =ᵐ[tagged ω] fun a : Marked =>
        ((𝓕⁻ B) (-a.2)).re * r (ω.2 0) := by
    have he : ∀ᵐ a ∂tagged ω, r (a.1.2 0) = r (ω.2 0) := by
      have hmk : Measurable (Prod.mk ω : E4 → Marked) :=
        measurable_const.prodMk measurable_id
      have hs : MeasurableSet {a : Marked | r (a.1.2 0) = r (ω.2 0)} :=
        (measurableSet_singleton (r (ω.2 0))).preimage hv
      rw [tagged, ae_map_iff hmk.aemeasurable hs]
      exact Eventually.of_forall fun _ => rfl
    exact he.mono fun a ha =>
      congrArg (fun t : ℝ => ((𝓕⁻ B) (-a.2)).re * t) ha
  obtain ⟨C, _, hbound⟩ := filtered_at_sites B
  have hae : ∀ᵐ ω ∂J, Integrable f (tagged ω) ∧
      (∫ a, f a ∂tagged ω) = filtered B ω.1 0 * r (ω.2 0) ∧
      (∫ a, ‖f a‖ ∂tagged ω) ≤ C * |r (ω.2 0)| := by
    filter_upwards [hgap] with ω hω
    obtain ⟨hi, he, hb⟩ := hbound ω hω.1 hω.2 (r (ω.2 0))
    have hn : (fun a => ‖f a‖) =ᵐ[tagged ω]
        fun a => |((𝓕⁻ B) (-a.2)).re * r (ω.2 0)| := by
      filter_upwards [htag ω] with a ha
      exact (Real.norm_eq_abs (f a)).trans
        (congrArg (fun t : ℝ => |t|) ha)
    exact ⟨hi.congr (htag ω).symm,
      (integral_congr_ae (htag ω)).trans he,
      (integral_congr_ae hn).le.trans hb⟩
  have hnorm : Integrable (fun ω => ∫ a, ‖f a‖ ∂tagged ω) J := by
    let m (ω : Sample) :=
      (∫⁻ a, ENNReal.ofReal ‖f a‖ ∂tagged ω).toReal
    have hm : Measurable m :=
      ENNReal.measurable_toReal.comp
        ((Measure.measurable_lintegral
          (ENNReal.measurable_ofReal.comp hf.norm)).comp measurable_tagged)
    have hnn (ω : Sample) : 0 ≤ ∫ a, ‖f a‖ ∂tagged ω :=
      integral_nonneg fun _ => norm_nonneg _
    have he : m =ᵐ[J] fun ω => ∫ a, ‖f a‖ ∂tagged ω := by
      filter_upwards [hae] with ω hω
      dsimp only [m]
      rw [← ofReal_integral_eq_lintegral_ofReal hω.1.norm
        (Eventually.of_forall fun _ => norm_nonneg _),
        ENNReal.toReal_ofReal (hnn ω)]
    refine (hri.abs.const_mul C).mono' (hm.aestronglyMeasurable.congr he) ?_
    filter_upwards [hae] with ω hω
    exact (Real.norm_of_nonneg (hnn ω)).le.trans hω.2.2
  have hfi : Integrable f (sites J) :=
    sites_integrable hf (hae.mono fun _ hω => hω.1) hnorm
  have ho : Integrable (Function.uncurry (originTest B r))
      ((sites J).prod volume) := by
    have hm : AEStronglyMeasurable (Function.uncurry (originTest B r))
        ((sites J).prod volume) :=
      (site_test B r hr).2.aestronglyMeasurable
    refine (integrable_prod_iff hm).mpr ⟨?_, ?_⟩
    · exact Eventually.of_forall fun a => (origin_volume B r a).1
    · exact hfi.abs.congr (Eventually.of_forall fun a =>
        (origin_volume B r a).2.2.symm)
  obtain ⟨hlocal, hswitch⟩ := switch_test hp hj B r hr ho
  obtain ⟨houter, hbind⟩ := sites_bind hf hfi
  have heq : (fun ω => ∫ a, f a ∂tagged ω) =ᵐ[J]
      fun ω => filtered B ω.1 0 * r (ω.2 0) :=
    hae.mono fun _ hω => hω.2.1
  refine ⟨hlocal, houter.congr heq, ?_⟩
  calc
    _ = ∫ a, (∫ z, originTest B r a z ∂volume) ∂sites J := hswitch
    _ = ∫ a, f a ∂sites J :=
      integral_congr_ae (Eventually.of_forall fun a =>
        (origin_volume B r a).2.1)
    _ = ∫ ω, (∫ a, f a ∂tagged ω) ∂J := hbind
    _ = _ := integral_congr_ae heq

end ShellRigidity
