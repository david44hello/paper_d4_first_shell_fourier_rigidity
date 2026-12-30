-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Transport
public import ShellRigidity.SiteIntensity
public import ShellRigidity.SiteInvariant
public import ShellRigidity.SiteTest

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem switch_test {P : Measure CountingMeasure} {J : Measure Sample}
    (hp : StationaryUnitGapLaw P) (hj : joint P J)
    (B : 𝓢(E4, ℂ)) (r : ℝ → ℝ) (hr : Continuous r)
    (hi : Integrable (Function.uncurry (originTest B r))
      ((sites J).prod volume)) :
    Integrable (localSignal B r) (cubeSites J) ∧
      (∫ a, localSignal B r a ∂cubeSites J) =
        ∫ a, (∫ z, originTest B r a z ∂volume) ∂sites J := by
  haveI : SigmaFinite (sites J) := sites_sigma hp hj
  obtain ⟨ht, ho⟩ := site_test B r hr
  let T := Function.uncurry (transportTest B r)
  let O := Function.uncurry (originTest B r)
  have hslice (z : E4) (g : ℝ → ℝ) (hg : Measurable g) :
      (Integrable (fun a => g (transportTest B r a z)) (sites J) ↔
        Integrable (fun a => g (originTest B r a z)) (sites J)) ∧
      (∫ a, g (transportTest B r a z) ∂sites J) =
        ∫ a, g (originTest B r a z) ∂sites J := by
    have hpz : Measurable (fun a : Marked => (a, z)) :=
      measurable_id.prodMk measurable_const
    have hm : Measurable (fun a : Marked => g (transportTest B r a z)) :=
      hg.comp (ht.comp hpz)
    have hz : AEMeasurable (move z) (sites J) :=
      (measurable_move z).aemeasurable
    have h₁ := integrable_map_measure hm.aestronglyMeasurable hz
    have h₂ := integral_map hz hm.aestronglyMeasurable
    rw [(move_preserving hj z).map_eq] at h₁ h₂
    simp only [Function.comp_def, site_move_identity] at h₁ h₂
    exact ⟨h₁, h₂⟩
  have hT : Integrable T ((sites J).prod volume) := by
    obtain ⟨hae, hn⟩ :=
      (integrable_prod_iff' ho.aestronglyMeasurable).mp hi
    refine (integrable_prod_iff' ht.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact hae.mono fun z hz => (hslice z id measurable_id).1.mpr hz
    · exact hn.congr (Eventually.of_forall fun z =>
        (hslice z (fun x => ‖x‖) measurable_id.norm).2.symm)
  have heq : (∫ p, T p ∂((sites J).prod volume)) =
      ∫ p, O p ∂((sites J).prod volume) := by
    rw [integral_prod_symm T hT, integral_prod_symm O hi]
    exact integral_congr_ae (Eventually.of_forall fun z =>
      (hslice z id measurable_id).2)
  have hlocal : Integrable (fun a => ∫ z, T (a, z) ∂volume) (sites J) := by
    first
    | exact hT.integral_prod_left
    | exact hT.integral_prod_right
  let S : Set Marked := Prod.snd ⁻¹' unitCube
  have hS : MeasurableSet S :=
    unitCube_measurableSet.preimage measurable_snd
  have hinner : (fun a : Marked => ∫ z, T (a, z) ∂volume) =
      S.indicator (localSignal B r) := by
    funext a
    change (∫ z, transportTest B r a z ∂volume) = _
    by_cases ha : a.2 ∈ unitCube
    · rw [Set.indicator_of_mem (show a ∈ S from ha)]
      simp only [transportTest, if_pos ha, localSignal]
    · rw [Set.indicator_of_notMem (show a ∉ S from ha)]
      simp [transportTest, ha]
  rw [hinner] at hlocal
  rw [integral_prod T hT, integral_prod O hi, hinner,
    integral_indicator hS] at heq
  exact ⟨(integrable_indicator_iff hS).mp hlocal, heq⟩

end ShellRigidity
