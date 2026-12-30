-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Energy
public import ShellRigidity.SiteLift
public import ShellRigidity.SiteIntensity
public import ShellRigidity.SiteInvariant

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.UnitGapBasics FirstShell.CampbellDiffraction FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap
open scoped InnerProductSpace

set_option autoImplicit false

theorem cube_bad {J : Measure Sample} {B : 𝓢(E4, ℂ)} {δ : ℝ}
    (hδ : 0 < δ) (hl : Integrable (loss B) (cubeSites J))
    (hp : 0 ≤ᵐ[cubeSites J] loss B) :
    J {ω : Sample | ∃ p, p ∈ unitCube ∧ ω.1.mult p ≠ 0 ∧ δ < loss B (ω,p)} ≤
      ENNReal.ofReal (∫ a, loss B a ∂cubeSites J) / ENNReal.ofReal δ := by
  let bad : Set Marked :=
    {a | ENNReal.ofReal δ ≤ ENNReal.ofReal (loss B a)}
  let hull := toMeasurable (cubeSites J) bad
  have hhull : MeasurableSet hull := measurableSet_toMeasurable _ _
  let s : Set Marked := hull ∩ (Prod.snd ⁻¹' unitCube)
  have hs : MeasurableSet s :=
    hhull.inter (unitCube_measurableSet.preimage measurable_snd)
  have heval : Measurable (fun ω : Sample => tagged ω s) :=
    (Measure.measurable_coe hs).comp measurable_tagged
  let t : Set Sample := (fun ω : Sample => tagged ω s) ⁻¹' Set.Ici 1
  have ht : MeasurableSet t := measurableSet_Ici.preimage heval
  have hsub :
      {ω : Sample | ∃ p, p ∈ unitCube ∧ ω.1.mult p ≠ 0 ∧ δ < loss B (ω,p)} ⊆ t := by
    rintro ω ⟨p, hcube, hmult, hloss⟩
    have hbad : (ω, p) ∈ bad := ENNReal.ofReal_le_ofReal hloss.le
    have ha : (ω, p) ∈ s :=
      ⟨subset_toMeasurable (cubeSites J) bad hbad, hcube⟩
    have hmk : Measurable (Prod.mk ω : E4 → Marked) :=
      measurable_const.prodMk measurable_id
    have hone : 1 ≤ ω.1.mult p := Nat.pos_of_ne_zero hmult
    have hcast : (1 : ℝ≥0∞) ≤ (ω.1.mult p : ℝ≥0∞) := by
      exact_mod_cast hone
    have hcount : 1 ≤ countingMeasureOf ω.1 (Prod.mk ω ⁻¹' s) := by
      refine hcast.trans ?_
      rw [countingMeasureOf_apply ω.1 (hs.preimage hmk)]
      refine le_trans ?_ (ENNReal.le_tsum
        (⟨p, hmult⟩ : {x : E4 // ω.1.mult x ≠ 0}))
      simp [ha]
    change 1 ≤ tagged ω s
    rw [tagged, Measure.map_apply hmk hs, Measure.smul_apply, smul_eq_mul]
    refine le_trans (show (1 : ℝ≥0∞) ≤ 2 by norm_num) ?_
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hcount (show (0 : ℝ≥0∞) ≤ 2 from bot_le)
  have hmarkov : cubeSites J bad ≤
      ENNReal.ofReal (∫ a, loss B a ∂cubeSites J) / ENNReal.ofReal δ := by
    have hm : AEMeasurable (fun a => ENNReal.ofReal (loss B a)) (cubeSites J) :=
      hl.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    rw [ofReal_integral_eq_lintegral_ofReal hl hp]
    exact meas_ge_le_lintegral_div hm
      (ENNReal.ofReal_pos.mpr hδ).ne' ENNReal.ofReal_ne_top
  calc
    J {ω : Sample | ∃ p, p ∈ unitCube ∧ ω.1.mult p ≠ 0 ∧ δ < loss B (ω,p)}
        ≤ J t := measure_mono hsub
    _ = ∫⁻ ω, t.indicator (1 : Sample → ℝ≥0∞) ω ∂J := by
      rw [lintegral_indicator_one ht]
    _ ≤ ∫⁻ ω, tagged ω s ∂J := by
      refine lintegral_mono fun ω => ?_
      by_cases hω : ω ∈ t
      · rw [Set.indicator_of_mem hω, Pi.one_apply]
        exact hω
      · rw [Set.indicator_of_notMem hω]
        exact bot_le
    _ = sites J s := by
      rw [sites, Measure.bind_apply hs measurable_tagged.aemeasurable]
    _ = cubeSites J hull := by
      rw [cubeSites, Measure.restrict_apply hhull]
    _ = cubeSites J bad := measure_toMeasurable _
    _ ≤ _ := hmarkov

end ShellRigidity
