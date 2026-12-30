-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Energy
public import ShellRigidity.SiteInvariant

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.UnitGapBasics FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap
open scoped InnerProductSpace

set_option autoImplicit false

theorem expected_energy {J : Measure Sample} (hn : normalized J) :
    (∫⁻ ω, averagedEnergy ω.2 ∂J) = 24 * weightMass := by
  obtain ⟨P, _, _, hj, hm⟩ := hn
  haveI : IsProbabilityMeasure J := hj.1
  have hi : Integrable (fun ω : Sample => ω.2 0 ^ 2) J := by
    by_contra h
    have hz : (24 : ℝ) = 0 := hm.symm.trans (integral_undef h)
    norm_num at hz
  have heval : Continuous (fun p : Field × E4 => p.1 p.2 ^ 2) := by
    fun_prop
  have hsquare (z : E4) :
      Measurable (fun ω : Sample => ENNReal.ofReal (ω.2 z ^ 2)) := by
    have hp : Measurable (fun ω : Sample => (ω.2, z)) :=
      measurable_snd.prodMk measurable_const
    exact ENNReal.measurable_ofReal.comp (heval.measurable.comp hp)
  have hpoint (z : E4) :
      (∫⁻ ω, ENNReal.ofReal (ω.2 z ^ 2) ∂J) = 24 := by
    have h : (∫⁻ ω, ENNReal.ofReal (ω.2 0 ^ 2) ∂(J.map (shift (-z)))) = 24 := by
      rw [hj.2.2.1 (-z),
        ← ofReal_integral_eq_lintegral_ofReal hi
          (Eventually.of_forall fun ω => sq_nonneg (ω.2 0))]
      change ENNReal.ofReal (moment J) = 24
      rw [hm, ENNReal.ofReal_ofNat]
    rw [lintegral_map (hsquare 0) (measurable_shift (-z))] at h
    change (∫⁻ ω, ENNReal.ofReal (ω.2 (0 - (-z)) ^ 2) ∂J) = 24 at h
    simpa only [zero_sub, neg_neg] using h
  have hd : Measurable decayWeight := by
    unfold decayWeight
    simp_rw [zpow_neg]
    change Measurable (fun y : E4 => ((1 + ‖y‖) ^ (6 : ℕ))⁻¹)
    fun_prop
  let w : E4 × E4 → ℝ := fun p => stdKernel p.2 * decayWeight p.1
  have hw : Measurable w :=
    (stdKernel_continuous.measurable.comp measurable_snd).mul
      (hd.comp measurable_fst)
  have hw₀ (p : E4 × E4) : 0 ≤ w p := by
    exact mul_nonneg (stdKernel_nonneg p.2) (by unfold decayWeight; positivity)
  have hw' : Measurable (fun p => ENNReal.ofReal (w p)) :=
    ENNReal.measurable_ofReal.comp hw
  have hmass :
      (∫⁻ p : E4 × E4, ENNReal.ofReal (w p) ∂(volume.prod volume)) =
        weightMass := by
    rw [lintegral_prod _ hw'.aemeasurable, weightMass]
    refine lintegral_congr_ae (Eventually.of_forall fun y => ?_)
    change (∫⁻ x : E4, ENNReal.ofReal (stdKernel x * decayWeight y) ∂volume) =
      ENNReal.ofReal (decayWeight y)
    rw [← ofReal_integral_eq_lintegral_ofReal
      (stdKernel_integrable.mul_const (decayWeight y))
      (Eventually.of_forall fun x => hw₀ (y, x)),
      integral_mul_const, stdKernel_integral_one, one_mul]
  let F : (E4 × E4) × Sample → ℝ≥0∞ := fun a =>
    ENNReal.ofReal (w a.1 * a.2.2 (a.1.2 + a.1.1) ^ 2)
  have hF : Measurable F := by
    have hp : Measurable (fun a : (E4 × E4) × Sample =>
        (a.2.2, a.1.2 + a.1.1)) :=
      (measurable_snd.comp measurable_snd).prodMk
        ((measurable_snd.comp measurable_fst).add
          (measurable_fst.comp measurable_fst))
    exact ENNReal.measurable_ofReal.comp
      ((hw.comp measurable_fst).mul (heval.measurable.comp hp))
  have hmean (p : E4 × E4) :
      (∫⁻ ω, F (p, ω) ∂J) = ENNReal.ofReal (w p) * 24 := by
    dsimp only [F]
    simp_rw [ENNReal.ofReal_mul (hw₀ p)]
    rw [lintegral_const_mul _ (hsquare (p.2 + p.1)), hpoint]
  calc
    (∫⁻ ω, averagedEnergy ω.2 ∂J) =
        ∫⁻ a : (E4 × E4) × Sample, F a ∂((volume.prod volume).prod J) := by
      rw [lintegral_prod_symm _ hF.aemeasurable]
      refine lintegral_congr_ae (Eventually.of_forall fun ω => ?_)
      have hp : Measurable (fun p : E4 × E4 => (p, ω)) :=
        measurable_id.prodMk measurable_const
      have hsec : Measurable (fun p : E4 × E4 => F (p, ω)) :=
        hF.comp hp
      symm
      exact lintegral_prod (fun p => F (p, ω)) hsec.aemeasurable
    _ = 24 * weightMass := by
      rw [lintegral_prod _ hF.aemeasurable]
      simp_rw [hmean]
      rw [lintegral_mul_const _ hw', hmass, mul_comm]

end ShellRigidity
