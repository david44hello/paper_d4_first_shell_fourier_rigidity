-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Energy

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.UnitGapBasics FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap
open scoped InnerProductSpace

set_option autoImplicit false

theorem energy_coercive :
    ∃ c : ℝ≥0∞, 0 < c ∧ c < ⊤ ∧
      ∀ f : Field, c * weightedMass f ≤ averagedEnergy f := by
  have hw (x : E4) : decayWeight x = ((1 + ‖x‖) ^ (6 : ℕ))⁻¹ := by
    rw [decayWeight, zpow_neg,
      show (1 + ‖x‖) ^ (6 : ℤ) = (1 + ‖x‖) ^ (6 : ℕ) from rfl]
  have hwm : Measurable decayWeight := by
    rw [funext hw]
    fun_prop
  have hwpos (x : E4) : 0 < decayWeight x := by
    rw [hw]
    positivity
  have hwle (x : E4) : decayWeight x ≤ 1 := by
    rw [hw]
    exact inv_le_one_of_one_le₀
      (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg x)))
  have hsub (z x : E4) :
      decayWeight z * decayWeight x ≤ decayWeight (z - x) := by
    have htri : 1 + ‖z - x‖ ≤ (1 + ‖z‖) * (1 + ‖x‖) := by
      nlinarith only [norm_sub_le z x, mul_nonneg (norm_nonneg z) (norm_nonneg x)]
    rw [hw z, hw x, hw (z - x), ← mul_inv, ← mul_pow]
    refine inv_anti₀ (by positivity) ?_
    exact pow_le_pow_left₀ (by positivity) htri 6
  let k : E4 → ℝ≥0∞ := fun x => ENNReal.ofReal (stdKernel x * decayWeight x)
  have hk : Measurable k :=
    ENNReal.measurable_ofReal.comp (stdKernel_continuous.measurable.mul hwm)
  have hkm : Measurable (fun x : E4 => ENNReal.ofReal (stdKernel x)) :=
    ENNReal.measurable_ofReal.comp stdKernel_continuous.measurable
  have hunit : (∫⁻ x : E4, ENNReal.ofReal (stdKernel x) ∂volume) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal stdKernel_integrable
      (Eventually.of_forall stdKernel_nonneg), stdKernel_integral_one,
      ENNReal.ofReal_one]
  refine ⟨∫⁻ x : E4, k x ∂volume, ?_, ?_, ?_⟩
  · apply pos_iff_ne_zero.mpr
    intro hz
    have hae : ∀ᵐ x ∂volume, k x = 0 :=
      (lintegral_eq_zero_iff hk).mp hz
    have hz' : (∫⁻ x : E4, ENNReal.ofReal (stdKernel x) ∂volume) = 0 := by
      refine (lintegral_eq_zero_iff hkm).mpr ?_
      filter_upwards [hae] with x hx
      change ENNReal.ofReal (stdKernel x * decayWeight x) = 0 at hx
      rw [ENNReal.ofReal_mul (stdKernel_nonneg x)] at hx
      exact (mul_eq_zero.mp hx).resolve_right (ENNReal.ofReal_pos.mpr (hwpos x)).ne'
    exact one_ne_zero (hunit.symm.trans hz')
  · calc
      (∫⁻ x : E4, k x ∂volume) ≤
          ∫⁻ x : E4, ENNReal.ofReal (stdKernel x) ∂volume := by
        refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
        exact mul_le_of_le_one_right (stdKernel_nonneg x) (hwle x)
      _ = 1 := hunit
      _ < ⊤ := ENNReal.one_lt_top
  · intro f
    let m : E4 → ℝ≥0∞ := fun z => ENNReal.ofReal (decayWeight z * f z ^ 2)
    have hf : Measurable (fun z : E4 => f z ^ 2) := by
      have hc : Continuous (fun z : E4 => f z ^ 2) := by fun_prop
      exact hc.measurable
    have hm : Measurable m :=
      ENNReal.measurable_ofReal.comp (hwm.mul hf)
    have hshift (x : E4) :
        (∫⁻ y : E4, m (x + y) ∂volume) = weightedMass f := by
      have ht := measurePreserving_add_left volume x
      change (∫⁻ y : E4, m (x + y) ∂volume) = ∫⁻ z : E4, m z ∂volume
      rw [← lintegral_map hm ht.measurable, ht.map_eq]
    let F : E4 × E4 → ℝ≥0∞ := fun p =>
      ENNReal.ofReal (stdKernel p.1 * decayWeight p.2 * f (p.1 + p.2) ^ 2)
    have hF : Measurable F :=
      ENNReal.measurable_ofReal.comp
        (((stdKernel_continuous.measurable.comp measurable_fst).mul
          (hwm.comp measurable_snd)).mul
            (hf.comp (measurable_fst.add measurable_snd)))
    have hFm : AEMeasurable F (volume.prod volume) := hF.aemeasurable
    calc
      (∫⁻ x : E4, k x ∂volume) * weightedMass f =
          ∫⁻ x : E4, weightedMass f * k x ∂volume := by
        rw [lintegral_const_mul _ hk, mul_comm]
      _ ≤ ∫⁻ x : E4, ∫⁻ y : E4, F (x, y) ∂volume ∂volume := by
        refine lintegral_mono fun x => ?_
        have hmx : Measurable (fun y : E4 => m (x + y)) :=
          hm.comp (measurePreserving_add_left volume x).measurable
        rw [mul_comm, ← hshift x, ← lintegral_const_mul _ hmx]
        refine lintegral_mono fun y => ?_
        change ENNReal.ofReal (stdKernel x * decayWeight x) *
            ENNReal.ofReal (decayWeight (x + y) * f (x + y) ^ 2) ≤
          ENNReal.ofReal (stdKernel x * decayWeight y * f (x + y) ^ 2)
        rw [← ENNReal.ofReal_mul (mul_nonneg (stdKernel_nonneg x) (hwpos x).le)]
        apply ENNReal.ofReal_le_ofReal
        have hxy : decayWeight (x + y) * decayWeight x ≤ decayWeight y := by
          simpa only [add_sub_cancel_left] using hsub (x + y) x
        calc
          _ = stdKernel x * (decayWeight (x + y) * decayWeight x) *
              f (x + y) ^ 2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hxy (stdKernel_nonneg x)) (sq_nonneg _)
      _ = ∫⁻ p, F p ∂(volume.prod volume) :=
        (lintegral_prod F hFm).symm
      _ = averagedEnergy f :=
        lintegral_prod_symm F hFm

end ShellRigidity
