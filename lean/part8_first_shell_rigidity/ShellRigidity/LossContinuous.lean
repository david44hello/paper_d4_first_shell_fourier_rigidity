-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Levels
public import ShellRigidity.WeightMass
public import ShellRigidity.RegEquicont

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem loss_continuous (hi : InteriorKernel) (B : 𝓢(E4, ℂ)) (m : ℕ) :
    Continuous (fun z : ↥(level m) × E4 =>
      localSignal B (fun y => y ^ 2) ((CountingMeasure.d4, z.1.val), z.2)) := by
  let g : 𝓢(E4, ℂ) := 𝓕⁻ B
  let F : ↥(level m) × E4 → E4 → ℝ :=
    fun z x => (g x).re * z.1.val (z.2 + x) ^ 2
  have htranslate :
      (fun z : ↥(level m) × E4 =>
        localSignal B (fun y => y ^ 2) ((CountingMeasure.d4, z.1.val), z.2)) =
      (fun z : ↥(level m) × E4 => ∫ x : E4, F z x ∂volume) := by
    funext z
    let H (y : E4) : ℝ := (g (y - z.2)).re * z.1.val y ^ 2
    have ht : (∫ x : E4, H (z.2 + x) ∂volume) = ∫ y, H y ∂volume :=
      MeasureTheory.integral_add_left_eq_self H z.2
    change (∫ y, H y ∂volume) = ∫ x, F z x ∂volume
    rw [← ht]
    simp only [H, F, add_sub_cancel_left]
  have hkernel :
      Integrable (fun x : E4 => ‖g x‖ * (1 + ‖x‖) ^ 12) volume := by
    obtain ⟨A, hA⟩ := g.decay' 0 0
    obtain ⟨D, hD⟩ := g.decay' 18 0
    have hdecay (x : E4) :
        (1 + ‖x‖) ^ 18 * ‖g x‖ ≤ 2 ^ 18 * max A D := by
      have hle : 1 + ‖x‖ ≤ 2 * max 1 ‖x‖ := by
        linarith only [le_max_left (1 : ℝ) ‖x‖, le_max_right (1 : ℝ) ‖x‖]
      have hmax : (max 1 ‖x‖) ^ 18 * ‖g x‖ ≤ max A D := by
        rcases le_total 1 ‖x‖ with h | h
        · rw [max_eq_right h]
          have hd := hD x
          simp only [norm_iteratedFDeriv_zero] at hd
          exact hd.trans (le_max_right _ _)
        · rw [max_eq_left h, one_pow, one_mul]
          have hd := hA x
          simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hd
          exact hd.trans (le_max_left _ _)
      calc
        _ ≤ (2 * max 1 ‖x‖) ^ 18 * ‖g x‖ :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) hle 18) (norm_nonneg _)
        _ ≤ 2 ^ 18 * max A D := by
          rw [mul_pow, mul_assoc]
          exact mul_le_mul_of_nonneg_left hmax (by positivity)
    have hc : Continuous (fun x : E4 => ‖g x‖ * (1 + ‖x‖) ^ 12) :=
      g.continuous.norm.mul ((continuous_const.add continuous_id.norm).pow 12)
    refine (weight_integrable.const_mul ((2 : ℝ) ^ 18 * max A D)).mono'
      hc.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    change ‖‖g x‖ * (1 + ‖x‖) ^ 12‖ ≤ 2 ^ 18 * max A D * decayWeight x
    rw [Real.norm_of_nonneg (by positivity), decayWeight, zpow_neg,
      show (1 + ‖x‖) ^ (6 : ℤ) = (1 + ‖x‖) ^ (6 : ℕ) from rfl,
      ← div_eq_mul_inv, le_div_iff₀ (by positivity),
      mul_assoc, ← pow_add, mul_comm]
    exact hdecay x
  obtain ⟨C, hC, hbound⟩ := level_bound hi m
  rw [htranslate]
  refine continuous_iff_continuousAt.mpr fun p => ?_
  let R : ℝ := ‖p.2‖ + 1
  let K : ℝ := C * (1 + R) ^ 6
  have hnorm : Continuous (fun z : ↥(level m) × E4 => ‖z.2‖) :=
    continuous_snd.norm
  have hR : ‖p.2‖ < R := lt_add_of_pos_right _ zero_lt_one
  have hnear : ∀ᶠ z in 𝓝 p, ‖z.2‖ < R :=
    (hnorm.tendsto p).eventually (Iio_mem_nhds hR)
  change Tendsto (fun z => ∫ x : E4, F z x ∂volume) (𝓝 p)
    (𝓝 (∫ x : E4, F p x ∂volume))
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x : E4 => ‖g x‖ * (1 + ‖x‖) ^ 12 * K ^ 2)
    (F := F) (f := F p) (l := 𝓝 p) (μ := volume)
    ?_ ?_ (hkernel.mul_const (K ^ 2)) ?_
  · refine Eventually.of_forall fun z => ?_
    have hf : Continuous (fun x : E4 => z.1.val (z.2 + x) ^ 2) := by
      fun_prop
    exact ((Complex.continuous_re.comp g.continuous).mul hf).aestronglyMeasurable
  · filter_upwards [hnear] with z hz
    refine Eventually.of_forall fun x => ?_
    have hsum : 1 + ‖z.2 + x‖ ≤ (1 + R) * (1 + ‖x‖) := by
      calc
        _ ≤ (1 + ‖z.2‖) * (1 + ‖x‖) := by
          nlinarith only [norm_add_le z.2 x,
            mul_nonneg (norm_nonneg z.2) (norm_nonneg x)]
        _ ≤ (1 + R) * (1 + ‖x‖) :=
          mul_le_mul_of_nonneg_right (add_le_add le_rfl hz.le) (by positivity)
    have hf : |z.1.val (z.2 + x)| ≤ K * (1 + ‖x‖) ^ 6 := by
      calc
        _ ≤ C * (1 + ‖z.2 + x‖) ^ 6 :=
          hbound z.1.val z.1.property (z.2 + x)
        _ ≤ C * ((1 + R) * (1 + ‖x‖)) ^ 6 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hsum 6) hC
        _ = K * (1 + ‖x‖) ^ 6 := by
          dsimp only [K]
          rw [mul_pow, ← mul_assoc]
    have hsq : z.1.val (z.2 + x) ^ 2 ≤ (K * (1 + ‖x‖) ^ 6) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hf 2
    change ‖(g x).re * z.1.val (z.2 + x) ^ 2‖ ≤
      ‖g x‖ * (1 + ‖x‖) ^ 12 * K ^ 2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (z.1.val (z.2 + x)))]
    calc
      _ ≤ ‖g x‖ * (K * (1 + ‖x‖) ^ 6) ^ 2 :=
        mul_le_mul (Complex.abs_re_le_norm _) hsq (sq_nonneg _) (norm_nonneg _)
      _ = ‖g x‖ * (1 + ‖x‖) ^ 12 * K ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm (K ^ 2), ← mul_assoc]
  · refine Eventually.of_forall fun x => ?_
    have heval : Continuous (fun q : Field × E4 => q.1 q.2 ^ 2) := by
      fun_prop
    have hp : Continuous (fun z : ↥(level m) × E4 => (z.1.val, z.2 + x)) := by
      fun_prop
    exact ((heval.comp hp).tendsto p).const_mul (g x).re

end ShellRigidity

end

end
