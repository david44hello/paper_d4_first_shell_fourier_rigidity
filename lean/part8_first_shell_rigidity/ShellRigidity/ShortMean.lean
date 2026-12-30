-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.SignSetup

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap
open scoped InnerProductSpace
open FourierTransform FirstShell.UnitGapBasics

set_option autoImplicit false

theorem short_mean {X : CountingMeasure} (hx : X.UnitGap) {v : E4}
    (hn : v ≠ 0) (hv : ‖v‖ < 1) :
    ∀ᶠ T : ℝ in atTop, HasSum (fun p => (weight X T p : ℂ) * phase v p) 0 := by
  let δ : ℝ := min ‖v‖ (1 - ‖v‖)
  have hδ : 0 < δ := lt_min (norm_pos_iff.mpr hn) (sub_pos.mpr hv)
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_gt_atTop (2 * stdBump.rOut / δ)] with T hT hlarge
  let r : ℝ := 2 * stdBump.rOut / T
  have hr : r < δ := by
    apply (div_lt_iff₀ hT).mpr
    rw [mul_comm δ T]
    exact (div_lt_iff₀ hδ).mp hlarge
  have hr₀ : r < ‖v‖ := hr.trans_le (min_le_left _ _)
  have hr₁ : r < 1 - ‖v‖ := hr.trans_le (min_le_right _ _)
  let f : 𝓢(E4, ℂ) := bumpConvScaled stdBump hT 0
  let g₀ : E4 → ℂ := fun ξ => f (ξ + v)
  have hsupp : Function.support g₀ ⊆ Metric.closedBall (-v) r := by
    intro ξ hξ
    have hm := bumpConvScaled_tsupport_subset stdBump hT 0
      (subset_tsupport (f : E4 → ℂ)
        (show ξ + v ∈ Function.support (f : E4 → ℂ) from hξ))
    rw [Metric.mem_closedBall, dist_zero_right] at hm
    rw [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add]
    exact hm
  have hcs : HasCompactSupport g₀ :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (-v) r) hsupp
  have hadd : ContDiff ℝ (⊤ : ℕ∞) (fun ξ : E4 => ξ + v) :=
    contDiff_id.add contDiff_const
  have hcd : ContDiff ℝ (⊤ : ℕ∞) g₀ := f.smooth'.comp hadd
  let g : 𝓢(E4, ℂ) := hcs.toSchwartzMap hcd
  have hclosed : tsupport (g : E4 → ℂ) ⊆ Metric.closedBall (-v) r :=
    closure_minimal hsupp Metric.isClosed_closedBall
  have hball : tsupport (g : E4 → ℂ) ⊆ Metric.ball (0 : E4) 1 := by
    intro ξ hξ
    have hm := hclosed hξ
    rw [Metric.mem_closedBall] at hm
    rw [Metric.mem_ball]
    refine (dist_triangle ξ (-v) 0).trans_lt ?_
    rw [dist_zero_right, norm_neg]
    linarith only [hm, hr₁]
  have hg0 : g 0 = 0 := by
    by_contra hne
    have hm := hsupp (show (0 : E4) ∈ Function.support g₀ from hne)
    rw [Metric.mem_closedBall, dist_zero_left, norm_neg] at hm
    exact (not_le_of_gt hr₀) hm
  have hF (p : E4) : (𝓕 g) p = phase v p * (𝓕 f) p := by
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
    change (∫ ξ : E4, Real.fourierChar (-⟪ξ, p⟫_ℝ) • f (ξ + v)) =
      phase v p * (∫ ξ : E4, Real.fourierChar (-⟪ξ, p⟫_ℝ) • f ξ)
    rw [← integral_const_mul]
    refine Eq.trans ?_ (MeasureTheory.integral_add_right_eq_self (μ := volume)
      (fun ξ : E4 => phase v p * (Real.fourierChar (-⟪ξ, p⟫_ℝ) • f ξ)) v)
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    have harg : -⟪ξ, p⟫_ℝ = ⟪v, p⟫_ℝ + -⟪ξ + v, p⟫_ℝ := by
      rw [inner_add_left]
      ring
    have hphase : (Real.fourierChar ⟪v, p⟫_ℝ : ℂ) = phase v p := by
      unfold phase
      rw [Real.fourierChar_apply]
    simp only [harg, Real.fourierChar.map_add_eq_mul, Circle.smul_def,
      Circle.coe_mul, smul_eq_mul, hphase, mul_assoc]
  have hsum := (hx g hcs hball).mul_left
    ((2 * (bumpConv stdBump 0)⁻¹ : ℝ) : ℂ)
  rw [hg0, mul_zero, mul_zero] at hsum
  refine hsum.congr_fun fun p => ?_
  rw [hF]
  simp only [f, fourier_bumpConvScaled, sub_zero, weight, stdKernel]
  push_cast
  ring

end ShellRigidity
