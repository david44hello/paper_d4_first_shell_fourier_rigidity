-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import FirstShell.Defs
public import ShellRigidity.Waves

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap
open scoped InnerProductSpace

set_option autoImplicit false

theorem directional_probe (d : E4) :
    ∃ K : 𝓢(E4, ℂ), ∀ u : E4, ‖u‖ = 1 →
      ∫ x, K x * phase u (-x) ∂volume = (⟪u,d⟫_ℝ : ℂ) := by
  let θ : ContDiffBump (0 : E4) := ⟨1, 2, by norm_num, by norm_num⟩
  let F : E4 → ℝ := fun ξ => θ ξ * ⟪d,ξ⟫_ℝ
  have hFd : ContDiff ℝ (⊤ : ℕ∞) F :=
    θ.contDiff.mul (innerSL ℝ d).contDiff
  have hFc : HasCompactSupport F := θ.hasCompactSupport.mul_right
  have hcs := hFc.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  let B : 𝓢(E4, ℂ) :=
    hcs.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hFd)
  refine ⟨𝓕⁻ B, ?_⟩
  intro u hu
  have hθ : θ u = 1 := by
    apply θ.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hu.le
  calc
    (∫ x, (𝓕⁻ B) x * phase u (-x) ∂volume) = (𝓕 (𝓕⁻ B)) u := by
      rw [SchwartzMap.fourier_coe, Real.fourier_eq']
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have hp : -2 * Real.pi * ⟪x,u⟫_ℝ =
          2 * Real.pi * ⟪u,-x⟫_ℝ := by
        rw [inner_neg_right, real_inner_comm x u]
        ring
      simp only [smul_eq_mul, hp, phase]
      exact mul_comm _ _
    _ = B u := by rw [FourierTransform.fourier_fourierInv_eq]
    _ = (⟪u,d⟫_ℝ : ℂ) := by
      change ((θ u * ⟪d,u⟫_ℝ : ℝ) : ℂ) = (⟪u,d⟫_ℝ : ℂ)
      rw [hθ, one_mul, real_inner_comm d u]

theorem directional_integrable (K : 𝓢(E4, ℂ)) :
    Integrable (fun x => ‖K x‖ * (1 + ‖x‖)^6) volume := by
  let w : E4 → ℝ := fun x => (2 + ‖x‖ ^ 2) ^ 6
  have hw : Function.HasTemperateGrowth w :=
    ((Function.HasTemperateGrowth.const (2 : ℝ)).add
      (Function.hasTemperateGrowth_norm_sq E4)).pow 6
  have hwC : Function.HasTemperateGrowth (fun x : E4 => (w x : ℂ)) :=
    Complex.ofRealCLM.hasTemperateGrowth.comp hw
  let L : 𝓢(E4, ℂ) :=
    SchwartzMap.smulLeftCLM ℂ (fun x : E4 => (w x : ℂ)) K
  have hL (x : E4) : L x = (w x : ℂ) * K x := by
    simp only [L, SchwartzMap.smulLeftCLM_apply_apply hwC, smul_eq_mul]
  have hc : Continuous (fun x : E4 => ‖K x‖ * (1 + ‖x‖) ^ 6) := by
    have hK := K.continuous
    fun_prop
  refine L.integrable.norm.mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  change ‖‖K x‖ * (1 + ‖x‖) ^ 6‖ ≤ ‖L x‖
  have hw0 : 0 ≤ w x := by
    unfold w
    positivity
  have hx : 1 + ‖x‖ ≤ 2 + ‖x‖ ^ 2 := by
    nlinarith [sq_nonneg (‖x‖ - 1)]
  rw [Real.norm_of_nonneg (by positivity), hL, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hw0, mul_comm (w x)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hx 6) (norm_nonneg _)

end ShellRigidity
