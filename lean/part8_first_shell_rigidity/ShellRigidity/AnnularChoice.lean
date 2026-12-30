-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Weak

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap
open scoped InnerProductSpace

set_option autoImplicit false

theorem annular_exists : ∃ χ : Test, annular χ := by
  let b : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let q : E4 → ℝ := fun u => ‖u‖ ^ 2
  let f : E4 → ℝ := fun u => b (q u)
  have hq : ContDiff ℝ (⊤ : ℕ∞) q :=
    (Function.hasTemperateGrowth_norm_sq E4).1
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := b.contDiff.comp hq
  have hsmall (u : E4) (hu : f u ≠ 0) : |‖u‖ ^ 2 - 1| ≤ 1 / 2 := by
    have hm : ‖u‖ ^ 2 ∈ tsupport b := subset_tsupport b hu
    rw [b.tsupport_eq, Metric.mem_closedBall, Real.dist_eq] at hm
    exact hm
  have hcs : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : E4) 2) ?_
    intro u hu
    have hub := (abs_le.mp (hsmall u hu)).2
    rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith only [hub, sq_nonneg (‖u‖ - 2)]
  have hcsC := hcs.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  let χ : Test := hcsC.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hf)
  refine ⟨χ, hcsC, ?_, ?_⟩
  · intro u hu
    change (f u : ℂ) = 0
    have hz : f u = 0 := by
      by_contra hne
      have hlb := (abs_le.mp (hsmall u hne)).1
      nlinarith only [hlb, pow_le_pow_left₀ (norm_nonneg u) hu 2]
    rw [hz, Complex.ofReal_zero]
  · have hnear : q ⁻¹' Metric.ball (1 : ℝ) b.rIn ∈
        𝓝ˢ (Metric.sphere (0 : E4) 1) := by
      refine mem_nhdsSet_iff_forall.mpr ?_
      intro u hu
      apply (Metric.isOpen_ball.preimage hq.continuous).mem_nhds
      rw [Metric.mem_sphere, dist_zero_right] at hu
      change ‖u‖ ^ 2 ∈ Metric.ball (1 : ℝ) b.rIn
      rw [hu, one_pow]
      exact Metric.mem_ball_self b.rIn_pos
    filter_upwards [hnear] with u hu
    change q u ∈ Metric.ball (1 : ℝ) b.rIn at hu
    change (b (q u) : ℂ) = 1
    rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall hu),
      Complex.ofReal_one]

private theorem contDiff_phase_left (x : E4) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u : E4 => phase u x) := by
  have heq : (fun u : E4 => phase u x) =
      fun u : E4 =>
        Complex.exp (((2 * Real.pi * ⟪x,u⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
    funext u
    rw [phase, real_inner_comm]
  rw [heq]
  exact Complex.contDiff_exp.comp
    ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (innerSL ℝ x).contDiff)).mul contDiff_const)

theorem lifted_smooth {χ : Test} (hχ : annular χ) (x : E4) :
    ContDiff ℝ (⊤ : ℕ∞) (lifted χ x) ∧ HasCompactSupport (lifted χ x) := by
  constructor
  · rw [contDiff_iff_contDiffAt]
    intro u
    by_cases hu : u = 0
    · subst u
      have hz : lifted χ x =ᶠ[𝓝 (0 : E4)] (fun _ : E4 => (0 : ℂ)) := by
        filter_upwards [Metric.ball_mem_nhds (0 : E4)
          (by norm_num : (0 : ℝ) < 1 / 2)] with v hv
        rw [Metric.mem_ball, dist_zero_right] at hv
        simp only [lifted, hχ.2.1 v hv.le, zero_mul]
      have hzero : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun _ : E4 => (0 : ℂ)) (0 : E4) := contDiffAt_const
      exact hzero.congr_of_eventuallyEq hz
    · have hr : ContDiffAt ℝ (⊤ : ℕ∞) radialUnit u := by
        unfold radialUnit
        exact ((contDiffAt_norm ℝ hu).inv (norm_ne_zero_iff.mpr hu)).smul contDiffAt_id
      have hp : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun v : E4 => phase (radialUnit v) x) u :=
        (contDiff_phase_left x).contDiffAt.comp u hr
      exact χ.smooth'.contDiffAt.mul hp
  · unfold lifted
    exact hχ.1.mul_right

theorem translated_smooth {g : Test} (hg : HasCompactSupport g) (x : E4) :
    ContDiff ℝ (⊤ : ℕ∞) (translated g x) ∧ HasCompactSupport (translated g x) := by
  unfold translated
  exact ⟨g.smooth'.mul (contDiff_phase_left x), hg.mul_right⟩

end ShellRigidity
