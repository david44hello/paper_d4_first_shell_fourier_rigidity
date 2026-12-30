-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Weak
public import ShellRigidity.ApproxDefs

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap
open scoped InnerProductSpace

set_option autoImplicit false

private theorem radialUnit_smooth_at {u : E4} (hu : u ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) radialUnit u := by
  unfold radialUnit
  exact ((contDiffAt_norm ℝ hu).inv (norm_ne_zero_iff.mpr hu)).smul contDiffAt_id

private theorem smooth_away_mul {g : Test} (hg : supportedAway g)
    (a : E4 → ℂ)
    (ha : ∀ u : E4, u ≠ 0 → ContDiffAt ℝ (⊤ : ℕ∞) a u) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u => g u * a u) ∧
      HasCompactSupport (fun u => g u * a u) := by
  refine ⟨contDiff_iff_contDiffAt.mpr ?_, hg.1.mul_right⟩
  intro u
  by_cases hu : u = 0
  · subst u
    have hz : (fun v : E4 => g v * a v) =ᶠ[𝓝 (0 : E4)]
        (fun _ : E4 => (0 : ℂ)) := by
      filter_upwards [Metric.ball_mem_nhds (0 : E4)
        (by norm_num : (0 : ℝ) < 1 / 2)] with v hv
      rw [Metric.mem_ball, dist_zero_right] at hv
      simp only [hg.2 v hv.le, zero_mul]
    have hzero : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun _ : E4 => (0 : ℂ)) (0 : E4) := contDiffAt_const
    exact hzero.congr_of_eventuallyEq hz
  · exact g.smooth'.contDiffAt.mul (ha u hu)

theorem away_lift {g : Test} (hg : supportedAway g) (x : E4) :
    ContDiff ℝ (⊤ : ℕ∞) (lifted g x) ∧ HasCompactSupport (lifted g x) := by
  have hp : ContDiff ℝ (⊤ : ℕ∞) (fun v : E4 => phase v x) := by
    have heq : (fun v : E4 => phase v x) =
        fun v : E4 =>
          Complex.exp (((2 * Real.pi * ⟪x,v⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
      funext v
      rw [phase, real_inner_comm]
    rw [heq]
    exact Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul (innerSL ℝ x).contDiff)).mul contDiff_const)
  unfold lifted
  refine smooth_away_mul hg (fun v => phase (radialUnit v) x) ?_
  intro u hu
  exact hp.contDiffAt.comp u (radialUnit_smooth_at hu)

theorem slope_smooth {g : Test} (hg : supportedAway g) (i j : Fin 4) :
    ∃ b : Test, supportedAway b ∧ ∀ u, b u = slopeTest g i j u := by
  let p : E4 →L[ℝ] ℝ := EuclideanSpace.proj j
  have ha (u : E4) (hu : u ≠ 0) :
      ContDiffAt ℝ (⊤ : ℕ∞) (fun v => (radialSlope i j v : ℂ)) u := by
    have hd : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ radialUnit) u :=
      (radialUnit_smooth_at hu).fderiv_right (by simp)
    have hv : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun v : E4 => fderiv ℝ radialUnit v (axis i)) u :=
      hd.clm_apply contDiffAt_const
    exact (Complex.ofRealCLM.contDiff.comp p.contDiff).contDiffAt.comp u hv
  obtain ⟨hs, hc⟩ :=
    smooth_away_mul hg (fun v => (radialSlope i j v : ℂ)) ha
  refine ⟨hc.toSchwartzMap hs, ⟨hc, ?_⟩, fun _ => rfl⟩
  intro u hu
  change g u * (radialSlope i j u : ℂ) = 0
  rw [hg.2 u hu, zero_mul]

end ShellRigidity
