-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import FirstShell.Defs
public import ShellRigidity.Filters

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FirstShell.UnitGapBasics FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem shrinking_extension {h : ℝ → ℝ} {B : 𝓢(E4, ℂ)} (hb : multiplier h B) :
    ∃ g : ℕ → 𝓢(E4, ℂ), (∀ n, multiplier h (g n)) ∧
      (∀ n ξ, ‖g n ξ‖ ≤ ‖B ξ‖) ∧
      (∀ n ξ, ‖ξ‖ ≤ 2 → g n ξ = B ξ) ∧
      (∀ ξ : E4, 2 < ‖ξ‖ → ∀ᶠ n in atTop, g n ξ = 0) := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let r : ℕ → ℝ := fun n => 2 + ε n
  let R : ℕ → ℝ := fun n => 2 + 2 * ε n
  have hε (n : ℕ) : 0 < ε n := by
    dsimp only [ε]
    positivity
  have hr (n : ℕ) : 2 < r n := lt_add_of_pos_right _ (hε n)
  have hrR (n : ℕ) : r n < R n := by
    dsimp only [r, R]
    linarith only [hε n]
  have hrpos (n : ℕ) : 0 < r n := lt_trans (by norm_num) (hr n)
  have hRpos (n : ℕ) : 0 < R n := lt_trans (hrpos n) (hrR n)
  let b : ℕ → ContDiffBump (0 : ℝ) := fun n =>
    ⟨r n, R n, hrpos n, hrR n⟩
  -- This smooth function of the squared norm fixes both cutoff radii.
  let q : ℕ → E4 → ℝ := fun n ξ =>
    (‖ξ‖ ^ 2 + r n * R n) / (r n + R n)
  have hq (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (q n) :=
    ((Function.hasTemperateGrowth_norm_sq E4).1.add contDiff_const).div_const _
  have hqnn (n : ℕ) (ξ : E4) : 0 ≤ q n ξ :=
    div_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (hrpos n).le (hRpos n).le))
      (add_pos (hrpos n) (hRpos n)).le
  let F : ℕ → E4 → ℂ := fun n ξ => (b n (q n ξ) : ℂ) * B ξ
  have hFd (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (F n) :=
    (Complex.ofRealCLM.contDiff.comp ((b n).contDiff.comp (hq n))).mul B.smooth'
  have hFc (n : ℕ) : HasCompactSupport (F n) := hb.1.mul_left
  let g : ℕ → 𝓢(E4, ℂ) := fun n => (hFc n).toSchwartzMap (hFd n)
  have hg (n : ℕ) (ξ : E4) :
      g n ξ = (b n (q n ξ) : ℂ) * B ξ := rfl
  have hone (n : ℕ) (ξ : E4) (hξ : ‖ξ‖ ≤ r n) : g n ξ = B ξ := by
    have hm : q n ξ ∈ Metric.closedBall (0 : ℝ) (b n).rIn := by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (hqnn n ξ)]
      change (‖ξ‖ ^ 2 + r n * R n) / (r n + R n) ≤ r n
      rw [div_le_iff₀ (add_pos (hrpos n) (hRpos n))]
      nlinarith only [pow_le_pow_left₀ (norm_nonneg ξ) hξ 2]
    rw [hg, (b n).one_of_mem_closedBall hm, Complex.ofReal_one, one_mul]
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨hFc n, ?_, ?_, ?_⟩
    · intro ξ
      simp only [hg, Complex.mul_im, Complex.ofReal_im, hb.2.1 ξ,
        mul_zero, zero_mul, add_zero]
    · intro ξ ζ hξζ
      have heq : q n ξ = q n ζ := by simp only [q, hξζ]
      rw [hg n ξ, hg n ζ, heq, hb.2.2.1 ξ ζ hξζ]
    · have hball : Metric.ball (0 : E4) (r n) ∈
          𝓝ˢ (Metric.closedBall (0 : E4) 2) := by
        refine mem_nhdsSet_iff_forall.mpr ?_
        intro ξ hξ
        exact Metric.isOpen_ball.mem_nhds
          (Metric.closedBall_subset_ball (hr n) hξ)
      filter_upwards [hball, hb.2.2.2] with ξ hξ heq
      rw [Metric.mem_ball, dist_zero_right] at hξ
      exact (hone n ξ hξ.le).trans heq
  · intro n ξ
    rw [hg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ((b n).nonneg' _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (b n).le_one
  · intro n ξ hξ
    exact hone n ξ (hξ.trans (hr n).le)
  · intro ξ hξ
    have hεlim : Tendsto ε atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have htwo : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2) :=
      tendsto_const_nhds
    have hRlim : Tendsto R atTop (𝓝 2) := by
      simpa only [R, mul_zero, add_zero] using htwo.add (htwo.mul hεlim)
    filter_upwards [hRlim.eventually (Iio_mem_nhds hξ)] with n hn
    have hlt : R n < ‖ξ‖ := hn
    have hz : b n (q n ξ) = 0 := by
      by_contra hne
      have hm : q n ξ ∈ tsupport (b n) := subset_tsupport (b n) hne
      rw [(b n).tsupport_eq, Metric.mem_closedBall, dist_zero_right,
        Real.norm_of_nonneg (hqnn n ξ)] at hm
      change (‖ξ‖ ^ 2 + r n * R n) / (r n + R n) ≤ R n at hm
      rw [div_le_iff₀ (add_pos (hrpos n) (hRpos n))] at hm
      nlinarith only [hm, mul_pos (sub_pos.mpr hlt)
        (add_pos_of_nonneg_of_pos (norm_nonneg ξ) (hRpos n))]
    rw [hg, hz, Complex.ofReal_zero, zero_mul]

end ShellRigidity
