-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Weak
public import ShellRigidity.TestPairing
public import ShellRigidity.AnnularChoice

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap
open scoped InnerProductSpace

set_option autoImplicit false

theorem trunc_limit {χ : Test} (hχ : annular χ) (hb : annularBound χ)
    {f : Field} (ht : temperate f) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ n x,
      ‖spectralTail n f (lifted χ x)‖ ≤ C * (1 + ‖x‖) ^ 6) ∧
    ∀ x, Tendsto (fun n => spectralTail n f (lifted χ x))
      atTop (𝓝 (spectralIntegral f (lifted χ x))) := by
  obtain ⟨A, hA₀, hA⟩ := hb
  let w (y : E4) : ℝ := |f y| * decayWeight y
  have hw : Integrable w volume := weighted_l1 ht
  have hw₀ (y : E4) : 0 ≤ w y := by
    dsimp only [w, decayWeight]
    positivity
  let B (n : ℕ) : Set E4 := Metric.closedBall (0 : E4) (n : ℝ)
  have hB (n : ℕ) : MeasurableSet (B n) :=
    Metric.isClosed_closedBall.measurableSet
  let F (x y : E4) : ℂ := (f y : ℂ) * (𝓕 (lifted χ x)) y
  have htail (n : ℕ) (x : E4) :
      spectralTail n f (lifted χ x) =
        ∫ y : E4, (B n).indicator (F x) y ∂volume := by
    change (∫ y in B n, F x y ∂volume) = _
    rw [integral_indicator (hB n)]
  have hdom (n : ℕ) (x y : E4) :
      ‖(B n).indicator (F x) y‖ ≤ A * (1 + ‖x‖) ^ 6 * w y := by
    by_cases hy : y ∈ B n
    · rw [Set.indicator_of_mem hy]
      dsimp only [F, w]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        mul_left_comm (A * (1 + ‖x‖) ^ 6) |f y| (decayWeight y)]
      exact mul_le_mul_of_nonneg_left (hA x y) (abs_nonneg _)
    · rw [Set.indicator_of_notMem hy, norm_zero]
      exact mul_nonneg (by positivity) (hw₀ y)
  constructor
  · refine ⟨A * (∫ y : E4, w y ∂volume),
      mul_nonneg hA₀ (integral_nonneg hw₀), ?_⟩
    intro n x
    rw [htail n x]
    calc
      _ ≤ ∫ y : E4, A * (1 + ‖x‖) ^ 6 * w y ∂volume :=
        norm_integral_le_of_norm_le
          (hw.const_mul (A * (1 + ‖x‖) ^ 6))
          (Eventually.of_forall (hdom n x))
      _ = _ := by rw [integral_const_mul, mul_right_comm]
  · intro x
    obtain ⟨hd, hs⟩ := lifted_smooth hχ x
    let g : Test := hs.toSchwartzMap hd
    have hF : Integrable (F x) volume := by
      have hi := integrable_test ht (𝓕 g)
      rw [SchwartzMap.fourier_coe] at hi
      exact hi
    simp_rw [htail]
    change Tendsto (fun n => ∫ y : E4, (B n).indicator (F x) y ∂volume)
      atTop (𝓝 (∫ y : E4, F x y ∂volume))
    refine tendsto_integral_of_dominated_convergence
      (fun y : E4 => A * (1 + ‖x‖) ^ 6 * w y)
      (fun n => hF.aestronglyMeasurable.indicator (hB n))
      (hw.const_mul (A * (1 + ‖x‖) ^ 6))
      (fun n => Eventually.of_forall (hdom n x)) ?_
    refine Eventually.of_forall fun y => ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop ‖y‖)] with n hn
    have hy : y ∈ B n := by
      change y ∈ Metric.closedBall (0 : E4) (n : ℝ)
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hn
    rw [Set.indicator_of_mem hy]

end ShellRigidity
