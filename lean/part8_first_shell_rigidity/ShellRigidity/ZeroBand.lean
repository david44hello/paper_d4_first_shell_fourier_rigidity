-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.ProjectionSetup
public import ShellRigidity.Multiplication

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FirstShell.UnitGapBasics FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem zero_band_ms {P : Measure CountingMeasure} {η : Measure E4}
    {S K : Set E4} {g : ℕ → Test}
    (hp : StationaryUnitGapLaw P) (hη : IsDiffraction P η)
    (hs : selection S) (hf : fast η S K g) {B : Test} (hz : zeroBand B) :
    convergesMS P (fun n X => filtered (multiplyTest B (g n)) X 0)
      (fun _ => 0) := by
  have hiso (n : ℕ) := spectral_isometry P η (multiplyTest B (g n)) hp hη
    (multiply_probe hz.1 (hf.2.1 n).2)
  simp only [convergesMS, sub_zero]
  refine ⟨fun n => (hiso n).1, ?_⟩
  obtain ⟨C, hC⟩ := hz.1.1.exists_bound_of_continuous B.continuous
  let χ : E4 → ℂ := S.indicator (fun _ => (1 : ℂ))
  have hzero (ξ : E4) : B ξ * χ ξ = 0 := by
    by_cases hξ : ξ ∈ S
    · have hu : ‖ξ‖ = 1 := by
        simpa only [Metric.mem_sphere, dist_zero_right] using hs.2.1 hξ
      rw [hz.2 ξ hu, zero_mul]
    · simp only [χ, Set.indicator_of_notMem hξ, mul_zero]
  have hbound (n : ℕ) :
      (∫ X, filtered (multiplyTest B (g n)) X 0 ^ 2 ∂P) ≤
        C ^ 2 * (1 / 4 : ℝ) ^ n := by
    rw [(hiso n).2]
    have hdom (ξ : E4) :
        ‖multiplyTest B (g n) ξ‖ ^ 2 ≤ C ^ 2 * ‖g n ξ - χ ξ‖ ^ 2 := by
      have he : multiplyTest B (g n) ξ = B ξ * (g n ξ - χ ξ) := by
        rw [multiply_eval hz.1, mul_sub, hzero ξ, sub_zero]
      rw [he, norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hC ξ) 2) (sq_nonneg _)
    have hmajor : Integrable (fun ξ => C ^ 2 * ‖g n ξ - χ ξ‖ ^ 2) η :=
      (hf.2.2.1 n).const_mul (C ^ 2)
    have hcont : Continuous (fun ξ => ‖multiplyTest B (g n) ξ‖ ^ 2) :=
      (multiplyTest B (g n)).continuous.norm.pow 2
    have hi : Integrable (fun ξ => ‖multiplyTest B (g n) ξ‖ ^ 2) η := by
      refine hmajor.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hdom ξ
    calc
      _ ≤ ∫ ξ, C ^ 2 * ‖g n ξ - χ ξ‖ ^ 2 ∂η := integral_mono hi hmajor hdom
      _ = C ^ 2 * (∫ ξ, ‖g n ξ - χ ξ‖ ^ 2 ∂η) := by
        rw [integral_const_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hf.2.2.2 n) (sq_nonneg C)
  have hpow : Tendsto (fun n : ℕ => (1 / 4 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim : Tendsto (fun n : ℕ => C ^ 2 * (1 / 4 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hpow.const_mul (C ^ 2)
  exact squeeze_zero (fun n => integral_nonneg fun X => sq_nonneg _) hbound hlim

end ShellRigidity
