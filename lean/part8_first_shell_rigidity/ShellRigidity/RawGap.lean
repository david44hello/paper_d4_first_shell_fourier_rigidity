-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.ProjectionSetup

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FirstShell.UnitGapBasics FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem raw_gap {P : Measure CountingMeasure} {η : Measure E4}
    {S K : Set E4} {g : ℕ → Test}
    (hp : StationaryUnitGapLaw P) (hη : IsDiffraction P η)
    (hf : fast η S K g) (m n : ℕ) :
    (∫ X, (filtered (g n) X 0 - filtered (g m) X 0) ^ 2 ∂P) ≤
      2 * ((1 / 4 : ℝ) ^ n + (1 / 4 : ℝ) ^ m) := by
  rw [(filter_distance hp hη (hf.2.1 n).2 (hf.2.1 m).2).2]
  let χ : E4 → ℂ := S.indicator (fun _ => (1 : ℂ))
  let e (k : ℕ) (ξ : E4) : ℝ := ‖g k ξ - χ ξ‖ ^ 2
  have hi (k : ℕ) : Integrable (e k) η := hf.2.2.1 k
  have hsq (a b z : ℂ) :
      ‖a - b‖ ^ 2 ≤ 2 * (‖a - z‖ ^ 2 + ‖b - z‖ ^ 2) := by
    have htri : ‖a - b‖ ≤ ‖a - z‖ + ‖b - z‖ := by
      simpa only [sub_sub_sub_cancel_right] using norm_sub_le (a - z) (b - z)
    refine (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans ?_
    nlinarith only [sq_nonneg (‖a - z‖ - ‖b - z‖)]
  have hdom (ξ : E4) :
      ‖g n ξ - g m ξ‖ ^ 2 ≤ 2 * (e n ξ + e m ξ) :=
    hsq (g n ξ) (g m ξ) (χ ξ)
  have hmajor : Integrable (fun ξ => 2 * (e n ξ + e m ξ)) η :=
    ((hi n).add (hi m)).const_mul 2
  have hcont : Continuous (fun ξ => ‖g n ξ - g m ξ‖ ^ 2) :=
    ((g n).continuous.sub (g m).continuous).norm.pow 2
  have hdiff : Integrable (fun ξ => ‖g n ξ - g m ξ‖ ^ 2) η := by
    refine hmajor.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hdom ξ
  calc
    _ ≤ ∫ ξ, 2 * (e n ξ + e m ξ) ∂η := integral_mono hdiff hmajor hdom
    _ = 2 * ((∫ ξ, e n ξ ∂η) + (∫ ξ, e m ξ ∂η)) := by
      rw [integral_const_mul, integral_add (hi n) (hi m)]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (hf.2.2.2 n) (hf.2.2.2 m)) (by norm_num)

theorem fast_tendsto {η : Measure E4} {S K : Set E4} {g : ℕ → Test}
    (hf : fast η S K g) :
    Tendsto (fun n => ∫ ξ, ‖g n ξ - S.indicator (fun _ => (1 : ℂ)) ξ‖ ^ 2 ∂η)
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => (1 / 4 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact squeeze_zero (fun n => integral_nonneg fun ξ => sq_nonneg _) hf.2.2.2 hlim

end ShellRigidity
