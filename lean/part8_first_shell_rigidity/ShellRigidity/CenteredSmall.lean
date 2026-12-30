-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Filters
public import ShellRigidity.Isometry
public import ShellRigidity.ProbeConstant
public import ShellRigidity.Normalize

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FirstShell.UnitGapBasics FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem centered_small {J : Measure Sample} [IsProbabilityMeasure J]
    {B : ℕ → 𝓢(E4, ℂ)} {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ᵐ ω ∂J, |ω.2 0| ≤ C)
    (hi : ∀ n, Integrable (fun ω : Sample => (filtered (B n) ω.1 0 - 24) ^ 2) J)
    (hl : Tendsto (fun n => ∫ ω, (filtered (B n) ω.1 0 - 24) ^ 2 ∂J)
      atTop (𝓝 0)) :
    Tendsto (fun n => centered (B n) J) atTop (𝓝 0) := by
  let Z (n : ℕ) (ω : Sample) : ℝ := filtered (B n) ω.1 0 - 24
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have hpoint (z y : ℝ) (hy : |y| ≤ C) :
      ‖ε * (z * y ^ 2)‖ ≤ C ^ 4 * z ^ 2 + (ε / 2) ^ 2 := by
    have hy2 : |y| ^ 2 ≤ C ^ 2 := by
      rw [sq, sq]
      exact mul_le_mul hy hy (abs_nonneg y) hc
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hε, abs_mul, abs_pow, ← sq_abs z]
    calc
      ε * (|z| * |y| ^ 2) ≤ ε * (|z| * C ^ 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hy2 (abs_nonneg z)) hε.le
      _ ≤ C ^ 4 * |z| ^ 2 + (ε / 2) ^ 2 := by
        nlinarith only [sq_nonneg (|z| * C ^ 2 - ε / 2)]
  have hlim : Tendsto
      (fun n => C ^ 4 * (∫ ω, Z n ω ^ 2 ∂J) + (ε / 2) ^ 2)
      atTop (𝓝 (C ^ 4 * 0 + (ε / 2) ^ 2)) :=
    (hl.const_mul (C ^ 4)).add tendsto_const_nhds
  have hlt : C ^ 4 * 0 + (ε / 2) ^ 2 < ε * ε := by
    rw [mul_zero, zero_add]
    nlinarith only [mul_pos hε hε]
  filter_upwards [hlim.eventually (gt_mem_nhds hlt)] with n hn
  have hiZ : Integrable (fun ω => C ^ 4 * Z n ω ^ 2) J :=
    (hi n).const_mul (C ^ 4)
  have hiε : Integrable (fun _ : Sample => (ε / 2) ^ 2) J :=
    integrable_const _
  rw [dist_zero_right]
  refine lt_of_not_ge fun h => (not_le_of_gt hn) ?_
  calc
    ε * ε ≤ ε * ‖centered (B n) J‖ :=
      mul_le_mul_of_nonneg_left h hε.le
    _ = ‖∫ ω : Sample, ε * (Z n ω * ω.2 0 ^ 2) ∂J‖ := by
      rw [centered, integral_const_mul, norm_mul, Real.norm_of_nonneg hε.le]
    _ ≤ ∫ ω : Sample, (C ^ 4 * Z n ω ^ 2 + (ε / 2) ^ 2) ∂J := by
      apply norm_integral_le_of_norm_le
      · exact hiZ.add hiε
      · exact hb.mono fun ω hω => hpoint (Z n ω) (ω.2 0) hω
    _ = C ^ 4 * (∫ ω, Z n ω ^ 2 ∂J) + (ε / 2) ^ 2 := by
      rw [integral_add hiZ hiε, integral_const_mul, integral_const]
      simp

end ShellRigidity
