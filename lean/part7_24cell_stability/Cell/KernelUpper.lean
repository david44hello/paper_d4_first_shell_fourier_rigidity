-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Basic
public import Cell.PhaseKernel

@[expose] public section
namespace Cell
namespace PhaseBump
open scoped FourierTransform

/-! # Upper decay of the dyadic Fourier weight

At scale `t = 2 ^ j`, Schwartz decay of order eleven gives a bound
proportional to `t / (t + ‖z‖) ^ 11`. Keeping two powers in the denominator
gives a telescoping estimate across all scales.
-/

private theorem dyadic_majorant {t r : ℝ} (ht : 1 ≤ t) (hr : 0 ≤ r) :
    t / (t + r) ^ 11 ≤ 2 / (1 + r) ^ 9 * ((t + r)⁻¹ - (2 * t + r)⁻¹) := by
  have ht' : 0 < t := zero_lt_one.trans_le ht
  calc
    _ = 2 * t / ((t + r) ^ 9 * (t + r) * (2 * (t + r))) := by field_simp
    _ ≤ 2 * t / ((1 + r) ^ 9 * (t + r) * (2 * t + r)) := by
      gcongr
      linarith
    _ = _ := by field_simp; ring

private theorem dualTerm_le_difference (b : PhaseBump) {A : ℝ} (hA : 0 < A)
    (h : ∀ x, (1 + ‖x‖) ^ 11 * ‖𝓕 b.test x‖ ≤ A) (z : X) (j : ℕ) :
    b.dualTerm j z ≤ A * (2 / (1 + ‖z‖) ^ 9) *
      (((2 : ℝ) ^ j + ‖z‖)⁻¹ - (2 ^ (j + 1) + ‖z‖)⁻¹) := by
  rw [dualTerm_eq, pow_succ' (2 : ℝ) j]
  let t := (2 : ℝ) ^ j
  have ht : 0 < t := by unfold t; positivity
  have hf : ‖𝓕 b.test (t⁻¹ • z)‖ ≤ A / (1 + t⁻¹ * ‖z‖) ^ 11 := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    simpa only [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)] using h (t⁻¹ • z)
  calc
    _ ≤ (t ^ 10)⁻¹ * (A / (1 + t⁻¹ * ‖z‖) ^ 11) :=
      mul_le_mul (mul_le_of_le_one_left (by positivity) (by norm_num : (63 / 64 : ℝ) ≤ 1)) hf
        (norm_nonneg _) (by positivity)
    _ = A * (t / (t + ‖z‖) ^ 11) := by
      rw [show 1 + t⁻¹ * ‖z‖ = (t + ‖z‖) / t by field_simp, div_pow]
      field_simp
    _ ≤ _ := by
      rw [mul_assoc A]
      exact mul_le_mul_of_nonneg_left
        (dyadic_majorant (t := t) (one_le_pow₀ (by norm_num)) (norm_nonneg z)) hA.le

/-- The Fourier weight of the dyadic kernel decays at least as fast as
`(1 + ‖z‖)⁻¹⁰`, with a constant depending only on the bump. -/
theorem weight_upper (b : PhaseBump) :
    ∃ C : ℝ, 0 < C ∧ ∀ z, b.weight z ≤ C * phaseWeight z := by
  let S := (Finset.Iic ((11, 0) : ℕ × ℕ)).sup
    (fun m => SchwartzMap.seminorm ℝ (E := X) (F := ℂ) m.1 m.2)
  let A := max 1 (2 ^ 11 * S (𝓕 b.test))
  have hA : 0 < A := one_pos.trans_le (le_max_left _ _)
  have h (x : X) : (1 + ‖x‖) ^ 11 * ‖𝓕 b.test x‖ ≤ A := by
    have hs := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (11, 0))
      (k := 11) (n := 0) le_rfl le_rfl (𝓕 b.test) x
    rw [norm_iteratedFDeriv_zero] at hs
    exact hs.trans (le_max_right _ _)
  refine ⟨2 * A, by positivity, fun z => ?_⟩
  let F (j : ℕ) := ((2 : ℝ) ^ j + ‖z‖)⁻¹
  let B := A * (2 / (1 + ‖z‖) ^ 9)
  refine le_of_tendsto (b.hasSum_weight z).tendsto_sum_nat
    (Filter.Eventually.of_forall fun n => ?_)
  calc
    _ ≤ ∑ j ∈ Finset.range n, B * (F j - F (j + 1)) :=
      Finset.sum_le_sum fun j _ => b.dualTerm_le_difference hA h z j
    _ = B * (F 0 - F n) := by rw [← Finset.mul_sum, Finset.sum_range_sub']
    _ ≤ B * F 0 := mul_le_mul_of_nonneg_left (sub_le_self _ (by unfold F; positivity))
      (by unfold B; positivity)
    _ = _ := by simp only [B, F, pow_zero, phaseWeight]; field_simp

end PhaseBump
end Cell
