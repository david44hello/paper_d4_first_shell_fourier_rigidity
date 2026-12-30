-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section
noncomputable section
namespace ShellRigidity
open scoped Classical RealInnerProductSpace BigOperators
open Finset

theorem second_rectangle {a x : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1)
    (hx : 7/2 ≤ x) (hy : x < 4) :
    let D := x^2 + (a-8)*x + a^2 - 8*a + 20
    0 < D ∧ Real.sqrt x * D < 2 * (2-a)^2 := by
  intro D
  let y : ℝ := 4 - x
  have hy_def : y = 4 - x := rfl
  have hy_pos : 0 < y := by linarith
  have hy_le : y ≤ 1 / 2 := by linarith
  have hD_def : D = x^2 + (a-8)*x + a^2 - 8*a + 20 := rfl
  have hD : D = (2 - a) ^ 2 + y * (y - a) := by
    rw [hD_def, hy_def]
    ring
  have hD_pos : 0 < D := by
    have hD_decomp : D = (1 - a) ^ 2 + 2 * (1 - a) + (1 - a) * y + (1 - y) + y ^ 2 := by
      rw [hD]
      ring
    have h1 : 0 ≤ (1 - a) ^ 2 := sq_nonneg (1 - a)
    have h2 : 0 ≤ (1 - a) * y := mul_nonneg (by linarith) (le_of_lt hy_pos)
    have h3 : 0 ≤ y ^ 2 := sq_nonneg y
    linarith
  have h_rhs_nonneg : 0 ≤ 2 * (1 - y / 8) := by linarith
  have hx_le_sq : x ≤ (2 * (1 - y / 8)) ^ 2 := by
    have h_eq : (2 * (1 - y / 8)) ^ 2 - x = y ^ 2 / 16 := by
      rw [hy_def]
      ring
    have hy2 : 0 ≤ y ^ 2 / 16 := div_nonneg (sq_nonneg y) (by norm_num)
    linarith
  have hsqrt : Real.sqrt x ≤ 2 * (1 - y / 8) := by
    calc
      Real.sqrt x ≤ Real.sqrt ((2 * (1 - y / 8)) ^ 2) := Real.sqrt_le_sqrt hx_le_sq
      _ = 2 * (1 - y / 8) := Real.sqrt_sq h_rhs_nonneg
  have h_ineq1 : 4 * (y - a) ≤ y * (2 - a) ^ 2 := by
    have h_diff : y * (2 - a) ^ 2 - 4 * (y - a) = 4 * a * (1 - y) + a ^ 2 * y := by ring
    have ht1 : 0 ≤ 4 * a * (1 - y) := mul_nonneg (by linarith) (by linarith)
    have ht2 : 0 ≤ a ^ 2 * y := mul_nonneg (sq_nonneg a) (le_of_lt hy_pos)
    linarith
  have h_yya1 : y * (y - a) ≤ (y ^ 2 / 4) * (2 - a) ^ 2 := by
    calc
      y * (y - a) = (y / 4) * (4 * (y - a)) := by ring
      _ ≤ (y / 4) * (y * (2 - a) ^ 2) := mul_le_mul_of_nonneg_left h_ineq1 (by linarith)
      _ = (y ^ 2 / 4) * (2 - a) ^ 2 := by ring
  have h_y2_le : y ^ 2 / 4 ≤ y / 8 := by
    have h_diff : y / 8 - y ^ 2 / 4 = y * (1 / 2 - y) / 4 := by ring
    have h_nn : 0 ≤ y * (1 / 2 - y) / 4 :=
      div_nonneg (mul_nonneg (le_of_lt hy_pos) (by linarith)) (by norm_num)
    linarith
  have h_yya2 : (y ^ 2 / 4) * (2 - a) ^ 2 ≤ (y / 8) * (2 - a) ^ 2 :=
    mul_le_mul_of_nonneg_right h_y2_le (sq_nonneg (2 - a))
  have hD_le : D ≤ (2 - a) ^ 2 * (1 + y / 8) := by
    have h_eq : (2 - a) ^ 2 + (y / 8) * (2 - a) ^ 2 = (2 - a) ^ 2 * (1 + y / 8) := by ring
    linarith
  have h_prod_lt : (1 - y / 8) * (1 + y / 8) < 1 := by
    have h_eq : 1 - (1 - y / 8) * (1 + y / 8) = y ^ 2 / 64 := by ring
    have h_pos : 0 < y ^ 2 / 64 := div_pos (pow_pos hy_pos 2) (by norm_num)
    linarith
  have h2a_pos : 0 < 2 - a := by linarith
  have h_factor_pos : 0 < 2 * (2 - a) ^ 2 := mul_pos (by norm_num) (pow_pos h2a_pos 2)
  have h_main : Real.sqrt x * D < 2 * (2 - a) ^ 2 := by
    calc
      Real.sqrt x * D ≤ 2 * (1 - y / 8) * D :=
        mul_le_mul_of_nonneg_right hsqrt (le_of_lt hD_pos)
      _ ≤ 2 * (1 - y / 8) * ((2 - a) ^ 2 * (1 + y / 8)) :=
        mul_le_mul_of_nonneg_left hD_le h_rhs_nonneg
      _ = 2 * (2 - a) ^ 2 * ((1 - y / 8) * (1 + y / 8)) := by ring
      _ < 2 * (2 - a) ^ 2 * 1 := mul_lt_mul_of_pos_left h_prod_lt h_factor_pos
      _ = 2 * (2 - a) ^ 2 := by ring
  exact ⟨hD_pos, h_main⟩

end ShellRigidity
