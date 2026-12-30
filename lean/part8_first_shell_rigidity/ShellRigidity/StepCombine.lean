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

theorem combine_coordinates
    (hd : ∀ (i : Fin 4) (k : ℕ), coordinateDecay i k)
    {χ : Test} (hχ : annular χ) : annularBound χ := by
  have haway : supportedAway χ := ⟨hχ.1, hχ.2.1⟩
  obtain ⟨A, hA, h0⟩ := hd 0 0 χ haway
  choose C _hC h6 using fun i : Fin 4 => hd i 6 χ haway
  obtain ⟨j, _, hj⟩ :=
    Finset.univ.exists_max_image C Finset.univ_nonempty
  let M : ℝ := max A (C j)
  have hAM : A ≤ M := le_max_left _ _
  have hM : 0 ≤ M := hA.trans hAM
  have hCM (i : Fin 4) : C i ≤ M :=
    (hj i (Finset.mem_univ i)).trans (le_max_right _ _)
  refine ⟨4 ^ 6 * M, mul_nonneg (by norm_num) hM, ?_⟩
  intro x y
  have hscale : ∃ t : ℝ, 1 + ‖y‖ ≤ 4 * t ∧
      t ^ 6 * ‖(𝓕 (lifted χ x)) y‖ ≤ M * (1 + ‖x‖) ^ 6 := by
    by_cases hy : ‖y‖ ≤ 1
    · refine ⟨1, by linarith only [hy], ?_⟩
      rw [one_pow, one_mul]
      have hb : ‖(𝓕 (lifted χ x)) y‖ ≤ A := by
        simpa only [pow_zero, one_mul, mul_one] using h0 x y
      exact (hb.trans hAM).trans
        (le_mul_of_one_le_right hM
          (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg x))))
    · obtain ⟨i, _, hi⟩ :=
        Finset.univ.exists_max_image (fun k : Fin 4 => |y k|)
          Finset.univ_nonempty
      have hsq : ‖y‖ ^ 2 ≤ (2 * |y i|) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc
          (∑ k : Fin 4, ‖y k‖ ^ 2) ≤ ∑ _k : Fin 4, |y i| ^ 2 := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hi k (Finset.mem_univ k)) 2
          _ = (2 * |y i|) ^ 2 := by
            rw [Fin.sum_univ_four]
            ring
      have hlarge : ‖y‖ ≤ 2 * |y i| := by
        by_contra! h
        have hp : 0 < ‖y‖ + 2 * |y i| := by
          linarith only [h, abs_nonneg (y i)]
        linarith only [hsq, mul_pos (sub_pos.mpr h) hp]
      refine ⟨|y i|, by linarith only [lt_of_not_ge hy, hlarge], ?_⟩
      exact (h6 i x y).trans
        (mul_le_mul_of_nonneg_right (hCM i) (by positivity))
  obtain ⟨t, ht, hb⟩ := hscale
  rw [decayWeight, zpow_neg,
    show (1 + ‖y‖) ^ (6 : ℤ) = (1 + ‖y‖) ^ (6 : ℕ) from rfl,
    ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  calc
    _ ≤ (4 * t) ^ 6 * ‖(𝓕 (lifted χ x)) y‖ :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) ht 6) (norm_nonneg _)
    _ = 4 ^ 6 * (t ^ 6 * ‖(𝓕 (lifted χ x)) y‖) := by
      rw [mul_pow, mul_assoc]
    _ ≤ 4 ^ 6 * (M * (1 + ‖x‖) ^ 6) :=
      mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = 4 ^ 6 * M * (1 + ‖x‖) ^ 6 := (mul_assoc _ _ _).symm

end ShellRigidity

end

end
