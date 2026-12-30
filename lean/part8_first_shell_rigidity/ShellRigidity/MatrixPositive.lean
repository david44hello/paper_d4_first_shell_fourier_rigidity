-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Walk
public import ShellRigidity.ChebyshevSteps

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

namespace kernelMatrix

theorem even_nonneg {e : ℝ} (he : 0 ≤ e) (he' : e < 1) (k n : ℕ) :
    0 ≤ delta 0 k * evenCoeff e n := by
  have hd (j i : ℕ) : 0 ≤ delta j i := by
    unfold delta
    split <;> norm_num
  have h₁ : 0 ≤ 1 - e := sub_nonneg.mpr he'.le
  refine mul_nonneg (hd 0 k) ?_
  unfold evenCoeff
  refine add_nonneg ?_ (mul_nonneg he (hd 10 n))
  refine add_nonneg ?_ (mul_nonneg h₁ (hd 4 n))
  exact add_nonneg (hd 0 n)
    (mul_nonneg (mul_nonneg (by norm_num) h₁) (hd 2 n))

theorem taylor_pos {c : ℝ} (hc : 0 < c) (k : ℕ) :
    0 < taylor c k := by
  unfold taylor
  exact mul_pos (Real.exp_pos _)
    (div_pos (pow_pos (div_pos hc (by norm_num)) k)
      (Nat.cast_pos.mpr (Nat.factorial_pos k)))

theorem first_le_oddRow {e u v w z : ℝ} (h : valid e u v w z) (k n : ℕ) :
    u * walk (2 * k) 1 n ≤ oddRow u v w z k n := by
  obtain ⟨_, _, _, hv, hw, hz, _⟩ := h
  unfold oddRow
  refine le_trans ?_
    (le_add_of_nonneg_right (mul_nonneg hz (walk_nonneg (2 * k) 9 n)))
  refine le_trans ?_
    (le_add_of_nonneg_right (mul_nonneg hw (walk_nonneg (2 * k) 5 n)))
  exact le_add_of_nonneg_right (mul_nonneg hv (walk_nonneg (2 * k) 3 n))

theorem odd_nonneg {e u v w z c : ℝ} (h : valid e u v w z) (hc : 0 < c)
    (k n : ℕ) : 0 ≤ taylor c k * oddRow u v w z k n := by
  refine mul_nonneg (taylor_pos hc k).le ?_
  exact le_trans (mul_nonneg h.2.2.1.le (walk_nonneg (2 * k) 1 n))
    (first_le_oddRow h k n)

theorem zero_column (e u v w z c : ℝ) (k : ℕ) :
    kernelMatrix e u v w z c k 0 = delta 0 k := by
  have hodd : oddRow u v w z k 0 = 0 := by
    simp only [oddRow,
      walk_parity (2 * k) 1 0 (by omega),
      walk_parity (2 * k) 3 0 (by omega),
      walk_parity (2 * k) 5 0 (by omega),
      walk_parity (2 * k) 9 0 (by omega),
      mul_zero, add_zero]
  have heven : evenCoeff e 0 = 1 := by
    norm_num [evenCoeff, delta]
  rw [kernelMatrix, heven, hodd, mul_one, mul_zero, add_zero]

end kernelMatrix

theorem matrix_nonneg {e u v w z c : ℝ} (h : valid e u v w z) (hc : 0 < c) :
    ∀ k n, 0 ≤ kernelMatrix e u v w z c k n := by
  intro k n
  exact add_nonneg (kernelMatrix.even_nonneg h.1 h.2.1 k n)
    (kernelMatrix.odd_nonneg h hc k n)

theorem matrix_signs {e u v w z c : ℝ} (h : valid e u v w z) (hc : 0 < c)
    (hs : ∀ n, Summable (fun k => kernelMatrix e u v w z c k n)) :
    coeffSigns (fun n => ∑' k, kernelMatrix e u v w z c k n) := by
  have hentry (k n : ℕ) :
      kernelMatrix e u v w z c k n ≤ ∑' i, kernelMatrix e u v w z c i n :=
    (hs n).le_tsum k (fun i _ => matrix_nonneg h hc i n)
  have heven (n : ℕ) :
      evenCoeff e n ≤ ∑' k, kernelMatrix e u v w z c k n := by
    refine le_trans ?_ (hentry 0 n)
    rw [kernelMatrix, show delta 0 0 = 1 by simp [delta], one_mul]
    exact le_add_of_nonneg_right (kernelMatrix.odd_nonneg h hc 0 n)
  have h₁ : 0 < 1 - e := sub_pos.mpr h.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [kernelMatrix.zero_column, mul_one] using
      (delta_hasSum 0 (fun _ => (1 : ℝ))).tsum_eq
  · intro n
    exact tsum_nonneg (fun k => matrix_nonneg h hc k n)
  · refine lt_of_lt_of_le ?_ (heven 2)
    have h₂ : evenCoeff e 2 = 2 * (1 - e) := by
      norm_num [evenCoeff, delta]
    rw [h₂]
    exact mul_pos (by norm_num) h₁
  · refine lt_of_lt_of_le ?_ (heven 4)
    have h₄ : evenCoeff e 4 = 1 - e := by
      norm_num [evenCoeff, delta]
    rw [h₄]
    exact h₁
  · rintro n ⟨k, rfl⟩
    have hwalk : 0 < walk (2 * k) 1 (2 * k + 1) := by
      rw [Nat.add_comm (2 * k) 1]
      exact walk_top_pos (2 * k) 1
    have hrow : 0 < oddRow u v w z k (2 * k + 1) :=
      lt_of_lt_of_le (mul_pos h.2.2.1 hwalk)
        (kernelMatrix.first_le_oddRow h k (2 * k + 1))
    refine lt_of_lt_of_le ?_ (hentry k (2 * k + 1))
    exact add_pos_of_nonneg_of_pos
      (kernelMatrix.even_nonneg h.1 h.2.1 k (2 * k + 1))
      (mul_pos (kernelMatrix.taylor_pos hc k) hrow)

end ShellRigidity
