-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs

@[expose] public section
noncomputable section

namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem cover_D4 (x : E4) : ∃ z ∈ D4, ‖x - z‖ ^ 2 ≤ 1 := by
  let a : Fin 4 → ℤ := fun i => round (x i)
  let e : Fin 4 → ℝ := fun i => x i - (a i : ℝ)
  obtain ⟨k, _, hk⟩ :=
    Finset.univ.exists_max_image (fun i : Fin 4 => |e i|) Finset.univ_nonempty
  let m : ℝ := |e k|
  have hm₀ : 0 ≤ m := abs_nonneg _
  have hm : m ≤ 1 / 2 := abs_sub_round (x k)
  have hsum : (∑ i : Fin 4, e i ^ 2) ≤ 4 * m ^ 2 := by
    calc
      (∑ i : Fin 4, e i ^ 2) ≤ ∑ _i : Fin 4, m ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← sq_abs (e i)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hk i (Finset.mem_univ i)) 2
      _ = 4 * m ^ 2 := by simp [nsmul_eq_mul]
  have hbound : 4 * m ^ 2 ≤ 2 * m := by
    nlinarith only [mul_le_mul_of_nonneg_left hm hm₀]
  have hnorm (z : Fin 4 → ℤ) :
      ‖x - intVec z‖ ^ 2 = ∑ i : Fin 4, (x i - (z i : ℝ)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [intVec, Real.norm_eq_abs, sq_abs]
  by_cases ha : Even (∑ i : Fin 4, a i)
  · refine ⟨intVec a, ⟨a, fun _ => rfl, ha⟩, ?_⟩
    rw [hnorm]
    change (∑ i : Fin 4, e i ^ 2) ≤ 1
    exact hsum.trans (hbound.trans (by linarith only [hm]))
  let d : ℤ := if 0 ≤ e k then 1 else -1
  let b : Fin 4 → ℤ := fun i => a i + (if i = k then d else 0)
  have hb : Even (∑ i : Fin 4, b i) := by
    have htotal : (∑ i : Fin 4, b i) = (∑ i : Fin 4, a i) + d := by
      simp only [b, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    rw [htotal, Int.even_iff]
    rw [Int.even_iff] at ha
    unfold d
    split <;> omega
  refine ⟨intVec b, ⟨b, fun _ => rfl, hb⟩, ?_⟩
  have hstep : (e k - (d : ℝ)) ^ 2 = e k ^ 2 + (1 - 2 * m) := by
    by_cases hs : 0 ≤ e k
    · simp only [d, if_pos hs, Int.cast_one, m, abs_of_nonneg hs]
      ring
    · simp only [d, if_neg hs, Int.cast_neg, Int.cast_one, m,
        abs_of_neg (lt_of_not_ge hs)]
      ring
  have hcoord (i : Fin 4) :
      (x i - (b i : ℝ)) ^ 2 =
        e i ^ 2 + (if i = k then 1 - 2 * m else 0) := by
    by_cases hi : i = k
    · subst i
      rw [show b k = a k + d by simp [b], Int.cast_add, ← sub_sub,
        if_pos (rfl : k = k)]
      exact hstep
    · simp [b, hi, e]
  rw [hnorm]
  simp only [hcoord, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  linarith only [hsum, hbound]

end ShellRigidity
