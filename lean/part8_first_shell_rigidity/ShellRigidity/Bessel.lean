-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section
noncomputable section
namespace ShellRigidity
open scoped Classical RealInnerProductSpace BigOperators
open Finset

theorem binary_bessel {ι κ : Type} [Fintype ι] [Fintype κ] (p : κ → ℝ)
    (s : ι → κ → ℝ) (m : ι → ℝ) (hp : ∀ k, 0 ≤ p k)
    (hp1 : ∑ k, p k = 1)
    (hm : ∀ i, ∑ k, p k * s i k = m i)
    (ho : ∀ i j, ∑ k, p k * s i k * s j k = if i = j then 1 else 0) :
    ∑ i, m i ^ 2 ≤ 1 := by
  have hnn : 0 ≤ ∑ k, p k * (1 - ∑ i, m i * s i k) ^ 2 :=
    sum_nonneg fun k _ => mul_nonneg (hp k) (sq_nonneg _)
  have hconst : ∑ k, p k = 1 := hp1
  have hlin : ∑ k, p k * (∑ i, m i * s i k) = ∑ i, m i ^ 2 := by
    calc
      ∑ k, p k * (∑ i, m i * s i k)
          = ∑ k, ∑ i, p k * (m i * s i k) := by
            refine sum_congr rfl fun k _ => ?_
            rw [mul_sum]
      _ = ∑ i, ∑ k, p k * (m i * s i k) := by rw [sum_comm]
      _ = ∑ i, m i * (∑ k, p k * s i k) := by
            refine sum_congr rfl fun i _ => ?_
            rw [mul_sum]
            refine sum_congr rfl fun k _ => ?_
            ring
      _ = ∑ i, m i ^ 2 := by
            refine sum_congr rfl fun i _ => ?_
            rw [hm i, sq]
  have hquad : ∑ k, p k * (∑ i, m i * s i k) ^ 2 = ∑ i, m i ^ 2 := by
    calc
      ∑ k, p k * (∑ i, m i * s i k) ^ 2
          = ∑ k, p k * ((∑ i, m i * s i k) * (∑ j, m j * s j k)) := by
            refine sum_congr rfl fun k _ => ?_
            rw [sq]
      _ = ∑ k, ∑ i, p k * ((m i * s i k) * (∑ j, m j * s j k)) := by
            refine sum_congr rfl fun k _ => ?_
            rw [sum_mul, mul_sum]
      _ = ∑ k, ∑ i, ∑ j, m i * m j * (p k * s i k * s j k) := by
            refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
            rw [mul_sum, mul_sum]
            refine sum_congr rfl fun j _ => ?_
            ring
      _ = ∑ i, ∑ k, ∑ j, m i * m j * (p k * s i k * s j k) := by rw [sum_comm]
      _ = ∑ i, ∑ j, ∑ k, m i * m j * (p k * s i k * s j k) := by
            refine sum_congr rfl fun i _ => ?_
            rw [sum_comm]
      _ = ∑ i, ∑ j, m i * m j * (if i = j then 1 else 0) := by
            refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
            rw [← mul_sum, ho i j]
      _ = ∑ i, ∑ j, if i = j then m i * m j else 0 := by
            refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
            by_cases hij : i = j <;> simp [hij]
      _ = ∑ i, m i ^ 2 := by
            refine sum_congr rfl fun i _ => ?_
            rw [sum_ite_eq, if_pos (mem_univ i), sq]
  have hexp : ∑ k, p k * (1 - ∑ i, m i * s i k) ^ 2 = 1 - ∑ i, m i ^ 2 := by
    calc
      ∑ k, p k * (1 - ∑ i, m i * s i k) ^ 2
          = ∑ k, (p k - 2 * (p k * (∑ i, m i * s i k)) + p k * (∑ i, m i * s i k) ^ 2) := by
            refine sum_congr rfl fun k _ => ?_
            ring
      _ = (∑ k, p k) - 2 * (∑ k, p k * (∑ i, m i * s i k)) +
            ∑ k, p k * (∑ i, m i * s i k) ^ 2 := by
            rw [sum_add_distrib, sum_sub_distrib, ← mul_sum]
      _ = 1 - 2 * (∑ i, m i ^ 2) + ∑ i, m i ^ 2 := by
            rw [hconst, hlin, hquad]
      _ = 1 - ∑ i, m i ^ 2 := by ring
  linarith

end ShellRigidity
