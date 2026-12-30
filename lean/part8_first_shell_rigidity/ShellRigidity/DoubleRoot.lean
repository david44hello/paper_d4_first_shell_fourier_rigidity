-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs

@[expose] public section
noncomputable section

namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem half_of_eight {x : E4} (hx : (2 : ℝ) • x ∈ D4)
    (hn : ‖x‖ ^ 2 = 2) : x ∈ D4Roots := by
  obtain ⟨z, hz, _⟩ := hx
  have hnorm (v : E4) (w : Fin 4 → ℤ) (hw : ∀ i, v i = (w i : ℝ)) :
      ((∑ i : Fin 4, w i ^ 2 : ℤ) : ℝ) = ‖v‖ ^ 2 := by
    rw [Int.cast_sum, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hw i, Real.norm_eq_abs, sq_abs, Int.cast_pow]
  have hsum : ∑ i : Fin 4, z i ^ 2 = 8 := by
    have h : ((∑ i : Fin 4, z i ^ 2 : ℤ) : ℝ) = 8 := by
      rw [hnorm ((2 : ℝ) • x) z hz, norm_smul, mul_pow, hn]
      norm_num [Real.norm_eq_abs]
    exact_mod_cast h
  have hle (i : Fin 4) : z i ^ 2 ≤ 8 := by
    have h := Finset.single_le_sum (f := fun j : Fin 4 => z j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    exact h.trans_eq hsum
  have hsmall (a : ℤ) (ha : a ^ 2 ≤ 8) :
      (a ^ 2 = 0 ∨ a ^ 2 = 1 ∨ a ^ 2 = 4) ∧ (a ^ 2 ≠ 1 → Even a) := by
    have hl : -2 ≤ a := by nlinarith only [ha, sq_nonneg (a + 3)]
    have hu : a ≤ 2 := by nlinarith only [ha, sq_nonneg (a - 3)]
    interval_cases a <;> norm_num [Int.even_iff]
  have hseven (i j k : Fin 4) : z i ^ 2 + z j ^ 2 + z k ^ 2 ≠ 7 := by
    have hi := (hsmall _ (hle i)).1
    have hj := (hsmall _ (hle j)).1
    have hk := (hsmall _ (hle k)).1
    omega
  have heven (i : Fin 4) : Even (z i) := by
    apply (hsmall _ (hle i)).2
    intro hi
    rw [Fin.sum_univ_four] at hsum
    fin_cases i
    · change z 0 ^ 2 = 1 at hi
      exact hseven 1 2 3 (by linarith only [hsum, hi])
    · change z 1 ^ 2 = 1 at hi
      exact hseven 0 2 3 (by linarith only [hsum, hi])
    · change z 2 ^ 2 = 1 at hi
      exact hseven 0 1 3 (by linarith only [hsum, hi])
    · change z 3 ^ 2 = 1 at hi
      exact hseven 0 1 2 (by linarith only [hsum, hi])
  have hhalf (i : Fin 4) : ∃ a : ℤ, x i = (a : ℝ) := by
    obtain ⟨a, ha⟩ := heven i
    refine ⟨a, ?_⟩
    have hi := hz i
    rw [PiLp.smul_apply, smul_eq_mul, ha, Int.cast_add] at hi
    linarith only [hi]
  choose y hy using hhalf
  refine ⟨⟨y, hy, ?_⟩, hn⟩
  have hysq : ∑ i : Fin 4, y i ^ 2 = 2 := by
    exact_mod_cast (hnorm x y hy).trans hn
  have hpar (a : ℤ) : Even (a ^ 2 - a) := by
    rcases Int.even_or_odd a with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨2 * m ^ 2 - m, by ring⟩
    · exact ⟨2 * m ^ 2 + m, by ring⟩
  have hdiff : Even ((∑ i : Fin 4, y i ^ 2) - ∑ i : Fin 4, y i) := by
    rw [← Finset.sum_sub_distrib, Fin.sum_univ_four]
    exact (((hpar (y 0)).add (hpar (y 1))).add (hpar (y 2))).add (hpar (y 3))
  obtain ⟨k, hk⟩ := hdiff
  exact ⟨1 - k, by linarith only [hk, hysq]⟩

end ShellRigidity
