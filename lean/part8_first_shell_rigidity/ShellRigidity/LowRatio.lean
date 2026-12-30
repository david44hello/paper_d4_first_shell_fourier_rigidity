-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section
noncomputable section
namespace ShellRigidity
open scoped Classical RealInnerProductSpace BigOperators
open Finset

theorem first_rectangle {a x : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1/2)
    (hx : 1 ≤ x) (hy : x ≤ 9/4) :
    let D := x^2 + (a-8)*x + a^2 - 8*a + 20
    let Q := D + x + a - 6
    0 < D ∧ Real.sqrt x * (1-a) * D < 2*(2-a)*Q := by
  intro D Q
  have hD : 0 < D := by
    unfold D
    nlinarith only [hb, sq_nonneg (4 - x - a / 2), sq_nonneg a]
  refine ⟨hD, ?_⟩
  have hx0 : 0 ≤ x := by linarith only [hx]
  have hs : Real.sqrt x ≤ 3 / 2 := by
    nlinarith only [Real.sq_sqrt hx0, hy,
      sq_nonneg (Real.sqrt x - 3 / 2)]
  have ha1 : 0 ≤ 1 - a := by linarith only [hb]
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hs ha1) hD.le
  have ht : x + 9/4 - 8 + a ≤ -3 := by
    linarith only [hy, hb]
  have h5 : 0 ≤ 5 - a := by linarith only [hb]
  have hbr : (5-a)*(x + 9/4 - 8 + a) + 4*(2-a) ≤ 0 := by
    nlinarith only [mul_le_mul_of_nonneg_left ht h5, ha]
  have hdiff :
      0 ≤ (x - 9/4)*((5-a)*(x + 9/4 - 8 + a) + 4*(2-a)) :=
    mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hy) hbr
  have hquad : 0 ≤ 16*a^2 - 100*a + 155 := by
    nlinarith only [hb, sq_nonneg a]
  have hbase : 0 ≤ (1/2 - a)*(16*a^2 - 100*a + 155) :=
    mul_nonneg (sub_nonneg.mpr hb) hquad
  have hid :
      16 * (4*(2-a)*Q - 3*(1-a)*D) =
        15/2 + (1/2 - a)*(16*a^2 - 100*a + 155) +
          16*((x - 9/4)*((5-a)*(x + 9/4 - 8 + a) + 4*(2-a))) := by
    unfold Q D
    ring
  have hp : 0 < 16 * (4*(2-a)*Q - 3*(1-a)*D) := by
    rw [hid]
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (by norm_num) hbase)
      (mul_nonneg (by norm_num) hdiff)
  nlinarith only [hmul, hp]

end ShellRigidity
