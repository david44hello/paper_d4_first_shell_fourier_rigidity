-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import FirstShell.Proofs.UnitGapBasics

@[expose] public section
noncomputable section

namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap
open FirstShell.UnitGapBasics

set_option autoImplicit false

theorem no_holes {X Y : CountingMeasure} (hx : X.UnitGap) (hy : Y.UnitGap)
    (hle : ∀ p, X.mult p ≤ Y.mult p) : X = Y := by
  have hK : 0 < stdKernel 0 := by
    have hzero : bumpCosFourier stdBump 0 = ∫ u : E4, stdBump u ∂volume := by
      simp [bumpCosFourier]
    have hpos : 0 < bumpCosFourier stdBump 0 := by
      rw [hzero]
      refine lt_of_lt_of_le (bumpConv_zero_pos stdBump) ?_
      rw [bumpConv_zero]
      have hint : Integrable (fun u : E4 => (stdBump u) ^ 2) volume :=
        (stdBump.continuous.pow 2).integrable_of_hasCompactSupport
          (stdBump.hasCompactSupport.comp_left (g := fun y : ℝ => y ^ 2)
            (zero_pow two_ne_zero))
      refine integral_mono hint
        (stdBump.continuous.integrable_of_hasCompactSupport stdBump.hasCompactSupport) ?_
      intro u
      simpa only [sq, mul_one] using
        mul_le_mul_of_nonneg_left (stdBump.le_one (x := u)) (stdBump.nonneg' u)
    exact mul_pos (inv_pos.mpr (bumpConv_zero_pos stdBump)) (sq_pos_of_pos hpos)
  apply CountingMeasure.ext
  funext p
  have hd : HasSum (fun q : E4 =>
      (Y.mult q : ℝ) * stdKernel (q - p) -
      (X.mult q : ℝ) * stdKernel (q - p)) 0 := by
    simpa only [one_pow, inv_one, one_mul, one_smul, sub_self] using
      (unitGap_stdKernel_hasSum hy le_rfl p).sub
        (unitGap_stdKernel_hasSum hx le_rfl p)
  have hsingle := hd.summable.le_tsum p (fun q _ =>
    sub_nonneg.mpr (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (hle q)) (stdKernel_nonneg (q - p))))
  rw [hd.tsum_eq, sub_self] at hsingle
  have hrev : (Y.mult p : ℝ) ≤ (X.mult p : ℝ) :=
    le_of_mul_le_mul_right (sub_nonpos.mp hsingle) hK
  exact le_antisymm (hle p) (Nat.cast_le.mp hrev)

end ShellRigidity
