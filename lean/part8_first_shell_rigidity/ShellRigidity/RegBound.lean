-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Levels
public import ShellRigidity.WeightMass

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem reg_bound {k : E4 → ℝ} (hc : Continuous k) (hk : HasCompactSupport k)
    (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ level m, ∀ x : E4,
      |regularize k f x| ≤ C * (1 + ‖x‖) ^ 6 := by
  have hkc : Continuous (fun u : E4 => k u * (1 + ‖u‖) ^ 6) :=
    hc.mul ((continuous_const.add continuous_id.norm).pow 6)
  have hks : HasCompactSupport (fun u : E4 => k u * (1 + ‖u‖) ^ 6) :=
    hk.mul_right
  obtain ⟨B, hB⟩ := hks.exists_bound_of_continuous hkc
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hdecay (u : E4) : |k u| * (1 + ‖u‖) ^ 6 ≤ B := by
    have h := hB u
    change ‖k u * (1 + ‖u‖) ^ 6‖ ≤ B at h
    rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ (1 + ‖u‖) ^ 6 by positivity),
      Real.norm_eq_abs] at h
    exact h
  have hw (y : E4) : 0 ≤ decayWeight y := by
    unfold decayWeight
    positivity
  have hkernel (x y : E4) :
      |k (x - y)| ≤ B * (1 + ‖x‖) ^ 6 * decayWeight y := by
    have htri : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le x (x - y)
    have hlin : 1 + ‖y‖ ≤ (1 + ‖x‖) * (1 + ‖x - y‖) := by
      nlinarith only [htri, mul_nonneg (norm_nonneg x) (norm_nonneg (x - y))]
    have hpow : (1 + ‖y‖) ^ 6 ≤ (1 + ‖x‖) ^ 6 * (1 + ‖x - y‖) ^ 6 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hlin 6
    rw [decayWeight, zpow_neg,
      show (1 + ‖y‖) ^ (6 : ℤ) = (1 + ‖y‖) ^ (6 : ℕ) from rfl,
      ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc
      _ ≤ |k (x - y)| * ((1 + ‖x‖) ^ 6 * (1 + ‖x - y‖) ^ 6) :=
        mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
      _ = |k (x - y)| * (1 + ‖x - y‖) ^ 6 * (1 + ‖x‖) ^ 6 := by
        ac_rfl
      _ ≤ B * (1 + ‖x‖) ^ 6 :=
        mul_le_mul_of_nonneg_right (hdecay (x - y)) (by positivity)
  have hw0 : 0 ≤ ∫ y : E4, decayWeight y ∂volume :=
    integral_nonneg hw
  refine ⟨B / 2 * ((∫ y : E4, decayWeight y ∂volume) + (m : ℝ)),
    mul_nonneg (by positivity) (add_nonneg hw0 (Nat.cast_nonneg _)), ?_⟩
  intro f hf x
  have hm : weightedMass f ≤ (m : ℝ≥0∞) := hf.2
  have hi : Integrable (fun y : E4 => decayWeight y * f y ^ 2) volume :=
    (weightedMass_finite f).mp
      (hm.trans_lt (lt_top_iff_ne_top.mpr (ENNReal.natCast_ne_top m)))
  have hmass : (∫ y : E4, decayWeight y * f y ^ 2 ∂volume) ≤ (m : ℝ) := by
    have hn (y : E4) : 0 ≤ decayWeight y * f y ^ 2 :=
      mul_nonneg (hw y) (sq_nonneg _)
    have hn' : 0 ≤ ∫ y : E4, decayWeight y * f y ^ 2 ∂volume :=
      integral_nonneg hn
    unfold weightedMass at hm
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn)] at hm
    have h := ENNReal.toReal_mono (ENNReal.natCast_ne_top m) hm
    rw [ENNReal.toReal_ofReal hn', ENNReal.toReal_natCast] at h
    exact h
  let A : ℝ := B / 2 * (1 + ‖x‖) ^ 6
  have hA : 0 ≤ A := by
    unfold A
    positivity
  rw [regularize, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ y : E4, A * (decayWeight y + decayWeight y * f y ^ 2) ∂volume := by
      apply norm_integral_le_of_norm_le
      · exact (weight_integrable.add hi).const_mul A
      · refine Eventually.of_forall fun y => ?_
        have hy : 2 * |f y| ≤ 1 + f y ^ 2 := by
          rw [← sq_abs (f y)]
          nlinarith only [sq_nonneg (|f y| - 1)]
        rw [Real.norm_eq_abs, abs_mul]
        calc
          _ ≤ B * (1 + ‖x‖) ^ 6 * decayWeight y * |f y| :=
            mul_le_mul_of_nonneg_right (hkernel x y) (abs_nonneg _)
          _ = A * (decayWeight y * (2 * |f y|)) := by
            unfold A
            ring
          _ ≤ A * (decayWeight y * (1 + f y ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hy (hw y)) hA
          _ = A * (decayWeight y + decayWeight y * f y ^ 2) := by
            rw [mul_add, mul_one]
    _ = A * ((∫ y : E4, decayWeight y ∂volume) +
        (∫ y : E4, decayWeight y * f y ^ 2 ∂volume)) := by
      rw [integral_const_mul, integral_add weight_integrable hi]
    _ ≤ A * ((∫ y : E4, decayWeight y ∂volume) + (m : ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hmass) hA
    _ = B / 2 * ((∫ y : E4, decayWeight y ∂volume) + (m : ℝ)) *
        (1 + ‖x‖) ^ 6 := by
      unfold A
      ac_rfl

end ShellRigidity

end

end
