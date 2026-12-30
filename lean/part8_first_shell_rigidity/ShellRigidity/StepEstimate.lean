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

theorem coordinate_decay (i : Fin 4) (hi : fourierStep i) (k : ℕ) :
    coordinateDecay i k := by
  induction k with
  | zero =>
    intro g _
    refine ⟨∫ u : E4, ‖g u‖ ∂volume, integral_nonneg fun _ => norm_nonneg _, ?_⟩
    intro x y
    simp only [pow_zero, one_mul, mul_one]
    change ‖∫ u : E4, Real.fourierChar (-⟪u, y⟫_ℝ) • lifted g x u ∂volume‖ ≤ _
    refine (norm_integral_le_integral_norm _).trans ?_
    simp only [Circle.norm_smul, lifted, norm_mul, phase,
      Complex.norm_exp_ofReal_mul_I, mul_one, le_refl]
  | succ k ih =>
    intro g hg
    obtain ⟨b, c, hb, hc, hstep⟩ := hi g hg
    obtain ⟨B, hB, hbound⟩ := ih b hb
    choose C hC hcoeff using fun j => ih (c j) (hc j)
    have hp : 0 < 2 * Real.pi := by positivity
    have hp1 : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hnorm (t : ℝ) (z : ℂ) :
        ‖((2 * Real.pi * t : ℝ) * Complex.I) * z‖ =
          2 * Real.pi * |t| * ‖z‖ := by
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_mul, abs_of_pos hp]
    refine ⟨B + ∑ j, 2 * Real.pi * C j,
      add_nonneg hB (Finset.sum_nonneg fun j _ => mul_nonneg hp.le (hC j)), ?_⟩
    intro x y
    have hpow : (1 + ‖x‖) ^ k ≤ (1 + ‖x‖) ^ (k + 1) := by
      rw [pow_succ]
      exact le_mul_of_one_le_right (by positivity)
        (le_add_of_nonneg_right (norm_nonneg x))
    have hb' : |y i| ^ k * ‖(𝓕 (lifted b x)) y‖ ≤
        B * (1 + ‖x‖) ^ (k + 1) :=
      (hbound x y).trans (mul_le_mul_of_nonneg_left hpow hB)
    let v (j : Fin 4) : ℂ :=
      ((2 * Real.pi * x j : ℝ) * Complex.I) * (𝓕 (lifted (c j) x)) y
    have hv (j : Fin 4) : |y i| ^ k * ‖v j‖ ≤
        2 * Real.pi * C j * (1 + ‖x‖) ^ (k + 1) := by
      have hxj : |x j| ≤ 1 + ‖x‖ := by
        rw [← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le x j).trans (le_add_of_nonneg_left zero_le_one)
      calc
        _ = (2 * Real.pi * |x j|) *
            (|y i| ^ k * ‖(𝓕 (lifted (c j) x)) y‖) := by
          dsimp only [v]
          rw [hnorm, mul_left_comm]
        _ ≤ (2 * Real.pi * (1 + ‖x‖)) * (C j * (1 + ‖x‖) ^ k) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hxj hp.le) (hcoeff j x y)
            (by positivity) (by positivity)
        _ = _ := by
          rw [pow_succ]
          ring
    calc
      _ ≤ 2 * Real.pi * (|y i| ^ (k + 1) * ‖(𝓕 (lifted g x)) y‖) :=
        le_mul_of_one_le_left (by positivity) hp1
      _ = |y i| ^ k *
          ‖((2 * Real.pi * y i : ℝ) * Complex.I) * (𝓕 (lifted g x)) y‖ := by
        rw [hnorm, pow_succ]
        ring
      _ = |y i| ^ k * ‖(𝓕 (lifted b x)) y + ∑ j, v j‖ := by
        rw [hstep x y]
      _ ≤ |y i| ^ k * (‖(𝓕 (lifted b x)) y‖ + ∑ j, ‖v j‖) :=
        mul_le_mul_of_nonneg_left
          ((norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _)))
          (by positivity)
      _ ≤ _ := by
        rw [mul_add, Finset.mul_sum, add_mul, Finset.sum_mul]
        exact add_le_add hb' (Finset.sum_le_sum fun j _ => hv j)

end ShellRigidity

end

end
