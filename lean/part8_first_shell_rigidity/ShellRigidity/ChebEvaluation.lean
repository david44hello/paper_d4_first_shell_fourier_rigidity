-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Waves
public import ShellRigidity.ChebPositive

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap
open scoped InnerProductSpace

set_option autoImplicit false

theorem cheb_evaluation {ι : Type} [Fintype ι] (j : ℕ)
    (u : ι → E4) (c : ι → ℂ) (hu : ∀ i, ‖u i‖ = 1)
    (d : E4) (hd : ‖d‖ = 1) :
    ‖∑ i, c i * (cheb j ⟪u i,d⟫_ℝ : ℂ)‖ ^ 2 ≤
      ((j : ℝ) + 1) * waveForm (cheb j) u c := by
  let r : ℝ := (j : ℝ) + 1
  let z : ℂ := ∑ i, c i * (cheb j ⟪u i,d⟫_ℝ : ℂ)
  let b : ℂ := -(z / (r : ℂ))
  have hr : 0 < r := by
    unfold r
    positivity
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hb : b * (r : ℂ) = -z := by
    dsimp only [b]
    rw [neg_mul, div_mul_cancel₀ _ hrC]
  have hdd : cheb j ⟪d,d⟫_ℝ = r := by
    rw [real_inner_self_eq_norm_sq, hd, one_pow]
    simp [cheb, Polynomial.Chebyshev.U_eval_one, r]
  have hsymm (i : ι) : ⟪d,u i⟫_ℝ = ⟪u i,d⟫_ℝ :=
    real_inner_comm _ _
  -- The optimal coefficient makes the new row vanish.
  have hrow :
      star b * b * (cheb j ⟪d,d⟫_ℝ : ℂ) +
        (∑ k, star b * c k * (cheb j ⟪d,u k⟫_ℝ : ℂ)) = 0 := by
    simp only [hdd, hsymm, mul_assoc, ← Finset.mul_sum]
    change star b * (b * (r : ℂ)) + star b * z = 0
    rw [hb, mul_neg, neg_add_cancel]
  -- The remaining entries of the new column give the evaluation square.
  have hcol :
      (∑ i, star (c i) * b * (cheb j ⟪u i,d⟫_ℝ : ℂ)) =
        -((‖z‖ ^ 2 / r : ℝ) : ℂ) := by
    calc
      _ = b * star z := by
        simp only [z, Complex.star_def, map_sum, map_mul,
          Complex.conj_ofReal, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      _ = _ := by
        dsimp only [b]
        rw [neg_mul, div_mul_eq_mul_div, Complex.star_def,
          Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_div]
  let v : Option ι → E4 := fun
    | none => d
    | some i => u i
  let a : Option ι → ℂ := fun
    | none => b
    | some i => c i
  have hv : ∀ i, ‖v i‖ = 1 := by
    intro i
    cases i with
    | none => exact hd
    | some k => exact hu k
  have hpos := cheb_positive j v a hv
  simp only [waveForm, Fintype.sum_option, v, a, Finset.sum_add_distrib] at hpos
  rw [add_add_add_comm, hrow, zero_add, hcol, Complex.add_re, Complex.neg_re,
    Complex.ofReal_re] at hpos
  change 0 ≤ -(‖z‖ ^ 2 / r) + waveForm (cheb j) u c at hpos
  rw [add_comm, ← sub_eq_add_neg] at hpos
  change ‖z‖ ^ 2 ≤ r * waveForm (cheb j) u c
  rw [mul_comm r]
  exact (div_le_iff₀ hr).mp (sub_nonneg.mp hpos)

end ShellRigidity

end

end
