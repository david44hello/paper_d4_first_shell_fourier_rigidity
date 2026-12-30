-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Waves
public import ShellRigidity.ChebyshevSteps

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap
open scoped InnerProductSpace FourierTransform

set_option autoImplicit false

theorem wave_taylor (w : Waves) (d p : E4) (t : ℝ) :
    HasSum (fun m : ℕ =>
      ((2 * Real.pi * t : ℝ) * Complex.I) ^ m / (Nat.factorial m : ℂ) *
        w.power d m p) (w.value (p + t • d)) := by
  let a : ℂ := (2 * Real.pi * t : ℝ) * Complex.I
  have hexp (z : ℂ) :
      HasSum (fun m : ℕ => z ^ m / (Nat.factorial m : ℂ)) (Complex.exp z) := by
    have hs : Summable (fun m : ℕ => z ^ m / (Nat.factorial m : ℂ)) := by
      apply Summable.of_norm
      simpa only [norm_div, norm_pow, Complex.norm_natCast] using
        Real.summable_pow_div_factorial ‖z‖
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    exact hs.hasSum
  have hterm (i : Fin w.n) :
      HasSum (fun m : ℕ => a ^ m / (Nat.factorial m : ℂ) *
        (w.amplitude p i * (⟪w.u i, d⟫_ℝ : ℂ) ^ m))
        (w.amplitude (p + t • d) i) := by
    have harg :
        ((2 * Real.pi * (t * ⟪w.u i, d⟫_ℝ) : ℝ) : ℂ) * Complex.I =
          a * (⟪w.u i, d⟫_ℝ : ℂ) := by
      simp only [a, Complex.ofReal_mul]
      ring
    have hshift : w.amplitude (p + t • d) i =
        w.amplitude p i * Complex.exp (a * (⟪w.u i, d⟫_ℝ : ℂ)) := by
      unfold Waves.amplitude phase
      rw [inner_add_right, real_inner_smul_right, mul_add, Complex.ofReal_add,
        add_mul, Complex.exp_add, harg, mul_assoc (w.c i)]
    rw [hshift]
    refine ((hexp (a * (⟪w.u i, d⟫_ℝ : ℂ))).mul_left
      (w.amplitude p i)).congr_fun fun m => ?_
    rw [mul_pow a (⟪w.u i, d⟫_ℝ : ℂ)]
    ring
  have hsum (s : Finset (Fin w.n)) :
      HasSum (fun m : ℕ => a ^ m / (Nat.factorial m : ℂ) *
        (∑ i ∈ s, w.amplitude p i * (⟪w.u i, d⟫_ℝ : ℂ) ^ m))
        (∑ i ∈ s, w.amplitude (p + t • d) i) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, mul_zero]
      exact hasSum_zero
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi, mul_add]
      exact (hterm i).add ih
  exact hsum Finset.univ

lemma walk_eq_zero_of_gt (m i j : ℕ) (h : j > m + i) :
    walk m i j = 0 := by
  induction m generalizing i with
  | zero =>
    have hne : j ≠ i := by omega
    simp [walk, delta, hne]
  | succ m ih =>
    cases i with
    | zero =>
      rw [walk]
      exact ih 1 (by omega)
    | succ i =>
      rw [walk, ih (i + 2) (by omega), ih i (by omega), add_zero]

theorem zonal_power (w : Waves) (d p : E4) (m : ℕ) :
    (2 : ℂ) ^ m * w.power d m p =
      ∑ j ∈ Finset.range (m + 1), (walk m 0 j : ℂ) * w.zonal d j p := by
  have hscalar (x : ℝ) :
      (2 : ℂ) ^ m * (x : ℂ) ^ m =
        ∑ j ∈ Finset.range (m + 1), (walk m 0 j : ℂ) * (cheb j x : ℂ) := by
    have hr : (2 * x) ^ m =
        ∑ j ∈ Finset.range (m + 1), walk m 0 j * cheb j x := by
      have hs := (walk_hasSum m 0 x).tsum_eq
      rw [cheb_zero, mul_one] at hs
      rw [← hs]
      refine tsum_eq_sum fun j hj => ?_
      simp only [Finset.mem_range] at hj
      rw [walk_eq_zero_of_gt m 0 j (by omega), zero_mul]
    simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
      show ((2 : ℝ) : ℂ) = 2 by norm_num, mul_pow] using
      congrArg Complex.ofReal hr
  unfold Waves.power Waves.zonal
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm ((2 : ℂ) ^ m) (w.amplitude p i),
    hscalar ⟪w.u i, d⟫_ℝ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact mul_left_comm _ _ _

end ShellRigidity

end

end
