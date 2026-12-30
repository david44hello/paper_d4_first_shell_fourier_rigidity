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

private theorem even_coeff_hasSum (e t : ℝ) :
    HasSum (fun n => evenCoeff e n * cheb n t) (evenPart e t) := by
  have h0 := delta_hasSum 0 (fun n => cheb n t)
  have h2 := (delta_hasSum 2 (fun n => cheb n t)).mul_left (2 * (1 - e))
  have h4 := (delta_hasSum 4 (fun n => cheb n t)).mul_left (1 - e)
  have h10 := (delta_hasSum 10 (fun n => cheb n t)).mul_left e
  have hc : cheb 0 t = 1 := by
    simp [cheb, Polynomial.Chebyshev.U_zero]
  have hval : evenPart e t =
      cheb 0 t + (2 * (1 - e)) * cheb 2 t +
        (1 - e) * cheb 4 t + e * cheb 10 t := by
    rw [evenPart, hc]
    ring
  rw [hval]
  refine (((h0.add h2).add h4).add h10).congr_fun fun n => ?_
  simp only [evenCoeff, add_mul, mul_assoc]

private theorem odd_row_hasSum (u v w z : ℝ) (k : ℕ) (t : ℝ) :
    HasSum (fun n => oddRow u v w z k n * cheb n t)
      ((2 * t) ^ (2 * k) * oddPart u v w z t) := by
  have h (a : ℝ) (j : ℕ) :
      HasSum (fun n => a * (walk (2 * k) j n * cheb n t))
        ((2 * t) ^ (2 * k) * (a * cheb j t)) := by
    rw [mul_left_comm ((2 * t) ^ (2 * k)) a (cheb j t)]
    exact (walk_hasSum (2 * k) j t).mul_left a
  simp only [oddPart, mul_add]
  refine ((((h u 1).add (h v 3)).add (h w 5)).add (h z 9)).congr_fun fun n => ?_
  simp only [oddRow, add_mul, mul_assoc]

theorem kernel_row_hasSum (e u v w z c : ℝ) (k : ℕ) (t : ℝ) :
    HasSum (fun n => kernelMatrix e u v w z c k n * cheb n t)
      (kernelEval e u v w z c k t) := by
  have he := (even_coeff_hasSum e t).mul_left (delta 0 k)
  have ho := (odd_row_hasSum u v w z k t).mul_left (taylor c k)
  rw [kernelEval]
  refine (he.add ho).congr_fun fun n => ?_
  simp only [kernelMatrix, add_mul, mul_assoc]

private theorem exp_series_hasSum (x : ℝ) :
    HasSum (fun k : ℕ => x ^ k / (Nat.factorial k : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact (Real.summable_pow_div_factorial x).hasSum

theorem kernel_outer_hasSum (e u v w z c t : ℝ) :
    HasSum (fun k => kernelEval e u v w z c k t)
      (candidate e u v w z c t) := by
  have he := delta_hasSum 0 (fun _ => evenPart e t)
  have ho := (exp_series_hasSum (c * t ^ 2)).mul_left
    (Real.exp (-c) * oddPart u v w z t)
  have hval :
      (Real.exp (-c) * oddPart u v w z t) * Real.exp (c * t ^ 2) =
        oddPart u v w z t * Real.exp (c * (t ^ 2 - 1)) := by
    rw [show c * (t ^ 2 - 1) = -c + c * t ^ 2 by ring, Real.exp_add]
    ring
  have hscale : (c / 4) * (2 * t) ^ 2 = c * t ^ 2 := by
    ring
  rw [candidate, ← hval]
  refine (he.add ho).congr_fun fun k => ?_
  unfold kernelEval taylor
  rw [pow_mul (2 * t) 2 k, ← hscale, mul_pow (c / 4) ((2 * t) ^ 2) k]
  ring

end ShellRigidity
