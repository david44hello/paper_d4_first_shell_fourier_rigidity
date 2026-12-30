-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Kernels

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

private lemma evalTwo (t : ℝ) : (2 : Polynomial ℝ).eval t = 2 := by
  rw [show (2 : Polynomial ℝ) = 1 + 1 by ring,
    Polynomial.eval_add, Polynomial.eval_one] <;> ring

private lemma uStep (n : ℕ) (t : ℝ) :
    cheb (n + 2) t = 2 * t * cheb (n + 1) t - cheb n t := by
  simp only [cheb, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  rw [Polynomial.Chebyshev.U_add_two]
  simp [Polynomial.eval_mul, Polynomial.eval_sub, evalTwo] <;> ring

private lemma u₀ (t : ℝ) : cheb 0 t = 1 := by
  simp [cheb, Polynomial.Chebyshev.U_zero]

private lemma u₁ (t : ℝ) : cheb 1 t = 2*t := by
  change (Polynomial.Chebyshev.U ℝ 1).eval t = 2*t
  rw [Polynomial.Chebyshev.U_one]
  simp [Polynomial.eval_mul, evalTwo] <;> ring

private lemma u₂ (t : ℝ) : cheb 2 t = 4*t^2-1 := by
  rw [uStep 0, u₁, u₀]
  ring

private lemma u₃ (t : ℝ) : cheb 3 t = 2*t*(4*t^2-2) := by
  rw [uStep 1, u₂, u₁]
  ring

private lemma u₄ (t : ℝ) :
    cheb 4 t = (4*t^2)^2 - 3*(4*t^2) + 1 := by
  rw [uStep 2, u₃, u₂]
  ring

private lemma u₅ (t : ℝ) :
    cheb 5 t = 2*t*(4*t^2-1)*(4*t^2-3) := by
  rw [uStep 3, u₄, u₃]
  ring

private lemma u₆ (t : ℝ) :
    cheb 6 t = (4*t^2)^3 - 5*(4*t^2)^2 + 6*(4*t^2) - 1 := by
  rw [uStep 4, u₅, u₄]
  ring

private lemma u₇ (t : ℝ) :
    cheb 7 t = 2*t*((4*t^2)^3 - 6*(4*t^2)^2 + 10*(4*t^2) - 4) := by
  rw [uStep 5, u₆, u₅]
  ring

private lemma u₈ (t : ℝ) :
    cheb 8 t = (4*t^2)^4 - 7*(4*t^2)^3 + 15*(4*t^2)^2 - 10*(4*t^2) + 1 := by
  rw [uStep 6, u₇, u₆]
  ring

private lemma u₉ (t : ℝ) :
    cheb 9 t = 2*t*((4*t^2-1)*pPoly (4*t^2)-1) := by
  rw [uStep 7, u₈, u₇, pPoly]
  ring

private lemma u₁₀ (t : ℝ) :
    cheb 10 t = (4*t^2)*(4*t^2-1)*qPoly (4*t^2)-1 := by
  rw [uStep 8, u₉, u₈, pPoly, qPoly]
  ring

theorem even_id (e t : ℝ) :
    evenPart e t = (4*t^2)*(4*t^2-1)*(1-e+e*qPoly (4*t^2)) := by
  rw [evenPart, u₂, u₄, u₁₀]
  ring

theorem low_id (a t : ℝ) :
    lowOdd a t = lowScale a * (2*t) * (4*t^2-1) * (pPoly (4*t^2)-pPoly a) := by
  simp only [lowOdd, oddPart, u₁, u₃, u₉, zero_mul, add_zero]
  ring

theorem high_id (a t : ℝ) :
    highOdd a t = highScale a * (2*t) * (4*t^2-1) * (4*t^2-a) := by
  simp only [highOdd, oddPart, u₁, u₃, u₅, zero_mul, add_zero]
  ring

theorem small_id (t : ℝ) :
    oddPart 2 2 0 0 t = 4*t*(4*t^2-1) := by
  simp only [oddPart, u₁, u₃, zero_mul, add_zero]
  ring

theorem odd_neg (u v w z t : ℝ) :
    oddPart u v w z (-t) = -oddPart u v w z t := by
  have hs : (-t)^2 = t^2 := by ring
  simp only [oddPart, u₁, u₃, u₅, u₉, hs]
  ring

theorem odd_one (u v w z : ℝ) :
    oddPart u v w z 1 = 2*u+4*v+6*w+10*z := by
  rw [oddPart, u₁, u₃, u₅, u₉, pPoly]
  ring

end ShellRigidity
