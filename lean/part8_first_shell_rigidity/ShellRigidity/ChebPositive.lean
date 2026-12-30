-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Waves
public import ShellRigidity.Solid

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap
open scoped InnerProductSpace FourierTransform ComplexConjugate

set_option autoImplicit false

theorem cheb_positive {ι : Type} [Fintype ι] (j : ℕ) (u : ι → E4)
    (c : ι → ℂ) (hu : ∀ i, ‖u i‖ = 1) :
    0 ≤ waveForm (cheb j) u c := by
  have hsphere (n : ℕ) (x y : E4) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
      Solid.solidChebU n x y = cheb n ⟪x,y⟫_ℝ := by
    suffices h :
        Solid.solidChebU n x y = cheb n ⟪x,y⟫_ℝ ∧
        Solid.solidChebU (n + 1) x y = cheb (n + 1) ⟪x,y⟫_ℝ from h.1
    induction n with
    | zero =>
      constructor
      · simp [cheb, Polynomial.Chebyshev.U_zero]
      · change 2 * ⟪x,y⟫_ℝ = (Polynomial.Chebyshev.U ℝ 1).eval ⟪x,y⟫_ℝ
        rw [Polynomial.Chebyshev.U_one]
        simp [two_mul] <;> ring
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      change Solid.solidChebU (n + 2) x y = cheb (n + 2) ⟪x,y⟫_ℝ
      rw [Solid.solidChebU_add_two, ih.2, ih.1, hx, hy]
      simp only [one_pow, one_mul, cheb, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
      rw [Polynomial.Chebyshev.U_add_two]
      simp [two_mul] <;> ring
  obtain ⟨f, hf⟩ := Solid.solid_gram j
  have hkernel (i k : ι) :
      cheb j ⟪u i,u k⟫_ℝ = Solid.solidChebU j (u i) (u k) :=
    (hsphere j (u i) (u k) (hu i) (hu k)).symm
  have reorder (g : ι → ι → Fin (j + 1) → ℝ) :
      (∑ i, ∑ k, ∑ m, g i k m) = ∑ m, ∑ i, ∑ k, g i k m := by
    calc
      _ = ∑ i, ∑ m, ∑ k, g i k m := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
      _ = _ := by rw [Finset.sum_comm]
  have hreal (a : ι → ℝ) :
      0 ≤ ∑ i, ∑ k, a i * a k * cheb j ⟪u i,u k⟫_ℝ := by
    have hsquare (z : ι → ℂ) (w : ℝ) :
        (∑ i, ∑ k, a i * a k * (w * (z i * conj (z k)).re)) =
          w * ‖∑ i, (a i : ℂ) * z i‖ ^ 2 := by
      have hnorm (s : ℂ) : ‖s‖ ^ 2 = (s * conj s).re := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      rw [hnorm, map_sum, Finset.sum_mul_sum]
      simp only [Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, Complex.conj_ofReal,
        mul_mul_mul_comm (a i : ℂ) (z i) (a k : ℂ) (conj (z k)),
        ← Complex.ofReal_mul, Complex.re_ofReal_mul]
      ring
    calc
      (0 : ℝ) ≤ ∑ m : Fin (j + 1), ∑ n : Fin (j + 1),
          ((j.choose n.val : ℝ) / (j.choose m.val : ℝ)) *
            ‖∑ i, (a i : ℂ) * f m n (u i)‖ ^ 2 := by
        refine Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun n _ => ?_
        exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (sq_nonneg _)
      _ = ∑ i, ∑ k, a i * a k * cheb j ⟪u i,u k⟫_ℝ := by
        symm
        simp only [hkernel, hf, Finset.mul_sum]
        rw [reorder]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [reorder]
        refine Finset.sum_congr rfl fun n _ => ?_
        exact hsquare (fun i => f m n (u i)) _
  have hsplit (z w : ℂ) (t : ℝ) :
      (star z * w * (t : ℂ)).re =
        z.re * w.re * t + z.im * w.im * t := by
    simp [Complex.star_def, Complex.mul_re] <;> ring
  simp only [waveForm, Complex.re_sum, hsplit, Finset.sum_add_distrib]
  exact add_nonneg (hreal (fun i => (c i).re)) (hreal (fun i => (c i).im))

end ShellRigidity
