-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.KernelTheorem
public import ShellRigidity.ChebyshevSteps

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem example_admissible :
    admissible (fun t => 1 + cheb 2 t + cheb 4 t + 15 * t * Real.exp (t^2 - 1)) := by
  let h : ℝ → ℝ := fun t =>
    1 + cheb 2 t + cheb 4 t + 15 * t * Real.exp (t^2 - 1)
  change admissible h
  have hh (t : ℝ) :
      h t = candidate 0 (15 / 2) 0 0 0 1 t - cheb 2 t := by
    simp only [h, candidate, evenPart, oddPart, cheb_one, one_mul]
    ring
  have h₂ (t : ℝ) : cheb 2 t = 4 * t ^ 2 - 1 := by
    rw [cheb_add_two 0, cheb_one, cheb_zero]
    ring
  let D (k n : ℕ) : ℝ :=
    delta 0 k * (delta 0 n + delta 2 n + delta 4 n) +
      taylor 1 k * ((15 / 2) * walk (2 * k) 1 n)
  let G (k : ℕ) (t : ℝ) : ℝ :=
    kernelEval 0 (15 / 2) 0 0 0 1 k t - delta 0 k * cheb 2 t
  have hd (j n : ℕ) : 0 ≤ delta j n := by
    unfold delta
    split <;> norm_num
  have ht (k : ℕ) : 0 < taylor 1 k :=
    kernelMatrix.taylor_pos one_pos k
  have hu : (0 : ℝ) < 15 / 2 := by norm_num
  have he (k n : ℕ) :
      0 ≤ delta 0 k * (delta 0 n + delta 2 n + delta 4 n) :=
    mul_nonneg (hd 0 k) (add_nonneg (add_nonneg (hd 0 n) (hd 2 n)) (hd 4 n))
  have ho (k n : ℕ) :
      0 ≤ taylor 1 k * ((15 / 2) * walk (2 * k) 1 n) :=
    mul_nonneg (ht k).le (mul_nonneg hu.le (walk_nonneg (2 * k) 1 n))
  have hD (k n : ℕ) : 0 ≤ D k n :=
    add_nonneg (he k n) (ho k n)
  have hrow (k : ℕ) (t : ℝ) :
      HasSum (fun n => D k n * cheb n t) (G k t) := by
    have hsub := (delta_hasSum 2 (fun n => cheb n t)).mul_left (delta 0 k)
    refine ((kernel_row_hasSum 0 (15 / 2) 0 0 0 1 k t).sub hsub).congr_fun
      fun n => ?_
    simp only [D, kernelMatrix, evenCoeff, oddRow]
    ring
  have houter (t : ℝ) : HasSum (fun k => G k t) (h t) := by
    rw [hh t]
    exact (kernel_outer_hasSum 0 (15 / 2) 0 0 0 1 t).sub
      (delta_hasSum 0 (fun _ => cheb 2 t))
  obtain ⟨hs, hgeom, heval⟩ :=
    cheb_matrix_hasSum D G h hD hrow houter
  refine ⟨?_, ?_, fun n => ∑' k, D k n, ?_, smooth_expansion hgeom heval⟩
  · obtain ⟨g, hg, hgReal⟩ := candidate_entire 0 (15 / 2) 0 0 0 1
    refine ⟨fun x => g x - (((4 : ℝ) : ℂ) * x ^ 2 - 1), ?_, ?_⟩
    · fun_prop
    · intro t
      change g t - (((4 : ℝ) : ℂ) * (t : ℂ) ^ 2 - 1) = (h t : ℂ)
      rw [hgReal t, hh t, h₂ t]
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_one]
  · dsimp only [h]
    rw [cheb_add_two 2, cheb_add_two 1]
    norm_num [h₂, cheb_one, Real.exp_zero]
  · have hentry (k n : ℕ) : D k n ≤ ∑' i, D i n :=
      (hs n).le_tsum k (fun i _ => hD i n)
    have heven (n : ℕ) :
        delta 0 n + delta 2 n + delta 4 n ≤ ∑' k, D k n := by
      refine le_trans ?_ (hentry 0 n)
      dsimp only [D]
      rw [show delta 0 0 = 1 by simp [delta], one_mul]
      exact le_add_of_nonneg_right (ho 0 n)
    have hzero (k : ℕ) : D k 0 = delta 0 k := by
      have hw : walk (2 * k) 1 0 = 0 := walk_even_odd_zero k 0
      norm_num [D, delta, hw]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa only [hzero, mul_one] using
        (delta_hasSum 0 (fun _ => (1 : ℝ))).tsum_eq
    · intro n
      exact tsum_nonneg (fun k => hD k n)
    · refine lt_of_lt_of_le ?_ (heven 2)
      norm_num [delta]
    · refine lt_of_lt_of_le ?_ (heven 4)
      norm_num [delta]
    · rintro n ⟨k, rfl⟩
      refine lt_of_lt_of_le ?_ (hentry k (2 * k + 1))
      exact add_pos_of_nonneg_of_pos (he k (2 * k + 1))
        (mul_pos (ht k) (mul_pos hu (walk_even_one_pos k)))

end ShellRigidity
