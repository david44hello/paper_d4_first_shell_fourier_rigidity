-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs

@[expose] public section
noncomputable section

namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem D4_of_roots (G : AddSubgroup E4) (hg : D4Roots ⊆ (G : Set E4)) :
    D4 ⊆ (G : Set E4) := by
  let v (a b c d : ℤ) : E4 :=
    WithLp.toLp 2 ![(a : ℝ), (b : ℝ), (c : ℝ), (d : ℝ)]
  have root (a b c d m : ℤ) (hs : a + b + c + d = m + m)
      (hn : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 2) : v a b c d ∈ G := by
    apply hg
    refine ⟨⟨![a, b, c, d], ?_, m, ?_⟩, ?_⟩
    · intro i
      fin_cases i <;> simp [v]
    · simpa [Fin.sum_univ_four] using hs
    · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      change ‖(a : ℝ)‖ ^ 2 + ‖(b : ℝ)‖ ^ 2 + ‖(c : ℝ)‖ ^ 2 + ‖(d : ℝ)‖ ^ 2 = 2
      simp only [Real.norm_eq_abs, sq_abs]
      exact_mod_cast hn
  have h₀ := root 1 0 0 (-1) 0 (by norm_num) (by norm_num)
  have h₁ := root 0 1 0 (-1) 0 (by norm_num) (by norm_num)
  have h₂ := root 0 0 1 (-1) 0 (by norm_num) (by norm_num)
  have h₃ := root 1 0 0 1 1 (by norm_num) (by norm_num)
  rintro x ⟨z, hz, k, hk⟩
  rw [Fin.sum_univ_four] at hk
  have hk' : (z 0 : ℝ) + (z 1 : ℝ) + (z 2 : ℝ) + (z 3 : ℝ) =
      (k : ℝ) + (k : ℝ) := by
    exact_mod_cast hk
  have hx : x = z 0 • v 1 0 0 (-1) + z 1 • v 0 1 0 (-1) +
      z 2 • v 0 0 1 (-1) + k • (v 1 0 0 1 - v 1 0 0 (-1)) := by
    ext i
    rw [hz i]
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, zsmul_eq_mul]
    fin_cases i <;> norm_num [v] <;> linarith only [hk']
  rw [hx]
  refine G.add_mem (G.add_mem (G.add_mem ?_ ?_) ?_) ?_
  · apply G.zsmul_mem
    exact h₀
  · apply G.zsmul_mem
    exact h₁
  · apply G.zsmul_mem
    exact h₂
  · apply G.zsmul_mem
    exact G.sub_mem h₃ h₀

end ShellRigidity
