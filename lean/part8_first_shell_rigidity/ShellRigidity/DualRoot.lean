-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs

@[expose] public section
noncomputable section

namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap
open scoped InnerProductSpace Matrix

set_option autoImplicit false

set_option maxHeartbeats 800000 in
theorem dual_of_roots :
    ∃ R : E4 ≃ₗᵢ[ℝ] E4, ∀ x : E4,
      (∀ v ∈ D4Roots, ∃ k : ℤ,
        ⟪x, (1 / Real.sqrt 2 : ℝ) • v⟫_ℝ = (k : ℝ)) →
      R x ∈ D4 := by
  let c : ℝ := 1 / Real.sqrt 2
  have hc : 2 * c ^ 2 = 1 := by
    dsimp only [c]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  let f : E4 → E4 := fun x =>
    WithLp.toLp 2 ![c * (x 0 + x 1), c * (x 0 - x 1),
      c * (x 2 + x 3), c * (x 2 - x 3)]
  have hinv : Function.Involutive f := by
    intro x
    have h : f (f x) = (2 * c ^ 2) • x := by
      ext i
      fin_cases i <;> simp [f, PiLp.smul_apply, smul_eq_mul] <;> ring
    rw [hc, one_smul] at h
    exact h
  let L : E4 ≃ₗ[ℝ] E4 :=
    { toFun := f
      invFun := f
      left_inv := hinv
      right_inv := hinv
      map_add' := by
        intro x y
        ext i
        fin_cases i <;> simp [f, PiLp.add_apply] <;> ring
      map_smul' := by
        intro a x
        ext i
        fin_cases i <;> simp [f, PiLp.smul_apply, smul_eq_mul] <;> ring }
  have hnorm (x : E4) : ‖f x‖ = ‖x‖ := by
    have hsq : ‖f x‖ ^ 2 = (2 * c ^ 2) * ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_four]
      simp only [Real.norm_eq_abs, sq_abs]
      simp [f]
      ring
    rw [hc, one_mul] at hsq
    rw [← Real.sqrt_sq (norm_nonneg (f x)), hsq, Real.sqrt_sq (norm_nonneg x)]
  refine ⟨LinearIsometryEquiv.mk L hnorm, ?_⟩
  intro x hx
  change f x ∈ D4
  have hpair (a b d e : ℤ) (he : Even (a + b + d + e))
      (hs : a ^ 2 + b ^ 2 + d ^ 2 + e ^ 2 = 2) :
      ∃ k : ℤ, c * ((a : ℝ) * x 0 + (b : ℝ) * x 1 +
        (d : ℝ) * x 2 + (e : ℝ) * x 3) = (k : ℝ) := by
    have hr : intVec ![a, b, d, e] ∈ D4Roots := by
      refine ⟨⟨![a, b, d, e], fun _ => rfl, ?_⟩, ?_⟩
      · rw [Fin.sum_univ_four]
        exact he
      · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp only [Real.norm_eq_abs, sq_abs]
        change (a : ℝ) ^ 2 + (b : ℝ) ^ 2 + (d : ℝ) ^ 2 + (e : ℝ) ^ 2 = 2
        exact_mod_cast hs
    obtain ⟨k, hk⟩ := hx _ hr
    refine ⟨k, ?_⟩
    rw [← hk, real_inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_four]
    simp [c, intVec, star_trivial] <;> ring
  have hcoord (i : Fin 4) : ∃ k : ℤ, f x i = (k : ℝ) := by
    fin_cases i
    · simpa [f] using hpair 1 1 0 0 ⟨1, by norm_num⟩ (by norm_num)
    · simpa [f, sub_eq_add_neg] using
        hpair 1 (-1) 0 0 ⟨0, by norm_num⟩ (by norm_num)
    · simpa [f] using hpair 0 0 1 1 ⟨1, by norm_num⟩ (by norm_num)
    · simpa [f, sub_eq_add_neg] using
        hpair 0 0 1 (-1) ⟨0, by norm_num⟩ (by norm_num)
  choose z hz using hcoord
  obtain ⟨m, hm⟩ : ∃ k : ℤ, c * (x 0 + x 2) = (k : ℝ) := by
    simpa using hpair 1 0 1 0 ⟨1, by norm_num⟩ (by norm_num)
  refine ⟨z, hz, m, ?_⟩
  rw [Fin.sum_univ_four]
  have hsum : (z 0 : ℝ) + (z 1 : ℝ) + (z 2 : ℝ) + (z 3 : ℝ) =
      (m : ℝ) + (m : ℝ) := by
    rw [← hz 0, ← hz 1, ← hz 2, ← hz 3, ← hm]
    simp [f]
    ring
  exact_mod_cast hsum

end ShellRigidity
