-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Kernels
public import ShellRigidity.ChebIdentities

@[expose] public section
noncomputable section

namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

private theorem small_candidate (c t : ℝ) :
    candidate 0 2 2 0 0 c t =
      4 * t * (4 * t^2 - 1) * (t + Real.exp (c * (t^2 - 1))) := by
  rw [candidate, even_id, small_id]
  ring

private theorem extra_exponent {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    ∃ c : ℝ, 0 < c ∧ Real.exp (c * ((-x)^2 - 1)) = x := by
  have hd : 0 < 1 - x^2 := by
    nlinarith [mul_lt_mul_of_pos_left hx' hx]
  refine ⟨-Real.log x / (1 - x^2),
    div_pos (neg_pos.mpr (Real.log_neg hx hx')) hd, ?_⟩
  have he : (-x)^2 - 1 = -(1 - x^2) := by ring
  rw [he, mul_neg, div_mul_cancel₀ _ hd.ne', neg_neg, Real.exp_log hx]

theorem extra_zero {b : ℝ} (hb : 3 < b) (hb' : b < 4) :
    vanishing {1, 2, 3, 4, b} := by
  obtain ⟨c, hc, he⟩ :=
    extra_exponent (x := b / 2 - 1) (by linarith) (by linarith)
  refine ⟨0, 2, 2, 0, 0, c, by norm_num [valid], hc, ?_⟩
  intro s hs
  rw [small_candidate]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
  rcases hs with rfl | rfl | rfl | rfl | hs
  · norm_num
  · norm_num
  · norm_num
  · norm_num [Real.exp_zero]
  · rw [hs, show 1 - b / 2 = -(b / 2 - 1) by ring, he,
      neg_add_cancel, mul_zero]

private theorem vanishing_subset {A B : Set ℝ} (hB : vanishing B)
    (hAB : A ⊆ B) : vanishing A := by
  obtain ⟨e, u, v, w, z, c, hv, hc, hzero⟩ := hB
  exact ⟨e, u, v, w, z, c, hv, hc, fun s hs => hzero s (hAB hs)⟩

private theorem half_radii_subset :
    ({1, 3 / 2, 2, 5 / 2, 3, 7 / 2, 4} : Set ℝ) ⊆
      radii (1 / 4) (9 / 4) := by
  have ha : Real.sqrt (1 / 4) = 1 / 2 := by
    rw [show (1 : ℝ) / 4 = (1 / 2)^2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hd : Real.sqrt (9 / 4) = 3 / 2 := by
    rw [show (9 : ℝ) / 4 = (3 / 2)^2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  intro s hs
  simp only [radii, ha, hd, Set.mem_insert_iff, Set.mem_singleton_iff,
    show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num,
    show (2 : ℝ) + 1 / 2 = 5 / 2 by norm_num,
    show (2 : ℝ) + 3 / 2 = 7 / 2 by norm_num] at hs ⊢
  tauto

private theorem symmetric_radii_subset (b : ℝ) :
    ({1, 2, 3, 4, b} : Set ℝ) ⊆ radii ((2 - b)^2) 4 := by
  intro s hs
  simp only [radii, Set.mem_insert_iff, Set.mem_singleton_iff,
    Real.sqrt_sq_eq_abs] at hs ⊢
  rcases le_total b 2 with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),
      show 2 - (2 - b) = b by ring]
    tauto
  · rw [abs_of_nonpos (sub_nonpos.mpr h),
      show 2 + -(2 - b) = b by ring]
    tauto

private theorem symmetric_rectangle {b : ℝ} (hb : 1 ≤ b) (hb' : b ≤ 3) :
    rectangle ((2 - b)^2) 4 := by
  refine Or.inr ⟨sq_nonneg _, ?_, by norm_num, le_rfl⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hb')]

theorem reduce_prescribed
    (hr : ∀ a d, rectangle a d → vanishing (radii a d))
    {A : Set ℝ} (ha : prescribed A) : vanishing A := by
  rcases ha with rfl | ⟨b, hb, rfl⟩ | ⟨a, d, had, rfl⟩
  · exact vanishing_subset
      (hr (1 / 4) (9 / 4) (by norm_num [rectangle])) half_radii_subset
  · rcases hb with ⟨hb₁, hb₄⟩
    rcases le_or_gt b 3 with hb₃ | hb₃
    · exact vanishing_subset
        (hr _ _ (symmetric_rectangle hb₁ hb₃)) (symmetric_radii_subset b)
    · rcases lt_or_eq_of_le hb₄ with hb₄ | rfl
      · exact extra_zero hb₃ hb₄
      · refine vanishing_subset (hr 0 4 (by norm_num [rectangle])) ?_
        intro s hs
        simp only [radii, Set.mem_insert_iff, Set.mem_singleton_iff] at hs ⊢
        tauto
  · exact hr a d had

end ShellRigidity
