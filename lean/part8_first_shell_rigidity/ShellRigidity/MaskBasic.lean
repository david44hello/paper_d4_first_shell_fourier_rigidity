-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Claims

@[expose] public section
noncomputable section

namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem mask_basic {A : Set ℝ} (h : prescribed A) :
    Continuous (defect A) ∧ HasCompactSupport (defect A) ∧
      (∀ x, 0 ≤ defect A x) ∧
      ∀ x, defect A x = 0 ↔ (‖x‖ ^ 2 ∈ Set.Icc (1 : ℝ) 4 → ‖x‖ ^ 2 ∈ A) := by
  obtain ⟨hfin, h1, h4⟩ : A.Finite ∧ (1 : ℝ) ∈ A ∧ (4 : ℝ) ∈ A := by
    rcases h with rfl | ⟨b, _, rfl⟩ | ⟨a, d, _, rfl⟩
    · simp
    · simp
    · simp [radii]
  have hne : A.Nonempty := ⟨1, h1⟩
  have hclosed : IsClosed A := hfin.isClosed
  have heq : defect A = fun x : E4 =>
      (Metric.infDist (min 4 (max 1 (‖x‖ ^ 2))) A) ^ 2 := by
    funext x
    unfold defect
    by_cases hx : ‖x‖ ^ 2 ∈ Set.Icc (1 : ℝ) 4
    · rw [if_pos hx, max_eq_right hx.1, min_eq_right hx.2]
    rw [if_neg hx]
    rcases le_total (‖x‖ ^ 2) 1 with hlo | hlo
    · rw [max_eq_left hlo, min_eq_right (by norm_num : (1 : ℝ) ≤ 4),
        Metric.infDist_zero_of_mem h1, zero_pow two_ne_zero]
    · have hhi : 4 < ‖x‖ ^ 2 := lt_of_not_ge fun hu => hx ⟨hlo, hu⟩
      rw [max_eq_right hlo, min_eq_left hhi.le,
        Metric.infDist_zero_of_mem h4, zero_pow two_ne_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hc : Continuous (fun x : E4 => min (4 : ℝ) (max 1 (‖x‖ ^ 2))) :=
      continuous_const.min (continuous_const.max (continuous_id.norm.pow 2))
    rw [heq]
    exact ((Metric.continuous_infDist_pt A).comp hc).pow 2
  · refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : E4) 2) ?_
    intro x hx
    change defect A x ≠ 0 at hx
    have hi : ‖x‖ ^ 2 ∈ Set.Icc (1 : ℝ) 4 := by
      by_contra hout
      exact hx (by rw [defect, if_neg hout])
    rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith only [hi.2, sq_nonneg (‖x‖ - 2)]
  · intro x
    rw [heq]
    exact sq_nonneg _
  · intro x
    constructor
    · intro hz hi
      rw [defect, if_pos hi] at hz
      by_contra hout
      have hpos : 0 < Metric.infDist (‖x‖ ^ 2) A :=
        (hclosed.notMem_iff_infDist_pos hne).mp hout
      exact (sq_pos_of_pos hpos).ne' hz
    · intro hx
      by_cases hi : ‖x‖ ^ 2 ∈ Set.Icc (1 : ℝ) 4
      · rw [defect, if_pos hi, Metric.infDist_zero_of_mem (hx hi),
          zero_pow two_ne_zero]
      · rw [defect, if_neg hi]

end ShellRigidity
