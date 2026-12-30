-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Energy
public import ShellRigidity.OrthogonalSpan
public import ShellRigidity.SignReal

@[expose] public section

noncomputable section

namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.UnitGapBasics FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap
open scoped InnerProductSpace

set_option autoImplicit false

theorem phase_separation {X : CountingMeasure} (hx : X.UnitGap)
    {v : E4} (hv : v ∈ phaseGroup X) (hne : v ≠ 0) :
    1 / 2 ≤ ‖v‖ := by
  apply le_of_not_gt
  intro hsmall
  have hn : (2 : ℝ) • v ≠ 0 :=
    smul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hne
  have hl : ‖(2 : ℝ) • v‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  obtain ⟨o, ho⟩ := has_site hx
  obtain ⟨T, hT, hgap⟩ :=
    ((eventually_ge_atTop (1 : ℝ)).and (sign_gap hx o hn hl)).exists
  have hzero : HasSum (weight X T) 0 := by
    refine hgap.congr_fun fun p => ?_
    by_cases hp : X.mult p = 0
    · simp [weight, hp]
    · obtain ⟨k, hk⟩ := hv p o hp ho
      rw [real_inner_smul_right] at hk
      have hphase : phase ((2 : ℝ) • v) (p - o) = 1 := by
        rw [phase, real_inner_smul_left, hk, Complex.exp_eq_one_iff]
        refine ⟨k, ?_⟩
        push_cast
        ring
      simp [signAt, hphase]
  exact zero_ne_one (hzero.unique (weight_sum hx hT))

end ShellRigidity

end

end
