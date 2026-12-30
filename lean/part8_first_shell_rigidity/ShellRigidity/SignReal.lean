-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.SignSetup

@[expose] public section
noncomputable section

namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap
open scoped InnerProductSpace

set_option autoImplicit false

theorem sign_real {X : CountingMeasure} {o p : E4}
    (ho : X.mult o ≠ 0) (hp : X.mult p ≠ 0) (v : phaseGroup X) :
    (signAt o p v = -1 ∨ signAt o p v = 1) ∧
      phase v p = phase v o * (signAt o p v : ℂ) := by
  have hadd (x y : E4) : phase v (x + y) = phase v x * phase v y := by
    unfold phase
    rw [inner_add_right, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
  have hsq : phase v (p - o) ^ 2 = 1 := by
    obtain ⟨k, hk⟩ := v.property p o hp ho
    rw [two_smul] at hk
    rw [sq, ← hadd, phase, hk, Complex.exp_eq_one_iff]
    refine ⟨k, ?_⟩
    push_cast
    ring
  have hroots : (phase v (p - o) - (-1)) * (phase v (p - o) - 1) = 0 := by
    calc
      _ = phase v (p - o) ^ 2 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr hsq
  rw [mul_eq_zero, sub_eq_zero, sub_eq_zero] at hroots
  have hphase : phase v p = phase v o * phase v (p - o) := by
    rw [← hadd, add_comm o, sub_add_cancel]
  rw [hphase]
  rcases hroots with h | h <;> simp [signAt, h]

theorem sign_add {X : CountingMeasure} {o p : E4}
    (ho : X.mult o ≠ 0) (hp : X.mult p ≠ 0) (v w : phaseGroup X) :
    signAt o p ((v + w : phaseGroup X) : E4) = signAt o p v * signAt o p w := by
  have hadd (x : E4) :
      phase ((v + w : phaseGroup X) : E4) x = phase v x * phase w x := by
    change phase ((v : E4) + (w : E4)) x = _
    unfold phase
    rw [inner_add_left, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
  have hne : phase ((v + w : phaseGroup X) : E4) o ≠ 0 :=
    Complex.exp_ne_zero _
  apply Complex.ofReal_injective
  apply mul_left_cancel₀ hne
  rw [← (sign_real ho hp (v + w)).2, hadd p, hadd o,
    (sign_real ho hp v).2, (sign_real ho hp w).2, Complex.ofReal_mul]
  ring

end ShellRigidity
