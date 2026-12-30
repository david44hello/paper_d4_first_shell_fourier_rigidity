-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.CauchyIntegral
public import FirstShell.Defs
public import ShellRigidity.Weak

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap
open scoped InnerProductSpace
open FourierTransform

set_option autoImplicit false

theorem exp_quotient :
    ∃ E : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) E ∧
      ∀ z : ℂ, Complex.exp z - 1 = z * E z := by
  let F (n : ℕ) (z : ℂ) : ℂ :=
    z ^ (n + 1) / ((n + 2).factorial : ℂ)
  let D (n : ℕ) (z : ℂ) : ℂ :=
    ((n + 1 : ℕ) : ℂ) * z ^ n / ((n + 2).factorial : ℂ)
  let E (z : ℂ) : ℂ := 1 + ∑' n : ℕ, F n z
  have hfac (n : ℕ) :
      ((n + 1).factorial : ℝ) ≤ ((n + 2).factorial : ℝ) := by
    rw [Nat.factorial_succ (n + 1), Nat.cast_mul]
    apply le_mul_of_one_le_left (by positivity)
    exact_mod_cast (show 1 ≤ n + 1 + 1 by omega)
  have hdiff : Differentiable ℂ E := by
    intro z
    let R : ℝ := ‖z‖ + 1
    have hz : z ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_add_of_pos_right _ zero_lt_one
    have hopen : IsOpen (Metric.ball (0 : ℂ) R) := Metric.isOpen_ball
    have hconn : IsPreconnected (Metric.ball (0 : ℂ) R) :=
      (convex_ball (0 : ℂ) R).isPreconnected
    have hd : ∀ n : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) R,
        HasDerivAt (F n) (D n w) w := by
      intro n w _
      simpa [F, D] using
        ((hasDerivAt_id w).pow (n + 1)).div_const ((n + 2).factorial : ℂ)
    have hu : Summable (fun n : ℕ => R ^ n / (n.factorial : ℝ)) :=
      Real.summable_pow_div_factorial R
    have hbound : ∀ n : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) R,
        ‖D n w‖ ≤ R ^ n / (n.factorial : ℝ) := by
      intro n w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      simp only [D, norm_div, norm_mul, norm_pow, Complex.norm_natCast]
      calc
        _ ≤ ((n + 1 : ℕ) : ℝ) * ‖w‖ ^ n / ((n + 1).factorial : ℝ) :=
          div_le_div_of_nonneg_left (by positivity)
            (Nat.cast_pos.mpr (Nat.factorial_pos (n + 1))) (hfac n)
        _ = ‖w‖ ^ n / (n.factorial : ℝ) := by
          rw [Nat.factorial_succ n, Nat.cast_mul]
          field_simp
        _ ≤ R ^ n / (n.factorial : ℝ) :=
          div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg w) hw.le n) (by positivity)
    have hshift : Summable (fun n : ℕ =>
        ‖z‖ ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
      have hinj : Function.Injective (fun n : ℕ => n + 1) :=
        fun _ _ h => Nat.add_right_cancel h
      exact (Real.summable_pow_div_factorial ‖z‖).comp_injective hinj
    have hs : Summable (fun n : ℕ => F n z) := by
      refine Summable.of_norm_bounded hshift fun n => ?_
      simp only [F, norm_div, norm_pow, Complex.norm_natCast]
      exact div_le_div_of_nonneg_left (by positivity)
        (Nat.cast_pos.mpr (Nat.factorial_pos (n + 1))) (hfac n)
    have hseries : HasDerivAt (fun w : ℂ => ∑' n : ℕ, F n w)
        (∑' n : ℕ, D n z) z := by
      apply hasDerivAt_tsum_of_isPreconnected
      all_goals
        first
        | exact hu
        | exact hopen
        | exact hconn
        | exact hd
        | exact hbound
        | exact hz
        | exact hs
    exact (hseries.const_add (1 : ℂ)).differentiableAt
  refine ⟨E, ?_, ?_⟩
  · have hc : ContDiff ℂ (⊤ : ℕ∞) E := by
      apply hdiff.contDiff
    first
    | exact hc.restrictScalars ℝ
    | exact hc.restrict_scalars ℝ
  · intro z
    have hs : Summable (fun n : ℕ => z ^ n / (n.factorial : ℂ)) := by
      apply Summable.of_norm
      simpa only [norm_div, norm_pow, Complex.norm_natCast] using
        Real.summable_pow_div_factorial ‖z‖
    have hhead : (∑ n ∈ Finset.range 2, z ^ n / (n.factorial : ℂ)) =
        1 + z := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have htail : (∑' n : ℕ, z ^ (n + 2) / ((n + 2).factorial : ℂ)) =
        z * ∑' n : ℕ, F n z := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n => ?_
      dsimp only [F]
      rw [pow_succ z (n + 1), mul_comm (z ^ (n + 1)) z, mul_div_assoc]
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    dsimp only
    rw [← hs.sum_add_tsum_nat_add 2, hhead, htail]
    dsimp only [E]
    ring

theorem lifted_divide {χ : Test} (hχ : annular χ) (x : E4) :
    ∃ g : Test, ∀ u : E4,
      lifted χ x u - translated χ x u = (1 - (‖u‖ : ℂ) ^ 2) * g u := by
  obtain ⟨E, hE, hEq⟩ := exp_quotient
  let a (u : E4) : ℂ :=
    ((2 * Real.pi * ⟪x, u⟫_ℝ : ℝ) : ℂ) * Complex.I
  let r (u : E4) : ℂ := (‖u‖ : ℂ)
  let z (u : E4) : ℂ := a u / (r u * (1 + r u))
  let G (u : E4) : ℂ :=
    χ u * (Complex.exp (a u) * z u * E ((1 - r u ^ 2) * z u))
  have ha : ContDiff ℝ (⊤ : ℕ∞) a :=
    (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (innerSL ℝ x).contDiff)).mul contDiff_const
  have hexp : ContDiff ℝ (⊤ : ℕ∞) (fun u : E4 => Complex.exp (a u)) :=
    Complex.contDiff_exp.comp ha
  have hr0 (u : E4) (hu : u ≠ 0) : r u ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu)
  have hr1 (u : E4) : 1 + r u ≠ 0 := by
    change (1 : ℂ) + (‖u‖ : ℂ) ≠ 0
    rw [← Complex.ofReal_one, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hG : ContDiff ℝ (⊤ : ℕ∞) G := by
    rw [contDiff_iff_contDiffAt]
    intro u
    by_cases hu : u = 0
    · subst u
      have he : G =ᶠ[𝓝 (0 : E4)] (fun _ => (0 : ℂ)) := by
        filter_upwards [Metric.ball_mem_nhds (0 : E4)
          (by norm_num : (0 : ℝ) < 1 / 2)] with v hv
        rw [Metric.mem_ball, dist_zero_right] at hv
        simp only [G, hχ.2.1 v hv.le, zero_mul]
      have hzero : ContDiffAt ℝ (⊤ : ℕ∞) (fun _ : E4 => (0 : ℂ)) 0 :=
        contDiffAt_const
      exact hzero.congr_of_eventuallyEq he
    · have hi : ContDiffAt ℝ (⊤ : ℕ∞) (fun v : E4 => v) u :=
        contDiffAt_id
      have hn : ContDiffAt ℝ (⊤ : ℕ∞) (fun v : E4 => ‖v‖) u :=
        hi.norm ℝ hu
      have hr : ContDiffAt ℝ (⊤ : ℕ∞) r u :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp u hn
      have hden : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun v : E4 => r v * (1 + r v)) u :=
        hr.mul (contDiffAt_const.add hr)
      have hz : ContDiffAt ℝ (⊤ : ℕ∞) z u := by
        simp only [z, div_eq_mul_inv]
        exact ha.contDiffAt.mul (hden.inv (mul_ne_zero (hr0 u hu) (hr1 u)))
      have harg : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun v : E4 => (1 - r v ^ 2) * z v) u :=
        (contDiffAt_const.sub (hr.pow 2)).mul hz
      exact χ.smooth'.contDiffAt.mul
        ((hexp.contDiffAt.mul hz).mul (hE.contDiffAt.comp u harg))
  have hGc : HasCompactSupport G := hχ.1.mul_right
  have hphase (u : E4) : phase u x = Complex.exp (a u) := by
    simp only [phase, a, real_inner_comm u x]
  have hscale (u : E4) : a (radialUnit u) = (r u)⁻¹ * a u := by
    simp only [a, radialUnit, r, real_inner_smul_right,
      Complex.ofReal_mul, Complex.ofReal_inv]
    ring
  have harg (u : E4) (hu : u ≠ 0) :
      a (radialUnit u) = a u + (1 - r u ^ 2) * z u := by
    rw [hscale]
    dsimp only [z]
    field_simp [hr0 u hu, hr1 u] <;> ring
  refine ⟨hGc.toSchwartzMap hG, ?_⟩
  intro u
  change χ u * phase (radialUnit u) x - χ u * phase u x =
    (1 - r u ^ 2) * G u
  by_cases hu : u = 0
  · subst u
    have hzero : χ 0 = 0 := hχ.2.1 0 (by norm_num)
    simp only [G, hzero, zero_mul, sub_zero, mul_zero]
  · dsimp only [G]
    rw [hphase (radialUnit u), hphase u, harg u hu, Complex.exp_add,
      sub_eq_iff_eq_add.mp (hEq ((1 - r u ^ 2) * z u))]
    ring

end ShellRigidity

end

end
