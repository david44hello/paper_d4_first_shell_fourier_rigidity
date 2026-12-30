-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Spatial

@[expose] public section
noncomputable section

namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap
open scoped InnerProductSpace

set_option autoImplicit false

theorem heat_phase (v : E4) :
    (∫ x, (heatWeight x : ℂ) * phase v x ∂volume) = (heatWeight v : ℂ) := by
  have hπ : (Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hd : (Module.finrank ℝ E4 : ℂ) / 2 = ((2 : ℕ) : ℂ) := by
    norm_num [E4, finrank_euclideanSpace]
  calc
    (∫ x, (heatWeight x : ℂ) * phase v x ∂volume) =
        (𝓕 (fun x : E4 =>
          Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2))) (-v) := by
      rw [Real.fourier_eq']
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have hp : -2 * Real.pi * ⟪x, -v⟫_ℝ = 2 * Real.pi * ⟪v, x⟫_ℝ := by
        rw [inner_neg_right, real_inner_comm]
        ring
      simp only [smul_eq_mul, hp, phase, heatWeight, Complex.ofReal_exp,
        Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow]
      exact mul_comm _ _
    _ = (heatWeight v : ℂ) := by
      rw [fourier_gaussian_innerProductSpace (V := E4) (b := (Real.pi : ℂ))
        (by simpa using Real.pi_pos), hd, Complex.cpow_natCast,
        div_self hπ, one_pow, one_mul, norm_neg]
      rw [heatWeight, Complex.ofReal_exp, Complex.ofReal_mul,
        Complex.ofReal_neg, Complex.ofReal_pow]
      apply congrArg Complex.exp
      field_simp [hπ] <;> ring

theorem heat_mass : (∫ x, heatWeight x ∂volume) = 1 := by
  have hp (x : E4) : phase 0 x = 1 := by
    simp [phase]
  have h0 : heatWeight 0 = 1 := by
    simp [heatWeight]
  have h := heat_phase 0
  simp only [hp, mul_one, h0, integral_complex_ofReal] at h
  exact Complex.ofReal_injective h

theorem heat_integrable : Integrable heatWeight volume := by
  by_contra h
  exact one_ne_zero (heat_mass.symm.trans (integral_undef h))

theorem heat_zero {v : E4} (hv : v ≠ 0) :
    Tendsto (fun n : ℕ => heatWeight ((n : ℝ) • v)) atTop (𝓝 0) := by
  have hc : 0 < Real.pi * ‖v‖ ^ 2 :=
    mul_pos Real.pi_pos (pow_pos (norm_pos_iff.mpr hv) 2)
  have ht : Tendsto (fun n : ℕ => Real.pi * ‖(n : ℝ) • v‖ ^ 2)
      atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro b
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (max 1 (b / (Real.pi * ‖v‖ ^ 2))))] with n hn
    obtain ⟨hn₁, hn₂⟩ := max_le_iff.mp hn
    have hn' : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      nlinarith only [hn₁, sq_nonneg ((n : ℝ) - 1)]
    rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg n), mul_pow]
    calc
      b ≤ (n : ℝ) ^ 2 * (Real.pi * ‖v‖ ^ 2) :=
        (div_le_iff₀ hc).mp (hn₂.trans hn')
      _ = Real.pi * ((n : ℝ) ^ 2 * ‖v‖ ^ 2) := by ring
  simpa only [heatWeight, neg_mul, Function.comp_def] using
    Real.tendsto_exp_neg_atTop_nhds_zero.comp ht

end ShellRigidity
