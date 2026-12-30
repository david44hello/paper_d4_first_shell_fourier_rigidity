-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Weak
public import ShellRigidity.ApproxDefs

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap
open scoped InnerProductSpace

set_option autoImplicit false

theorem approx_tail (g : Test) (x : E4) {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ y, δ ≤ ‖y - x‖ →
      ‖approxKernel g x R y‖ ≤ (C / R ^ 2) * decayWeight y := by
  obtain ⟨D, hD⟩ := (𝓕 g).decay' 6 0
  have hdec (z : E4) : ‖z‖ ^ 6 * ‖(𝓕 g) z‖ ≤ D := by
    have hh := hD z
    simp only [norm_iteratedFDeriv_zero] at hh
    exact hh
  have hD0 : 0 ≤ D := by
    simpa using hdec 0
  let K : ℝ := 1 + (1 + ‖x‖) / δ
  have hK : 0 ≤ K := by
    unfold K
    positivity
  refine ⟨K ^ 6 * D, mul_nonneg (pow_nonneg hK 6) hD0, ?_⟩
  intro R hr y hy
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one hr
  have hbound : 1 + ‖y‖ ≤ K * ‖y - x‖ := by
    have htri := norm_add_le (y - x) x
    rw [sub_add_cancel] at htri
    have hδ := mul_le_mul_of_nonneg_left hy
      (show 0 ≤ (1 + ‖x‖) / δ by positivity)
    rw [div_mul_cancel₀ _ hd.ne'] at hδ
    unfold K
    rw [add_mul, one_mul]
    linarith only [htri, hδ]
  have hw : decayWeight y = ((1 + ‖y‖) ^ (6 : ℕ))⁻¹ := by
    rw [decayWeight, zpow_neg,
      show (1 + ‖y‖) ^ (6 : ℤ) = (1 + ‖y‖) ^ (6 : ℕ) from rfl]
  rw [hw, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
    le_div_iff₀ (by positivity)]
  calc
    _ ≤ ‖approxKernel g x R y‖ * (K * ‖y - x‖) ^ 6 * R ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hbound 6) (norm_nonneg _))
        (sq_nonneg _)
    _ = K ^ 6 * (‖R • (y - x)‖ ^ 6 * ‖(𝓕 g) (R • (y - x))‖) := by
      rw [approxKernel, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (pow_nonneg hR.le 4), norm_smul,
        Real.norm_of_nonneg hR.le]
      ring
    _ ≤ K ^ 6 * D :=
      mul_le_mul_of_nonneg_left (hdec _) (pow_nonneg hK 6)

theorem approx_integrable (g : Test) (x : E4) {R : ℝ} (hr : 1 ≤ R) :
    Integrable (approxKernel g x R) volume := by
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one hr
  have hF : Integrable (fun z : E4 => (𝓕 g) z) volume :=
    (𝓕 g).integrable
  have hdil : Integrable (fun z : E4 => (𝓕 g) (R • z)) volume :=
    hF.comp_smul hR.ne'
  have hshift :
      Integrable (fun y : E4 => (𝓕 g) (R • (0 - (x - y)))) volume :=
    (hdil.comp_sub_left (0 : E4)).comp_sub_left x
  simp only [zero_sub, neg_sub] at hshift
  exact hshift.const_mul ((R ^ 4 : ℝ) : ℂ)

end ShellRigidity

end

end
