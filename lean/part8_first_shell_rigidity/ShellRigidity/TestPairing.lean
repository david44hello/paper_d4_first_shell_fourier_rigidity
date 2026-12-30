-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Weak

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap
open scoped InnerProductSpace

set_option autoImplicit false

theorem weighted_l1 {f : Field} (ht : temperate f) :
    Integrable (fun y => |f y| * decayWeight y) volume := by
  have hw : Integrable decayWeight volume := by
    have h := integrable_one_add_norm (μ := volume) (E := E4) (r := (6 : ℝ)) (by
      rw [finrank_euclideanSpace_fin]
      norm_num)
    refine h.congr (Eventually.of_forall fun y => ?_)
    dsimp only [decayWeight]
    rw [show (-(6 : ℝ)) = ((-(6 : ℤ) : ℤ) : ℝ) by norm_num,
      Real.rpow_intCast]
  change Integrable (fun y : E4 => decayWeight y * f y ^ 2) volume at ht
  have hm : AEStronglyMeasurable (fun y => |f y| * decayWeight y) volume :=
    f.continuous.abs.aestronglyMeasurable.mul hw.aestronglyMeasurable
  refine ((hw.add ht).mul_const (1 / 2 : ℝ)).mono' hm
    (Eventually.of_forall fun y => ?_)
  change ‖|f y| * decayWeight y‖ ≤
    (decayWeight y + decayWeight y * f y ^ 2) * (1 / 2)
  have hy : 0 ≤ decayWeight y := by
    unfold decayWeight
    positivity
  have h : 2 * |f y| ≤ 1 + f y ^ 2 := by
    have hs := sq_nonneg (|f y| - 1)
    rw [sub_sq, sq_abs] at hs
    linarith only [hs]
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hy)]
  linarith only [mul_le_mul_of_nonneg_right h hy]

open SchwartzMap in
private lemma test_majorant (f : Field) :
    ∃ C : Test → ℝ, Continuous C ∧ C 0 = 0 ∧
      ∀ (g : Test) (y : E4),
        ‖(f y : ℂ) * g y‖ ≤ |f y| * decayWeight y * C g := by
  let p (k : ℕ) (g : Test) : ℝ := SchwartzMap.seminorm ℝ k 0 g
  let C (g : Test) : ℝ := 2 ^ 6 * (p 0 g + p 6 g)
  refine ⟨C, ?_, ?_, ?_⟩
  · have hp (k : ℕ) : Continuous (p k) :=
      (schwartz_withSeminorms ℝ E4 ℂ).continuous_seminorm (k, 0)
    exact continuous_const.mul ((hp 0).add (hp 6))
  · simp [C, p]
  intro g y
  have hp (k : ℕ) : ‖y‖ ^ k * ‖g y‖ ≤ p k g := by
    have h : ‖y‖ ^ k * ‖iteratedFDeriv ℝ 0 g y‖ ≤
        SchwartzMap.seminorm ℝ k 0 g := by
      apply SchwartzMap.le_seminorm
    simpa only [norm_iteratedFDeriv_zero] using h
  have hmax : (max 1 ‖y‖) ^ 6 * ‖g y‖ ≤ p 0 g + p 6 g := by
    refine le_trans ?_ (add_le_add (hp 0) (hp 6))
    rcases le_total 1 ‖y‖ with hy | hy
    · rw [max_eq_right hy]
      exact le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left hy, one_pow, pow_zero]
      exact le_add_of_nonneg_right (by positivity)
  have hadd : 1 + ‖y‖ ≤ 2 * max 1 ‖y‖ := by
    rw [two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  have hdecay : ‖g y‖ ≤ C g * decayWeight y := by
    rw [decayWeight, zpow_neg]
    change ‖g y‖ ≤ C g * ((1 + ‖y‖) ^ (6 : ℕ))⁻¹
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    calc
      _ ≤ (2 * max 1 ‖y‖) ^ 6 * ‖g y‖ :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) hadd 6) (norm_nonneg _)
      _ ≤ C g := by
        rw [mul_pow, mul_assoc]
        exact mul_le_mul_of_nonneg_left hmax (by norm_num)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_assoc, mul_comm (decayWeight y)]
  exact mul_le_mul_of_nonneg_left hdecay (abs_nonneg _)

theorem integrable_test {f : Field} (ht : temperate f) (g : Test) :
    Integrable (fun y => (f y : ℂ) * g y) volume := by
  obtain ⟨C, _, _, hC⟩ := test_majorant f
  have hc : Continuous (fun y => (f y : ℂ) * g y) :=
    (Complex.continuous_ofReal.comp f.continuous).mul g.continuous
  exact ((weighted_l1 ht).mul_const (C g)).mono' hc.aestronglyMeasurable
    (Eventually.of_forall (hC g))

theorem continuous_test {f : Field} (ht : temperate f) :
    Continuous (integrateTest f) := by
  obtain ⟨C, hc, hzero, hC⟩ := test_majorant f
  let W : ℝ := ∫ y : E4, |f y| * decayWeight y ∂volume
  refine continuous_iff_continuousAt.mpr fun g => ?_
  have hlim : Tendsto (fun k : Test => W * C (k - g)) (𝓝 g) (𝓝 0) := by
    have hd : Continuous (fun k : Test => k - g) :=
      continuous_id.sub continuous_const
    have h : Continuous (fun k : Test => W * C (k - g)) :=
      continuous_const.mul (hc.comp hd)
    simpa only [sub_self, hzero, mul_zero] using h.tendsto g
  refine tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) ?_ hlim)
  intro k
  change dist (integrateTest f k) (integrateTest f g) ≤ W * C (k - g)
  rw [dist_eq_norm]
  unfold integrateTest
  rw [← integral_sub (integrable_test ht k) (integrable_test ht g)]
  calc
    _ ≤ ∫ y : E4, |f y| * decayWeight y * C (k - g) ∂volume := by
      apply norm_integral_le_of_norm_le
      · exact (weighted_l1 ht).mul_const (C (k - g))
      · refine Eventually.of_forall fun y => ?_
        change ‖(f y : ℂ) * k y - (f y : ℂ) * g y‖ ≤
          |f y| * decayWeight y * C (k - g)
        rw [← mul_sub]
        exact hC (k - g) y
    _ = W * C (k - g) := by
      rw [integral_mul_const]

end ShellRigidity

end

end
