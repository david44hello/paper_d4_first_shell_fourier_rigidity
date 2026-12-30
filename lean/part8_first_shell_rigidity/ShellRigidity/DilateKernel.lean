-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Weak
public import ShellRigidity.ApproxDefs

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap
open scoped InnerProductSpace
open FourierTransform

set_option autoImplicit false

theorem cutoff_exists : ∃ g, cutoff g := by
  let b : ContDiffBump (0 : E4) := ⟨2, 3, by norm_num, by norm_num⟩
  have hc := b.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  let g : Test := hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff)
  refine ⟨g, ⟨hc, ?_⟩⟩
  intro u hu
  have hm : u ∈ Metric.closedBall (0 : E4) b.rIn := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hu
  change (b u : ℂ) = 1
  rw [b.one_of_mem_closedBall hm, Complex.ofReal_one]

theorem dilate_test {g : Test} (hg : cutoff g) {R : ℝ} (hr : 1 ≤ R) :
    ∃ d : Test, cutoff d ∧ (∀ u, d u = dilate g R u) ∧
      ∀ y, (𝓕 d) y = ((R ^ 4 : ℝ) : ℂ) * (𝓕 g) (R • y) := by
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one hr
  have hc : HasCompactSupport (dilate g R) := by
    have hk : IsCompact (tsupport (g : E4 → ℂ)) := hg.1
    have hs : Continuous (fun u : E4 => R • u) := continuous_id.const_smul R
    refine HasCompactSupport.of_support_subset_isCompact (hk.image hs) ?_
    intro u hu
    refine ⟨R⁻¹ • u, ?_, ?_⟩
    · exact subset_tsupport (g : E4 → ℂ)
        (show R⁻¹ • u ∈ Function.support (g : E4 → ℂ) from hu)
    · change R • (R⁻¹ • u) = u
      rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun u : E4 => R⁻¹ • u) :=
    (R⁻¹ • ContinuousLinearMap.id ℝ E4).contDiff
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (dilate g R) := g.smooth'.comp hs
  let d : Test := hc.toSchwartzMap hcd
  refine ⟨d, ⟨hc, ?_⟩, fun _ => rfl, ?_⟩
  · intro u hu
    change g (R⁻¹ • u) = 1
    apply hg.2
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
    calc
      R⁻¹ * ‖u‖ ≤ 1 * ‖u‖ :=
        mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hr) (norm_nonneg u)
      _ ≤ 2 := by rw [one_mul]; exact hu
  · intro y
    let F : E4 → ℂ := fun v => Real.fourierChar (-⟪v, R • y⟫_ℝ) • g v
    have hfin : Module.finrank ℝ E4 = 4 := by simp [finrank_euclideanSpace]
    have hscale : (∫ u : E4, F (R⁻¹ • u) ∂volume) =
        ((R ^ 4 : ℝ) : ℂ) * (𝓕 g) (R • y) := by
      rw [SchwartzMap.fourier_coe]
      have h := Measure.integral_comp_smul_of_nonneg (μ := volume)
        F R⁻¹ (hR := inv_nonneg.mpr hR.le)
      rw [hfin, inv_pow, inv_inv, Complex.real_smul] at h
      exact h
    refine Eq.trans ?_ hscale
    rw [SchwartzMap.fourier_coe]
    change (∫ u : E4, Real.fourierChar (-⟪u, y⟫_ℝ) • g (R⁻¹ • u) ∂volume) = _
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    have hinner : ⟪R⁻¹ • u, R • y⟫_ℝ = ⟪u, y⟫_ℝ := by
      rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
        inv_mul_cancel₀ hR.ne', one_mul]
    simp only [F, hinner]

theorem approx_mass {g : Test} (hg : cutoff g) (x : E4) {R : ℝ} (hr : 1 ≤ R) :
    (∫ y, approxKernel g x R y ∂volume) = 1 ∧
      (∫ y, ‖approxKernel g x R y‖ ∂volume) = ∫ y, ‖(𝓕 g) y‖ ∂volume := by
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one hr
  obtain ⟨d, hd, _, hF⟩ := dilate_test hg hr
  constructor
  · calc
      (∫ y, approxKernel g x R y ∂volume) =
          ∫ y : E4, (𝓕 d) (y - x) ∂volume := by
            simp only [approxKernel, hF]
      _ = ∫ y : E4, (𝓕 d) y ∂volume :=
        MeasureTheory.integral_sub_right_eq_self (μ := volume)
          (fun y : E4 => (𝓕 d) y) x
      _ = (𝓕⁻ (𝓕 d)) 0 := by
        rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
        simp
      _ = 1 := by
        rw [FourierTransform.fourierInv_fourier_eq]
        exact hd.2 0 (by simp)
  · have hfin : Module.finrank ℝ E4 = 4 := by simp [finrank_euclideanSpace]
    have hscale := Measure.integral_comp_smul_of_nonneg (μ := volume)
      (fun z : E4 => ‖(𝓕 g) z‖) R (hR := hR.le)
    rw [hfin, smul_eq_mul] at hscale
    have hnorm (y : E4) : ‖approxKernel g x R y‖ =
        R ^ 4 * ‖(𝓕 g) (R • (y - x))‖ := by
      rw [approxKernel, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (pow_nonneg hR.le 4)]
    simp_rw [hnorm]
    have htr : (∫ y : E4, ‖(𝓕 g) (R • (y - x))‖ ∂volume) =
        ∫ y : E4, ‖(𝓕 g) (R • y)‖ ∂volume :=
      MeasureTheory.integral_sub_right_eq_self (fun y : E4 => ‖(𝓕 g) (R • y)‖) x
    rw [integral_const_mul, htr, hscale, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero 4 hR.ne'), one_mul]

end ShellRigidity

end

end
