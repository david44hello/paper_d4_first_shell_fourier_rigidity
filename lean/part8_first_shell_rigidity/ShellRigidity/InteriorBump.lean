-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import FirstShell.Defs
public import ShellRigidity.Energy

@[expose] public section
noncomputable section

namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.UnitGapBasics FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap
open scoped InnerProductSpace

set_option autoImplicit false

set_option maxHeartbeats 1000000 in
theorem reproduction_bump :
    ∃ ψ : 𝓢(E4, ℂ), probe ψ ∧ ∀ u : E4, ‖u‖ = 1 → (𝓕 ψ) u = 1 := by
  -- Reflection in the hyperplane perpendicular to the difference of two vectors.
  have hrotate (u v : E4) (huv : ‖u‖ = ‖v‖) :
      ∃ O : E4 ≃ₗᵢ[ℝ] E4, O u = v := by
    by_cases heq : u = v
    · exact ⟨LinearIsometryEquiv.refl ℝ E4, heq⟩
    let w : E4 := u - v
    have hw : ⟪w, w⟫_ℝ ≠ 0 := by
      intro hz
      exact heq (sub_eq_zero.mp (inner_self_eq_zero.mp hz))
    let a : E4 → ℝ := fun x => 2 * ⟪w, x⟫_ℝ / ⟪w, w⟫_ℝ
    have ha (x : E4) : a x * ⟪w, w⟫_ℝ = 2 * ⟪w, x⟫_ℝ :=
      div_mul_cancel₀ _ hw
    let R : E4 → E4 := fun x => x - a x • w
    have hinner (x : E4) : ⟪w, R x⟫_ℝ = -⟪w, x⟫_ℝ := by
      dsimp only [R]
      rw [inner_sub_right, real_inner_smul_right, ha]
      ring
    have hinv : Function.Involutive R := by
      intro x
      have h : a (R x) = -a x := by
        dsimp only [a]
        rw [hinner, mul_neg, neg_div]
      change R x - a (R x) • w = x
      rw [h, neg_smul, sub_neg_eq_add]
      exact sub_add_cancel x (a x • w)
    let L : E4 ≃ₗ[ℝ] E4 :=
      { toFun := R
        invFun := R
        left_inv := hinv
        right_inv := hinv
        map_add' := by
          intro x y
          have h : a (x + y) = a x + a y := by
            dsimp only [a]
            rw [inner_add_right, mul_add, add_div]
          change x + y - a (x + y) • w = (x - a x • w) + (y - a y • w)
          rw [h, add_smul]
          abel
        map_smul' := by
          intro c x
          have h : a (c • x) = c * a x := by
            dsimp only [a]
            rw [real_inner_smul_right]
            ring
          change c • x - a (c • x) • w = c • (x - a x • w)
          rw [h, smul_sub c x, smul_smul] }
    have hnorm (x : E4) : ‖R x‖ = ‖x‖ := by
      have hsq : ‖R x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
        change ⟪x - a x • w, R x⟫_ℝ = ⟪x, x⟫_ℝ
        rw [inner_sub_left, real_inner_smul_left, hinner]
        dsimp only [R]
        rw [inner_sub_right, real_inner_smul_right, real_inner_comm x w]
        ring
      rw [← Real.sqrt_sq (norm_nonneg (R x)), hsq, Real.sqrt_sq (norm_nonneg x)]
    refine ⟨LinearIsometryEquiv.mk L hnorm, ?_⟩
    have hau : a u = 1 := by
      dsimp only [a]
      rw [div_eq_iff hw, one_mul]
      simp only [w, inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq, huv]
      rw [real_inner_comm u v]
      ring
    change u - a u • w = v
    rw [hau, one_smul]
    exact sub_sub_cancel u v
  -- A smooth radial cutoff supported in the closed ball of radius 1/16.
  let b : ContDiffBump (0 : ℝ) :=
    ⟨(1 / 32) ^ 2, (1 / 16) ^ 2, by norm_num, by norm_num⟩
  let f : E4 → ℝ := fun x => b (‖x‖ ^ 2)
  have hfd : ContDiff ℝ (⊤ : ℕ∞) f :=
    b.contDiff.comp (Function.hasTemperateGrowth_norm_sq E4).1
  have hfn (x : E4) : 0 ≤ f x := b.nonneg' _
  have hsmall (x : E4) (hx : f x ≠ 0) : ‖x‖ ≤ 1 / 16 := by
    have hm : ‖x‖ ^ 2 ∈ tsupport b := subset_tsupport b hx
    rw [b.tsupport_eq, Metric.mem_closedBall, dist_zero_right,
      Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hm
    change ‖x‖ ^ 2 ≤ (1 / 16 : ℝ) ^ 2 at hm
    nlinarith only [hm, sq_nonneg (‖x‖ - 1 / 16)]
  have hfc : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : E4) (1 / 16)) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hsmall x hx
  have hfi : Integrable f volume :=
    hfd.continuous.integrable_of_hasCompactSupport hfc
  have hone (x : E4) (hx : x ∈ Metric.ball (0 : E4) (1 / 32)) :
      f x = 1 := by
    rw [Metric.mem_ball, dist_zero_right] at hx
    apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg x) hx.le 2
  have hmass : 0 < ∫ x : E4, f x ∂volume := by
    have hball : 0 < volume.real (Metric.ball (0 : E4) (1 / 32)) :=
      ENNReal.toReal_pos
        (Metric.measure_ball_pos volume (0 : E4)
          (by norm_num : (0 : ℝ) < 1 / 32)).ne'
        measure_ball_lt_top.ne
    have hle : ∫ x in Metric.ball (0 : E4) (1 / 32), (1 : ℝ) ∂volume ≤
        ∫ x : E4, f x ∂volume := by
      calc
        _ = ∫ x in Metric.ball (0 : E4) (1 / 32), f x ∂volume := by
          refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x hx => ?_
          exact (hone x hx).symm
        _ ≤ ∫ x : E4, f x ∂volume :=
          setIntegral_le_integral hfi (Eventually.of_forall hfn)
    rw [setIntegral_const, smul_eq_mul, mul_one] at hle
    exact hball.trans_le hle
  let e : E4 := EuclideanSpace.single (0 : Fin 4) (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  let F : E4 → ℝ := fun u =>
    ∫ x : E4, Real.cos (2 * Real.pi * ⟪x, u⟫_ℝ) * f x ∂volume
  -- The cosine is bounded below by 1/2 throughout the support.
  have hpos : 0 < F e := by
    have hi : Integrable
        (fun x : E4 => Real.cos (2 * Real.pi * ⟪x, e⟫_ℝ) * f x) volume :=
      ((Real.continuous_cos.comp (by fun_prop)).mul hfd.continuous
        ).integrable_of_hasCompactSupport hfc.mul_left
    have hle : (1 / 2 : ℝ) * (∫ x : E4, f x ∂volume) ≤ F e := by
      rw [← integral_const_mul]
      refine integral_mono (hfi.const_mul _) hi fun x => ?_
      change (1 / 2 : ℝ) * f x ≤ Real.cos (2 * Real.pi * ⟪x, e⟫_ℝ) * f x
      by_cases hx : f x = 0
      · simp [hx]
      refine mul_le_mul_of_nonneg_right ?_ (hfn x)
      have hcs : |⟪x, e⟫_ℝ| ≤ 1 / 16 := by
        have h := abs_real_inner_le_norm x e
        rw [he, mul_one] at h
        exact h.trans (hsmall x hx)
      have habs : |2 * Real.pi * ⟪x, e⟫_ℝ| ≤ Real.pi / 3 := by
        rw [abs_mul, abs_of_pos (show 0 < 2 * Real.pi by positivity)]
        have h := mul_le_mul_of_nonneg_left hcs
          (show 0 ≤ 2 * Real.pi by positivity)
        linarith only [h, Real.pi_pos]
      rw [← Real.cos_pi_div_three, ← Real.cos_abs (2 * Real.pi * ⟪x, e⟫_ℝ)]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨abs_nonneg _, habs.trans (by linarith [Real.pi_pos])⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ habs
    exact lt_of_lt_of_le (mul_pos (by norm_num) hmass) hle
  -- Orthogonal changes of variables preserve the radial cutoff and volume.
  have hunit (u : E4) (hu : ‖u‖ = 1) : F u = F e := by
    obtain ⟨O, hO⟩ := hrotate u e (hu.trans he.symm)
    have hvol : MeasurePreserving O (volume : Measure E4) (volume : Measure E4) :=
      O.measurePreserving
    unfold F
    refine Eq.trans ?_ (hvol.integral_comp
      O.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
      (fun x : E4 => Real.cos (2 * Real.pi * ⟪x, e⟫_ℝ) * f x))
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change Real.cos (2 * Real.pi * ⟪x, u⟫_ℝ) * f x =
      Real.cos (2 * Real.pi * ⟪O x, e⟫_ℝ) * f (O x)
    have harg : ⟪O x, e⟫_ℝ = ⟪x, u⟫_ℝ := by
      rw [← hO, O.inner_map_map]
    simp only [harg, f, O.norm_map]
  -- Normalize by the common positive cosine integral.
  let g : E4 → ℝ := fun x => f x / F e
  have hgd : ContDiff ℝ (⊤ : ℕ∞) g := hfd.div_const _
  have hgc : HasCompactSupport g :=
    hfc.comp_left (g := fun t : ℝ => t / F e) (zero_div _)
  have hcs := hgc.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  let ψ : 𝓢(E4, ℂ) :=
    hcs.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hgd)
  have hp : probe ψ := by
    refine ⟨hcs, fun x => ?_⟩
    change (g (-x) : ℂ) = (g x : ℂ) ∧ (g x : ℂ).im = 0
    simp [g, f]
  refine ⟨ψ, hp, ?_⟩
  intro u hu
  have hi : Integrable
      (fun x : E4 => Real.fourierChar (inner ℝ x u) • ψ x) volume := by
    have hc : Continuous (fun x : E4 => Real.fourierChar (inner ℝ x u) • ψ x) :=
      (Real.continuous_fourierChar.comp (by fun_prop)).smul ψ.continuous
    exact hc.integrable_of_hasCompactSupport hp.1.smul_left
  have hcomm :
      (∫ x : E4, Real.fourierChar (inner ℝ x u) • ψ x ∂volume).re =
        ∫ x : E4, (Real.fourierChar (inner ℝ x u) • ψ x).re ∂volume :=
    (Complex.reCLM.integral_comp_comm hi).symm
  have hre : ((𝓕 ψ) u).re = F u / F e := by
    rw [← (probe_fourier hp u).1, SchwartzMap.fourierInv_coe,
      Real.fourierInv_eq, hcomm]
    unfold F
    rw [← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change (Real.fourierChar (inner ℝ x u) • ((f x / F e : ℝ) : ℂ)).re =
      Real.cos (2 * Real.pi * ⟪x, u⟫_ℝ) * f x / F e
    rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, Complex.exp_ofReal_mul_I_re, mul_div_assoc]
  apply Complex.ext
  · rw [hre, hunit u hu, div_self hpos.ne', Complex.one_re]
  · exact (probe_fourier hp u).2.2

end ShellRigidity

end

end
