-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Cell.Statements
public import Cell.Energy
public import Cell.Absorption
public import Cell.Cover

@[expose] public section
namespace Cell
noncomputable section
open MeasureTheory Metric Set
open scoped RealInnerProductSpace ContDiff

/-! # Smoothing at the vertices of the double cell

We center the convolution at the vertex and measure displacements in units of
the smoothing radius. The weight is then fixed while the kernel translates.
Integrating the linear part of the kernel's Taylor formula gives the derivative
and a uniform quadratic remainder at the same time.
-/

namespace VertexTaylor

private theorem kernel_bounds :
    ∃ B : ℝ, 0 < B ∧ ∀ y ∈ closedBall (0 : X) 2,
      ‖fderiv ℝ overlapKernel y‖ ≤ B ∧
      ∀ v : X, ‖v‖ ≤ 1 →
        ‖overlapKernel (y + v) - overlapKernel y - fderiv ℝ overlapKernel y v‖ ≤
          B * ‖v‖^2 := by
  have hd : ContDiff ℝ 1 (fderiv ℝ overlapKernel) :=
    contDiff_overlapKernel.fderiv_right (by simp)
  obtain ⟨B₁, h₁⟩ := (isCompact_closedBall (0 : X) 2).exists_bound_of_continuousOn
    hd.continuous.continuousOn
  obtain ⟨B₂, h₂⟩ := (isCompact_closedBall (0 : X) 3).exists_bound_of_continuousOn
    (hd.continuous_fderiv one_ne_zero).continuousOn
  let B := 1 + |B₁| + |B₂|
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B, hB, fun y hy => ⟨(h₁ y hy).trans ?_, fun v hv => ?_⟩⟩
  · unfold B
    linarith only [le_abs_self B₁, abs_nonneg B₂]
  have hy₃ : y ∈ closedBall (0 : X) 3 := closedBall_subset_closedBall (by norm_num) hy
  have hD (z : X) (hz : z ∈ closedBall y ‖v‖) :
      ‖fderiv ℝ overlapKernel z - fderiv ℝ overlapKernel y‖ ≤ B * ‖v‖ := by
    rw [mem_closedBall, dist_eq_norm] at hz
    have hz₃ : z ∈ closedBall (0 : X) 3 := by
      rw [mem_closedBall, dist_zero_right] at hy ⊢
      exact (norm_le_norm_sub_add z y).trans (by linarith only [hz, hv, hy])
    refine ((convex_closedBall (0 : X) (3 : ℝ)).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hd.differentiable one_ne_zero x) h₂ hy₃ hz₃).trans ?_
    exact mul_le_mul (by unfold B; linarith only [le_abs_self B₂, abs_nonneg B₁])
      hz (norm_nonneg _) hB.le
  have hy' : y + v ∈ closedBall y ‖v‖ := by simp [mem_closedBall, dist_eq_norm]
  have ht := (convex_closedBall y ‖v‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun x _ => contDiff_overlapKernel.differentiable (by simp) x) hD
    (mem_closedBall_self (norm_nonneg v)) hy'
  simpa only [add_sub_cancel_left, pow_two, mul_assoc] using ht

private def shifted (w : X → ℝ) (v : X) : ℝ :=
  ∫ y in closedBall (0 : X) 2, w y * overlapKernel (y + v)

private def linearPart (w : X → ℝ) : X →L[ℝ] ℝ :=
  ∫ y in closedBall (0 : X) 2, w y • fderiv ℝ overlapKernel y

private theorem weighted_taylor :
    ∃ B : ℝ, 0 < B ∧ ∀ {w : X → ℝ} {M : ℝ}, Continuous w → 0 ≤ M →
      (∀ y ∈ closedBall (0 : X) 2, ‖w y‖ ≤ M) →
      ‖linearPart w‖ ≤ M * B * vol 2 ∧
      ∀ v : X, ‖v‖ ≤ 1 → ‖shifted w v - shifted w 0 - linearPart w v‖ ≤
        M * B * vol 2 * ‖v‖^2 := by
  obtain ⟨B, hB, hb⟩ := kernel_bounds
  refine ⟨B, hB, ?_⟩
  intro w M hw hM hm
  constructor
  · refine norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top fun y hy => ?_
    rw [norm_smul]
    exact mul_le_mul (hm y hy) (hb y hy).1 (norm_nonneg _) hM
  intro v hv
  have hc := hw.smul (contDiff_overlapKernel.continuous_fderiv (by simp))
  have hi (a : X) : IntegrableOn (fun y => w y * overlapKernel (y + a))
      (closedBall (0 : X) 2) := by
    exact (hw.mul (contDiff_overlapKernel.continuous.comp
      (continuous_id.add continuous_const))).continuousOn.integrableOn_compact
        (isCompact_closedBall _ _)
  have hj : IntegrableOn (fun y => w y • fderiv ℝ overlapKernel y)
      (closedBall (0 : X) 2) := hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hk : IntegrableOn (fun y => (w y • fderiv ℝ overlapKernel y) v)
      (closedBall (0 : X) 2) :=
    (hc.clm_apply continuous_const).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  rw [shifted, shifted, linearPart, ContinuousLinearMap.integral_apply hj,
    ← integral_sub (hi v) (hi 0), ← integral_sub ((hi v).sub' (hi 0)) hk,
    show M * B * vol 2 * ‖v‖^2 = M * (B * ‖v‖^2) * vol 2 by ring]
  refine norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top fun y hy => ?_
  change ‖w y * overlapKernel (y + v) - w y * overlapKernel (y + 0) -
    w y * (fderiv ℝ overlapKernel y v)‖ ≤ _
  rw [add_zero, ← mul_sub, ← mul_sub, norm_mul]
  exact mul_le_mul (hm y hy) ((hb y hy).2 v hv) (norm_nonneg _) hM

/-- Translating the kernel by at most one leaves its support in the ball of
radius two. In the original coordinates this confines the overlap to the
ball of radius twice the smoothing scale about the vertex. -/
private theorem shifted_eq {ε : ℝ} (hε : 0 < ε) (p v : X) (hv : ‖v‖ ≤ 1) :
    Estimates.H ε (p + ε • v) = shifted (fun y => h (p - ε • y)) v := by
  rw [Estimates.H, smoothH_dilateKernel _ hε, ← integral_add_right_eq_self _ v, shifted]
  have he (y : X) : p + ε • v - ε • (y + v) = p - ε • y := by
    rw [smul_add, add_sub_add_right_eq_sub]
  simp_rw [he]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have hz : overlapKernel (y + v) = 0 := by
    by_contra hn
    have hlt := support_overlapKernel (show y + v ∈ Function.support overlapKernel from hn)
    rw [mem_ball, dist_zero_right] at hlt
    apply hy
    rw [mem_closedBall, dist_zero_right]
    have hsub := norm_sub_le (y + v) v
    rw [add_sub_cancel_right] at hsub
    linarith only [hlt, hv, hsub]
  rw [hz, mul_zero]

private theorem gradient_of_remainder {f : X → ℝ} {p : X} {D : X →L[ℝ] ℝ}
    {K r : ℝ} (hK : 0 < K) (hr : 0 < r)
    (h : ∀ x : X, ‖x - p‖ ≤ r → ‖f x - f p - D (x - p)‖ ≤ K * ‖x - p‖^2) :
    HasGradientAt f ((InnerProductSpace.toDual ℝ X).symm D) p := by
  rw [hasGradientAt_iff_hasFDerivAt, LinearIsometryEquiv.apply_symm_apply,
    hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [closedBall_mem_nhds p hr, closedBall_mem_nhds p (div_pos hc hK)]
    with x hx hx'
  rw [mem_closedBall, dist_eq_norm] at hx hx'
  refine (h x hx).trans ?_
  rw [pow_two, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀' hK).mp hx') (norm_nonneg _)

private theorem smooth_le_of_bound {ε M : ℝ} {x : X} (hε : 0 < ε)
    (hb : ∀ y ∈ closedBall x ε, h y ≤ M) : Estimates.H ε x ≤ M := by
  rw [Estimates.H, smoothH_dilateKernel _ hε]
  calc
    _ ≤ ∫ y, M * overlapKernel y := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y =>
        mul_nonneg (h_nonneg _) (overlapKernel_nonneg _))
        (integrable_overlapKernel.const_mul M) ?_
      filter_upwards with y
      by_cases hy : overlapKernel y = 0
      · simp [hy]
      have hlt := support_overlapKernel (show y ∈ Function.support overlapKernel from hy)
      rw [mem_ball, dist_zero_right] at hlt
      refine mul_le_mul_of_nonneg_right (hb _ ?_) (overlapKernel_nonneg _)
      rw [mem_closedBall, dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg,
        norm_smul, Real.norm_of_nonneg hε.le]
      exact mul_le_of_le_one_right hε.le hlt.le
    _ = M := by rw [integral_const_mul, integral_overlapKernel, mul_one]

end VertexTaylor

open VertexTaylor

/-- A fourth-order bound on the overlap at twice the smoothing radius gives
a cubic bound on the gradient and a quadratic bound on the Taylor coefficient.
The constants are uniform in the center and smoothing radius. -/
theorem vertex_taylor {C : ℝ} (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ∀ p : X,
      (∀ y ∈ closedBall p (2 * ε), h y ≤ C * (2 * ε)^4) →
      ∃ g : X, HasGradientAt (Estimates.H ε) g p ∧ ‖g‖ ≤ K * ε^3 ∧
        ∀ x : X, ‖x - p‖ ≤ ε →
          |Estimates.H ε x - Estimates.H ε p - ⟪g, x - p⟫| ≤ K * ε^2 * ‖x - p‖^2 := by
  obtain ⟨B, hB, ht⟩ := weighted_taylor
  let K := 1 + 16 * C * B * vol 2
  have hvol : 0 ≤ vol 2 := measureReal_nonneg
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K, hK, ?_⟩
  intro ε hε p hp
  let w := fun y : X => h (p - ε • y)
  have hw : Continuous w := continuous_h.comp (show Continuous (fun y : X => p - ε • y) by
    fun_prop)
  have hbound (y : X) (hy : y ∈ closedBall (0 : X) 2) : ‖w y‖ ≤ C * (2 * ε)^4 := by
    unfold w
    rw [Real.norm_of_nonneg (h_nonneg _)]
    apply hp
    rw [mem_closedBall, dist_zero_right] at hy
    rw [mem_closedBall, dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg, norm_smul,
      Real.norm_of_nonneg hε.le, mul_comm]
    exact mul_le_mul_of_nonneg_right hy hε.le
  obtain ⟨hL, hR⟩ := ht hw (by positivity) hbound
  have hscale : C * (2 * ε)^4 * B * vol 2 ≤ K * ε^4 := by
    unfold K
    linarith only [show 0 ≤ ε^4 by positivity]
  let D : X →L[ℝ] ℝ := ε⁻¹ • linearPart w
  have hD : ‖D‖ ≤ K * ε^3 := by
    rw [show D = ε⁻¹ • linearPart w from rfl, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ hε]
    exact (hL.trans hscale).trans_eq (by ring)
  have h₀ : Estimates.H ε p = shifted w 0 := by
    simpa only [smul_zero, add_zero] using shifted_eq hε p 0 (by simp)
  have hr (x : X) (hx : ‖x - p‖ ≤ ε) :
      ‖Estimates.H ε x - Estimates.H ε p - D (x - p)‖ ≤ K * ε^2 * ‖x - p‖^2 := by
    let v := ε⁻¹ • (x - p)
    have hv : ε • v = x - p := smul_inv_smul₀ hε.ne' _
    have hv' : ‖x - p‖ = ε * ‖v‖ := by
      rw [← hv, norm_smul, Real.norm_of_nonneg hε.le]
    have hsmall : ‖v‖ ≤ 1 := by
      rw [hv'] at hx
      exact le_of_mul_le_mul_left (hx.trans_eq (mul_one ε).symm) hε
    have h₁ : Estimates.H ε x = shifted w v := by
      simpa only [hv, add_sub_cancel] using shifted_eq hε p v hsmall
    have hlin : D (x - p) = linearPart w v := (map_smul (linearPart w) ε⁻¹ (x - p)).symm
    rw [h₁, h₀, hlin, hv']
    exact (hR v hsmall).trans ((mul_le_mul_of_nonneg_right hscale (sq_nonneg _)).trans_eq
      (by ring))
  refine ⟨(InnerProductSpace.toDual ℝ X).symm D,
    gradient_of_remainder (by positivity) hε hr, ?_, fun x hx => ?_⟩
  · rwa [LinearIsometryEquiv.norm_map]
  · rw [InnerProductSpace.toDual_symm_apply, ← Real.norm_eq_abs]
    exact hr x hx

/-- The vertex estimates in (13) for the regularized overlap. The local
fourth-order and Lipschitz bounds on the unsmoothed overlap suffice with
one constant for all the vertices and all admissible smoothing scales. -/
theorem vertex_smoothing
    (hvert : ∃ C : ℝ, 0 < C ∧ ∀ p ∈ dualSecondShell, ∀ R : ℝ, 0 < R → R ≤ 3/100 →
      ∀ x ∈ closedBall p R, ∀ y ∈ closedBall p R,
        h x ≤ C * R^4 ∧ |h x - h y| ≤ C * R^3 * ‖x - y‖) :
    ∃ A : ℝ, 0 < A ∧ ∀ d : Absorption.Tests, Estimates.Concrete d → A ≤ d.A →
      ∀ ε : ℝ, 0 < ε → ε < d.ε₀ → ∀ p ∈ d.vertices, ∃ g : X, Absorption.Vertex d ε p g := by
  obtain ⟨C, hC, hv⟩ := hvert
  obtain ⟨K, hK, ht⟩ := vertex_taylor hC
  refine ⟨max (8 * C) K, lt_of_lt_of_le hK (le_max_right _ _), ?_⟩
  intro d hd hA ε hε hsmall p hp
  rw [hd.vertices] at hp
  obtain ⟨h₈, hK'⟩ := max_le_iff.mp hA
  have hε' : ε ≤ 1 / 200 := hsmall.le.trans d.ε₀_le
  have hlocal (R : ℝ) (hR : 0 < R) (hR' : R ≤ 3/100) (y : X) (hy : y ∈ closedBall p R) :
      h y ≤ C * R^4 := (hv p hp R hR hR' y hy y hy).1
  obtain ⟨g, _, hg, hr⟩ := ht ε hε p (hlocal _ (by positivity) (by linarith only [hε']))
  refine ⟨g, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hd.smooth]
    exact (smoothH_dilate_mem_Icc hε p).1
  · rw [hd.smooth]
    exact (smooth_le_of_bound hε (hlocal ε hε (by linarith only [hε']))).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hC, h₈]) (by positivity))
  · exact hg.trans (mul_le_mul_of_nonneg_right hK' (by positivity))
  · intro x hx
    rw [hd.smooth]
    have he : ε^2 ≤ ε := by nlinarith only [hε, hε']
    have hcoeff : K * ε^2 ≤ d.A * ε := mul_le_mul hK' he (sq_nonneg _) d.A_pos.le
    linarith only [(abs_le.mp (hr x hx)).2,
      mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖x - p‖)]
  · intro x hx hx'
    rw [hd.smooth]
    apply smooth_le_of_bound hε
    intro y hy
    rw [mem_closedBall, dist_eq_norm] at hy
    have hxR : x ∈ closedBall p (2 * ‖x - p‖) := by
      rw [mem_closedBall, dist_eq_norm]
      linarith only [norm_nonneg (x - p)]
    have hyR : y ∈ closedBall p (2 * ‖x - p‖) := by
      rw [mem_closedBall, dist_eq_norm]
      exact (norm_sub_le_norm_sub_add_norm_sub y x p).trans (by linarith only [hy, hx])
    have hdist := (hv p hp _ (by linarith only [hε, hx]) (by linarith only [hx'])
      y hyR x hxR).2
    have hdiff : h y - h x ≤ d.A * ε * ‖x - p‖^3 := by
      calc
        _ ≤ C * (2 * ‖x - p‖)^3 * ‖y - x‖ := (abs_le.mp hdist).2
        _ ≤ C * (2 * ‖x - p‖)^3 * ε := mul_le_mul_of_nonneg_left hy (by positivity)
        _ = 8 * C * ε * ‖x - p‖^3 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₈ hε.le)
          (by positivity)
    exact sub_le_iff_le_add'.mp hdiff

end
end Cell
