-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Statements
public import Cell.Slice
public import Cell.Energy
public import Cell.Curvature
public import Cell.Ridge
public import Cell.Expansion

@[expose] public section
noncomputable section
namespace Cell
open MeasureTheory Metric Filter Set
open scoped ENNReal Topology RealInnerProductSpace Convolution ContDiff

/-! # Smoothing the facet expansion

In the rescaled variables the kernel is fixed. We differentiate its convolution
with a bounded extension of the local error. All bounds are uniform in the
smoothing parameter, including those for the first two Fréchet derivatives.

Theorem `smooth_expansion` uses the same positive coefficients for the original
and smoothed expansions. Theorem `axial_tangential` gives both losses in (11).
-/

namespace Slice

private def average (f : X → ℝ) : X → ℝ :=
  f ⋆[ContinuousLinearMap.mul ℝ ℝ] overlapKernel

private theorem average_apply (f : X → ℝ) (x : X) :
    average f x = ∫ y, f (x - y) * overlapKernel y := by
  rw [average, ← convolution_flip, convolution_def]
  rfl

private theorem average_smooth {f : X → ℝ} (hf : Continuous f) :
    ContDiff ℝ ∞ (average f) :=
  hasCompactSupport_overlapKernel.contDiff_convolution_right _ hf.locallyIntegrable
    contDiff_overlapKernel

section
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private def weighted (f : X → ℝ) (g : X → Y) (x : X) : Y := ∫ y, f (x - y) • g y

private theorem weighted_eq (f : X → ℝ) (g : X → Y) (L : ℝ →L[ℝ] Y →L[ℝ] Y)
    (hL : ∀ a y, L a y = a • y) : weighted f g = f ⋆[L] g := by
  ext x
  rw [← convolution_flip, convolution_def]
  simp only [weighted, ContinuousLinearMap.flip_apply, hL]

private theorem weighted_deriv {f : X → ℝ} (hf : Continuous f)
    {g : X → Y} (hc : HasCompactSupport g) (hg : ContDiff ℝ 1 g) :
    fderiv ℝ (weighted f g) = weighted f (fderiv ℝ g) := by
  let L : ℝ →L[ℝ] Y →L[ℝ] Y := ContinuousLinearMap.lsmul ℝ ℝ
  rw [weighted_eq f g L (fun _ _ => rfl),
    weighted_eq f (fderiv ℝ g) (ContinuousLinearMap.precompR X L) (fun _ _ => rfl)]
  exact funext fun x => (hc.hasFDerivAt_convolution_right L hf.locallyIntegrable hg x).fderiv

private theorem weighted_bound {g : X → Y} (hg : Integrable g)
    {f : X → ℝ} {M : ℝ} (hM : ∀ x, |f x| ≤ M) (x : X) :
    ‖weighted f g x‖ ≤ (∫ y, ‖g y‖) * M := by
  rw [mul_comm, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hg.norm.const_mul _) (Eventually.of_forall fun y => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)

end

private def kernelBound : ℝ :=
  1 + (∫ y, ‖fderiv ℝ overlapKernel y‖) + (∫ y, ‖fderiv ℝ (fderiv ℝ overlapKernel) y‖)

private theorem kernelBound_pos : 0 < kernelBound := by
  unfold kernelBound
  positivity

private theorem average_bounds {f : X → ℝ} (hf : Continuous f) {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) (x : X) :
    |average f x| ≤ kernelBound * M ∧
    ‖fderiv ℝ (average f) x‖ ≤ kernelBound * M ∧
    ‖fderiv ℝ (fderiv ℝ (average f)) x‖ ≤ kernelBound * M := by
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have h₁ : ContDiff ℝ 1 (fderiv ℝ overlapKernel) :=
    contDiff_overlapKernel.fderiv_right (by simp)
  have h₂ := h₁.continuous_fderiv (by norm_num)
  have hc := hasCompactSupport_overlapKernel.fderiv ℝ
  have hd : fderiv ℝ (average f) = weighted f (fderiv ℝ overlapKernel) := by
    rw [show average f = weighted f overlapKernel from funext (average_apply f)]
    exact weighted_deriv hf hasCompactSupport_overlapKernel (contDiff_overlapKernel.of_le (by simp))
  rw [hd, weighted_deriv hf hc h₁]
  unfold kernelBound
  refine ⟨?_, ?_, ?_⟩
  · have hA : |average f x| ≤ M := by
      rw [← Real.norm_eq_abs, show average f = weighted f overlapKernel from funext (average_apply f)]
      refine (weighted_bound integrable_overlapKernel hM x).trans_eq ?_
      simp_rw [Real.norm_eq_abs, abs_of_nonneg (overlapKernel_nonneg _)]
      rw [integral_overlapKernel, one_mul]
    refine hA.trans (le_mul_of_one_le_left hM₀ ?_)
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    exact le_add_of_nonneg_right (by positivity)
  · refine (weighted_bound (h₁.continuous.integrable_of_hasCompactSupport hc) hM x).trans
      (mul_le_mul_of_nonneg_right ?_ hM₀)
    exact le_trans (le_add_of_nonneg_left zero_le_one) (le_add_of_nonneg_right (by positivity))
  · refine (weighted_bound (h₂.integrable_of_hasCompactSupport (hc.fderiv ℝ)) hM x).trans
      (mul_le_mul_of_nonneg_right ?_ hM₀)
    exact le_add_of_nonneg_left (by positivity)

/-! ## Coordinates and the rescaled convolution -/

/-- The scaled coordinates consist of inward depth and three tangential components. -/
def frame (a : ℝ) (b : FacetSpace) : X := WithLp.toLp 2 (Fin.cons a b.ofLp)

@[simp] theorem frame_zero (a : ℝ) (b : FacetSpace) : frame a b 0 = a := by
  simp [frame]

@[simp] theorem frame_succ (a : ℝ) (b : FacetSpace) (i : Fin 3) :
    frame a b i.succ = b i := by simp [frame]

private theorem tail_frame_sub (a : ℝ) (b : FacetSpace) (x : X) :
    facetTail (frame a b - x) = b - facetTail x := by
  ext i
  simp [facetTail]

theorem frame_norm_sq (a : ℝ) (b : FacetSpace) : ‖frame a b‖^2 = a^2 + ‖b‖^2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp [Real.norm_eq_abs]

private theorem tail_le (x : X) : ‖facetTail x‖ ≤ ‖x‖ := by
  have he : frame (x 0) (facetTail x) = x := by
    ext i
    cases i using Fin.cases <;> simp [facetTail]
  have hs := frame_norm_sq (x 0) (facetTail x)
  rw [he] at hs
  nlinarith [norm_nonneg x, sq_nonneg (x 0)]

private def reflectTail : Orientation where
  toFun x := frame (x 0) (-facetTail x)
  invFun x := frame (x 0) (-facetTail x)
  left_inv := by
    intro x
    ext i
    cases i using Fin.cases <;> simp [facetTail]
  right_inv := by
    intro x
    ext i
    cases i using Fin.cases <;> simp [facetTail]
  map_add' := by
    intro x y
    ext i
    cases i using Fin.cases <;> simp [facetTail, add_comm]
  map_smul' := by
    intro c x
    ext i
    cases i using Fin.cases <;> simp [facetTail]
  norm_map' := by
    intro x
    have he : frame (x 0) (facetTail x) = x := by
      ext i
      cases i using Fin.cases <;> simp [facetTail]
    change ‖frame (x 0) (-facetTail x)‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [frame_norm_sq, norm_neg, ← frame_norm_sq, he]

private def scaledH (ε : ℝ) (x : X) : ℝ :=
  h (point (ε * x 0) (ε • facetTail x))

private theorem scaledH_average {ε : ℝ} (hε : 0 < ε) (a : ℝ) (b : FacetSpace) :
    smoothH (dilateKernel overlapKernel ε) (point (ε * a) (ε • b)) =
      average (scaledH ε) (frame a b) := by
  let O : Orientation := reflectTail.trans (LinearIsometryEquiv.neg ℝ)
  rw [smoothH_dilateKernel _ hε, average_apply, ← O.measurePreserving.integral_comp
    O.toHomeomorph.measurableEmbedding
    (fun y => h (point (ε * a) (ε • b) - ε • y) * overlapKernel y)]
  apply integral_congr_ae
  filter_upwards with y
  have he : point (ε * a) (ε • b) - ε • O y =
      point (ε * (frame a b - y) 0) (ε • facetTail (frame a b - y)) := by
    change point (ε * a) (ε • b) - ε • -frame (y 0) (-facetTail y) = _
    ext i
    cases i using Fin.cases <;> simp [point, facetTail] <;> ring
  rw [he, overlapKernel_radial _ _ (O.norm_map y)]
  rfl

private def scaledError (A B ε : ℝ) (x : X) : ℝ :=
  scaledH ε x - (A * max (ε * x 0) 0 + B * F (ε * x 0) (ε • facetTail x))

private theorem continuous_scaledH (ε : ℝ) : Continuous (scaledH ε) := by
  refine continuous_h.comp (show Continuous (fun x : X => point (ε * x 0) (ε • facetTail x)) from ?_)
  unfold point
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
  apply continuous_pi
  intro i
  cases i using Fin.cases <;> simp <;> fun_prop

private theorem continuous_model (A B ε : ℝ) :
    Continuous (fun x : X => A * max (ε * x 0) 0 + B * F (ε * x 0) (ε • facetTail x)) := by
  unfold F
  simp_rw [facetIntegral_eq]
  fun_prop

private theorem continuous_scaledError (A B ε : ℝ) : Continuous (scaledError A B ε) :=
  (continuous_scaledH ε).sub (continuous_model A B ε)

private theorem average_scaledError {ε : ℝ} (hε : 0 < ε) (A B a : ℝ) (b : FacetSpace) :
    smoothH (dilateKernel overlapKernel ε) (point (ε * a) (ε • b)) =
      A * ε * smoothDepth overlapKernel a + B * ε^2 * smoothF overlapKernel a b +
        average (scaledError A B ε) (frame a b) := by
  have hi {f : X → ℝ} (hf : Continuous f) :
      Integrable (fun y => f (frame a b - y) * overlapKernel y) :=
    ((hf.comp (continuous_const.sub continuous_id)).mul contDiff_overlapKernel.continuous)
      |>.integrable_of_hasCompactSupport (hasCompactSupport_overlapKernel.mul_left)
  rw [scaledH_average hε, average_apply, average_apply, ← sub_eq_iff_eq_add, ← integral_sub
    (hi (continuous_scaledH ε)) (hi (continuous_scaledError A B ε)),
    ← smooth_facet_model contDiff_overlapKernel.continuous hasCompactSupport_overlapKernel hε.le]
  apply integral_congr_ae
  filter_upwards with y
  unfold scaledError
  rw [tail_frame_sub, PiLp.sub_apply, frame_zero]
  ring

private theorem scaledError_reflect (A B ε : ℝ) (x : X) :
    scaledError A B ε (reflectTail x) = scaledError A B ε x := by
  have h₀ : reflectTail x 0 = x 0 := frame_zero _ _
  have ht : facetTail (reflectTail x) = -facetTail x := by
    change facetTail (frame (x 0) (-facetTail x)) = _
    ext i
    simp [facetTail]
  have he (a : ℝ) (b : FacetSpace) : h (point a (-b)) = h (point a b) := by
    have habs (i : Fin 4) : |point a (-b) i| = |point a b i| := by
      cases i using Fin.cases <;> simp [point]
    exact le_antisymm (coordinateAntitone_h.le_of_abs_le fun i => (habs i).ge)
      (coordinateAntitone_h.le_of_abs_le fun i => (habs i).le)
  unfold scaledError scaledH
  rw [h₀, ht, smul_neg, F_neg, he]

private theorem average_reflect {f : X → ℝ} (hf : ∀ x, f (reflectTail x) = f x)
    (a : ℝ) (b : FacetSpace) : average f (frame a (-b)) = average f (frame a b) := by
  have he : reflectTail (frame a b) = frame a (-b) := by
    change frame (frame a b 0) (-facetTail (frame a b)) = _
    have ht : facetTail (frame a b) = b := by ext i; simp [facetTail]
    rw [ht, frame_zero]
  rw [← he, average_apply, average_apply, ← reflectTail.measurePreserving.integral_comp
    reflectTail.toHomeomorph.measurableEmbedding
    (fun y => f (reflectTail (frame a b) - y) * overlapKernel y)]
  apply integral_congr_ae
  filter_upwards with y
  rw [← map_sub, hf, overlapKernel_radial _ _ (reflectTail.norm_map y)]

/-- A smooth extension of the scaled remainder from the ball of radius `r`.
The three uniform bounds refer to the value, gradient and Hessian. -/
structure SmoothRemainder (A B ε r M : ℝ) (R : X → ℝ) : Prop where
  expansion : ∀ a b, ‖frame a b‖ ≤ r →
    smoothH (dilateKernel overlapKernel ε) (point (ε * a) (ε • b)) =
      A * ε * smoothDepth overlapKernel a + B * ε^2 * smoothF overlapKernel a b + R (frame a b)
  smooth : ContDiff ℝ ∞ R
  even : ∀ a b, R (frame a (-b)) = R (frame a b)
  value : ∀ x, |R x| ≤ M
  gradient : ∀ x, ‖fderiv ℝ R x‖ ≤ M
  hessian : ∀ x, ‖fderiv ℝ (fderiv ℝ R) x‖ ≤ M

/-- Extending by truncation preserves the error wherever the unit kernel
samples it, and gives a global bound before differentiating. -/
private theorem extend_error {A B ε r M : ℝ} (hε : 0 < ε) (hM : 0 ≤ M)
    (he : ∀ x, ‖x‖ ≤ r + 1 → |scaledError A B ε x| ≤ M) :
    ∃ R, SmoothRemainder A B ε r (kernelBound * M) R := by
  let f := fun x => max (-M) (min (scaledError A B ε x) M)
  have hf : Continuous f :=
    continuous_const.max ((continuous_scaledError A B ε).min continuous_const)
  have hb (x : X) : |f x| ≤ M :=
    abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self hM) (min_le_right _ _)⟩
  have h := average_bounds hf hb
  refine ⟨average f, ?_, average_smooth hf, average_reflect (fun x => ?_),
    fun x => (h x).1, fun x => (h x).2.1, fun x => (h x).2.2⟩
  · intro a b hab
    rw [average_scaledError hε A B, average_apply, average_apply]
    congr 1
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : overlapKernel y = 0
    · simp [hy]
    have hy' : ‖y‖ < 1 := by
      simpa [mem_ball] using support_overlapKernel (show y ∈ Function.support overlapKernel from hy)
    have hxy := abs_le.mp (he (frame a b - y)
      ((norm_sub_le _ _).trans (add_le_add hab hy'.le)))
    dsimp only [f]
    rw [min_eq_left hxy.2, max_eq_right hxy.1]
  · unfold f
    rw [scaledError_reflect]

/-! ## Uniform estimates from the geometric expansion -/

variable {A B C : ℝ}

private theorem Expansion.local_error (hex : Expansion A B C) {r : ℝ} (hr : 0 ≤ r) :
    ∃ K ε₀ : ℝ, 0 < K ∧ 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ x, ‖x‖ ≤ r + 1 → |scaledError A B ε x| ≤ K * ε^3 := by
  let P := 2 * (r + 1)
  have hp : 0 < P := by unfold P; positivity
  refine ⟨(|C| + 1) * P^3, (1/100) / P, by positivity, by positivity, ?_⟩
  intro ε hε hs x hx
  have ha : |x 0| ≤ ‖x‖ := PiLp.norm_apply_le x 0
  have hsize : |ε * x 0| + ‖ε • facetTail x‖ ≤ ε * P := by
    rw [abs_mul, norm_smul, Real.norm_eq_abs, abs_of_pos hε, ← mul_add]
    exact mul_le_mul_of_nonneg_left (by unfold P; linarith only [ha, tail_le x, hx]) hε.le
  refine (hex _ _ (hsize.trans ((le_div_iff₀ hp).mp hs))).trans ?_
  calc
    _ ≤ (|C| + 1) * (ε * P)^3 :=
      mul_le_mul ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
        (pow_le_pow_left₀ (by positivity) hsize _) (by positivity) (by positivity)
    _ = _ := by ring

/-- The scaled expansion (12) after smoothing, with cubic error in the
uniform C² norm on every fixed ball. -/
theorem Expansion.smooth (hex : Expansion A B C) {r : ℝ} (hr : 0 ≤ r) :
    ∃ K ε₀ : ℝ, 0 < K ∧ 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ R, SmoothRemainder A B ε r (K * ε^3) R := by
  obtain ⟨K, ε₀, hK, h₀, he⟩ := hex.local_error hr
  refine ⟨kernelBound * K, ε₀, mul_pos kernelBound_pos hK, h₀, ?_⟩
  intro ε hε hs
  rw [mul_assoc]
  exact extend_error hε (by positivity) (he ε hε hs)

/-- Keeping only the leading depth term costs a quadratic error in the
same norm. This version gives control of the normal derivative. -/
theorem Expansion.smooth_linear (hex : Expansion A B C) {r : ℝ} (hr : 0 ≤ r) :
    ∃ K ε₀ : ℝ, 0 < K ∧ 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ R, SmoothRemainder A 0 ε r (K * ε^2) R := by
  obtain ⟨K, ε₀, hK, h₀, he⟩ := hex.local_error hr
  have hF : Continuous (fun x : X => B * F (x 0) (facetTail x)) := by
    unfold F
    simp_rw [facetIntegral_eq]
    fun_prop
  obtain ⟨N, hN⟩ := (isCompact_closedBall (0 : X) (r + 1)).exists_bound_of_continuousOn
    hF.continuousOn
  refine ⟨kernelBound * (K + |N|), min ε₀ 1, mul_pos kernelBound_pos (by positivity),
    by positivity, ?_⟩
  intro ε hε hs
  rw [mul_assoc]
  apply extend_error hε (by positivity)
  intro x hx
  have hN' : |B * F (x 0) (facetTail x)| ≤ |N| :=
    (hN x (by simpa [mem_closedBall] using hx)).trans (le_abs_self N)
  have h₁ : K * ε^3 ≤ K * ε^2 := by
    rw [pow_succ ε 2, ← mul_assoc]
    exact mul_le_of_le_one_right (by positivity) (le_min_iff.mp hs).2
  have hid : scaledError A 0 ε x =
      scaledError A B ε x + B * F (x 0) (facetTail x) * ε^2 := by
    unfold scaledError
    rw [F_smul hε.le]
    ring
  rw [hid, add_mul]
  refine (abs_add_le _ _).trans (add_le_add ((he ε hε (le_min_iff.mp hs).1 x hx).trans h₁) ?_)
  rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
  exact mul_le_mul_of_nonneg_right hN' (sq_nonneg _)

/-! ## Restriction to the tangential plane and the normal line -/

/-- The inclusion of the tangent space of the first coordinate facet. -/
def tangent : FacetSpace →L[ℝ] X :=
  LinearMap.toContinuousLinearMap {
    toFun := frame 0
    map_add' := by
      intro x y
      ext i
      cases i using Fin.cases <;> simp
    map_smul' := by
      intro c x
      ext i
      cases i using Fin.cases <;> simp }

theorem tangent_apply (b : FacetSpace) : tangent b = frame 0 b := rfl

@[simp] theorem norm_tangent (b : FacetSpace) : ‖tangent b‖ = ‖b‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [tangent_apply, frame_norm_sq]
  simp

private def restrictTangent : (X →L[ℝ] ℝ) →L[ℝ] FacetSpace →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ FacetSpace X ℝ).flip tangent

private theorem tangent_hessian {R : X → ℝ} (hR : ContDiff ℝ ∞ R)
    {M : ℝ} (hb : ∀ x, ‖fderiv ℝ (fderiv ℝ R) x‖ ≤ M) (z : FacetSpace) :
    ‖fderiv ℝ (fderiv ℝ (R ∘ tangent)) z‖ ≤ ‖restrictTangent‖ * (M * ‖tangent‖) := by
  have hd := hR.differentiable (by simp)
  have hd' := (hR.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
  have he : fderiv ℝ (R ∘ tangent) = restrictTangent ∘ (fderiv ℝ R ∘ tangent) := by
    funext b
    rw [fderiv_comp b (hd _) tangent.differentiableAt, tangent.fderiv]
    rfl
  have h₂ : DifferentiableAt ℝ (fderiv ℝ R ∘ tangent) z :=
    (hd' _).comp z tangent.differentiableAt
  rw [he, fderiv_comp z restrictTangent.differentiableAt h₂, restrictTangent.fderiv,
    fderiv_comp z (hd' _) tangent.differentiableAt, tangent.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _))

private theorem normal_frame (t : ℝ) :
    frame (-t) 0 = t • -signedAxis (0, true) := by
  ext i
  cases i using Fin.cases <;> simp [signedAxis, signValue]

private theorem normal_deriv {R : X → ℝ} (hR : ContDiff ℝ ∞ R) {M : ℝ}
    (hb : ∀ x, ‖fderiv ℝ R x‖ ≤ M) :
    Differentiable ℝ (fun t : ℝ => R (frame (-t) 0)) ∧
    ∀ t, deriv (fun s : ℝ => R (frame (-s) 0)) t ≤ M := by
  let u := -signedAxis (0, true)
  have hn : ‖u‖ = 1 := (norm_neg _).trans (signedAxis_mem_U _).2
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => R (frame (-s) 0))
      (fderiv ℝ R (frame (-t) 0) u) t := by
    have hl : HasDerivAt (fun s : ℝ => frame (-s) 0) u t := by
      simp_rw [normal_frame]
      simpa only [u, one_smul] using! (hasDerivAt_id' t).smul_const u
    exact (hR.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hl
  refine ⟨fun t => (hd t).differentiableAt, fun t => ?_⟩
  rw [(hd t).deriv]
  refine (le_abs_self _).trans (((fderiv ℝ R _).le_opNorm u).trans ?_)
  rw [hn, mul_one]
  exact hb _

private theorem axial_antitone {ε : ℝ} (hε : 0 < ε) :
    AntitoneOn (fun d => smoothH (dilateKernel overlapKernel ε) (point (-d) 0)) (Ici 0) := by
  intro a ha b hb hab
  apply (coordinateAntitone_smoothH_dilate hε).le_of_abs_le
  intro i
  cases i using Fin.cases
  · change 0 ≤ a at ha
    change 0 ≤ b at hb
    simp [point, abs_of_nonneg (by linarith : 0 ≤ 1 + a),
      abs_of_nonneg (by linarith : 0 ≤ 1 + b), hab]
  · simp [point]

/-- The first inequality of (11), uniform over the entire outward ray. -/
theorem Expansion.normal_loss (hex : Expansion A B C) (hA : 0 < A) :
    ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ d : ℝ, 0 ≤ d → c * min d ε ≤
        smoothH (dilateKernel overlapKernel ε) (point 0 0) -
        smoothH (dilateKernel overlapKernel ε) (point (-d) 0) := by
  obtain ⟨K, η, hK, hη, hlin⟩ := hex.smooth_linear zero_le_one
  obtain ⟨c, δ, hc, hδ, hloss⟩ := normal_loss_of_expansion
    contDiff_overlapKernel.continuous hasCompactSupport_overlapKernel
    overlapKernel_nonneg overlapKernel_pos_zero hA hK.le
  refine ⟨c, min δ η, hc, lt_min hδ hη, ?_⟩
  intro ε hε hs d hd
  obtain ⟨R, hR⟩ := hlin ε hε (le_min_iff.mp hs).2
  obtain ⟨hD, hb⟩ := normal_deriv hR.smooth hR.gradient
  have he (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      smoothH (dilateKernel overlapKernel ε) (point (-(ε * t)) 0) =
        A * ε * smoothDepth overlapKernel (-t) + R (frame (-t) 0) := by
    have hn : ‖frame (-t) 0‖ ≤ 1 := by
      rw [normal_frame, norm_smul, norm_neg, (signedAxis_mem_U _).2,
        Real.norm_eq_abs, abs_of_nonneg ht.1, mul_one]
      exact ht.2
    simpa using hR.expansion (-t) 0 hn
  simpa only [neg_zero] using hloss ε hε (le_min_iff.mp hs).1 _
    (fun t => R (frame (-t) 0)) (axial_antitone hε) he hD (fun t _ => hb t) d hd

/-- The second inequality of (11). The radius is proportional to the
smoothing scale and the quadratic coefficient is independent of that scale. -/
theorem Expansion.tangential_loss (hex : Expansion A B C) (hB : 0 < B) :
    ∃ c r ε₀ : ℝ, 0 < c ∧ 0 < r ∧ r ≤ 1 ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ b : FacetSpace, ‖b‖ ≤ r * ε →
        c * ‖b‖^2 ≤ smoothH (dilateKernel overlapKernel ε) (point 0 0) -
          smoothH (dilateKernel overlapKernel ε) (point 0 b) := by
  obtain ⟨K, η, hK, hη, hcub⟩ := hex.smooth zero_le_one
  let M := ‖restrictTangent‖ * (K * ‖tangent‖)
  have hM : 0 ≤ M := by unfold M; positivity
  obtain ⟨c, r, δ, hc, hr, hδ, hloss⟩ := tangential_loss_of_expansion
    contDiff_overlapKernel.continuous hasCompactSupport_overlapKernel
    overlapKernel_nonneg overlapKernel_pos_zero overlapKernel_radial hB hM
  refine ⟨c, min r 1, min δ η, hc, lt_min hr zero_lt_one, min_le_right _ _,
    lt_min hδ hη, ?_⟩
  intro ε hε hs b hb
  obtain ⟨R, hR⟩ := hcub ε hε (le_min_iff.mp hs).2
  let D := A * ε * smoothDepth overlapKernel 0
  -- Extend the model using the bounded remainder. On the physical ball of
  -- radius ε it coincides with the actual smoothed overlap by construction.
  let H := fun y : FacetSpace => D + B * ε^2 * smoothF overlapKernel 0 (ε⁻¹ • y) +
    R (tangent (ε⁻¹ • y))
  have he (z : FacetSpace) (_ : ‖z‖ ≤ r) : H (ε • z) =
      D + B * ε^2 * smoothF overlapKernel 0 z + (R ∘ tangent) z := by
    simp only [H, inv_smul_smul₀ hε.ne', Function.comp_apply]
  have hcd : ContDiff ℝ 2 (R ∘ tangent) :=
    (hR.smooth.of_le (by simp)).comp tangent.contDiff
  have hsym (z : FacetSpace) : (R ∘ tangent) (-z) = (R ∘ tangent) z := hR.even 0 z
  have hbd (z : FacetSpace) (_ : ‖z‖ ≤ r) :
      ‖fderiv ℝ (fderiv ℝ (R ∘ tangent)) z‖ ≤ M * ε^3 := by
    refine (tangent_hessian hR.smooth hR.hessian z).trans_eq ?_
    unfold M
    ring
  have hlocal (y : FacetSpace) (hy : ‖y‖ ≤ ε) :
      H y = smoothH (dilateKernel overlapKernel ε) (point 0 y) := by
    have hn : ‖frame 0 (ε⁻¹ • y)‖ ≤ 1 := by
      rw [← tangent_apply, norm_tangent, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε,
        inv_mul_eq_div]
      exact (div_le_one hε).mpr hy
    simpa only [H, D, tangent_apply, mul_zero, smul_inv_smul₀ hε.ne'] using
      (hR.expansion 0 (ε⁻¹ • y) hn).symm
  have hsmall := hb.trans (mul_le_of_le_one_left hε.le (min_le_right _ _))
  have hbig := hb.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hε.le)
  have h := hloss ε hε (le_min_iff.mp hs).1 H (R ∘ tangent) D he hcd hsym hbd b hbig
  rwa [hlocal 0 (by simpa using hε.le), hlocal b hsmall] at h

open Ridge (v v_mem_U)

theorem point_origin : point 0 0 = v := by
  ext i
  cases i using Fin.cases <;> simp [point, Ridge.v, Ridge.point, Ridge.sign]

theorem point_outward (d : ℝ) : point (-d) 0 = v + d • v := by
  rw [← point_origin]
  ext i
  cases i using Fin.cases <;> simp [point]

/-- Uniform constants in (11) and the upper bound at the facet center in (10). -/
theorem Expansion.facet_bounds (hex : Expansion A B C) (hA : 0 < A) (hB : 0 < B) :
    ∃ D c c₀ ε₀ : ℝ, 0 < D ∧ 0 < c ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      let H := smoothH (dilateKernel overlapKernel ε)
      |H v| ≤ D * ε ∧
      (∀ d : ℝ, 0 ≤ d → c * min d ε ≤ H v - H (v + d • v)) ∧
      (∀ b : FacetSpace, ‖b‖ ≤ c₀ * ε → c * ‖b‖^2 ≤ H v - H (point 0 b)) := by
  obtain ⟨k, δ, hk, hδ, hn⟩ := hex.normal_loss hA
  obtain ⟨l, r, η, hl, hr, hr₁, hη, ht⟩ := hex.tangential_loss hB
  refine ⟨16, min k l, r, min δ η, by norm_num, lt_min hk hl, hr, hr₁, lt_min hδ hη, ?_⟩
  intro ε hε hs
  refine ⟨?_, ?_, ?_⟩
  · have hv : v ≠ 0 := norm_pos_iff.mp (by rw [v_mem_U.2]; norm_num)
    rw [abs_of_nonneg (smoothH_dilate_mem_Icc hε v).1]
    exact smoothH_dilate_le_of_mem_dual hε v_mem_U.1 hv
  · intro d hd
    have h := hn ε hε (le_min_iff.mp hs).1 d hd
    rw [point_origin, point_outward] at h
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (le_min hd hε.le)).trans h
  · intro b hb
    have h := ht ε hε (le_min_iff.mp hs).2 b hb
    rw [point_origin] at h
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans h

/-- Both losses of (11) with the same constant and smoothing threshold. -/
theorem Expansion.axial_tangential (hex : Expansion A B C) (hA : 0 < A) (hB : 0 < B) :
    ∃ k r ε₀ : ℝ, 0 < k ∧ 0 < r ∧ 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (∀ t : ℝ, 0 ≤ t → k * min t ε ≤ smoothH (dilateKernel overlapKernel ε) v -
        smoothH (dilateKernel overlapKernel ε) (v + t • v)) ∧
      (∀ b : FacetSpace, ‖b‖ ≤ r * ε → k * ‖b‖^2 ≤ smoothH (dilateKernel overlapKernel ε) v -
        smoothH (dilateKernel overlapKernel ε) (point 0 b)) := by
  obtain ⟨_, k, r, ε₀, _, hk, hr, _, h₀, h⟩ := hex.facet_bounds hA hB
  exact ⟨k, r, ε₀, hk, hr, h₀, fun ε hε hs => (h ε hε hs.le).2⟩

/-- The geometric expansion and its smoothed version on every fixed scaled
ball, with a uniform cubic bound through two derivatives. -/
theorem smooth_expansion :
    ∃ A B C : ℝ, 0 < A ∧ 0 < B ∧ 0 < C ∧ Expansion A B C ∧
      ∀ r : ℝ, 0 ≤ r → ∃ K ε₀ : ℝ, 0 < K ∧ 0 < ε₀ ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∃ R, SmoothRemainder A B ε r (K * ε^3) R := by
  obtain ⟨A, B, C, hA, hB, hC, hex⟩ := expansion
  exact ⟨A, B, C, hA, hB, hC, hex, fun _ hr => hex.smooth hr⟩

/-- The two facet losses (11) for the dilated overlap kernel. -/
theorem axial_tangential :
    ∃ k r ε₀ : ℝ, 0 < k ∧ 0 < r ∧ 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (∀ t : ℝ, 0 ≤ t → k * min t ε ≤ smoothH (dilateKernel overlapKernel ε) v -
        smoothH (dilateKernel overlapKernel ε) (v + t • v)) ∧
      (∀ b : FacetSpace, ‖b‖ ≤ r * ε → k * ‖b‖^2 ≤ smoothH (dilateKernel overlapKernel ε) v -
        smoothH (dilateKernel overlapKernel ε) (point 0 b)) := by
  obtain ⟨_, _, _, hA, hB, _, hex⟩ := expansion
  exact hex.axial_tangential hA hB

end Slice
end Cell
