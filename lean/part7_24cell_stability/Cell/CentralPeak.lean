-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Statements
public import Cell.Vague
public import Cell.Fourier
public import Cell.Sharp
public import Cell.Diffraction

@[expose] public section
noncomputable section
namespace Cell
open MeasureTheory Metric Filter Set FourierTransform
open scoped ENNReal Topology RealInnerProductSpace Classical ContDiff

/-!
# The central peak of diffraction

Smearing a finite window with a kernel of mass one preserves its mass.
Cauchy–Schwarz on the enlarged window gives a lower bound on the integral
of the squared Fourier modulus. Dilating the kernel then isolates the atom
at frequency zero.
-/

namespace CentralPeak

/-- The correlation tested at the difference of two sites. -/
def kernel (f : X → ℝ) (z : X) : ℝ := ∫ t, f (t - z) * f t

private theorem kernel_sub (f : X → ℝ) (x y : X) :
    kernel f (x - y) = ∫ t, f (t - x) * f (t - y) := by
  rw [kernel, ← integral_sub_right_eq_self _ y]
  simp only [show ∀ t : X, t - y - (x - y) = t - x by intro t; abel]

/-- The squared Fourier modulus, as a Schwartz test. -/
def powerTest (F : SchwartzMap X ℂ) : SchwartzMap X ℂ :=
  SchwartzMap.smulLeftCLM ℂ (𝓕 F : SchwartzMap X ℂ)
    (SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap (𝓕 F))

open scoped ComplexConjugate in
theorem powerTest_apply (F : SchwartzMap X ℂ) (ξ : X) :
    powerTest F ξ = ((‖𝓕 F ξ‖ ^ 2 : ℝ) : ℂ) := by
  rw [powerTest, SchwartzMap.smulLeftCLM_apply_apply (𝓕 F).hasTemperateGrowth]
  change 𝓕 F ξ * conj (𝓕 F ξ) = _
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Plancherel with one translate gives the spatial test in our Fourier convention. -/
theorem fourier_powerTest {f : X → ℝ} {F : SchwartzMap X ℂ}
    (hF : ∀ x, F x = (f x : ℂ)) (z : X) :
    𝓕 (powerTest F) z = (kernel f z : ℂ) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq, kernel, ← integral_complex_ofReal]
  calc
    _ = ∫ ξ, inner ℂ (𝓕 F ξ) (𝓕 (shiftTest F z) ξ) := by
      apply integral_congr_ae
      filter_upwards with ξ
      change phase ξ z * powerTest F ξ = _
      rw [show phase ξ z = phase z ξ by rw [phase, phase, real_inner_comm],
        powerTest_apply, fourier_shiftTest, RCLike.inner_apply,
        ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      ring
    _ = _ := by
      rw [SchwartzMap.integral_inner_fourier_fourier]
      apply integral_congr_ae
      filter_upwards with t
      rw [RCLike.inner_apply, shiftTest_apply, hF, hF, Complex.conj_ofReal, Complex.ofReal_mul]

variable {μ γ ν : Measure X} {a : ℕ → X} {R : ℕ → ℝ}

/-- Cauchy–Schwarz against the constant one, by subtracting the mean. -/
private theorem mean_sq_le (m : Measure X) [IsFiniteMeasure m] (hm : 0 < m.real univ)
    {g : X → ℝ} (hg : Integrable g m) (hs : Integrable (fun t => g t ^ 2) m) :
    (∫ t, g t ∂m) ^ 2 ≤ m.real univ * ∫ t, g t ^ 2 ∂m := by
  let c := (∫ t, g t ∂m) / m.real univ
  have hle : (∫ t, 2 * c * g t - c ^ 2 ∂m) ≤ ∫ t, g t ^ 2 ∂m :=
    integral_mono ((hg.const_mul _).sub (integrable_const _)) hs fun t => by
      nlinarith only [sq_nonneg (g t - c)]
  rw [integral_sub (hg.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, smul_eq_mul] at hle
  unfold c at hle
  field_simp at hle
  linarith

private theorem support_translate {f : X → ℝ} {b r : ℝ} {c x t : X}
    (hf : Function.support f ⊆ closedBall 0 b) (hx : x ∈ closedBall c r)
    (ht : t ∉ closedBall c (r + b)) : f (t - x) = 0 := by
  by_contra hn
  have hb := mem_closedBall.mp (hf (show t - x ∈ Function.support f from hn))
  rw [dist_zero_right, ← dist_eq_norm] at hb
  exact ht (mem_closedBall.mpr ((dist_triangle t x c).trans
    (by linarith [mem_closedBall.mp hx])))

/-- The first two moments of the smeared measure on the enlarged ball. -/
private theorem moments (m : Measure X) [IsFiniteMeasure m] {c : X} {r b : ℝ}
    (hm : ∀ᵐ x ∂m, x ∈ closedBall c r)
    {f : X → ℝ} (hf : Continuous f) (hs : Function.support f ⊆ closedBall 0 b)
    (hi : (∫ x, f x) = 1) :
    let v := volume.restrict (closedBall c (r + b))
    let g := fun t => ∫ x, f (t - x) ∂m
    Integrable g v ∧ Integrable (fun t => g t ^ 2) v ∧
      (∫ t, g t ∂v) = m.real univ ∧
      (∫ t, g t ^ 2 ∂v) = ∫ p : X × X, kernel f (p.1 - p.2) ∂m.prod m := by
  intro v g
  have : IsFiniteMeasure v :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  obtain ⟨C, hC⟩ := (HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 b) hs).exists_bound_of_continuous hf
  let F := fun t x : X => f (t - x)
  let G := fun (t : X) (p : X × X) => f (t - p.1) * f (t - p.2)
  have hF : Integrable (Function.uncurry F) (v.prod m) := by
    refine (integrable_const C).mono'
      (hf.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable ?_
    exact Eventually.of_forall fun p => hC _
  have hG : Integrable (Function.uncurry G) (v.prod (m.prod m)) := by
    have hc : Continuous (Function.uncurry G) :=
      (hf.comp (continuous_fst.sub continuous_snd.fst)).mul
        (hf.comp (continuous_fst.sub continuous_snd.snd))
    refine (integrable_const (C * C)).mono' hc.aestronglyMeasurable ?_
    filter_upwards with p
    dsimp only [Function.uncurry, G]
    rw [norm_mul]
    exact mul_le_mul (hC _) (hC _) (norm_nonneg _) ((norm_nonneg _).trans (hC 0))
  have hg : (fun t => g t ^ 2) = fun t => ∫ p, G t p ∂m.prod m := by
    funext t
    rw [sq, show g t = ∫ x, f (t - x) ∂m from rfl]
    exact (integral_prod_mul _ _).symm
  rw [hg]
  refine ⟨hF.integral_prod_left, hG.integral_prod_left, ?_, ?_⟩
  · change (∫ t, ∫ x, F t x ∂m ∂v) = _
    rw [integral_integral_swap hF]
    calc
      _ = ∫ _ : X, (1 : ℝ) ∂m := by
        apply integral_congr_ae
        filter_upwards [hm] with x hx
        change (∫ t in closedBall c (r + b), f (t - x)) = 1
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun _ ht => support_translate hs hx ht), integral_sub_right_eq_self, hi]
      _ = _ := by rw [integral_const, smul_eq_mul, mul_one]
  · rw [integral_integral_swap hG]
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hm] with p hp
    change (∫ t in closedBall c (r + b), f (t - p.1) * f (t - p.2)) = _
    rw [kernel_sub, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro t ht
    rw [support_translate hs hp ht, zero_mul]

/-- Squared spatial norm of the convolution with the restricted measure. -/
def windowEnergy (μ : Measure X) (c : X) (r : ℝ) (f : X → ℝ) : ℝ :=
  ∫ t, (∫ x in closedBall c r, f (t - x) ∂μ) ^ 2

/-- Cauchy–Schwarz on the enlarged ball and the exact expression for
the spatial energy in terms of the normalized autocorrelation. -/
theorem window_bound [IsFiniteMeasureOnCompacts μ] (c : X) {r b : ℝ}
    (hr : 0 < r) (hb : 0 ≤ b) {f : X → ℝ} (hf : Continuous f)
    (hs : Function.support f ⊆ closedBall 0 b) (hi : (∫ x, f x) = 1) :
    μ.real (closedBall c r) ^ 2 ≤ vol (r + b) * windowEnergy μ c r f ∧
    windowEnergy μ c r f = rho * vol r * ∫ z, kernel f z ∂autocorr μ c r := by
  let m := μ.restrict (closedBall c r)
  have : IsFiniteMeasure m :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  let v := volume.restrict (closedBall c (r + b))
  have : IsFiniteMeasure v :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  have hv : v.real univ = vol (r + b) := by
    rw [measureReal_restrict_apply_univ, Measure.addHaar_real_closedBall_center]
    rfl
  obtain ⟨hg, hsq, hm, he⟩ := moments m (c := c) (r := r)
    (ae_restrict_mem measurableSet_closedBall) hf hs hi
  have hw : windowEnergy μ c r f =
      ∫ t in closedBall c (r + b), (∫ x, f (t - x) ∂m) ^ 2 := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    have hz : (∫ x, f (t - x) ∂m) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem (μ := μ) (s := closedBall c r) measurableSet_closedBall]
        with x hx
      exact support_translate hs hx ht
    rw [hz, zero_pow (by decide : 2 ≠ 0)]
  rw [hw]
  constructor
  · have h := mean_sq_le v (hv.symm ▸ Packing.vol_pos (by positivity)) hg hsq
    rw [hm, hv, measureReal_restrict_apply_univ] at h
    exact h
  have hk : StronglyMeasurable (kernel f) :=
    StronglyMeasurable.integral_prod_right (f := fun z t => f (t - z) * f t)
      ((hf.comp (continuous_snd.sub continuous_fst)).mul (hf.comp continuous_snd)).stronglyMeasurable
  have hρ : 0 < rho := by norm_num [rho]
  have hr' := Packing.vol_pos hr
  unfold autocorr
  dsimp only
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (by positivity),
    integral_map (show Measurable (fun p : X × X => p.1 - p.2) from
      measurable_fst.sub measurable_snd).aemeasurable hk.aestronglyMeasurable,
    mul_inv_cancel_left₀ (by positivity : rho * vol r ≠ 0)]
  exact he

private theorem enlarged_volume {r b : ℝ} (hr : 0 < r) (hb : 0 ≤ b) :
    vol (r + b) = (1 + b / r) ^ 4 * vol r := by
  rw [vol, vol, Measure.addHaar_real_closedBall _ _ (by positivity : 0 ≤ r + b),
    Measure.addHaar_real_closedBall _ _ hr.le, finrank_euclideanSpace_fin]
  field_simp

/-- The autocorrelations converge on the correlation kernel of any real
Schwartz function, with the density factor from Fourier duality. -/
theorem correlation_limit (hμ : TB μ) (hd : Density μ a R) (hl : Limit μ a R γ)
    (hp : FourierPair γ ν) {f : X → ℝ} {F : SchwartzMap X ℂ}
    (hF : ∀ x, F x = (f x : ℂ)) :
    Tendsto (fun j => ∫ z, kernel f z ∂autocorr μ (a j) (R j)) atTop
      (𝓝 (rho * ∫ ξ, ‖𝓕 F ξ‖ ^ 2 ∂ν)) := by
  have ht := hl.schwartz hd hμ (𝓕 (powerTest F))
  rw [hp] at ht
  simp only [fourier_powerTest hF, powerTest_apply, integral_complex_ofReal,
    ← Complex.ofReal_mul] at ht
  simpa only [Function.comp_def, Complex.ofReal_re] using
    (Complex.continuous_re.tendsto _).comp ht

/-- The limit formula in Part V. One density factor comes from the
autocorrelation normalization and the other from Fourier duality. -/
theorem energy_limit (hμ : TB μ) (hr : Tendsto R atTop atTop)
    (hd : Density μ a R) (hl : Limit μ a R γ) (hp : FourierPair γ ν)
    {f : X → ℝ} {F : SchwartzMap X ℂ} (hF : ∀ x, F x = (f x : ℂ))
    {b : ℝ} (hb : 0 ≤ b) (hs : Function.support f ⊆ closedBall 0 b)
    (hi : (∫ x, f x) = 1) :
    Tendsto (fun j => windowEnergy μ (a j) (R j) f / (rho ^ 2 * vol (R j)))
      atTop (𝓝 (∫ ξ, ‖𝓕 F ξ‖ ^ 2 ∂ν)) := by
  have := hμ.locallyFinite
  have hf : Continuous f := by
    simpa only [Function.comp_def, hF, Complex.ofReal_re] using
      Complex.continuous_re.comp F.continuous
  have hρ : 0 < rho := by norm_num [rho]
  have ht := (correlation_limit hμ hd hl hp hF).div_const rho
  rw [mul_div_cancel_left₀ _ hρ.ne'] at ht
  refine ht.congr' ?_
  filter_upwards [hr.eventually (eventually_gt_atTop 0)] with j hj
  have hv := Packing.vol_pos hj
  rw [(window_bound (μ := μ) (a j) hj hb hf hs hi).2]
  field_simp

/-- Every real compactly supported Schwartz test of mass one has squared
Fourier modulus of integral at least one against the diffraction measure. -/
theorem one_le_power (hμ : TB μ) (hr : Tendsto R atTop atTop)
    (hd : Density μ a R) (hl : Limit μ a R γ) (hp : FourierPair γ ν)
    {f : X → ℝ} {F : SchwartzMap X ℂ} (hF : ∀ x, F x = (f x : ℂ))
    (hs : HasCompactSupport f) (hi : (∫ x, f x) = 1) :
    1 ≤ ∫ ξ, ‖𝓕 F ξ‖ ^ 2 ∂ν := by
  have := hμ.locallyFinite
  obtain ⟨b, hb⟩ := hs.isCompact.isBounded.subset_closedBall 0
  let d := max b 0
  have hd' : 0 ≤ d := le_max_right _ _
  have hsub : Function.support f ⊆ closedBall 0 d :=
    (subset_tsupport _).trans (hb.trans (closedBall_subset_closedBall (le_max_left _ _)))
  have hf : Continuous f := by
    simpa only [Function.comp_def, hF, Complex.ofReal_re] using
      Complex.continuous_re.comp F.continuous
  have ht := energy_limit hμ hr hd hl hp hF hd' hsub hi
  have hv : Tendsto (fun j => (1 + d / R j) ^ 4) atTop (𝓝 (1 : ℝ)) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := d)).div_atTop hr)).pow 4)
  unfold Density at hd
  suffices rho ^ 2 ≤ 1 * (rho ^ 2 * ∫ ξ, ‖𝓕 F ξ‖ ^ 2 ∂ν) by
    unfold rho at this
    linarith
  refine le_of_tendsto_of_tendsto (hd.pow 2) (hv.mul (ht.const_mul (rho ^ 2))) ?_
  filter_upwards [hr.eventually (eventually_gt_atTop 0)] with j hj
  have h := (window_bound (μ := μ) (a j) hj hd' hf hsub hi).1
  rw [enlarged_volume hj hd'] at h
  have hvj := Packing.vol_pos hj
  rw [div_pow, div_le_iff₀ (by positivity)]
  have hρ : 0 < rho := by norm_num [rho]
  exact h.trans_eq (by field_simp)

/-! ## Isolating the origin -/

private theorem dilated_weight_zero {ξ : X} (hξ : ξ ≠ 0) :
    Tendsto (fun d : ℝ => phaseWeight (d • ξ)) atTop (𝓝 0) := by
  have hn : Tendsto (fun d : ℝ => ‖d • ξ‖) atTop atTop := by
    refine ((tendsto_mul_const_atTop_of_pos (norm_pos_iff.mpr hξ)).mpr
      (show Tendsto (fun d : ℝ => d) atTop atTop from tendsto_id)).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with d hd
    rw [norm_smul, Real.norm_of_nonneg hd]
  have ht : Tendsto (fun d : ℝ => 1 + ‖d • ξ‖) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) hn
  exact tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (n := 10) (by decide)).comp ht)

private theorem dilated_weight_le {d : ℝ} (hd : 1 ≤ d) (ξ : X) :
    phaseWeight (d • ξ) ≤ phaseWeight ξ := by
  unfold phaseWeight
  refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ 10)
  rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans hd)]
  exact add_le_add_right (le_mul_of_one_le_left (norm_nonneg _) hd) _

/-- Dilations of the frequency test converge in integral to the origin mass.
The integrable majorant is independent of the scale once it is at least one. -/
theorem power_limit (hν : TB ν) (F : SchwartzMap X ℂ) (h0 : 𝓕 F 0 = 1) :
    Tendsto (fun d : ℝ => ∫ ξ, ‖𝓕 F (d • ξ)‖ ^ 2 ∂ν) atTop (𝓝 (ν.real {0})) := by
  obtain ⟨A, hA, h⟩ := schwartz_le_phaseWeight (powerTest F)
  have hbound (ξ : X) : ‖𝓕 F ξ‖ ^ 2 ≤ A * phaseWeight ξ := by
    simpa only [powerTest_apply, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      using h ξ
  rw [← integral_indicator_one (μ := ν) (measurableSet_singleton (0 : X))]
  refine tendsto_integral_filter_of_dominated_convergence (fun ξ => A * phaseWeight ξ)
    (Eventually.of_forall fun d => ?_) ?_ (hν.integrable_phaseWeight.const_mul A) ?_
  · have hc : Continuous (fun ξ : X => d • ξ) := by fun_prop
    have hF : Continuous (fun ξ : X => 𝓕 F (d • ξ)) := (𝓕 F).continuous.comp hc
    exact (hF.norm.pow 2).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with d hd
    filter_upwards with ξ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (hbound _).trans (mul_le_mul_of_nonneg_left (dilated_weight_le hd ξ) hA.le)
  · filter_upwards with ξ
    by_cases hξ : ξ = 0
    · subst ξ
      simp [h0]
    rw [indicator_of_notMem (show ξ ∉ ({0} : Set X) from hξ)]
    have hz := (dilated_weight_zero hξ).const_mul A
    rw [mul_zero] at hz
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
      (fun _ => sq_nonneg _) (fun _ => hbound _)

/-- A real test has unit integral exactly when its transform is one at zero. -/
private theorem transform_origin {f : X → ℝ} {F : SchwartzMap X ℂ}
    (hF : ∀ x, F x = (f x : ℂ)) : 𝓕 F 0 = ((∫ x, f x : ℝ) : ℂ) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq, ← integral_complex_ofReal]
  simp [hF]

/-- A mass-preserving dilation in physical space expands the argument of
the Fourier transform by the same factor. -/
private theorem dilate {f : X → ℝ} {F : SchwartzMap X ℂ}
    (hF : ∀ x, F x = (f x : ℂ)) (hs : HasCompactSupport f) (h0 : 𝓕 F 0 = 1)
    {d : ℝ} (hd : 0 < d) :
    ∃ (g : X → ℝ) (G : SchwartzMap X ℂ), (∀ x, G x = (g x : ℂ)) ∧
      HasCompactSupport g ∧ (∫ x, g x) = 1 ∧ ∀ ξ, 𝓕 G ξ = 𝓕 F (d • ξ) := by
  let g := fun x : X => (d ^ 4)⁻¹ * f (d⁻¹ • x)
  let G : SchwartzMap X ℂ := ((d ^ 4)⁻¹ : ℝ) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (LinearEquiv.smulOfNeZero ℝ X d⁻¹ (inv_ne_zero hd.ne')).toContinuousLinearEquiv F
  have hG (x : X) : G x = (g x : ℂ) := by
    change ((d ^ 4)⁻¹ : ℝ) • F (d⁻¹ • x) = _
    simp only [hF, Complex.real_smul, g, Complex.ofReal_mul]
  have hgs : HasCompactSupport g :=
    (hs.comp_homeomorph (Homeomorph.smulOfNeZero d⁻¹ (inv_ne_zero hd.ne'))).comp_left
      (g := fun y => (d ^ 4)⁻¹ * y) (mul_zero _)
  have he (ξ : X) : 𝓕 G ξ = 𝓕 F (d • ξ) := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq, SchwartzMap.fourier_coe, Real.fourier_eq]
    have h := Measure.integral_comp_smul_of_nonneg volume
      (fun x : X => Real.fourierChar (-⟪x, ξ⟫) • G x) d (hR := hd.le)
    rw [finrank_euclideanSpace_fin, Complex.real_smul] at h
    apply mul_left_cancel₀ (show (((d ^ 4)⁻¹ : ℝ) : ℂ) ≠ 0 by positivity)
    rw [← h, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [real_inner_smul_left, real_inner_smul_right]
    change (Real.fourierChar _ : ℂ) * G (d • x) =
      _ * ((Real.fourierChar _ : ℂ) * F x)
    rw [hG, hF]
    simp only [g, inv_smul_smul₀ hd.ne', Complex.ofReal_mul]
    ring
  refine ⟨g, G, hG, hgs, ?_, he⟩
  apply Complex.ofReal_injective
  rw [← transform_origin hG, he, smul_zero, h0, Complex.ofReal_one]

/-- For a translation-bounded measure averaged at the reference density, the
diffraction of any limiting autocorrelation has an atom of mass at least one
at zero. No discreteness assumption or spectral gap enters this estimate. -/
theorem origin_mass (hμ : TB μ) (hr : Tendsto R atTop atTop)
    (hd : Density μ a R) (hl : Limit μ a R γ) (hν : TB ν) (hp : FourierPair γ ν) :
    1 ≤ ν.real {0} := by
  let b : ContDiffBump (0 : X) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let f := b.normed volume
  have hs : HasCompactSupport f := b.hasCompactSupport_normed
  have hc : ContDiff ℝ ∞ f := b.contDiff_normed
  have hi : (∫ x, f x) = 1 := b.integral_normed
  let F : SchwartzMap X ℂ :=
    (hs.comp_left (g := Complex.ofReal) (by simp)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hc)
  have hF (x : X) : F x = (f x : ℂ) := rfl
  have h0 : 𝓕 F 0 = 1 := by rw [transform_origin hF, hi, Complex.ofReal_one]
  apply ge_of_tendsto (power_limit hν F h0)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd'
  obtain ⟨g, G, hG, hgs, hgi, he⟩ := dilate hF hs h0 hd'
  simpa only [he] using one_le_power hμ hr hd hl hp hG hgs hgi

end CentralPeak

/-- The central diffraction peak in Theorem 2, Part V. -/
theorem central_peak : CentralPeak := by
  intro μ hμ a R hr hd γ ν hl hν hp
  have h := CentralPeak.origin_mass hμ.1 hr hd hl hν hp
  have ho : 1 ≤ ν {0} := (ENNReal.one_le_ofReal.mpr h).trans ENNReal.ofReal_toReal_le
  intro s
  rw [Measure.dirac_apply]
  by_cases hs : (0 : X) ∈ s
  · rw [indicator_of_mem hs]
    exact ho.trans (measure_mono (singleton_subset_iff.mpr hs))
  · rw [indicator_of_notMem hs]
    exact zero_le

end Cell
