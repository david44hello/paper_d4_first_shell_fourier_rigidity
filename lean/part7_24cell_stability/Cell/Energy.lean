-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Statements
public import Cell.Fourier
public import Cell.Geometry
public import Cell.Sharp
public import Cell.Volume

@[expose] public section

/-!
# Fourier energy of the overlap and its smooth approximations

The normalized indicator transform `K` satisfies `fourier_h`. The proof of
`Pair.energy_identity` (3) uses a smooth probability density and its
autocorrelation. After testing Fourier duality on the smoothed overlap,
Fatou's lemma gives integrability of the squared modulus of `K`. Dominated
convergence then removes the multiplier.

For (9), `Pair.smooth_energy` and `Pair.smooth_energy_lower` hold at every
positive scale. The last sections establish radial and coordinate
monotonicity by reflection, bound the smoothing error by contraction of
the cell, and reduce the lattice sum to the first two shells and the origin.
-/

noncomputable section
namespace Cell
open MeasureTheory Metric Filter Set FourierTransform
open scoped ENNReal Topology RealInnerProductSpace ComplexConjugate Convolution ContDiff

/-- The normalized Fourier transform of the cell indicator. -/
def K (z : X) : ℂ := (rho : ℂ)⁻¹ * (𝓕 (V.indicator (fun _ => (1 : ℂ)))) z

theorem K_eq_div (z : X) :
    K z = 𝓕 (V.indicator (fun _ => (1 : ℂ))) z / (rho : ℂ) := by
  rw [K, div_eq_mul_inv, mul_comm]

private def transform (f : X → ℝ) (z : X) : ℂ := 𝓕 (fun x => (f x : ℂ)) z

private theorem transform_eq (f : X → ℝ) (z : X) :
    transform f z = ∫ x, phase x z * (f x : ℂ) := by
  rw [transform, Real.fourier_eq]
  rfl

private theorem integrable_phase {f : X → ℝ} (hf : Integrable f) (z : X) :
    Integrable (fun x => phase x z * (f x : ℂ)) := by
  have hp : Continuous (fun x : X => phase x z) := by unfold phase; fun_prop
  refine hf.norm.mono' (hp.aestronglyMeasurable.mul hf.ofReal.aestronglyMeasurable) ?_
  exact Eventually.of_forall fun x => by simp

/-- Splitting the Fourier character between the two factors of a convolution. -/
private theorem transform_convolution {f g : X → ℝ} (hf : Integrable f) (hg : Integrable g)
    (z : X) :
    transform (f ⋆[ContinuousLinearMap.mul ℝ ℝ] g) z = transform f z * transform g z := by
  rw [transform_eq, transform_eq, transform_eq]
  refine Eq.trans ?_ (integral_convolution (ContinuousLinearMap.mul ℂ ℂ)
    (integrable_phase hf z) (integrable_phase hg z))
  apply integral_congr_ae
  filter_upwards with x
  rw [convolution_mul, convolution_mul, ← integral_complex_ofReal, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  have hp : phase x z = phase y z * phase (x - y) z := by
    rw [← phase_add, add_sub_cancel]
  rw [Complex.ofReal_mul, hp]
  ring

private theorem transform_reflect (f : X → ℝ) (z : X) :
    transform (fun x => f (-x)) z = conj (transform f z) := by
  rw [transform_eq, transform_eq, ← integral_conj, ← integral_neg_eq_self _ volume]
  apply integral_congr_ae
  filter_upwards with x
  rw [phase_neg, neg_neg, map_mul, Complex.conj_ofReal]

/-- The autocorrelation of a real density, with reflection in the second factor. -/
def correlation (f : X → ℝ) : X → ℝ :=
  f ⋆[ContinuousLinearMap.mul ℝ ℝ] (fun x => f (-x))

theorem correlation_apply (f : X → ℝ) (x : X) :
    correlation f x = ∫ y, f y * f (y - x) := by
  simp only [correlation, convolution_mul, neg_sub]

theorem fourier_correlation {f : X → ℝ} (hf : Integrable f) (z : X) :
    𝓕 (fun x => (correlation f x : ℂ)) z =
      (‖𝓕 (fun x => (f x : ℂ)) z‖ ^ 2 : ℝ) := by
  change transform (correlation f) z = _
  rw [correlation, transform_convolution hf hf.comp_neg, transform_reflect,
    Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rfl

private theorem transform_zero (f : X → ℝ) : transform f 0 = (∫ x, f x : ℝ) := by
  rw [transform_eq, ← integral_complex_ofReal]
  simp [phase]

private theorem continuous_transform {f : X → ℝ} (hf : Integrable f) :
    Continuous (transform f) := by
  rw [continuous_iff_continuousAt]
  intro z
  unfold ContinuousAt
  simp only [funext (transform_eq f)]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖)
    (Eventually.of_forall fun w => (integrable_phase hf w).aestronglyMeasurable)
    (Eventually.of_forall fun w => Eventually.of_forall fun x => by simp) hf.norm ?_
  filter_upwards with x
  exact (show Continuous (fun w => phase x w * (f x : ℂ)) by unfold phase; fun_prop).continuousAt

private def cellIndicator : X → ℝ := V.indicator (fun _ => 1)

private theorem integrable_cellIndicator : Integrable cellIndicator :=
  (integrable_indicator_iff measurableSet_V).mpr
    (integrableOn_const isCompact_V.measure_lt_top.ne)

private theorem K_eq (z : X) : K z = (rho : ℂ)⁻¹ * transform cellIndicator z := by
  have e : (fun x => (cellIndicator x : ℂ)) = V.indicator (fun _ => (1 : ℂ)) := by
    ext x
    by_cases hx : x ∈ V <;> simp [cellIndicator, hx]
  rw [K, transform, e]

theorem continuous_K : Continuous K := by
  rw [funext K_eq]
  exact continuous_const.mul (continuous_transform integrable_cellIndicator)

@[simp] theorem K_zero : K 0 = 1 := by
  rw [K_eq, transform_zero, cellIndicator, integral_indicator measurableSet_V,
    setIntegral_const, smul_eq_mul, mul_one, volume_V]
  exact inv_mul_cancel₀ (by norm_num [rho])

private theorem h_eq_correlation (x : X) : h x = correlation cellIndicator x / rho := by
  rw [h_eq_integral, correlation_apply, ← integral_indicator measurableSet_V]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ V <;> simp [hy, cellIndicator, Pi.one_def]

/-- The overlap transform is the squared modulus of the normalized cell
transform, multiplied by the density. -/
theorem fourier_h (z : X) :
    𝓕 (fun x => (h x : ℂ)) z = (rho : ℂ) * ‖K z‖ ^ 2 := by
  have hcorr : transform (correlation cellIndicator) z =
      (‖transform cellIndicator z‖ ^ 2 : ℝ) := fourier_correlation integrable_cellIndicator z
  change transform h z = _
  have he : transform h z = transform (correlation cellIndicator) z / rho := by
    rw [transform_eq, transform_eq, ← integral_div]
    apply integral_congr_ae
    filter_upwards with x
    rw [h_eq_correlation, Complex.ofReal_div, mul_div_assoc]
  rw [he, hcorr, K_eq, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num [rho] : 0 ≤ rho)]
  push_cast
  norm_num [rho]
  ring

/-! ## Smoothing by a compactly supported density -/

/-- Convolution of the normalized overlap with a real kernel. -/
def smoothH (β : X → ℝ) : X → ℝ := β ⋆[ContinuousLinearMap.mul ℝ ℝ] h

theorem smoothH_apply (β : X → ℝ) (x : X) :
    smoothH β x = ∫ y, h (x - y) * β y := by
  simp only [smoothH, convolution_mul, mul_comm]

theorem hasCompactSupport_smoothH {β : X → ℝ} (hc : HasCompactSupport β) :
    HasCompactSupport (smoothH β) :=
  hc.convolution _ hasCompactSupport_h

theorem contDiff_smoothH {β : X → ℝ} (hc : HasCompactSupport β) (hd : ContDiff ℝ ∞ β) :
    ContDiff ℝ ∞ (smoothH β) :=
  hc.contDiff_convolution_left _ hd continuous_h.locallyIntegrable

theorem fourier_smoothH {β : X → ℝ} (hi : Integrable β) (z : X) :
    𝓕 (fun x => (smoothH β x : ℂ)) z =
      (rho : ℂ) * ‖K z‖ ^ 2 * 𝓕 (fun x => (β x : ℂ)) z := by
  have hh : Integrable h := continuous_h.integrable_of_hasCompactSupport hasCompactSupport_h
  change transform (smoothH β) z = _
  rw [smoothH, transform_convolution hi hh, transform, transform, fourier_h, mul_comm]

variable {γ ν : Measure X}

/-- Testing duality on the smoothed overlap gives both integrability and the
exact integral, including the cancellation of the density factor. -/
theorem Pair.smoothH_duality (H : Pair γ ν) {β m : X → ℝ}
    (hc : HasCompactSupport β) (hd : ContDiff ℝ ∞ β)
    (hm : ∀ z, 𝓕 (fun x => (β x : ℂ)) z = (m z : ℂ)) :
    Integrable (fun z => ‖K z‖ ^ 2 * m z) γ ∧
    (∫ x, smoothH β x ∂ν) = ∫ z, ‖K z‖ ^ 2 * m z ∂γ := by
  let f : SchwartzMap X ℂ :=
    ((hasCompactSupport_smoothH hc).comp_left (g := Complex.ofReal) (by simp)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (contDiff_smoothH hc hd))
  have hf (x : X) : f x = (smoothH β x : ℂ) := rfl
  have hF (z : X) : 𝓕 f z = (rho : ℂ) * ((‖K z‖ ^ 2 * m z : ℝ) : ℂ) := by
    rw [SchwartzMap.fourier_coe]
    change 𝓕 (fun x => (smoothH β x : ℂ)) z = _
    rw [fourier_smoothH (hd.continuous.integrable_of_hasCompactSupport hc), hm]
    push_cast
    ring
  have hr : (rho : ℂ) ≠ 0 := by norm_num [rho]
  constructor
  · have hi : Integrable (fun z => ((‖K z‖ ^ 2 * m z : ℝ) : ℂ)) γ := by
      refine ((H.tbγ.integrable_schwartz (𝓕 f)).const_mul (rho : ℂ)⁻¹).congr ?_
      filter_upwards with z
      rw [hF, inv_mul_cancel_left₀ hr]
    exact hi.re
  · apply Complex.ofReal_injective
    apply mul_left_cancel₀ hr
    simpa only [hf, hF, integral_const_mul, integral_complex_ofReal] using (H.fourier f).symm

/-- The lower bound and lattice sum of (9) for any smooth probability
kernel with nonnegative Fourier transform. -/
theorem Pair.smoothH_lower (H : Pair γ ν) {β m : X → ℝ}
    (hc : HasCompactSupport β) (hd : ContDiff ℝ ∞ β) (h₁ : (∫ x, β x) = 1)
    (hm : ∀ z, 𝓕 (fun x => (β x : ℂ)) z = (m z : ℂ)) (hn : ∀ z, 0 ≤ m z) :
    1 ≤ (∫ x, smoothH β x ∂ν) ∧ (∑' p : dual, smoothH β p) = 1 := by
  obtain ⟨hi, he⟩ := H.smoothH_duality hc hd hm
  have h0 : m 0 = 1 := by
    apply Complex.ofReal_injective
    rw [← hm]
    exact (transform_zero β).trans (congrArg Complex.ofReal h₁)
  constructor
  · rw [he]
    have hle := integral_mono_measure H.originγ
      (Eventually.of_forall fun z => mul_nonneg (sq_nonneg _) (hn z)) hi
    simpa only [integral_dirac, K_zero, norm_one, one_pow, h0, one_mul] using hle
  · simp only [smoothH_apply]
    exact tsum_smooth_h_dual (hd.continuous.integrable_of_hasCompactSupport hc) h₁

/-! ## Dilations and the approximate identity -/

/-- For a positive scale this dilation preserves the integral in four dimensions.
-/
def dilateKernel (β : X → ℝ) (ε : ℝ) (x : X) : ℝ :=
  (ε ^ 4)⁻¹ * β (ε⁻¹ • x)

theorem contDiff_dilateKernel {β : X → ℝ} (hd : ContDiff ℝ ∞ β) (ε : ℝ) :
    ContDiff ℝ ∞ (dilateKernel β ε) :=
  contDiff_const.mul (hd.comp (show ContDiff ℝ ∞ (fun x : X => ε⁻¹ • x) by fun_prop))

theorem hasCompactSupport_dilateKernel {β : X → ℝ} (hc : HasCompactSupport β)
    {ε : ℝ} (hε : 0 < ε) : HasCompactSupport (dilateKernel β ε) := by
  exact (hc.comp_homeomorph (Homeomorph.smulOfNeZero ε⁻¹ (inv_ne_zero hε.ne'))).comp_left
    (g := fun x => (ε ^ 4)⁻¹ * x) (mul_zero _)

theorem integral_dilateKernel_mul (β : X → ℝ) {ε : ℝ} (hε : 0 < ε) (g : X → ℝ) :
    (∫ x, g x * dilateKernel β ε x) = ∫ x, g (ε • x) * β x := by
  have he := Measure.integral_comp_smul_of_nonneg volume
    (fun x => g x * dilateKernel β ε x) ε (hR := hε.le)
  rw [show Module.finrank ℝ X = 4 by simp [X], smul_eq_mul] at he
  apply mul_left_cancel₀ (show (ε ^ 4)⁻¹ ≠ 0 by positivity)
  rw [← he, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [dilateKernel, inv_smul_smul₀ hε.ne']
  ring

theorem integral_dilateKernel (β : X → ℝ) {ε : ℝ} (hε : 0 < ε) :
    (∫ x, dilateKernel β ε x) = ∫ x, β x := by
  simpa using integral_dilateKernel_mul β hε (fun _ => 1)

theorem smoothH_dilateKernel (β : X → ℝ) {ε : ℝ} (hε : 0 < ε) (x : X) :
    smoothH (dilateKernel β ε) x = ∫ y, h (x - ε • y) * β y := by
  rw [smoothH_apply]
  exact integral_dilateKernel_mul β hε (fun y => h (x - y))

theorem fourier_dilateKernel (β : X → ℝ) {ε : ℝ} (hε : 0 < ε) (z : X) :
    𝓕 (fun x => (dilateKernel β ε x : ℂ)) z = 𝓕 (fun x => (β x : ℂ)) (ε • z) := by
  change transform (dilateKernel β ε) z = transform β (ε • z)
  rw [transform_eq, transform_eq]
  have he := Measure.integral_comp_smul_of_nonneg volume
    (fun x => phase x z * (dilateKernel β ε x : ℂ)) ε (hR := hε.le)
  rw [show Module.finrank ℝ X = 4 by simp [X], Complex.real_smul] at he
  have hne : (((ε ^ 4)⁻¹ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (ε ^ 4)⁻¹ ≠ 0)
  apply mul_left_cancel₀ hne
  rw [← he, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [dilateKernel, inv_smul_smul₀ hε.ne', Complex.ofReal_mul,
    show phase (ε • x) z = phase x (ε • z) by simp [phase, real_inner_smul_left, real_inner_smul_right]]
  ring

private theorem norm_overlap_mul_le {β : X → ℝ} (hn : ∀ y, 0 ≤ β y) (x y : X) :
    ‖h x * β y‖ ≤ β y := by
  rw [Real.norm_of_nonneg (mul_nonneg (h_nonneg x) (hn y))]
  exact mul_le_of_le_one_left (hn y) (h_le_one x)

/-- Pointwise convergence of the smoothed overlaps. -/
theorem tendsto_smoothH {β : X → ℝ} (hi : Integrable β) (hn : ∀ y, 0 ≤ β y)
    (h₁ : (∫ y, β y) = 1) (x : X) :
    Tendsto (fun ε => smoothH (dilateKernel β ε) x) (𝓝[>] (0 : ℝ)) (𝓝 (h x)) := by
  have ht : Tendsto (fun ε : ℝ => ∫ y, h (x - ε • y) * β y) (𝓝[>] 0)
      (𝓝 (∫ y, h x * β y)) := by
    refine tendsto_integral_filter_of_dominated_convergence β ?_ ?_ hi ?_
    · filter_upwards with ε
      have hc : Continuous (fun y : X => h (x - ε • y)) := continuous_h.comp
        (show Continuous (fun y : X => x - ε • y) by fun_prop)
      exact hc.aestronglyMeasurable.mul hi.aestronglyMeasurable
    · exact Eventually.of_forall fun ε => Eventually.of_forall fun y =>
        norm_overlap_mul_le hn _ y
    · filter_upwards with y
      have ht : Continuous (fun ε : ℝ => h (x - ε • y) * β y) :=
        (continuous_h.comp (show Continuous (fun ε : ℝ => x - ε • y) by fun_prop)).mul
          continuous_const
      simpa [ContinuousWithinAt] using ht.continuousWithinAt (x := 0) (s := Ioi 0)
  rw [integral_const_mul, h₁, mul_one] at ht
  exact ht.congr' (eventually_mem_nhdsWithin.mono fun ε hε => (smoothH_dilateKernel β hε x).symm)

/-- The approaching kernels have a common compact support after convolution
with the overlap. This yields convergence against any locally finite measure. -/
theorem tendsto_integral_smoothH [IsLocallyFiniteMeasure ν] {β : X → ℝ}
    (hc : HasCompactSupport β) (hd : ContDiff ℝ ∞ β)
    (hn : ∀ y, 0 ≤ β y) (h₁ : (∫ y, β y) = 1) :
    Tendsto (fun ε => ∫ x, smoothH (dilateKernel β ε) x ∂ν) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x, h x ∂ν)) := by
  let S := (fun p : X × ℝ × X => p.1 + p.2.1 • p.2.2) ''
    (tsupport h ×ˢ (Icc 0 1 ×ˢ tsupport β))
  have hs : IsCompact S :=
    (IsCompact.prod hasCompactSupport_h (isCompact_Icc.prod hc)).image (by fun_prop)
  have hi := hd.continuous.integrable_of_hasCompactSupport hc (μ := volume)
  refine tendsto_integral_filter_of_dominated_convergence (S.indicator (fun _ => (1 : ℝ)))
    ?_ ?_ ((integrable_indicator_iff hs.measurableSet).mpr
      (integrableOn_const hs.measure_lt_top.ne)) (Eventually.of_forall (tendsto_smoothH hi hn h₁))
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (contDiff_smoothH (hasCompactSupport_dilateKernel hc hε)
      (contDiff_dilateKernel hd ε)).continuous.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with ε hε hlt
    filter_upwards with x
    rw [smoothH_dilateKernel β hε x]
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx, ← h₁]
      exact norm_integral_le_of_norm_le hi (Eventually.of_forall fun y => norm_overlap_mul_le hn _ y)
    · have hz (y : X) : h (x - ε • y) * β y = 0 := by
        by_contra hne
        obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp hne
        exact hx ⟨(x - ε • y, ε, y), ⟨subset_closure ha, ⟨le_of_lt hε, le_of_lt hlt⟩,
          subset_closure hb⟩, sub_add_cancel _ _⟩
      simp [hz, hx]

/-! ## A smooth probability kernel with nonnegative transform -/

/-- A smooth radial cutoff before normalization. -/
def overlapSeedProfile (x : X) : ℝ := Real.smoothTransition (1 - 4 * ‖x‖ ^ 2)

private theorem contDiff_overlapSeedProfile : ContDiff ℝ ∞ overlapSeedProfile :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul (contDiff_id.norm_sq ℝ)))

private theorem support_overlapSeedProfile : Function.support overlapSeedProfile = ball 0 (1 / 2) := by
  ext x
  rw [Function.mem_support, mem_ball, dist_zero_right, overlapSeedProfile]
  constructor
  · intro h
    by_contra! hx
    exact h (Real.smoothTransition.zero_of_nonpos (by nlinarith))
  · intro hx
    exact (Real.smoothTransition.pos_of_pos (by nlinarith [norm_nonneg x])).ne'

private theorem hasCompactSupport_overlapSeedProfile : HasCompactSupport overlapSeedProfile :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
    (support_overlapSeedProfile.subset.trans ball_subset_closedBall)

private theorem seedMass_pos : 0 < ∫ x, overlapSeedProfile x := by
  apply contDiff_overlapSeedProfile.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    hasCompactSupport_overlapSeedProfile (fun _ => Real.smoothTransition.nonneg _) (x := 0)
  change (0 : X) ∈ Function.support overlapSeedProfile
  rw [support_overlapSeedProfile]
  exact mem_ball_self (by norm_num)

/-- A smooth radial probability density supported in the half unit ball. -/
def overlapSeed (x : X) : ℝ := overlapSeedProfile x / ∫ y, overlapSeedProfile y

/-- The autocorrelation of the seed has integral one and Fourier transform
between zero and one. -/
def overlapKernel := correlation overlapSeed

/-- The squared Fourier modulus of the seed. -/
def overlapMultiplier (z : X) : ℝ := ‖𝓕 (fun x => (overlapSeed x : ℂ)) z‖ ^ 2

theorem contDiff_overlapSeed : ContDiff ℝ ∞ overlapSeed :=
  contDiff_overlapSeedProfile.div_const _

theorem hasCompactSupport_overlapSeed : HasCompactSupport overlapSeed :=
  hasCompactSupport_overlapSeedProfile.comp_left (g := fun t => t / ∫ y, overlapSeedProfile y) (zero_div _)

theorem integrable_overlapSeed : Integrable overlapSeed :=
  contDiff_overlapSeed.continuous.integrable_of_hasCompactSupport hasCompactSupport_overlapSeed

theorem integral_overlapSeed : (∫ x, overlapSeed x) = 1 := by
  unfold overlapSeed
  rw [integral_div, div_self seedMass_pos.ne']

theorem overlapSeed_nonneg (x : X) : 0 ≤ overlapSeed x :=
  div_nonneg (Real.smoothTransition.nonneg _) seedMass_pos.le

theorem overlapSeed_antitone {x y : X} (hxy : ‖x‖ ≤ ‖y‖) : overlapSeed y ≤ overlapSeed x := by
  apply div_le_div_of_nonneg_right _ seedMass_pos.le
  exact Real.smoothTransition.monotone (by nlinarith [norm_nonneg x] :
    1 - 4 * ‖y‖ ^ 2 ≤ 1 - 4 * ‖x‖ ^ 2)

theorem support_overlapSeed : Function.support overlapSeed = ball 0 (1 / 2) := by
  rw [← support_overlapSeedProfile]
  ext x
  simp [Function.mem_support, overlapSeed, seedMass_pos.ne']

theorem contDiff_overlapKernel : ContDiff ℝ ∞ overlapKernel :=
  hasCompactSupport_overlapSeed.contDiff_convolution_left _ contDiff_overlapSeed
    integrable_overlapSeed.comp_neg.locallyIntegrable

theorem overlapKernel_nonneg (x : X) : 0 ≤ overlapKernel x := by
  rw [overlapKernel, correlation_apply]
  exact integral_nonneg fun y => mul_nonneg (overlapSeed_nonneg y) (overlapSeed_nonneg _)

theorem integral_overlapKernel : (∫ x, overlapKernel x) = 1 := by
  rw [overlapKernel, correlation, integral_convolution _ integrable_overlapSeed
    integrable_overlapSeed.comp_neg, integral_neg_eq_self, integral_overlapSeed]
  exact one_mul _

theorem support_overlapKernel : Function.support overlapKernel ⊆ ball 0 1 := by
  intro x hx
  by_contra hn
  apply hx
  rw [overlapKernel, correlation_apply]
  have hz (y : X) : overlapSeed y * overlapSeed (y - x) = 0 := by
    by_contra hne
    have hball (a : X) (ha : overlapSeed a ≠ 0) : ‖a‖ < 1 / 2 := by
      have hmem : a ∈ Function.support overlapSeed := ha
      rwa [support_overlapSeed, mem_ball, dist_zero_right] at hmem
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp hne
    apply hn
    rw [mem_ball, dist_zero_right]
    have ht := norm_sub_le y (y - x)
    rw [sub_sub_cancel] at ht
    linarith [hball _ h₁, hball _ h₂]
  simp [hz]

theorem hasCompactSupport_overlapKernel : HasCompactSupport overlapKernel :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1)
    (support_overlapKernel.trans ball_subset_closedBall)

theorem integrable_overlapKernel : Integrable overlapKernel :=
  contDiff_overlapKernel.continuous.integrable_of_hasCompactSupport hasCompactSupport_overlapKernel

theorem overlapKernel_pos_zero : 0 < overlapKernel 0 := by
  have hp : overlapSeed 0 ≠ 0 := by
    change (0 : X) ∈ Function.support overlapSeed
    rw [support_overlapSeed]
    exact mem_ball_self (by norm_num)
  rw [overlapKernel, correlation_apply]
  simp only [sub_zero, ← sq]
  exact (contDiff_overlapSeed.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (hasCompactSupport_overlapSeed.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num)) (fun _ => sq_nonneg _)
    (x := 0) (pow_ne_zero _ hp)

theorem fourier_overlapKernel (z : X) :
    𝓕 (fun x => (overlapKernel x : ℂ)) z = (overlapMultiplier z : ℂ) :=
  fourier_correlation integrable_overlapSeed z

theorem continuous_overlapMultiplier : Continuous overlapMultiplier :=
  (continuous_transform integrable_overlapSeed).norm.pow 2

theorem overlapMultiplier_nonneg (z : X) : 0 ≤ overlapMultiplier z := sq_nonneg _

theorem overlapMultiplier_le_one (z : X) : overlapMultiplier z ≤ 1 := by
  have ht := Real.norm_fourier_le_integral_norm (fun x => (overlapKernel x : ℂ)) z
  simp only [fourier_overlapKernel, Complex.norm_real, Real.norm_of_nonneg (overlapMultiplier_nonneg _),
    Real.norm_of_nonneg (overlapKernel_nonneg _), integral_overlapKernel] at ht
  exact ht

@[simp] theorem overlapMultiplier_zero : overlapMultiplier 0 = 1 := by
  apply Complex.ofReal_injective
  rw [← fourier_overlapKernel]
  exact (transform_zero overlapKernel).trans (congrArg Complex.ofReal integral_overlapKernel)

/-! ## Duality at positive scales and at the limit -/

/-- Exact smoothed energy at any positive scale. -/
theorem Pair.smooth_energy (H : Pair γ ν) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun z => ‖K z‖ ^ 2 * overlapMultiplier (ε • z)) γ ∧
    (∫ x, smoothH (dilateKernel overlapKernel ε) x ∂ν) =
      ∫ z, ‖K z‖ ^ 2 * overlapMultiplier (ε • z) ∂γ :=
  H.smoothH_duality (hasCompactSupport_dilateKernel hasCompactSupport_overlapKernel hε)
    (contDiff_dilateKernel contDiff_overlapKernel ε)
    (fun z => (fourier_dilateKernel overlapKernel hε z).trans (fourier_overlapKernel _))

/-- Equation (9) for the dilated autocorrelation of a smooth bump. -/
theorem Pair.smooth_energy_lower (H : Pair γ ν) {ε : ℝ} (hε : 0 < ε) :
    1 ≤ (∫ x, smoothH (dilateKernel overlapKernel ε) x ∂ν) ∧
    (∑' p : dual, smoothH (dilateKernel overlapKernel ε) p) = 1 :=
  H.smoothH_lower (m := fun z => overlapMultiplier (ε • z))
    (hasCompactSupport_dilateKernel hasCompactSupport_overlapKernel hε)
    (contDiff_dilateKernel contDiff_overlapKernel ε)
    ((integral_dilateKernel _ hε).trans integral_overlapKernel)
    (fun z => (fourier_dilateKernel _ hε z).trans (fourier_overlapKernel _))
    (fun _ => overlapMultiplier_nonneg _)

private def energyAt (ε : ℝ) (z : X) := ‖K z‖ ^ 2 * overlapMultiplier (ε • z)

private theorem continuous_energyAt (ε : ℝ) : Continuous (energyAt ε) :=
  (continuous_K.norm.pow 2).mul (continuous_overlapMultiplier.comp
    (show Continuous (fun z : X => ε • z) by fun_prop))

private theorem energyAt_nonneg (ε : ℝ) (z : X) : 0 ≤ energyAt ε z :=
  mul_nonneg (sq_nonneg _) (overlapMultiplier_nonneg _)

private theorem tendsto_energyAt (z : X) :
    Tendsto (fun ε => energyAt ε z) (𝓝[>] (0 : ℝ)) (𝓝 (‖K z‖ ^ 2)) := by
  have hc : Continuous (fun ε : ℝ => energyAt ε z) :=
    continuous_const.mul (continuous_overlapMultiplier.comp (continuous_id.smul continuous_const))
  simpa [ContinuousWithinAt, energyAt] using hc.continuousWithinAt (s := Ioi 0) (x := 0)

private theorem Pair.tendsto_energyAt_integral (H : Pair γ ν) :
    Tendsto (fun ε => ∫ z, energyAt ε z ∂γ) (𝓝[>] (0 : ℝ)) (𝓝 (∫ x, h x ∂ν)) := by
  let := H.tbν.locallyFinite
  have ht := tendsto_integral_smoothH (ν := ν) hasCompactSupport_overlapKernel
    contDiff_overlapKernel overlapKernel_nonneg integral_overlapKernel
  exact ht.congr' (eventually_mem_nhdsWithin.mono fun ε hε => (H.smooth_energy hε).2)

/-- Fatou's lemma gives integrability before removing the Fourier multiplier. -/
theorem Pair.integrable_K_sq (H : Pair γ ν) : Integrable (fun z => ‖K z‖ ^ 2) γ := by
  refine ⟨(continuous_K.norm.pow 2).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => sq_nonneg _)).mpr ?_⟩
  have ht : Tendsto (fun ε => ∫⁻ z, ENNReal.ofReal (energyAt ε z) ∂γ) (𝓝[>] (0 : ℝ))
      (𝓝 (ENNReal.ofReal (∫ x, h x ∂ν))) := by
    refine (ENNReal.tendsto_ofReal H.tendsto_energyAt_integral).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact ofReal_integral_eq_lintegral_ofReal (H.smooth_energy hε).1
      (Eventually.of_forall (energyAt_nonneg ε))
  have hfatou := lintegral_liminf_le (μ := γ) (u := 𝓝[>] (0 : ℝ))
    (f := fun ε z => ENNReal.ofReal (energyAt ε z))
    (fun ε => (continuous_energyAt ε).measurable.ennreal_ofReal)
  rw [ht.liminf_eq] at hfatou
  simp only [(ENNReal.tendsto_ofReal (tendsto_energyAt _)).liminf_eq] at hfatou
  exact hfatou.trans_lt ENNReal.ofReal_lt_top

/-- Removing the bounded multipliers by dominated convergence. -/
theorem Pair.integral_K_sq (H : Pair γ ν) :
    (∫ z, ‖K z‖ ^ 2 ∂γ) = ∫ x, h x ∂ν := by
  refine tendsto_nhds_unique ?_ H.tendsto_energyAt_integral
  refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖K z‖ ^ 2)
    (Eventually.of_forall fun ε => (continuous_energyAt ε).aestronglyMeasurable)
    ?_ H.integrable_K_sq (Eventually.of_forall tendsto_energyAt)
  filter_upwards with ε
  filter_upwards with z
  rw [Real.norm_of_nonneg (energyAt_nonneg ε z)]
  exact mul_le_of_le_one_right (sq_nonneg _) (overlapMultiplier_le_one _)

theorem Pair.integral_K_sq_eq_one_add_E (H : Pair γ ν) :
    (∫ z, ‖K z‖ ^ 2 ∂γ) = 1 + E ν := by
  let := H.tbν.locallyFinite
  have hi : Integrable h ν := continuous_h.integrable_of_hasCompactSupport hasCompactSupport_h
  rw [H.integral_K_sq, ← excess_add H.originν hi, h_zero, add_comm]

/-- The physical form of the excess, equation (3). -/
theorem Pair.energy_identity (H : Pair γ ν) :
    E ν = ∫ z, ‖K z‖ ^ 2 ∂(γ - Measure.dirac 0) := by
  have he := H.integral_K_sq_eq_one_add_E
  conv_lhs at he => rw [← Measure.sub_add_cancel_of_le H.originγ]
  rw [integral_add_measure (H.integrable_K_sq.mono_measure Measure.sub_le)
    (integrable_dirac (by simp)), integral_dirac, K_zero, norm_one, one_pow, add_comm] at he
  exact (add_left_cancel he).symm

theorem Pair.originγ_le (H : Pair γ ν) : γ.real {0} ≤ 1 + E ν := by
  have hle := setIntegral_le_integral (s := ({0} : Set X)) H.integrable_K_sq
    (Eventually.of_forall fun z => sq_nonneg _)
  rw [integral_singleton, K_zero, norm_one, one_pow, smul_eq_mul, mul_one,
    H.integral_K_sq_eq_one_add_E] at hle
  exact hle

theorem Pair.physical_atom (H : Pair γ ν) : γ.real {0} - 1 ≤ E ν := by
  linarith only [H.originγ_le]

/-- Smoothing can only decrease the total overlap integral of a Fourier pair. -/
theorem Pair.smooth_energy_upper (H : Pair γ ν) {ε : ℝ} (hε : 0 < ε) :
    (∫ x, smoothH (dilateKernel overlapKernel ε) x ∂ν) ≤ 1 + E ν := by
  obtain ⟨hi, he⟩ := H.smooth_energy hε
  rw [he, ← H.integral_K_sq_eq_one_add_E]
  exact integral_mono hi H.integrable_K_sq fun _ =>
    mul_le_of_le_one_right (sq_nonneg _) (overlapMultiplier_le_one _)

/-! ## Radiality and coordinate monotonicity -/

theorem overlapKernel_radial (x y : X) (hxy : ‖x‖ = ‖y‖) :
    overlapKernel x = overlapKernel y := by
  let O : Orientation := (Submodule.span ℝ ({x - y} : Set X))ᗮ.reflection
  have hO : O x = y := Submodule.reflection_sub hxy
  have hs (z : X) : overlapSeed (O z) = overlapSeed z :=
    le_antisymm (overlapSeed_antitone (O.norm_map z).ge) (overlapSeed_antitone (O.norm_map z).le)
  rw [overlapKernel, correlation_apply, correlation_apply, ← hO,
    ← O.measurePreserving.integral_comp O.toHomeomorph.measurableEmbedding
      (fun t => overlapSeed t * overlapSeed (t - O x))]
  apply integral_congr_ae
  filter_upwards with t
  rw [← map_sub, hs, hs]

theorem overlapKernel_pos_near_zero : ∀ᶠ x in 𝓝 (0 : X), 0 < overlapKernel x :=
  contDiff_overlapKernel.continuous.continuousAt.eventually (lt_mem_nhds overlapKernel_pos_zero)

/-- Decreasing in the absolute value of a single coordinate when the
remaining three coordinates are fixed. -/
def CoordinateAntitone (f : X → ℝ) : Prop :=
  ∀ (i : Fin 4) (x y : X), (∀ j, j ≠ i → x j = y j) → |x i| ≤ |y i| → f y ≤ f x

private theorem coordinateAntitone_of_norm {f : X → ℝ}
    (hf : ∀ {x y}, ‖x‖ ≤ ‖y‖ → f y ≤ f x) : CoordinateAntitone f := by
  intro i x y hxy hi
  apply hf
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hj : j = i
  · subst j
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hi _
  · rw [hxy j hj]

private def reverseCoordinate (i : Fin 4) (t : X) : X :=
  WithLp.toLp 2 (fun j => if j = i then -t j else t j)

private theorem reverseCoordinate_inv (i : Fin 4) (t : X) :
    reverseCoordinate i (reverseCoordinate i t) = t := by
  ext j
  by_cases hj : j = i <;> simp [reverseCoordinate, hj]

private def coordinateReflection (i : Fin 4) : Orientation where
  toFun := reverseCoordinate i
  invFun := reverseCoordinate i
  left_inv := reverseCoordinate_inv i
  right_inv := reverseCoordinate_inv i
  map_add' := by
    intro x y
    ext j
    by_cases hj : j = i <;> simp [reverseCoordinate, hj, add_comm]
  map_smul' := by
    intro c x
    ext j
    by_cases hj : j = i <;> simp [reverseCoordinate, hj]
  norm_map' := by
    intro x
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j = i <;> simp [reverseCoordinate, hj]

private theorem compare_reflected {a b t : ℝ} (hab : |a| ≤ |b|) (hne : a ≠ b) :
    (|t - a| ≤ |t - b| ∧ |t| ≤ |a + b - t|) ∨
    (|t - b| ≤ |t - a| ∧ |a + b - t| ≤ |t|) := by
  have he : ((a + b - t)^2 - t^2) * (a - b)^2 =
      (b^2 - a^2) * ((t - b)^2 - (t - a)^2) := by ring
  have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hn := sub_nonneg.mpr (sq_le_sq.mpr hab)
  rcases le_total |t - a| |t - b| with ht | ht
  · left
    refine ⟨ht, sq_le_sq.mp (sub_nonneg.mp ?_)⟩
    apply nonneg_of_mul_nonneg_left _ hp
    rw [he]
    exact mul_nonneg hn (sub_nonneg.mpr (sq_le_sq.mpr ht))
  · right
    refine ⟨ht, sq_le_sq.mp (sub_nonpos.mp ?_)⟩
    apply nonpos_of_mul_nonpos_left _ hp
    rw [he]
    exact mul_nonpos_of_nonneg_of_nonpos hn (sub_nonpos.mpr (sq_le_sq.mpr ht))

/-- Pair each point of integration with its reflection across the midpoint
of the two arguments. The larger values of the factors occur together
for the argument closer to the coordinate hyperplane. -/
theorem CoordinateAntitone.integral_mul_sub {f g : X → ℝ}
    (hf : CoordinateAntitone f) (hg : CoordinateAntitone g)
    (hi : ∀ x, Integrable (fun t => f t * g (t - x))) :
    CoordinateAntitone (fun x => ∫ t, f t * g (t - x)) := by
  intro i x y hxy hi'
  by_cases heq : x i = y i
  · have : x = y := by
      ext j
      by_cases hj : j = i
      · exact hj ▸ heq
      · exact hxy j hj
    rw [this]
  let v : X := PiLp.single 2 i (x i + y i)
  let R := coordinateReflection i
  let σ : X → X := fun t => R t + v
  have hσ : MeasurePreserving σ volume volume :=
    (measurePreserving_add_right volume v).comp R.measurePreserving
  have hEmb : MeasurableEmbedding σ :=
    (Homeomorph.addRight v).measurableEmbedding.comp R.toHomeomorph.measurableEmbedding
  let F (a t : X) := f t * g (t - a)
  have hcomp (a : X) : Integrable (F a ∘ σ) :=
    hσ.integrable_comp_of_integrable (hi a)
  have hdouble (a : X) : (∫ t, F a t + F a (σ t)) = 2 * ∫ t, F a t := by
    calc
      _ = (∫ t, F a t) + ∫ t, F a (σ t) := integral_add (hi a) (hcomp a)
      _ = _ := by rw [hσ.integral_comp hEmb (F a), two_mul]
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 2)
  change 2 * (∫ t, F y t) ≤ 2 * ∫ t, F x t
  rw [← hdouble, ← hdouble]
  refine integral_mono ((hi y).add (hcomp y)) ((hi x).add (hcomp x)) ?_
  intro t
  have hfix (j : Fin 4) (hj : j ≠ i) : σ t j = t j := by
    change (reverseCoordinate i t + v) j = _
    simp [v, reverseCoordinate, hj]
  have hswap : σ t i = x i + y i - t i := by
    change (reverseCoordinate i t + v) i = _
    simp [v, reverseCoordinate, sub_eq_add_neg, add_comm]
  have hg' (a b : X) (h : ∀ j, j ≠ i → a j = b j) (he : |a i| = |b i|) :
      g a = g b :=
    le_antisymm (hg i b a (fun j hj => (h j hj).symm) he.ge) (hg i a b h he.le)
  have e₁ : g (σ t - y) = g (t - x) := by
    apply hg'
    · intro j hj
      simp [hfix j hj, hxy j hj]
    · simp only [PiLp.sub_apply, hswap]
      rw [show x i + y i - t i - y i = x i - t i by ring, abs_sub_comm]
  have e₂ : g (σ t - x) = g (t - y) := by
    apply hg'
    · intro j hj
      simp [hfix j hj, hxy j hj]
    · simp only [PiLp.sub_apply, hswap]
      rw [show x i + y i - t i - x i = y i - t i by ring, abs_sub_comm]
  change F y t + F y (σ t) ≤ F x t + F x (σ t)
  simp only [F, e₁, e₂]
  have hs (j : Fin 4) (hj : j ≠ i) : (t - x) j = (t - y) j := by simp [hxy j hj]
  rcases compare_reflected (t := t i) hi' heq with ⟨hg₁, hf₁⟩ | ⟨hg₂, hf₂⟩
  · rw [← hswap] at hf₁
    have h := mul_nonneg (sub_nonneg.mpr (hf i t (σ t) (fun j hj => (hfix j hj).symm) hf₁))
      (sub_nonneg.mpr (hg i (t - x) (t - y) hs hg₁))
    linarith only [h]
  · rw [← hswap] at hf₂
    have h := mul_nonneg (sub_nonneg.mpr (hf i (σ t) t hfix hf₂))
      (sub_nonneg.mpr (hg i (t - y) (t - x) (fun j hj => (hs j hj).symm) hg₂))
    linarith only [h]

private theorem integrable_mul_sub {f g : X → ℝ} (hc : HasCompactSupport f)
    (hf : Continuous f) (hg : Continuous g) (x : X) :
    Integrable (fun t => f t * g (t - x)) := by
  have ht : Continuous (fun t => g (t - x)) := hg.comp (continuous_id.sub continuous_const)
  exact (hf.mul ht).integrable_of_hasCompactSupport (hc.mul_right (f' := fun t => g (t - x)))

theorem coordinateAntitone_overlapKernel : CoordinateAntitone overlapKernel := by
  have hs : CoordinateAntitone overlapSeed := coordinateAntitone_of_norm overlapSeed_antitone
  unfold overlapKernel
  rw [funext (correlation_apply overlapSeed)]
  exact hs.integral_mul_sub hs (integrable_mul_sub hasCompactSupport_overlapSeed
    contDiff_overlapSeed.continuous contDiff_overlapSeed.continuous)

/-- The probability kernel is nonincreasing with radius. -/
theorem overlapKernel_antitone {x y : X} (hxy : ‖x‖ ≤ ‖y‖) :
    overlapKernel y ≤ overlapKernel x := by
  let p : X → X := fun t => PiLp.single 2 0 ‖t‖
  have he (t : X) : ‖t‖ = ‖p t‖ := by simp [p, PiLp.norm_single]
  rw [overlapKernel_radial y _ (he y), overlapKernel_radial x _ (he x)]
  apply coordinateAntitone_overlapKernel 0
  · intro j hj
    simp [p, hj]
  · simpa [p] using hxy

private theorem coordinateAntitone_cellIndicator : CoordinateAntitone cellIndicator := by
  intro i x y hxy hi
  have hall (j : Fin 4) : |x j| ≤ |y j| := by
    by_cases hj : j = i
    · simpa [hj] using hi
    · rw [hxy j hj]
  by_cases hy : y ∈ V
  · have hx : x ∈ V := ⟨fun j => (hall j).trans (hy.1 j),
      (Finset.sum_le_sum fun j _ => hall j).trans hy.2⟩
    simp [cellIndicator, hx, hy]
  · by_cases hx : x ∈ V <;> simp [cellIndicator, hx, hy]

theorem coordinateAntitone_h : CoordinateAntitone h := by
  have hi (x : X) : Integrable (fun t => cellIndicator t * cellIndicator (t - x)) := by
    refine integrable_cellIndicator.mul_bdd (c := 1)
      (integrable_cellIndicator.comp_sub_right x).aestronglyMeasurable ?_
    filter_upwards with t
    by_cases ht : t - x ∈ V <;> simp [cellIndicator, ht]
  have hm := coordinateAntitone_cellIndicator.integral_mul_sub coordinateAntitone_cellIndicator hi
  intro i x y hxy hi'
  rw [h_eq_correlation, h_eq_correlation, correlation_apply, correlation_apply]
  exact div_le_div_of_nonneg_right (hm i x y hxy hi') (by norm_num [rho])

theorem coordinateAntitone_smoothH {β : X → ℝ} (hc : HasCompactSupport β) (hb : Continuous β)
    (hm : CoordinateAntitone β) : CoordinateAntitone (smoothH β) := by
  have he (x : X) : smoothH β x = ∫ t, β t * h (t - x) := by
    rw [smoothH, convolution_mul]
    apply integral_congr_ae
    filter_upwards with t
    rw [← h_neg (x - t), neg_sub]
  rw [funext he]
  exact hm.integral_mul_sub coordinateAntitone_h (integrable_mul_sub hc hb continuous_h)

theorem coordinateAntitone_smoothH_dilate {ε : ℝ} (hε : 0 < ε) :
    CoordinateAntitone (smoothH (dilateKernel overlapKernel ε)) := by
  apply coordinateAntitone_smoothH (hasCompactSupport_dilateKernel hasCompactSupport_overlapKernel hε)
    (contDiff_dilateKernel contDiff_overlapKernel ε).continuous
  apply coordinateAntitone_of_norm
  intro x y hxy
  apply mul_le_mul_of_nonneg_left (overlapKernel_antitone ?_) (by positivity)
  rw [norm_smul, norm_smul]
  exact mul_le_mul_of_nonneg_left hxy (norm_nonneg _)

theorem CoordinateAntitone.le_of_abs_le {f : X → ℝ} (hf : CoordinateAntitone f)
    {x y : X} (hxy : ∀ i, |x i| ≤ |y i|) : f y ≤ f x := by
  let p (s : Finset (Fin 4)) : X := WithLp.toLp 2 (fun j => if j ∈ s then y j else x j)
  have h (s : Finset (Fin 4)) : f (p s) ≤ f x := by
    induction s using Finset.induction_on with
    | empty =>
      have hp : p ∅ = x := by ext j; simp [p]
      rw [hp]
    | @insert i s hi ih =>
      refine le_trans (hf i (p s) _ ?_ ?_) ih
      · intro j hj
        simp [p, hj]
      · simpa [p, hi] using hxy i
  have he : p Finset.univ = y := by ext j; simp [p]
  rw [← he]
  exact h _

theorem CoordinateAntitone.maximum {f : X → ℝ} (hf : CoordinateAntitone f) (x : X) :
    f x ≤ f 0 :=
  hf.le_of_abs_le (by simp)

theorem smoothH_dilate_maximum {ε : ℝ} (hε : 0 < ε) (x : X) :
    smoothH (dilateKernel overlapKernel ε) x ≤ smoothH (dilateKernel overlapKernel ε) 0 :=
  (coordinateAntitone_smoothH_dilate hε).maximum x

theorem smoothH_dilate_mem_Icc {ε : ℝ} (hε : 0 < ε) (x : X) :
    smoothH (dilateKernel overlapKernel ε) x ∈ Icc (0 : ℝ) 1 := by
  rw [smoothH_dilateKernel _ hε]
  constructor
  · exact integral_nonneg fun y => mul_nonneg (h_nonneg _) (overlapKernel_nonneg y)
  · refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs, ← integral_overlapKernel]
    exact norm_integral_le_of_norm_le integrable_overlapKernel
      (Eventually.of_forall fun y => norm_overlap_mul_le overlapKernel_nonneg _ y)

/-! ## Quantitative control of the smoothing error -/

/-- The overlap lost under translation is bounded by the loss at the origin. -/
theorem h_sub_le_one_sub (x y : X) : h x - h y ≤ 1 - h (y - x) := by
  let A (z : X) := {t | t ∈ V ∧ t - z ∈ V}
  have hs (z : X) : A z ⊆ V := fun _ ht => ht.1
  have hm (z : X) : MeasurableSet (A z) := measurableSet_V.inter
    (measurableSet_V.preimage (show Measurable (fun t => t - z) by fun_prop))
  let B := V \ A (y - x)
  let T := (fun t => t - x) ⁻¹' B
  have hT : volume T = volume B :=
    (measurePreserving_sub_right volume x).measure_preimage
      (measurableSet_V.diff (hm _)).nullMeasurableSet
  have hsub : A x ⊆ A y ∪ T := by
    rintro t ⟨ht, hx⟩
    by_cases hy : t - y ∈ V
    · exact Or.inl ⟨ht, hy⟩
    · exact Or.inr ⟨hx, fun hn => hy (by simpa [sub_sub_sub_cancel_right] using hn.2)⟩
  have hfin : volume T < ⊤ := hT.trans_lt (measure_lt_top_mono sdiff_subset isCompact_V.measure_lt_top)
  have hle := (measureReal_mono (μ := volume) hsub (measure_union_lt_top
    (measure_lt_top_mono (hs y) isCompact_V.measure_lt_top) hfin).ne).trans
      (measureReal_union_le _ _)
  have hT' : volume.real T = volume.real V - volume.real (A (y - x)) := by
    rw [measureReal_def, hT, ← measureReal_def]
    exact measureReal_sdiff (hs _) (hm _) isCompact_V.measure_lt_top.ne
  rw [hT', volume_V] at hle
  change volume.real (A x) / rho - volume.real (A y) / rho ≤ 1 - volume.real (A (y - x)) / rho
  unfold rho at *
  linarith only [hle]

open scoped Pointwise in
/-- The ball of radius one quarter lies in the cell. Contracting the cell
by the factor `1 - r` thus leaves room for a shift of size `r / 4`. -/
private theorem overlap_contraction {z : X} {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (hz : ‖z‖ ≤ r / 4) : (1 - r) ^ 4 ≤ h z := by
  have hcoord (i : Fin 4) : |(r⁻¹ • -z) i| ≤ 1 / 4 := by
    have ha : |z i| ≤ r / 4 := by simpa using (PiLp.norm_apply_le z i).trans hz
    rw [PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, abs_mul, abs_neg,
      abs_of_pos (inv_pos.mpr hr), inv_mul_le_iff₀ hr]
    linarith
  have hv : r⁻¹ • -z ∈ V := by
    refine ⟨fun i => (hcoord i).trans (by norm_num), ?_⟩
    exact (Finset.sum_le_sum fun i _ => hcoord i).trans (by norm_num)
  have hsub : (1 - r) • V ⊆ {t | t ∈ V ∧ t - z ∈ V} := by
    rintro _ ⟨u, hu, rfl⟩
    have hh := fun {w : X} (hw : w ∈ V) =>
      convex_V hu hw (sub_nonneg.mpr hr') hr.le (sub_add_cancel _ _)
    constructor
    · simpa using hh (show (0 : X) ∈ V by simp [V])
    · simpa [smul_inv_smul₀ hr.ne', sub_eq_add_neg] using hh hv
  have hfin : volume {t | t ∈ V ∧ t - z ∈ V} < ⊤ :=
    measure_lt_top_mono (show {t | t ∈ V ∧ t - z ∈ V} ⊆ V from fun _ ht => ht.1)
      isCompact_V.measure_lt_top
  have hle := measureReal_mono hsub hfin.ne
  have hvol : volume.real ((1 - r) • V) = (1 - r)^4 * rho := by
    rw [measureReal_def, Measure.addHaar_smul_of_nonneg _ (sub_nonneg.mpr hr'),
      show Module.finrank ℝ X = 4 by simp [X], ENNReal.toReal_mul, ENNReal.toReal_ofReal
        (by positivity), ← measureReal_def, volume_V]
  rw [hvol] at hle
  exact (le_div_iff₀ (by norm_num [rho] : 0 < rho)).mpr hle

theorem one_sub_h_le (z : X) : 1 - h z ≤ 16 * ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz]
  by_cases hlarge : 1 ≤ 4 * ‖z‖
  · linarith [h_nonneg z]
  have hpos := norm_pos_iff.mpr hz
  have he := overlap_contraction (z := z) (r := 4 * ‖z‖) (by positivity) (by linarith)
    (by linarith)
  have haux : 0 ≤ (4 * ‖z‖)^2 * ((4 * ‖z‖ - 2)^2 + 2) := by positivity
  nlinarith only [he, haux]

theorem abs_h_sub_le (x y : X) : |h x - h y| ≤ 16 * ‖x - y‖ := by
  refine abs_sub_le_iff.mpr ⟨?_, (h_sub_le_one_sub y x).trans (one_sub_h_le _)⟩
  rw [norm_sub_rev]
  exact (h_sub_le_one_sub x y).trans (one_sub_h_le _)

theorem lipschitzWith_h : LipschitzWith 16 h :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simpa [Real.dist_eq, dist_eq_norm] using abs_h_sub_le x y

private theorem integral_overlap_difference {f g : X → X} (hf : Continuous f)
    (hg : Continuous g) {r : ℝ} (hr : ∀ y : X, ‖y‖ < 1 → ‖f y - g y‖ ≤ r) :
    |(∫ y, h (f y) * overlapKernel y) - (∫ y, h (g y) * overlapKernel y)| ≤ 16 * r := by
  have hi (a : X → X) (ha : Continuous a) : Integrable (fun y => h (a y) * overlapKernel y) :=
    integrable_overlapKernel.bdd_mul (c := 1) (continuous_h.comp ha).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (h_nonneg _)]
        exact h_le_one _)
  rw [← integral_sub (hi _ hf) (hi _ hg), ← Real.norm_eq_abs]
  have h1 : (∫ y, 16 * r * overlapKernel y) = 16 * r := by
    rw [integral_const_mul, integral_overlapKernel, mul_one]
  refine (norm_integral_le_of_norm_le (integrable_overlapKernel.const_mul (16 * r)) ?_).trans_eq h1
  filter_upwards with y
  by_cases hy : overlapKernel y = 0
  · simp [hy]
  have hnorm := support_overlapKernel (show y ∈ Function.support overlapKernel from hy)
  rw [mem_ball, dist_zero_right] at hnorm
  rw [← sub_mul, norm_mul, Real.norm_of_nonneg (overlapKernel_nonneg y), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((abs_h_sub_le _ _).trans
    (mul_le_mul_of_nonneg_left (hr y hnorm) (by norm_num))) (overlapKernel_nonneg y)

/-- The smoothing error is uniform in the evaluation point. -/
theorem smoothH_dilate_error {ε : ℝ} (hε : 0 < ε) (x : X) :
    |smoothH (dilateKernel overlapKernel ε) x - h x| ≤ 16 * ε := by
  rw [smoothH_dilateKernel _ hε]
  have he := integral_overlap_difference (f := fun y => x - ε • y) (g := fun _ => x)
    (by fun_prop) continuous_const (r := ε) (by
      intro y hy
      rw [sub_right_comm, sub_self, zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg hε.le]
      exact mul_le_of_le_one_right hε.le hy.le)
  rwa [integral_const_mul, integral_overlapKernel, mul_one] at he

theorem smoothH_dilate_le {ε : ℝ} (hε : 0 < ε) (x : X) :
    smoothH (dilateKernel overlapKernel ε) x ≤ h x + 16 * ε :=
  (sub_le_iff_le_add'.mp (abs_le.mp (smoothH_dilate_error hε x)).2)

/-- Smoothing preserves the Lipschitz bound uniformly in the scale. -/
theorem lipschitzWith_smoothH_dilate {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith 16 (smoothH (dilateKernel overlapKernel ε)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, dist_eq_norm, smoothH_dilateKernel _ hε, smoothH_dilateKernel _ hε]
  norm_num
  exact integral_overlap_difference (f := fun t => x - ε • t) (g := fun t => y - ε • t)
    (by fun_prop) (by fun_prop) (by intro t _; rw [sub_sub_sub_cancel_right])

/-! ## The finite lattice sum at small scales -/

theorem smoothH_dilate_invariant {ε : ℝ} (hε : 0 < ε) (O : Orientation)
    (hO : ∀ x, h (O x) = h x) (x : X) :
    smoothH (dilateKernel overlapKernel ε) (O x) = smoothH (dilateKernel overlapKernel ε) x := by
  rw [smoothH_dilateKernel _ hε, smoothH_dilateKernel _ hε,
    ← O.measurePreserving.integral_comp O.toHomeomorph.measurableEmbedding
      (fun y => h (O x - ε • y) * overlapKernel y)]
  apply integral_congr_ae
  filter_upwards with y
  rw [← map_smul, ← map_sub, hO, overlapKernel_radial _ _ (O.norm_map y)]

theorem smoothH_dilate_even {ε : ℝ} (hε : 0 < ε) :
    Function.Even (smoothH (dilateKernel overlapKernel ε)) :=
  smoothH_dilate_invariant hε (LinearIsometryEquiv.neg ℝ) h_neg

theorem smoothH_dilate_le_of_mem_dual {ε : ℝ} (hε : 0 < ε) {p : X} (hp : p ∈ dual)
    (hp₀ : p ≠ 0) : smoothH (dilateKernel overlapKernel ε) p ≤ 16 * ε := by
  simpa only [h_eq_zero_iff.mpr (dual_nonzero_outside_strict_two_V hp hp₀), zero_add]
    using smoothH_dilate_le hε p

open scoped Pointwise in
theorem support_smoothH_dilate {ε : ℝ} (hε : 0 < ε) :
    Function.support (smoothH (dilateKernel overlapKernel ε)) ⊆ ball 0 (Real.sqrt 2 + ε) := by
  intro x hx
  by_contra hn
  apply hx
  rw [smoothH_dilateKernel _ hε]
  have hz (y : X) : h (x - ε • y) * overlapKernel y = 0 := by
    by_contra hne
    obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp hne
    obtain ⟨u, hu, he⟩ := mem_smul_set.mp (support_h_subset ha)
    have h₁ : ‖x - ε • y‖ ≤ Real.sqrt 2 := by
      rw [← he, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.le_sqrt_of_sq_le (by nlinarith [norm_sq_le_of_mem_V hu])
    have hy := support_overlapKernel hb
    rw [mem_ball, dist_zero_right] at hy
    have h₂ : ‖ε • y‖ < ε := by
      rw [norm_smul, Real.norm_of_nonneg hε.le]
      exact mul_lt_of_lt_one_right hε hy
    apply hn
    rw [mem_ball, dist_zero_right]
    have ht := norm_add_le (x - ε • y) (ε • y)
    rw [sub_add_cancel] at ht
    exact ht.trans_lt (add_lt_add_of_le_of_lt h₁ h₂)
  simp [hz]

/-- The second shell of the dual lattice. -/
def dualSecondShell : Finset X :=
  (show {p : X | p ∈ dual ∧ ‖p‖ ^ 2 = 2}.Finite from by
    have hf := ((isCompact_closedBall (0 : X) 2).inter_right isClosed_dual).finite
      (isDiscrete_dual.mono inter_subset_right)
    refine hf.subset ?_
    rintro p ⟨hp, he⟩
    exact ⟨by rw [mem_closedBall, dist_zero_right]; nlinarith, hp⟩).toFinset

theorem mem_dualSecondShell {p : X} :
    p ∈ dualSecondShell ↔ p ∈ dual ∧ ‖p‖ ^ 2 = 2 := by
  simp [dualSecondShell]

theorem smoothH_dilate_dual_support {ε : ℝ} (hε : 0 < ε) (hsmall : ε ≤ 1 / 6)
    {p : X} (hp : p ∈ dual) (hne : smoothH (dilateKernel overlapKernel ε) p ≠ 0) :
    p = 0 ∨ p ∈ U ∨ p ∈ dualSecondShell := by
  by_cases hp₀ : p = 0
  · exact Or.inl hp₀
  by_cases hu : p ∈ U
  · exact Or.inr (Or.inl hu)
  have hnorm := support_smoothH_dilate hε hne
  rw [mem_ball, dist_zero_right] at hnorm
  have hs : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hl : ‖p‖ ^ 2 < 3 := by
    have hb : ‖p‖ < 5 / 3 := by linarith
    nlinarith [norm_nonneg p]
  obtain ⟨n, hn⟩ := norm_sq_integral_dual hp
  have hn' : n < 3 := by exact_mod_cast (hn ▸ hl : (n : ℝ) < 3)
  refine Or.inr (Or.inr (mem_dualSecondShell.mpr ⟨hp, le_antisymm ?_
    (two_le_norm_sq_of_nonunit_dual hp hp₀ hu)⟩))
  rw [hn]
  exact_mod_cast (show n ≤ 2 by omega)

/-- The tiling side of (9) only uses the origin and the first two shells. -/
theorem sum_smoothH_dilate {ε : ℝ} (hε : 0 < ε) (hsmall : ε ≤ 1 / 6) :
    smoothH (dilateKernel overlapKernel ε) 0 +
      (∑ u ∈ finite_unitDirections.toFinset, smoothH (dilateKernel overlapKernel ε) u) +
      (∑ p ∈ dualSecondShell, smoothH (dilateKernel overlapKernel ε) p) = 1 := by
  classical
  let f := smoothH (dilateKernel overlapKernel ε)
  let s := finite_unitDirections.toFinset
  have hs (p : X) : p ∈ s ↔ p ∈ U := finite_unitDirections.mem_toFinset
  have hd : Disjoint s dualSecondShell := by
    refine Finset.disjoint_left.mpr fun p hp hv => ?_
    have hu := ((hs p).mp hp).2
    have he := (mem_dualSecondShell.mp hv).2
    norm_num [hu] at he
  have h₀ : (0 : X) ∉ s ∪ dualSecondShell := by simp [hs, mem_dualSecondShell, U]
  have hi := (contDiff_dilateKernel contDiff_overlapKernel ε).continuous.integrable_of_hasCompactSupport
    (μ := volume) (hasCompactSupport_dilateKernel hasCompactSupport_overlapKernel hε)
  have hsum : (∑' p : dual, f p) = 1 := by
    simp only [f, smoothH_apply]
    exact tsum_smooth_h_dual hi ((integral_dilateKernel _ hε).trans integral_overlapKernel)
  rw [tsum_subtype dual f, tsum_eq_sum (s := insert 0 (s ∪ dualSecondShell))] at hsum
  · have he : (∑ p ∈ insert (0 : X) (s ∪ dualSecondShell), dual.indicator f p) =
        ∑ p ∈ insert (0 : X) (s ∪ dualSecondShell), f p := by
      apply Finset.sum_congr rfl
      intro p hp
      apply indicator_of_mem
      simp only [Finset.mem_insert, Finset.mem_union, hs, mem_dualSecondShell] at hp
      rcases hp with rfl | hu | hv
      · exact zero_mem_dual
      · exact hu.1
      · exact hv.1
    rw [he, Finset.sum_insert h₀, Finset.sum_union hd, ← add_assoc] at hsum
    exact hsum
  · intro p hp
    by_cases hd' : p ∈ dual
    · rw [indicator_of_mem hd']
      by_contra hne
      apply hp
      simp only [Finset.mem_insert, Finset.mem_union, hs]
      exact smoothH_dilate_dual_support hε hsmall hd' hne
    · exact indicator_of_notMem hd' _

end Cell
