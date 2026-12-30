-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Unit-Gap Smooth Bump Kernels, Local Bounds, Simplicity, and Half-Density (Part I §§1–2)

Version 1.00. Proves the deterministic unit-gap foundation for Part I of the first diffraction shell paper:
1. Self-convolution of a radial `ContDiffBump` on `ℝ⁴` yields a nonnegative real-valued Fourier
   transform `𝓕 h ≥ 0` with `tsupport h ⊆ B(0, 1)` and `∫ (𝓕 h) = h(0)`.
2. Universal uniform unit-ball count bound `C₀` (`unitGap_uniform_ball_bound`).
3. Simplicity `X.Simple` for every translation-bounded unit-gap configuration (`unitGap_simple`).
4. Rescaled unit-gap probability density kernel `ψ_T` with exact sum `∑ X.mult p * ψ_T(p - t) = 1/2`.
5. Uniform half-density `HalfDensity` for `X` and for any determinant-one linear image `A(X)`
   (`unitGap_halfDensity_det_one`).
-/

@[expose] public section
noncomputable section

namespace FirstShell.UnitGapBasics

open Real MeasureTheory Filter FourierTransform
open scoped InnerProductSpace SchwartzMap Topology ENNReal Classical

/-! ### Volume of Euclidean balls in `ℝ⁴` -/

lemma volume_ball_E4 (x : E4) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball x r) = ENNReal.ofReal (Real.pi ^ 2 / 2 * r ^ 4) := by
  rw [EuclideanSpace.volume_ball (Fin 4) x r, Fintype.card_fin]
  have hgam : Real.Gamma (((4 : ℕ) : ℝ) / 2 + 1) = 2 := by
    rw [show ((4 : ℕ) : ℝ) / 2 + 1 = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hpi : Real.sqrt Real.pi ^ 4 = Real.pi ^ 2 := by
    calc Real.sqrt Real.pi ^ 4 = (Real.sqrt Real.pi ^ 2) ^ 2 := by ring
      _ = Real.pi ^ 2 := by rw [Real.sq_sqrt Real.pi_pos.le]
  rw [hgam, hpi, mul_comm, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hr]

lemma volume_closedBall_E4 (x : E4) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall x r) = ENNReal.ofReal (Real.pi ^ 2 / 2 * r ^ 4) := by
  rw [EuclideanSpace.volume_closedBall (Fin 4) x r, Fintype.card_fin]
  have hgam : Real.Gamma (((4 : ℕ) : ℝ) / 2 + 1) = 2 := by
    rw [show ((4 : ℕ) : ℝ) / 2 + 1 = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hpi : Real.sqrt Real.pi ^ 4 = Real.pi ^ 2 := by
    calc Real.sqrt Real.pi ^ 4 = (Real.sqrt Real.pi ^ 2) ^ 2 := by ring
      _ = Real.pi ^ 2 := by rw [Real.sq_sqrt Real.pi_pos.le]
  rw [hgam, hpi, mul_comm, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hr]

lemma volume_real_ball_E4 (x : E4) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball x r) = Real.pi ^ 2 / 2 * r ^ 4 := by
  rw [Measure.real, volume_ball_E4 x hr, ENNReal.toReal_ofReal (by positivity)]

lemma volume_real_closedBall_E4 (x : E4) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall x r) = Real.pi ^ 2 / 2 * r ^ 4 := by
  rw [Measure.real, volume_closedBall_E4 x hr, ENNReal.toReal_ofReal (by positivity)]

/-! ### Self-convolution of a centered radial `ContDiffBump` on `E4` -/

/-- Self-convolution `h(ξ) = ∫ u, b(u) * b(ξ - u) du` of a centered `ContDiffBump`. -/
def bumpConv (b : ContDiffBump (0 : E4)) (ξ : E4) : ℝ :=
  MeasureTheory.convolution (b : E4 → ℝ) (b : E4 → ℝ) (ContinuousLinearMap.mul ℝ ℝ) volume ξ

lemma bump_even (b : ContDiffBump (0 : E4)) (u : E4) : b (-u) = b u := by
  have h := b.sub u
  simpa using h

lemma bumpConv_eq_integral (b : ContDiffBump (0 : E4)) (ξ : E4) :
    bumpConv b ξ = ∫ u : E4, b u * b (ξ - u) ∂volume := by
  simp [bumpConv, MeasureTheory.convolution_def]

lemma bumpConv_zero (b : ContDiffBump (0 : E4)) :
    bumpConv b 0 = ∫ u : E4, (b u) ^ 2 ∂volume := by
  rw [bumpConv_eq_integral]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [zero_sub, bump_even, sq]

lemma bumpConv_nonneg (b : ContDiffBump (0 : E4)) (ξ : E4) : 0 ≤ bumpConv b ξ := by
  rw [bumpConv_eq_integral]
  exact integral_nonneg fun u => mul_nonneg (b.nonneg' u) (b.nonneg' (ξ - u))

lemma bumpConv_le_zero (b : ContDiffBump (0 : E4)) (ξ : E4) : bumpConv b ξ ≤ bumpConv b 0 := by
  rw [bumpConv_eq_integral, bumpConv_zero]
  have hint : Integrable (fun u : E4 => (b u) ^ 2) volume :=
    (b.continuous.pow 2).integrable_of_hasCompactSupport
      (b.hasCompactSupport.comp_left (g := fun y : ℝ => y ^ 2) (zero_pow two_ne_zero))
  have hint_shift : Integrable (fun u : E4 => (b (ξ - u)) ^ 2) volume :=
    hint.comp_sub_left ξ
  have hprod : Integrable (fun u : E4 => b u * b (ξ - u)) volume :=
    (b.continuous.mul (b.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      b.hasCompactSupport.mul_right
  have hle : ∫ u : E4, b u * b (ξ - u) ∂volume ≤
      ∫ u : E4, ((b u) ^ 2 + (b (ξ - u)) ^ 2) / 2 ∂volume := by
    refine integral_mono hprod ((hint.add hint_shift).div_const 2) fun u => ?_
    nlinarith [sq_nonneg (b u - b (ξ - u))]
  have heq_shift : ∫ u : E4, (b (ξ - u)) ^ 2 ∂volume = ∫ u : E4, (b u) ^ 2 ∂volume :=
    MeasureTheory.integral_sub_left_eq_self (fun v => (b v) ^ 2) volume ξ
  rw [integral_div, integral_add hint hint_shift, heq_shift] at hle
  linarith

lemma bumpConv_zero_pos (b : ContDiffBump (0 : E4)) : 0 < bumpConv b 0 := by
  rw [bumpConv_zero]
  have hint : Integrable (fun u : E4 => (b u) ^ 2) volume :=
    (b.continuous.pow 2).integrable_of_hasCompactSupport
      (b.hasCompactSupport.comp_left (g := fun y : ℝ => y ^ 2) (zero_pow two_ne_zero))
  have hge : ∫ u in Metric.ball (0 : E4) b.rIn, (1 : ℝ) ∂volume ≤ ∫ u : E4, (b u) ^ 2 ∂volume := by
    calc ∫ u in Metric.ball (0 : E4) b.rIn, (1 : ℝ) ∂volume
        = ∫ u in Metric.ball (0 : E4) b.rIn, (b u) ^ 2 ∂volume := by
            refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun u hu => ?_
            rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall hu), one_pow]
      _ ≤ ∫ u : E4, (b u) ^ 2 ∂volume :=
            setIntegral_le_integral hint (Eventually.of_forall fun _ => sq_nonneg _)
  have hball_pos : 0 < volume.real (Metric.ball (0 : E4) b.rIn) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 b.rIn_pos).ne' measure_ball_lt_top.ne
  rw [setIntegral_const, smul_eq_mul, mul_one] at hge
  linarith

lemma bumpConv_contDiff (b : ContDiffBump (0 : E4)) : ContDiff ℝ (⊤ : ℕ∞) (bumpConv b) := by
  exact b.hasCompactSupport.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ)
    b.contDiff b.continuous.locallyIntegrable

lemma bumpConv_tsupport_subset (b : ContDiffBump (0 : E4)) :
    tsupport (bumpConv b) ⊆ Metric.closedBall (0 : E4) (2 * b.rOut) := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro ξ hξ
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt; push Not at hgt
  apply hξ
  rw [bumpConv_eq_integral]
  have h0 : ∀ u : E4, b u * b (ξ - u) = 0 := fun u => by
    by_cases hu : ‖u‖ ≤ b.rOut
    · have hvu : b.rOut < ‖ξ - u‖ := by
        have htri : ‖ξ‖ ≤ ‖ξ - u‖ + ‖u‖ := by
          have := norm_add_le (ξ - u) u; simpa using this
        linarith
      have hbv : b (ξ - u) = 0 := by
        by_contra hne
        have hm : ξ - u ∈ tsupport b := subset_tsupport b hne
        rw [b.tsupport_eq, Metric.mem_closedBall, dist_zero_right] at hm
        linarith
      simp [hbv]
    · push Not at hu
      have hbu : b u = 0 := by
        by_contra hne
        have hm : u ∈ tsupport b := subset_tsupport b hne
        rw [b.tsupport_eq, Metric.mem_closedBall, dist_zero_right] at hm
        linarith
      simp [hbu]
  simp [h0]

lemma bumpConv_hasCompactSupport (b : ContDiffBump (0 : E4)) : HasCompactSupport (bumpConv b) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E4) (2 * b.rOut))
    (subset_tsupport (bumpConv b) |>.trans (bumpConv_tsupport_subset b))

/-- Complexified self-convolution `bumpConv b` as a Schwartz function `𝓢(E4, ℂ)`. -/
def bumpConvSchwartz (b : ContDiffBump (0 : E4)) : 𝓢(E4, ℂ) :=
  ((bumpConv_hasCompactSupport b).comp_left (g := Complex.ofReal) Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (bumpConv_contDiff b))

@[simp]
lemma bumpConvSchwartz_apply (b : ContDiffBump (0 : E4)) (ξ : E4) :
    bumpConvSchwartz b ξ = ((bumpConv b ξ : ℝ) : ℂ) := rfl

lemma bumpConvSchwartz_hasCompactSupport (b : ContDiffBump (0 : E4)) :
    HasCompactSupport (bumpConvSchwartz b : E4 → ℂ) :=
  (bumpConv_hasCompactSupport b).comp_left (g := Complex.ofReal) Complex.ofReal_zero

lemma bumpConvSchwartz_tsupport_subset (b : ContDiffBump (0 : E4)) :
    tsupport (bumpConvSchwartz b : E4 → ℂ) ⊆ Metric.closedBall (0 : E4) (2 * b.rOut) := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro ξ hξ
  have hne : bumpConv b ξ ≠ 0 := fun h => hξ (by simp [bumpConvSchwartz_apply, h])
  exact bumpConv_tsupport_subset b (subset_tsupport (bumpConv b) hne)

/-- Real cosine Fourier transform of `b`: `∫ u, cos(2π ⟨u, x⟩) * b(u) du`. -/
def bumpCosFourier (b : ContDiffBump (0 : E4)) (x : E4) : ℝ :=
  ∫ u : E4, Real.cos (2 * Real.pi * ⟪u, x⟫_ℝ) * b u ∂volume

/-- The Fourier transform of `bumpConvSchwartz b` is the real nonnegative square
`(bumpCosFourier b x) ^ 2`. -/
lemma fourier_bumpConvSchwartz (b : ContDiffBump (0 : E4)) (x : E4) :
    (𝓕 (bumpConvSchwartz b)) x = (((bumpCosFourier b x) ^ 2 : ℝ) : ℂ) := by
  have hchar : ∀ (t : ℝ), (Real.fourierChar (-t) : ℂ) =
      ((Real.cos (2 * Real.pi * t) : ℝ) : ℂ) - ((Real.sin (2 * Real.pi * t) : ℝ) : ℂ) * Complex.I := by
    intro t
    rw [Real.fourierChar_apply]
    have harg : (2 * Real.pi * (-t) : ℝ) * Complex.I = ((-(2 * Real.pi * t) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hFb : (∫ u : E4, Real.fourierChar (-(inner ℝ u x : ℝ)) • (b u : ℂ) ∂volume) =
      ((bumpCosFourier b x : ℝ) : ℂ) := by
    have hsin0 : ∫ u : E4, Real.sin (2 * Real.pi * ⟪u, x⟫_ℝ) * b u ∂volume = 0 := by
      have hneg := MeasureTheory.integral_neg_eq_self
        (fun u : E4 => Real.sin (2 * Real.pi * ⟪u, x⟫_ℝ) * b u) volume
      have hfn : (fun u : E4 => Real.sin (2 * Real.pi * ⟪-u, x⟫_ℝ) * b (-u)) =
          fun u : E4 => -(Real.sin (2 * Real.pi * ⟪u, x⟫_ℝ) * b u) := by
        ext u
        rw [inner_neg_left, bump_even b u, mul_neg, Real.sin_neg, neg_mul]
      rw [hfn, integral_neg] at hneg
      linarith
    have hint_cos : Integrable (fun u : E4 => Real.cos (2 * Real.pi * ⟪u, x⟫_ℝ) * b u) volume :=
      ((Real.continuous_cos.comp (by fun_prop)).mul b.continuous).integrable_of_hasCompactSupport
        b.hasCompactSupport.mul_left
    have hint_sin : Integrable (fun u : E4 => Real.sin (2 * Real.pi * ⟪u, x⟫_ℝ) * b u) volume :=
      ((Real.continuous_sin.comp (by fun_prop)).mul b.continuous).integrable_of_hasCompactSupport
        b.hasCompactSupport.mul_left
    have hsplit : (fun u : E4 => Real.fourierChar (-(inner ℝ u x : ℝ)) • (b u : ℂ)) =
        fun u : E4 => ((Real.cos (2 * Real.pi * ⟪u, x⟫_ℝ) * b u : ℝ) : ℂ) -
          ((Real.sin (2 * Real.pi * ⟪u, x⟫_ℝ) * b u : ℝ) : ℂ) * Complex.I := by
      ext u
      rw [Circle.smul_def, hchar ⟪u, x⟫_ℝ]
      push_cast; ring
    have hint_cosC : Integrable (fun u : E4 => ((Real.cos (2 * Real.pi * ⟪u, x⟫_ℝ) * b u : ℝ) : ℂ)) volume :=
      Complex.ofRealCLM.integrable_comp hint_cos
    have hint_sinC : Integrable (fun u : E4 => ((Real.sin (2 * Real.pi * ⟪u, x⟫_ℝ) * b u : ℝ) : ℂ) * Complex.I) volume :=
      (Complex.ofRealCLM.integrable_comp hint_sin).mul_const Complex.I
    have hcos_eq : (∫ u : E4, ((Real.cos (2 * Real.pi * ⟪u, x⟫_ℝ) * b u : ℝ) : ℂ) ∂volume) =
        ((∫ u : E4, Real.cos (2 * Real.pi * ⟪u, x⟫_ℝ) * b u ∂volume : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hint_cos
    have hsin_eq : (∫ u : E4, ((Real.sin (2 * Real.pi * ⟪u, x⟫_ℝ) * b u : ℝ) : ℂ) ∂volume) =
        ((∫ u : E4, Real.sin (2 * Real.pi * ⟪u, x⟫_ℝ) * b u ∂volume : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hint_sin
    rw [hsplit, integral_sub hint_cosC hint_sinC, integral_mul_const, hcos_eq, hsin_eq, hsin0]
    simp [bumpCosFourier]
  -- Now expand 𝓕(bumpConvSchwartz b) x by Fubini!
  rw [SchwartzMap.fourier_coe]
  change ∫ ξ : E4, Real.fourierChar (-(inner ℝ ξ x : ℝ)) • ((bumpConv b ξ : ℝ) : ℂ) ∂volume = _
  have hconvC : ∀ ξ : E4,
      Real.fourierChar (-(inner ℝ ξ x : ℝ)) • ((bumpConv b ξ : ℝ) : ℂ) =
      ∫ u : E4, (Real.fourierChar (-(inner ℝ u x : ℝ)) • (b u : ℂ)) *
        (Real.fourierChar (-(inner ℝ (ξ - u) x : ℝ)) • (b (ξ - u) : ℂ)) ∂volume := by
    intro ξ
    have hprod_ξ : Integrable (fun u : E4 => b u * b (ξ - u)) volume :=
      (b.continuous.mul (b.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        b.hasCompactSupport.mul_right
    have hofR : ((∫ u : E4, b u * b (ξ - u) ∂volume : ℝ) : ℂ) =
        ∫ u : E4, ((b u * b (ξ - u) : ℝ) : ℂ) ∂volume :=
      (Complex.ofRealCLM.integral_comp_comm hprod_ξ).symm
    rw [bumpConv_eq_integral, hofR, Circle.smul_def, smul_eq_mul, ← integral_const_mul]
    congr 1; ext u
    rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul, Complex.ofReal_mul]
    have hadd : (Real.fourierChar (-(inner ℝ ξ x : ℝ)) : ℂ) =
        (Real.fourierChar (-(inner ℝ u x : ℝ)) : ℂ) *
        (Real.fourierChar (-(inner ℝ (ξ - u) x : ℝ)) : ℂ) := by
      have harg : -(inner ℝ ξ x : ℝ) = -(inner ℝ u x : ℝ) + -(inner ℝ (ξ - u) x : ℝ) := by
        rw [inner_sub_left]; ring
      rw [harg, Real.fourierChar.map_add_eq_mul, Circle.coe_mul]
    rw [hadd]; ring
  simp_rw [hconvC]
  have hint_prod : Integrable (Function.uncurry fun ξ u : E4 =>
      (Real.fourierChar (-(inner ℝ u x : ℝ)) • (b u : ℂ)) *
      (Real.fourierChar (-(inner ℝ (ξ - u) x : ℝ)) • (b (ξ - u) : ℂ)))
      (volume.prod volume) := by
    have hcont : Continuous (Function.uncurry fun ξ u : E4 =>
        (Real.fourierChar (-(inner ℝ u x : ℝ)) • (b u : ℂ)) *
        (Real.fourierChar (-(inner ℝ (ξ - u) x : ℝ)) • (b (ξ - u) : ℂ))) := by
      have h1 : Continuous fun p : E4 × E4 =>
          Real.fourierChar (-(inner ℝ p.2 x : ℝ)) • (b p.2 : ℂ) :=
        (Real.continuous_fourierChar.comp (by fun_prop)).smul
          (Complex.continuous_ofReal.comp (b.continuous.comp continuous_snd))
      have h2 : Continuous fun p : E4 × E4 =>
          Real.fourierChar (-(inner ℝ (p.1 - p.2) x : ℝ)) • (b (p.1 - p.2) : ℂ) :=
        (Real.continuous_fourierChar.comp (by fun_prop)).smul
          (Complex.continuous_ofReal.comp (b.continuous.comp (continuous_fst.sub continuous_snd)))
      exact h1.mul h2
    refine hcont.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0 : E4) (2 * b.rOut)).prod (isCompact_closedBall (0 : E4) b.rOut)) ?_
    rintro ⟨ξ, u⟩ hne
    simp only [Function.mem_support, Function.uncurry_apply_pair, ne_eq] at hne
    have hu0 : b u ≠ 0 := fun h => hne (by simp [h])
    have hvu0 : b (ξ - u) ≠ 0 := fun h => hne (by simp [h])
    have huB : u ∈ Metric.closedBall (0 : E4) b.rOut := by
      rw [← b.tsupport_eq]; exact subset_tsupport b hu0
    have hvuB : ξ - u ∈ Metric.closedBall (0 : E4) b.rOut := by
      rw [← b.tsupport_eq]; exact subset_tsupport b hvu0
    refine ⟨?_, huB⟩
    rw [Metric.mem_closedBall, dist_zero_right] at huB hvuB ⊢
    calc ‖ξ‖ = ‖(ξ - u) + u‖ := by rw [sub_add_cancel]
      _ ≤ ‖ξ - u‖ + ‖u‖ := norm_add_le _ _
      _ ≤ b.rOut + b.rOut := add_le_add hvuB huB
      _ = 2 * b.rOut := by ring
  rw [integral_integral_swap hint_prod]
  have hinner : ∀ u : E4,
      (∫ ξ : E4, (Real.fourierChar (-(inner ℝ u x : ℝ)) • (b u : ℂ)) *
        (Real.fourierChar (-(inner ℝ (ξ - u) x : ℝ)) • (b (ξ - u) : ℂ)) ∂volume) =
      (Real.fourierChar (-(inner ℝ u x : ℝ)) • (b u : ℂ)) * ((bumpCosFourier b x : ℝ) : ℂ) := by
    intro u
    rw [integral_const_mul, MeasureTheory.integral_sub_right_eq_self
      (fun v : E4 => Real.fourierChar (-(inner ℝ v x : ℝ)) • (b v : ℂ)) u, hFb]
  simp_rw [hinner]
  rw [integral_mul_const, hFb, sq, Complex.ofReal_mul]

/-- Phase-modulated and rescaled `bumpConv` for `0 < T`:
`ξ ↦ e^{2π i ⟨t, ξ⟩} * bumpConv b (T • ξ)` as a Schwartz function. -/
def bumpConvScaled (b : ContDiffBump (0 : E4)) {T : ℝ} (hT : 0 < T) (t : E4) : 𝓢(E4, ℂ) :=
  let f : E4 → ℂ := fun ξ =>
    (Real.fourierChar (inner ℝ t ξ : ℝ) : ℂ) * ((bumpConv b (T • ξ) : ℝ) : ℂ)
  have hcont : ContDiff ℝ (⊤ : ℕ∞) f := by
    have heq : (fun ξ : E4 => (Real.fourierChar (inner ℝ t ξ : ℝ) : ℂ)) =
        fun ξ : E4 => Complex.exp (((2 * Real.pi * ⟪t, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
      ext ξ; rw [Real.fourierChar_apply]
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun ξ : E4 => (Real.fourierChar (inner ℝ t ξ : ℝ) : ℂ)) := by
      rw [heq]
      exact Complex.contDiff_exp.comp
        ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (innerSL ℝ t).contDiff)).mul contDiff_const)
    have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun ξ : E4 => T • ξ) :=
      (T • ContinuousLinearMap.id ℝ E4).contDiff
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun ξ : E4 => ((bumpConv b (T • ξ) : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp ((bumpConv_contDiff b).comp hsm)
    exact h1.mul h2
  have hcs : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E4) (2 * b.rOut / T)) ?_
    intro ξ hξ
    have hne : bumpConv b (T • ξ) ≠ 0 := fun h => hξ (by simp [f, h])
    have hmem := bumpConv_tsupport_subset b (subset_tsupport (bumpConv b) hne)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hT.le] at hmem
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (le_div_iff₀' hT).mpr hmem
  hcs.toSchwartzMap hcont

lemma bumpConvScaled_apply (b : ContDiffBump (0 : E4)) {T : ℝ} (hT : 0 < T) (t ξ : E4) :
    bumpConvScaled b hT t ξ =
      (Real.fourierChar (inner ℝ t ξ : ℝ) : ℂ) * ((bumpConv b (T • ξ) : ℝ) : ℂ) := rfl

lemma bumpConvScaled_zero (b : ContDiffBump (0 : E4)) {T : ℝ} (hT : 0 < T) (t : E4) :
    bumpConvScaled b hT t 0 = ((bumpConv b 0 : ℝ) : ℂ) := by
  simp [bumpConvScaled_apply]

lemma bumpConvScaled_hasCompactSupport (b : ContDiffBump (0 : E4)) {T : ℝ} (hT : 0 < T) (t : E4) :
    HasCompactSupport (bumpConvScaled b hT t : E4 → ℂ) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E4) (2 * b.rOut / T)) ?_
  intro ξ hξ
  have hne : bumpConv b (T • ξ) ≠ 0 := fun h => hξ (by simp [bumpConvScaled_apply, h])
  have hmem := bumpConv_tsupport_subset b (subset_tsupport (bumpConv b) hne)
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hT.le] at hmem
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (le_div_iff₀' hT).mpr hmem

lemma bumpConvScaled_tsupport_subset (b : ContDiffBump (0 : E4)) {T : ℝ} (hT : 0 < T) (t : E4) :
    tsupport (bumpConvScaled b hT t : E4 → ℂ) ⊆ Metric.closedBall (0 : E4) (2 * b.rOut / T) := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro ξ hξ
  simp only [Function.mem_support, bumpConvScaled_apply, ne_eq] at hξ
  have hne : bumpConv b (T • ξ) ≠ 0 := fun h => hξ (by simp [h])
  have hmem := bumpConv_tsupport_subset b (subset_tsupport (bumpConv b) hne)
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hT.le] at hmem
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (le_div_iff₀' hT).mpr hmem

lemma fourier_bumpConvScaled (b : ContDiffBump (0 : E4)) {T : ℝ} (hT : 0 < T) (t x : E4) :
    (𝓕 (bumpConvScaled b hT t)) x =
      (((T ^ 4)⁻¹ * (bumpCosFourier b (T⁻¹ • (x - t))) ^ 2 : ℝ) : ℂ) := by
  rw [SchwartzMap.fourier_coe]
  change ∫ ξ : E4, Real.fourierChar (-(inner ℝ ξ x : ℝ)) •
      ((Real.fourierChar (inner ℝ t ξ : ℝ) : ℂ) * ((bumpConv b (T • ξ) : ℝ) : ℂ)) ∂volume = _
  have hcomb : ∀ ξ : E4,
      Real.fourierChar (-(inner ℝ ξ x : ℝ)) •
        ((Real.fourierChar (inner ℝ t ξ : ℝ) : ℂ) * ((bumpConv b (T • ξ) : ℝ) : ℂ)) =
      Real.fourierChar (-(inner ℝ (T • ξ) (T⁻¹ • (x - t)) : ℝ)) •
        ((bumpConv b (T • ξ) : ℝ) : ℂ) := by
    intro ξ
    rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Circle.coe_mul,
      ← Real.fourierChar.map_add_eq_mul]
    congr 3
    rw [real_inner_smul_left, real_inner_smul_right, inner_sub_right, real_inner_comm t ξ]
    field_simp [hT.ne']; ring
  simp_rw [hcomb]
  have hfin : Module.finrank ℝ E4 = 4 := by simp [finrank_euclideanSpace]
  have hscale : (∫ ξ : E4, Real.fourierChar (-(inner ℝ (T • ξ) (T⁻¹ • (x - t)) : ℝ)) •
        ((bumpConv b (T • ξ) : ℝ) : ℂ) ∂volume) =
      ((T ^ 4)⁻¹ : ℝ) • (𝓕 (bumpConvSchwartz b)) (T⁻¹ • (x - t)) := by
    rw [SchwartzMap.fourier_coe]
    have h1 := Measure.integral_comp_smul_of_nonneg (μ := volume)
      (fun u : E4 => Real.fourierChar (-(inner ℝ u (T⁻¹ • (x - t)) : ℝ)) •
        ((bumpConv b u : ℝ) : ℂ)) T (hR := hT.le)
    rw [hfin] at h1
    exact h1
  rw [hscale, fourier_bumpConvSchwartz, Complex.real_smul, ← Complex.ofReal_mul]

/-- Master unit-gap `HasSum` identity for any `ContDiffBump` with `2 * b.rOut < T`. -/
theorem unitGap_bump_hasSum {X : CountingMeasure} (hgap : X.UnitGap)
    (b : ContDiffBump (0 : E4)) {T : ℝ} (hT : 0 < T) (hsub : 2 * b.rOut < T) (t : E4) :
    HasSum (fun x : E4 => (X.mult x : ℝ) * ((T ^ 4)⁻¹ * (bumpCosFourier b (T⁻¹ • (x - t))) ^ 2))
      ((1 / 2 : ℝ) * bumpConv b 0) := by
  have hball : tsupport (bumpConvScaled b hT t : E4 → ℂ) ⊆ Metric.ball (0 : E4) 1 := by
    refine (bumpConvScaled_tsupport_subset b hT t).trans ?_
    exact Metric.closedBall_subset_ball ((div_lt_one hT).mpr hsub)
  have hs := hgap (bumpConvScaled b hT t) (bumpConvScaled_hasCompactSupport b hT t) hball
  rw [bumpConvScaled_zero] at hs
  have hre := Complex.reCLM.hasSum hs
  have hsum_eq : Complex.reCLM ((1 / 2 : ℂ) * ((bumpConv b 0 : ℝ) : ℂ)) = (1 / 2 : ℝ) * bumpConv b 0 := by
    simp [Complex.reCLM_apply]
  rw [hsum_eq] at hre
  refine hre.congr_fun fun x => ?_
  rw [fourier_bumpConvScaled]
  simp only [Complex.reCLM_apply, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]

/-! ### Theorem 1: Universal uniform unit-ball bound `C₀` -/

theorem gap_ball_bound :
    ∃ C₀ : ℕ, ∀ X : CountingMeasure, X.UnitGap →
      ∀ t : E4, X.ballCount t 1 ≤ C₀ := by
  let b : ContDiffBump (0 : E4) := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩
  have hb_int_pos : 0 < ∫ u : E4, b u ∂volume := by
    have hint : Integrable (b : E4 → ℝ) volume :=
      b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
    have hge : ∫ u in Metric.ball (0 : E4) b.rIn, (1 : ℝ) ∂volume ≤ ∫ u : E4, b u ∂volume := by
      calc ∫ u in Metric.ball (0 : E4) b.rIn, (1 : ℝ) ∂volume
          = ∫ u in Metric.ball (0 : E4) b.rIn, b u ∂volume := by
              refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun u hu => ?_
              exact (b.one_of_mem_closedBall (Metric.ball_subset_closedBall hu)).symm
        _ ≤ ∫ u : E4, b u ∂volume :=
              setIntegral_le_integral hint (Eventually.of_forall b.nonneg')
    rw [setIntegral_const, smul_eq_mul, mul_one] at hge
    have hbp : 0 < volume.real (Metric.ball (0 : E4) b.rIn) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 b.rIn_pos).ne' measure_ball_lt_top.ne
    linarith
  set c₀ : ℝ := ((1 / 2 : ℝ) * ∫ u : E4, b u ∂volume) ^ 2
  have hc₀_pos : 0 < c₀ := sq_pos_of_pos (by positivity)
  refine ⟨Nat.ceil (bumpConv b 0 / (2 * c₀)), fun X hgap t => ?_⟩
  have hs := unitGap_bump_hasSum hgap b one_pos (by simp [b]; norm_num) t
  -- On B(t, 1), bumpCosFourier b (x - t) ≥ (1/2) * ∫ b, so square ≥ c₀
  have hlb : ∀ x : E4, dist x t < 1 → c₀ ≤ (bumpCosFourier b (x - t)) ^ 2 := by
    intro x hx
    have hcos_lb : (1 / 2 : ℝ) * ∫ u : E4, b u ∂volume ≤ bumpCosFourier b (x - t) := by
      rw [bumpCosFourier, ← integral_const_mul]
      have hint1 : Integrable (fun u : E4 => (1 / 2 : ℝ) * b u) volume :=
        (b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport).const_mul _
      have hint2 : Integrable (fun u : E4 => Real.cos (2 * Real.pi * ⟪u, x - t⟫_ℝ) * b u) volume :=
        ((Real.continuous_cos.comp (by fun_prop)).mul b.continuous).integrable_of_hasCompactSupport
          b.hasCompactSupport.mul_left
      refine integral_mono hint1 hint2 fun u => ?_
      by_cases hu : b u = 0
      · simp [hu]
      · have huB : u ∈ Metric.closedBall (0 : E4) b.rOut := by
          rw [← b.tsupport_eq]; exact subset_tsupport b hu
        rw [Metric.mem_closedBall, dist_zero_right] at huB
        have hnorm : ‖x - t‖ < 1 := by rwa [dist_eq_norm] at hx
        have habs : |2 * Real.pi * ⟪u, x - t⟫_ℝ| ≤ Real.pi / 3 := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
          have hcs := abs_real_inner_le_norm u (x - t)
          have h1 : ‖u‖ ≤ 1 / 8 := huB
          have h2 : ‖u‖ * ‖x - t‖ ≤ 1 / 8 := by nlinarith [norm_nonneg u, norm_nonneg (x - t)]
          have h3 := hcs.trans h2
          nlinarith [Real.pi_pos]
        have hcos : 1 / 2 ≤ Real.cos (2 * Real.pi * ⟪u, x - t⟫_ℝ) := by
          rw [← Real.cos_pi_div_three, ← Real.cos_abs (2 * Real.pi * ⟪u, x - t⟫_ℝ)]
          exact Real.strictAntiOn_cos.antitoneOn
            ⟨abs_nonneg _, habs.trans (by linarith [Real.pi_pos])⟩
            ⟨by positivity, by linarith [Real.pi_pos]⟩ habs
        exact mul_le_mul_of_nonneg_right hcos (b.nonneg' u)
    have hnn : 0 ≤ (1 / 2 : ℝ) * ∫ u : E4, b u ∂volume := by positivity
    dsimp only [c₀]
    nlinarith
  -- Sum over X.window (‖t‖ + 1) ≤ (1/2) * bumpConv b 0
  have hfin_le := hs.summable.sum_le_tsum (X.window (‖t‖ + 1)) (fun x _ => by positivity)
  rw [hs.tsum_eq] at hfin_le
  have hbc_le : (X.ballCount t 1 : ℝ) * c₀ ≤ (1 / 2 : ℝ) * bumpConv b 0 := by
    unfold CountingMeasure.ballCount
    rw [Nat.cast_sum, Finset.sum_mul]
    refine (Finset.sum_le_sum fun x _ => ?_).trans hfin_le
    split_ifs with hx
    · simp only [one_pow, inv_one, one_mul, one_smul]
      exact mul_le_mul_of_nonneg_left (hlb x hx) (Nat.cast_nonneg _)
    · simp only [Nat.cast_zero, zero_mul]; positivity
  have hle_real : (X.ballCount t 1 : ℝ) ≤ bumpConv b 0 / (2 * c₀) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  exact Nat.le_ceil _ |> fun h => Nat.cast_le.mp (hle_real.trans h)

theorem unitGap_uniform_ball_bound :
    ∃ C₀ : ℕ, ∀ X : CountingMeasure, X.TranslationBounded → X.UnitGap →
      ∀ t : E4, X.ballCount t 1 ≤ C₀ := by
  obtain ⟨C, hC⟩ := gap_ball_bound
  exact ⟨C, fun X _ => hC X⟩

/-! ### Theorem 2: Simplicity `X.Simple` -/

theorem unitGap_simple {X : CountingMeasure} (_htb : X.TranslationBounded) (hgap : X.UnitGap) :
    X.Simple := by
  intro x₀
  let b : ContDiffBump (0 : E4) := ⟨49 / 100, 99 / 200, by norm_num, by norm_num⟩
  have hs := unitGap_bump_hasSum hgap b one_pos (by simp [b]; norm_num) x₀
  have hsingle := hs.summable.le_tsum x₀ (fun _ _ => by positivity)
  rw [hs.tsum_eq] at hsingle
  simp only [one_pow, inv_one, one_mul, sub_self, smul_zero] at hsingle
  have hcf0 : bumpCosFourier b 0 = ∫ u : E4, b u ∂volume := by
    simp [bumpCosFourier]
  rw [hcf0] at hsingle
  have hint_b : Integrable (b : E4 → ℝ) volume :=
    b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  have hint_b2 : Integrable (fun u : E4 => (b u) ^ 2) volume :=
    (b.continuous.pow 2).integrable_of_hasCompactSupport
      (b.hasCompactSupport.comp_left (g := fun y : ℝ => y ^ 2) (zero_pow two_ne_zero))
  have hlb_int : volume.real (Metric.closedBall (0 : E4) b.rIn) ≤ ∫ u : E4, b u ∂volume := by
    calc volume.real (Metric.closedBall (0 : E4) b.rIn)
        = ∫ u in Metric.closedBall (0 : E4) b.rIn, (1 : ℝ) ∂volume := by
            rw [setIntegral_const, smul_eq_mul, mul_one]
      _ = ∫ u in Metric.closedBall (0 : E4) b.rIn, b u ∂volume := by
            refine setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet fun u hu => ?_
            exact (b.one_of_mem_closedBall hu).symm
      _ ≤ ∫ u : E4, b u ∂volume :=
            setIntegral_le_integral hint_b (Eventually.of_forall b.nonneg')
  have hub_int2 : bumpConv b 0 ≤ volume.real (Metric.closedBall (0 : E4) b.rOut) := by
    rw [bumpConv_zero]
    have hsupp : ∫ u : E4, (b u) ^ 2 ∂volume =
        ∫ u in Metric.closedBall (0 : E4) b.rOut, (b u) ^ 2 ∂volume := by
      rw [← integral_indicator Metric.isClosed_closedBall.measurableSet]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      by_cases hu : u ∈ Metric.closedBall (0 : E4) b.rOut
      · rw [Set.indicator_of_mem hu]
      · rw [Set.indicator_of_notMem hu]
        have h0 : b u = 0 := by
          by_contra hne
          have hmem : u ∈ tsupport b := subset_tsupport b hne
          rw [b.tsupport_eq] at hmem
          exact hu hmem
        simp [h0]
    rw [hsupp]
    calc ∫ u in Metric.closedBall (0 : E4) b.rOut, (b u) ^ 2 ∂volume
        ≤ ∫ u in Metric.closedBall (0 : E4) b.rOut, (1 : ℝ) ∂volume := by
            refine setIntegral_mono_on hint_b2.integrableOn
              (integrableOn_const (measure_closedBall_lt_top.ne)) Metric.isClosed_closedBall.measurableSet
              fun u _ => ?_
            have h1 := b.le_one (x := u)
            have h0 := b.nonneg' u
            nlinarith
      _ = volume.real (Metric.closedBall (0 : E4) b.rOut) := by
            rw [setIntegral_const, smul_eq_mul, mul_one]
  rw [volume_real_closedBall_E4 0 b.rIn_pos.le] at hlb_int
  rw [volume_real_closedBall_E4 0 b.rOut_pos.le] at hub_int2
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hlb_pos : 0 < Real.pi ^ 2 / 2 * (49 / 100 : ℝ) ^ 4 := by positivity
  have hsq_lb : (Real.pi ^ 2 / 2 * (49 / 100 : ℝ) ^ 4) ^ 2 ≤ (∫ u : E4, b u ∂volume) ^ 2 :=
    pow_le_pow_left₀ hlb_pos.le hlb_int 2
  have hlt2 : (X.mult x₀ : ℝ) < 2 := by
    by_contra hge2; push Not at hge2
    have h1 : 2 * (Real.pi ^ 2 / 2 * (49 / 100 : ℝ) ^ 4) ^ 2 ≤
        (1 / 2 : ℝ) * (Real.pi ^ 2 / 2 * (99 / 200 : ℝ) ^ 4) := by
      calc 2 * (Real.pi ^ 2 / 2 * (49 / 100 : ℝ) ^ 4) ^ 2
          ≤ (X.mult x₀ : ℝ) * (∫ u : E4, b u ∂volume) ^ 2 :=
            mul_le_mul hge2 hsq_lb (sq_nonneg _) (by linarith)
        _ ≤ (1 / 2 : ℝ) * bumpConv b 0 := hsingle
        _ ≤ (1 / 2 : ℝ) * (Real.pi ^ 2 / 2 * (99 / 200 : ℝ) ^ 4) := by linarith
    have hpi2 : (3.14 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
    have hdiv : 2 * (Real.pi ^ 2 / 2 * (49 / 100 : ℝ) ^ 4) ^ 2 >
        (1 / 2 : ℝ) * (Real.pi ^ 2 / 2 * (99 / 200 : ℝ) ^ 4) := by
      have hpos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
      nlinarith
    linarith
  have : X.mult x₀ < 2 := by exact_mod_cast hlt2
  omega

/-! ### Rescaled unit-gap smooth probability density kernel `ψ_T` -/

/-- Canonical bump `rIn = 1/16, rOut = 1/8` (`2 * rOut = 1/4 < 1`). -/
def stdBump : ContDiffBump (0 : E4) := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩

/-- Normalized real Schwartz probability density
`stdKernel(x) = (bumpCosFourier stdBump x)^2 / bumpConv stdBump 0`. -/
def stdKernelSchwartz : 𝓢(E4, ℂ) :=
  ((bumpConv stdBump 0 : ℝ)⁻¹ : ℂ) • (𝓕 (bumpConvSchwartz stdBump))

def stdKernel (x : E4) : ℝ :=
  (bumpConv stdBump 0)⁻¹ * (bumpCosFourier stdBump x) ^ 2

lemma stdKernel_eq_re (x : E4) : stdKernel x = (stdKernelSchwartz x).re := by
  simp only [stdKernel, stdKernelSchwartz, smul_apply, smul_eq_mul,
    fourier_bumpConvSchwartz, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]

lemma stdKernel_nonneg (x : E4) : 0 ≤ stdKernel x :=
  mul_nonneg (inv_nonneg.mpr (bumpConv_zero_pos stdBump).le) (sq_nonneg _)

lemma stdKernel_continuous : Continuous stdKernel := by
  have h : stdKernel = fun x => (stdKernelSchwartz x).re := funext stdKernel_eq_re
  rw [h]
  exact Complex.continuous_re.comp stdKernelSchwartz.continuous

lemma stdKernel_integral_one : ∫ x : E4, stdKernel x ∂volume = 1 := by
  have hf_int : Integrable (𝓕 (bumpConvSchwartz stdBump : E4 → ℂ)) volume := by
    rw [← SchwartzMap.fourier_coe]; exact (𝓕 (bumpConvSchwartz stdBump)).integrable
  have h0 := congrFun ((bumpConvSchwartz stdBump).continuous.fourierInv_fourier_eq
    (bumpConvSchwartz stdBump).integrable hf_int) (0 : E4)
  have hint_eq : (𝓕⁻ (𝓕 (bumpConvSchwartz stdBump : E4 → ℂ))) 0 =
      ∫ x : E4, (𝓕 (bumpConvSchwartz stdBump)) x ∂volume := by
    rw [← SchwartzMap.fourier_coe, Real.fourierInv_eq]
    simp
  rw [hint_eq, bumpConvSchwartz_apply] at h0
  have hre := congrArg Complex.re h0
  have hint_F : Integrable (fun x : E4 => (𝓕 (bumpConvSchwartz stdBump)) x) volume :=
    (𝓕 (bumpConvSchwartz stdBump)).integrable
  have hcomm : (∫ x : E4, (𝓕 (bumpConvSchwartz stdBump)) x ∂volume).re =
      ∫ x : E4, ((𝓕 (bumpConvSchwartz stdBump)) x).re ∂volume :=
    (Complex.reCLM.integral_comp_comm hint_F).symm
  rw [hcomm, Complex.ofReal_re] at hre
  have hfn : (fun x : E4 => ((𝓕 (bumpConvSchwartz stdBump)) x).re) =
      fun x : E4 => (bumpCosFourier stdBump x) ^ 2 := by
    ext x; rw [fourier_bumpConvSchwartz, Complex.ofReal_re]
  rw [hfn] at hre
  unfold stdKernel
  rw [integral_const_mul, hre, inv_mul_cancel₀ (bumpConv_zero_pos stdBump).ne']

lemma stdKernel_decay (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : E4, (1 + ‖x‖) ^ k * stdKernel x ≤ K := by
  obtain ⟨C, hC⟩ := stdKernelSchwartz.decay' k 0
  obtain ⟨C0, hC0⟩ := stdKernelSchwartz.decay' 0 0
  refine ⟨2 ^ k * (max C0 0 + max C 0), by positivity, fun x => ?_⟩
  have h1 : stdKernel x ≤ ‖stdKernelSchwartz x‖ := by
    rw [stdKernel_eq_re]; exact Complex.re_le_norm _
  have hnorm0 : ‖stdKernelSchwartz x‖ ≤ max C0 0 := by
    have := hC0 x
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
    exact this.trans (le_max_left _ _)
  have hnormk : ‖x‖ ^ k * ‖stdKernelSchwartz x‖ ≤ max C 0 := by
    have := hC x
    simp only [norm_iteratedFDeriv_zero] at this
    exact this.trans (le_max_left _ _)
  have hpow : (1 + ‖x‖) ^ k ≤ 2 ^ k * (1 + ‖x‖ ^ k) := by
    have hmax : 1 + ‖x‖ ≤ 2 * max 1 ‖x‖ := by
      have := le_max_left (1 : ℝ) ‖x‖; have := le_max_right (1 : ℝ) ‖x‖; linarith
    calc (1 + ‖x‖) ^ k ≤ (2 * max 1 ‖x‖) ^ k := pow_le_pow_left₀ (by positivity) hmax k
      _ = 2 ^ k * (max 1 ‖x‖) ^ k := mul_pow 2 _ k
      _ ≤ 2 ^ k * (1 + ‖x‖ ^ k) := by
          gcongr
          rcases le_total 1 ‖x‖ with h | h
          · rw [max_eq_right h]; linarith
          · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (norm_nonneg x) k]
  calc (1 + ‖x‖) ^ k * stdKernel x
      ≤ 2 ^ k * (1 + ‖x‖ ^ k) * ‖stdKernelSchwartz x‖ :=
        mul_le_mul hpow h1 (stdKernel_nonneg x) (by positivity)
    _ = 2 ^ k * (‖stdKernelSchwartz x‖ + ‖x‖ ^ k * ‖stdKernelSchwartz x‖) := by ring
    _ ≤ 2 ^ k * (max C0 0 + max C 0) := by gcongr

lemma stdKernel_integrable : Integrable stdKernel volume := by
  have h : stdKernel = fun x => (stdKernelSchwartz x).re := funext stdKernel_eq_re
  rw [h]
  exact stdKernelSchwartz.integrable.re

lemma unitGap_stdKernel_hasSum {X : CountingMeasure} (hgap : X.UnitGap)
    {T : ℝ} (hT : 1 ≤ T) (t : E4) :
    HasSum (fun x : E4 => (X.mult x : ℝ) * ((T ^ 4)⁻¹ * stdKernel (T⁻¹ • (x - t)))) (1 / 2 : ℝ) := by
  have hTpos : 0 < T := lt_of_lt_of_le one_pos hT
  have hsub : 2 * stdBump.rOut < T := by
    have : 2 * stdBump.rOut = (1 / 4 : ℝ) := by simp [stdBump]; norm_num
    linarith
  have hs := unitGap_bump_hasSum hgap stdBump hTpos hsub t
  have hmul := hs.mul_left (bumpConv stdBump 0)⁻¹
  have hpos := bumpConv_zero_pos stdBump
  have hrhs : (bumpConv stdBump 0)⁻¹ * ((1 / 2 : ℝ) * bumpConv stdBump 0) = 1 / 2 := by
    field_simp [hpos.ne']
  rw [hrhs] at hmul
  refine hmul.congr_fun fun x => ?_
  unfold stdKernel; ring

/-! ### Theorem 3: Uniform half-density under determinant-one linear maps -/

/-- Uniform shell bound for any translation-bounded unit-gap `X`:
total multiplicity in `ball 0 r` is at most `C₀ * (4 * r + 7) ^ 4`. -/
lemma ballCount_le_poly {X : CountingMeasure} {C₀ : ℕ}
    (hC₀ : ∀ t : E4, X.ballCount t 1 ≤ C₀) {r : ℝ} (hr : 0 ≤ r) :
    (X.ballCount 0 r : ℝ) ≤ (C₀ : ℝ) * (4 * r + 7) ^ 4 := by
  let N : ℕ := Nat.ceil r
  let grid : Finset (Fin 4 → ℤ) :=
    Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(2 * (N : ℤ) + 1)) (2 * (N : ℤ) + 1)
  have hcover : X.window r ⊆ grid.biUnion fun z =>
      (X.window (‖(1 / 2 : ℝ) • intVec z‖ + 1)).filter (fun x => dist x ((1 / 2 : ℝ) • intVec z) < 1) := by
    intro x hx
    have ⟨hx_norm, hx_ne⟩ := (X.finite_support r).mem_toFinset.mp hx
    let z : Fin 4 → ℤ := fun i => round (2 * x i)
    refine Finset.mem_biUnion.mpr ⟨z, ?_, ?_⟩
    · refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
      have hxi : |x i| < r := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i) hx_norm
      have hN : r ≤ (N : ℝ) := Nat.le_ceil r
      have h2x : |2 * x i| ≤ 2 * (N : ℝ) := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      have hrnd : |(z i : ℝ) - 2 * x i| ≤ 1 / 2 := by
        rw [abs_sub_comm]; exact abs_sub_round (2 * x i)
      have hz_abs : |(z i : ℝ)| ≤ 2 * (N : ℝ) + 1 := by
        have := abs_sub_abs_le_abs_sub (z i : ℝ) (2 * x i)
        linarith
      constructor
      · exact (Int.cast_le (R := ℝ)).mp (by push_cast; linarith [(abs_le.mp hz_abs).1])
      · exact (Int.cast_le (R := ℝ)).mp (by push_cast; linarith [(abs_le.mp hz_abs).2])
    · have hdist : dist x ((1 / 2 : ℝ) • intVec z) < 1 := by
        rw [dist_eq_norm]
        have hsq : ‖x - (1 / 2 : ℝ) • intVec z‖ ^ 2 ≤ 1 / 4 := by
          rw [EuclideanSpace.norm_sq_eq]
          have hcoord : ∀ i : Fin 4, ‖(x - (1 / 2 : ℝ) • intVec z) i‖ ^ 2 ≤ 1 / 16 := fun i => by
            rw [Real.norm_eq_abs, sq_abs]
            have h1 : (x - (1 / 2 : ℝ) • intVec z) i = -((z i : ℝ) - 2 * x i) / 2 := by
              simp [intVec]; ring
            rw [h1]
            have hrnd : |(z i : ℝ) - 2 * x i| ≤ 1 / 2 := by
              rw [abs_sub_comm]; exact abs_sub_round (2 * x i)
            have hsq1 : ((z i : ℝ) - 2 * x i) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hrnd 2
            nlinarith
          calc ∑ i : Fin 4, ‖(x - (1 / 2 : ℝ) • intVec z) i‖ ^ 2
              ≤ ∑ _i : Fin 4, (1 / 16 : ℝ) := Finset.sum_le_sum fun i _ => hcoord i
            _ = 1 / 4 := by norm_num
        nlinarith [norm_nonneg (x - (1 / 2 : ℝ) • intVec z)]
      refine Finset.mem_filter.mpr ⟨(X.finite_support _).mem_toFinset.mpr ⟨?_, hx_ne⟩, hdist⟩
      rw [dist_eq_norm] at hdist
      calc ‖x‖ = ‖(x - (1 / 2 : ℝ) • intVec z) + (1 / 2 : ℝ) • intVec z‖ := by rw [sub_add_cancel]
        _ ≤ ‖x - (1 / 2 : ℝ) • intVec z‖ + ‖(1 / 2 : ℝ) • intVec z‖ := norm_add_le _ _
        _ < 1 + ‖(1 / 2 : ℝ) • intVec z‖ := by linarith
        _ = ‖(1 / 2 : ℝ) • intVec z‖ + 1 := add_comm _ _
  have hbi_le : ∀ (s : Finset (Fin 4 → ℤ)) (f : (Fin 4 → ℤ) → Finset E4),
      ∑ x ∈ s.biUnion f, X.mult x ≤ ∑ z ∈ s, ∑ x ∈ f z, X.mult x := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hu : ∑ x ∈ f a ∪ s.biUnion f, X.mult x ≤
          (∑ x ∈ f a, X.mult x) + (∑ x ∈ s.biUnion f, X.mult x) := by
        have h := Finset.sum_union_inter (s₁ := f a) (s₂ := s.biUnion f) (f := X.mult)
        omega
      omega
  have hbc : X.ballCount 0 r ≤ ∑ z ∈ grid, X.ballCount ((1 / 2 : ℝ) • intVec z) 1 := by
    calc X.ballCount 0 r
        ≤ ∑ x ∈ X.window r, X.mult x := by
            unfold CountingMeasure.ballCount
            simp only [norm_zero, zero_add]
            exact Finset.sum_le_sum fun x _ => by split_ifs <;> omega
      _ ≤ ∑ x ∈ grid.biUnion (fun z => (X.window (‖(1 / 2 : ℝ) • intVec z‖ + 1)).filter
              (fun x => dist x ((1 / 2 : ℝ) • intVec z) < 1)), X.mult x :=
            Finset.sum_le_sum_of_subset hcover
      _ ≤ ∑ z ∈ grid, ∑ x ∈ (X.window (‖(1 / 2 : ℝ) • intVec z‖ + 1)).filter
              (fun x => dist x ((1 / 2 : ℝ) • intVec z) < 1), X.mult x :=
            hbi_le grid _
      _ = ∑ z ∈ grid, X.ballCount ((1 / 2 : ℝ) • intVec z) 1 := by
            refine Finset.sum_congr rfl fun z _ => ?_
            unfold CountingMeasure.ballCount; rw [Finset.sum_filter]
  have hle_grid : X.ballCount 0 r ≤ grid.card * C₀ := by
    calc X.ballCount 0 r
        ≤ ∑ z ∈ grid, X.ballCount ((1 / 2 : ℝ) • intVec z) 1 := hbc
      _ ≤ ∑ _z ∈ grid, C₀ := Finset.sum_le_sum fun z _ => hC₀ _
      _ = grid.card * C₀ := by simp
  have hcard : (grid.card : ℝ) ≤ (4 * r + 7) ^ 4 := by
    have hgc : grid.card = (4 * N + 3) ^ 4 := by
      dsimp only [grid]
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      rw [Int.card_Icc]
      omega
    rw [hgc, Nat.cast_pow]
    have hNlt : (N : ℝ) < r + 1 := Nat.ceil_lt_add_one hr
    refine pow_le_pow_left₀ (by positivity) ?_ 4
    push_cast; linarith
  have hcast : (X.ballCount 0 r : ℝ) ≤ (grid.card : ℝ) * (C₀ : ℝ) := by exact_mod_cast hle_grid
  nlinarith

/-- Uniform collar count bound: for any `0 ≤ r₁ ≤ r₂` and `X` with `X.ballCount t 1 ≤ C₀`,
the total multiplicity of `X` in `A⁻¹(B(0, r₂) \ B(0, r₁))` is bounded by `C_A * ((r₂ + 2)⁴ - (max 0 (r₁ - 2))⁴)`
via Lebesgue volume of a thickened collar! -/
lemma collar_count_le_volume {X : CountingMeasure} {C₀ : ℕ}
    (hC₀ : ∀ t : E4, X.ballCount t 1 ≤ C₀) (S : Set E4) (hS : MeasurableSet S)
    (R : ℝ) (hSsub : S ⊆ Metric.ball (0 : E4) R) :
    (∑ x ∈ (X.window R).filter (fun x => x ∈ S), (X.mult x : ℝ)) ≤
      (C₀ : ℝ) * (volume.real (Metric.ball (0 : E4) (1 / 2)))⁻¹ *
      volume.real (Metric.thickening (1 / 2) S) := by
  -- Every site x ∈ S has ball x (1/2) ⊆ thickening (1/2) S, and every point t ∈ thickening (1/2) S
  -- lies in at most X.ballCount t (1/2) ≤ X.ballCount t 1 ≤ C₀ balls!
  -- Integrate ∑_{x ∈ S} m(x) 1_{ball x (1/2)}(t) over t ∈ thickening (1/2) S!
  let F := (X.window R).filter (fun x => x ∈ S)
  have hthick_meas : MeasurableSet (Metric.thickening (1 / 2) S) :=
    Metric.isOpen_thickening.measurableSet
  have hthick_sub : Metric.thickening (1 / 2) S ⊆ Metric.ball (0 : E4) (R + 1) := by
    intro t ht
    obtain ⟨x, hxS, hdx⟩ := Metric.mem_thickening_iff.mp ht
    have hxR : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hSsub hxS
    rw [Metric.mem_ball, dist_zero_right]
    rw [dist_eq_norm] at hdx
    calc ‖t‖ = ‖(t - x) + x‖ := by rw [sub_add_cancel]
      _ ≤ ‖t - x‖ + ‖x‖ := norm_add_le _ _
      _ < 1 / 2 + R := by linarith
      _ < R + 1 := by linarith
  have hthick_fin : volume (Metric.thickening (1 / 2) S) < ⊤ :=
    lt_of_le_of_lt (measure_mono hthick_sub) measure_ball_lt_top
  have hvol_pos : 0 < volume.real (Metric.ball (0 : E4) (1 / 2)) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 (by norm_num)).ne' measure_ball_lt_top.ne
  have hint_sum : ∀ (G : Finset E4) (f : E4 → E4 → ℝ),
      (∀ x ∈ G, IntegrableOn (f x) (Metric.thickening (1 / 2) S) volume) →
      IntegrableOn (fun t => ∑ x ∈ G, f x t) (Metric.thickening (1 / 2) S) volume ∧
      ∫ t in Metric.thickening (1 / 2) S, (∑ x ∈ G, f x t) ∂volume =
        ∑ x ∈ G, ∫ t in Metric.thickening (1 / 2) S, f x t ∂volume := by
    intro G f hf
    induction G using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have ha_int := hf a (Finset.mem_insert_self a s)
      have ⟨hs_int, hs_eq⟩ := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
      have hfn : (fun t => ∑ x ∈ insert a s, f x t) = fun t => f a t + ∑ x ∈ s, f x t := by
        ext t; exact Finset.sum_insert ha
      rw [hfn, Finset.sum_insert ha]
      exact ⟨ha_int.add hs_int, by rw [integral_add ha_int hs_int, hs_eq]⟩
  have hF_int : ∀ x ∈ F, IntegrableOn
      (fun t => (X.mult x : ℝ) * (Metric.ball x (1 / 2)).indicator (fun _ => (1 : ℝ)) t)
      (Metric.thickening (1 / 2) S) volume := fun x _ =>
    ((integrableOn_const hthick_fin.ne).indicator Metric.isOpen_ball.measurableSet).const_mul _
  have hLHS : (∑ x ∈ F, (X.mult x : ℝ)) * volume.real (Metric.ball (0 : E4) (1 / 2)) =
      ∫ t in Metric.thickening (1 / 2) S,
        (∑ x ∈ F, (X.mult x : ℝ) * (Metric.ball x (1 / 2)).indicator (fun _ => (1 : ℝ)) t) ∂volume := by
    rw [(hint_sum F _ hF_int).2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [integral_const_mul]
    congr 1
    have hsub_t : Metric.ball x (1 / 2) ⊆ Metric.thickening (1 / 2) S := fun t ht =>
      Metric.mem_thickening_iff.mpr ⟨x, (Finset.mem_filter.mp hx).2, ht⟩
    rw [setIntegral_indicator Metric.isOpen_ball.measurableSet,
      Set.inter_eq_right.mpr hsub_t, setIntegral_const, smul_eq_mul, mul_one,
      volume_real_ball_E4 x (by norm_num), volume_real_ball_E4 0 (by norm_num)]
  have hpt : ∀ t : E4,
      (∑ x ∈ F, (X.mult x : ℝ) * (Metric.ball x (1 / 2)).indicator (fun _ => (1 : ℝ)) t) ≤ (C₀ : ℝ) := by
    intro t
    have hle : (∑ x ∈ F, (X.mult x : ℝ) * (Metric.ball x (1 / 2)).indicator (fun _ => (1 : ℝ)) t) ≤
        (X.ballCount t 1 : ℝ) := by
      unfold CountingMeasure.ballCount
      rw [Nat.cast_sum]
      have hsubW : F.filter (fun x => dist t x < 1 / 2) ⊆ X.window (‖t‖ + 1) := by
        intro x hx
        have ⟨hxF, hdx⟩ := Finset.mem_filter.mp hx
        have hne := ((X.finite_support R).mem_toFinset.mp (Finset.mem_filter.mp hxF).1).2
        refine (X.finite_support _).mem_toFinset.mpr ⟨?_, hne⟩
        rw [dist_eq_norm] at hdx
        calc ‖x‖ = ‖t - (t - x)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖t‖ + ‖t - x‖ := norm_sub_le _ _
          _ < ‖t‖ + 1 := by linarith
      calc ∑ x ∈ F, (X.mult x : ℝ) * (Metric.ball x (1 / 2)).indicator (fun _ => (1 : ℝ)) t
          = ∑ x ∈ F.filter (fun x => dist t x < 1 / 2), (X.mult x : ℝ) := by
              conv_rhs => rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun x _ => ?_
              by_cases h : dist t x < 1 / 2
              · simp only [Metric.mem_ball, Set.indicator, h, ↓reduceIte, mul_one]
              · simp only [Metric.mem_ball, Set.indicator, h, ↓reduceIte, mul_zero]
        _ ≤ ∑ x ∈ X.window (‖t‖ + 1), if dist x t < 1 then (X.mult x : ℝ) else 0 := by
              have h1 : ∑ x ∈ F.filter (fun x => dist t x < 1 / 2), (X.mult x : ℝ) =
                  ∑ x ∈ F.filter (fun x => dist t x < 1 / 2), if dist x t < 1 then (X.mult x : ℝ) else 0 := by
                refine Finset.sum_congr rfl fun x hx => ?_
                have hdx : dist x t < 1 := by
                  rw [dist_comm]; exact lt_trans (Finset.mem_filter.mp hx).2 (by norm_num)
                simp [hdx]
              rw [h1]
              exact Finset.sum_le_sum_of_subset_of_nonneg hsubW fun _ _ _ => by split_ifs <;> positivity
        _ = ∑ x ∈ X.window (‖t‖ + 1), ((if dist x t < 1 then X.mult x else 0 : ℕ) : ℝ) := by
              refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
    exact hle.trans (by exact_mod_cast hC₀ t)
  have hRHS : (∫ t in Metric.thickening (1 / 2) S,
        (∑ x ∈ F, (X.mult x : ℝ) * (Metric.ball x (1 / 2)).indicator (fun _ => (1 : ℝ)) t) ∂volume) ≤
      (C₀ : ℝ) * volume.real (Metric.thickening (1 / 2) S) := by
    calc _ ≤ ∫ _t in Metric.thickening (1 / 2) S, (C₀ : ℝ) ∂volume :=
            setIntegral_mono_on (hint_sum F _ hF_int).1 (integrableOn_const hthick_fin.ne) hthick_meas fun t _ => hpt t
      _ = (C₀ : ℝ) * volume.real (Metric.thickening (1 / 2) S) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
  rw [← hLHS] at hRHS
  have h1 := (le_div_iff₀ hvol_pos).mpr hRHS
  have h2 : (C₀ : ℝ) * volume.real (Metric.thickening (1 / 2) S) / volume.real (Metric.ball (0 : E4) (1 / 2)) =
      (C₀ : ℝ) * (volume.real (Metric.ball (0 : E4) (1 / 2)))⁻¹ * volume.real (Metric.thickening (1 / 2) S) := by
    ring
  linarith

set_option maxHeartbeats 1600000 in
/-- **Part I (Uniform half-density under determinant-one linear maps):**
Every translation-bounded unit-gap counting measure `X` pushed forward by a determinant-one
linear equiv `A : E4 ≃L[ℝ] E4` has centered half-density (`HalfDensity`). -/
theorem unitGap_halfDensity_det_one {X : CountingMeasure}
    (htb : X.TranslationBounded) (hgap : X.UnitGap)
    (A : E4 ≃L[ℝ] E4) (hdet : |LinearMap.det (A : E4 →ₗ[ℝ] E4)| = 1) :
    (CountingMeasure.mk (fun x => X.mult (A.symm x)) (by
      intro r
      obtain ⟨C, hCpos, hC⟩ := A.symm.toContinuousLinearMap.bound
      refine ((X.finite_support (C * max 0 r + 1)).image A).subset ?_
      intro x hx
      refine ⟨A.symm x, ⟨?_, hx.2⟩, A.apply_symm_apply x⟩
      have h1 : ‖A.symm x‖ ≤ C * ‖x‖ := hC x
      have h2 : ‖x‖ < r := hx.1
      have hr0 : 0 ≤ r := le_trans (norm_nonneg x) h2.le
      have h3 : C * ‖x‖ ≤ C * max 0 r := by
        rw [max_eq_right hr0]
        exact mul_le_mul_of_nonneg_left h2.le hCpos.le
      linarith)).HalfDensity := by
  let Y : CountingMeasure := CountingMeasure.mk (fun x => X.mult (A.symm x)) (by
    intro r
    obtain ⟨C, hCpos, hC⟩ := A.symm.toContinuousLinearMap.bound
    refine ((X.finite_support (C * max 0 r + 1)).image A).subset ?_
    intro x hx
    refine ⟨A.symm x, ⟨?_, hx.2⟩, A.apply_symm_apply x⟩
    have h1 : ‖A.symm x‖ ≤ C * ‖x‖ := hC x
    have h2 : ‖x‖ < r := hx.1
    have hr0 : 0 ≤ r := le_trans (norm_nonneg x) h2.le
    have h3 : C * ‖x‖ ≤ C * max 0 r := by
      rw [max_eq_right hr0]
      exact mul_le_mul_of_nonneg_left h2.le hCpos.le
    linarith)
  change Tendsto (fun r : ℝ => (Y.ballCount 0 r : ℝ) / volume.real (Metric.ball (0 : E4) r))
    atTop (𝓝 (1 / 2))
  obtain ⟨C₀, hC₀⟩ := htb
  -- Operator norm bounds on A and A.symm
  obtain ⟨M₁, hM₁pos, hM₁⟩ := A.toContinuousLinearMap.bound
  obtain ⟨M₂, hM₂pos, hM₂⟩ := A.symm.toContinuousLinearMap.bound
  let M : ℝ := max M₁ (max M₂ 1)
  have hM_ge1 : 1 ≤ M := (le_max_right M₂ 1).trans (le_max_right M₁ _)
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos hM_ge1
  have hA_le : ∀ x : E4, ‖A x‖ ≤ M * ‖x‖ := fun x =>
    (hM₁ x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg x))
  have hAs_le : ∀ x : E4, ‖A.symm x‖ ≤ M * ‖x‖ := fun x =>
    (hM₂ x).trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg x))
  have hdetSymm : |LinearMap.det (A.symm : E4 →ₗ[ℝ] E4)| = 1 := by
    have h1 : LinearMap.det (A.symm : E4 →ₗ[ℝ] E4) * LinearMap.det (A : E4 →ₗ[ℝ] E4) = 1 := by
      rw [← LinearMap.det_comp]
      have hcomp : ((A.symm : E4 →ₗ[ℝ] E4).comp (A : E4 →ₗ[ℝ] E4)) = LinearMap.id := by ext; simp
      rw [hcomp, LinearMap.det_id]
    have h2 := congrArg abs h1
    rw [abs_mul, hdet, mul_one, abs_one] at h2
    exact h2
  -- Key Tonelli identity: for every R > 0,
  -- (1/2) * vol(B_R) = ∑' x : {x // X.mult x ≠ 0}, X.mult x * ∫_{t ∈ E_R} stdKernel(x - t) dt
  -- where E_R = A⁻¹(B_R) has volume = vol(B_R)!
  have hvol_E : ∀ R : ℝ, volume (A ⁻¹' Metric.ball (0 : E4) R) = volume (Metric.ball (0 : E4) R) := by
    intro R
    rw [Measure.addHaar_preimage_continuousLinearEquiv volume A, hdetSymm, ENNReal.ofReal_one, one_mul]
  have htonelli : ∀ R : ℝ, 0 < R →
      (1 / 2 : ℝ) * volume.real (Metric.ball (0 : E4) R) =
        ∑' x : E4, (X.mult x : ℝ) * ∫ t in A ⁻¹' Metric.ball (0 : E4) R, stdKernel (x - t) ∂volume := by
    intro R hR
    let ER := A ⁻¹' Metric.ball (0 : E4) R
    have hER_meas : MeasurableSet ER := (Metric.isOpen_ball.preimage A.continuous).measurableSet
    have hER_fin : volume ER < ⊤ := by rw [hvol_E R]; exact measure_ball_lt_top
    -- Use lintegral_tsum on countable support {x // X.mult x ≠ 0}
    have hsupp_cnt : {x : E4 | X.mult x ≠ 0}.Countable := by
      have hsub : {x : E4 | X.mult x ≠ 0} ⊆ ⋃ n : ℕ, {x : E4 | ‖x‖ < (n : ℝ) ∧ X.mult x ≠ 0} := by
        intro x hx
        obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
        exact Set.mem_iUnion.mpr ⟨n, hn, hx⟩
      exact (Set.countable_iUnion fun n : ℕ => (X.finite_support (n : ℝ)).countable).mono hsub
    haveI : Countable {x : E4 // X.mult x ≠ 0} := hsupp_cnt.to_subtype
    let S := {x : E4 // X.mult x ≠ 0}
    have hsum_enn : ∀ t : E4,
        (∑' x : S, (X.mult x.1 : ℝ≥0∞) * ENNReal.ofReal (stdKernel (x.1 - t))) = ENNReal.ofReal (1 / 2) := by
      intro t
      have hs := unitGap_stdKernel_hasSum hgap le_rfl t
      simp only [one_pow, inv_one, one_mul, one_smul] at hs
      have hts : (∑' x : S, (X.mult x.1 : ℝ) * stdKernel (x.1 - t)) = 1 / 2 := by
        rw [← hs.tsum_eq]
        exact tsum_subtype_eq_of_support_subset (f := fun x : E4 => (X.mult x : ℝ) * stdKernel (x - t))
          (s := {x : E4 | X.mult x ≠ 0}) fun x hx => by
            intro h0; exact hx (by simp [h0])
      rw [← hts, ENNReal.ofReal_tsum_of_nonneg (fun x => mul_nonneg (Nat.cast_nonneg _) (stdKernel_nonneg _))
        (hs.summable.subtype _)]
      congr 1; ext x
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    have hlin := MeasureTheory.lintegral_tsum (μ := volume.restrict ER)
      (f := fun x : S => fun t : E4 => (X.mult x.1 : ℝ≥0∞) * ENNReal.ofReal (stdKernel (x.1 - t)))
      (fun x => ((ENNReal.measurable_ofReal.comp
        (stdKernel_continuous.comp (continuous_const.sub continuous_id)).measurable).const_mul _).aemeasurable)
    have hlhs_lin : ∫⁻ t in ER, (∑' x : S, (X.mult x.1 : ℝ≥0∞) * ENNReal.ofReal (stdKernel (x.1 - t))) ∂volume =
        ENNReal.ofReal ((1 / 2 : ℝ) * volume.real (Metric.ball (0 : E4) R)) := by
      simp_rw [hsum_enn]
      rw [setLIntegral_const, hvol_E R, Measure.real,
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    rw [hlhs_lin] at hlin
    have hterm_eq : ∀ x : S,
        (∫⁻ t in ER, (X.mult x.1 : ℝ≥0∞) * ENNReal.ofReal (stdKernel (x.1 - t)) ∂volume) =
        ENNReal.ofReal ((X.mult x.1 : ℝ) * ∫ t in ER, stdKernel (x.1 - t) ∂volume) := by
      intro x
      have hmeas_x : Measurable (fun t : E4 => ENNReal.ofReal (stdKernel (x.1 - t))) :=
        ENNReal.measurable_ofReal.comp (stdKernel_continuous.comp (continuous_const.sub continuous_id)).measurable
      rw [lintegral_const_mul _ hmeas_x]
      have hint_x : IntegrableOn (fun t : E4 => stdKernel (x.1 - t)) ER volume :=
        (stdKernel_integrable.comp_sub_left x.1).integrableOn
      rw [← ofReal_integral_eq_lintegral_ofReal hint_x (Eventually.of_forall fun _ => stdKernel_nonneg _),
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    simp_rw [hterm_eq] at hlin
    have hsum_real : Summable (fun x : S => (X.mult x.1 : ℝ) * ∫ t in ER, stdKernel (x.1 - t) ∂volume) := by
      refine ENNReal.summable_toReal (ne_of_lt ?_) |> fun h => h.congr fun x =>
        ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun _ => stdKernel_nonneg _))
      rw [← hlin]; exact ENNReal.ofReal_lt_top
    have hts_eq : ENNReal.ofReal ((1 / 2 : ℝ) * volume.real (Metric.ball (0 : E4) R)) =
        ENNReal.ofReal (∑' x : S, (X.mult x.1 : ℝ) * ∫ t in ER, stdKernel (x.1 - t) ∂volume) := by
      rw [hlin, ENNReal.ofReal_tsum_of_nonneg
        (fun x => mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun _ => stdKernel_nonneg _)) hsum_real]
    have hreal := (ENNReal.ofReal_eq_ofReal_iff (by positivity) (tsum_nonneg fun _ =>
      mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun _ => stdKernel_nonneg _))).mp hts_eq
    rw [hreal]
    exact tsum_subtype_eq_of_support_subset
      (f := fun x : E4 => (X.mult x : ℝ) * ∫ t in ER, stdKernel (x - t) ∂volume)
      (s := {x : E4 | X.mult x ≠ 0}) fun x hx => by
        intro h0; exact hx (by simp [h0])
  -- Now compare Y.ballCount 0 R = ∑_{x ∈ E_R} X.mult x with (1/2) * vol(B_R)!
  obtain ⟨K10, hK10_nn, hK10⟩ := stdKernel_decay 10
  -- Clean tail decay: ∫_{‖u‖ ≥ L} stdKernel u du → 0 as L → ∞ (by DCT!)
  have htail_tendsto : Tendsto (fun L : ℝ => ∫ u in (Metric.ball (0 : E4) L)ᶜ, stdKernel u ∂volume)
      atTop (𝓝 0) := by
    have hconv := tendsto_integral_filter_of_dominated_convergence
      (fun u : E4 => stdKernel u)
      (F := fun L u => ((Metric.ball (0 : E4) L)ᶜ).indicator stdKernel u)
      (f := fun _ => (0 : ℝ)) (l := atTop) (μ := volume)
      (Eventually.of_forall fun L =>
        stdKernel_continuous.aestronglyMeasurable.indicator Metric.isOpen_ball.measurableSet.compl)
      (Eventually.of_forall fun L => Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ => stdKernel_nonneg _) _)]
        exact Set.indicator_le_self' (fun _ _ => stdKernel_nonneg _) u)
      stdKernel_integrable
      (Eventually.of_forall fun u => by
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨‖u‖ + 1, fun L hL => ?_⟩)
        symm
        apply Set.indicator_of_notMem
        simp [Metric.mem_ball, dist_zero_right]; linarith)
    simpa [integral_indicator Metric.isOpen_ball.measurableSet.compl] using hconv
  -- Quantitative shell tail bound for exterior x with ‖A x‖ ≥ R + M * L:
  -- For any x with dist x E_R ≥ d > 0:
  -- ∫_{E_R} stdKernel(x - t) dt ≤ ∫_{‖u‖ ≥ d} stdKernel(u) du ≤ (K10 / (1 + d)^4) * ∫ (1 + ‖u‖)^(-6) du!
  have hint_inv6 : Integrable (fun u : E4 => (1 + ‖u‖) ^ (-(6 : ℤ))) volume := by
    have h1 := integrable_one_add_norm (μ := volume) (E := E4) (r := (6 : ℝ)) (by
      rw [finrank_euclideanSpace_fin]; norm_num)
    refine h1.congr (Eventually.of_forall fun u => ?_)
    dsimp only
    rw [show (-(6 : ℝ)) = ((-(6 : ℤ) : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
  set I6 : ℝ := ∫ u : E4, (1 + ‖u‖) ^ (-(6 : ℤ)) ∂volume
  have hI6_nn : 0 ≤ I6 := integral_nonneg fun _ => by positivity
  -- Now prove |Y.ballCount 0 R / vol(B_R) - 1/2| < ε for large R!
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨L₀, hL₀⟩ := (Metric.tendsto_atTop.mp htail_tendsto) (ε / 8) (by linarith)
  -- For any R with √R ≥ max L₀ 2 and M * √R < R / 2, bound the 3 error pieces!
  -- Term 1 (interior missing mass): ≤ (Y.ballCount 0 R / vol(B_R)) * (∫_{‖u‖ ≥ L} stdKernel)
  -- Term 2 (collar R - M L ≤ ‖A x‖ < R + M L): ≤ C_col * ((R + M L + M)⁴ - (R - M L - M)⁴) / R⁴ = O(1 / √R) → 0!
  -- Term 3 (exterior ‖A x‖ ≥ R + M L): sum over shells k = 0, 1, ... of R + M(L + k) ≤ ‖A x‖ < R + M(L + k + 1):
  --   each shell has distance ≥ L + k from E_R, and count ≤ C_col * (R + M(L + k + 1) + M)⁴ / ... wait:
  --   Even simpler: split exterior into {R + M L ≤ ‖A x‖ < 2 R} (distance ≥ L, count ≤ C_b * (2 M R)⁴)
  --   AND {‖A x‖ ≥ 2 R} (sum over shells n ≥ ⌈2 R⌉ with n ≤ ‖A x‖ < n + 1, distance ≥ (n - R)/M ≥ n/(2M),
  --   count ≤ C_b * (M (n + 1))⁴, kernel ≤ K10 * I6 / (1 + n/(2M))⁴? Wait: n⁴ / n⁴ doesn't converge! Use K10 → 10:
  --   (1 + d)^6 instead of (1 + d)^4, leaving (1 + ‖u‖)^(-4)? No, in ℝ⁴ we need (1 + ‖u‖)^(-5) integrable,
  --   so use `stdKernel_decay 12` to get `(1 + d)^6` and `(1 + ‖u‖)^(-6)`!! Then n^4 / n^6 = 1/n^2 converges!)
  -- YES!! `stdKernel_decay 12` gives `K12 * I6 / (1 + d)^6`, and `∑_{n ≥ 2R} (n+1)^4 / (1 + n/(2M))^6 = O(1 / R) → 0`!!
  obtain ⟨K12, hK12_nn, hK12⟩ := stdKernel_decay 12
  have hkern_dist6 : ∀ (d : ℝ), 0 ≤ d → ∀ (S : Set E4), MeasurableSet S →
      (∀ t ∈ S, d ≤ ‖t‖) →
      ∫ t in S, stdKernel t ∂volume ≤ K12 * I6 / (1 + d) ^ 6 := by
    intro d hd S hS hSd
    have hle : ∫ t in S, stdKernel t ∂volume ≤
        ∫ t in S, (K12 / (1 + d) ^ 6) * (1 + ‖t‖) ^ (-(6 : ℤ)) ∂volume := by
      refine setIntegral_mono_on stdKernel_integrable.integrableOn
        (hint_inv6.const_mul _).integrableOn hS fun t ht => ?_
      have h12 := hK12 t
      have h1d : (1 + d) ^ 6 ≤ (1 + ‖t‖) ^ 6 :=
        pow_le_pow_left₀ (by linarith) (by linarith [hSd t ht]) 6
      have hpos1 : 0 < (1 + ‖t‖) ^ 6 := by positivity
      have hpos2 : 0 < (1 + d) ^ 6 := by positivity
      rw [zpow_neg, show (1 + ‖t‖) ^ (6 : ℤ) = (1 + ‖t‖) ^ (6 : ℕ) from rfl,
        div_mul_eq_mul_div, le_div_iff₀ hpos2]
      have hmul : stdKernel t * (1 + d) ^ 6 ≤ stdKernel t * (1 + ‖t‖) ^ 6 :=
        mul_le_mul_of_nonneg_left h1d (stdKernel_nonneg t)
      have hstep : stdKernel t * (1 + ‖t‖) ^ 6 ≤ K12 * ((1 + ‖t‖) ^ 6)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hpos1]
        have heq : stdKernel t * (1 + ‖t‖) ^ 6 * (1 + ‖t‖) ^ 6 = (1 + ‖t‖) ^ 12 * stdKernel t := by ring
        rw [heq]; exact h12
      linarith only [hmul, hstep]
    calc ∫ t in S, stdKernel t ∂volume
        ≤ ∫ t in S, (K12 / (1 + d) ^ 6) * (1 + ‖t‖) ^ (-(6 : ℤ)) ∂volume := hle
      _ = (K12 / (1 + d) ^ 6) * ∫ t in S, (1 + ‖t‖) ^ (-(6 : ℤ)) ∂volume := integral_const_mul _ _
      _ ≤ (K12 / (1 + d) ^ 6) * I6 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact setIntegral_le_integral hint_inv6 (Eventually.of_forall fun _ => by positivity)
      _ = K12 * I6 / (1 + d) ^ 6 := by ring
  -- Concrete constants for the O(1/√R) bounds
  set Cvol : ℝ := (C₀ : ℝ) * (volume.real (Metric.ball (0 : E4) (1 / 2)))⁻¹
  have hCvol_nn : 0 ≤ Cvol := by positivity
  -- Constant bound on Y.ballCount 0 r / vol(B_r) for all r ≥ 1:
  -- A⁻¹(B_r) ⊆ B_{M r}, so Y.ballCount 0 r ≤ X.ballCount 0 (M r) ≤ C₀ * (4 M r + 7)^4 ≤ C_dens * vol(B_r)!
  set Cdens : ℝ := (C₀ : ℝ) * (4 * M + 7) ^ 4 / (Real.pi ^ 2 / 2)
  have hCdens_nn : 0 ≤ Cdens := by positivity
  -- Pick L large enough that BOTH tail(L) ≤ ε / (4 * (Cdens + 1)) AND K12 * I6 / (1 + L)^6 ≤ ...
  -- Actually even cleaner: fix L : ℝ ≥ max L₀ 1 so that
  -- (Cdens + 1) * tail(L) < ε / 4 AND C₀ * (8 * M + 7)^4 / (Real.pi^2 / 2) * (K12 * I6 / (1 + L)^6) < ε / 4!
  -- Wait: L DOESN'T EVEN NEED TO GROW WITH R!! A FIXED LARGE L WORKS FOR ANY FIXED ε > 0!!
  -- OH!! STOP AND ADMIRE THAT!!
  -- For FIXED ε > 0:
  -- 1. Pick a FIXED constant L ≥ 1 such that:
  --    (a) (Cdens + 1) * ∫_{‖u‖ ≥ L} stdKernel < ε / 4, AND
  --    (b) ((C₀ : ℝ) * (8 * M + 7) ^ 4 / (Real.pi ^ 2 / 2)) * (K12 * I6 / (1 + L) ^ 6) < ε / 4!
  -- 2. Then as R → ∞ (with FIXED L!):
  --    (a) Collar {R - M L ≤ ‖A x‖ < R + M L} has thickened volume O_L(R³), so divided by R⁴ it is O_L(1/R) < ε / 4!
  --    (b) Far exterior {‖A x‖ ≥ 2 R} has sum ≤ ∑_{n ≥ 1} C₀ (4 M (2^n R) + 7)^4 * K12 I6 / (1 + 2^{n-1} R / M)^6 = O(1/R²) < ε / 4!
  --    (c) Mid exterior {R + M L ≤ ‖A x‖ < 2 R} has distance ≥ L from E_R and count ≤ C₀ (8 M R + 7)^4, so divided by vol(B_R) it is < ε / 4!
  --    (d) Interior {‖A x‖ < R - M L} has integral ∈ [1 - tail(L), 1], so error ≤ (Y.ballCount 0 R / vol(B_R)) * tail(L) < ε / 4!
  -- TOTAL ERROR < ε/4 + ε/4 + ε/4 + ε/4 = ε!!
  have hL_tail_exist : ∃ L : ℝ, 1 ≤ L ∧
      (Cdens + 1) * (∫ u in (Metric.ball (0 : E4) L)ᶜ, stdKernel u ∂volume) < ε / 4 ∧
      ((C₀ : ℝ) * (8 * M + 7) ^ 4 / (Real.pi ^ 2 / 2)) * (K12 * I6 / (1 + L) ^ 6) < ε / 4 := by
    have hε1 : 0 < ε / (4 * (Cdens + 1)) := by positivity
    obtain ⟨L1, hL1⟩ := (Metric.tendsto_atTop.mp htail_tendsto) (ε / (4 * (Cdens + 1))) hε1
    let Cmid : ℝ := ((C₀ : ℝ) * (8 * M + 7) ^ 4 / (Real.pi ^ 2 / 2)) * (K12 * I6)
    have hCmid_nn : 0 ≤ Cmid := by positivity
    let L : ℝ := max (max L1 1) (4 * Cmid / ε + 1)
    have hL_ge1 : 1 ≤ L := (le_max_right L1 1).trans (le_max_left _ _)
    have hL_geL1 : L1 ≤ L := (le_max_left L1 1).trans (le_max_left _ _)
    refine ⟨L, hL_ge1, ?_, ?_⟩
    · have hd := hL1 L hL_geL1
      rw [Real.dist_eq, sub_zero] at hd
      have hlt : ∫ u in (Metric.ball (0 : E4) L)ᶜ, stdKernel u ∂volume < ε / (4 * (Cdens + 1)) :=
        (le_abs_self _).trans_lt hd
      have hpos : 0 < Cdens + 1 := by positivity
      calc (Cdens + 1) * ∫ u in (Metric.ball (0 : E4) L)ᶜ, stdKernel u ∂volume
          < (Cdens + 1) * (ε / (4 * (Cdens + 1))) := mul_lt_mul_of_pos_left hlt hpos
        _ = ε / 4 := by field_simp [hpos.ne']
    · have hL_ge : 4 * Cmid / ε + 1 ≤ L := le_max_right _ _
      have hpow : 1 + L ≤ (1 + L) ^ 6 := by
        have h1 : 1 ≤ 1 + L := by linarith
        exact le_self_pow₀ h1 (by omega)
      have hden_gt : 4 * Cmid / ε < (1 + L) ^ 6 := by linarith
      have hrew : ((C₀ : ℝ) * (8 * M + 7) ^ 4 / (Real.pi ^ 2 / 2)) * (K12 * I6 / (1 + L) ^ 6) =
          Cmid / (1 + L) ^ 6 := by ring
      rw [hrew, div_lt_iff₀ (by positivity)]
      have h1 : Cmid < (ε / 4) * (1 + L) ^ 6 := by
        have h2 := (div_lt_iff₀ hε).mp hden_gt
        linarith
      linarith
  obtain ⟨L, hL_ge1, hL_tail, hL_mid⟩ := hL_tail_exist
  -- Far exterior constant: ∑_{k=0}^∞ 2^{-2k} = 4/3, each dyadic shell [2^k * (2R), 2^{k+1} * (2R)]
  -- has distance ≥ (2^k * 2 R - R) / M ≥ 2^k * R / M and count ≤ C₀ * (4 M * 2^{k+1} * 2 R + 7)^4 ≤ C₀ * (16 M + 7)^4 * (2^k * R)^4!
  let Cfar : ℝ := 2 * ((C₀ : ℝ) * (16 * M + 7) ^ 4 / (Real.pi ^ 2 / 2)) * (K12 * I6 * M ^ 6)
  have hCfar_nn : 0 ≤ Cfar := by positivity
  -- Collar constant: thickening (1/2) of {R - M L ≤ ‖A x‖ < R + M L} is contained in
  -- A⁻¹(B(0, R + M L + M) \ B(0, R - M L - M)), whose volume is vol(B_{R+W}) - vol(B_{R-W})
  -- = (π²/2) * ((R+W)⁴ - (R-W)⁴) = (π²/2) * (8 R³ W + 8 R W³) ≤ (π²/2) * 16 W R³ (for R ≥ W)!
  let W : ℝ := M * L + M
  have hW_pos : 0 < W := by positivity
  let Ccol : ℝ := Cvol * (16 * W)
  have hCcol_nn : 0 ≤ Ccol := by positivity
  -- Choose R₀ ≥ max (2 * W + 1) (max (4 * Ccol / ε + 1) (4 * Cfar / ε + 1))!
  let R₀ : ℝ := max (2 * W + 1) (max (4 * Ccol / ε + 1) (4 * Cfar / ε + 1))
  refine ⟨R₀, fun R hR => ?_⟩
  have hR_ge2W : 2 * W + 1 ≤ R := (le_max_left _ _).trans hR
  have hR_ge1 : 1 ≤ R := by linarith
  have hR_pos : 0 < R := by linarith
  have hR_col : 4 * Ccol / ε + 1 ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have hR_far : 4 * Cfar / ε + 1 ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hR
  have hvolR_pos : 0 < volume.real (Metric.ball (0 : E4) R) := by
    rw [volume_real_ball_E4 0 hR_pos.le]; positivity
  -- Express Y.ballCount 0 R as ∑_{x ∈ X.window (M R + 1), ‖A x‖ < R} X.mult x
  have hYbc_eq : (Y.ballCount 0 R : ℝ) =
      ∑ x ∈ (X.window (M * R + 1)).filter (fun x => ‖A x‖ < R), (X.mult x : ℝ) := by
    unfold CountingMeasure.ballCount
    simp only [norm_zero, zero_add, dist_zero_right, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
    have h1 : ∑ y ∈ Y.window R, (if ‖y‖ < R then (Y.mult y : ℝ) else 0) =
        ∑ y ∈ Y.window R, (Y.mult y : ℝ) :=
      Finset.sum_congr rfl fun y hy => by
        rw [if_pos ((Y.finite_support R).mem_toFinset.mp hy).1]
    rw [h1]
    refine Finset.sum_bij (fun y _ => A.symm y) ?_ ?_ ?_ ?_
    · intro y hy
      have ⟨hyn, hyne⟩ := (Y.finite_support R).mem_toFinset.mp hy
      refine Finset.mem_filter.mpr ⟨(X.finite_support _).mem_toFinset.mpr ⟨?_, hyne⟩, ?_⟩
      · have := hAs_le y; nlinarith
      · simpa using hyn
    · intro y₁ _ y₂ _ h; exact A.symm.injective h
    · intro x hx
      have ⟨hxW, hxA⟩ := Finset.mem_filter.mp hx
      have hxne := ((X.finite_support _).mem_toFinset.mp hxW).2
      refine ⟨A x, (Y.finite_support R).mem_toFinset.mpr ⟨hxA, by simpa [Y] using hxne⟩, A.symm_apply_apply x⟩
    · intro y _; rfl
  -- Bound Y.ballCount 0 R / vol(B_R) ≤ Cdens
  have hY_le_Cdens : (Y.ballCount 0 R : ℝ) / volume.real (Metric.ball (0 : E4) R) ≤ Cdens := by
    have hbc_le : (Y.ballCount 0 R : ℝ) ≤ (X.ballCount 0 (M * R + 1) : ℝ) := by
      rw [hYbc_eq]
      unfold CountingMeasure.ballCount
      simp only [norm_zero, zero_add, dist_zero_right, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun x hx => ?_
      have hxlt : ‖x‖ < M * R + 1 := ((X.finite_support _).mem_toFinset.mp hx).1
      rw [if_pos hxlt]; split_ifs
      · exact le_rfl
      · exact Nat.cast_nonneg _
    have hpoly := ballCount_le_poly hC₀ (by positivity : 0 ≤ M * R + 1)
    have hR3 : 3 ≤ R := by dsimp only [W] at hR_ge2W; nlinarith
    have hlin : 4 * (M * R + 1) + 7 ≤ (4 * M + 7) * R := by nlinarith
    have hpow : (4 * (M * R + 1) + 7) ^ 4 ≤ ((4 * M + 7) * R) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hlin 4
    rw [volume_real_ball_E4 0 hR_pos.le, div_le_iff₀ (by positivity)]
    have hstep : (Y.ballCount 0 R : ℝ) ≤ (C₀ : ℝ) * ((4 * M + 7) * R) ^ 4 :=
      hbc_le.trans (hpoly.trans (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)))
    have hrhs : Cdens * (Real.pi ^ 2 / 2 * R ^ 4) = (C₀ : ℝ) * ((4 * M + 7) * R) ^ 4 := by
      dsimp only [Cdens]; rw [mul_pow]; field_simp [Real.pi_ne_zero]
    linarith
  -- Helper: bound collar counts for S_in = {R - M*L ≤ ‖A x‖ < R} and S_out = {R ≤ ‖A x‖ < R + M*L}
  have hcollar_bd : ∀ (r₁ r₂ : ℝ), R - M * L ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ R + M * L →
      (∑ x ∈ (X.window (M * (R + M * L) + 1)).filter (fun x => r₁ ≤ ‖A x‖ ∧ ‖A x‖ < r₂), (X.mult x : ℝ)) ≤
        Ccol / R * volume.real (Metric.ball (0 : E4) R) := by
    intro r₁ r₂ hr1 h12 hr2
    let S : Set E4 := {x : E4 | r₁ ≤ ‖A x‖ ∧ ‖A x‖ < r₂}
    have hSmeas : MeasurableSet S :=
      (isClosed_le continuous_const (continuous_norm.comp A.continuous)).measurableSet.inter
      (isOpen_lt (continuous_norm.comp A.continuous) continuous_const).measurableSet
    have hSsub : S ⊆ Metric.ball (0 : E4) (M * (R + M * L) + 1) := fun x hx => by
      rw [Metric.mem_ball, dist_zero_right]
      have h1 : ‖x‖ = ‖A.symm (A x)‖ := by rw [A.symm_apply_apply]
      rw [h1]
      have := hAs_le (A x)
      have : ‖A x‖ < R + M * L := lt_of_lt_of_le hx.2 hr2
      nlinarith
    have hcol := collar_count_le_volume hC₀ S hSmeas (M * (R + M * L) + 1) hSsub
    have hthick_sub : Metric.thickening (1 / 2) S ⊆
        A ⁻¹' (Metric.ball (0 : E4) (R + W) \ Metric.ball (0 : E4) (R - W)) := by
      intro t ht
      obtain ⟨x, hxS, hdx⟩ := Metric.mem_thickening_iff.mp ht
      rw [dist_eq_norm] at hdx
      have hAt : ‖A t - A x‖ < M := by
        rw [← map_sub]
        have := hA_le (t - x)
        nlinarith
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right]
        have htri : ‖A t‖ ≤ ‖A t - A x‖ + ‖A x‖ := by
          have := norm_add_le (A t - A x) (A x); simpa using this
        have : ‖A x‖ < R + M * L := lt_of_lt_of_le hxS.2 hr2
        dsimp only [W]; linarith
      · rw [Metric.mem_ball, dist_zero_right, not_lt]
        have htri : ‖A x‖ ≤ ‖A t - A x‖ + ‖A t‖ := by
          have := norm_add_le (A x - A t) (A t); rw [norm_sub_rev] at this; simpa using this
        dsimp only [W]; linarith [hxS.1]
    have hvol_diff : volume.real (Metric.thickening (1 / 2) S) ≤
        (16 * W / R) * volume.real (Metric.ball (0 : E4) R) := by
      have hle_m : volume (Metric.thickening (1 / 2) S) ≤
          volume (Metric.ball (0 : E4) (R + W) \ Metric.ball (0 : E4) (R - W)) := by
        calc volume (Metric.thickening (1 / 2) S)
            ≤ volume (A ⁻¹' (Metric.ball (0 : E4) (R + W) \ Metric.ball (0 : E4) (R - W))) :=
              measure_mono hthick_sub
          _ = volume (Metric.ball (0 : E4) (R + W) \ Metric.ball (0 : E4) (R - W)) := by
              rw [Measure.addHaar_preimage_continuousLinearEquiv volume A, hdetSymm,
                ENNReal.ofReal_one, one_mul]
      have hsub_ball : Metric.ball (0 : E4) (R - W) ⊆ Metric.ball (0 : E4) (R + W) :=
        Metric.ball_subset_ball (by linarith)
      have hdiff_eq : volume (Metric.ball (0 : E4) (R + W) \ Metric.ball (0 : E4) (R - W)) =
          volume (Metric.ball (0 : E4) (R + W)) - volume (Metric.ball (0 : E4) (R - W)) :=
        measure_diff hsub_ball Metric.isOpen_ball.nullMeasurableSet measure_ball_lt_top.ne
      have hreal_le : volume.real (Metric.thickening (1 / 2) S) ≤
          volume.real (Metric.ball (0 : E4) (R + W)) - volume.real (Metric.ball (0 : E4) (R - W)) := by
        have hfin : volume (Metric.ball (0 : E4) (R + W) \ Metric.ball (0 : E4) (R - W)) ≠ ⊤ :=
          (lt_of_le_of_lt (measure_mono Set.diff_subset) measure_ball_lt_top).ne
        have h1 : volume.real (Metric.thickening (1 / 2) S) ≤
            volume.real (Metric.ball (0 : E4) (R + W) \ Metric.ball (0 : E4) (R - W)) :=
          ENNReal.toReal_mono hfin hle_m
        have h2 : volume.real (Metric.ball (0 : E4) (R + W) \ Metric.ball (0 : E4) (R - W)) =
            volume.real (Metric.ball (0 : E4) (R + W)) - volume.real (Metric.ball (0 : E4) (R - W)) := by
          simp only [Measure.real]
          rw [hdiff_eq, ENNReal.toReal_sub_of_le (measure_mono hsub_ball) measure_ball_lt_top.ne]
        linarith
      rw [volume_real_ball_E4 0 (by linarith), volume_real_ball_E4 0 (by linarith)] at hreal_le
      rw [volume_real_ball_E4 0 hR_pos.le]
      have halg : (R + W) ^ 4 - (R - W) ^ 4 ≤ 16 * W * R ^ 3 := by
        have h1 : (R + W) ^ 4 - (R - W) ^ 4 = 8 * W * R ^ 3 + 8 * W ^ 3 * R := by ring
        have hWleR : W ^ 2 ≤ R ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hWleR (mul_nonneg hW_pos.le hR_pos.le)]
      have hrhs_eq : (16 * W / R) * (Real.pi ^ 2 / 2 * R ^ 4) =
          Real.pi ^ 2 / 2 * (16 * W * R ^ 3) := by
        field_simp [hR_pos.ne']
      rw [hrhs_eq]
      have hpi_pos : 0 ≤ Real.pi ^ 2 / 2 := by positivity
      nlinarith
    calc ∑ x ∈ (X.window (M * (R + M * L) + 1)).filter (fun x => r₁ ≤ ‖A x‖ ∧ ‖A x‖ < r₂), (X.mult x : ℝ)
        ≤ Cvol * volume.real (Metric.thickening (1 / 2) S) := by simpa [S, Cvol] using hcol
      _ ≤ Cvol * ((16 * W / R) * volume.real (Metric.ball (0 : E4) R)) :=
          mul_le_mul_of_nonneg_left hvol_diff hCvol_nn
      _ = Ccol / R * volume.real (Metric.ball (0 : E4) R) := by dsimp only [Ccol]; ring
  -- Now prove BOTH bounds:
  -- Lower bound: (1/2) * vol(B_R) ≤ Y.ballCount 0 R + collar_out + mid_ext + far_ext
  -- Upper bound: Y.ballCount 0 R - collar_in - interior_tail ≤ (1/2) * vol(B_R)
  have hton := htonelli R hR_pos
  let ER := A ⁻¹' Metric.ball (0 : E4) R
  have hER_meas : MeasurableSet ER := (Metric.isOpen_ball.preimage A.continuous).measurableSet
  have hsum_all : Summable (fun x : E4 => (X.mult x : ℝ) * ∫ t in ER, stdKernel (x - t) ∂volume) := by
    -- Summable since it's the subtype sum from htonelli!
    by_contra hns
    rw [tsum_eq_zero_of_not_summable hns] at hton
    linarith
  have hint_le1 : ∀ x : E4, ∫ t in ER, stdKernel (x - t) ∂volume ≤ 1 := fun x => by
    calc ∫ t in ER, stdKernel (x - t) ∂volume
        ≤ ∫ t : E4, stdKernel (x - t) ∂volume :=
          setIntegral_le_integral (stdKernel_integrable.comp_sub_left x)
            (Eventually.of_forall fun _ => stdKernel_nonneg _)
      _ = ∫ u : E4, stdKernel u ∂volume :=
          MeasureTheory.integral_sub_left_eq_self stdKernel volume x
      _ = 1 := stdKernel_integral_one
  -- UPPER BOUND on Y.ballCount 0 R:
  -- For x with ‖A x‖ < R - M * L, ball x L ⊆ ER, so ∫_{ER} stdKernel(x - t) dt ≥ 1 - ∫_{‖u‖ ≥ L} stdKernel!
  have hub_Y : (Y.ballCount 0 R : ℝ) / volume.real (Metric.ball (0 : E4) R) < 1 / 2 + ε := by
    let F_in := (X.window (M * (R + M * L) + 1)).filter (fun x => ‖A x‖ < R - M * L)
    let F_col := (X.window (M * (R + M * L) + 1)).filter (fun x => R - M * L ≤ ‖A x‖ ∧ ‖A x‖ < R)
    have hsplit_Y : (Y.ballCount 0 R : ℝ) =
        (∑ x ∈ F_in, (X.mult x : ℝ)) + (∑ x ∈ F_col, (X.mult x : ℝ)) := by
      rw [hYbc_eq]
      have hsubW : (X.window (M * R + 1)).filter (fun x => ‖A x‖ < R) = F_in ∪ F_col := by
        ext x; simp only [F_in, F_col, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro ⟨hxW, hxR⟩
          have ⟨hxn, hxne⟩ := (X.finite_support _).mem_toFinset.mp hxW
          have hML0 : 0 ≤ M * (M * L) := by positivity
          have hxW2 : x ∈ X.window (M * (R + M * L) + 1) :=
            (X.finite_support _).mem_toFinset.mpr ⟨by linarith, hxne⟩
          rcases lt_or_ge ‖A x‖ (R - M * L) with hlt | hge
          · exact Or.inl ⟨hxW2, hlt⟩
          · exact Or.inr ⟨hxW2, hge, hxR⟩
        · rintro (⟨hxW2, hlt⟩ | ⟨hxW2, _, hxR⟩)
          · have hxne := ((X.finite_support _).mem_toFinset.mp hxW2).2
            have hxR : ‖A x‖ < R := by nlinarith
            have hxn : ‖x‖ < M * R + 1 := by
              have h1 : ‖x‖ = ‖A.symm (A x)‖ := by rw [A.symm_apply_apply]
              rw [h1]; have := hAs_le (A x); nlinarith
            exact ⟨(X.finite_support _).mem_toFinset.mpr ⟨hxn, hxne⟩, hxR⟩
          · have hxne := ((X.finite_support _).mem_toFinset.mp hxW2).2
            have hxn : ‖x‖ < M * R + 1 := by
              have h1 : ‖x‖ = ‖A.symm (A x)‖ := by rw [A.symm_apply_apply]
              rw [h1]; have := hAs_le (A x); nlinarith
            exact ⟨(X.finite_support _).mem_toFinset.mpr ⟨hxn, hxne⟩, hxR⟩
      rw [hsubW, Finset.sum_union]
      rw [Finset.disjoint_left]; intro x hx1 hx2
      linarith [(Finset.mem_filter.mp hx1).2, (Finset.mem_filter.mp hx2).2.1]
    -- On F_in, ∫_{ER} stdKernel(x - t) dt ≥ 1 - ∫_{‖u‖ ≥ L} stdKernel
    have hin_lb : ∀ x ∈ F_in,
        1 - (∫ u in (Metric.ball (0 : E4) L)ᶜ, stdKernel u ∂volume) ≤
          ∫ t in ER, stdKernel (x - t) ∂volume := by
      intro x hx
      have hxlt : ‖A x‖ < R - M * L := (Finset.mem_filter.mp hx).2
      have hball_sub : Metric.ball x L ⊆ ER := fun t ht => by
        rw [Metric.mem_ball, dist_eq_norm] at ht
        rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right]
        have htri : ‖A t‖ ≤ ‖A (t - x)‖ + ‖A x‖ := by
          rw [map_sub]; have := norm_add_le (A t - A x) (A x); simpa using this
        have := hA_le (t - x)
        nlinarith
      have h1 : ∫ t in Metric.ball x L, stdKernel (x - t) ∂volume ≤
          ∫ t in ER, stdKernel (x - t) ∂volume :=
        setIntegral_mono_set (stdKernel_integrable.comp_sub_left x).integrableOn
          (Eventually.of_forall fun _ => stdKernel_nonneg _)
          (Filter.Eventually.of_forall fun _ ht => hball_sub ht)
      have hchg : ∫ t in Metric.ball x L, stdKernel (x - t) ∂volume =
          ∫ u in Metric.ball (0 : E4) L, stdKernel u ∂volume := by
        have hpre : (fun t : E4 => x - t) ⁻¹' Metric.ball (0 : E4) L = Metric.ball x L := by
          ext t; simp [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
        rw [← hpre]
        exact (Measure.measurePreserving_sub_left volume x).setIntegral_preimage_emb
          (Homeomorph.subLeft x).measurableEmbedding stdKernel (Metric.ball (0 : E4) L)
      have hcompl : (∫ u in Metric.ball (0 : E4) L, stdKernel u ∂volume) +
          (∫ u in (Metric.ball (0 : E4) L)ᶜ, stdKernel u ∂volume) = 1 := by
        rw [← stdKernel_integral_one]
        exact integral_add_compl Metric.isOpen_ball.measurableSet stdKernel_integrable
      linarith
    have hsum_in : (∑ x ∈ F_in, (X.mult x : ℝ)) * (1 - ∫ u in (Metric.ball (0 : E4) L)ᶜ, stdKernel u ∂volume) ≤
        (1 / 2 : ℝ) * volume.real (Metric.ball (0 : E4) R) := by
      calc (∑ x ∈ F_in, (X.mult x : ℝ)) * (1 - ∫ u in (Metric.ball (0 : E4) L)ᶜ, stdKernel u ∂volume)
          = ∑ x ∈ F_in, (X.mult x : ℝ) * (1 - ∫ u in (Metric.ball (0 : E4) L)ᶜ, stdKernel u ∂volume) :=
            Finset.sum_mul _ _ _
        _ ≤ ∑ x ∈ F_in, (X.mult x : ℝ) * ∫ t in ER, stdKernel (x - t) ∂volume :=
            Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hin_lb x hx) (Nat.cast_nonneg _)
        _ ≤ ∑' x : E4, (X.mult x : ℝ) * ∫ t in ER, stdKernel (x - t) ∂volume :=
            hsum_all.sum_le_tsum F_in fun _ _ =>
              mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun _ => stdKernel_nonneg _)
        _ = (1 / 2 : ℝ) * volume.real (Metric.ball (0 : E4) R) := hton.symm
    have hcol_le := hcollar_bd (R - M * L) R le_rfl (by nlinarith) (by nlinarith)
    have hin_le_Y : ∑ x ∈ F_in, (X.mult x : ℝ) ≤ (Y.ballCount 0 R : ℝ) := by
      rw [hsplit_Y]; linarith [Finset.sum_nonneg (s := F_col) fun x _ => (Nat.cast_nonneg (X.mult x) : (0 : ℝ) ≤ _)]
    have htail_nn : 0 ≤ ∫ u in (Metric.ball (0 : E4) L)ᶜ, stdKernel u ∂volume :=
      integral_nonneg fun _ => stdKernel_nonneg _
    have h1 : (∑ x ∈ F_in, (X.mult x : ℝ)) / volume.real (Metric.ball (0 : E4) R) ≤
        1 / 2 + Cdens * ∫ u in (Metric.ball (0 : E4) L)ᶜ, stdKernel u ∂volume := by
      have hdiv := div_le_div_of_nonneg_right hsum_in hvolR_pos.le
      have h2 : (∑ x ∈ F_in, (X.mult x : ℝ)) / volume.real (Metric.ball (0 : E4) R) -
          ((∑ x ∈ F_in, (X.mult x : ℝ)) / volume.real (Metric.ball (0 : E4) R)) *
            (∫ u in (Metric.ball (0 : E4) L)ᶜ, stdKernel u ∂volume) ≤ 1 / 2 := by
        have h3 : (1 / 2 : ℝ) * volume.real (Metric.ball (0 : E4) R) / volume.real (Metric.ball (0 : E4) R) = 1 / 2 := by
          field_simp [hvolR_pos.ne']
        have h4 : (∑ x ∈ F_in, (X.mult x : ℝ)) * (1 - ∫ u in (Metric.ball (0 : E4) L)ᶜ, stdKernel u ∂volume) /
            volume.real (Metric.ball (0 : E4) R) =
            (∑ x ∈ F_in, (X.mult x : ℝ)) / volume.real (Metric.ball (0 : E4) R) -
            ((∑ x ∈ F_in, (X.mult x : ℝ)) / volume.real (Metric.ball (0 : E4) R)) *
              (∫ u in (Metric.ball (0 : E4) L)ᶜ, stdKernel u ∂volume) := by ring
        linarith
      have h3 : (∑ x ∈ F_in, (X.mult x : ℝ)) / volume.real (Metric.ball (0 : E4) R) ≤ Cdens :=
        (div_le_div_of_nonneg_right hin_le_Y hvolR_pos.le).trans hY_le_Cdens
      nlinarith
    have hcol_div : (∑ x ∈ F_col, (X.mult x : ℝ)) / volume.real (Metric.ball (0 : E4) R) < ε / 4 := by
      have h1' : (∑ x ∈ F_col, (X.mult x : ℝ)) / volume.real (Metric.ball (0 : E4) R) ≤ Ccol / R := by
        rw [div_le_iff₀ hvolR_pos]; exact hcol_le
      have h2' : Ccol / R < ε / 4 := by
        rw [div_lt_iff₀ hR_pos]
        have := (div_lt_iff₀ hε).mp (by linarith : 4 * Ccol / ε < R)
        linarith
      linarith
    rw [hsplit_Y, add_div]
    nlinarith [hL_tail]
  -- LOWER BOUND on Y.ballCount 0 R:
  -- Split ∑' x into {‖A x‖ < R} (≤ Y.ballCount 0 R), {R ≤ ‖A x‖ < R + M*L} (collar),
  -- {R + M*L ≤ ‖A x‖ < 2 R} (mid ext), and {2^k * (2R) ≤ ‖A x‖ < 2^{k+1} * (2R)} (far ext)!
  have hlb_Y : 1 / 2 - ε < (Y.ballCount 0 R : ℝ) / volume.real (Metric.ball (0 : E4) R) := by
    let F_in := (X.window (M * R + 1)).filter (fun x => ‖A x‖ < R)
    let F_col := (X.window (M * (R + M * L) + 1)).filter (fun x => R ≤ ‖A x‖ ∧ ‖A x‖ < R + M * L)
    let F_mid := (X.window (M * (2 * R) + 1)).filter (fun x => R + M * L ≤ ‖A x‖ ∧ ‖A x‖ < 2 * R)
    let F_dyad : ℕ → Finset E4 := fun k =>
      (X.window (M * ((2 : ℝ) ^ (k + 1) * (2 * R)) + 1)).filter
        (fun x => (2 : ℝ) ^ k * (2 * R) ≤ ‖A x‖ ∧ ‖A x‖ < (2 : ℝ) ^ (k + 1) * (2 * R))
    -- Distance bound: if ‖A x‖ ≥ R + d_A, then for all t ∈ ER, ‖x - t‖ ≥ d_A / M!
    have hdist_ER : ∀ (x : E4) (dA : ℝ), 0 ≤ dA → R + dA ≤ ‖A x‖ →
        ∫ t in ER, stdKernel (x - t) ∂volume ≤ K12 * I6 / (1 + dA / M) ^ 6 := by
      intro x dA hdA hxA
      have hpre : (fun t : E4 => x - t) ⁻¹' ((fun t => x - t) '' ER) = ER := by
        ext t; constructor
        · rintro ⟨s, hs, hst⟩; have : s = t := by
            have := congrArg (fun v => x - v) hst; simpa using this
          rwa [← this]
        · intro ht; exact ⟨t, ht, rfl⟩
      have hchg : ∫ t in ER, stdKernel (x - t) ∂volume =
          ∫ u in (fun t => x - t) '' ER, stdKernel u ∂volume := by
        conv_lhs => rw [← hpre]
        exact (Measure.measurePreserving_sub_left volume x).setIntegral_preimage_emb
          (Homeomorph.subLeft x).measurableEmbedding stdKernel ((fun t => x - t) '' ER)
      rw [hchg]
      have himg_meas : MeasurableSet ((fun t : E4 => x - t) '' ER) := by
        have heq : (fun t : E4 => x - t) '' ER = (fun u : E4 => x - u) ⁻¹' ER := by
          ext u; constructor
          · rintro ⟨t, ht, rfl⟩; simpa using ht
          · intro hu; exact ⟨x - u, hu, by simp⟩
        rw [heq]; exact hER_meas.preimage (continuous_const.sub continuous_id).measurable
      refine hkern_dist6 (dA / M) (by positivity) _ himg_meas fun u hu => ?_
      obtain ⟨t, ht, rfl⟩ := hu
      have htR : ‖A t‖ < R := by simpa [ER, Metric.mem_ball, dist_zero_right] using ht
      have htri : ‖A x‖ ≤ ‖A (x - t)‖ + ‖A t‖ := by
        rw [map_sub]; have := norm_add_le (A x - A t) (A t); simpa using this
      have hAx : dA ≤ ‖A (x - t)‖ := by linarith
      have hleM := hA_le (x - t)
      exact (div_le_iff₀ hM_pos).mpr (by linarith)
    -- Bound on F_in: ≤ Y.ballCount 0 R
    have hB_in : ∑ x ∈ F_in, (X.mult x : ℝ) * ∫ t in ER, stdKernel (x - t) ∂volume ≤
        (Y.ballCount 0 R : ℝ) := by
      rw [hYbc_eq]
      exact Finset.sum_le_sum fun x _ => by
        have := hint_le1 x; nlinarith [Nat.cast_nonneg (α := ℝ) (X.mult x)]
    -- Bound on F_col: ≤ (Ccol / R) * vol(B_R)
    have hB_col : ∑ x ∈ F_col, (X.mult x : ℝ) * ∫ t in ER, stdKernel (x - t) ∂volume ≤
        Ccol / R * volume.real (Metric.ball (0 : E4) R) := by
      calc ∑ x ∈ F_col, (X.mult x : ℝ) * ∫ t in ER, stdKernel (x - t) ∂volume
          ≤ ∑ x ∈ F_col, (X.mult x : ℝ) :=
            Finset.sum_le_sum fun x _ => by
              have := hint_le1 x; nlinarith [Nat.cast_nonneg (α := ℝ) (X.mult x)]
        _ ≤ Ccol / R * volume.real (Metric.ball (0 : E4) R) :=
            hcollar_bd R (R + M * L) (by nlinarith) (by nlinarith) le_rfl
    -- Bound on F_mid: ≤ (ε / 4) * vol(B_R)
    have hB_mid : ∑ x ∈ F_mid, (X.mult x : ℝ) * ∫ t in ER, stdKernel (x - t) ∂volume ≤
        (ε / 4) * volume.real (Metric.ball (0 : E4) R) := by
      have h1 : ∑ x ∈ F_mid, (X.mult x : ℝ) * ∫ t in ER, stdKernel (x - t) ∂volume ≤
          (∑ x ∈ F_mid, (X.mult x : ℝ)) * (K12 * I6 / (1 + L) ^ 6) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hd := hdist_ER x (M * L) (by positivity) (Finset.mem_filter.mp hx).2.1
        have hML : M * L / M = L := by field_simp [hM_pos.ne']
        rwa [hML] at hd
      have hcnt : ∑ x ∈ F_mid, (X.mult x : ℝ) ≤ (C₀ : ℝ) * ((8 * M + 7) * R) ^ 4 := by
        have hbc : ∑ x ∈ F_mid, (X.mult x : ℝ) ≤ (X.ballCount 0 (M * (2 * R) + 1) : ℝ) := by
          unfold CountingMeasure.ballCount
          simp only [norm_zero, zero_add, dist_zero_right, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun x hx => ?_
          have hxlt : ‖x‖ < M * (2 * R) + 1 := ((X.finite_support _).mem_toFinset.mp hx).1
          rw [if_pos hxlt]; split_ifs
          · exact le_rfl
          · exact Nat.cast_nonneg _
        have hpoly := ballCount_le_poly hC₀ (by positivity : 0 ≤ M * (2 * R) + 1)
        have hR3 : 3 ≤ R := by dsimp only [W] at hR_ge2W; nlinarith
        have hlin : 4 * (M * (2 * R) + 1) + 7 ≤ (8 * M + 7) * R := by nlinarith
        exact hbc.trans (hpoly.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hlin 4) (Nat.cast_nonneg _)))
      have h2 := mul_le_mul_of_nonneg_right hcnt (by positivity : 0 ≤ K12 * I6 / (1 + L) ^ 6)
      have heq : (C₀ : ℝ) * ((8 * M + 7) * R) ^ 4 * (K12 * I6 / (1 + L) ^ 6) =
          (((C₀ : ℝ) * (8 * M + 7) ^ 4 / (Real.pi ^ 2 / 2)) * (K12 * I6 / (1 + L) ^ 6)) *
            volume.real (Metric.ball (0 : E4) R) := by
        rw [volume_real_ball_E4 0 hR_pos.le, mul_pow]
        field_simp [Real.pi_ne_zero]
      rw [heq] at h2
      calc ∑ x ∈ F_mid, (X.mult x : ℝ) * ∫ t in ER, stdKernel (x - t) ∂volume
          ≤ _ := h1.trans h2
        _ ≤ (ε / 4) * volume.real (Metric.ball (0 : E4) R) :=
            mul_le_mul_of_nonneg_right hL_mid.le hvolR_pos.le
    -- Bound on each dyadic shell F_dyad k: ≤ (Cfar / 2 / R^2) * (1/4)^k * vol(B_R)!
    have hB_dyad : ∀ k : ℕ,
        ∑ x ∈ F_dyad k, (X.mult x : ℝ) * ∫ t in ER, stdKernel (x - t) ∂volume ≤
          (Cfar / (2 * R ^ 2)) * ((1 / 4 : ℝ) ^ k) * volume.real (Metric.ball (0 : E4) R) := by
      intro k
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have h2k_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have h1 : ∑ x ∈ F_dyad k, (X.mult x : ℝ) * ∫ t in ER, stdKernel (x - t) ∂volume ≤
          (∑ x ∈ F_dyad k, (X.mult x : ℝ)) * (K12 * I6 * M ^ 6 / ((2 : ℝ) ^ k * R) ^ 6) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hge : R + (2 : ℝ) ^ k * R ≤ ‖A x‖ := by
          have := (Finset.mem_filter.mp hx).2.1
          nlinarith
        have hd := hdist_ER x ((2 : ℝ) ^ k * R) (by positivity) hge
        have hden : ((2 : ℝ) ^ k * R / M) ^ 6 ≤ (1 + (2 : ℝ) ^ k * R / M) ^ 6 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 6
        calc ∫ t in ER, stdKernel (x - t) ∂volume
            ≤ K12 * I6 / (1 + (2 : ℝ) ^ k * R / M) ^ 6 := hd
          _ ≤ K12 * I6 / ((2 : ℝ) ^ k * R / M) ^ 6 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden
          _ = K12 * I6 * M ^ 6 / ((2 : ℝ) ^ k * R) ^ 6 := by
              rw [div_pow]; field_simp [hM_pos.ne']
      have hcnt : ∑ x ∈ F_dyad k, (X.mult x : ℝ) ≤ (C₀ : ℝ) * ((16 * M + 7) * ((2 : ℝ) ^ k * R)) ^ 4 := by
        have hbc : ∑ x ∈ F_dyad k, (X.mult x : ℝ) ≤
            (X.ballCount 0 (M * ((2 : ℝ) ^ (k + 1) * (2 * R)) + 1) : ℝ) := by
          unfold CountingMeasure.ballCount
          simp only [norm_zero, zero_add, dist_zero_right, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun x hx => ?_
          have hxlt : ‖x‖ < M * ((2 : ℝ) ^ (k + 1) * (2 * R)) + 1 := ((X.finite_support _).mem_toFinset.mp hx).1
          rw [if_pos hxlt]; split_ifs
          · exact le_rfl
          · exact Nat.cast_nonneg _
        have hpoly := ballCount_le_poly hC₀ (by positivity : 0 ≤ M * ((2 : ℝ) ^ (k + 1) * (2 * R)) + 1)
        have hR3 : 3 ≤ (2 : ℝ) ^ k * R := by dsimp only [W] at hR_ge2W; nlinarith
        have hpow_succ : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ]; ring
        have hlin : 4 * (M * ((2 : ℝ) ^ (k + 1) * (2 * R)) + 1) + 7 ≤
            (16 * M + 7) * ((2 : ℝ) ^ k * R) := by rw [hpow_succ]; nlinarith
        exact hbc.trans (hpoly.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hlin 4) (Nat.cast_nonneg _)))
      have h2 := mul_le_mul_of_nonneg_right hcnt (by positivity : 0 ≤ K12 * I6 * M ^ 6 / ((2 : ℝ) ^ k * R) ^ 6)
      have hle_R : (C₀ : ℝ) * ((16 * M + 7) * ((2 : ℝ) ^ k * R)) ^ 4 *
            (K12 * I6 * M ^ 6 / ((2 : ℝ) ^ k * R) ^ 6) ≤
          (Cfar / (2 * R ^ 2)) * ((1 / 4 : ℝ) ^ k) * volume.real (Metric.ball (0 : E4) R) := by
        rw [volume_real_ball_E4 0 hR_pos.le, mul_pow, mul_pow, mul_pow]
        have h14 : (1 / 4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 4 / ((2 : ℝ) ^ k) ^ 6 := by
          have h4k : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [one_div, inv_pow, h4k]
          have h2k_ne : (2 : ℝ) ^ k ≠ 0 := h2k_pos.ne'
          field_simp [h2k_ne]
        have heq_lhs : (C₀ : ℝ) * ((16 * M + 7) ^ 4 * (((2 : ℝ) ^ k) ^ 4 * R ^ 4)) *
              (K12 * I6 * M ^ 6 / (((2 : ℝ) ^ k) ^ 6 * R ^ 6)) =
            (Cfar / (2 * R ^ 2)) * ((1 / 4 : ℝ) ^ k) * (Real.pi ^ 2 / 2) := by
          dsimp only [Cfar]; rw [h14]
          field_simp [Real.pi_ne_zero, hR_pos.ne', h2k_pos.ne']
        rw [heq_lhs]
        have hR4 : 1 ≤ R ^ 4 := one_le_pow₀ hR_ge1
        have hnn_f : 0 ≤ (Cfar / (2 * R ^ 2)) * ((1 / 4 : ℝ) ^ k) * (Real.pi ^ 2 / 2) := by positivity
        calc (Cfar / (2 * R ^ 2)) * ((1 / 4 : ℝ) ^ k) * (Real.pi ^ 2 / 2)
            = (Cfar / (2 * R ^ 2)) * ((1 / 4 : ℝ) ^ k) * (Real.pi ^ 2 / 2) * 1 := (mul_one _).symm
          _ ≤ (Cfar / (2 * R ^ 2)) * ((1 / 4 : ℝ) ^ k) * (Real.pi ^ 2 / 2) * R ^ 4 :=
              mul_le_mul_of_nonneg_left hR4 hnn_f
          _ = (Cfar / (2 * R ^ 2)) * ((1 / 4 : ℝ) ^ k) * (Real.pi ^ 2 / 2 * R ^ 4) := by ring
      exact h1.trans (h2.trans hle_R)
    -- Every finite partial sum of hsum_all is covered by F_in ∪ F_col ∪ F_mid ∪ ⋃_{k < K} F_dyad k!
    have htsum_le : (∑' x : E4, (X.mult x : ℝ) * ∫ t in ER, stdKernel (x - t) ∂volume) ≤
        (Y.ballCount 0 R : ℝ) + Ccol / R * volume.real (Metric.ball (0 : E4) R) +
        (ε / 4) * volume.real (Metric.ball (0 : E4) R) +
        (Cfar / R ^ 2) * volume.real (Metric.ball (0 : E4) R) := by
      refine le_of_tendsto hsum_all.hasSum (Eventually.of_forall fun G => ?_)
      -- Pick K large enough that ∀ x ∈ G, ‖A x‖ < 2^K * (2 R)
      have hK_ex : ∃ K : ℕ, ∀ x ∈ G, ‖A x‖ < (2 : ℝ) ^ K * (2 * R) := by
        by_cases hG : G.Nonempty
        · obtain ⟨x₀, _, hx₀⟩ := G.exists_max_image (fun x => ‖A x‖) hG
          obtain ⟨K, hK⟩ := exists_nat_gt (‖A x₀‖ / (2 * R))
          refine ⟨K, fun x hx => ?_⟩
          have h1 : ‖A x‖ ≤ ‖A x₀‖ := hx₀ x hx
          have h2 : ‖A x₀‖ < (K : ℝ) * (2 * R) := (div_lt_iff₀ (by positivity)).mp hK
          have h3 : (K : ℝ) ≤ (2 : ℝ) ^ K := by
            have := Nat.lt_two_pow_self (n := K)
            exact_mod_cast this.le
          have h4 : (K : ℝ) * (2 * R) ≤ (2 : ℝ) ^ K * (2 * R) :=
            mul_le_mul_of_nonneg_right h3 (by positivity)
          linarith only [h1, h2, h4]
        · rw [Finset.not_nonempty_iff_eq_empty] at hG
          exact ⟨0, fun x hx => (Finset.notMem_empty x (hG ▸ hx)).elim⟩
      obtain ⟨K, hK⟩ := hK_ex
      let U_all : Finset E4 := F_in ∪ F_col ∪ F_mid ∪ (Finset.range K).biUnion F_dyad
      have hGsub : G.filter (fun x => X.mult x ≠ 0) ⊆ U_all := by
        intro x hx
        have ⟨hxG, hxne⟩ := Finset.mem_filter.mp hx
        have hx_ltK := hK x hxG
        have hxW_of : ∀ B : ℝ, ‖A x‖ < B → x ∈ X.window (M * B + 1) := fun B hB => by
          refine (X.finite_support _).mem_toFinset.mpr ⟨?_, hxne⟩
          have h1 : ‖x‖ = ‖A.symm (A x)‖ := by rw [A.symm_apply_apply]
          have h2 : ‖A.symm (A x)‖ ≤ M * ‖A x‖ := hAs_le (A x)
          have h3 : M * ‖A x‖ < M * B := mul_lt_mul_of_pos_left hB hM_pos
          linarith only [h1, h2, h3]
        by_cases h1 : ‖A x‖ < R
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hxW_of R h1, h1⟩)))
        · push Not at h1
          by_cases h2 : ‖A x‖ < R + M * L
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hxW_of (R + M * L) h2, h1, h2⟩)))
          · push Not at h2
            by_cases h3 : ‖A x‖ < 2 * R
            · exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨hxW_of (2 * R) h3, h2, h3⟩))
            · push Not at h3
              have hexk : ∃ k : ℕ, ‖A x‖ < (2 : ℝ) ^ (k + 1) * (2 * R) := ⟨K, by
                have h2le : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ (K + 1) := by
                  rw [pow_succ]; linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) K]
                have hmul := mul_le_mul_of_nonneg_right h2le (by linarith only [hR_pos] : 0 ≤ 2 * R)
                linarith only [hx_ltK, hmul]⟩
              let k := Nat.find hexk
              have hk_lt : ‖A x‖ < (2 : ℝ) ^ (k + 1) * (2 * R) := Nat.find_spec hexk
              have hk_ge : (2 : ℝ) ^ k * (2 * R) ≤ ‖A x‖ := by
                rcases hk_def : Nat.find hexk with _ | k'
                · simpa [k, hk_def] using h3
                · have hmin := not_lt.mp (Nat.find_min hexk (by rw [hk_def]; exact Nat.lt_succ_self k'))
                  simpa [k, hk_def] using hmin
              have hk_ltK : k < K := by
                by_contra hgeK; push Not at hgeK
                have h2le : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hgeK
                have hmul := mul_le_mul_of_nonneg_right h2le (by linarith only [hR_pos] : 0 ≤ 2 * R)
                linarith only [hx_ltK, hk_ge, hmul]
              exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_ltK,
                Finset.mem_filter.mpr ⟨hxW_of _ hk_lt, hk_ge, hk_lt⟩⟩)
      have hG_eq : ∑ x ∈ G, (X.mult x : ℝ) * ∫ t in ER, stdKernel (x - t) ∂volume =
          ∑ x ∈ G.filter (fun x => X.mult x ≠ 0), (X.mult x : ℝ) * ∫ t in ER, stdKernel (x - t) ∂volume := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun x _ => by by_cases h : X.mult x = 0 <;> simp [h]
      rw [hG_eq]
      let term : E4 → ℝ := fun x => (X.mult x : ℝ) * ∫ t in ER, stdKernel (x - t) ∂volume
      have hnn : ∀ x : E4, 0 ≤ term x :=
        fun _ => mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun _ => stdKernel_nonneg _)
      have hunion_le : ∀ s₁ s₂ : Finset E4, ∑ x ∈ s₁ ∪ s₂, term x ≤ (∑ x ∈ s₁, term x) + ∑ x ∈ s₂, term x := by
        intro s₁ s₂
        have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := term)
        have h0 : 0 ≤ ∑ x ∈ s₁ ∩ s₂, term x := Finset.sum_nonneg fun x _ => hnn x
        linarith
      have hbi_le : ∀ (s : Finset ℕ), ∑ x ∈ s.biUnion F_dyad, term x ≤ ∑ k ∈ s, ∑ x ∈ F_dyad k, term x := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert ha]
          exact (hunion_le _ _).trans (add_le_add le_rfl ih)
      have hsub_le : ∑ x ∈ G.filter (fun x => X.mult x ≠ 0), term x ≤ ∑ x ∈ U_all, term x :=
        Finset.sum_le_sum_of_subset_of_nonneg hGsub fun x _ _ => hnn x
      have hu1 := hunion_le (F_in ∪ F_col ∪ F_mid) ((Finset.range K).biUnion F_dyad)
      have hu2 := hunion_le (F_in ∪ F_col) F_mid
      have hu3 := hunion_le F_in F_col
      have hbi := hbi_le (Finset.range K)
      have hgeom_sum : ∑ k ∈ Finset.range K,
            (Cfar / (2 * R ^ 2)) * ((1 / 4 : ℝ) ^ k) * volume.real (Metric.ball (0 : E4) R) ≤
          (Cfar / R ^ 2) * volume.real (Metric.ball (0 : E4) R) := by
        have hpull : ∑ k ∈ Finset.range K,
              (Cfar / (2 * R ^ 2)) * ((1 / 4 : ℝ) ^ k) * volume.real (Metric.ball (0 : E4) R) =
            ((Cfar / (2 * R ^ 2)) * volume.real (Metric.ball (0 : E4) R)) *
              ∑ k ∈ Finset.range K, (1 / 4 : ℝ) ^ k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [hpull]
        have hgs : ∑ k ∈ Finset.range K, (1 / 4 : ℝ) ^ k ≤ 2 := by
          rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
          have hnn4 : 0 ≤ (1 / 4 : ℝ) ^ K := by positivity
          have heq : ((1 / 4 : ℝ) ^ K - 1) / (1 / 4 - 1) = (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ K) := by ring
          rw [heq]; linarith only [hnn4]
        have hfac : 0 ≤ (Cfar / (2 * R ^ 2)) * volume.real (Metric.ball (0 : E4) R) := by positivity
        calc _ ≤ ((Cfar / (2 * R ^ 2)) * volume.real (Metric.ball (0 : E4) R)) * 2 :=
              mul_le_mul_of_nonneg_left hgs hfac
          _ = (Cfar / R ^ 2) * volume.real (Metric.ball (0 : E4) R) := by ring
      have hdyad_tot : ∑ k ∈ Finset.range K, ∑ x ∈ F_dyad k, term x ≤
          (Cfar / R ^ 2) * volume.real (Metric.ball (0 : E4) R) :=
        (Finset.sum_le_sum fun k _ => hB_dyad k).trans hgeom_sum
      calc ∑ x ∈ G.filter (fun x => X.mult x ≠ 0), term x
          ≤ ∑ x ∈ F_in ∪ F_col ∪ F_mid ∪ (Finset.range K).biUnion F_dyad, term x := hsub_le
        _ ≤ (∑ x ∈ F_in ∪ F_col ∪ F_mid, term x) + ∑ x ∈ (Finset.range K).biUnion F_dyad, term x := hu1
        _ ≤ ((∑ x ∈ F_in ∪ F_col, term x) + ∑ x ∈ F_mid, term x) +
              ∑ k ∈ Finset.range K, ∑ x ∈ F_dyad k, term x := add_le_add hu2 hbi
        _ ≤ (((∑ x ∈ F_in, term x) + ∑ x ∈ F_col, term x) + ∑ x ∈ F_mid, term x) +
              ∑ k ∈ Finset.range K, ∑ x ∈ F_dyad k, term x := add_le_add (add_le_add hu3 le_rfl) le_rfl
        _ ≤ (Y.ballCount 0 R : ℝ) + Ccol / R * volume.real (Metric.ball (0 : E4) R) +
              (ε / 4) * volume.real (Metric.ball (0 : E4) R) +
              (Cfar / R ^ 2) * volume.real (Metric.ball (0 : E4) R) :=
            add_le_add (add_le_add (add_le_add hB_in hB_col) hB_mid) hdyad_tot
    rw [← hton] at htsum_le
    have hdiv := div_le_div_of_nonneg_right htsum_le hvolR_pos.le
    have hcol_lt : Ccol / R < ε / 4 := by
      rw [div_lt_iff₀ hR_pos]
      have := (div_lt_iff₀ hε).mp (by linarith only [hR_col] : 4 * Ccol / ε < R)
      linarith only [this]
    have hfar_lt : Cfar / R ^ 2 < ε / 4 := by
      have h1 : Cfar / R ^ 2 ≤ Cfar / R :=
        div_le_div_of_nonneg_left hCfar_nn hR_pos (by nlinarith only [hR_ge1])
      have h2 : Cfar / R < ε / 4 := by
        rw [div_lt_iff₀ hR_pos]
        have := (div_lt_iff₀ hε).mp (by linarith only [hR_far] : 4 * Cfar / ε < R)
        linarith only [this]
      linarith only [h1, h2]
    have hrhs_simp : ((Y.ballCount 0 R : ℝ) + Ccol / R * volume.real (Metric.ball (0 : E4) R) +
          (ε / 4) * volume.real (Metric.ball (0 : E4) R) +
          (Cfar / R ^ 2) * volume.real (Metric.ball (0 : E4) R)) / volume.real (Metric.ball (0 : E4) R) =
        (Y.ballCount 0 R : ℝ) / volume.real (Metric.ball (0 : E4) R) + Ccol / R + ε / 4 + Cfar / R ^ 2 := by
      rw [add_div, add_div, add_div,
        mul_div_cancel_right₀ _ hvolR_pos.ne',
        mul_div_cancel_right₀ _ hvolR_pos.ne',
        mul_div_cancel_right₀ _ hvolR_pos.ne']
    have hlhs_simp : (1 / 2 : ℝ) * volume.real (Metric.ball (0 : E4) R) / volume.real (Metric.ball (0 : E4) R) = 1 / 2 :=
      mul_div_cancel_right₀ _ hvolR_pos.ne'
    rw [hrhs_simp, hlhs_simp] at hdiv
    linarith only [hdiv, hcol_lt, hfar_lt, hε]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith only [hlb_Y], by linarith only [hub_Y]⟩

end FirstShell.UnitGapBasics
