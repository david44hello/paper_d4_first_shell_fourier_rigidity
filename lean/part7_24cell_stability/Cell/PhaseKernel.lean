-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Cell.Statements
public import Cell.Fourier
public import Cell.Geometry

@[expose] public section

/-!
# The dyadic kernel and the phase identity

`Cell.exists_phaseKernel` constructs the kernel of Part I from a normalized
autocorrelation. Each dilation contributes six powers of decay from its
coefficient and four more from the change of variables. Keeping one scale
gives the required lower bound.

For a Fourier pair, the integrals of the nonnegative terms on the physical
side sum to a finite value by duality on the reciprocal side. The same
argument with a cosine deficit gives (4) for each shift before summing over
the unit vectors.
-/

namespace Cell
open MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace FourierTransform ENNReal Topology Real
noncomputable section

open scoped ComplexConjugate

/-- A normalized nonnegative Schwartz function with a nonnegative transform.
We use norms to read both of these functions as real-valued functions. -/
structure PhaseBump where
  test : SchwartzMap X ℂ
  nonneg : ∀ x, test x = (‖test x‖ : ℂ)
  fourier_nonneg : ∀ z, 𝓕 test z = (‖𝓕 test z‖ : ℂ)
  normalized : test 0 = 1
  support : ∀ x, 1 / 8 < ‖x‖ → test x = 0

namespace PhaseBump

/-! ## Autocorrelation of a small smooth bump -/

/-- The autocorrelation seed has outer radius `1/16`. -/
def cutoff : ContDiffBump (0 : X) :=
  ⟨1 / 32, 1 / 16, by norm_num, by norm_num⟩

/-- Complex Schwartz realization of the cutoff. -/
def seed : SchwartzMap X ℂ :=
  (cutoff.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp cutoff.contDiff)

/-- Squared L² norm of the seed. -/
def energy : ℝ := ∫ x, cutoff x ^ 2

private theorem energy_pos : 0 < energy := by
  have h0 := cutoff.one_of_mem_closedBall (mem_closedBall_self cutoff.rIn_pos.le)
  exact (cutoff.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (by simpa only [sq, Pi.mul_def] using cutoff.hasCompactSupport.mul_right (f' := ⇑cutoff))
    (fun _ => sq_nonneg _) (x := 0) (by simp [h0])

/-- The normalized squared Fourier modulus as a Schwartz function. -/
def spectrum : SchwartzMap X ℂ :=
  (energy⁻¹ : ℂ) • SchwartzMap.smulLeftCLM ℂ (𝓕 seed : SchwartzMap X ℂ)
    (SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap (𝓕 seed))

private theorem spectrum_apply (z : X) :
    spectrum z = (energy⁻¹ : ℂ) * (‖𝓕 seed z‖ ^ 2 : ℝ) := by
  simp only [spectrum, smul_apply, smul_eq_mul,
    SchwartzMap.smulLeftCLM_apply_apply (𝓕 seed).hasTemperateGrowth]
  change _ * (𝓕 seed z * conj (𝓕 seed z)) = _
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Plancherel identifies the inverse transform with the autocorrelation. -/
private theorem autocorrelation (x : X) :
    𝓕⁻ spectrum x = ((energy⁻¹ * ∫ y, cutoff y * cutoff (y - x) : ℝ) : ℂ) := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq, Complex.ofReal_mul,
    ← integral_complex_ofReal]
  have hp := SchwartzMap.integral_inner_fourier_fourier (shiftTest seed x) seed
  calc
    _ = (energy⁻¹ : ℂ) * ∫ z, inner ℂ (𝓕 (shiftTest seed x) z) (𝓕 seed z) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      have he : (Real.fourierChar ⟪z, x⟫ : ℂ) = phase (-x) z := by
        rw [phase, inner_neg_left, neg_neg, real_inner_comm]
      change (Real.fourierChar ⟪z, x⟫ : ℂ) * spectrum z =
        _ * inner ℂ (𝓕 (shiftTest seed x) z) (𝓕 seed z)
      rw [he, phase_neg, spectrum_apply, fourier_shiftTest, RCLike.inner_apply, map_mul,
        ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      ring
    _ = _ := by
      rw [hp, Complex.ofReal_inv]
      congr 1
      apply integral_congr_ae
      filter_upwards with y
      rw [RCLike.inner_apply, shiftTest_apply, Complex.ofReal_mul]
      change _ * conj (cutoff (y - x) : ℂ) = _
      rw [Complex.conj_ofReal]
      rfl

/-- The normalized autocorrelation of a smooth bump of radius `1/16`. -/
def ofAutocorrelation : PhaseBump where
  test := 𝓕⁻ spectrum
  nonneg x := by
    rw [autocorrelation, Complex.norm_real, Real.norm_of_nonneg]
    exact mul_nonneg (inv_nonneg.mpr energy_pos.le)
      (integral_nonneg fun _ => mul_nonneg cutoff.nonneg cutoff.nonneg)
  fourier_nonneg z := by
    rw [FourierTransform.fourier_fourierInv_eq, spectrum_apply, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg]
    exact mul_nonneg (inv_nonneg.mpr energy_pos.le) (sq_nonneg _)
  normalized := by
    rw [autocorrelation]
    simp only [sub_zero, ← sq]
    rw [show (∫ y, cutoff y ^ 2) = energy from rfl, inv_mul_cancel₀ energy_pos.ne',
      Complex.ofReal_one]
  support x hx := by
    have hz (y : X) : cutoff y * cutoff (y - x) = 0 := by
      by_cases hy : 1 / 16 ≤ ‖y‖
      · rw [cutoff.zero_of_le_dist (by rw [dist_zero_right]; exact hy), zero_mul]
      have h : ‖x‖ ≤ ‖y‖ + ‖y - x‖ := by
        rw [norm_sub_rev y x]
        simpa using norm_add_le y (x - y)
      rw [cutoff.zero_of_le_dist (x := y - x) (by rw [dist_zero_right]; change 1 / 16 ≤ _; linarith),
        mul_zero]
    simp [autocorrelation, hz]

variable (b : PhaseBump)

/-! ## Positivity on the unit ball and quadratic loss -/

private theorem fourier_cos (f : SchwartzMap X ℂ) (hf : ∀ y, f y = (‖f y‖ : ℂ)) (x : X) :
    (𝓕 f x).re = ∫ y, Real.cos (2 * π * ⟪y, x⟫) * ‖f y‖ := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq]
  have hi := (Real.fourierIntegral_convergent_iff (μ := volume) x).mpr f.integrable
  refine (integral_re hi).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with y
  change (phase y x * f y).re = _
  rw [Complex.mul_re, phase, Real.fourierChar_apply, Complex.exp_ofReal_mul_I_re,
    mul_neg, Real.cos_neg]
  have hr := congrArg Complex.re (hf y)
  have him := congrArg Complex.im (hf y)
  rw [hr, him, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

theorem fourier_pos (z : X) (hz : z ∈ closedBall 0 1) : 0 < ‖𝓕 b.test z‖ := by
  refine lt_of_lt_of_le ?_ (Complex.re_le_norm _)
  rw [fourier_cos b.test b.nonneg]
  have hc : Continuous (fun y => Real.cos (2 * π * ⟪y, z⟫) * ‖b.test y‖) :=
    (by fun_prop : Continuous (fun y => Real.cos (2 * π * ⟪y, z⟫))).mul b.test.continuous.norm
  have hs : HasCompactSupport (fun y => ‖b.test y‖) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : X) (1 / 8))
    intro y hy
    rw [mem_closedBall, dist_zero_right]
    exact le_of_not_gt fun h => hy (by simp [b.support y h])
  apply hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (hs.mul_left (f := fun y => Real.cos (2 * π * ⟪y, z⟫))) _ (x := 0)
  · simp [b.normalized]
  · intro y
    change 0 ≤ Real.cos _ * ‖b.test y‖
    by_cases hy : 1 / 8 < ‖y‖
    · simp [b.support y hy]
    rw [mem_closedBall, dist_zero_right] at hz
    have hi : |⟪y, z⟫| ≤ 1 / 8 :=
      (abs_real_inner_le_norm y z).trans
        (by nlinarith [norm_nonneg y])
    have ha := abs_le.mp hi
    have hp := Real.pi_pos
    exact mul_nonneg (Real.cos_pos_of_mem_Ioo
      ⟨by nlinarith [ha.1], by nlinarith [ha.2]⟩).le (norm_nonneg _)

private theorem inversion (x : X) :
    ‖b.test x‖ = ∫ z, Real.cos (2 * π * ⟪z, x⟫) * ‖𝓕 b.test z‖ := by
  have he := fourier_cos (𝓕 b.test) b.fourier_nonneg (-x)
  simp only [inner_neg_right, mul_neg, Real.cos_neg] at he
  rw [← he, SchwartzMap.fourier_coe, ← Real.fourierInv_eq_fourier_neg,
    ← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]
  exact (congrArg Complex.re (b.nonneg x)).symm

theorem even : Function.Even b.test := by
  intro x
  have he : ‖b.test (-x)‖ = ‖b.test x‖ := by
    rw [b.inversion, b.inversion x]
    simp only [inner_neg_right, mul_neg, Real.cos_neg]
  exact (b.nonneg _).trans ((congrArg Complex.ofReal he).trans (b.nonneg _).symm)

private theorem mass : (∫ z, ‖𝓕 b.test z‖) = 1 := by
  simpa [b.normalized] using (b.inversion 0).symm

private theorem cos_integrable (x : X) :
    Integrable (fun z => Real.cos (2 * π * ⟪z, x⟫) * ‖𝓕 b.test z‖) := by
  refine (𝓕 b.test).integrable.norm.bdd_mul (c := 1) (by fun_prop) ?_
  exact Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _

theorem le_one (x : X) : ‖b.test x‖ ≤ 1 := by
  rw [b.inversion, ← b.mass]
  exact integral_mono (b.cos_integrable x) (𝓕 b.test).integrable.norm
    fun z => mul_le_of_le_one_left (norm_nonneg _) (Real.cos_le_one _)

theorem quadratic :
    ∃ A : ℝ, 0 < A ∧ ∀ x, 1 - ‖b.test x‖ ≤ A * ‖x‖ ^ 2 := by
  let M := ∫ z, ‖z‖ ^ 2 * ‖𝓕 b.test z‖
  have hM : 0 ≤ M := integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (norm_nonneg _)
  refine ⟨1 + M * (2 * π ^ 2), by positivity, fun x => ?_⟩
  calc
    _ ≤ M * (2 * π ^ 2 * ‖x‖ ^ 2) := by
      rw [b.inversion, ← b.mass, ← integral_sub (𝓕 b.test).integrable.norm (b.cos_integrable x)]
      unfold M
      rw [← integral_mul_const]
      refine integral_mono ((𝓕 b.test).integrable.norm.sub (b.cos_integrable x))
        (((𝓕 b.test).integrable_pow_mul volume 2).mul_const _) fun z => ?_
      have hi := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm z x) 2
      rw [sq_abs] at hi
      have hc : 1 - Real.cos (2 * π * ⟪z, x⟫) ≤ ‖z‖^2 * (2 * π^2 * ‖x‖^2) := by
        nlinarith only [Real.one_sub_sq_div_two_le_cos (x := 2 * π * ⟪z, x⟫),
          mul_le_mul_of_nonneg_left hi (sq_nonneg π)]
      dsimp
      linarith only [mul_le_mul_of_nonneg_right hc (norm_nonneg (𝓕 b.test z))]
    _ ≤ _ := by linarith only [sq_nonneg ‖x‖]

/-! ## The dyadic series -/

/-- The geometric coefficients have sum one. -/
def coefficient (j : ℕ) : ℝ := 63 / 64 * (1 / 64) ^ j

theorem coefficient_pos (j : ℕ) : 0 < coefficient j := by
  unfold coefficient
  positivity

theorem coefficient_sum : HasSum coefficient 1 := by
  have h := (hasSum_geometric_of_lt_one (r := (1 / 64 : ℝ))
    (by norm_num) (by norm_num)).mul_left (63 / 64)
  norm_num at h
  exact h

/-- Dilate the argument by the dyadic scale, without changing the height. -/
def dilate (j : ℕ) : SchwartzMap X ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearEquiv.smulOfNeZero ℝ X (2 ^ j) (by positivity)).toContinuousLinearEquiv b.test

theorem dilate_apply (j : ℕ) (x : X) : b.dilate j x = b.test ((2 : ℝ) ^ j • x) := rfl

theorem fourier_dilate (j : ℕ) (z : X) :
    𝓕 (b.dilate j) z = (((2 : ℝ) ^ j) ^ 4)⁻¹ • 𝓕 b.test (((2 : ℝ) ^ j)⁻¹ • z) := by
  let r : ℝ := 2 ^ j
  have hr : 0 < r := by unfold r; positivity
  rw [SchwartzMap.fourier_coe, Real.fourier_eq, SchwartzMap.fourier_coe, Real.fourier_eq]
  have hd : Module.finrank ℝ X = 4 := by simp [X]
  have hs := Measure.integral_comp_smul_of_nonneg volume
    (fun x : X => Real.fourierChar (-⟪x, r⁻¹ • z⟫) • b.test x) r (hR := hr.le)
  rw [hd] at hs
  refine Eq.trans ?_ hs
  apply integral_congr_ae
  filter_upwards with x
  rw [dilate_apply, real_inner_smul_left, real_inner_smul_right, mul_inv_cancel_left₀ hr.ne']

theorem dilate_even (j : ℕ) : Function.Even (b.dilate j) := by
  intro x
  rw [dilate_apply, smul_neg, b.even, dilate_apply]

theorem dilate_nonneg (j : ℕ) (x : X) : b.dilate j x = (‖b.dilate j x‖ : ℂ) :=
  b.nonneg _

theorem fourier_dilate_nonneg (j : ℕ) (z : X) :
    𝓕 (b.dilate j) z = (‖𝓕 (b.dilate j) z‖ : ℂ) := by
  rw [b.fourier_dilate, norm_smul, Real.norm_of_nonneg (by positivity), Complex.real_smul,
    Complex.ofReal_mul]
  exact congrArg (_ * ·) (b.fourier_nonneg _)

def term (j : ℕ) (x : X) : ℝ := coefficient j * ‖b.dilate j x‖

def dualTerm (j : ℕ) (z : X) : ℝ := coefficient j * ‖𝓕 (b.dilate j) z‖

/-- The dyadic kernel on the reciprocal side. -/
def kernel (x : X) : ℝ := ∑' j, b.term j x

/-- The Fourier weight on the physical side. -/
def weight (z : X) : ℝ := ∑' j, b.dualTerm j z

theorem term_nonneg (j : ℕ) (x : X) : 0 ≤ b.term j x :=
  mul_nonneg (coefficient_pos j).le (norm_nonneg _)

theorem term_le (j : ℕ) (x : X) : b.term j x ≤ coefficient j :=
  mul_le_of_le_one_right (coefficient_pos j).le (b.le_one _)

theorem term_zero (j : ℕ) {x : X} (hx : 1 / 8 < ‖x‖) : b.term j x = 0 := by
  have hs : 1 / 8 < ‖(2 : ℝ) ^ j • x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact hx.trans_le (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by norm_num)))
  rw [term, dilate_apply, b.support _ hs, norm_zero, mul_zero]

theorem hasSum_kernel (x : X) : HasSum (fun j => b.term j x) (b.kernel x) :=
  (Summable.of_nonneg_of_le (fun j => b.term_nonneg j x) (fun j => b.term_le j x)
    coefficient_sum.summable).hasSum

theorem continuous_kernel : Continuous b.kernel := by
  refine continuous_tsum (fun j => continuous_const.mul (b.dilate j).continuous.norm)
    coefficient_sum.summable ?_
  intro j x
  change ‖b.term j x‖ ≤ coefficient j
  rw [Real.norm_of_nonneg (b.term_nonneg j x)]
  exact b.term_le j x

theorem even_kernel : Function.Even b.kernel := by
  intro x
  exact tsum_congr fun j => by rw [term, term, b.dilate_even j]

theorem kernel_zero : b.kernel 0 = 1 := by
  simpa only [kernel, term, dilate_apply, smul_zero, b.normalized, norm_one, mul_one]
    using coefficient_sum.tsum_eq

theorem kernel_nonneg (x : X) : 0 ≤ b.kernel x := tsum_nonneg fun j => b.term_nonneg j x

theorem kernel_le_one (x : X) : b.kernel x ≤ 1 :=
  hasSum_le (fun j => b.term_le j x) (b.hasSum_kernel x) coefficient_sum

theorem support_kernel : tsupport b.kernel ⊆ closedBall 0 (1 / 8) := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  by_contra! h
  exact hx (by simp [kernel, b.term_zero _ h])

theorem compact_kernel : HasCompactSupport b.kernel :=
  (isCompact_closedBall (0 : X) (1 / 8)).of_isClosed_subset (isClosed_tsupport _) b.support_kernel

private theorem coefficient_second_moment :
    HasSum (fun j => coefficient j * ((2 : ℝ) ^ j) ^ 2) (21 / 20) := by
  have hg := (hasSum_geometric_of_lt_one (r := (1 / 16 : ℝ))
    (by norm_num) (by norm_num)).mul_left (63 / 64)
  norm_num at hg
  apply hg.congr_fun
  intro j
  rw [coefficient, mul_assoc, ← pow_mul, mul_comm j, pow_mul, ← mul_pow]
  norm_num

/-- Up to two derivatives cost at most the square of the dilation
factor, leaving a summable geometric majorant. -/
theorem contDiff_kernel : ContDiff ℝ 2 b.kernel := by
  let g : SchwartzMap X ℝ := SchwartzMap.postcompCLM Complex.reCLM b.test
  have he (j : ℕ) : b.term j = coefficient j • (fun x => g ((2 : ℝ) ^ j • x)) := by
    funext x
    rw [term, dilate_apply, Pi.smul_apply, smul_eq_mul]
    exact congrArg (coefficient j * ·) (congrArg Complex.re (b.nonneg _)).symm
  let v (k j : ℕ) := coefficient j * ((2 : ℝ) ^ j) ^ 2 * SchwartzMap.seminorm ℝ 0 k g
  have hc (j k : ℕ) : ContDiff ℝ k (fun x => g ((2 : ℝ) ^ j • x)) :=
    (g.smooth k).comp (show ContDiff ℝ k (fun x : X => (2 : ℝ) ^ j • x) by fun_prop)
  refine contDiff_tsum (N := 2) (f := b.term) (v := v) ?_ ?_ ?_
  · intro j
    rw [he]
    exact (hc j 2).const_smul (coefficient j)
  · intro k _
    exact coefficient_second_moment.summable.mul_right _
  · intro k j x hk
    have hk' : k ≤ 2 := ENat.natCast_le_natCast.mp hk
    rw [he, iteratedFDeriv_const_smul_apply (hc j k).contDiffAt,
      iteratedFDeriv_comp_const_smul _ (show ContDiff ℝ k g from g.smooth k)]
    dsimp only
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (coefficient_pos j).le,
      Real.norm_of_nonneg (by positivity), ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hk') (coefficient_pos j).le)
      (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ g k _) (norm_nonneg _)
      (mul_nonneg (coefficient_pos j).le (sq_nonneg _))

theorem quadratic_kernel :
    ∃ C : ℝ, 0 < C ∧ ∀ x, 1 - b.kernel x ≤ C * ‖x‖ ^ 2 := by
  obtain ⟨A, hA, h⟩ := b.quadratic
  have hs := coefficient_second_moment
  refine ⟨21 / 20 * A, by positivity, fun x => ?_⟩
  refine hasSum_le (fun j => ?_) (coefficient_sum.sub (b.hasSum_kernel x))
    ((hs.mul_right A).mul_right (‖x‖ ^ 2))
  have hu := h ((2 : ℝ) ^ j • x)
  rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow] at hu
  rw [term, dilate_apply]
  linarith only [mul_le_mul_of_nonneg_left hu (coefficient_pos j).le]

/-! ## The lower bound for the Fourier weight -/

theorem dualTerm_eq (j : ℕ) (z : X) :
    b.dualTerm j z =
      (63 / 64) * (((2 : ℝ) ^ j) ^ 10)⁻¹ * ‖𝓕 b.test (((2 : ℝ) ^ j)⁻¹ • z)‖ := by
  have h6 : (1 / 64 : ℝ) ^ j = (((2 : ℝ) ^ j) ^ 6)⁻¹ := by
    rw [one_div, inv_pow, ← pow_mul _ j 6, mul_comm j, pow_mul]
    norm_num
  rw [dualTerm, b.fourier_dilate, norm_smul, Real.norm_of_nonneg (by positivity),
    ← mul_assoc, coefficient, h6, mul_assoc (63 / 64 : ℝ), show 10 = 6 + 4 from rfl,
    pow_add, mul_inv]

theorem dualTerm_nonneg (j : ℕ) (z : X) : 0 ≤ b.dualTerm j z :=
  mul_nonneg (coefficient_pos j).le (norm_nonneg _)

private theorem dualTerm_bound (j : ℕ) (z : X) :
    ‖b.dualTerm j z‖ ≤ coefficient j * SchwartzMap.seminorm ℝ 0 0 (𝓕 b.test) := by
  rw [Real.norm_of_nonneg (b.dualTerm_nonneg j z), dualTerm, b.fourier_dilate,
    norm_smul, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (SchwartzMap.norm_le_seminorm ℝ _
    (((2 : ℝ) ^ j)⁻¹ • z)))
    (coefficient_pos j).le
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀
    (one_le_pow₀ (one_le_pow₀ (by norm_num))))

theorem hasSum_weight (z : X) : HasSum (fun j => b.dualTerm j z) (b.weight z) :=
  ((coefficient_sum.summable.mul_right (SchwartzMap.seminorm ℝ 0 0 (𝓕 b.test))).of_norm_bounded
    (fun j => b.dualTerm_bound j z)).hasSum

theorem continuous_weight : Continuous b.weight :=
  continuous_tsum (fun j => continuous_const.mul (𝓕 (b.dilate j)).continuous.norm)
    (coefficient_sum.summable.mul_right (SchwartzMap.seminorm ℝ 0 0 (𝓕 b.test)))
    b.dualTerm_bound

theorem weight_nonneg (z : X) : 0 ≤ b.weight z := tsum_nonneg fun j => b.dualTerm_nonneg j z

/-- Keep one term at a scale between `1 + ‖z‖` and twice this radius.
The extra four powers come from the change of variables in dimension four. -/
theorem weight_lower : ∃ c : ℝ, 0 < c ∧ ∀ z, c * phaseWeight z ≤ b.weight z := by
  obtain ⟨w, hw, hmin⟩ := (isCompact_closedBall (0 : X) 1).exists_isMinOn
    ⟨0, mem_closedBall_self zero_le_one⟩ (𝓕 b.test).continuous.norm.continuousOn
  have hp := b.fourier_pos w hw
  refine ⟨63 / 64 * ((2 : ℝ) ^ 10)⁻¹ * ‖𝓕 b.test w‖, by positivity, fun z => ?_⟩
  obtain ⟨i, hi, hi'⟩ := exists_nat_pow_near (x := 1 + ‖z‖) (y := 2)
    (by simp) (by norm_num)
  let j := i + 1
  have hj : (2 : ℝ) ^ j ≤ 2 * (1 + ‖z‖) := by
    rw [show j = i + 1 from rfl, pow_succ']
    exact mul_le_mul_of_nonneg_left hi (by norm_num)
  have hz : ((2 : ℝ) ^ j)⁻¹ • z ∈ closedBall 0 1 := by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ (by positivity), mul_one]
    exact (by linarith : ‖z‖ ≤ 1 + ‖z‖).trans hi'.le
  refine le_trans ?_ ((b.hasSum_weight z).summable.le_tsum j
    (fun k _ => b.dualTerm_nonneg k z))
  rw [dualTerm_eq, phaseWeight]
  calc
    _ = 63 / 64 * ((2 * (1 + ‖z‖)) ^ 10)⁻¹ * ‖𝓕 b.test w‖ := by
      rw [mul_pow, mul_inv]
      ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left
      (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hj 10)) (by norm_num))
      (hmin hz) (norm_nonneg _) (by positivity)

/-! ## Integration of the series -/

private theorem term_shift_integrable (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (p : X) (j : ℕ) : Integrable (fun x => b.term j (x - p)) μ := by
  have hc : Continuous (fun x => b.term j (x - p)) :=
    continuous_const.mul ((b.dilate j).continuous.comp (continuous_id.sub continuous_const)).norm
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall p (1 / 8))
  intro x hx
  rw [mem_closedBall, dist_eq_norm]
  exact le_of_not_gt fun h => hx (b.term_zero j h)

private theorem term_shift_summable (μ : Measure X) [IsFiniteMeasureOnCompacts μ] (p : X) :
    Summable (fun j => ∫ x, ‖b.term j (x - p)‖ ∂μ) := by
  let K := closedBall p (1 / 8)
  have hK : MeasurableSet K := measurableSet_closedBall
  refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun _ => norm_nonneg _)
    (fun j => ?_) (coefficient_sum.summable.mul_left (μ.real K))
  calc
    _ ≤ ∫ x, K.indicator (fun _ => coefficient j) x ∂μ := by
      refine integral_mono (b.term_shift_integrable μ p j).norm
        ((integrable_indicator_iff hK).mpr (integrableOn_const measure_closedBall_lt_top.ne)) ?_
      intro x
      change ‖b.term j (x - p)‖ ≤ _
      rw [Real.norm_of_nonneg (b.term_nonneg j _)]
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
        exact b.term_le j _
      · rw [indicator_of_notMem hx, b.term_zero j (by
          simpa [K, mem_closedBall, dist_eq_norm] using hx)]
    _ = _ := by rw [integral_indicator hK, setIntegral_const, smul_eq_mul]

theorem hasSum_shift_integral (μ : Measure X) [IsFiniteMeasureOnCompacts μ] (p : X) :
    HasSum (fun j => ∫ x, b.term j (x - p) ∂μ) (∫ x, b.kernel (x - p) ∂μ) :=
  hasSum_integral_of_summable_integral_norm (b.term_shift_integrable μ p)
    (b.term_shift_summable μ p)

theorem hasSum_integral (μ : Measure X) [IsFiniteMeasureOnCompacts μ] :
    HasSum (fun j => ∫ x, b.term j x ∂μ) (∫ x, b.kernel x ∂μ) := by
  simpa only [sub_zero] using b.hasSum_shift_integral μ 0

/-- The Fourier transform of the real kernel is the weight, with the
negative sign in the Fourier character. -/
theorem fourier_kernel (z : X) :
    𝓕 (fun x => (b.kernel x : ℂ)) z = (b.weight z : ℂ) := by
  let F (j : ℕ) (x : X) := phase x z * (b.term j x : ℂ)
  have hi (j : ℕ) : Integrable (F j) := by
    apply (Real.fourierIntegral_convergent_iff (f := fun x => (b.term j x : ℂ)) z).mpr
    have h : Integrable (fun x => (b.term j (x - 0) : ℂ)) (volume : Measure X) :=
      (b.term_shift_integrable volume 0 j).ofReal
    simp only [sub_zero] at h
    exact h
  have hs : Summable (fun j => ∫ x, ‖F j x‖) := by
    simpa only [F, norm_mul, norm_phase, one_mul, Complex.norm_real, sub_zero]
      using b.term_shift_summable volume 0
  rw [Real.fourier_eq]
  calc
    _ = ∫ x, ∑' j, F j x := by
      apply integral_congr_ae
      filter_upwards with x
      change phase x z * (b.kernel x : ℂ) = _
      rw [kernel, Complex.ofReal_tsum, ← tsum_mul_left]
    _ = ∑' j, ∫ x, F j x := (integral_tsum_of_summable_integral_norm hi hs).symm
    _ = _ := by
      rw [weight, Complex.ofReal_tsum]
      refine tsum_congr fun j => ?_
      rw [dualTerm, Complex.ofReal_mul, ← b.fourier_dilate_nonneg, SchwartzMap.fourier_coe,
        Real.fourier_eq, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      change phase x z * (b.term j x : ℂ) = _ * (phase x z * b.dilate j x)
      rw [term, Complex.ofReal_mul, ← b.dilate_nonneg]
      ring

/-! ## Fourier duality and the phase identity -/

variable {γ ν : Measure X}

/-- For nonnegative terms it suffices to establish the sum of the
integrals. This lets us use duality before integrating the full weight. -/
private theorem integral_nonnegative_series {F : ℕ → X → ℝ} {μ : Measure X} {s : ℝ}
    (hi : ∀ j, Integrable (F j) μ) (hn : ∀ j x, 0 ≤ F j x)
    (hs : HasSum (fun j => ∫ x, F j x ∂μ) s) :
    (∫ x, ∑' j, F j x ∂μ) = s := by
  have hnorm : Summable (fun j => ∫ x, ‖F j x‖ ∂μ) := by
    simpa only [Real.norm_of_nonneg (hn _ _)] using hs.summable
  exact (hasSum_integral_of_summable_integral_norm hi hnorm).unique hs

private theorem dualTerm_integrable (H : Pair γ ν) (j : ℕ) : Integrable (b.dualTerm j) γ :=
  (H.tbγ.integrable_schwartz (𝓕 (b.dilate j))).norm.const_mul _

private theorem dualTerm_integral (H : Pair γ ν) (j : ℕ) :
    (∫ z, b.dualTerm j z ∂γ) = rho * ∫ x, b.term j x ∂ν := by
  have he : (∫ z, ‖𝓕 (b.dilate j) z‖ ∂γ) = rho * ∫ x, ‖b.dilate j x‖ ∂ν := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, ← integral_complex_ofReal, ← integral_complex_ofReal]
    simp only [← b.fourier_dilate_nonneg, ← b.dilate_nonneg]
    exact H.fourier (b.dilate j)
  simp only [dualTerm, term, integral_const_mul, he]
  ring

theorem integral_weight (H : Pair γ ν) :
    (∫ z, b.weight z ∂γ) = rho * ∫ x, b.kernel x ∂ν := by
  let := H.tbν.locallyFinite
  exact integral_nonnegative_series (b.dualTerm_integrable H) b.dualTerm_nonneg
    (((b.hasSum_integral ν).mul_left rho).congr_fun (b.dualTerm_integral H))

/-- The zero atom gives a strictly positive integral. In particular the
series is integrable without an upper decay estimate for the weight. -/
theorem integrable_weight (H : Pair γ ν) : Integrable b.weight γ := by
  let := H.tbν.locallyFinite
  have hi : Integrable b.kernel ν :=
    b.continuous_kernel.integrable_of_hasCompactSupport b.compact_kernel
  have h := integral_mono_measure H.originν (Eventually.of_forall b.kernel_nonneg) hi
  rw [integral_dirac, b.kernel_zero] at h
  by_contra hn
  have he := b.integral_weight H
  rw [integral_undef hn, rho] at he
  linarith

private theorem term_phaseCost (H : Pair γ ν) (p : X) (j : ℕ) :
    phaseCost γ (b.dualTerm j) p =
      rho * ((∫ x, b.term j x ∂ν) - ∫ x, b.term j (x - p) ∂ν) := by
  have hs (q : X) : shiftIntegral ν (b.dilate j) q =
      (↑(∫ x, ‖b.dilate j (x - q)‖ ∂ν) : ℂ) := by
    rw [shiftIntegral, ← integral_complex_ofReal]
    simp only [← b.dilate_nonneg]
  have he : phaseCost γ (fun z => ‖𝓕 (b.dilate j) z‖) p =
      rho * ((∫ x, ‖b.dilate j x‖ ∂ν) - ∫ x, ‖b.dilate j (x - p)‖ ∂ν) := by
    apply Complex.ofReal_injective
    have h := H.evenDifference_eq (b.dilate j) (b.dilate_even j) p
    rw [hs, hs] at h
    simp only [sub_zero] at h
    rw [phaseCost, Complex.ofReal_mul, Complex.ofReal_sub, h, ← integral_complex_ofReal]
    simp only [Complex.ofReal_mul, ← b.fourier_dilate_nonneg]
  calc
    _ = coefficient j * phaseCost γ (fun z => ‖𝓕 (b.dilate j) z‖) p := by
      rw [phaseCost, phaseCost, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      rw [dualTerm, mul_left_comm]
    _ = _ := by
      simp only [he, term, integral_const_mul]
      ring

/-- The individual identity holds for arbitrary shifts. -/
theorem phaseCost_eq (H : Pair γ ν) (p : X) :
    phaseCost γ b.weight p =
      rho * ((∫ x, b.kernel x ∂ν) - ∫ x, b.kernel (x - p) ∂ν) := by
  let := H.tbν.locallyFinite
  have hs := ((b.hasSum_integral ν).sub (b.hasSum_shift_integral ν p)).mul_left rho
  simp only [phaseCost, weight, ← tsum_mul_left]
  exact integral_nonnegative_series
    (fun j => integrable_cosineDeficit_mul (b.dualTerm_integrable H j) p)
    (fun j z => mul_nonneg (cosineDeficit_nonneg p z) (b.dualTerm_nonneg j z))
    (hs.congr_fun (b.term_phaseCost H p))

/-- Equation (4) for the dyadic kernel, in real integrals. -/
theorem totalPhaseCost_eq (H : Pair γ ν) :
    totalPhaseCost γ b.weight = rho * ∑ u ∈ finite_unitDirections.toFinset,
      ((∫ x, b.kernel x ∂ν) - ∫ x, b.kernel (x - u) ∂ν) := by
  rw [totalPhaseCost, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => b.phaseCost_eq H u

end PhaseBump

/-! ## A kernel independent of the measure pair -/

/-- Properties of the two real functions used in the phase estimates.
All constants and both functions are fixed before the pair is chosen. -/
structure IsPhaseKernel (Φ W : X → ℝ) : Prop where
  contDiff : ContDiff ℝ 2 Φ
  continuous : Continuous Φ
  even : Function.Even Φ
  support : tsupport Φ ⊆ closedBall 0 (1 / 8)
  nonneg : ∀ x, 0 ≤ Φ x
  le_one : ∀ x, Φ x ≤ 1
  normalized : Φ 0 = 1
  quadratic : ∃ C : ℝ, 0 < C ∧ ∀ x, 1 - Φ x ≤ C * ‖x‖ ^ 2
  fourier : ∀ z, 𝓕 (fun x => (Φ x : ℂ)) z = (W z : ℂ)
  continuous_weight : Continuous W
  weight_nonneg : ∀ z, 0 ≤ W z
  lower : ∃ c : ℝ, 0 < c ∧ ∀ z, c * phaseWeight z ≤ W z
  integrable : ∀ {γ ν : Measure X}, Pair γ ν → Integrable W γ
  duality : ∀ {γ ν : Measure X}, Pair γ ν → (∫ z, W z ∂γ) = rho * ∫ x, Φ x ∂ν
  phase : ∀ {γ ν : Measure X}, Pair γ ν → ∀ p : X,
    phaseCost γ W p = rho * ((∫ x, Φ x ∂ν) - ∫ x, Φ (x - p) ∂ν)
  total : ∀ {γ ν : Measure X}, Pair γ ν →
    totalPhaseCost γ W = rho * ∑ u ∈ finite_unitDirections.toFinset,
      ((∫ x, Φ x ∂ν) - ∫ x, Φ (x - u) ∂ν)

theorem PhaseBump.isPhaseKernel (b : PhaseBump) : IsPhaseKernel b.kernel b.weight where
  contDiff := b.contDiff_kernel
  continuous := b.continuous_kernel
  even := b.even_kernel
  support := b.support_kernel
  nonneg := b.kernel_nonneg
  le_one := b.kernel_le_one
  normalized := b.kernel_zero
  quadratic := b.quadratic_kernel
  fourier := b.fourier_kernel
  continuous_weight := b.continuous_weight
  weight_nonneg := b.weight_nonneg
  lower := b.weight_lower
  integrable := b.integrable_weight
  duality := b.integral_weight
  phase := b.phaseCost_eq
  total := b.totalPhaseCost_eq

/-- The dyadic construction of Part I, including the real phase identity (4). -/
theorem exists_phaseKernel : ∃ Φ W : X → ℝ, IsPhaseKernel Φ W :=
  ⟨_, _, PhaseBump.ofAutocorrelation.isPhaseKernel⟩

namespace IsPhaseKernel
open scoped Pointwise

variable {Φ W : X → ℝ} (K : IsPhaseKernel Φ W)

include K

theorem compact : HasCompactSupport Φ :=
  (isCompact_closedBall (0 : X) (1 / 8)).of_isClosed_subset (isClosed_tsupport _) K.support

theorem shift_integrable (μ : Measure X) [IsFiniteMeasureOnCompacts μ] (p : X) :
    Integrable (fun x => Φ (x - p)) μ :=
  (K.continuous.comp (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport
    (K.compact.comp_homeomorph (Homeomorph.subRight p))

/-- The first integral in (4) is one up to an error controlled by the excess. -/
theorem integral_le_one_add :
    ∃ C : ℝ, 0 < C ∧ ∀ {γ ν : Measure X}, Pair γ ν → (∫ x, Φ x ∂ν) ≤ 1 + C * E ν := by
  let B := closedBall (0 : X) (1 / 8)
  have hB : IsCompact B := isCompact_closedBall _ _
  have hsub : B ⊆ interior ((2 : ℝ) • V) := by
    intro x hx
    have hn := mem_closedBall.mp hx
    rw [dist_zero_right] at hn
    have hc (i : Fin 4) : |x i| ≤ 1 / 8 :=
      (show |x i| ≤ ‖x‖ by simpa using PiLp.norm_apply_le x i).trans hn
    apply mem_interior_two_smul_V_iff.mpr
    refine ⟨fun i => (hc i).trans_lt (by norm_num), ?_⟩
    exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hc i)).trans_lt (by norm_num)
  obtain ⟨C, hC, h⟩ := compact_mass_le_mul_E hB hsub
  refine ⟨C, hC, ?_⟩
  intro γ ν H
  let := H.tbν.locallyFinite
  let μ := ν - Measure.dirac (0 : X)
  have hfin : μ B ≠ ⊤ := ne_top_of_le_ne_top hB.measure_lt_top.ne
    ((show μ ≤ ν from Measure.sub_le) B)
  have hi : Integrable Φ ν := K.continuous.integrable_of_hasCompactSupport K.compact
  have hi' : Integrable Φ μ := hi.mono_measure Measure.sub_le
  have hm : (∫ x, Φ x ∂μ) ≤ μ.real B := by
    rw [← integral_indicator_one hB.measurableSet]
    refine integral_mono hi' ((integrable_indicator_iff hB.measurableSet).mpr
      (integrableOn_const hfin)) ?_
    intro x
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
      exact K.le_one x
    · have hz : Φ x = 0 := by
        by_contra hn
        exact hx (K.support (subset_closure (show x ∈ Function.support Φ from hn)))
      rw [indicator_of_notMem hx, hz]
  conv_lhs => rw [← Measure.sub_add_cancel_of_le H.originν]
  rw [integral_add_measure hi' (integrable_dirac (by simp)), integral_dirac, K.normalized,
    add_comm]
  exact add_le_add le_rfl (hm.trans (h ν H.tbν))

end IsPhaseKernel

end
end Cell
