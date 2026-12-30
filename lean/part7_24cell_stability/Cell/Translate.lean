-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Statements
public import Cell.Ridge
public import Cell.Volume
public import Cell.Fourier

@[expose] public section
namespace Cell
noncomputable section
open MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace FourierTransform ENNReal Topology Convolution ContDiff

namespace Ridge

/-!
# Translations of the smoothed cell count

The test for an average at `x` is the translate by `x` of the convolution
of the cell indicator with the averaging density. The symmetry needed for
this sign convention is that of the cell alone. On the Fourier side, a
difference of translates kills the atom at zero. This allows us to use
the excess energy in the first factor of Cauchy–Schwarz.
-/

variable {γ ν : Measure X} {b : X → ℝ}

/-- The measure used to average `g ν (x + y)` in `G`. -/
def smoothingMeasure (b : X → ℝ) : Measure X :=
  volume.withDensity fun y => ENNReal.ofReal (b y)

theorem smoothingMeasure_probability (hb : Continuous b) (hs : HasCompactSupport b)
    (hn : ∀ y, 0 ≤ b y) (hm : (∫ y, b y) = 1) : IsProbabilityMeasure (smoothingMeasure b) := by
  constructor
  rw [smoothingMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hb.integrable_of_hasCompactSupport hs)
      (Eventually.of_forall hn), hm, ENNReal.ofReal_one]

theorem smoothingMeasure_support (hb : Continuous b) {a : ℝ}
    (hs : Function.support b ⊆ closedBall 0 a) :
    ∀ᵐ y ∂smoothingMeasure b, ‖y‖ ≤ a := by
  rw [smoothingMeasure, ae_withDensity_iff hb.measurable.ennreal_ofReal]
  filter_upwards with y hy
  have h : y ∈ Function.support b := fun he => hy (by simp [he])
  simpa only [mem_closedBall, dist_zero_right] using hs h

local notation "𝟙V" => V.indicator (fun _ => (1 : ℂ))
local notation:max "K₀ " z:max => ((𝓕 (𝟙V)) z / (rho : ℂ))

private theorem indicator_integrable : Integrable (𝟙V) :=
  (integrable_indicator_iff measurableSet_V).mpr
    (integrableOn_const isCompact_V.measure_lt_top.ne)

private def densityTest (hb : ContDiff ℝ ∞ b) (hs : HasCompactSupport b) :
    SchwartzMap X ℂ :=
  (hs.comp_left (g := Complex.ofReal) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hb)

private def cellTest (hb : ContDiff ℝ ∞ b) (hs : HasCompactSupport b) :
    SchwartzMap X ℂ :=
  let hV : HasCompactSupport (𝟙V) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_V support_indicator_subset
  let hbc := hs.comp_left (g := Complex.ofReal) (by simp)
  let L := ContinuousLinearMap.mul ℝ ℂ
  (hV.convolution (μ := volume) L hbc).toSchwartzMap
    (hbc.contDiff_convolution_right L indicator_integrable.locallyIntegrable
      (Complex.ofRealCLM.contDiff.comp hb))

private theorem fourier_cellTest (hb : ContDiff ℝ ∞ b) (hs : HasCompactSupport b) (z : X) :
    𝓕 (cellTest hb hs) z = (𝓕 (𝟙V)) z * 𝓕 (densityTest hb hs) z := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
  exact Real.fourier_mul_convolution_eq indicator_integrable (densityTest hb hs).integrable z

private theorem cellTest_apply (hb : ContDiff ℝ ∞ b) (hs : HasCompactSupport b)
    (hn : ∀ y, 0 ≤ b y) (x ξ : X) :
    cellTest hb hs (ξ - x) =
      ∫ y, (hits (x + y)).indicator (fun _ => (1 : ℂ)) ξ ∂smoothingMeasure b := by
  change (∫ t, (𝟙V) t * (b (ξ - x - t) : ℂ)) = _
  rw [smoothingMeasure, integral_withDensity_eq_integral_toReal_smul
    hb.continuous.measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← integral_sub_left_eq_self _ volume (ξ - x)]
  apply integral_congr_ae
  filter_upwards with y
  have he : ξ - x - y ∈ V ↔ ξ ∈ hits (x + y) := by
    change _ ↔ x + y - ξ ∈ V
    rw [show ξ - x - y = -(x + y - ξ) by abel]
    simp only [V, mem_ofPred_eq, PiLp.neg_apply, abs_neg]
  rw [sub_sub_cancel, ENNReal.toReal_ofReal (hn y), Complex.real_smul, mul_comm]
  by_cases hy : ξ - x - y ∈ V
  · rw [indicator_of_mem hy, indicator_of_mem (he.mp hy)]
  · rw [indicator_of_notMem hy, indicator_of_notMem (mt he.mpr hy)]

private theorem integrable_hits (hν : TB ν) (β : Measure X) [IsProbabilityMeasure β] (x : X) :
    Integrable (fun p : X × X => (hits (x + p.1)).indicator (fun _ => (1 : ℂ)) p.2)
      (β.prod ν) := by
  let := hν.locallyFinite
  obtain ⟨M, hM, hball⟩ := hν
  have hm : MeasurableSet {p : X × X | x + p.1 - p.2 ∈ V} :=
    measurableSet_V.preimage (by fun_prop)
  have hs (y : X) : MeasurableSet (hits (x + y)) := measurableSet_V.preimage (by fun_prop)
  refine (integrable_prod_iff (measurable_const.indicator hm).aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · filter_upwards with y
    exact (integrable_indicator_iff (hs y)).mpr (integrableOn_const
      (ne_top_of_le_ne_top hM ((measure_mono (hits_ball _)).trans (hball _))))
  · change Integrable (fun y => ∫ ξ, ‖(hits (x + y)).indicator (fun _ => (1 : ℂ)) ξ‖ ∂ν) β
    simp only [norm_indicator_eq_indicator_norm, norm_one, integral_indicator_const _ (hs _),
      smul_eq_mul, mul_one]
    refine (integrable_const M.toReal).mono'
      (((measurable_g ν).comp (measurable_const.add measurable_id)).aestronglyMeasurable) ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact ENNReal.toReal_mono hM ((measure_mono (hits_ball _)).trans (hball _))

private theorem G_eq_shiftIntegral (hν : TB ν) (hb : ContDiff ℝ ∞ b) (hs : HasCompactSupport b)
    (hn : ∀ y, 0 ≤ b y) (hm : (∫ y, b y) = 1) (x : X) :
    (G ν (smoothingMeasure b) x : ℂ) = shiftIntegral ν (cellTest hb hs) x := by
  let := hν.locallyFinite
  let := smoothingMeasure_probability hb.continuous hs hn hm
  simp only [G, ← integral_complex_ofReal, shiftIntegral, cellTest_apply hb hs hn]
  refine Eq.trans ?_ (integral_integral_swap (integrable_hits hν (smoothingMeasure b) x))
  apply integral_congr_ae
  filter_upwards with y
  have hs' : MeasurableSet (hits (x + y)) := measurableSet_V.preimage (by fun_prop)
  rw [integral_indicator_const _ hs', Complex.real_smul, mul_one]
  rfl

/-- Fourier representation of the average, with the cell transform divided by `rho`. -/
theorem G_fourier (H : Pair γ ν) (hb : ContDiff ℝ ∞ b) (hs : HasCompactSupport b)
    (hn : ∀ y, 0 ≤ b y) (hm : (∫ y, b y) = 1) (x : X) :
    (G ν (smoothingMeasure b) x : ℂ) =
      ∫ z, phase x z * K₀ z * 𝓕 (fun y => (b y : ℂ)) z ∂γ := by
  rw [G_eq_shiftIntegral H.tbν hb hs hn hm]
  apply mul_left_cancel₀ (by norm_num [rho] : (rho : ℂ) ≠ 0)
  rw [H.shiftIntegral_eq, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [fourier_cellTest, SchwartzMap.fourier_coe]
  change phase x z * ((𝓕 (𝟙V)) z * 𝓕 (fun y => (b y : ℂ)) z) = _
  have hρ : (rho : ℂ) ≠ 0 := by norm_num [rho]
  field_simp

private theorem integrable_G_fourier (H : Pair γ ν) (hb : ContDiff ℝ ∞ b)
    (hs : HasCompactSupport b) (x : X) :
    Integrable (fun z => phase x z * K₀ z * 𝓕 (fun y => (b y : ℂ)) z) γ := by
  refine ((H.tbγ.integrable_phase_mul (cellTest hb hs) x).div_const (rho : ℂ)).congr ?_
  filter_upwards with z
  rw [fourier_cellTest, SchwartzMap.fourier_coe]
  change phase x z * ((𝓕 (𝟙V)) z * 𝓕 (fun y => (b y : ℂ)) z) / (rho : ℂ) = _
  ring

/-- The difference of the two phases vanishes at the origin. The integral
therefore uses only the measure left after removing one unit of mass. -/
theorem G_sub_fourier (H : Pair γ ν) (hb : ContDiff ℝ ∞ b) (hs : HasCompactSupport b)
    (hn : ∀ y, 0 ≤ b y) (hm : (∫ y, b y) = 1) (x w : X) :
    ((G ν (smoothingMeasure b) x - G ν (smoothingMeasure b) (x - w) : ℝ) : ℂ) =
      ∫ z, (phase x z - phase (x - w) z) * K₀ z * 𝓕 (fun y => (b y : ℂ)) z
        ∂(γ - Measure.dirac 0) := by
  have hi := integrable_G_fourier H hb hs
  rw [Complex.ofReal_sub, G_fourier H hb hs hn hm, G_fourier H hb hs hn hm,
    ← integral_sub (hi x) (hi (x - w))]
  let F := fun z => (phase x z - phase (x - w) z) * K₀ z * 𝓕 (fun y => (b y : ℂ)) z
  have he (z : X) : phase x z * K₀ z * 𝓕 (fun y => (b y : ℂ)) z -
      phase (x - w) z * K₀ z * 𝓕 (fun y => (b y : ℂ)) z = F z := by
    simp only [F, sub_mul]
  have hF : Integrable F γ := ((hi x).sub (hi (x - w))).congr (Eventually.of_forall he)
  refine (integral_congr_ae (Eventually.of_forall he)).trans ?_
  conv_lhs => rw [← Measure.sub_add_cancel_of_le H.originγ]
  rw [integral_add_measure (hF.mono_measure Measure.sub_le) (integrable_dirac (by simp)),
    integral_dirac]
  have hzero : F 0 = 0 := by simp [F, phase]
  rw [hzero, add_zero]

/-- Cauchy–Schwarz with the two square majorants supplied separately. -/
private theorem integral_bound {μ : Measure X} {F : X → ℂ} {f g : X → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hf₀ : ∀ z, 0 ≤ f z) (hg₀ : ∀ z, 0 ≤ g z)
    (h : ∀ z, ‖F z‖ ^ 2 ≤ f z * g z) :
    ‖∫ z, F z ∂μ‖ ≤ Real.sqrt ((∫ z, f z ∂μ) * (∫ z, g z ∂μ)) := by
  have hs {a : X → ℝ} (ha : Integrable a μ) (ha₀ : ∀ z, 0 ≤ a z) :
      MemLp (fun z => Real.sqrt (a z)) 2 μ := by
    have hmeas : AEStronglyMeasurable (fun z => Real.sqrt (a z)) μ :=
      (Real.continuous_sqrt.measurable.comp_aemeasurable ha.aemeasurable).aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq hmeas).mpr ?_
    simpa only [Real.sq_sqrt (ha₀ _)] using ha
  have hsf := hs hf hf₀
  have hsg := hs hg hg₀
  refine (norm_integral_le_of_norm_le (hsf.integrable_mul hsg) ?_).trans ?_
  · filter_upwards with z
    rw [Pi.mul_apply, ← Real.sqrt_mul (hf₀ z)]
    simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt (h z)
  · have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (μ := μ) (f := fun z => Real.sqrt (f z)) (g := fun z => Real.sqrt (g z))
      (Eventually.of_forall fun _ => Real.sqrt_nonneg _)
      (Eventually.of_forall fun _ => Real.sqrt_nonneg _)
      (by simpa using hsf) (by simpa using hsg)
    rw [Real.sqrt_mul (integral_nonneg hf₀)]
    simp only [Real.rpow_two, Real.sq_sqrt (hf₀ _), Real.sq_sqrt (hg₀ _)] at hcs
    simpa only [Pi.mul_apply, Real.sqrt_eq_rpow] using hcs

private theorem phaseWeight_le_one (z : X) : phaseWeight z ≤ 1 := by
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg z)))

private theorem phase_bound {f : SchwartzMap X ℂ} {A c : ℝ} (hc : 0 < c)
    (ha : ∀ z, ‖f z‖ ≤ A * phaseWeight z)
    {W : X → ℝ} (hlow : ∀ z, c * phaseWeight z ≤ W z)
    (x : X) {w : X} (hw : w ∈ U) (z : X) :
    ‖(phase x z - phase (x - w) z) * K₀ z * f z‖ ^ 2 ≤
      ‖K₀ z‖ ^ 2 * (2 * A ^ 2 / c * (unitDeficit z * W z)) := by
  have hd : cosineDeficit w z ≤ unitDeficit z :=
    Finset.single_le_sum (f := fun v => cosineDeficit v z)
      (fun _ _ => cosineDeficit_nonneg _ _) (finite_unitDirections.mem_toFinset.mpr hw)
  have hp : ‖phase x z - phase (x - w) z‖ ^ 2 ≤ 2 * unitDeficit z := by
    rw [show phase x z - phase (x - w) z = phase (x - w) z * (phase w z - 1) by
          rw [mul_sub, ← phase_add, sub_add_cancel, mul_one],
      norm_mul, norm_phase, one_mul, norm_phase_sub_one_sq]
    exact mul_le_mul_of_nonneg_left hd (by norm_num)
  have hf : ‖f z‖ ^ 2 ≤ A ^ 2 / c * W z := by
    calc
      ‖f z‖ ^ 2 ≤ (A * phaseWeight z) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (ha z) 2
      _ ≤ A ^ 2 * phaseWeight z := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left
          (pow_le_of_le_one (phaseWeight_pos z).le (phaseWeight_le_one z) (by decide))
          (sq_nonneg A)
      _ = A ^ 2 / c * (c * phaseWeight z) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hlow z) (by positivity)
  rw [norm_mul, norm_mul, mul_pow, mul_pow]
  calc
    _ ≤ 2 * unitDeficit z * ‖K₀ z‖ ^ 2 * (A ^ 2 / c * W z) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hp (sq_nonneg _)) hf (sq_nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num) (unitDeficit_nonneg _)) (sq_nonneg _))
    _ = _ := by ring

/-- The uniform translation bound of Part II. The same constant works at
every center and at all 24 dual unit vectors, for every admissible pair and
every weight with the fixed lower bound. -/
theorem G_translate_le_total (hb : ContDiff ℝ ∞ b) (hs : HasCompactSupport b)
    (hn : ∀ y, 0 ≤ b y) (hm : (∫ y, b y) = 1) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {γ ν : Measure X}, Pair γ ν →
      Integrable (fun z => ‖K₀ z‖ ^ 2) γ →
      (∫ z, ‖K₀ z‖ ^ 2 ∂(γ - Measure.dirac 0)) ≤ E ν →
      ∀ {W : X → ℝ}, Integrable W γ → (∀ z, c * phaseWeight z ≤ W z) →
      ∀ x : X, ∀ w ∈ U,
        |G ν (smoothingMeasure b) x - G ν (smoothingMeasure b) (x - w)| ≤
          C * Real.sqrt (E ν * totalPhaseCost γ W) := by
  obtain ⟨A, hA, ha⟩ := schwartz_le_phaseWeight (𝓕 (densityTest hb hs))
  let B := 2 * A ^ 2 / c
  have hB : 0 < B := by unfold B; positivity
  refine ⟨Real.sqrt B, Real.sqrt_pos.2 hB, ?_⟩
  intro γ ν H hi hE W hW hlow x w hw
  let μ := γ - Measure.dirac (0 : X)
  have hμ : μ ≤ γ := Measure.sub_le
  have hpos (z : X) : 0 ≤ W z := (mul_pos hc (phaseWeight_pos z)).le.trans (hlow z)
  let D := fun z => B * (unitDeficit z * W z)
  have hd : Integrable D γ := (integrable_unitDeficit_mul hW).const_mul B
  have hd₀ (z : X) : 0 ≤ D z :=
    mul_nonneg hB.le (mul_nonneg (unitDeficit_nonneg z) (hpos z))
  have hcost : (∫ z, D z ∂μ) ≤ B * totalPhaseCost γ W := by
    rw [totalPhaseCost_eq_integral hW, ← integral_const_mul]
    exact integral_mono_measure hμ (Eventually.of_forall hd₀) hd
  rw [← Real.norm_eq_abs, ← Complex.norm_real, G_sub_fourier H hb hs hn hm]
  refine (integral_bound (hi.mono_measure hμ) (hd.mono_measure hμ)
    (fun z => sq_nonneg _) hd₀ ?_).trans ?_
  · intro z
    have h := phase_bound hc ha hlow x hw z
    rw [SchwartzMap.fourier_coe] at h
    exact h
  · rw [← Real.sqrt_mul hB.le, mul_left_comm B]
    exact Real.sqrt_le_sqrt (mul_le_mul hE hcost (integral_nonneg hd₀) (E_nonneg ν))

/-- A smooth probability density with the support prescribed for radius `r`. -/
theorem exists_smoothing_density {r : ℝ} (hr : 0 < r) :
    ∃ b : X → ℝ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ (∀ y, 0 ≤ b y) ∧
      (∫ y, b y) = 1 ∧ Function.support b ⊆ closedBall 0 ((r / 200) / 10) := by
  let a := (r / 200) / 10
  have ha : 0 < a := by unfold a; positivity
  let f : ContDiffBump (0 : X) := ⟨a / 2, a, by positivity, half_lt_self ha⟩
  refine ⟨f.normed volume, f.contDiff_normed, f.hasCompactSupport_normed,
    f.nonneg_normed, f.integral_normed, ?_⟩
  rw [f.support_normed_eq]
  exact ball_subset_closedBall

/-- Fix the averaging law and constant at the prescribed scale. In particular,
the bound holds for all 24 dual unit vectors and all admissible Fourier pairs. -/
theorem exists_G_translate {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    ∃ β : Measure X, IsProbabilityMeasure β ∧ (∀ᵐ y ∂β, ‖y‖ ≤ (r / 200) / 10) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ {γ ν : Measure X}, Pair γ ν →
        Integrable (fun z => ‖K₀ z‖ ^ 2) γ →
        (∫ z, ‖K₀ z‖ ^ 2 ∂(γ - Measure.dirac 0)) ≤ E ν →
        ∀ {W : X → ℝ}, Integrable W γ → (∀ z, c * phaseWeight z ≤ W z) →
        ∀ x : X, ∀ w ∈ U,
          |G ν β x - G ν β (x - w)| ≤ C * Real.sqrt (E ν * totalPhaseCost γ W) := by
  obtain ⟨b, hb, hs, hn, hm, hball⟩ := exists_smoothing_density hr
  exact ⟨smoothingMeasure b, smoothingMeasure_probability hb.continuous hs hn hm,
    smoothingMeasure_support hb.continuous hball, G_translate_le_total hb hs hn hm hc⟩

/-- Equation (7) at the coordinate vector. Both the density and the constant
are chosen before the measures and the weight. -/
theorem recover_coordinate {r c : ℝ} (hr : 0 < r) (hr' : r < 1 / 10) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {γ ν : Measure X}, Pair γ ν →
      Integrable (fun z => ‖K₀ z‖ ^ 2) γ →
      (∫ z, ‖K₀ z‖ ^ 2 ∂(γ - Measure.dirac 0)) ≤ E ν →
      ∀ {W : X → ℝ}, Integrable W γ → (∀ z, c * phaseWeight z ≤ W z) →
      1 - C * (E ν + Real.sqrt (E ν * totalPhaseCost γ W)) ≤ ν.real (closedBall v r) := by
  obtain ⟨β, hprob, hβ, A, hA, h⟩ := exists_G_translate hr hc
  have hL := overlapLower_pos (show 0 < r / 200 by positivity)
  refine ⟨49 * (A + (overlapLower (r / 200))⁻¹), by positivity, ?_⟩
  intro γ ν H hi hE W hW hlow
  refine le_trans ?_ (recover_pair H hr hr' hβ (h H hi hE hW hlow))
  rw [div_eq_mul_inv (E ν)]
  linarith only [mul_nonneg hA.le (E_nonneg ν),
    mul_nonneg (inv_nonneg.mpr hL.le) (Real.sqrt_nonneg (E ν * totalPhaseCost γ W))]

end Ridge
end
end Cell
