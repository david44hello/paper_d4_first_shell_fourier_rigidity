-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Basic

@[expose] public section

/-!
# Fourier estimates for translates of Schwartz tests

The shift by `p` evaluates the test at `ξ - p`. Its multiplier therefore has
negative exponent. The mixed second difference gives a product of two phase
differences, controlled by the sum of their cosine deficits.

* `Pair.secondDifference_eq` gives the exact identity for arbitrary shifts.
* `secondDifference_le_total` and `evenDifference_le_total` give (5) and its
  even-test corollary for any integrable Fourier weight with the requisite
  lower bound.
* `secondDifference` and `evenDifference` specialize to the reference weight
  `(1 + ‖z‖)⁻¹⁰`, whose integrability follows from translation boundedness.
-/

namespace Cell
open MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace FourierTransform ENNReal Topology Real
noncomputable section

variable {μ γ ν : Measure X}

/-- Translation of a test by `p`, with the same sign convention as the overlap. -/
def shiftTest (f : SchwartzMap X ℂ) (p : X) : SchwartzMap X ℂ :=
  SchwartzMap.compSubConstCLM ℂ p f

@[simp] theorem shiftTest_apply (f : SchwartzMap X ℂ) (p x : X) :
    shiftTest f p x = f (x - p) := rfl

/-- Fourier multiplier of a translate, with exponent `-2πi ⟪p,z⟫`. -/
def phase (p z : X) : ℂ := Real.fourierChar (-⟪p, z⟫)

theorem phase_add (p q z : X) : phase (p + q) z = phase p z * phase q z := by
  simp [phase, inner_add_left, AddChar.map_add_eq_mul, mul_comm]

@[simp] theorem phase_zero (z : X) : phase 0 z = 1 := by simp [phase]

@[simp] theorem norm_phase (p z : X) : ‖phase p z‖ = 1 := by simp [phase]

theorem fourier_shiftTest (f : SchwartzMap X ℂ) (p z : X) :
    𝓕 (shiftTest f p) z = phase p z * 𝓕 f z := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq, SchwartzMap.fourier_coe, Real.fourier_eq,
    ← integral_const_mul, ← integral_add_right_eq_self _ p]
  apply integral_congr_ae
  filter_upwards with x
  change phase (x + p) z * shiftTest f p (x + p) = phase p z * (phase x z * f x)
  rw [phase_add, shiftTest_apply, add_sub_cancel_right]
  ring

/-- Integrate a shifted test against the reciprocal measure. -/
def shiftIntegral (ν : Measure X) (f : SchwartzMap X ℂ) (p : X) : ℂ :=
  ∫ ξ, f (ξ - p) ∂ν

theorem Pair.shiftIntegral_eq (H : Pair γ ν) (f : SchwartzMap X ℂ) (p : X) :
    (rho : ℂ) * shiftIntegral ν f p = ∫ z, phase p z * 𝓕 f z ∂γ := by
  simpa only [fourier_shiftTest, shiftTest_apply, shiftIntegral] using
    (H.fourier (shiftTest f p)).symm

/-! ## Translation boundedness and integrability -/

theorem TB.locallyFinite (hμ : TB μ) : IsLocallyFiniteMeasure μ := by
  obtain ⟨M, hM, hball⟩ := hμ
  exact ⟨fun x => ⟨closedBall x 1, closedBall_mem_nhds x one_pos,
    (hball x).trans_lt (lt_top_iff_ne_top.mpr hM)⟩⟩

/-- Average over unit balls to transfer polynomial integrability from volume. -/
theorem TB.integrable_weight (hμ : TB μ) (n : ℕ)
    (hw : Integrable (fun x : X => ((1 + ‖x‖) ^ n)⁻¹)) :
    Integrable (fun x : X => ((1 + ‖x‖) ^ n)⁻¹) μ := by
  let : IsLocallyFiniteMeasure μ := hμ.locallyFinite
  obtain ⟨M, hM, hball⟩ := hμ
  let w : X → ℝ := fun x => ((1 + ‖x‖) ^ n)⁻¹
  have hwpos (x : X) : 0 ≤ w x := by unfold w; positivity
  let g : X × X → ℝ := fun t => (closedBall t.1 1).indicator (fun _ => w t.1) t.2
  have hgm : Measurable g := by
    have hm : MeasurableSet {t : X × X | dist t.2 t.1 ≤ 1} :=
      measurableSet_le (by fun_prop) measurable_const
    exact (show Measurable (fun t : X × X => w t.1) by unfold w; fun_prop).indicator hm
  have hgi : Integrable g (volume.prod μ) := by
    refine (integrable_prod_iff hgm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards with x
      exact (integrable_indicator_iff measurableSet_closedBall).mpr
        (integrableOn_const (C := w x) measure_closedBall_lt_top.ne)
    · have hs : StronglyMeasurable (fun x => ∫ y, ‖g (x, y)‖ ∂μ) :=
        StronglyMeasurable.integral_prod_right (f := fun x y => ‖g (x, y)‖)
          hgm.stronglyMeasurable.norm
      refine (hw.const_mul M.toReal).mono' hs.aestronglyMeasurable ?_
      filter_upwards with x
      simp only [g, norm_indicator_eq_indicator_norm, integral_indicator measurableSet_closedBall,
        setIntegral_const, smul_eq_mul, Real.norm_of_nonneg (hwpos x),
        Real.norm_of_nonneg (mul_nonneg measureReal_nonneg (hwpos x))]
      exact mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hM (hball x)) (hwpos x)
  let v := volume.real (closedBall (0 : X) 1)
  have hv : 0 < v :=
    ENNReal.toReal_pos (measure_closedBall_pos volume (0 : X) one_pos).ne'
      measure_closedBall_lt_top.ne
  refine (hgi.integral_prod_right.const_mul (2 ^ n / v)).mono'
    (by fun_prop) ?_
  filter_upwards with x
  change ‖w x‖ ≤ 2 ^ n / v * ∫ y, g (y, x) ∂volume
  have heq : (fun y => g (y, x)) = (closedBall x 1).indicator w := by
    ext y
    simp only [g, Set.indicator, mem_closedBall, dist_comm x y]
  rw [heq, integral_indicator measurableSet_closedBall, Real.norm_of_nonneg (hwpos x)]
  have hb : (∫ _ in closedBall x 1, w x / 2 ^ n) ≤ ∫ y in closedBall x 1, w y := by
    refine setIntegral_mono_on (integrableOn_const (C := w x / 2 ^ n) measure_closedBall_lt_top.ne)
      hw.integrableOn measurableSet_closedBall ?_
    intro y hy
    have hxy : ‖y‖ ≤ 1 + ‖x‖ := by
      have ht := norm_add_le (y - x) x
      rw [sub_add_cancel, ← dist_eq_norm] at ht
      exact ht.trans (add_le_add_left (mem_closedBall.mp hy) _)
    dsimp [w]
    rw [div_eq_mul_inv, ← mul_inv, ← mul_pow]
    exact inv_anti₀ (by positivity)
      (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg x]) n)
  rw [setIntegral_const, Measure.addHaar_real_closedBall_center, smul_eq_mul] at hb
  calc
    w x = 2 ^ n / v * (v * (w x / 2 ^ n)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)

/-- A fixed reference weight of the decay order used in the phase cost. -/
def phaseWeight (z : X) : ℝ := ((1 + ‖z‖) ^ 10)⁻¹

theorem phaseWeight_pos (z : X) : 0 < phaseWeight z := by
  unfold phaseWeight
  positivity

private theorem rpow_eq_phaseWeight (x : X) :
    (1 + ‖x‖) ^ (-(↑(10 : ℕ) : ℝ)) = phaseWeight x := by
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, phaseWeight]

theorem TB.integrable_phaseWeight (hμ : TB μ) : Integrable phaseWeight μ := by
  have hw : Integrable (fun x : X => (1 + ‖x‖) ^ (-(↑(10 : ℕ) : ℝ))) :=
    integrable_one_add_norm (by norm_num [X])
  simp only [rpow_eq_phaseWeight] at hw
  exact hμ.integrable_weight 10 hw

/-- An upper decay bound supplies integrability for a measurable Fourier weight. -/
theorem TB.integrable_of_le_phaseWeight (hμ : TB μ) {W : X → ℝ} (hm : Measurable W)
    {B : ℝ} (hW : ∀ z, |W z| ≤ B * phaseWeight z) : Integrable W μ := by
  refine (hμ.integrable_phaseWeight.const_mul B).mono' hm.aestronglyMeasurable ?_
  exact Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hW z

theorem TB.hasTemperateGrowth (hμ : TB μ) : μ.HasTemperateGrowth := by
  refine ⟨10, ?_⟩
  simp only [rpow_eq_phaseWeight]
  exact hμ.integrable_phaseWeight

theorem TB.integrable_schwartz (hμ : TB μ) (f : SchwartzMap X ℂ) :
    Integrable f μ := by
  let : μ.HasTemperateGrowth := hμ.hasTemperateGrowth
  exact f.integrable

theorem TB.integrable_shift (hμ : TB μ) (f : SchwartzMap X ℂ) (p : X) :
    Integrable (fun ξ => f (ξ - p)) μ :=
  hμ.integrable_schwartz (shiftTest f p)

theorem TB.integrable_phase_mul (hμ : TB μ) (f : SchwartzMap X ℂ) (p : X) :
    Integrable (fun z => phase p z * 𝓕 f z) μ := by
  exact (hμ.integrable_schwartz (𝓕 (shiftTest f p))).congr
    (Eventually.of_forall (fourier_shiftTest f p))

/-! ## Mixed differences and reflection -/

/-- The product of the two phase differences is the exact Fourier multiplier
for the mixed second difference in (5). -/
theorem Pair.secondDifference_eq (H : Pair γ ν) (f : SchwartzMap X ℂ) (p q : X) :
    (rho : ℂ) * (shiftIntegral ν f (p + q) - shiftIntegral ν f p -
      shiftIntegral ν f q + shiftIntegral ν f 0) =
    ∫ z, (phase p z - 1) * (phase q z - 1) * 𝓕 f z ∂γ := by
  have hi := H.tbγ.integrable_phase_mul f
  rw [mul_add, mul_sub, mul_sub, H.shiftIntegral_eq, H.shiftIntegral_eq,
    H.shiftIntegral_eq, H.shiftIntegral_eq,
    ← integral_sub (hi (p + q)) (hi p)]
  erw [← integral_sub ((hi (p + q)).sub (hi p)) (hi q),
    ← integral_add (((hi (p + q)).sub (hi p)).sub (hi q)) (hi 0)]
  apply integral_congr_ae
  filter_upwards with z
  simp only [Pi.sub_apply, phase_add, phase_zero]
  ring

open scoped ComplexConjugate

theorem phase_neg (p z : X) : phase (-p) z = conj (phase p z) := by
  rw [phase, phase, inner_neg_left, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

/-- Reality on the physical side gives reflection invariance of the
reciprocal integrals, even for complex-valued Schwartz tests. -/
theorem Pair.integral_reflect (H : Pair γ ν) (f : SchwartzMap X ℂ) :
    (∫ ξ, f (-ξ) ∂ν) = ∫ ξ, f ξ ∂ν := by
  let g : SchwartzMap X ℂ := SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (ContinuousLinearEquiv.neg ℝ) f)
  have hg (x : X) : g x = conj (f (-x)) := rfl
  have hF (z : X) : 𝓕 g z = conj (𝓕 f z) := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq, SchwartzMap.fourier_coe, Real.fourier_eq,
      ← integral_conj, ← integral_neg_eq_self _ volume]
    apply integral_congr_ae
    filter_upwards with x
    change phase (-x) z * g (-x) = conj (phase x z * f x)
    rw [hg, neg_neg, phase_neg, map_mul]
  have he := H.fourier g
  simp only [hF, hg, integral_conj, H.fourier f, map_mul, Complex.conj_ofReal] at he
  exact (starRingEnd ℂ).injective (mul_left_cancel₀ (by norm_num [rho] : (rho : ℂ) ≠ 0)
    he.symm)

/-- Opposite translations have equal integrals for an even test. -/
theorem Pair.shiftIntegral_neg (H : Pair γ ν) (f : SchwartzMap X ℂ) (hf : Function.Even f)
    (p : X) : shiftIntegral ν f (-p) = shiftIntegral ν f p := by
  refine Eq.trans ?_ (H.integral_reflect (shiftTest f p))
  apply integral_congr_ae
  filter_upwards with ξ
  rw [shiftTest_apply, neg_sub_left, hf, sub_neg_eq_add, add_comm]

/-- The nonnegative defect of the cosine character in direction `p`. -/
def cosineDeficit (p z : X) : ℝ := 1 - Real.cos (2 * π * ⟪p, z⟫)

theorem cosineDeficit_nonneg (p z : X) : 0 ≤ cosineDeficit p z :=
  sub_nonneg.mpr (Real.cos_le_one _)

theorem norm_phase_sub_one_sq (p z : X) :
    ‖phase p z - 1‖ ^ 2 = 2 * cosineDeficit p z := by
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq, norm_phase,
    Complex.normSq_one, map_one, mul_one, phase, Real.fourierChar_apply,
    Complex.exp_ofReal_mul_I_re, mul_neg, Real.cos_neg, cosineDeficit]
  ring

theorem norm_phase_product_le (p q z : X) :
    ‖(phase p z - 1) * (phase q z - 1)‖ ≤ cosineDeficit p z + cosineDeficit q z := by
  rw [norm_mul]
  nlinarith [norm_phase_sub_one_sq p z, norm_phase_sub_one_sq q z,
    sq_nonneg (‖phase p z - 1‖ - ‖phase q z - 1‖)]

theorem integrable_cosineDeficit_mul {W : X → ℝ} (hW : Integrable W μ) (p : X) :
    Integrable (fun z => cosineDeficit p z * W z) μ := by
  have hc : Continuous (cosineDeficit p) := by unfold cosineDeficit; fun_prop
  refine (hW.norm.const_mul 2).mono' (hc.aestronglyMeasurable.mul hW.aestronglyMeasurable) ?_
  filter_upwards with z
  rw [norm_mul, Real.norm_of_nonneg (cosineDeficit_nonneg p z)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  unfold cosineDeficit
  linarith [Real.neg_one_le_cos (2 * π * ⟪p, z⟫)]

/-- The contribution of one direction to the integrated phase cost. -/
def phaseCost (γ : Measure X) (W : X → ℝ) (p : X) : ℝ :=
  ∫ z, cosineDeficit p z * W z ∂γ

/-- A bound for arbitrary real shifts, with no lattice hypotheses. -/
theorem Pair.secondDifference_le_cost (H : Pair γ ν) (f : SchwartzMap X ℂ) (p q : X) :
    rho * ‖shiftIntegral ν f (p + q) - shiftIntegral ν f p -
      shiftIntegral ν f q + shiftIntegral ν f 0‖ ≤
    phaseCost γ (fun z => ‖𝓕 f z‖) p + phaseCost γ (fun z => ‖𝓕 f z‖) q := by
  have hi := integrable_cosineDeficit_mul (H.tbγ.integrable_schwartz (𝓕 f)).norm
  rw [← Real.norm_of_nonneg (show 0 ≤ rho by norm_num [rho]), ← Complex.norm_real,
    ← norm_mul, H.secondDifference_eq, phaseCost, phaseCost, ← integral_add (hi p) (hi q)]
  refine norm_integral_le_of_norm_le ((hi p).add (hi q)) ?_
  filter_upwards with z
  rw [← add_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_phase_product_le p q z) (norm_nonneg _)

/-- In the even case the opposite-shift multiplier is real and nonnegative.
This is the single-direction identity underlying (4). -/
theorem Pair.evenDifference_eq (H : Pair γ ν) (f : SchwartzMap X ℂ) (hf : Function.Even f)
    (p : X) :
    (rho : ℂ) * (shiftIntegral ν f 0 - shiftIntegral ν f p) =
    ∫ z, (cosineDeficit p z : ℂ) * 𝓕 f z ∂γ := by
  have he := H.secondDifference_eq f p (-p)
  rw [add_neg_cancel, H.shiftIntegral_neg f hf] at he
  apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
  calc
    _ = (rho : ℂ) * (shiftIntegral ν f 0 - shiftIntegral ν f p -
        shiftIntegral ν f p + shiftIntegral ν f 0) := by ring
    _ = _ := by
      rw [he, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      rw [phase_neg, ← map_one (conj : ℂ →+* ℂ), ← map_sub, map_one,
        Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_phase_sub_one_sq]
      push_cast
      ring

theorem Pair.evenDifference_le_cost (H : Pair γ ν) (f : SchwartzMap X ℂ)
    (hf : Function.Even f) (p : X) :
    rho * ‖shiftIntegral ν f p - shiftIntegral ν f 0‖ ≤ phaseCost γ (fun z => ‖𝓕 f z‖) p := by
  rw [norm_sub_rev, ← Real.norm_of_nonneg (show 0 ≤ rho by norm_num [rho]),
    ← Complex.norm_real, ← norm_mul, H.evenDifference_eq f hf]
  refine norm_integral_le_of_norm_le
    (integrable_cosineDeficit_mul (H.tbγ.integrable_schwartz (𝓕 f)).norm p) ?_
  filter_upwards with z
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cosineDeficit_nonneg p z)]

/-! ## Unit directions and the dual lattice -/

/-- The doubled coordinates of each unit direction are integers between `-2` and `2`. -/
theorem finite_unitDirections : U.Finite := by
  let point : (Fin 4 → Set.Icc (-2 : ℤ) 2) → X :=
    fun a => WithLp.toLp 2 (fun i => (a i : ℤ) / (2 : ℝ))
  refine (Set.finite_range point).subset ?_
  rintro x ⟨hx, hxnorm⟩
  have hd (i : Fin 4) : ∃ m : ℤ, (m : ℝ) = 2 * x i := by
    rcases hx with hx | hx
    · obtain ⟨n, hn⟩ := hx i
      exact ⟨2 * n, by rw [hn]; push_cast; ring⟩
    · obtain ⟨n, hn⟩ := hx i
      exact ⟨2 * n + 1, by rw [hn]; push_cast; ring⟩
  choose m hm using hd
  have hm' (i : Fin 4) : m i ∈ Set.Icc (-2 : ℤ) 2 := by
    have hb : |x i| ≤ 1 := by simpa [hxnorm] using PiLp.norm_apply_le x i
    have ht : (-2 : ℝ) ≤ m i ∧ (m i : ℝ) ≤ 2 := by
      rw [hm]
      constructor <;> linarith [abs_le.mp hb]
    exact_mod_cast ht
  refine ⟨fun i => ⟨m i, hm' i⟩, ?_⟩
  ext i
  change (m i : ℝ) / 2 = x i
  rw [hm]
  ring

/-- Any additive subgroup containing the unit directions contains the dual.
The coordinate vectors give the integer points, and one half-vector suffices
to reach the remaining coset. -/
theorem dual_subset_of_unitDirections (G : AddSubgroup X) (hG : U ⊆ G) : dual ⊆ G := by
  let e : Fin 4 → X := fun i => PiLp.single 2 i 1
  have he (i : Fin 4) : e i ∈ G := by
    apply hG
    refine ⟨Or.inl ?_, ?_⟩
    · intro j
      exact ⟨if j = i then 1 else 0, by simp [e, PiLp.single_apply]⟩
    · simp [e, PiLp.norm_single]
  have hint (x : X) (hx : ∀ i, ∃ n : ℤ, x i = n) : x ∈ G := by
    choose n hn using hx
    have hsum : x = ∑ i, n i • e i := by
      ext j
      rw [hn, Fin.sum_univ_four]
      fin_cases j <;> simp [e, zsmul_eq_mul]
    rw [hsum]
    exact G.sum_mem fun i _ => G.zsmul_mem (he i) _
  let a : X := WithLp.toLp 2 (fun _ => 1 / 2)
  have ha : a ∈ G := by
    apply hG
    refine ⟨Or.inr (fun i => ⟨0, by simp [a]⟩), ?_⟩
    norm_num [a, EuclideanSpace.norm_eq, Fin.sum_univ_four]
  intro x hx
  rcases hx with hx | hx
  · exact hint x hx
  · have hs : x - a ∈ G := by
      apply hint
      intro i
      obtain ⟨n, hn⟩ := hx i
      exact ⟨n, by change x i - 1 / 2 = _; rw [hn]; ring⟩
    exact sub_add_cancel x a ▸ G.add_mem hs ha

/-- The sum of the cosine deficits over all unit vectors of the dual lattice. -/
def unitDeficit (z : X) : ℝ :=
  ∑ u ∈ finite_unitDirections.toFinset, cosineDeficit u z

theorem unitDeficit_nonneg (z : X) : 0 ≤ unitDeficit z :=
  Finset.sum_nonneg fun _ _ => cosineDeficit_nonneg _ _

theorem cosineDeficit_add_le (p q z : X) :
    cosineDeficit (p + q) z ≤ 2 * (cosineDeficit p z + cosineDeficit q z) := by
  have ht : ‖phase (p + q) z - 1‖ ≤ ‖phase p z - 1‖ + ‖phase q z - 1‖ := by
    rw [phase_add, show phase p z * phase q z - 1 =
      (phase p z - 1) * phase q z + (phase q z - 1) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_phase, mul_one]
  have hs := pow_le_pow_left₀ (norm_nonneg _) ht 2
  nlinarith only [hs, norm_phase_sub_one_sq p z, norm_phase_sub_one_sq q z,
    norm_phase_sub_one_sq (p + q) z, sq_nonneg (‖phase p z - 1‖ - ‖phase q z - 1‖)]

/-- Subadditivity up to a constant propagates control from the unit
directions to every dual vector. The constant depends only on that vector. -/
theorem cosineDeficit_le_unitDeficit {p : X} (hp : p ∈ dual) :
    ∃ C : ℝ, 0 < C ∧ ∀ z, cosineDeficit p z ≤ C * unitDeficit z := by
  let G : AddSubgroup X := {
    carrier := {a | ∃ C : ℝ, 0 < C ∧ ∀ z, cosineDeficit a z ≤ C * unitDeficit z}
    zero_mem' := by
      refine ⟨1, one_pos, fun z => ?_⟩
      simpa [cosineDeficit] using unitDeficit_nonneg z
    add_mem' := by
      rintro a b ⟨A, hA, ha⟩ ⟨B, hB, hb⟩
      refine ⟨2 * (A + B), by positivity, fun z => ?_⟩
      rw [mul_assoc, add_mul]
      exact (cosineDeficit_add_le a b z).trans
        (mul_le_mul_of_nonneg_left (add_le_add (ha z) (hb z)) (by norm_num))
    neg_mem' := by
      rintro a ⟨A, hA, ha⟩
      exact ⟨A, hA, fun z => by simpa [cosineDeficit] using ha z⟩ }
  have hG : U ⊆ G := by
    intro u hu
    refine ⟨1, one_pos, fun z => ?_⟩
    rw [one_mul]
    exact Finset.single_le_sum (f := fun v => cosineDeficit v z)
      (fun _ _ => cosineDeficit_nonneg _ _) (finite_unitDirections.mem_toFinset.mpr hu)
  exact dual_subset_of_unitDirections G hG hp

/-- The phase cost `T` for a Fourier weight `W`, in the sum-of-integrals
form of the paper. -/
def totalPhaseCost (γ : Measure X) (W : X → ℝ) : ℝ :=
  ∑ u ∈ finite_unitDirections.toFinset, phaseCost γ W u

theorem totalPhaseCost_eq_integral {W : X → ℝ} (hW : Integrable W γ) :
    totalPhaseCost γ W = ∫ z, unitDeficit z * W z ∂γ := by
  simp only [totalPhaseCost, phaseCost, unitDeficit, Finset.sum_mul]
  rw [integral_finsetSum _ (fun u _ => integrable_cosineDeficit_mul hW u)]

theorem integrable_unitDeficit_mul {W : X → ℝ} (hW : Integrable W γ) :
    Integrable (fun z => unitDeficit z * W z) γ := by
  simp only [unitDeficit, Finset.sum_mul]
  exact integrable_finsetSum _ fun u _ => integrable_cosineDeficit_mul hW u

theorem totalPhaseCost_nonneg {W : X → ℝ} (hW : ∀ z, 0 ≤ W z) :
    0 ≤ totalPhaseCost γ W :=
  Finset.sum_nonneg fun u _ => integral_nonneg fun z =>
    mul_nonneg (cosineDeficit_nonneg u z) (hW z)

/-- The Schwartz version of (4), for an even test with real transform `W`. -/
theorem Pair.totalPhaseCost_eq (H : Pair γ ν) (f : SchwartzMap X ℂ)
    (hf : Function.Even f) {W : X → ℝ} (hW : ∀ z, 𝓕 f z = (W z : ℂ)) :
    (totalPhaseCost γ W : ℂ) = (rho : ℂ) * ∑ u ∈ finite_unitDirections.toFinset,
      (shiftIntegral ν f 0 - shiftIntegral ν f u) := by
  rw [totalPhaseCost, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [H.evenDifference_eq f hf, phaseCost, ← integral_complex_ofReal]
  simp only [hW, Complex.ofReal_mul]

/-! ## The uniform estimate for Schwartz tests -/

theorem schwartz_le_phaseWeight (g : SchwartzMap X ℂ) :
    ∃ A : ℝ, 0 < A ∧ ∀ z, ‖g z‖ ≤ A * phaseWeight z := by
  let S := (Finset.Iic ((10, 0) : ℕ × ℕ)).sup
    (fun m => SchwartzMap.seminorm ℝ (E := X) (F := ℂ) m.1 m.2)
  refine ⟨max 1 (2 ^ 10 * S g), lt_of_lt_of_le one_pos (le_max_left _ _), fun z => ?_⟩
  rw [phaseWeight, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  have hs := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (10, 0))
    (k := 10) (n := 0) le_rfl le_rfl g z
  rw [norm_iteratedFDeriv_zero] at hs
  exact hs.trans (le_max_right _ _)

/-- A direction and a Schwartz test fix the comparison constant independently
of the measure. Only the lower bound on the integrable weight is needed. -/
theorem phaseCost_le_total (g : SchwartzMap X ℂ) {p : X} (hp : p ∈ dual)
    {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {γ : Measure X}, TB γ → ∀ {W : X → ℝ}, Integrable W γ →
      (∀ z, c * phaseWeight z ≤ W z) →
      phaseCost γ (fun z => ‖g z‖) p ≤ C * totalPhaseCost γ W := by
  obtain ⟨A, hA, ha⟩ := schwartz_le_phaseWeight g
  obtain ⟨B, hB, hb⟩ := cosineDeficit_le_unitDeficit hp
  refine ⟨A * B / c, by positivity, ?_⟩
  intro γ hγ W hW hlow
  rw [phaseCost, totalPhaseCost_eq_integral hW, ← integral_const_mul]
  refine integral_mono (integrable_cosineDeficit_mul (hγ.integrable_schwartz g).norm p)
    ((integrable_unitDeficit_mul hW).const_mul _) ?_
  intro z
  have hu := unitDeficit_nonneg z
  calc
    cosineDeficit p z * ‖g z‖ ≤ B * unitDeficit z * (A * phaseWeight z) :=
      mul_le_mul (hb z) (ha z) (norm_nonneg _) (by positivity)
    _ = A * B / c * (unitDeficit z * (c * phaseWeight z)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hlow z) hu)
      (by positivity)

/-- Equation (5) for any integrable Fourier weight with the stated lower
decay bound. The constant depends only on `f`, `p`, `q` and `c`. -/
theorem secondDifference_le_total (f : SchwartzMap X ℂ) {p q : X}
    (hp : p ∈ dual) (hq : q ∈ dual) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {γ ν : Measure X}, Pair γ ν → ∀ {W : X → ℝ}, Integrable W γ →
      (∀ z, c * phaseWeight z ≤ W z) →
      ‖shiftIntegral ν f (p + q) - shiftIntegral ν f p -
        shiftIntegral ν f q + shiftIntegral ν f 0‖ ≤ C * totalPhaseCost γ W := by
  obtain ⟨A, hA, ha⟩ := phaseCost_le_total (𝓕 f) hp hc
  obtain ⟨B, hB, hb⟩ := phaseCost_le_total (𝓕 f) hq hc
  refine ⟨2 * (A + B), by positivity, ?_⟩
  intro γ ν H W hW hlow
  have h := (H.secondDifference_le_cost f p q).trans
    (add_le_add (ha H.tbγ hW hlow) (hb H.tbγ hW hlow))
  unfold rho at h
  linarith

/-- The first difference is controlled by the same phase cost for even tests. -/
theorem evenDifference_le_total (f : SchwartzMap X ℂ) (hf : Function.Even f)
    {p : X} (hp : p ∈ dual) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {γ ν : Measure X}, Pair γ ν → ∀ {W : X → ℝ}, Integrable W γ →
      (∀ z, c * phaseWeight z ≤ W z) →
      ‖shiftIntegral ν f p - shiftIntegral ν f 0‖ ≤ C * totalPhaseCost γ W := by
  obtain ⟨A, hA, ha⟩ := phaseCost_le_total (𝓕 f) hp hc
  refine ⟨2 * A, by positivity, ?_⟩
  intro γ ν H W hW hlow
  have h := (H.evenDifference_le_cost f hf p).trans (ha H.tbγ hW hlow)
  unfold rho at h
  linarith

/-- Equation (5) with the fixed weight `phaseWeight`, uniformly over all pairs. -/
theorem secondDifference (f : SchwartzMap X ℂ) {p q : X} (hp : p ∈ dual) (hq : q ∈ dual) :
    ∃ C : ℝ, 0 < C ∧ ∀ {γ ν : Measure X}, Pair γ ν →
      ‖shiftIntegral ν f (p + q) - shiftIntegral ν f p -
        shiftIntegral ν f q + shiftIntegral ν f 0‖ ≤ C * totalPhaseCost γ phaseWeight := by
  obtain ⟨C, hC, h⟩ := secondDifference_le_total f hp hq one_pos
  exact ⟨C, hC, fun H => h H H.tbγ.integrable_phaseWeight (by simp)⟩

/-- The even-test corollary of (5) with the same fixed weight. -/
theorem evenDifference (f : SchwartzMap X ℂ) (hf : Function.Even f) {p : X} (hp : p ∈ dual) :
    ∃ C : ℝ, 0 < C ∧ ∀ {γ ν : Measure X}, Pair γ ν →
      ‖shiftIntegral ν f p - shiftIntegral ν f 0‖ ≤ C * totalPhaseCost γ phaseWeight := by
  obtain ⟨C, hC, h⟩ := evenDifference_le_total f hf hp one_pos
  exact ⟨C, hC, fun H => h H H.tbγ.integrable_phaseWeight (by simp)⟩

end
end Cell
