-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Statements
public import Cell.Volume
public import Cell.Equality

@[expose] public section
namespace Cell
noncomputable section
open MeasureTheory Metric Filter Set
open scoped RealInnerProductSpace FourierTransform Convolution ContDiff Pointwise

/-!
# Interpolation on the checkerboard lattice

The dual cell tiles space up to null sets, so its indicator has Fourier
transform zero at every nonzero point of the checkerboard. Smoothing by
a probability density of radius `1/8` preserves these zeros and the value
of the indicator at the origin. The smoothed test has support in the
closed ball of radius `7/8`, strictly inside the Fourier gap.
-/

private def periods : AddSubgroup X where
  carrier := dual
  add_mem' := add_mem_dual
  zero_mem' := zero_mem_dual
  neg_mem' hp := by simpa using sub_mem_dual zero_mem_dual hp

private theorem fundamentalDomain_V : IsAddFundamentalDomain periods V volume := by
  refine ⟨measurableSet_V.nullMeasurableSet, ?_, ?_⟩
  · filter_upwards [ae_existsUnique_dual_sub_mem_V] with x hx
    obtain ⟨p, hp, _⟩ := hx
    refine ⟨-(⟨p.val, p.property⟩ : periods), ?_⟩
    change -p.val + x ∈ V
    rwa [add_comm, ← sub_eq_add_neg]
  · intro p q hpq
    have hn : ∀ᵐ x : X ∂volume, x ∉ (p +ᵥ V) ∩ (q +ᵥ V) := by
      filter_upwards [ae_existsUnique_dual_sub_mem_V] with x hx
      have hmem (p : periods) (hp : x ∈ p +ᵥ V) : x - p.val ∈ V := by
        rw [mem_vadd_set_iff_neg_vadd_mem] at hp
        change -p.val + x ∈ V at hp
        rwa [sub_eq_add_neg, add_comm]
      exact fun h => hpq (Subtype.ext (congrArg Subtype.val
        (hx.unique (y₁ := ⟨p.val, p.property⟩) (y₂ := ⟨q.val, q.property⟩)
          (hmem p h.1) (hmem q h.2))))
    simpa [ae_iff, AEDisjoint] using hn

/-- Every translate of the dual cell gives the same average of a checkerboard
character. Translating by a half period therefore forces the average to vanish. -/
theorem integral_phase_V_eq_zero {z : X} (hz : z ∈ L) (hne : z ≠ 0) :
    (∫ x in V, phase x z) = 0 := by
  have : Countable periods := countable_dual
  let a := (-1 / (2 * ‖z‖ ^ 2)) • z
  have ha : phase a z = -1 := by
    have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hne
    rw [phase, Real.fourierChar_apply, real_inner_smul_left, real_inner_self_eq_norm_sq,
      show 2 * Real.pi * -(-1 / (2 * ‖z‖ ^ 2) * ‖z‖ ^ 2) = Real.pi by field_simp,
      Complex.exp_pi_mul_I]
  have hp (p : periods) (x : X) : phase (p +ᵥ x) z = phase x z := by
    change phase (p.val + x) z = _
    rw [phase_add, phase_dual p.property hz, one_mul]
  have he : (∫ x in V, phase x z) = - (∫ x in V, phase x z) := by
    calc
      _ = ∫ x in a +ᵥ V, phase x z :=
        fundamentalDomain_V.setIntegral_eq (fundamentalDomain_V.vadd_of_comm a) hp
      _ = phase a z * ∫ x in V, phase x z := by
        rw [← integral_indicator (measurableSet_V.const_vadd a), ← integral_add_left_eq_self _ a,
          ← integral_indicator measurableSet_V, ← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with x
        have hx : a + x ∈ a +ᵥ V ↔ x ∈ V := by
          rw [mem_vadd_set_iff_neg_vadd_mem]
          change -a + (a + x) ∈ V ↔ _
          rw [neg_add_cancel_left]
        by_cases hm : x ∈ V
        · rw [indicator_of_mem (hx.mpr hm), indicator_of_mem hm, phase_add]
        · rw [indicator_of_notMem (mt hx.mp hm), indicator_of_notMem hm, mul_zero]
      _ = _ := by rw [ha, neg_one_mul]
  have h : (2 : ℂ) * (∫ x in V, phase x z) = 0 := by
    rw [two_mul, ← eq_neg_iff_add_eq_zero]
    exact he
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

local notation "𝟙V" => V.indicator (fun _ => (1 : ℂ))

private theorem fourier_indicator_V (z : X) :
    𝓕 (𝟙V) z = ∫ x in V, phase x z := by
  rw [Real.fourier_eq, ← integral_indicator measurableSet_V]
  apply integral_congr_ae
  filter_upwards with x
  change phase x z * (𝟙V) x = _
  by_cases hx : x ∈ V <;> simp [hx]

/-- The cell indicator annihilates every nonzero checkerboard frequency. -/
theorem fourier_indicator_V_eq_zero {z : X} (hz : z ∈ L) (hne : z ≠ 0) :
    𝓕 (𝟙V) z = 0 :=
  (fourier_indicator_V z).trans (integral_phase_V_eq_zero hz hne)

/-! ## Smoothing inside the open unit ball -/

private def bump : ContDiffBump (0 : X) :=
  ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩

private def mollifier : X → ℂ := fun x => bump.normed volume x

private theorem smooth_mollifier : ContDiff ℝ ∞ mollifier :=
  Complex.ofRealCLM.contDiff.comp bump.contDiff_normed

private theorem compact_mollifier : HasCompactSupport mollifier :=
  bump.hasCompactSupport_normed.comp_left (g := Complex.ofReal) (by simp)

private theorem integral_mollifier : (∫ x, mollifier x) = 1 := by
  unfold mollifier
  rw [integral_complex_ofReal, bump.integral_normed, Complex.ofReal_one]

private theorem norm_lt_of_mollifier_ne_zero {x : X} (hx : mollifier x ≠ 0) :
    ‖x‖ < 1 / 8 := by
  have h : x ∈ Function.support (bump.normed volume) := by
    simpa [mollifier] using hx
  rw [bump.support_normed_eq, mem_ball, dist_zero_right] at h
  exact h

private theorem integrable_indicator_V : Integrable (𝟙V) :=
  (integrable_indicator_iff measurableSet_V).mpr
    (integrableOn_const isCompact_V.measure_lt_top.ne)

private def smoothCell : SchwartzMap X ℂ :=
  let hV : HasCompactSupport (𝟙V) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_V support_indicator_subset
  let m := ContinuousLinearMap.mul ℝ ℂ
  (hV.convolution (μ := volume) m compact_mollifier).toSchwartzMap
    (compact_mollifier.contDiff_convolution_right m integrable_indicator_V.locallyIntegrable
      smooth_mollifier)

private theorem smoothCell_apply (x : X) :
    smoothCell x = ∫ y, (𝟙V) y * mollifier (x - y) := rfl

private theorem fourier_smoothCell (z : X) :
    𝓕 smoothCell z = 𝓕 (𝟙V) z * 𝓕 mollifier z := by
  rw [SchwartzMap.fourier_coe]
  exact Real.fourier_mul_convolution_eq integrable_indicator_V
    (smooth_mollifier.continuous.integrable_of_hasCompactSupport compact_mollifier) z

private theorem smoothCell_zero : smoothCell 0 = 1 := by
  refine Eq.trans ?_ integral_mollifier
  rw [smoothCell_apply, ← integral_neg_eq_self mollifier volume]
  apply integral_congr_ae
  filter_upwards with y
  rw [zero_sub]
  by_cases hy : mollifier (-y) = 0
  · rw [hy, mul_zero]
  have hnorm := norm_lt_of_mollifier_ne_zero hy
  rw [norm_neg] at hnorm
  have hv : y ∈ V := by
    refine mem_V_iff_inner_le.mpr fun u hu => (real_inner_le_norm y u).trans ?_
    rw [hu.2, mul_one]
    linarith
  rw [indicator_of_mem hv, one_mul]

private theorem fourier_smoothCell_zero : 𝓕 smoothCell 0 = (rho : ℂ) := by
  rw [fourier_smoothCell, fourier_indicator_V, Real.fourier_eq]
  change (∫ x in V, phase x 0) * (∫ x, phase x 0 * mollifier x) = _
  simp [phase, integral_mollifier, volume_V, Complex.real_smul]

private theorem support_smoothCell : Function.support smoothCell ⊆ closedBall 0 (7 / 8) := by
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  by_contra! h
  apply hx
  rw [smoothCell_apply]
  have he (y : X) : (𝟙V) y * mollifier (x - y) = 0 := by
    by_cases hy : y ∈ V
    · by_cases hb : mollifier (x - y) = 0
      · rw [hb, mul_zero]
      have hV : ‖y‖ ≤ 3 / 4 := by nlinarith [norm_sq_le_half_of_mem_V hy]
      have ht : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by simpa using norm_add_le (x - y) y
      linarith [norm_lt_of_mollifier_ne_zero hb]
    · rw [indicator_of_notMem hy, zero_mul]
  simp [he]

/-- A test in the open unit ball whose Fourier transform takes the value
one at the origin and zero at all other points of the checkerboard. -/
theorem interpolation :
    ∃ f : SchwartzMap X ℂ, TestsIn (ball 0 1) f ∧ f 0 = 2 ∧ 𝓕 f 0 = 1 ∧
      ∀ z ∈ L, z ≠ 0 → 𝓕 f z = 0 := by
  refine ⟨(2 : ℂ) • smoothCell, ?_, ?_, ?_, ?_⟩
  · have hs : Function.support (⇑((2 : ℂ) • smoothCell)) ⊆ closedBall 0 (7 / 8) := by
      intro x hx
      apply support_smoothCell
      exact fun h => hx (by simp [h])
    exact ⟨HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hs,
      (closure_minimal hs isClosed_closedBall).trans
        (closedBall_subset_ball (by norm_num))⟩
  · simp [smoothCell_zero]
  · rw [FourierTransform.fourier_smul, smul_apply, smul_eq_mul, fourier_smoothCell_zero]
    norm_num [rho]
  · intro z hz hne
    rw [FourierTransform.fourier_smul, smul_apply, smul_eq_mul, fourier_smoothCell,
      fourier_indicator_V_eq_zero hz hne, zero_mul, mul_zero]

end
end Cell
