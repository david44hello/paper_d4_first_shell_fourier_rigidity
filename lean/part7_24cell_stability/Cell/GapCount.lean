-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Statements
public import Cell.Fourier
public import Cell.PhaseKernel
public import Cell.Diffraction

@[expose] public section
namespace Cell
open MeasureTheory Metric Set Filter
open scoped FourierTransform ENNReal
noncomputable section

/-! # Uniform local mass from the open unit gap -/

variable {μ : Measure X}

private theorem fourier_twice (ψ : SchwartzMap X ℂ) (ξ : X) :
    𝓕 (𝓕 ψ) ξ = ψ (-ξ) := by
  conv_lhs =>
    rw [SchwartzMap.fourier_coe, ← neg_neg ξ, ← Real.fourierInv_eq_fourier_neg,
      ← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]

/-- The gap makes convolution with the Fourier transform of any test in the
open unit ball constant. Reflection of the test gives the order `x - y`. -/
theorem Gap.convolution (hg : Gap μ) {ψ : SchwartzMap X ℂ}
    (hψ : TestsIn (ball 0 1) ψ) (x : X) :
    (∫ y, 𝓕 ψ (x - y) ∂μ) = (rho : ℂ) * ψ 0 := by
  let g := 𝓕 (shiftTest (𝓕 ψ) (-x))
  have he (ξ : X) : g ξ = phase (-x) ξ * ψ (-ξ) := by
    unfold g
    rw [fourier_shiftTest, fourier_twice]
  have hs : tsupport g ⊆ (fun ξ : X => -ξ) ⁻¹' tsupport ψ := by
    apply closure_minimal _ ((isClosed_tsupport _).preimage continuous_neg)
    intro ξ hξ
    exact subset_closure (show -ξ ∈ Function.support ψ from
      fun hz => hξ (by rw [he, hz, mul_zero]))
  have hb : tsupport g ⊆ ball 0 1 := by
    intro ξ hξ
    simpa only [mem_ball, dist_zero_right, norm_neg] using
      (hψ.2 (show -ξ ∈ tsupport ψ from hs hξ))
  have hc : HasCompactSupport g :=
    (isCompact_closedBall (0 : X) 1).of_isClosed_subset (isClosed_tsupport _)
      (hb.trans ball_subset_closedBall)
  have hf (y : X) : 𝓕 g y = 𝓕 ψ (x - y) := by
    unfold g
    rw [fourier_twice, shiftTest_apply, neg_sub_neg]
  have h0 : g 0 = ψ 0 := by simp [he, phase]
  simpa only [hf, h0] using hg g ⟨hc, hb⟩

/-- The closed support of the bump lies strictly inside the gap. -/
theorem PhaseBump.testsIn (b : PhaseBump) : TestsIn (ball 0 1) b.test := by
  have hs : tsupport b.test ⊆ closedBall 0 (1 / 8) := by
    apply closure_minimal _ isClosed_closedBall
    intro ξ hξ
    rw [mem_closedBall, dist_zero_right]
    exact le_of_not_gt fun h => hξ (b.support ξ h)
  exact ⟨(isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans (closedBall_subset_ball (by norm_num))⟩

/-- A single positive minimum works for every center and every measure. -/
theorem PhaseBump.fourier_lower (b : PhaseBump) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ closedBall (0 : X) 1, c ≤ ‖𝓕 b.test z‖ := by
  obtain ⟨w, hw, hmin⟩ := (isCompact_closedBall (0 : X) 1).exists_isMinOn
    ⟨0, mem_closedBall_self zero_le_one⟩ (𝓕 b.test).continuous.norm.continuousOn
  exact ⟨_, b.fourier_pos w hw, fun _ hz => hmin hz⟩

/-- Fourier positivity and normalization give the same real integral at every center. -/
theorem Gap.integral_fourier_norm (hg : Gap μ) (b : PhaseBump) (x : X) :
    (∫ y, ‖𝓕 b.test (x - y)‖ ∂μ) = rho := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp only [← b.fourier_nonneg, hg.convolution b.testsIn, b.normalized, mul_one]

/-- The gap alone bounds the mass of every closed unit ball. The nonzero
convolution value guarantees integrability even before local finiteness is known. -/
theorem uniform_mass_of_gap :
    ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ μ : Measure X, Gap μ → ∀ x : X, μ (closedBall x 1) ≤ M := by
  let b := PhaseBump.ofAutocorrelation
  obtain ⟨c, hc, hmin⟩ := b.fourier_lower
  refine ⟨ENNReal.ofReal (rho / c), ENNReal.ofReal_ne_top, ?_⟩
  intro μ hg x
  have he := hg.integral_fourier_norm b x
  have hi : Integrable (fun y => ‖𝓕 b.test (x - y)‖) μ := by
    by_contra hn
    rw [integral_undef hn] at he
    norm_num [rho] at he
  calc
    μ (closedBall x 1) = ∫⁻ _ in closedBall x 1, (1 : ℝ≥0∞) ∂μ := by
      rw [setLIntegral_const, one_mul]
    _ ≤ ∫⁻ y in closedBall x 1, ENNReal.ofReal (‖𝓕 b.test (x - y)‖ / c) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      rw [le_div_iff₀ hc, one_mul]
      apply hmin
      rwa [mem_closedBall, dist_zero_right, ← dist_eq_norm, dist_comm, ← mem_closedBall]
    _ ≤ ∫⁻ y, ENNReal.ofReal (‖𝓕 b.test (x - y)‖ / c) ∂μ := setLIntegral_le_lintegral _ _
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hi.div_const c)
        (Eventually.of_forall fun y => div_nonneg (norm_nonneg _) hc.le),
        integral_div, he]

/-- The local count bound is independent of the configuration. -/
theorem gapCount : GapCount := by
  obtain ⟨M, hM, h⟩ := uniform_mass_of_gap
  exact ⟨M, hM, fun μ _ => h μ⟩

end
end Cell
