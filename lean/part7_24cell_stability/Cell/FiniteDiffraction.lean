-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Statements
public import Cell.Fourier
public import Cell.Vague

@[expose] public section
namespace Cell
noncomputable section

open MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace FourierTransform ENNReal ComplexConjugate

/-!
# Diffraction in a finite window

The Fourier transform of the difference measure of a finite measure has
density equal to the squared modulus of its Fourier integral. For a ball
window the two factors of `rho` come from the autocorrelation normalization
and the convention in `FourierPair`.
-/

private theorem continuous_phase_comp {α : Type*} [TopologicalSpace α] {x ξ : α → X}
    (hx : Continuous x) (hξ : Continuous ξ) : Continuous fun t => phase (x t) (ξ t) := by
  simp only [phase, Real.fourierChar_apply]
  fun_prop

private theorem continuous_integral_phase (m : Measure X) [IsFiniteMeasure m] :
    Continuous fun ξ => ∫ x, phase x ξ ∂m := by
  refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) (fun ξ => ?_)
    (fun ξ => ?_) (integrable_const 1) ?_
  · exact (continuous_phase_comp continuous_id continuous_const).aestronglyMeasurable
  · exact Eventually.of_forall fun x => (norm_phase x ξ).le
  · exact Eventually.of_forall fun x => continuous_phase_comp continuous_const continuous_id

/-- A difference of two points contributes a character times its conjugate. -/
theorem integral_phase_sub (m : Measure X) [IsFiniteMeasure m] (ξ : X) :
    (∫ p : X × X, phase (p.1 - p.2) ξ ∂m.prod m) =
      ((‖∫ x, phase x ξ ∂m‖ ^ 2 : ℝ) : ℂ) := by
  simp only [sub_eq_add_neg, phase_add, phase_neg]
  rw [integral_prod_mul (fun x => phase x ξ) (fun y => conj (phase y ξ)),
    integral_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Fourier testing of the difference measure of any finite positive measure. -/
theorem integral_fourier_sub (m : Measure X) [IsFiniteMeasure m] (f : SchwartzMap X ℂ) :
    (∫ p : X × X, 𝓕 f (p.1 - p.2) ∂m.prod m) =
      ∫ ξ, ‖∫ x, phase x ξ ∂m‖ ^ 2 • f ξ := by
  let F : X × X → X → ℂ := fun p ξ => phase (p.1 - p.2) ξ * f ξ
  have hc : Continuous (Function.uncurry F) :=
    (continuous_phase_comp (continuous_fst.fst.sub continuous_fst.snd) continuous_snd).mul
      (f.continuous.comp continuous_snd)
  have hi : Integrable (Function.uncurry F) ((m.prod m).prod volume) := by
    have hf : Integrable f volume := f.integrable
    refine (hf.comp_snd (m.prod m)).mono hc.aestronglyMeasurable ?_
    filter_upwards with p
    simp [Function.uncurry, F]
  have hF (p : X × X) : 𝓕 f (p.1 - p.2) = ∫ ξ, F p ξ := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    apply integral_congr_ae
    filter_upwards with ξ
    change phase ξ (p.1 - p.2) * f ξ = phase (p.1 - p.2) ξ * f ξ
    simp only [phase, real_inner_comm ξ]
  simp only [hF]
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards with ξ
  unfold F
  rw [integral_mul_const, integral_phase_sub, Complex.real_smul]

/-- The squared Fourier amplitude in the ball, normalized by its volume and
the square of the reference density. -/
def diffractionDensity (μ : Measure X) (a : X) (r : ℝ) (ξ : X) : ℝ :=
  ‖∫ x in closedBall a r, phase x ξ ∂μ‖ ^ 2 / (rho ^ 2 * vol r)

theorem diffractionDensity_nonneg (μ : Measure X) (a : X) (r : ℝ) (ξ : X) :
    0 ≤ diffractionDensity μ a r ξ := by
  have hv : 0 ≤ vol r := measureReal_nonneg
  unfold diffractionDensity
  positivity

/-- Positive diffraction measure associated to a single ball. -/
def finiteDiffraction (μ : Measure X) (a : X) (r : ℝ) : Measure X :=
  volume.withDensity fun ξ => ENNReal.ofReal (diffractionDensity μ a r ξ)

variable (μ : Measure X) [IsFiniteMeasureOnCompacts μ] (a : X) (r : ℝ)

theorem continuous_diffractionDensity : Continuous (diffractionDensity μ a r) := by
  let m := μ.restrict (closedBall a r)
  have : IsFiniteMeasure m :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  exact ((continuous_integral_phase m).norm.pow 2).div_const _

theorem finiteDiffraction_finiteOnCompacts :
    IsFiniteMeasureOnCompacts (finiteDiffraction μ a r) := by
  constructor
  intro K hK
  have hi := (continuous_diffractionDensity μ a r).continuousOn.integrableOn_compact
    (μ := volume) hK
  rw [finiteDiffraction, withDensity_apply _ hK.measurableSet,
    ← ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall (diffractionDensity_nonneg μ a r))]
  exact ENNReal.ofReal_lt_top

/-- Integrating against finite-window diffraction amounts to weighting by the
normalized squared amplitude. -/
theorem integral_finiteDiffraction {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : X → F) :
    (∫ ξ, f ξ ∂finiteDiffraction μ a r) = ∫ ξ, diffractionDensity μ a r ξ • f ξ := by
  rw [finiteDiffraction, integral_withDensity_eq_integral_toReal_smul
    (continuous_diffractionDensity μ a r).measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (diffractionDensity_nonneg μ a r _)]

/-- The normalized Fourier identity also holds when the window has zero volume. -/
theorem fourierPair_finiteDiffraction :
    FourierPair (autocorr μ a r) (finiteDiffraction μ a r) := by
  intro f
  have hr : 0 < rho := by norm_num [rho]
  have hv : 0 ≤ vol r := measureReal_nonneg
  have : IsFiniteMeasure (μ.restrict (closedBall a r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  have hd : Measurable (fun p : X × X => p.1 - p.2) := measurable_fst.sub measurable_snd
  unfold autocorr
  dsimp only
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    integral_map hd.aemeasurable (𝓕 f).continuous.aestronglyMeasurable,
    integral_fourier_sub, integral_finiteDiffraction, ← Complex.real_smul,
    ← integral_smul, ← integral_smul]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [smul_smul, smul_smul, diffractionDensity, sq rho, mul_assoc rho rho,
    mul_comm rho (rho * vol r), div_mul_eq_div_div, mul_div_cancel₀ _ hr.ne', div_eq_inv_mul]

/-- Each finite window of a translation-bounded measure admits a positive,
locally finite diffraction measure. -/
theorem finite_diffraction (μ : Measure X) (hμ : TB μ) (a : X) (r : ℝ) :
    ∃ ν : Measure X, IsFiniteMeasureOnCompacts ν ∧ FourierPair (autocorr μ a r) ν := by
  let := hμ.locallyFinite
  exact ⟨finiteDiffraction μ a r, finiteDiffraction_finiteOnCompacts μ a r,
    fourierPair_finiteDiffraction μ a r⟩

end
end Cell
