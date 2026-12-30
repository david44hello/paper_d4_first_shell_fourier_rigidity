-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Filters
public import ShellRigidity.ProfileBasic
public import ShellRigidity.CubeCount

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FirstShell.UnitGapBasics FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

set_option maxHeartbeats 800000 in
theorem spectral_mean : SpectralMean := by
  intro P η g _ hη hg
  let f : E4 → ℝ := fun u => ((𝓕 g) u).re
  have hf : Continuous f := Complex.continuous_re.comp (𝓕 g).continuous
  have hi : Integrable f (autocorr P) := (hη g).2.1.re
  have hm : AEMeasurable pairDiffMeasure P :=
    measurable_pairDiffMeasure.aemeasurable
  have hfin : (∫⁻ X, ∫⁻ u, ‖f u‖ₑ ∂pairDiffMeasure X ∂P) < ⊤ := by
    rw [← Measure.lintegral_bind hm hf.measurable.enorm.aemeasurable]
    exact hi.hasFiniteIntegral
  have hae : ∀ᵐ X ∂P, Integrable f (pairDiffMeasure X) :=
    (ae_lt_top'
      ((Measure.measurable_lintegral hf.measurable.enorm).comp_aemeasurable hm)
      hfin.ne).mono fun X hX => ⟨hf.aestronglyMeasurable, hX⟩
  have houter : Integrable (fun X => ∫ u, f u ∂pairDiffMeasure X) P := by
    let pos (k : E4 → ℝ) (X : CountingMeasure) :=
      (∫⁻ u, ENNReal.ofReal (k u) ∂pairDiffMeasure X).toReal
    have hpos (k : E4 → ℝ) (hk : Measurable k) (hle : ∀ u, k u ≤ ‖f u‖) :
        Integrable (pos k) P := by
      have hmk : Measurable (fun u => ENNReal.ofReal (k u)) :=
        ENNReal.measurable_ofReal.comp hk
      have hp : Measurable (pos k) :=
        ENNReal.measurable_toReal.comp
          ((Measure.measurable_lintegral hmk).comp measurable_pairDiffMeasure)
      refine ⟨hp.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      refine lt_of_le_of_lt ?_ hfin
      refine lintegral_mono fun X => ?_
      dsimp only [pos]
      rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
        Real.norm_of_nonneg ENNReal.toReal_nonneg]
      refine le_trans ENNReal.ofReal_toReal_le ?_
      refine lintegral_mono fun u => ?_
      rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
      exact ENNReal.ofReal_le_ofReal (hle u)
    have hp := hpos f hf.measurable fun u => by
      rw [Real.norm_eq_abs]
      exact le_abs_self _
    have hn := hpos (fun u => -f u) hf.measurable.neg fun u => by
      rw [Real.norm_eq_abs]
      exact neg_le_abs _
    refine (hp.sub hn).congr ?_
    exact hae.mono fun X hX =>
      (integral_eq_lintegral_pos_part_sub_lintegral_neg_part hX).symm
  have hsample : sampleSum g =ᵐ[P]
      fun X => 4 * ∫ u, f u ∂pairDiffMeasure X := by
    filter_upwards [hae] with X hX
    let S : Set E4 := {p | p ∈ unitCube ∧ X.mult p ≠ 0}
    let T : Set E4 := {q | X.mult q ≠ 0}
    let ν (p : E4) : Measure E4 :=
      Measure.sum fun q : T =>
        (X.mult q.1 : ℝ≥0∞) • Measure.dirac (p - q.1)
    let μ (p : S) : Measure E4 :=
      (X.mult p.1 : ℝ≥0∞) • ν p.1
    let a (p : E4) : ℝ :=
      if p ∈ unitCube then 2 * (X.mult p : ℝ) * filtered g X p else 0
    have ha : Function.support a ⊆ S := by
      intro p hp
      change a p ≠ 0 at hp
      change p ∈ unitCube ∧ X.mult p ≠ 0
      constructor
      · by_contra h
        exact hp (by simp [a, h])
      · intro h
        exact hp (by simp [a, h])
    change Integrable f (Measure.sum μ) at hX
    change (∑' p : E4, a p) = 4 * ∫ u, f u ∂(Measure.sum μ)
    rw [← tsum_subtype_eq_of_support_subset ha, integral_sum_measure hX,
      ← tsum_mul_left]
    refine tsum_congr fun p => ?_
    have hpS : p.1 ∈ unitCube ∧ X.mult p.1 ≠ 0 := p.2
    have hp : Integrable f ((X.mult p.1 : ℝ≥0∞) • ν p.1) :=
      hX.mono_measure (Measure.le_sum μ p)
    have hp0 : (X.mult p.1 : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast hpS.2
    have hν : Integrable f (ν p.1) :=
      (integrable_smul_measure hp0 (ENNReal.natCast_ne_top _)).mp hp
    have hfiltered : filtered g X p.1 = 2 * ∫ u, f u ∂(ν p.1) := by
      let b (q : E4) : ℝ :=
        2 * (X.mult q : ℝ) * ((𝓕⁻ g) (p.1 - q)).re
      have hb : Function.support b ⊆ T := by
        intro q hq
        change X.mult q ≠ 0
        intro h
        exact hq (by simp [b, h])
      change (∑' q : E4, b q) = 2 * ∫ u, f u ∂(ν p.1)
      unfold ν at hν ⊢
      rw [← tsum_subtype_eq_of_support_subset hb, integral_sum_measure hν,
        ← tsum_mul_left]
      refine tsum_congr fun q => ?_
      rw [integral_smul_measure, ENNReal.toReal_natCast, smul_eq_mul,
        integral_dirac' _ _ hf.stronglyMeasurable]
      dsimp only [b, f]
      rw [(probe_fourier hg (p.1 - q.1)).1, mul_assoc]
    dsimp only [a, μ]
    rw [if_pos hpS.1, hfiltered, integral_smul_measure, ENNReal.toReal_natCast,
      smul_eq_mul]
    ring
  refine ⟨(houter.const_mul (4 : ℝ)).congr hsample.symm, ?_⟩
  have hcast (X : CountingMeasure) :
      (∫ u, (𝓕 g) u ∂pairDiffMeasure X) =
        ((∫ u, f u ∂pairDiffMeasure X : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    apply Complex.ext
    · rfl
    · exact (probe_fourier hg u).2.2
  have hre : (∫ ξ, (g ξ).re ∂η) = (∫ ξ, g ξ ∂η).re :=
    Complex.reCLM.integral_comp_comm (hη g).1
  rw [integral_congr_ae hsample, integral_const_mul, hre, (hη g).2.2,
    pair_bind (f := 𝓕 g) (hη g).2.1]
  simp_rw [hcast]
  rw [integral_complex_ofReal, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_mul, Complex.ofReal_re]

end ShellRigidity
