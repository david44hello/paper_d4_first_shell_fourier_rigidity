-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.CenteredSmall
public import ShellRigidity.CutoffLimit
public import ShellRigidity.FilterDistance
public import ShellRigidity.KernelTheorem
public import ShellRigidity.IsolatedField
public import ShellRigidity.Isolator
public import ShellRigidity.CheckerMass
public import ShellRigidity.SharpMixture
public import ShellRigidity.MeasurableChecker

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell MeasureTheory Filter FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

/-! # The sharp inequality from the uniform field theorem

The same constant works for every smooth extension. This allows us to test
the *same* projection with cutoffs converging to the closed ball. Its boundedness
comes from the isolation of the sphere in the allowed set. -/

theorem multiplier_limit {P : Measure CountingMeasure} {η : Measure E4}
    {J : Measure Sample} {h : ℝ → ℝ} {A : Set ℝ}
    (hp : StationaryUnitGapLaw P) (hη : IsDiffraction P η) (hj : joint P J)
    (ha : admissible h) (hz : ∀ s ∈ A, h (1 - s/2) = 0) (hr : restrictedRadii η A)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ᵐ ω ∂J, |ω.2 0| ≤ C) :
    ∃ B : ℕ → 𝓢(E4, ℂ), (∀ n, multiplier h (B n)) ∧
      Tendsto (fun n => centered (B n) J) atTop (𝓝 0) := by
  obtain ⟨g,hg,hgs,hg0⟩ := gap_probe
  obtain ⟨b,hb'⟩ := extension_exists ha
  obtain ⟨B,hB,ht⟩ := cutoff_limit hp hη hr ha hz hb' hg hgs hg0
  let G : 𝓢(E4, ℂ) := (24 : ℂ) • g
  have he (x : E4) : G x = 24 * g x := rfl
  have hG : probe G := by
    refine ⟨?_, fun x => ?_⟩
    · change HasCompactSupport (fun x => (24:ℂ) * g x)
      exact hg.1.mul_left
    · simp only [he, (hg.2 x).1, (hg.2 x).2, Complex.mul_im]
      norm_num
  have hs : tsupport G ⊆ Metric.ball (0:E4) 1 := by
    refine Set.Subset.trans (closure_mono ?_) hgs
    intro x hx
    exact fun hzero => hx (by rw [he, hzero, mul_zero])
  have hzero : ∀ᵐ ω ∂J, filtered G ω.1 0 = 24 := by
    have hX : ∀ᵐ X ∂J.map Prod.fst, X.TranslationBounded ∧ X.UnitGap := hj.2.1.symm ▸ hp.2.1
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hX] with ω hω
    rw [gap_filter hG hs hω.2, he, hg0, mul_one]
    norm_num
  haveI := hj.1
  have hdist (n : ℕ) := joint_distance hp hη hj (multiplier_probe (hB n)) hG
  have heq (n : ℕ) : (fun ω : Sample => (filtered (B n) ω.1 0 - filtered G ω.1 0)^2) =ᵐ[J]
      fun ω => (filtered (B n) ω.1 0 - 24)^2 := hzero.mono fun ω hw => by simp only [hw]
  refine ⟨B,hB,centered_small hc hb (fun n => (hdist n).1.congr (heq n)) ?_⟩
  apply ht.congr'
  exact Eventually.of_forall fun n =>
    (hdist n).2.symm.trans (integral_congr_ae (heq n))

theorem strict_of_correlation (hf : UniformCorrelation) : StrictBound := by
  rintro P η A ⟨hp,hn,hη⟩ ha hr
  by_contra! hm
  obtain ⟨h, hh, hz⟩ := kernel_exists ha
  obtain ⟨ε,hε,_,hu⟩ := hf h hh
  let S : Set E4 := Metric.sphere (0:E4) 1
  have hs : selection S := by
    refine ⟨Metric.isClosed_sphere.measurableSet, Set.Subset.rfl, ?_⟩
    intro x
    simp [S, Metric.mem_sphere]
  have hm' : 24 ≤ η.real S := hm
  have hlow : 24 - ε ≤ η.real S := by linarith
  obtain ⟨B,hB⟩ := extension_exists hh
  obtain ⟨J,hj⟩ := ((hu B hB).2 P η S hp hn hη hs hlow).1
  obtain ⟨g,hg,he⟩ := isolating_probe hp hη ha hr
  obtain ⟨C,hc,hb⟩ := bounded_projection hp hη hj hg he
  obtain ⟨F,hF,ht⟩ := multiplier_limit hp hη hj.1 hh hz hr hc hb
  have hle : ε * η.real S ≤ 0 := ge_of_tendsto ht (Eventually.of_forall fun n =>
    ((hu _ (hF n)).2 P η S hp hn hη hs hlow).2 J hj)
  exact (mul_pos hε (show 0 < η.real S by linarith)).not_ge hle

theorem sharp_of_correlation (hf : UniformCorrelation) : SharpBound :=
  sharp_of_strict checker_measurable checker_mass (strict_of_correlation hf)

theorem quantitative_of_correlation (hc : CompactDiffractions) (hf : UniformCorrelation) :
    Quantitative :=
  quantitative_of_strict hc (strict_of_correlation hf)

end ShellRigidity
