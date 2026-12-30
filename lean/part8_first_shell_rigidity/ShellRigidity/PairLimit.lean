-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Filters
public import ShellRigidity.Isometry
public import ShellRigidity.ProbeConstant
public import ShellRigidity.Normalize
public import ShellRigidity.FilterOps
public import ShellRigidity.FilterDistance
public import ShellRigidity.ProjectionMoment
public import ShellRigidity.ProbeCross

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FirstShell.UnitGapBasics FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem pair_limit {P : Measure CountingMeasure} {η : Measure E4}
    {J : Measure Sample} (hp : StationaryUnitGapLaw P) (hη : IsDiffraction P η)
    (hj : joint P J) (hi : Integrable (fun ω => ω.2 0 ^ 2) J)
    {B : 𝓢(E4, ℂ)} (hb : probe B)
    (g : ℕ → 𝓢(E4, ℂ)) (hg : ∀ n, probe (g n))
    (h1 : ∀ n ξ, ξ ∈ tsupport (g n) → B ξ = 1)
    (hi' : ∀ n, Integrable (fun ω : Sample => (filtered (g n) ω.1 0 - ω.2 0) ^ 2) J)
    (ht : Tendsto (fun n => ∫ ω, (filtered (g n) ω.1 0 - ω.2 0) ^ 2 ∂J)
      atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ξ, (g n ξ).re ∂η) atTop
      (𝓝 (∫ ω, filtered B ω.1 0 * ω.2 0 ∂J)) := by
  haveI : IsProbabilityMeasure J := hj.1
  let b (ω : Sample) : ℝ := filtered B ω.1 0
  let f (n : ℕ) (ω : Sample) : ℝ := filtered (g n) ω.1 0
  let u (ω : Sample) : ℝ := ω.2 0
  have hm : AEMeasurable (Prod.fst : Sample → CountingMeasure) J :=
    measurable_fst.aemeasurable
  have hcross (n : ℕ) :
      Integrable (fun ω => b ω * f n ω) J ∧
      (∫ ω, b ω * f n ω ∂J) = ∫ ξ, (g n ξ).re ∂η := by
    obtain ⟨hiP, he⟩ := filtered_cross hp hη hb (hg n) (h1 n)
    rw [← hj.2.1] at hiP he
    exact ⟨(integrable_map_measure hiP.aestronglyMeasurable hm).mp hiP,
      (integral_map hm hiP.aestronglyMeasurable).symm.trans he⟩
  obtain ⟨C, _, hC⟩ := filter_bound hb
  have hbound : ∀ᵐ ω ∂J, |b ω| ≤ C := by
    have hX : ∀ᵐ X ∂(J.map Prod.fst), |filtered B X 0| ≤ C := by
      rw [hj.2.1]
      exact hp.2.1.mono fun X hX => hC X hX.1 hX.2
    exact ae_of_ae_map hm hX
  have hpoint (t x y : ℝ) (ht' : 0 < t) (hx : |x| ≤ C) :
      ‖t * (x * y)‖ ≤ C ^ 2 * y ^ 2 + (t / 2) ^ 2 := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos ht', abs_mul, ← sq_abs y]
    calc
      t * (|x| * |y|) ≤ t * (C * |y|) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hx (abs_nonneg y)) ht'.le
      _ ≤ C ^ 2 * |y| ^ 2 + (t / 2) ^ 2 := by
        nlinarith only [sq_nonneg (C * |y| - t / 2)]
  have hbu : Integrable (fun ω => b ω * u ω) J := by
    have hbm : Measurable b := (measurable_filter B).comp measurable_fst
    have hum : Measurable u := by
      have hev : Continuous (fun F : C(E4, ℝ) => F 0) := by fun_prop
      exact hev.measurable.comp measurable_snd
    have hc : Integrable (fun _ : Sample => (1 / 2 : ℝ) ^ 2) J :=
      integrable_const _
    refine ((hi.const_mul (C ^ 2)).add hc).mono'
      (hbm.mul hum).aestronglyMeasurable ?_
    filter_upwards [hbound] with ω hω
    change ‖b ω * u ω‖ ≤ C ^ 2 * u ω ^ 2 + (1 / 2 : ℝ) ^ 2
    simpa only [one_mul] using hpoint 1 (b ω) (u ω) one_pos hω
  have hdiff (n : ℕ) :
      (∫ ξ, (g n ξ).re ∂η) - (∫ ω, b ω * u ω ∂J) =
        ∫ ω, b ω * (f n ω - u ω) ∂J := by
    rw [← (hcross n).2, ← integral_sub (hcross n).1 hbu]
    simp only [mul_sub]
  change Tendsto (fun n => ∫ ξ, (g n ξ).re ∂η) atTop
    (𝓝 (∫ ω, b ω * u ω ∂J))
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have hlim : Tendsto
      (fun n => C ^ 2 * (∫ ω, (f n ω - u ω) ^ 2 ∂J) + (ε / 2) ^ 2)
      atTop (𝓝 (C ^ 2 * 0 + (ε / 2) ^ 2)) :=
    (ht.const_mul (C ^ 2)).add tendsto_const_nhds
  have hlt : C ^ 2 * 0 + (ε / 2) ^ 2 < ε * ε := by
    rw [mul_zero, zero_add]
    nlinarith only [mul_pos hε hε]
  filter_upwards [hlim.eventually (gt_mem_nhds hlt)] with n hn
  have hiE : Integrable (fun ω => C ^ 2 * (f n ω - u ω) ^ 2) J :=
    (hi' n).const_mul (C ^ 2)
  have hiε : Integrable (fun _ : Sample => (ε / 2) ^ 2) J :=
    integrable_const _
  rw [dist_eq_norm, hdiff n]
  refine lt_of_not_ge fun h => (not_le_of_gt hn) ?_
  calc
    ε * ε ≤ ε * ‖∫ ω, b ω * (f n ω - u ω) ∂J‖ :=
      mul_le_mul_of_nonneg_left h hε.le
    _ = ‖∫ ω, ε * (b ω * (f n ω - u ω)) ∂J‖ := by
      rw [integral_const_mul, norm_mul, Real.norm_of_nonneg hε.le]
    _ ≤ ∫ ω, (C ^ 2 * (f n ω - u ω) ^ 2 + (ε / 2) ^ 2) ∂J := by
      apply norm_integral_le_of_norm_le
      · exact hiE.add hiε
      · exact hbound.mono fun ω hω => hpoint ε (b ω) (f n ω - u ω) hε hω
    _ = C ^ 2 * (∫ ω, (f n ω - u ω) ^ 2 ∂J) + (ε / 2) ^ 2 := by
      rw [integral_add hiE hiε, integral_const_mul, integral_const]
      simp

end ShellRigidity
