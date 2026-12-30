-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import FirstShell.Defs
public import ShellRigidity.Claims
public import ShellRigidity.LocalFinite

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

set_option maxHeartbeats 800000 in
theorem schwartz_vague {P : ℕ → Measure CountingMeasure} {Q : Measure CountingMeasure}
    {μ : ℕ → Measure E4} {ν : Measure E4}
    (hp : ∀ n, allowedLaw (P n) (μ n)) (hq : allowedLaw Q ν)
    (ht : ∀ f : 𝓢(E4, ℂ), Tendsto (fun n => (∫ ξ, f ξ ∂μ n).re) atTop
      (𝓝 (∫ ξ, f ξ ∂ν).re)) : vague μ ν := by
  have hsmooth (g : E4 → ℝ) (hgd : ContDiff ℝ (⊤ : ℕ∞) g)
      (hgs : HasCompactSupport g) :
      Tendsto (fun n => ∫ x, g x ∂μ n) atTop (𝓝 (∫ x, g x ∂ν)) := by
    let G : 𝓢(E4, ℂ) :=
      (hgs.comp_left (g := Complex.ofReal) Complex.ofReal_zero).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp hgd)
    have h : Tendsto (fun n => (∫ x, (g x : ℂ) ∂μ n).re) atTop
        (𝓝 (∫ x, (g x : ℂ) ∂ν).re) := ht G
    simpa only [integral_complex_ofReal, Complex.ofReal_re] using h
  intro f hf hfs
  haveI : IsFiniteMeasureOnCompacts ν := local_finiteness Q ν hq.1 hq.2.2
  -- A fixed cutoff controls both the support and the integral of the error.
  obtain ⟨R, hR⟩ := hfs.isBounded.subset_closedBall (0 : E4)
  let b : ContDiffBump (0 : E4) :=
    ⟨max R 1, max R 1 + 1, lt_of_lt_of_le one_pos (le_max_right _ _),
      lt_add_of_pos_right _ one_pos⟩
  have hbf (x : E4) : b x * f x = f x := by
    by_cases hx : f x = 0
    · rw [hx, mul_zero]
    have hm : x ∈ Metric.closedBall (0 : E4) b.rIn :=
      Metric.closedBall_subset_closedBall (le_max_left R 1)
        (hR (subset_tsupport f hx))
    rw [b.one_of_mem_closedBall hm, one_mul]
  let M := (∫ x, b x ∂ν) + 1
  have hbν : (∫ x, b x ∂ν) < M := lt_add_of_pos_right _ one_pos
  have hM : 0 < M :=
    lt_of_le_of_lt (integral_nonneg fun x => b.nonneg' x) hbν
  have hbμ : ∀ᶠ n in atTop, (∫ x, b x ∂μ n) < M :=
    (hsmooth b b.contDiff b.hasCompactSupport).eventually (gt_mem_nhds hbν)
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  let η := (ε / 3) / M
  have hη : 0 < η := div_pos hε3 hM
  have hηM : M * η = ε / 3 := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ hM.ne'
  -- Mollify on a neighborhood of the support of the cutoff.
  have hu : UniformContinuousOn f (Metric.closedBall (0 : E4) (b.rOut + 1)) :=
    (isCompact_closedBall (0 : E4) (b.rOut + 1)).uniformContinuousOn_of_continuous
      hf.continuousOn
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp hu η hη
  let r := min (δ / 2) 1
  have hr : 0 < r := lt_min (half_pos hδ) one_pos
  let k : ContDiffBump (0 : E4) :=
    ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let ρ : E4 → ℝ := k.normed volume
  have hρc : Continuous ρ := k.continuous_normed
  have hρs : HasCompactSupport ρ := k.hasCompactSupport_normed
  have hρi : Integrable ρ volume :=
    hρc.integrable_of_hasCompactSupport hρs
  have hρone : (∫ u, ρ u ∂volume) = 1 := k.integral_normed (μ := volume)
  have hmass (a : ℝ) : (∫ u, ρ u * a ∂volume) = a := by
    rw [integral_mul_const, hρone, one_mul]
  let g : E4 → ℝ :=
    MeasureTheory.convolution ρ f (ContinuousLinearMap.mul ℝ ℝ) volume
  have hgd : ContDiff ℝ (⊤ : ℕ∞) g :=
    (k.hasCompactSupport_normed (μ := volume)).contDiff_convolution_left
      (ContinuousLinearMap.mul ℝ ℝ) k.contDiff_normed hf.locallyIntegrable
  have happrox (x : E4) (hx : b x ≠ 0) : ‖g x - f x‖ ≤ η := by
    have hx' : ‖x‖ ≤ b.rOut := by
      have hm : x ∈ tsupport b := subset_tsupport b hx
      rwa [b.tsupport_eq, Metric.mem_closedBall, dist_zero_right] at hm
    have hi : Integrable (fun u : E4 => ρ u * f (x - u)) volume :=
      (hρc.mul (hf.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        hρs.mul_right
    have heq : g x - f x =
        ∫ u : E4, (ρ u * f (x - u) - ρ u * f x) ∂volume := by
      dsimp only [g]
      rw [MeasureTheory.convolution_def, integral_sub hi (hρi.mul_const (f x)),
        hmass (f x)] <;> rfl
    rw [heq]
    calc
      _ ≤ ∫ u : E4, ρ u * η ∂volume := by
        refine norm_integral_le_of_norm_le (hρi.mul_const η)
          (Eventually.of_forall fun u => ?_)
        change ‖ρ u * f (x - u) - ρ u * f x‖ ≤ ρ u * η
        by_cases hu0 : ρ u = 0
        · simp [hu0]
        have hnn : 0 ≤ ρ u := k.nonneg_normed u
        have hur : ‖u‖ ≤ min (δ / 2) 1 := by
          have hm : u ∈ tsupport (k.normed volume) := subset_tsupport ρ hu0
          rw [k.tsupport_normed_eq (μ := volume), Metric.mem_closedBall,
            dist_zero_right] at hm
          exact hm
        have hu1 : ‖u‖ ≤ 1 := hur.trans (min_le_right _ _)
        have huδ : ‖u‖ < δ :=
          lt_of_le_of_lt (hur.trans (min_le_left _ _)) (half_lt_self hδ)
        rw [← mul_sub, norm_mul, Real.norm_of_nonneg hnn]
        refine mul_le_mul_of_nonneg_left ?_ hnn
        rw [← dist_eq_norm]
        apply le_of_lt
        apply hclose
        · rw [Metric.mem_closedBall, dist_zero_right]
          exact (norm_sub_le x u).trans (add_le_add hx' hu1)
        · rw [Metric.mem_closedBall, dist_zero_right]
          exact hx'.trans (le_add_of_nonneg_right zero_le_one)
        · rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
          exact huδ
      _ = η := hmass η
  -- Multiplication by the cutoff gives a common compact support.
  let G : E4 → ℝ := fun x => b x * g x
  have hGd : ContDiff ℝ (⊤ : ℕ∞) G := b.contDiff.mul hgd
  have hGs : HasCompactSupport G := b.hasCompactSupport.mul_right
  have hpoint (x : E4) : ‖G x - f x‖ ≤ b x * η := by
    change ‖b x * g x - f x‖ ≤ b x * η
    rw [← hbf x, ← mul_sub, norm_mul, Real.norm_of_nonneg (b.nonneg' x)]
    by_cases hx : b x = 0
    · simp [hx]
    exact mul_le_mul_of_nonneg_left (happrox x hx) (b.nonneg' x)
  have herror (σ : Measure E4) [IsFiniteMeasureOnCompacts σ]
      (hσ : (∫ x, b x ∂σ) ≤ M) :
      dist (∫ x, G x ∂σ) (∫ x, f x ∂σ) ≤ ε / 3 := by
    have hGi : Integrable G σ :=
      hGd.continuous.integrable_of_hasCompactSupport hGs
    have hfi : Integrable f σ := hf.integrable_of_hasCompactSupport hfs
    have hbi : Integrable (fun x => b x) σ :=
      b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
    rw [dist_eq_norm, ← integral_sub hGi hfi]
    calc
      _ ≤ ∫ x, b x * η ∂σ :=
        norm_integral_le_of_norm_le (hbi.mul_const η)
          (Eventually.of_forall hpoint)
      _ = (∫ x, b x ∂σ) * η := by rw [integral_mul_const]
      _ ≤ M * η := mul_le_mul_of_nonneg_right hσ hη.le
      _ = ε / 3 := hηM
  have hGlim : ∀ᶠ n in atTop,
      dist (∫ x, G x ∂μ n) (∫ x, G x ∂ν) < ε / 3 :=
    Metric.tendsto_nhds.mp (hsmooth G hGd hGs) (ε / 3) hε3
  filter_upwards [hbμ, hGlim] with n hn hGn
  haveI : IsFiniteMeasureOnCompacts (μ n) :=
    local_finiteness (P n) (μ n) (hp n).1 (hp n).2.2
  have hμ := herror (μ n) hn.le
  rw [dist_comm] at hμ
  have hν := herror ν hbν.le
  calc
    _ ≤ dist (∫ x, f x ∂μ n) (∫ x, G x ∂μ n) +
        dist (∫ x, G x ∂μ n) (∫ x, f x ∂ν) := dist_triangle _ _ _
    _ < ε / 3 + (ε / 3 + ε / 3) := by
      refine add_lt_add_of_le_of_lt hμ ?_
      exact (dist_triangle _ (∫ x, G x ∂ν) _).trans_lt
        (add_lt_add_of_lt_of_le hGn hν)
    _ = ε := by ring

end ShellRigidity
