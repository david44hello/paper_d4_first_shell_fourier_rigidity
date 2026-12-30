-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Filters
public import ShellRigidity.Isometry
public import ShellRigidity.ProbeConstant
public import ShellRigidity.Normalize
public import ShellRigidity.ShrinkingCutoff

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FirstShell.UnitGapBasics FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem cutoff_limit {P : Measure CountingMeasure} {η : Measure E4} {A : Set ℝ}
    {h : ℝ → ℝ} {B : 𝓢(E4, ℂ)}
    (hp : StationaryUnitGapLaw P) (hη : IsDiffraction P η)
    (hr : restrictedRadii η A) (ha : admissible h)
    (hz : ∀ s ∈ A, h (1 - s / 2) = 0) (hb : multiplier h B)
    {g : 𝓢(E4, ℂ)} (hg : probe g)
    (hgs : tsupport g ⊆ Metric.ball (0 : E4) 1) (hg0 : g 0 = 1) :
    ∃ f : ℕ → 𝓢(E4, ℂ), (∀ n, multiplier h (f n)) ∧
      Tendsto (fun n => ∫ ξ, ‖f n ξ - (24 : ℂ) * g ξ‖ ^ 2 ∂η) atTop (𝓝 0) := by
  obtain ⟨f, hf, hdom, hfix, hvan⟩ := shrinking_extension hb
  refine ⟨f, hf, ?_⟩
  haveI : IsFiniteMeasureOnCompacts η := local_finiteness P η hp hη
  have hB (ξ : E4) (hξ : ‖ξ‖ ≤ 2) :
      B ξ = (h (1 - ‖ξ‖ ^ 2 / 2) : ℂ) := by
    have hm : ξ ∈ Metric.closedBall (0 : E4) 2 := by
      rwa [Metric.mem_closedBall, dist_zero_right]
    have hs : {ζ : E4 | B ζ = (h (1 - ‖ζ‖ ^ 2 / 2) : ℂ)} ∈ 𝓝 ξ :=
      mem_nhdsSet_iff_forall.mp hb.2.2.2 ξ hm
    exact mem_of_mem_nhds hs
  have hnull : η (Metric.ball (0 : E4) 1 \ {0}) = 0 :=
    ((autocorr_and_diffraction_props P hp).2.2 η hη).2.1
  have hgap : ∀ᵐ ξ ∂η, ξ ∉ Metric.ball (0 : E4) 1 \ {0} := by
    rw [ae_iff]
    exact measure_mono_null (fun _ h => not_not.mp h) hnull
  have heq : ∀ᵐ ξ ∂η, ∀ᶠ n in atTop, f n ξ = (24 : ℂ) * g ξ := by
    unfold restrictedRadii at hr
    filter_upwards [hr, hgap] with ξ hA hgapξ
    by_cases h0 : ξ = 0
    · subst ξ
      have hle : ‖(0 : E4)‖ ≤ 2 := by simp
      refine Eventually.of_forall fun n => ?_
      rw [hfix n 0 hle, hB 0 hle, hg0]
      norm_num [ha.2.1]
    have hout : ξ ∉ Metric.ball (0 : E4) 1 :=
      fun hmem => hgapξ ⟨hmem, h0⟩
    have hgξ : g ξ = 0 := by
      by_contra hne
      exact hout (hgs (subset_tsupport g hne))
    rw [hgξ, mul_zero]
    rcases le_or_gt ‖ξ‖ 2 with hle | hgt
    · have h1 : 1 ≤ ‖ξ‖ := by
        simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hout
      have hs : ‖ξ‖ ^ 2 ∈ A := by
        apply hA
        constructor
        · simpa only [one_pow] using pow_le_pow_left₀ zero_le_one h1 2
        · exact (pow_le_pow_left₀ (norm_nonneg ξ) hle 2).trans (by norm_num)
      refine Eventually.of_forall fun n => ?_
      rw [hfix n ξ hle, hB ξ hle, hz _ hs, Complex.ofReal_zero]
    · exact hvan ξ hgt
  let M : E4 → ℝ := fun ξ => (‖B ξ‖ + 24 * ‖g ξ‖) ^ 2
  have hM : Integrable M η := by
    have hc : Continuous M :=
      (B.continuous.norm.add (continuous_const.mul g.continuous.norm)).pow 2
    have hcs : HasCompactSupport (fun ξ : E4 => 24 * ‖g ξ‖) :=
      hg.1.norm.mul_left
    exact hc.integrable_of_hasCompactSupport
      ((hb.1.norm.add hcs).comp_left (g := fun t : ℝ => t ^ 2)
        (zero_pow two_ne_zero))
  have h24 : ‖(24 : ℂ)‖ = 24 := by
    rw [show (24 : ℂ) = ((24 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 24)]
  have hbound (n : ℕ) (ξ : E4) :
      ‖‖f n ξ - (24 : ℂ) * g ξ‖ ^ 2‖ ≤ M ξ := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle := norm_sub_le (f n ξ) ((24 : ℂ) * g ξ)
    rw [norm_mul, h24] at hle
    exact pow_le_pow_left₀ (norm_nonneg _)
      (hle.trans (add_le_add (hdom n ξ) le_rfl)) 2
  have hlim : Tendsto (fun n => ∫ ξ, ‖f n ξ - (24 : ℂ) * g ξ‖ ^ 2 ∂η)
      atTop (𝓝 (∫ _ : E4, (0 : ℝ) ∂η)) := by
    refine tendsto_integral_of_dominated_convergence M ?_ hM
      (fun n => Eventually.of_forall (hbound n)) ?_
    · intro n
      exact (((f n).continuous.sub
        (continuous_const.mul g.continuous)).norm.pow 2).aestronglyMeasurable
    · filter_upwards [heq] with ξ hξ
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hξ] with n hn
      simp [hn]
  simpa only [integral_zero] using hlim

end ShellRigidity
