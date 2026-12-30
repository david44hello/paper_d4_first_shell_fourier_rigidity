-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Filters
public import ShellRigidity.Isometry
public import ShellRigidity.ProbeConstant
public import ShellRigidity.Normalize
public import ShellRigidity.FilterOps
public import ShellRigidity.FilterDistance

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FirstShell.UnitGapBasics FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem bounded_projection {P : Measure CountingMeasure} {η : Measure E4}
    {J : Measure Sample} {S : Set E4}
    (hp : StationaryUnitGapLaw P) (hη : IsDiffraction P η)
    (hj : projection P η S J) {g : 𝓢(E4, ℂ)} (hg : probe g)
    (he : ∀ᵐ ξ ∂η, g ξ = S.indicator (fun _ => (1 : ℂ)) ξ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ ω ∂J, |ω.2 0| ≤ C := by
  obtain ⟨hj, f, K, hK, hf, _, hηlim, hfi, hJlim⟩ := hj
  haveI : IsProbabilityMeasure J := hj.1
  have hgap : ∀ᵐ ω ∂J, ω.1.TranslationBounded ∧ ω.1.UnitGap := by
    have hm : ∀ᵐ X ∂(J.map Prod.fst), X.TranslationBounded ∧ X.UnitGap := by
      rw [hj.2.1]
      exact hp.2.1
    exact ae_of_ae_map measurable_fst.aemeasurable hm
  have hprobe (n : ℕ) : probe (f n) :=
    ⟨hK.of_isClosed_subset (isClosed_tsupport _) (hf n).1, (hf n).2⟩
  let x : Sample → ℝ := fun ω => filtered g ω.1 0
  let y : ℕ → Sample → ℝ := fun n ω => filtered (f n) ω.1 0
  let z : Sample → ℝ := fun ω => ω.2 0
  -- Recover the signed filter from its squared distances to zero and one.
  have hx : Integrable x J := by
    obtain ⟨b, hb, hs, hb0⟩ := gap_probe
    have hsq : Integrable (fun ω => x ω ^ 2) J := by
      have hi := (spectral_isometry P η g hp hη hg).1
      rw [← hj.2.1] at hi
      exact (integrable_map_measure hi.aestronglyMeasurable
        measurable_fst.aemeasurable).mp hi
    have hd := (joint_distance hp hη hj hg hb).1
    have hone : Integrable (fun _ : Sample => (1 : ℝ)) J := integrable_const _
    refine (((hsq.sub hd).add hone).const_mul (1 / 2 : ℝ)).congr ?_
    filter_upwards [hgap] with ω hω
    change (1 / 2 : ℝ) * ((x ω ^ 2 - (x ω - filtered b ω.1 0) ^ 2) + 1) = x ω
    rw [gap_filter hb hs hω.2, hb0, Complex.one_re]
    ring
  have hz : Measurable z := by
    have hev : Continuous (fun F : C(E4, ℝ) => F 0) := by fun_prop
    exact hev.measurable.comp measurable_snd
  let u : ℕ → Sample → ℝ := fun n ω => (y n ω - x ω) ^ 2
  let v : ℕ → Sample → ℝ := fun n ω => (y n ω - z ω) ^ 2
  have hu (n : ℕ) : Integrable (u n) J ∧
      (∫ ω, u n ω ∂J) =
        ∫ ξ, ‖f n ξ - S.indicator (fun _ => (1 : ℂ)) ξ‖ ^ 2 ∂η := by
    obtain ⟨hi, hd⟩ := joint_distance hp hη hj (hprobe n) hg
    refine ⟨hi, hd.trans (integral_congr_ae ?_)⟩
    filter_upwards [he] with ξ hξ
    rw [hξ]
  have hv (n : ℕ) : Integrable (v n) J := hfi n
  change Tendsto (fun n => ∫ ω, v n ω ∂J) atTop (𝓝 0) at hJlim
  have hdom (n : ℕ) (ω : Sample) :
      (x ω - z ω) ^ 2 ≤ 2 * u n ω + 2 * v n ω := by
    dsimp only [u, v]
    nlinarith only [sq_nonneg (x ω + z ω - 2 * y n ω)]
  have hdomi (n : ℕ) :
      Integrable (fun ω => 2 * u n ω + 2 * v n ω) J :=
    ((hu n).1.const_mul 2).add ((hv n).const_mul 2)
  have hi : Integrable (fun ω => (x ω - z ω) ^ 2) J := by
    refine (hdomi 0).mono' ?_ (Eventually.of_forall fun ω => ?_)
    · have hm := hx.aestronglyMeasurable.sub hz.aestronglyMeasurable
      simp only [sq]
      exact hm.mul hm
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hdom 0 ω
  have hlim : Tendsto (fun n => ∫ ω, (2 * u n ω + 2 * v n ω) ∂J)
      atTop (𝓝 0) := by
    have htwo : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2) :=
      tendsto_const_nhds
    have h := (htwo.mul hηlim).add (htwo.mul hJlim)
    simp only [mul_zero, add_zero] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [integral_add ((hu n).1.const_mul 2) ((hv n).const_mul 2),
      integral_const_mul, integral_const_mul, (hu n).2]
  have hzero : (∫ ω, (x ω - z ω) ^ 2 ∂J) = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun _ => sq_nonneg _)
    exact ge_of_tendsto hlim
      (Eventually.of_forall fun n => integral_mono hi (hdomi n) (hdom n))
  have hnn : 0 ≤ᵐ[J] (fun ω => (x ω - z ω) ^ 2) :=
    Eventually.of_forall fun _ => sq_nonneg _
  have heq : ∀ᵐ ω ∂J, (x ω - z ω) ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnn hi).mp hzero
  have hagree : ∀ᵐ ω ∂J, z ω = x ω :=
    heq.mono fun ω hω => (sub_eq_zero.mp (sq_eq_zero_iff.mp hω)).symm
  obtain ⟨C, hC, hb⟩ := filter_bound hg
  refine ⟨C, hC, ?_⟩
  filter_upwards [hgap, hagree] with ω hω heqω
  change |z ω| ≤ C
  rw [heqω]
  exact hb ω.1 hω.1 hω.2

end ShellRigidity
