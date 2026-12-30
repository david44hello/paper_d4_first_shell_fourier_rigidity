-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Filters
public import ShellRigidity.Isometry
public import ShellRigidity.ProbeConstant
public import ShellRigidity.Normalize

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FirstShell.UnitGapBasics FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

private lemma projection_sq_norm_bound {E : Type*} [NormedAddCommGroup E]
    (u v : E) {t : ℝ} (ht : 0 ≤ t) :
    t * ‖‖u‖ ^ 2 - ‖v‖ ^ 2‖ ≤
      t ^ 2 * ‖v‖ ^ 2 + (t + 1) * ‖u - v‖ ^ 2 := by
  have hu : ‖u‖ ≤ ‖u - v‖ + ‖v‖ := by
    simpa only [sub_add_cancel] using norm_add_le (u - v) v
  have hv : ‖v‖ ≤ ‖u‖ + ‖u - v‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le u (u - v)
  have hd : |‖u‖ - ‖v‖| ≤ ‖u - v‖ :=
    abs_le.mpr ⟨by linarith only [hv], by linarith only [hu]⟩
  have hs : ‖u‖ + ‖v‖ ≤ ‖u - v‖ + 2 * ‖v‖ := by
    linarith only [hu]
  rw [Real.norm_eq_abs, show ‖u‖ ^ 2 - ‖v‖ ^ 2 =
    (‖u‖ - ‖v‖) * (‖u‖ + ‖v‖) by ring, abs_mul,
    abs_of_nonneg (add_nonneg (norm_nonneg u) (norm_nonneg v))]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul hd hs (add_nonneg (norm_nonneg u) (norm_nonneg v))
      (norm_nonneg (u - v))) ht).trans ?_
  nlinarith only [sq_nonneg (t * ‖v‖ - ‖u - v‖)]

private lemma projection_integral_sq_tendsto
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} (f : ℕ → α → E) (u : α → E)
    (hf : ∀ n, Integrable (fun x => ‖f n x‖ ^ 2) μ)
    (hu : Integrable (fun x => ‖u x‖ ^ 2) μ)
    (he : ∀ n, Integrable (fun x => ‖f n x - u x‖ ^ 2) μ)
    (hlim : Tendsto (fun n => ∫ x, ‖f n x - u x‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ‖f n x‖ ^ 2 ∂μ) atTop
      (𝓝 (∫ x, ‖u x‖ ^ 2 ∂μ)) := by
  let M := ∫ x, ‖u x‖ ^ 2 ∂μ
  have hM : 0 ≤ M := integral_nonneg fun _ => sq_nonneg _
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  let t := ε / (M + 1)
  have hM1 : 0 < M + 1 := by positivity
  have ht : 0 < t := div_pos hε hM1
  have htM : t * (M + 1) = ε := div_mul_cancel₀ ε hM1.ne'
  have hsmall : ∀ᶠ n in atTop,
      (t + 1) * (∫ x, ‖f n x - u x‖ ^ 2 ∂μ) < t ^ 2 := by
    have h : Tendsto (fun n => (t + 1) * (∫ x, ‖f n x - u x‖ ^ 2 ∂μ))
        atTop (𝓝 ((t + 1) * 0)) :=
      tendsto_const_nhds.mul hlim
    have hlt : (t + 1) * 0 < t ^ 2 := by
      rw [mul_zero]
      exact sq_pos_of_pos ht
    exact h.eventually (Iio_mem_nhds hlt)
  filter_upwards [hsmall] with n hn
  have hbound :
      t * dist (∫ x, ‖f n x‖ ^ 2 ∂μ) M ≤
        t ^ 2 * M + (t + 1) * (∫ x, ‖f n x - u x‖ ^ 2 ∂μ) := by
    dsimp only [M]
    rw [dist_eq_norm, ← integral_sub (hf n) hu]
    calc
      _ ≤ t * (∫ x, ‖‖f n x‖ ^ 2 - ‖u x‖ ^ 2‖ ∂μ) :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) ht.le
      _ ≤ ∫ x, (t ^ 2 * ‖u x‖ ^ 2 + (t + 1) * ‖f n x - u x‖ ^ 2) ∂μ := by
        rw [← integral_const_mul]
        exact integral_mono (((hf n).sub hu).norm.const_mul t)
          ((hu.const_mul (t ^ 2)).add ((he n).const_mul (t + 1)))
          (fun x => projection_sq_norm_bound (f n x) (u x) ht.le)
      _ = _ := by
        rw [integral_add (hu.const_mul (t ^ 2)) ((he n).const_mul (t + 1)),
          integral_const_mul, integral_const_mul]
  change dist (∫ x, ‖f n x‖ ^ 2 ∂μ) M < ε
  refine lt_of_not_ge fun h => ?_
  have hle := (mul_le_mul_of_nonneg_left h ht.le).trans hbound
  have htε : t * ε = t ^ 2 * M + t ^ 2 := by
    rw [← htM]
    ring
  rw [htε] at hle
  linarith only [hle, hn]

theorem projection_moment {P : Measure CountingMeasure} {η : Measure E4}
    {J : Measure Sample} {S : Set E4}
    (hp : StationaryUnitGapLaw P) (hη : IsDiffraction P η)
    (hs : selection S) (hj : projection P η S J) :
    moment J = η.real S := by
  obtain ⟨hjoint, g, K, hK, hg, heη, htη, heJ, htJ⟩ := hj
  haveI : IsFiniteMeasureOnCompacts η := local_finiteness P η hp hη
  have hprobe (n : ℕ) : probe (g n) :=
    ⟨HasCompactSupport.of_support_subset_isCompact hK
      ((subset_tsupport (g n)).trans (hg n).1), (hg n).2⟩
  have hiη (n : ℕ) : Integrable (fun ξ => ‖g n ξ‖ ^ 2) η := by
    have cs := (hprobe n).1.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)
    exact (show Continuous (fun z : ℂ => ‖z‖ ^ 2) by fun_prop).comp
      (g n).continuous |>.integrable_of_hasCompactSupport cs
  let χ : E4 → ℂ := S.indicator (fun _ => (1 : ℂ))
  have hχ : (fun ξ => ‖χ ξ‖ ^ 2) = S.indicator (fun _ => (1 : ℝ)) := by
    funext ξ
    by_cases hξ : ξ ∈ S <;> simp [χ, Set.indicator, hξ]
  have hfin : η S ≠ ⊤ := by
    have hS : η (Metric.sphere (0 : E4) 1) < ⊤ :=
      (isCompact_sphere (0 : E4) 1).measure_lt_top
    exact (lt_of_le_of_lt (measure_mono hs.2.1) hS).ne
  have hiχ : Integrable (fun ξ => ‖χ ξ‖ ^ 2) η := by
    rw [hχ]
    exact (integrableOn_const hfin).integrable_indicator hs.1
  have hmass : (∫ ξ, ‖χ ξ‖ ^ 2 ∂η) = η.real S := by
    rw [hχ, integral_indicator hs.1, setIntegral_const, smul_eq_mul, mul_one]
  have hspec := projection_integral_sq_tendsto (μ := η)
    (fun n ξ => g n ξ) χ hiη hiχ heη htη
  rw [hmass] at hspec
  let F (n : ℕ) (ω : Sample) : ℝ := filtered (g n) ω.1 0
  have hmap : AEMeasurable (Prod.fst : Sample → CountingMeasure) J :=
    measurable_fst.aemeasurable
  have hiso (n : ℕ) :
      Integrable (fun ω => F n ω ^ 2) J ∧
      (∫ ω, F n ω ^ 2 ∂J) = ∫ ξ, ‖g n ξ‖ ^ 2 ∂η := by
    obtain ⟨hi, he⟩ := spectral_isometry P η (g n) hp hη (hprobe n)
    rw [← hjoint.2.1] at hi he
    exact ⟨(integrable_map_measure hi.aestronglyMeasurable hmap).mp hi,
      (integral_map hmap hi.aestronglyMeasurable).symm.trans he⟩
  have hiJ : Integrable (fun ω : Sample => ω.2 0 ^ 2) J := by
    have hc : Continuous (fun f : C(E4, ℝ) => f 0 ^ 2) := by fun_prop
    have hm : Measurable (fun ω : Sample => ω.2 0 ^ 2) :=
      hc.measurable.comp measurable_snd
    refine (((hiso 0).1.const_mul 2).add ((heJ 0).const_mul 2)).mono'
      hm.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    change ‖ω.2 0 ^ 2‖ ≤ 2 * F 0 ω ^ 2 + 2 * (F 0 ω - ω.2 0) ^ 2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith only [sq_nonneg (2 * F 0 ω - ω.2 0)]
  have hfield : Tendsto (fun n => ∫ ω, F n ω ^ 2 ∂J) atTop
      (𝓝 (moment J)) := by
    have h := projection_integral_sq_tendsto (μ := J) F (fun ω => ω.2 0)
    simp only [Real.norm_eq_abs, sq_abs] at h
    exact h (fun n => (hiso n).1) hiJ heJ htJ
  have hcommon : Tendsto (fun n => ∫ ξ, ‖g n ξ‖ ^ 2 ∂η) atTop
      (𝓝 (moment J)) :=
    hfield.congr' (Eventually.of_forall fun n => (hiso n).2)
  exact tendsto_nhds_unique hcommon hspec

end ShellRigidity
