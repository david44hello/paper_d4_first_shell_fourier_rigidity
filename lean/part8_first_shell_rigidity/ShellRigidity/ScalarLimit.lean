-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.ProjectionSetup

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FirstShell.UnitGapBasics FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

private lemma scalar_lintegral_norm_le {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (f : Ω → ℝ)
    (hi : Integrable (fun X => f X ^ 2) P) (t : ℝ) (ht : 0 < t)
    (hb : (∫ X, f X ^ 2 ∂P) ≤ 3 * t ^ 2) :
    (∫⁻ X, ENNReal.ofReal ‖f X‖ ∂P) ≤ ENNReal.ofReal (2 * t) := by
  let g (X : Ω) := (f X ^ 2 + t ^ 2) / (2 * t)
  have hg : Integrable g P :=
    (hi.add (integrable_const (t ^ 2))).div_const (2 * t)
  have hle (X : Ω) : ‖f X‖ ≤ g X := by
    dsimp only [g]
    rw [Real.norm_eq_abs, le_div_iff₀ (by positivity)]
    have hs := sq_nonneg (|f X| - t)
    rw [sub_sq, sq_abs] at hs
    linarith only [hs]
  have hc : (∫ _X : Ω, t ^ 2 ∂P) = t ^ 2 := by
    rw [integral_const]
    simp
  calc
    (∫⁻ X, ENNReal.ofReal ‖f X‖ ∂P) ≤ ∫⁻ X, ENNReal.ofReal (g X) ∂P :=
      lintegral_mono fun X => ENNReal.ofReal_le_ofReal (hle X)
    _ = ENNReal.ofReal (∫ X, g X ∂P) :=
      (ofReal_integral_eq_lintegral_ofReal hg
        (Eventually.of_forall fun X => (norm_nonneg (f X)).trans (hle X))).symm
    _ ≤ ENNReal.ofReal (2 * t) := by
      apply ENNReal.ofReal_le_ofReal
      dsimp only [g]
      rw [integral_div, integral_add hi (integrable_const (t ^ 2)), hc,
        div_le_iff₀ (by positivity)]
      linarith only [hb]

private lemma scalar_ae_summable {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} (d : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (d n))
    (hb : ∀ n : ℕ, (∫⁻ X, ENNReal.ofReal ‖d n X‖ ∂P) ≤
      ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ n)) :
    ∀ᵐ X ∂P, Summable (fun n => d n X) := by
  let F (n : ℕ) (X : Ω) := ENNReal.ofReal ‖d n X‖
  have hF (n : ℕ) : Measurable (F n) :=
    ENNReal.measurable_ofReal.comp (hm n).norm
  have hmS : Measurable (fun X => ∑' n, F n X) := by
    have he : (fun X => ∑' n, F n X) =
        fun X => ⨆ N : ℕ, ∑ n ∈ Finset.range N, F n X :=
      funext fun X => ENNReal.tsum_eq_iSup_nat
    rw [he]
    exact Measurable.iSup fun N => Finset.measurable_sum _ fun n _ => hF n
  have hg : Summable (fun n : ℕ => 2 * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hg0 (n : ℕ) : 0 ≤ 2 * (1 / 2 : ℝ) ^ n := by positivity
  have hfin : (∫⁻ X, ∑' n, F n X ∂P) < ⊤ := by
    rw [lintegral_tsum (μ := P) (f := F) (fun n => (hF n).aemeasurable)]
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hb) ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg hg0 hg]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top' hmS.aemeasurable hfin.ne] with X hX
  have hs : Summable (fun n => (F n X).toReal) :=
    ENNReal.summable_toReal hX.ne
  refine Summable.of_norm (hs.congr fun n => ?_)
  exact ENNReal.toReal_ofReal (norm_nonneg (d n X))

private lemma scalar_fatou {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} (f : ℕ → Ω → ℝ) (g : Ω → ℝ)
    (hm : ∀ n, Measurable (f n)) (hi : ∀ n, Integrable (f n) P)
    (hf : ∀ n X, 0 ≤ f n X) (hg : ∀ X, 0 ≤ g X)
    (ht : ∀ᵐ X ∂P, Tendsto (fun n => f n X) atTop (𝓝 (g X)))
    (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ᶠ n in atTop, (∫ X, f n X ∂P) ≤ C) :
    Integrable g P ∧ (∫ X, g X ∂P) ≤ C := by
  let F (n : ℕ) (X : Ω) := ENNReal.ofReal (f n X)
  have hF (n : ℕ) : Measurable (F n) :=
    ENNReal.measurable_ofReal.comp (hm n)
  let L (X : Ω) := liminf (fun n => F n X) atTop
  have hL : Measurable L := by
    simp only [L, liminf_eq_iSup_iInf_of_nat]
    exact Measurable.iSup fun _ =>
      Measurable.iInf fun n => Measurable.iInf fun _ => hF n
  have hbound : ∀ᶠ n in atTop, (∫⁻ X, F n X ∂P) ≤ ENNReal.ofReal C := by
    filter_upwards [hb] with n hn
    dsimp only [F]
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n)
      (Eventually.of_forall (hf n))]
    exact ENNReal.ofReal_le_ofReal hn
  have hupper : (∫⁻ X, L X ∂P) ≤ ENNReal.ofReal C := by
    calc
      (∫⁻ X, L X ∂P) ≤ liminf (fun n => ∫⁻ X, F n X ∂P) atTop :=
        lintegral_liminf_le hF
      _ ≤ ENNReal.ofReal C := liminf_le_of_frequently_le' hbound.frequently
  have hfin : (∫⁻ X, L X ∂P) < ⊤ :=
    lt_of_le_of_lt hupper ENNReal.ofReal_lt_top
  have he : (fun X => (L X).toReal) =ᵐ[P] g := by
    filter_upwards [ht] with X hX
    have ht' : Tendsto (fun n => F n X) atTop (𝓝 (ENNReal.ofReal (g X))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hX
    change (L X).toReal = g X
    rw [show L X = ENNReal.ofReal (g X) from ht'.liminf_eq,
      ENNReal.toReal_ofReal (hg X)]
  have hiL : Integrable (fun X => (L X).toReal) P := by
    refine ⟨(ENNReal.measurable_toReal.comp hL).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    refine lt_of_le_of_lt ?_ hfin
    refine lintegral_mono fun X => ?_
    rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
      Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  refine ⟨hiL.congr he, ?_⟩
  rw [← integral_congr_ae he,
    integral_toReal hL.aemeasurable (ae_lt_top' hL.aemeasurable hfin.ne)]
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hupper
  rwa [ENNReal.toReal_ofReal hC] at h

theorem scalar_limit {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (u : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (u n))
    (hi : ∀ n, Integrable (fun X => u n X ^ 2) P)
    (hd : ∀ m n : ℕ, (∫ X, (u n X - u m X) ^ 2 ∂P) ≤
      2 * ((1 / 4 : ℝ) ^ n + (1 / 4 : ℝ) ^ m)) :
    convergesMS P u (fun X => u 0 X + ∑' n : ℕ, (u (n + 1) X - u n X)) := by
  have hdm (n m : ℕ) : Measurable (fun X => (u n X - u m X) ^ 2) :=
    (show Continuous (fun r : ℝ => r ^ 2) by fun_prop).measurable.comp
      ((hm n).sub (hm m))
  have hdi (n m : ℕ) :
      Integrable (fun X => (u n X - u m X) ^ 2) P := by
    refine (((hi n).const_mul 2).add ((hi m).const_mul 2)).mono'
      (hdm n m).aestronglyMeasurable (Eventually.of_forall fun X => ?_)
    change ‖(u n X - u m X) ^ 2‖ ≤ 2 * u n X ^ 2 + 2 * u m X ^ 2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith only [sq_nonneg (u n X + u m X)]
  let d (n : ℕ) (X : Ω) := u (n + 1) X - u n X
  let v (X : Ω) := u 0 X + ∑' n : ℕ, d n X
  have hs : ∀ᵐ X ∂P, Summable (fun n => d n X) := by
    refine scalar_ae_summable (P := P) d
      (fun n => (hm (n + 1)).sub (hm n)) ?_
    intro n
    refine scalar_lintegral_norm_le (d n) (hdi (n + 1) n)
      ((1 / 2 : ℝ) ^ n) (by positivity) ?_
    refine (hd n (n + 1)).trans ?_
    have hpow : ((1 / 2 : ℝ) ^ n) ^ 2 = (1 / 4 : ℝ) ^ n := by
      rw [sq, ← mul_pow, show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num]
    rw [hpow, pow_succ]
    linarith only [show 0 ≤ (1 / 4 : ℝ) ^ n by positivity]
  have ht : ∀ᵐ X ∂P, Tendsto (fun n => u n X) atTop (𝓝 (v X)) := by
    filter_upwards [hs] with X hX
    have htel (N : ℕ) :
        u 0 X + (∑ n ∈ Finset.range N, d n X) = u N X := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ← add_assoc, ih]
        change u N X + (u (N + 1) X - u N X) = u (N + 1) X
        ring
    have hsum : Tendsto
        (fun N : ℕ => u 0 X + ∑ n ∈ Finset.range N, d n X)
        atTop (𝓝 (v X)) :=
      (tendsto_const_nhds (x := u 0 X)).add hX.hasSum.tendsto_sum_nat
    exact hsum.congr' (Eventually.of_forall htel)
  have hgeo : Tendsto (fun n : ℕ => (1 / 4 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have herr (n : ℕ) :
      Integrable (fun X => (u n X - v X) ^ 2) P ∧
      (∫ X, (u n X - v X) ^ 2 ∂P) ≤ 4 * (1 / 4 : ℝ) ^ n := by
    refine scalar_fatou (P := P) (fun m X => (u n X - u m X) ^ 2)
      (fun X => (u n X - v X) ^ 2) (hdm n) (hdi n)
      (fun _ _ => sq_nonneg _) (fun _ => sq_nonneg _) ?_
      (4 * (1 / 4 : ℝ) ^ n) (by positivity) ?_
    · filter_upwards [ht] with X hX
      exact ((tendsto_const_nhds (x := u n X)).sub hX).pow 2
    · have hn : 0 < (1 / 4 : ℝ) ^ n := by positivity
      filter_upwards [hgeo.eventually (Iio_mem_nhds hn)] with m hm'
      have hmn : (1 / 4 : ℝ) ^ m < (1 / 4 : ℝ) ^ n := hm'
      refine (hd m n).trans ?_
      linarith only [hmn]
  have hlim : Tendsto (fun n : ℕ => 4 * (1 / 4 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hgeo.const_mul (4 : ℝ)
  change convergesMS P u v
  exact ⟨fun n => (herr n).1,
    squeeze_zero (fun n => integral_nonneg fun X => sq_nonneg _)
      (fun n => (herr n).2) hlim⟩

end ShellRigidity
