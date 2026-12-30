-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import FirstShell.Proofs.UnitGapBasics
public import FirstShell.Proofs.LaguerreFourier
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.Algebra.Monoid

/-!
# Vague-Topology Measurability, Campbell–Mecke Identity, and Diffraction Existence/Uniqueness

Version 1.00. Proves the measure-theoretic core of Part I §1 of the first diffraction shell paper:
1. Borel measurability of `countingMeasureOf`, `pairMeasureOf`, and `pairDiffMeasure` on
   `CountingMeasure` with respect to the vague topology.
2. Master Campbell–Mecke theorem: for any `StationaryUnitGapLaw P`,
   `P.bind countingMeasureOf = (1 / 2) • volume` and
   `P.bind pairMeasureOf = volume.prod (autocorr P)`.
3. Corollaries: `campbell_pairDiff`, `(1 / 2) ≤ autocorr P {0}`, reflection symmetry of
   `autocorr P`, and uniform local bounds on `autocorr P`.
4. Existence, uniqueness, unit-ball gap (`η {0} = 1`, `η (B(0,1) \ {0}) = 0`), and
   reflection symmetry of the normalized diffraction measure `η` (`autocorr_and_diffraction_props`),
   proved via finite-box Fourier periodograms and Mathlib's Prokhorov compactness.
-/

@[expose] public section
noncomputable section

namespace FirstShell.CampbellDiffraction

open Real MeasureTheory Filter FourierTransform FirstShell.UnitGapBasics FirstShell.LaguerreFourier
open scoped InnerProductSpace SchwartzMap Topology ENNReal Classical

/-! ### Helper lemmas for Mathlib 4.37.1 Bochner/measure API -/

private lemma integral_re_complex {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : Integrable f μ) : (∫ a, f a ∂μ).re = ∫ a, (f a).re ∂μ :=
  (Complex.reCLM.integral_comp_comm hf).symm

private lemma integral_im_complex {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : Integrable f μ) : (∫ a, f a ∂μ).im = ∫ a, (f a).im ∂μ :=
  (Complex.imCLM.integral_comp_comm hf).symm

private lemma integral_ofReal_complex {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : Integrable f μ) : (∫ a, (f a : ℂ) ∂μ) = ((∫ a, f a ∂μ : ℝ) : ℂ) :=
  Complex.ofRealCLM.integral_comp_comm hf

private lemma measurable_ennreal_tsum {α : Type*} [MeasurableSpace α] {f : ℕ → α → ℝ≥0∞}
    (hf : ∀ n, Measurable (f n)) : Measurable fun x => ∑' n, f n x := by
  have heq : (fun x => ∑' n, f n x) = fun x => ⨆ N : ℕ, ∑ n ∈ Finset.range N, f n x :=
    funext fun x => ENNReal.tsum_eq_iSup_nat
  rw [heq]
  exact Measurable.iSup fun N => Finset.measurable_sum _ fun n _ => hf n

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.add_apply, ih]

private lemma integrable_finset_sum_measure_iff {α E ι : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {s : Finset ι} {μ : ι → Measure α} {f : α → E} :
    Integrable f (∑ i ∈ s, μ i) ↔ ∀ i ∈ s, Integrable f (μ i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, integrable_add_measure, ih]
    simp [Finset.mem_insert]

private lemma integral_finset_sum_measure' {α E ι : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {s : Finset ι} {μ : ι → Measure α} {f : α → E} (hf : ∀ i ∈ s, Integrable f (μ i)) :
    ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      integral_add_measure (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_measure_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma enorm_eq_ofReal_norm {E : Type*} [NormedAddCommGroup E] (x : E) :
    ‖x‖ₑ = ENNReal.ofReal ‖x‖ := by
  rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]

private lemma gaussianSchwartz_re (a : ℝ) (ha : 0 < a) (ξ : E4) :
    ((gaussianSchwartz a ha) ξ).re = Real.exp (-a * ‖ξ‖ ^ 2) := by
  rw [gaussianSchwartz_apply, Complex.ofReal_re]

private lemma tendsto_finset_sum' {ι α : Type*} {l : Filter α} (s : Finset ι)
    (f : ι → α → ℝ) (g : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a => ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_prod' {ι α : Type*} {l : Filter α} (s : Finset ι)
    (f : ι → α → ℝ) (g : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a => ∏ i ∈ s, f i a) l (𝓝 (∏ i ∈ s, g i)) := by
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert x s hx ih =>
    simp_rw [Finset.prod_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_prod' {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∏ i ∈ s, f i a) := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert x s hx ih =>
    simp_rw [Finset.prod_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma volume_box_E4 (a b : Fin 4 → ℝ) :
    volume {x : E4 | ∀ i : Fin 4, a i ≤ x i ∧ x i < b i} =
      ∏ i : Fin 4, ENNReal.ofReal (b i - a i) := by
  have hmp := (PiLp.volume_preserving_toLp (Fin 4)).measure_preimage
    (s := {x : E4 | ∀ i : Fin 4, a i ≤ x i ∧ x i < b i})
    (by
      have h1 : {x : E4 | ∀ i : Fin 4, a i ≤ x i ∧ x i < b i} =
          ⋂ i : Fin 4, {x : E4 | a i ≤ x i ∧ x i < b i} := by ext x; simp
      rw [h1]
      exact (MeasurableSet.iInter fun i =>
        (isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)).measurableSet.inter
        (isOpen_lt (PiLp.continuous_apply 2 _ i) continuous_const).measurableSet).nullMeasurableSet)
  rw [← hmp]
  have hpre : (WithLp.toLp 2 : (Fin 4 → ℝ) → E4) ⁻¹' {x : E4 | ∀ i : Fin 4, a i ≤ x i ∧ x i < b i} =
      Set.univ.pi (fun i : Fin 4 => Set.Ico (a i) (b i)) := by
    ext x; simp [Set.mem_pi, Set.mem_Ico]
  rw [hpre, Real.volume_pi_Ico]

private lemma integrable_bind_ae {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure α} {m : α → Measure β} (hm : AEMeasurable m μ)
    {f : β → E} (hf_meas : Measurable f) (hf : Integrable f (μ.bind m)) :
    ∀ᵐ x ∂μ, Integrable f (m x) := by
  have hfin : ∫⁻ x, ∫⁻ y, ‖f y‖ₑ ∂(m x) ∂μ < ⊤ := by
    rw [← Measure.lintegral_bind hm hf_meas.enorm.aemeasurable]
    exact hf.hasFiniteIntegral
  exact (ae_lt_top' ((Measure.measurable_lintegral hf_meas.enorm).comp_aemeasurable hm) hfin.ne).mono
    fun x hx => ⟨hf_meas.aestronglyMeasurable, hx⟩

private lemma integral_bind_nonneg {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {m : α → Measure β} (hm : AEMeasurable m μ)
    {f : β → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ y, 0 ≤ f y) (hf : Integrable f (μ.bind m)) :
    ∫ y, f y ∂(μ.bind m) = ∫ x, ∫ y, f y ∂(m x) ∂μ := by
  have hlin : ∫⁻ y, ENNReal.ofReal (f y) ∂(μ.bind m) =
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (f y) ∂(m x) ∂μ :=
    Measure.lintegral_bind hm (ENNReal.measurable_ofReal.comp hf_meas).aemeasurable
  have hlhs : ∫⁻ y, ENNReal.ofReal (f y) ∂(μ.bind m) = ENNReal.ofReal (∫ y, f y ∂(μ.bind m)) :=
    (ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall hf_nn)).symm
  have hae_int := integrable_bind_ae hm hf_meas hf
  have hae_eq : (fun x => ∫⁻ y, ENNReal.ofReal (f y) ∂(m x)) =ᵐ[μ]
      fun x => ENNReal.ofReal (∫ y, f y ∂(m x)) :=
    hae_int.mono fun x hx => (ofReal_integral_eq_lintegral_ofReal hx (Eventually.of_forall hf_nn)).symm
  have hint_outer : Integrable (fun x => ∫ y, f y ∂(m x)) μ := by
    have hmeas_g : AEMeasurable (fun x => (∫⁻ y, ENNReal.ofReal (f y) ∂(m x)).toReal) μ :=
      ENNReal.measurable_toReal.comp_aemeasurable
        ((Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hf_meas)).comp_aemeasurable hm)
    have hae_toR : (fun x => (∫⁻ y, ENNReal.ofReal (f y) ∂(m x)).toReal) =ᵐ[μ]
        fun x => ∫ y, f y ∂(m x) :=
      hae_eq.mono fun x hx => by
        dsimp only at hx ⊢
        rw [hx, ENNReal.toReal_ofReal (integral_nonneg hf_nn)]
    refine ⟨(hmeas_g.congr hae_toR).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : (fun x => ‖∫ y, f y ∂(m x)‖ₑ) =ᵐ[μ] fun x => ENNReal.ofReal (∫ y, f y ∂(m x)) :=
      Eventually.of_forall fun x => by
        dsimp only
        rw [enorm_eq_ofReal_norm, Real.norm_of_nonneg (integral_nonneg hf_nn)]
    rw [lintegral_congr_ae hnorm, ← lintegral_congr_ae hae_eq, ← hlin, hlhs]
    exact ENNReal.ofReal_lt_top
  rw [hlhs, lintegral_congr_ae hae_eq,
    ← ofReal_integral_eq_lintegral_ofReal hint_outer (Eventually.of_forall fun _ => integral_nonneg hf_nn)] at hlin
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hf_nn)
    (integral_nonneg fun _ => integral_nonneg hf_nn)).mp hlin

private lemma integral_bind_real {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {m : α → Measure β} (hm : AEMeasurable m μ)
    {f : β → ℝ} (hf_meas : Measurable f) (hf : Integrable f (μ.bind m)) :
    Integrable (fun x => ∫ y, f y ∂(m x)) μ ∧
    ∫ y, f y ∂(μ.bind m) = ∫ x, ∫ y, f y ∂(m x) ∂μ := by
  let fp : β → ℝ := fun y => max (f y) 0
  let fm : β → ℝ := fun y => max (-f y) 0
  have hfp_m : Measurable fp := hf_meas.max measurable_const
  have hfm_m : Measurable fm := hf_meas.neg.max measurable_const
  have hfp_int : Integrable fp (μ.bind m) :=
    hf.norm.mono' hfp_m.aestronglyMeasurable (Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]; exact max_le (le_abs_self _) (abs_nonneg _))
  have hfm_int : Integrable fm (μ.bind m) :=
    hf.norm.mono' hfm_m.aestronglyMeasurable (Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]; exact max_le (neg_le_abs _) (abs_nonneg _))
  have hf_eq : f = fun y => fp y - fm y := funext fun y => by
    dsimp [fp, fm]; rcases le_total (f y) 0 with h | h <;> simp [max_eq_left, max_eq_right, h]
  have h1 := integral_bind_nonneg hm hfp_m (fun _ => le_max_right _ _) hfp_int
  have h2 := integral_bind_nonneg hm hfm_m (fun _ => le_max_right _ _) hfm_int
  have hae_p := integrable_bind_ae hm hfp_m hfp_int
  have hae_m := integrable_bind_ae hm hfm_m hfm_int
  have hint_nn : ∀ {h : β → ℝ} (hh_m : Measurable h) (hh_nn : ∀ y, 0 ≤ h y) (hh : Integrable h (μ.bind m)),
      Integrable (fun x => ∫ y, h y ∂(m x)) μ := fun {h} hh_m hh_nn hh => by
    have hae_h := integrable_bind_ae hm hh_m hh
    have hofR_m : Measurable fun y => ENNReal.ofReal (h y) := ENNReal.measurable_ofReal.comp hh_m
    have heq : (fun x => ∫⁻ y, ENNReal.ofReal (h y) ∂(m x)) =ᵐ[μ]
        fun x => ENNReal.ofReal (∫ y, h y ∂(m x)) :=
      hae_h.mono fun x hx => (ofReal_integral_eq_lintegral_ofReal hx (Eventually.of_forall hh_nn)).symm
    have hmeas : AEMeasurable (fun x => (∫⁻ y, ENNReal.ofReal (h y) ∂(m x)).toReal) μ :=
      ENNReal.measurable_toReal.comp_aemeasurable
        ((Measure.measurable_lintegral hofR_m).comp_aemeasurable hm)
    have hae_toR : (fun x => (∫⁻ y, ENNReal.ofReal (h y) ∂(m x)).toReal) =ᵐ[μ]
        fun x => ∫ y, h y ∂(m x) :=
      heq.mono fun x hx => by dsimp only at hx ⊢; rw [hx, ENNReal.toReal_ofReal (integral_nonneg hh_nn)]
    refine ⟨(hmeas.congr hae_toR).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : (fun x => ‖∫ y, h y ∂(m x)‖ₑ) =ᵐ[μ] fun x => ENNReal.ofReal (∫ y, h y ∂(m x)) :=
      Eventually.of_forall fun x => by dsimp only; rw [enorm_eq_ofReal_norm, Real.norm_of_nonneg (integral_nonneg hh_nn)]
    rw [lintegral_congr_ae hnorm, ← lintegral_congr_ae heq,
      ← Measure.lintegral_bind hm hofR_m.aemeasurable,
      ← ofReal_integral_eq_lintegral_ofReal hh (Eventually.of_forall hh_nn)]
    exact ENNReal.ofReal_lt_top
  have hint_p := hint_nn hfp_m (fun _ => le_max_right _ _) hfp_int
  have hint_m := hint_nn hfm_m (fun _ => le_max_right _ _) hfm_int
  have hae_sub : (fun x => (∫ y, fp y ∂(m x)) - ∫ y, fm y ∂(m x)) =ᵐ[μ] fun x => ∫ y, f y ∂(m x) :=
    (hae_p.and hae_m).mono fun x ⟨hp, hmx⟩ => by
      dsimp only; rw [← integral_sub hp hmx]; congr 1; exact hf_eq.symm
  refine ⟨(hint_p.sub hint_m).congr hae_sub, ?_⟩
  conv_lhs => rw [hf_eq]
  rw [integral_sub hfp_int hfm_int, h1, h2, ← integral_sub hint_p hint_m, integral_congr_ae hae_sub]

private lemma integral_bind_complex {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {m : α → Measure β} (hm : AEMeasurable m μ)
    {f : β → ℂ} (hf_meas : Measurable f) (hf : Integrable f (μ.bind m)) :
    ∫ y, f y ∂(μ.bind m) = ∫ x, ∫ y, f y ∂(m x) ∂μ := by
  have ⟨hre_int, hre⟩ := integral_bind_real hm (f := fun y => (f y).re)
    (Complex.continuous_re.measurable.comp hf_meas) hf.re
  have ⟨him_int, him⟩ := integral_bind_real hm (f := fun y => (f y).im)
    (Complex.continuous_im.measurable.comp hf_meas) hf.im
  have hae := integrable_bind_ae hm hf_meas hf
  have hint_outer : Integrable (fun x => ∫ y, f y ∂(m x)) μ := by
    have hcomb : Integrable (fun x => ((∫ y, (f y).re ∂(m x) : ℝ) : ℂ) +
        ((∫ y, (f y).im ∂(m x) : ℝ) : ℂ) * Complex.I) μ :=
      (Complex.ofRealCLM.integrable_comp hre_int).add
        ((Complex.ofRealCLM.integrable_comp him_int).mul_const Complex.I)
    refine hcomb.congr (hae.mono fun x hx => ?_)
    dsimp only
    rw [← integral_re_complex hx, ← integral_im_complex hx, Complex.re_add_im]
  apply Complex.ext
  · rw [integral_re_complex hf, hre, integral_re_complex hint_outer]
    refine integral_congr_ae (hae.mono fun x hx => (integral_re_complex hx).symm)
  · rw [integral_im_complex hf, him, integral_im_complex hint_outer]
    refine integral_congr_ae (hae.mono fun x hx => (integral_im_complex hx).symm)

/-! ### Part 1: Counting measures on `E4` and vague-topology measurability -/

/-- The Borel measure on `E4` associated to a `CountingMeasure` `X`. -/
def countingMeasureOf (X : CountingMeasure) : Measure E4 :=
  Measure.sum fun p : {x : E4 // X.mult x ≠ 0} =>
    (X.mult p.1 : ℝ≥0∞) • Measure.dirac p.1

/-- The pair-difference joint measure `∑_{p, q ∈ X} m(p) m(q) δ_{(p, p - q)}` on `E4 × E4`. -/
def pairMeasureOf (X : CountingMeasure) : Measure (E4 × E4) :=
  Measure.sum fun p : {x : E4 // X.mult x ≠ 0} =>
    (X.mult p.1 : ℝ≥0∞) •
      Measure.sum fun q : {y : E4 // X.mult y ≠ 0} =>
        (X.mult q.1 : ℝ≥0∞) • Measure.dirac (p.1, p.1 - q.1)

lemma measurable_testEval {f : E4 → ℝ} (hf : Continuous f) (hcs : HasCompactSupport f) :
    Measurable (CountingMeasure.testEval f) := by
  have hcont : Continuous (CountingMeasure.testEval f) := by
    let g0 : {g : E4 → ℝ // Continuous g ∧ HasCompactSupport g} := ⟨f, hf, hcs⟩
    have h1 : Continuous (fun X : CountingMeasure =>
        fun g : {g : E4 → ℝ // Continuous g ∧ HasCompactSupport g} => CountingMeasure.testEval g.1 X) :=
      continuous_induced_dom
    exact (continuous_apply g0).comp h1
  exact hcont.measurable

lemma countingMeasureOf_apply (X : CountingMeasure) {s : Set E4} (hs : MeasurableSet s) :
    countingMeasureOf X s =
      ∑' p : {x : E4 // X.mult x ≠ 0}, if p.1 ∈ s then (X.mult p.1 : ℝ≥0∞) else 0 := by
  unfold countingMeasureOf
  rw [Measure.sum_apply _ hs]
  congr 1; ext p
  simp [Measure.dirac_apply' _ hs, Set.indicator]

lemma countingMeasureOf_ball_lt_top (X : CountingMeasure) (r : ℝ) :
    countingMeasureOf X (Metric.ball (0 : E4) r) < ⊤ := by
  rw [countingMeasureOf_apply X Metric.isOpen_ball.measurableSet]
  have hfin : {p : {x : E4 // X.mult x ≠ 0} | p.1 ∈ Metric.ball (0 : E4) r}.Finite := by
    have hsub : Subtype.val '' {p : {x : E4 // X.mult x ≠ 0} | p.1 ∈ Metric.ball (0 : E4) r} ⊆
        {x : E4 | ‖x‖ < r ∧ X.mult x ≠ 0} := by
      rintro x ⟨p, hp, rfl⟩
      exact ⟨by simpa [Metric.mem_ball, dist_zero_right] using hp, p.2⟩
    exact ((X.finite_support r).subset hsub).of_finite_image Subtype.val_injective.injOn
  rw [tsum_eq_sum (s := hfin.toFinset)]
  · exact ENNReal.sum_lt_top.mpr fun p _ => by split_ifs <;> simp
  · intro p hp
    have hnot : p.1 ∉ Metric.ball (0 : E4) r := fun h => hp (hfin.mem_toFinset.mpr h)
    simp [hnot]

lemma countingMeasureOf_isFiniteMeasureOnCompacts (X : CountingMeasure) :
    IsFiniteMeasureOnCompacts (countingMeasureOf X) := by
  refine ⟨fun K hK => ?_⟩
  obtain ⟨r, hr⟩ := hK.isBounded.subset_ball (0 : E4)
  exact lt_of_le_of_lt (measure_mono hr) (countingMeasureOf_ball_lt_top X r)

lemma countingMeasureOf_sigmaFinite (X : CountingMeasure) : SigmaFinite (countingMeasureOf X) := by
  haveI := countingMeasureOf_isFiniteMeasureOnCompacts X
  infer_instance

lemma measurable_countingMeasureOf_open_bounded {U : Set E4} (hUopen : IsOpen U)
    (hUbdd : Bornology.IsBounded U) :
    Measurable fun X : CountingMeasure => countingMeasureOf X U := by
  obtain ⟨R, hRsub⟩ := hUbdd.subset_closedBall (0 : E4)
  have hR_nn : 0 ≤ max R 1 := le_trans zero_le_one (le_max_right R 1)
  have hUsub : U ⊆ Metric.closedBall (0 : E4) (max R 1) :=
    hRsub.trans (Metric.closedBall_subset_closedBall (le_max_left R 1))
  let χ : ℕ → E4 → ℝ := fun k x => min 1 ((k + 1 : ℝ) * Metric.infDist x Uᶜ)
  have hχ_cont : ∀ k, Continuous (χ k) := fun k =>
    continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt Uᶜ))
  have hχ_cs : ∀ k, HasCompactSupport (χ k) := fun k => by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E4) (max R 1)) ?_
    intro x hx
    apply hUsub
    by_contra hnot
    have hd : Metric.infDist x Uᶜ = 0 := Metric.infDist_zero_of_mem hnot
    simp [χ, hd] at hx
  have hχ_mono : ∀ x, Monotone (fun k => χ k x) := fun x j k hjk =>
    min_le_min_left 1 (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hjk 1)
      Metric.infDist_nonneg)
  have hχ_tendsto : ∀ x, Tendsto (fun k => χ k x) atTop (𝓝 (if x ∈ U then 1 else 0)) := by
    intro x
    by_cases hx : x ∈ U
    · rw [if_pos hx]
      have hUc_ne : Uᶜ.Nonempty := by
        refine ⟨WithLp.toLp 2 (fun _ => max R 1 + 1), fun hmem => ?_⟩
        have hb := hUsub hmem
        rw [Metric.mem_closedBall, dist_zero_right] at hb
        have hc0 : |max R 1 + 1| ≤ ‖WithLp.toLp 2 (fun _ : Fin 4 => max R 1 + 1)‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 (fun _ : Fin 4 => max R 1 + 1)) 0
        rw [abs_of_nonneg (by positivity)] at hc0
        linarith
      have hdpos : 0 < Metric.infDist x Uᶜ :=
        (hUopen.isClosed_compl.notMem_iff_infDist_pos hUc_ne).mp (fun h => h hx)
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist x Uᶜ)
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun k hk => ?_⟩)
      symm
      apply min_eq_left
      have h1 : 1 / Metric.infDist x Uᶜ < (k + 1 : ℝ) :=
        lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hk)
      exact ((div_lt_iff₀ hdpos).mp h1).le
    · rw [if_neg hx]
      have hd : Metric.infDist x Uᶜ = 0 := Metric.infDist_zero_of_mem hx
      simp [χ, hd]
  have heq : (fun X : CountingMeasure => countingMeasureOf X U) =
      fun X => ⨆ k : ℕ, ENNReal.ofReal (CountingMeasure.testEval (χ k) X) := by
    ext X
    let W := X.window (max R 1 + 1)
    have hte_eq : ∀ k, CountingMeasure.testEval (χ k) X = ∑ x ∈ W, (X.mult x : ℝ) * χ k x := by
      intro k
      unfold CountingMeasure.testEval
      refine tsum_eq_sum fun x hx => ?_
      by_cases hmx : X.mult x = 0
      · simp [hmx]
      · have hxU : x ∉ U := fun hmem => by
          apply hx
          have hnorm : ‖x‖ ≤ max R 1 := by
            have := hUsub hmem; rwa [Metric.mem_closedBall, dist_zero_right] at this
          exact (X.finite_support (max R 1 + 1)).mem_toFinset.mpr ⟨by linarith, hmx⟩
        have hd : Metric.infDist x Uᶜ = 0 := Metric.infDist_zero_of_mem hxU
        simp [χ, hd]
    have hlhs : countingMeasureOf X U =
        ENNReal.ofReal (∑ x ∈ W, (X.mult x : ℝ) * (if x ∈ U then 1 else 0)) := by
      rw [countingMeasureOf_apply X hUopen.measurableSet,
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      have hsub : ∀ p : {x : E4 // X.mult x ≠ 0}, p.1 ∈ U → p.1 ∈ W := fun p hp => by
        have hnorm : ‖p.1‖ ≤ max R 1 := by
          have := hUsub hp; rwa [Metric.mem_closedBall, dist_zero_right] at this
        exact (X.finite_support (max R 1 + 1)).mem_toFinset.mpr ⟨by linarith, p.2⟩
      let Sfin : Finset {x : E4 // X.mult x ≠ 0} :=
        W.attach.map ⟨fun x => ⟨x.1, ((X.finite_support _).mem_toFinset.mp x.2).2⟩,
          fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
      rw [tsum_eq_sum (s := Sfin)]
      · rw [Finset.sum_map]
        have hattach := Finset.sum_attach W fun x : E4 => if x ∈ U then (X.mult x : ℝ≥0∞) else 0
        refine hattach.trans ?_
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ U <;> simp [hx]
      · intro p hp
        have hnot : p.1 ∉ U := fun hmem => by
          apply hp
          refine Finset.mem_map.mpr ⟨⟨p.1, hsub p hmem⟩, Finset.mem_attach _ _, rfl⟩
        simp [hnot]
    rw [hlhs]
    have htend : Tendsto (fun k => ENNReal.ofReal (CountingMeasure.testEval (χ k) X)) atTop
        (𝓝 (ENNReal.ofReal (∑ x ∈ W, (X.mult x : ℝ) * (if x ∈ U then 1 else 0)))) := by
      simp_rw [hte_eq]
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      exact tendsto_finset_sum' W _ _ fun x _ => (hχ_tendsto x).const_mul _
    have hmono : Monotone (fun k => ENNReal.ofReal (CountingMeasure.testEval (χ k) X)) := fun j k hjk => by
      simp_rw [hte_eq]
      exact ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (hχ_mono x hjk) (Nat.cast_nonneg _))
    exact tendsto_nhds_unique htend (tendsto_atTop_iSup hmono)
  rw [heq]
  exact Measurable.iSup fun k => ENNReal.measurable_ofReal.comp (measurable_testEval (hχ_cont k) (hχ_cs k))

theorem measurable_countingMeasureOf : Measurable countingMeasureOf := by
  refine Measure.measurable_of_measurable_coe countingMeasureOf fun s hs => ?_
  -- First show X ↦ countingMeasureOf X (s ∩ ball 0 n) is measurable for every n : ℕ via Dynkin π-λ!
  have hball_meas : ∀ (n : ℕ) (t : Set E4), MeasurableSet t →
      Measurable fun X : CountingMeasure => countingMeasureOf X (t ∩ Metric.ball (0 : E4) n) := by
    intro n t ht
    let B := Metric.ball (0 : E4) (n : ℝ)
    have hB_open : IsOpen B := Metric.isOpen_ball
    have hB_bdd : Bornology.IsBounded B := Metric.isBounded_ball
    refine MeasurableSpace.induction_on_inter
      (C := fun u _ => Measurable fun X : CountingMeasure => countingMeasureOf X (u ∩ B))
      (s := {u : Set E4 | IsOpen u}) (BorelSpace.measurable_eq.trans rfl)
      (fun u hu v hv _ => Set.mem_setOf_eq.mpr (IsOpen.inter (Set.mem_setOf_eq.mp hu) (Set.mem_setOf_eq.mp hv))) ?_ ?_ ?_ ?_ t ht
    · simp
    · intro u hu
      exact measurable_countingMeasureOf_open_bounded (hu.inter hB_open)
        (hB_bdd.subset Set.inter_subset_right)
    · intro u hu ih
      have hsub : (fun X : CountingMeasure => countingMeasureOf X (uᶜ ∩ B)) =
          fun X => countingMeasureOf X B - countingMeasureOf X (u ∩ B) := by
        ext X
        have hdiff : uᶜ ∩ B = B \ (u ∩ B) := by ext x; simp [and_comm]
        rw [hdiff, measure_diff Set.inter_subset_right (hu.inter hB_open.measurableSet).nullMeasurableSet
          (lt_of_le_of_lt (measure_mono Set.inter_subset_right) (countingMeasureOf_ball_lt_top X n)).ne]
      rw [hsub]
      exact (measurable_countingMeasureOf_open_bounded hB_open hB_bdd).sub ih
    · intro f hdisj hf ih
      have hunion : (fun X : CountingMeasure => countingMeasureOf X ((⋃ i, f i) ∩ B)) =
          fun X => ∑' i : ℕ, countingMeasureOf X (f i ∩ B) := by
        ext X
        rw [Set.iUnion_inter, measure_iUnion]
        · exact fun i j hij => (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left
        · exact fun i => (hf i).inter hB_open.measurableSet
      rw [hunion]
      exact measurable_ennreal_tsum ih
  have hsup : (fun X : CountingMeasure => countingMeasureOf X s) =
      fun X => ⨆ n : ℕ, countingMeasureOf X (s ∩ Metric.ball (0 : E4) n) := by
    ext X
    have hunion : s = ⋃ n : ℕ, s ∩ Metric.ball (0 : E4) n := by
      ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Metric.mem_ball, dist_zero_right]
      exact ⟨fun hx => let ⟨n, hn⟩ := exists_nat_gt ‖x‖; ⟨n, hx, hn⟩, fun ⟨_, hx, _⟩ => hx⟩
    have hmono : Monotone (fun n : ℕ => s ∩ Metric.ball (0 : E4) n) := fun i j hij =>
      Set.inter_subset_inter_right s (Metric.ball_subset_ball (by exact_mod_cast hij))
    conv_lhs => rw [hunion]
    exact hmono.measure_iUnion
  rw [hsup]
  exact Measurable.iSup fun n => hball_meas n s hs

lemma pairMeasureOf_eq_prod_map (X : CountingMeasure) :
    pairMeasureOf X =
      ((countingMeasureOf X).prod (countingMeasureOf X)).map (fun pq : E4 × E4 => (pq.1, pq.1 - pq.2)) := by
  haveI := countingMeasureOf_sigmaFinite X
  have hmap_meas : Measurable (fun pq : E4 × E4 => (pq.1, pq.1 - pq.2)) :=
    continuous_fst.measurable.prodMk (continuous_fst.sub continuous_snd).measurable
  ext s hs
  rw [Measure.map_apply hmap_meas hs, Measure.prod_apply (hmap_meas hs)]
  unfold pairMeasureOf
  rw [Measure.sum_apply _ hs]
  have hlhs_int : (∫⁻ p : E4, countingMeasureOf X (Prod.mk p ⁻¹' ((fun pq : E4 × E4 => (pq.1, pq.1 - pq.2)) ⁻¹' s))
        ∂(countingMeasureOf X)) =
      ∑' p : {x : E4 // X.mult x ≠ 0}, (X.mult p.1 : ℝ≥0∞) *
        countingMeasureOf X {q : E4 | (p.1, p.1 - q) ∈ s} := by
    have hmeas_l : Measurable fun p : E4 =>
        countingMeasureOf X (Prod.mk p ⁻¹' ((fun pq : E4 × E4 => (pq.1, pq.1 - pq.2)) ⁻¹' s)) :=
      measurable_measure_prodMk_left (hmap_meas hs)
    conv_lhs => rw [show countingMeasureOf X = Measure.sum fun p : {x : E4 // X.mult x ≠ 0} =>
      (X.mult p.1 : ℝ≥0∞) • Measure.dirac p.1 from rfl]
    rw [lintegral_sum_measure]
    congr 1; ext p
    rw [lintegral_smul_measure, smul_eq_mul]
    congr 1
    exact lintegral_dirac' p.1 hmeas_l
  rw [hlhs_int]
  congr 1; ext p
  rw [Measure.smul_apply, smul_eq_mul, Measure.sum_apply _ hs]
  congr 1
  have hms : MeasurableSet {q : E4 | (p.1, p.1 - q) ∈ s} :=
    hs.preimage (measurable_const.prodMk (measurable_const.sub measurable_id))
  rw [countingMeasureOf_apply X hms]
  congr 1; ext q
  simp [Measure.dirac_apply' _ hs, Set.indicator]

theorem measurable_pairMeasureOf : Measurable pairMeasureOf := by
  -- First show X ↦ (countingMeasureOf X).prod (countingMeasureOf X) is measurable via Dynkin π-λ on rectangles!
  have hprod_meas : Measurable fun X : CountingMeasure => (countingMeasureOf X).prod (countingMeasureOf X) := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have hball_meas : ∀ (n : ℕ) (t : Set (E4 × E4)), MeasurableSet t →
        Measurable fun X : CountingMeasure =>
          ((countingMeasureOf X).prod (countingMeasureOf X))
            (t ∩ (Metric.ball (0 : E4) n ×ˢ Metric.ball (0 : E4) n)) := by
      intro n t ht
      let Bn := Metric.ball (0 : E4) (n : ℝ)
      let BB := Bn ×ˢ Bn
      have hBn_m : MeasurableSet Bn := Metric.isOpen_ball.measurableSet
      have hBB_m : MeasurableSet BB := hBn_m.prod hBn_m
      have hBB_fin : ∀ X : CountingMeasure, ((countingMeasureOf X).prod (countingMeasureOf X)) BB < ⊤ := fun X => by
        haveI := countingMeasureOf_sigmaFinite X
        rw [Measure.prod_prod]
        exact ENNReal.mul_lt_top (countingMeasureOf_ball_lt_top X n) (countingMeasureOf_ball_lt_top X n)
      refine MeasurableSpace.induction_on_inter
        (C := fun u _ => Measurable fun X : CountingMeasure =>
          ((countingMeasureOf X).prod (countingMeasureOf X)) (u ∩ BB))
        (s := Set.image2 (· ×ˢ ·) {a : Set E4 | MeasurableSet a} {b : Set E4 | MeasurableSet b})
        (generateFrom_prod.symm)
        (by
          rintro _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ _ ⟨a₂, ha₂, b₂, hb₂, rfl⟩ _
          exact ⟨a₁ ∩ a₂, Set.mem_setOf_eq.mpr (MeasurableSet.inter (Set.mem_setOf_eq.mp ha₁) (Set.mem_setOf_eq.mp ha₂)),
            b₁ ∩ b₂, Set.mem_setOf_eq.mpr (MeasurableSet.inter (Set.mem_setOf_eq.mp hb₁) (Set.mem_setOf_eq.mp hb₂)),
            Set.prod_inter_prod.symm⟩)
        ?_ ?_ ?_ ?_ t ht
      · simp
      · rintro _ ⟨a, ha, b, hb, rfl⟩
        have heq : (fun X : CountingMeasure => ((countingMeasureOf X).prod (countingMeasureOf X)) ((a ×ˢ b) ∩ BB)) =
            fun X => countingMeasureOf X (a ∩ Bn) * countingMeasureOf X (b ∩ Bn) := by
          ext X
          haveI := countingMeasureOf_sigmaFinite X
          rw [Set.prod_inter_prod, Measure.prod_prod]
        rw [heq]
        exact (Measure.measurable_coe (ha.inter hBn_m) |>.comp measurable_countingMeasureOf).mul
          (Measure.measurable_coe (hb.inter hBn_m) |>.comp measurable_countingMeasureOf)
      · intro u hu ih
        have hsub : (fun X : CountingMeasure => ((countingMeasureOf X).prod (countingMeasureOf X)) (uᶜ ∩ BB)) =
            fun X => ((countingMeasureOf X).prod (countingMeasureOf X)) BB -
              ((countingMeasureOf X).prod (countingMeasureOf X)) (u ∩ BB) := by
          ext X
          have hdiff : uᶜ ∩ BB = BB \ (u ∩ BB) := by ext x; simp [and_comm]
          rw [hdiff, measure_diff Set.inter_subset_right (hu.inter hBB_m).nullMeasurableSet
            (lt_of_le_of_lt (measure_mono Set.inter_subset_right) (hBB_fin X)).ne]
        have hBB_meas : Measurable fun X : CountingMeasure =>
            ((countingMeasureOf X).prod (countingMeasureOf X)) BB := by
          have heq : (fun X : CountingMeasure => ((countingMeasureOf X).prod (countingMeasureOf X)) BB) =
              fun X => countingMeasureOf X Bn * countingMeasureOf X Bn := by
            ext X; haveI := countingMeasureOf_sigmaFinite X; rw [Measure.prod_prod]
          rw [heq]
          exact (Measure.measurable_coe hBn_m |>.comp measurable_countingMeasureOf).mul
            (Measure.measurable_coe hBn_m |>.comp measurable_countingMeasureOf)
        rw [hsub]
        exact hBB_meas.sub ih
      · intro f hdisj hf ih
        have hunion : (fun X : CountingMeasure => ((countingMeasureOf X).prod (countingMeasureOf X)) ((⋃ i, f i) ∩ BB)) =
            fun X => ∑' i : ℕ, ((countingMeasureOf X).prod (countingMeasureOf X)) (f i ∩ BB) := by
          ext X
          rw [Set.iUnion_inter, measure_iUnion]
          · exact fun i j hij => (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left
          · exact fun i => (hf i).inter hBB_m
        rw [hunion]
        exact measurable_ennreal_tsum ih
    have hsup : (fun X : CountingMeasure => ((countingMeasureOf X).prod (countingMeasureOf X)) s) =
        fun X => ⨆ n : ℕ, ((countingMeasureOf X).prod (countingMeasureOf X))
          (s ∩ (Metric.ball (0 : E4) n ×ˢ Metric.ball (0 : E4) n)) := by
      ext X
      have hunion : s = ⋃ n : ℕ, s ∩ (Metric.ball (0 : E4) n ×ˢ Metric.ball (0 : E4) n) := by
        ext ⟨x, y⟩; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_prod, Metric.mem_ball, dist_zero_right]
        exact ⟨fun h => let ⟨n, hn⟩ := exists_nat_gt (max ‖x‖ ‖y‖);
          ⟨n, h, lt_of_le_of_lt (le_max_left _ _) hn, lt_of_le_of_lt (le_max_right _ _) hn⟩,
          fun ⟨_, h, _⟩ => h⟩
      have hmono : Monotone (fun n : ℕ => s ∩ (Metric.ball (0 : E4) n ×ˢ Metric.ball (0 : E4) n)) := fun i j hij =>
        Set.inter_subset_inter_right s (Set.prod_mono
          (Metric.ball_subset_ball (by exact_mod_cast hij)) (Metric.ball_subset_ball (by exact_mod_cast hij)))
      conv_lhs => rw [hunion]
      exact hmono.measure_iUnion
    rw [hsup]
    exact Measurable.iSup fun n => hball_meas n s hs
  have hmap_meas : Measurable (fun pq : E4 × E4 => (pq.1, pq.1 - pq.2)) :=
    continuous_fst.measurable.prodMk (continuous_fst.sub continuous_snd).measurable
  refine Measure.measurable_of_measurable_coe pairMeasureOf fun s hs => ?_
  have heq : (fun X : CountingMeasure => pairMeasureOf X s) =
      fun X => ((countingMeasureOf X).prod (countingMeasureOf X)) ((fun pq : E4 × E4 => (pq.1, pq.1 - pq.2)) ⁻¹' s) := by
    ext X
    rw [pairMeasureOf_eq_prod_map X, Measure.map_apply hmap_meas hs]
  rw [heq]
  exact (Measure.measurable_coe (hmap_meas hs)).comp hprod_meas

lemma unitCube_measurableSet : MeasurableSet unitCube := by
  have heq : unitCube = ⋂ i : Fin 4, {x : E4 | 0 ≤ x i ∧ x i < 1} := by
    ext x; simp [unitCube]
  rw [heq]
  refine MeasurableSet.iInter fun i => ?_
  have hci : Continuous fun x : E4 => x i := PiLp.continuous_apply 2 _ i
  exact (isClosed_le continuous_const hci).measurableSet.inter
    (isOpen_lt hci continuous_const).measurableSet

lemma volume_unitCube : volume unitCube = 1 := by
  have heq : unitCube = {x : E4 | ∀ i : Fin 4, (0 : ℝ) ≤ x i ∧ x i < 1} := rfl
  rw [heq, volume_box_E4]
  simp

lemma pairDiffMeasure_apply_eq (X : CountingMeasure) {A : Set E4} (hA : MeasurableSet A) :
    pairDiffMeasure X A = pairMeasureOf X (unitCube ×ˢ A) := by
  unfold pairDiffMeasure pairMeasureOf
  rw [Measure.sum_apply _ hA, Measure.sum_apply _ (unitCube_measurableSet.prod hA)]
  have hinner : ∀ p : {x : E4 // X.mult x ≠ 0},
      ((X.mult p.1 : ℝ≥0∞) • Measure.sum fun q : {y : E4 // X.mult y ≠ 0} =>
        (X.mult q.1 : ℝ≥0∞) • Measure.dirac (p.1, p.1 - q.1)) (unitCube ×ˢ A) =
      if p.1 ∈ unitCube then
        ((X.mult p.1 : ℝ≥0∞) • Measure.sum fun q : {y : E4 // X.mult y ≠ 0} =>
          (X.mult q.1 : ℝ≥0∞) • Measure.dirac (p.1 - q.1)) A
      else 0 := by
    intro p
    by_cases hp : p.1 ∈ unitCube
    · rw [if_pos hp, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.sum_apply _ (unitCube_measurableSet.prod hA), Measure.sum_apply _ hA]
      congr 1; congr 1; ext q
      simp [Measure.dirac_apply' _ (unitCube_measurableSet.prod hA), Measure.dirac_apply' _ hA,
        Set.indicator, hp]
    · rw [if_neg hp, Measure.smul_apply, smul_eq_mul,
        Measure.sum_apply _ (unitCube_measurableSet.prod hA)]
      have h0 : ∀ q : {y : E4 // X.mult y ≠ 0},
          ((X.mult q.1 : ℝ≥0∞) • Measure.dirac (p.1, p.1 - q.1)) (unitCube ×ˢ A) = 0 := fun q => by
        simp [Measure.dirac_apply' _ (unitCube_measurableSet.prod hA), Set.indicator, hp]
      simp [h0]
  simp_rw [hinner]
  let e : {x : E4 // x ∈ unitCube ∧ X.mult x ≠ 0} ≃
      ↑{p : {x : E4 // X.mult x ≠ 0} | p.1 ∈ unitCube} :=
    { toFun := fun x => ⟨⟨x.1, x.2.2⟩, x.2.1⟩
      invFun := fun p => ⟨p.1.1, p.2, p.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← tsum_subtype_eq_of_support_subset (s := {p : {x : E4 // X.mult x ≠ 0} | p.1 ∈ unitCube})
    (fun p hp => by simp only [Function.mem_support, ne_eq, ite_eq_right_iff] at hp; by_contra h; exact hp fun h' => (h h').elim)]
  rw [← e.tsum_eq]
  congr 1; ext x; simp [e, x.2.1]

theorem measurable_pairDiffMeasure : Measurable pairDiffMeasure := by
  refine Measure.measurable_of_measurable_coe pairDiffMeasure fun A hA => ?_
  have heq : (fun X : CountingMeasure => pairDiffMeasure X A) =
      fun X => pairMeasureOf X (unitCube ×ˢ A) := funext fun X => pairDiffMeasure_apply_eq X hA
  rw [heq]
  exact (Measure.measurable_coe (unitCube_measurableSet.prod hA)).comp measurable_pairMeasureOf

lemma measurable_translate (t : E4) : Measurable (CountingMeasure.translate t) := by
  have hcont : Continuous (CountingMeasure.translate t) := by
    rw [continuous_induced_rng]
    refine continuous_pi fun f => ?_
    have hshift_cont : Continuous fun x : E4 => f.1 (x + t) := f.2.1.comp (continuous_id.add continuous_const)
    have hshift_cs : HasCompactSupport fun x : E4 => f.1 (x + t) :=
      f.2.2.comp_homeomorph (Homeomorph.addRight t)
    have heq : (fun X : CountingMeasure => ((fun Z g => CountingMeasure.testEval g.1 Z) ∘ CountingMeasure.translate t) X f) =
        CountingMeasure.testEval (fun x => f.1 (x + t)) := by
      ext X
      unfold CountingMeasure.testEval CountingMeasure.translate
      simpa [Function.comp_def] using (Equiv.addRight t).tsum_eq (fun y : E4 => (X.mult (y - t) : ℝ) * f.1 y) |>.symm
    rw [heq]
    let g0 : {g : E4 → ℝ // Continuous g ∧ HasCompactSupport g} := ⟨fun x => f.1 (x + t), hshift_cont, hshift_cs⟩
    have h1 : Continuous (fun X : CountingMeasure =>
        fun g : {g : E4 → ℝ // Continuous g ∧ HasCompactSupport g} => CountingMeasure.testEval g.1 X) :=
      continuous_induced_dom
    exact (continuous_apply g0).comp h1
  exact hcont.measurable

/-! ### Part 2: Master Campbell–Mecke Theorem (`M_single` and `M_pair`) -/

/-- Mean intensity measure `P.bind countingMeasureOf` on `E4`. -/
def meanIntensity (P : Measure CountingMeasure) : Measure E4 :=
  P.bind countingMeasureOf

/-- Mean joint pair-difference measure `P.bind pairMeasureOf` on `E4 × E4`. -/
def meanPairMeasure (P : Measure CountingMeasure) : Measure (E4 × E4) :=
  P.bind pairMeasureOf

lemma countingMeasureOf_translate (t : E4) (X : CountingMeasure) {s : Set E4} (hs : MeasurableSet s) :
    countingMeasureOf (CountingMeasure.translate t X) s = countingMeasureOf X ((t + ·) ⁻¹' s) := by
  have hs' : MeasurableSet ((fun x : E4 => t + x) ⁻¹' s) := hs.preimage (measurable_const_add t)
  rw [countingMeasureOf_apply _ hs, countingMeasureOf_apply _ hs']
  let e : {x : E4 // X.mult (x - t) ≠ 0} ≃ {y : E4 // X.mult y ≠ 0} :=
    { toFun := fun x => ⟨x.1 - t, x.2⟩
      invFun := fun y => ⟨y.1 + t, by simpa using y.2⟩
      left_inv := fun x => Subtype.ext (sub_add_cancel x.1 t)
      right_inv := fun y => Subtype.ext (add_sub_cancel_right y.1 t) }
  rw [← e.tsum_eq]
  congr 1; ext x
  simp only [CountingMeasure.translate, e, Equiv.coe_fn_mk, Set.mem_preimage]
  have heq : t + (x.1 - t) = x.1 := by abel
  rw [heq]

lemma pairMeasureOf_translate (t : E4) (X : CountingMeasure) {A B : Set E4}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    pairMeasureOf (CountingMeasure.translate t X) (A ×ˢ B) =
      pairMeasureOf X (((t + ·) ⁻¹' A) ×ˢ B) := by
  have hA' : MeasurableSet ((fun x : E4 => t + x) ⁻¹' A) := hA.preimage (measurable_const_add t)
  unfold pairMeasureOf
  rw [Measure.sum_apply _ (hA.prod hB), Measure.sum_apply _ (hA'.prod hB)]
  let e : {x : E4 // X.mult (x - t) ≠ 0} ≃ {y : E4 // X.mult y ≠ 0} :=
    { toFun := fun x => ⟨x.1 - t, x.2⟩
      invFun := fun y => ⟨y.1 + t, by simpa using y.2⟩
      left_inv := fun x => Subtype.ext (sub_add_cancel x.1 t)
      right_inv := fun y => Subtype.ext (add_sub_cancel_right y.1 t) }
  rw [← e.tsum_eq]
  congr 1; ext p
  simp only [CountingMeasure.translate, e, Equiv.coe_fn_mk, Measure.smul_apply, smul_eq_mul]
  congr 1
  rw [Measure.sum_apply _ (hA.prod hB), Measure.sum_apply _ (hA'.prod hB), ← e.tsum_eq]
  congr 1; ext q
  simp only [e, Equiv.coe_fn_mk, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (hA.prod hB), Measure.dirac_apply' _ (hA'.prod hB),
    Set.indicator, Set.mem_prod, Set.mem_preimage]
  have h1 : t + (p.1 - t) = p.1 := by abel
  have h2 : p.1 - t - (q.1 - t) = p.1 - q.1 := by abel
  rw [h1, h2]
  rfl

theorem meanIntensity_eq_half_volume (P : Measure CountingMeasure) (hP : StationaryUnitGapLaw P) :
    meanIntensity P = (1 / 2 : ℝ≥0∞) • volume := by
  haveI : IsProbabilityMeasure P := hP.1
  obtain ⟨C₀, hC₀⟩ := unitGap_uniform_ball_bound
  have hfin : IsFiniteMeasureOnCompacts (meanIntensity P) := by
    refine ⟨fun K hK => ?_⟩
    obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : E4)
    have hR0 : 0 ≤ max R 1 := by positivity
    have hsub : K ⊆ Metric.ball (0 : E4) (max R 1) :=
      hR.trans (Metric.ball_subset_ball (le_max_left _ _))
    refine lt_of_le_of_lt (measure_mono hsub) ?_
    unfold meanIntensity
    rw [Measure.bind_apply Metric.isOpen_ball.measurableSet measurable_countingMeasureOf.aemeasurable]
    have hae : ∀ᵐ X ∂P, countingMeasureOf X (Metric.ball (0 : E4) (max R 1)) ≤
        ENNReal.ofReal ((C₀ : ℝ) * (4 * max R 1 + 7) ^ 4) := by
      filter_upwards [hP.2.1] with X ⟨hXtb, hXgap⟩
      have hbc := ballCount_le_poly (hC₀ X hXtb hXgap) hR0
      have heq : countingMeasureOf X (Metric.ball (0 : E4) (max R 1)) = (X.ballCount 0 (max R 1) : ℝ≥0∞) := by
        rw [countingMeasureOf_apply X Metric.isOpen_ball.measurableSet]
        unfold CountingMeasure.ballCount
        simp only [norm_zero, zero_add, dist_zero_right, Nat.cast_sum]
        let Sfin : Finset {x : E4 // X.mult x ≠ 0} :=
          (X.window (max R 1)).attach.map ⟨fun x => ⟨x.1, ((X.finite_support _).mem_toFinset.mp x.2).2⟩,
            fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
        rw [tsum_eq_sum (s := Sfin)]
        · rw [Finset.sum_map]
          have hattach := Finset.sum_attach (X.window (max R 1))
            fun x : E4 => if x ∈ Metric.ball (0 : E4) (max R 1) then (X.mult x : ℝ≥0∞) else 0
          refine hattach.trans ?_
          refine Finset.sum_congr rfl fun x hx => ?_
          have hlt : ‖x‖ < max R 1 := ((X.finite_support _).mem_toFinset.mp hx).1
          simp [Metric.mem_ball, dist_zero_right, hlt]
        · intro p hp
          have hnot : p.1 ∉ Metric.ball (0 : E4) (max R 1) := fun h => by
            apply hp; refine Finset.mem_map.mpr ⟨⟨p.1, (X.finite_support _).mem_toFinset.mpr
              ⟨by simpa [Metric.mem_ball, dist_zero_right] using h, p.2⟩⟩, Finset.mem_attach _ _, rfl⟩
          simp [hnot]
      rw [heq, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hbc
    calc ∫⁻ X, countingMeasureOf X (Metric.ball (0 : E4) (max R 1)) ∂P
        ≤ ∫⁻ _, ENNReal.ofReal ((C₀ : ℝ) * (4 * max R 1 + 7) ^ 4) ∂P := lintegral_mono_ae hae
      _ = ENNReal.ofReal ((C₀ : ℝ) * (4 * max R 1 + 7) ^ 4) := by simp
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hinv : (meanIntensity P).IsAddLeftInvariant := by
    refine ⟨fun t => ?_⟩
    ext s hs
    rw [Measure.map_apply (measurable_const_add t) hs]
    unfold meanIntensity
    rw [Measure.bind_apply hs measurable_countingMeasureOf.aemeasurable,
      Measure.bind_apply (hs.preimage (measurable_const_add t)) measurable_countingMeasureOf.aemeasurable]
    have hdirect : ∀ X : CountingMeasure,
        countingMeasureOf X ((t + ·) ⁻¹' s) = countingMeasureOf (CountingMeasure.translate t X) s :=
      fun X => (countingMeasureOf_translate t X hs).symm
    simp_rw [hdirect]
    have hmeas_s : Measurable fun X : CountingMeasure => countingMeasureOf X s :=
      (Measure.measurable_coe hs).comp measurable_countingMeasureOf
    rw [← lintegral_map hmeas_s (measurable_translate t), hP.2.2 t]
  have hsmul := Measure.isAddLeftInvariant_eq_smul (meanIntensity P) volume
  set c : ℝ≥0∞ := (meanIntensity P) unitCube
  have hc_eq : (Measure.addHaarScalarFactor (meanIntensity P) volume : ℝ≥0∞) = c := by
    have h1 := congrArg (fun μ : Measure E4 => μ unitCube) hsmul
    simp only [Measure.smul_apply, volume_unitCube, ENNReal.smul_def, smul_eq_mul, mul_one] at h1
    exact h1.symm
  have hmu_eq : meanIntensity P = c • volume := by
    rw [hsmul, ← hc_eq]; rfl
  -- Evaluate both sides on stdKernel (∫ stdKernel = 1, and ∑_p X.mult p * stdKernel p = 1/2 a.s.)!
  have hkern_int : ∫⁻ x : E4, ENNReal.ofReal (stdKernel x) ∂(meanIntensity P) = ENNReal.ofReal (1 / 2) := by
    unfold meanIntensity
    have hmeas_k : Measurable fun x : E4 => ENNReal.ofReal (stdKernel x) :=
      ENNReal.measurable_ofReal.comp stdKernel_continuous.measurable
    rw [Measure.lintegral_bind measurable_countingMeasureOf.aemeasurable hmeas_k.aemeasurable]
    have hae : ∀ᵐ X ∂P, (∫⁻ x : E4, ENNReal.ofReal (stdKernel x) ∂(countingMeasureOf X)) = ENNReal.ofReal (1 / 2) := by
      filter_upwards [hP.2.1] with X ⟨_, hXgap⟩
      unfold countingMeasureOf
      rw [lintegral_sum_measure]
      have hterm : ∀ p : {x : E4 // X.mult x ≠ 0},
          ∫⁻ x, ENNReal.ofReal (stdKernel x) ∂((X.mult p.1 : ℝ≥0∞) • Measure.dirac p.1) =
          ENNReal.ofReal ((X.mult p.1 : ℝ) * stdKernel p.1) := fun p => by
        rw [lintegral_smul_measure, smul_eq_mul, lintegral_dirac' _ hmeas_k,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      simp_rw [hterm]
      have hs := unitGap_stdKernel_hasSum hXgap le_rfl (0 : E4)
      simp only [one_pow, inv_one, one_mul, sub_zero, one_smul] at hs
      have hsub : (∑' p : {x : E4 // X.mult x ≠ 0}, (X.mult p.1 : ℝ) * stdKernel p.1) = 1 / 2 := by
        rw [← hs.tsum_eq]
        exact tsum_subtype_eq_of_support_subset
          (f := fun x : E4 => (X.mult x : ℝ) * stdKernel x)
          (s := {x : E4 | X.mult x ≠ 0}) fun x hx => by
            intro h0; exact hx (by simp [h0])
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg (Nat.cast_nonneg _) (stdKernel_nonneg _))
        (hs.summable.subtype _), hsub]
    rw [lintegral_congr_ae hae]; simp
  rw [hmu_eq, lintegral_smul_measure, smul_eq_mul] at hkern_int
  have hvol_kern : ∫⁻ x : E4, ENNReal.ofReal (stdKernel x) ∂volume = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal stdKernel_integrable (Eventually.of_forall stdKernel_nonneg),
      stdKernel_integral_one, ENNReal.ofReal_one]
  rw [hvol_kern, mul_one] at hkern_int
  rw [hmu_eq, hkern_int]
  congr 1
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

lemma autocorr_ball_lt_top (P : Measure CountingMeasure) (hP : StationaryUnitGapLaw P) (R : ℝ) :
    autocorr P (Metric.ball (0 : E4) R) < ⊤ := by
  haveI : IsProbabilityMeasure P := hP.1
  obtain ⟨C₀, hC₀⟩ := unitGap_uniform_ball_bound
  have hR1 : 0 ≤ max R 1 + 3 := by positivity
  unfold autocorr
  rw [Measure.bind_apply Metric.isOpen_ball.measurableSet measurable_pairDiffMeasure.aemeasurable]
  have hae : ∀ᵐ X ∂P, pairDiffMeasure X (Metric.ball (0 : E4) R) ≤
      ENNReal.ofReal ((C₀ : ℝ) * (4 * 3 + 7) ^ 4) *
        ENNReal.ofReal ((C₀ : ℝ) * (4 * (max R 1 + 3) + 7) ^ 4) := by
    filter_upwards [hP.2.1] with X ⟨hXtb, hXgap⟩
    have hmap_m : Measurable (fun pq : E4 × E4 => (pq.1, pq.1 - pq.2)) :=
      continuous_fst.measurable.prodMk (continuous_fst.sub continuous_snd).measurable
    rw [pairDiffMeasure_apply_eq X Metric.isOpen_ball.measurableSet, pairMeasureOf_eq_prod_map X,
      Measure.map_apply hmap_m (unitCube_measurableSet.prod Metric.isOpen_ball.measurableSet)]
    have hsub : (fun pq : E4 × E4 => (pq.1, pq.1 - pq.2)) ⁻¹' (unitCube ×ˢ Metric.ball (0 : E4) R) ⊆
        Metric.ball (0 : E4) 3 ×ˢ Metric.ball (0 : E4) (max R 1 + 3) := by
      rintro ⟨p, q⟩ ⟨hp, hpq⟩
      have hp3 : ‖p‖ < 3 := by
        have hsq : ‖p‖ ^ 2 < 4 := by
          rw [EuclideanSpace.norm_sq_eq]
          have hc : ∀ i : Fin 4, ‖p i‖ ^ 2 < 1 := fun i => by
            have ⟨h0, h1⟩ := hp i
            rw [Real.norm_eq_abs, abs_of_nonneg h0]; nlinarith
          calc ∑ i : Fin 4, ‖p i‖ ^ 2 < ∑ _i : Fin 4, (1 : ℝ) :=
                Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hc i
            _ = 4 := by norm_num
        nlinarith [norm_nonneg p]
      refine ⟨by simpa [Metric.mem_ball, dist_zero_right] using hp3, ?_⟩
      rw [Metric.mem_ball, dist_zero_right] at hpq ⊢
      have hq : ‖q‖ ≤ ‖p‖ + ‖p - q‖ := by
        have := norm_sub_le p (p - q); simpa using this
      have := le_max_left R 1
      linarith
    haveI := countingMeasureOf_sigmaFinite X
    have hcnt_ball : ∀ r : ℝ, 0 ≤ r →
        countingMeasureOf X (Metric.ball (0 : E4) r) ≤ ENNReal.ofReal ((C₀ : ℝ) * (4 * r + 7) ^ 4) := by
      intro r hr
      have hbc := ballCount_le_poly (hC₀ X hXtb hXgap) hr
      have heq : countingMeasureOf X (Metric.ball (0 : E4) r) = (X.ballCount 0 r : ℝ≥0∞) := by
        rw [countingMeasureOf_apply X Metric.isOpen_ball.measurableSet]
        unfold CountingMeasure.ballCount
        simp only [norm_zero, zero_add, dist_zero_right, Nat.cast_sum]
        let Sfin : Finset {x : E4 // X.mult x ≠ 0} :=
          (X.window r).attach.map ⟨fun x => ⟨x.1, ((X.finite_support _).mem_toFinset.mp x.2).2⟩,
            fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
        rw [tsum_eq_sum (s := Sfin)]
        · rw [Finset.sum_map]
          have hattach := Finset.sum_attach (X.window r)
            fun x : E4 => if x ∈ Metric.ball (0 : E4) r then (X.mult x : ℝ≥0∞) else 0
          refine hattach.trans ?_
          refine Finset.sum_congr rfl fun x hx => ?_
          simp [Metric.mem_ball, dist_zero_right, ((X.finite_support _).mem_toFinset.mp hx).1]
        · intro p hp
          have hnot : p.1 ∉ Metric.ball (0 : E4) r := fun h => by
            apply hp; refine Finset.mem_map.mpr ⟨⟨p.1, (X.finite_support _).mem_toFinset.mpr
              ⟨by simpa [Metric.mem_ball, dist_zero_right] using h, p.2⟩⟩, Finset.mem_attach _ _, rfl⟩
          simp [hnot]
      rw [heq, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hbc
    calc ((countingMeasureOf X).prod (countingMeasureOf X))
            ((fun pq : E4 × E4 => (pq.1, pq.1 - pq.2)) ⁻¹' (unitCube ×ˢ Metric.ball (0 : E4) R))
        ≤ ((countingMeasureOf X).prod (countingMeasureOf X))
            (Metric.ball (0 : E4) 3 ×ˢ Metric.ball (0 : E4) (max R 1 + 3)) := measure_mono hsub
      _ = countingMeasureOf X (Metric.ball (0 : E4) 3) *
            countingMeasureOf X (Metric.ball (0 : E4) (max R 1 + 3)) := Measure.prod_prod _ _
      _ ≤ _ := mul_le_mul' (hcnt_ball 3 (by norm_num)) (hcnt_ball _ hR1)
  have hconst_fin : ENNReal.ofReal ((C₀ : ℝ) * (4 * 3 + 7) ^ 4) *
      ENNReal.ofReal ((C₀ : ℝ) * (4 * (max R 1 + 3) + 7) ^ 4) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  calc ∫⁻ X, pairDiffMeasure X (Metric.ball (0 : E4) R) ∂P
      ≤ ∫⁻ _, ENNReal.ofReal ((C₀ : ℝ) * (4 * 3 + 7) ^ 4) *
          ENNReal.ofReal ((C₀ : ℝ) * (4 * (max R 1 + 3) + 7) ^ 4) ∂P := lintegral_mono_ae hae
    _ = ENNReal.ofReal ((C₀ : ℝ) * (4 * 3 + 7) ^ 4) *
          ENNReal.ofReal ((C₀ : ℝ) * (4 * (max R 1 + 3) + 7) ^ 4) := by simp
    _ < ⊤ := hconst_fin

lemma autocorr_sigmaFinite (P : Measure CountingMeasure) (hP : StationaryUnitGapLaw P) :
    SigmaFinite (autocorr P) := by
  haveI : IsFiniteMeasureOnCompacts (autocorr P) := ⟨fun K hK => by
    obtain ⟨r, hr⟩ := hK.isBounded.subset_ball (0 : E4)
    exact lt_of_le_of_lt (measure_mono hr) (autocorr_ball_lt_top P hP r)⟩
  infer_instance

/-- **Master Campbell–Mecke Theorem:**
For any `StationaryUnitGapLaw P`, `P.bind pairMeasureOf = volume.prod (autocorr P)`. -/
theorem meanPairMeasure_eq_prod (P : Measure CountingMeasure) (hP : StationaryUnitGapLaw P) :
    meanPairMeasure P = volume.prod (autocorr P) := by
  haveI : IsProbabilityMeasure P := hP.1
  haveI : SigmaFinite (autocorr P) := autocorr_sigmaFinite P hP
  obtain ⟨C₀, hC₀⟩ := unitGap_uniform_ball_bound
  symm
  refine Measure.prod_eq fun A B hA hB => ?_
  -- First prove for bounded B ⊆ ball 0 S, then pass to B = ⋃ n, B ∩ ball 0 n!
  have hbdd : ∀ (B₀ : Set E4), MeasurableSet B₀ → Bornology.IsBounded B₀ →
      meanPairMeasure P (A ×ˢ B₀) = volume A * autocorr P B₀ := by
    intro B₀ hB₀ hB₀_bdd
    obtain ⟨S, hS⟩ := hB₀_bdd.subset_ball (0 : E4)
    -- Define the slice measure ν(s) = meanPairMeasure P (s ×ˢ B₀) on E4
    let ν : Measure E4 := ((meanPairMeasure P).restrict (Set.univ ×ˢ B₀)).map Prod.fst
    have hν_apply : ∀ s : Set E4, MeasurableSet s → ν s = meanPairMeasure P (s ×ˢ B₀) := fun s hs => by
      dsimp only [ν]
      rw [Measure.map_apply measurable_fst hs, Measure.restrict_apply (hs.preimage measurable_fst)]
      congr 1; ext ⟨p, x⟩; simp
    have hν_fin : IsFiniteMeasureOnCompacts ν := by
      refine ⟨fun K hK => ?_⟩
      obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : E4)
      refine lt_of_le_of_lt (measure_mono hR) ?_
      rw [hν_apply _ Metric.isOpen_ball.measurableSet]
      unfold meanPairMeasure
      rw [Measure.bind_apply (Metric.isOpen_ball.measurableSet.prod hB₀) measurable_pairMeasureOf.aemeasurable]
      have hR1 : 0 ≤ max R 1 := by positivity
      have hRS : 0 ≤ max R 1 + max S 1 := by positivity
      have hae : ∀ᵐ X ∂P, pairMeasureOf X (Metric.ball (0 : E4) R ×ˢ B₀) ≤
          ENNReal.ofReal ((C₀ : ℝ) * (4 * max R 1 + 7) ^ 4) *
          ENNReal.ofReal ((C₀ : ℝ) * (4 * (max R 1 + max S 1) + 7) ^ 4) := by
        filter_upwards [hP.2.1] with X ⟨hXtb, hXgap⟩
        have hmap_m : Measurable (fun pq : E4 × E4 => (pq.1, pq.1 - pq.2)) :=
          continuous_fst.measurable.prodMk (continuous_fst.sub continuous_snd).measurable
        rw [pairMeasureOf_eq_prod_map X,
          Measure.map_apply hmap_m (Metric.isOpen_ball.measurableSet.prod hB₀)]
        have hsub : (fun pq : E4 × E4 => (pq.1, pq.1 - pq.2)) ⁻¹' (Metric.ball (0 : E4) R ×ˢ B₀) ⊆
            Metric.ball (0 : E4) (max R 1) ×ˢ Metric.ball (0 : E4) (max R 1 + max S 1) := by
          rintro ⟨p, q⟩ ⟨hp, hpq⟩
          have hpqS := hS hpq
          rw [Metric.mem_ball, dist_zero_right] at hp hpqS
          refine ⟨by rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hp (le_max_left _ _), ?_⟩
          rw [Metric.mem_ball, dist_zero_right]
          have hq : ‖q‖ ≤ ‖p‖ + ‖p - q‖ := by have := norm_sub_le p (p - q); simpa using this
          linarith [le_max_left R 1, le_max_left S 1]
        haveI := countingMeasureOf_sigmaFinite X
        have hcnt_ball : ∀ r : ℝ, 0 ≤ r →
            countingMeasureOf X (Metric.ball (0 : E4) r) ≤ ENNReal.ofReal ((C₀ : ℝ) * (4 * r + 7) ^ 4) := by
          intro r hr
          have hbc := ballCount_le_poly (hC₀ X hXtb hXgap) hr
          have heq : countingMeasureOf X (Metric.ball (0 : E4) r) = (X.ballCount 0 r : ℝ≥0∞) := by
            rw [countingMeasureOf_apply X Metric.isOpen_ball.measurableSet]
            unfold CountingMeasure.ballCount
            simp only [norm_zero, zero_add, dist_zero_right, Nat.cast_sum]
            let Sfin : Finset {x : E4 // X.mult x ≠ 0} :=
              (X.window r).attach.map ⟨fun x => ⟨x.1, ((X.finite_support _).mem_toFinset.mp x.2).2⟩,
                fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
            rw [tsum_eq_sum (s := Sfin)]
            · rw [Finset.sum_map]
              have hattach := Finset.sum_attach (X.window r)
                fun x : E4 => if x ∈ Metric.ball (0 : E4) r then (X.mult x : ℝ≥0∞) else 0
              refine hattach.trans ?_
              refine Finset.sum_congr rfl fun x hx => ?_
              simp [Metric.mem_ball, dist_zero_right, ((X.finite_support _).mem_toFinset.mp hx).1]
            · intro p hp
              have hnot : p.1 ∉ Metric.ball (0 : E4) r := fun h => by
                apply hp; refine Finset.mem_map.mpr ⟨⟨p.1, (X.finite_support _).mem_toFinset.mpr
                  ⟨by simpa [Metric.mem_ball, dist_zero_right] using h, p.2⟩⟩, Finset.mem_attach _ _, rfl⟩
              simp [hnot]
          rw [heq, ← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal hbc
        calc ((countingMeasureOf X).prod (countingMeasureOf X)) _
            ≤ ((countingMeasureOf X).prod (countingMeasureOf X))
                (Metric.ball (0 : E4) (max R 1) ×ˢ Metric.ball (0 : E4) (max R 1 + max S 1)) :=
              measure_mono hsub
          _ = countingMeasureOf X (Metric.ball (0 : E4) (max R 1)) *
                countingMeasureOf X (Metric.ball (0 : E4) (max R 1 + max S 1)) := Measure.prod_prod _ _
          _ ≤ _ := mul_le_mul' (hcnt_ball _ hR1) (hcnt_ball _ hRS)
      have hconst_fin : ENNReal.ofReal ((C₀ : ℝ) * (4 * max R 1 + 7) ^ 4) *
          ENNReal.ofReal ((C₀ : ℝ) * (4 * (max R 1 + max S 1) + 7) ^ 4) < ⊤ :=
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      calc ∫⁻ X, pairMeasureOf X (Metric.ball (0 : E4) R ×ˢ B₀) ∂P
          ≤ ∫⁻ _, ENNReal.ofReal ((C₀ : ℝ) * (4 * max R 1 + 7) ^ 4) *
              ENNReal.ofReal ((C₀ : ℝ) * (4 * (max R 1 + max S 1) + 7) ^ 4) ∂P := lintegral_mono_ae hae
        _ = ENNReal.ofReal ((C₀ : ℝ) * (4 * max R 1 + 7) ^ 4) *
              ENNReal.ofReal ((C₀ : ℝ) * (4 * (max R 1 + max S 1) + 7) ^ 4) := by simp
        _ < ⊤ := hconst_fin
    have hν_inv : ν.IsAddLeftInvariant := by
      refine ⟨fun t => ?_⟩
      ext s hs
      rw [Measure.map_apply (measurable_const_add t) hs,
        hν_apply _ (hs.preimage (measurable_const_add t)), hν_apply _ hs]
      unfold meanPairMeasure
      rw [Measure.bind_apply ((hs.preimage (measurable_const_add t)).prod hB₀) measurable_pairMeasureOf.aemeasurable,
        Measure.bind_apply (hs.prod hB₀) measurable_pairMeasureOf.aemeasurable]
      have hdirect : ∀ X : CountingMeasure,
          pairMeasureOf X (((t + ·) ⁻¹' s) ×ˢ B₀) = pairMeasureOf (CountingMeasure.translate t X) (s ×ˢ B₀) :=
        fun X => (pairMeasureOf_translate t X hs hB₀).symm
      simp_rw [hdirect]
      have hmeas_sB : Measurable fun X : CountingMeasure => pairMeasureOf X (s ×ˢ B₀) :=
        (Measure.measurable_coe (hs.prod hB₀)).comp measurable_pairMeasureOf
      rw [← lintegral_map hmeas_sB (measurable_translate t), hP.2.2 t]
    have hsmul := Measure.isAddLeftInvariant_eq_smul ν volume
    have hc : (Measure.addHaarScalarFactor ν volume : ℝ≥0∞) = autocorr P B₀ := by
      have h1 := congrArg (fun μ : Measure E4 => μ unitCube) hsmul
      simp only [Measure.smul_apply, volume_unitCube, ENNReal.smul_def, smul_eq_mul, mul_one] at h1
      rw [hν_apply unitCube unitCube_measurableSet] at h1
      have h2 : meanPairMeasure P (unitCube ×ˢ B₀) = autocorr P B₀ := by
        unfold meanPairMeasure autocorr
        rw [Measure.bind_apply (unitCube_measurableSet.prod hB₀) measurable_pairMeasureOf.aemeasurable,
          Measure.bind_apply hB₀ measurable_pairDiffMeasure.aemeasurable]
        congr 1; ext X; exact (pairDiffMeasure_apply_eq X hB₀).symm
      rw [h2] at h1
      exact h1.symm
    have hA_eq := congrArg (fun μ : Measure E4 => μ A) hsmul
    rw [hν_apply A hA, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, hc, mul_comm] at hA_eq
    exact hA_eq
  -- Exhaust B by B ∩ ball 0 n
  have hB_un : B = ⋃ n : ℕ, B ∩ Metric.ball (0 : E4) n := by
    ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Metric.mem_ball, dist_zero_right]
    exact ⟨fun hx => let ⟨n, hn⟩ := exists_nat_gt ‖x‖; ⟨n, hx, hn⟩, fun ⟨_, hx, _⟩ => hx⟩
  have hB_mono : Monotone (fun n : ℕ => B ∩ Metric.ball (0 : E4) n) := fun i j hij =>
    Set.inter_subset_inter_right B (Metric.ball_subset_ball (by exact_mod_cast hij))
  have hAB_mono : Monotone (fun n : ℕ => A ×ˢ (B ∩ Metric.ball (0 : E4) n)) := fun i j hij =>
    Set.prod_mono_right (hB_mono hij)
  have hAB_un : A ×ˢ B = ⋃ n : ℕ, A ×ˢ (B ∩ Metric.ball (0 : E4) n) := by
    conv_lhs => rw [hB_un]; rw [Set.prod_iUnion]
  rw [hAB_un, hAB_mono.measure_iUnion]
  conv_rhs => rw [hB_un, hB_mono.measure_iUnion, ENNReal.mul_iSup]
  congr 1; ext n
  exact hbdd _ (hB.inter Metric.isOpen_ball.measurableSet)
    (Metric.isBounded_ball.subset Set.inter_subset_right)

/-- **Campbell's formula for pair-difference sums over a stationary unit-gap law:** -/
theorem campbell_pairDiff
    (P : Measure CountingMeasure) (hP : StationaryUnitGapLaw P)
    (S : Set E4) (hS : MeasurableSet S)
    (f : E4 → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ X : CountingMeasure,
      (∑' p : {x : E4 // x ∈ S ∧ X.mult x ≠ 0}, (X.mult p.1 : ℝ≥0∞) *
        ∑' q : {y : E4 // X.mult y ≠ 0}, (X.mult q.1 : ℝ≥0∞) * f (p.1 - q.1)) ∂P =
    volume S * ∫⁻ u : E4, f u ∂(autocorr P) := by
  haveI : SigmaFinite (autocorr P) := autocorr_sigmaFinite P hP
  let F : E4 × E4 → ℝ≥0∞ := fun px => S.indicator (fun _ => f px.2) px.1
  have hF_meas : Measurable F := (hf.comp measurable_snd).indicator (hS.preimage measurable_fst)
  have hlhs : ∫⁻ px : E4 × E4, F px ∂(meanPairMeasure P) =
      ∫⁻ X : CountingMeasure,
        (∑' p : {x : E4 // x ∈ S ∧ X.mult x ≠ 0}, (X.mult p.1 : ℝ≥0∞) *
          ∑' q : {y : E4 // X.mult y ≠ 0}, (X.mult q.1 : ℝ≥0∞) * f (p.1 - q.1)) ∂P := by
    unfold meanPairMeasure
    rw [Measure.lintegral_bind measurable_pairMeasureOf.aemeasurable hF_meas.aemeasurable]
    congr 1; ext X
    unfold pairMeasureOf
    rw [lintegral_sum_measure]
    have hinner : ∀ p : {x : E4 // X.mult x ≠ 0},
        (∫⁻ px, F px ∂((X.mult p.1 : ℝ≥0∞) • Measure.sum fun q : {y : E4 // X.mult y ≠ 0} =>
          (X.mult q.1 : ℝ≥0∞) • Measure.dirac (p.1, p.1 - q.1))) =
        if p.1 ∈ S then
          (X.mult p.1 : ℝ≥0∞) * ∑' q : {y : E4 // X.mult y ≠ 0}, (X.mult q.1 : ℝ≥0∞) * f (p.1 - q.1)
        else 0 := fun p => by
      rw [lintegral_smul_measure, smul_eq_mul, lintegral_sum_measure]
      by_cases hp : p.1 ∈ S
      · rw [if_pos hp]; congr 1; congr 1; ext q
        rw [lintegral_smul_measure, smul_eq_mul, lintegral_dirac' _ hF_meas]
        simp [F, hp]
      · rw [if_neg hp]
        have h0 : ∀ q : {y : E4 // X.mult y ≠ 0},
            ∫⁻ px, F px ∂((X.mult q.1 : ℝ≥0∞) • Measure.dirac (p.1, p.1 - q.1)) = 0 := fun q => by
          rw [lintegral_smul_measure, smul_eq_mul, lintegral_dirac' _ hF_meas]
          simp [F, hp]
        simp [h0]
    simp_rw [hinner]
    let e : {x : E4 // x ∈ S ∧ X.mult x ≠ 0} ≃ ↑{p : {x : E4 // X.mult x ≠ 0} | p.1 ∈ S} :=
      { toFun := fun x => ⟨⟨x.1, x.2.2⟩, x.2.1⟩
        invFun := fun p => ⟨p.1.1, p.2, p.1.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← tsum_subtype_eq_of_support_subset (s := {p : {x : E4 // X.mult x ≠ 0} | p.1 ∈ S})
      (fun p hp => by simp only [Function.mem_support, ne_eq, ite_eq_right_iff] at hp; by_contra h; exact hp fun h' => (h h').elim)]
    rw [← e.tsum_eq]
    congr 1; ext x; simp [e, x.2.1]
  rw [← hlhs, meanPairMeasure_eq_prod P hP, lintegral_prod _ hF_meas.aemeasurable]
  have h1 : ∀ p : E4, ∫⁻ x : E4, F (p, x) ∂(autocorr P) =
      S.indicator (fun _ => ∫⁻ u : E4, f u ∂(autocorr P)) p := fun p => by
    by_cases hp : p ∈ S <;> simp [F, hp]
  simp_rw [h1]
  rw [lintegral_indicator hS, setLIntegral_const, mul_comm]

/-! ### Part 3: Autocorrelation properties (`γ{0} ≥ 1/2`, symmetry, polynomial growth) -/

theorem autocorr_zero_ge_half (P : Measure CountingMeasure) (hP : StationaryUnitGapLaw P) :
    (1 / 2 : ℝ≥0∞) ≤ autocorr P {0} := by
  have hmi := congrArg (fun μ : Measure E4 => μ unitCube) (meanIntensity_eq_half_volume P hP)
  simp only [Measure.smul_apply, smul_eq_mul, volume_unitCube, mul_one] at hmi
  rw [← hmi]
  unfold meanIntensity autocorr
  rw [Measure.bind_apply unitCube_measurableSet measurable_countingMeasureOf.aemeasurable,
    Measure.bind_apply (measurableSet_singleton 0) measurable_pairDiffMeasure.aemeasurable]
  refine lintegral_mono fun X => ?_
  rw [countingMeasureOf_apply X unitCube_measurableSet,
    pairDiffMeasure_apply_eq X (measurableSet_singleton 0)]
  unfold pairMeasureOf
  rw [Measure.sum_apply _ (unitCube_measurableSet.prod (measurableSet_singleton 0))]
  refine ENNReal.tsum_le_tsum fun p => ?_
  by_cases hp : p.1 ∈ unitCube
  · rw [if_pos hp, Measure.smul_apply, smul_eq_mul,
      Measure.sum_apply _ (unitCube_measurableSet.prod (measurableSet_singleton 0))]
    have hdiag : (X.mult p.1 : ℝ≥0∞) ≤
        ∑' q : {y : E4 // X.mult y ≠ 0},
          ((X.mult q.1 : ℝ≥0∞) • Measure.dirac (p.1, p.1 - q.1)) (unitCube ×ˢ {0}) := by
      calc (X.mult p.1 : ℝ≥0∞)
          = ((X.mult p.1 : ℝ≥0∞) • Measure.dirac (p.1, p.1 - p.1)) (unitCube ×ˢ {0}) := by
              simp [Measure.dirac_apply' _ (unitCube_measurableSet.prod (measurableSet_singleton 0)), hp]
        _ ≤ _ := ENNReal.le_tsum (f := fun q : {y : E4 // X.mult y ≠ 0} =>
              ((X.mult q.1 : ℝ≥0∞) • Measure.dirac (p.1, p.1 - q.1)) (unitCube ×ˢ {0})) p
    have hm1 : (1 : ℝ≥0∞) ≤ (X.mult p.1 : ℝ≥0∞) := by
      have : 1 ≤ X.mult p.1 := Nat.pos_of_ne_zero p.2
      exact_mod_cast this
    calc (X.mult p.1 : ℝ≥0∞) = (X.mult p.1 : ℝ≥0∞) * 1 := (mul_one _).symm
      _ ≤ (X.mult p.1 : ℝ≥0∞) * (X.mult p.1 : ℝ≥0∞) := mul_le_mul_right hm1 _
      _ ≤ _ := mul_le_mul_right hdiag _
  · simp [hp]

theorem autocorr_neg_invariant (P : Measure CountingMeasure) (hP : StationaryUnitGapLaw P)
    (A : Set E4) (hA : MeasurableSet A) :
    autocorr P (Neg.neg ⁻¹' A) = autocorr P A := by
  haveI : SigmaFinite (autocorr P) := autocorr_sigmaFinite P hP
  let F : E4 × E4 → ℝ≥0∞ := fun px =>
    if px.1 - px.2 ∈ unitCube ∧ px.2 ∈ A then 1 else 0
  have hF_meas : Measurable F := by
    have hset : MeasurableSet {px : E4 × E4 | px.1 - px.2 ∈ unitCube ∧ px.2 ∈ A} :=
      (unitCube_measurableSet.preimage (continuous_fst.sub continuous_snd).measurable).inter
        (hA.preimage measurable_snd)
    exact measurable_const.ite hset measurable_const
  -- LHS via meanPairMeasure_eq_prod: ∫_x 1_A(x) * ∫_p 1_{unitCube}(p - x) dp dγ(x) = γ(A)!
  have hprod_val : ∫⁻ px : E4 × E4, F px ∂(meanPairMeasure P) = autocorr P A := by
    rw [meanPairMeasure_eq_prod P hP, lintegral_prod_symm _ hF_meas.aemeasurable]
    have hinner : ∀ x : E4, ∫⁻ p : E4, F (p, x) ∂volume = A.indicator (fun _ => 1) x := fun x => by
      by_cases hx : x ∈ A
      · simp only [Set.indicator_of_mem hx, F, hx, and_true]
        have heq : (fun p : E4 => if p - x ∈ unitCube then (1 : ℝ≥0∞) else 0) =
            ((fun p : E4 => p - x) ⁻¹' unitCube).indicator (fun _ => 1) := by
          ext p; simp [Set.indicator]
        have hpre_m : MeasurableSet ((fun p : E4 => p - x) ⁻¹' unitCube) :=
          unitCube_measurableSet.preimage (measurable_id.sub measurable_const)
        have hvol_pre : volume ((fun p : E4 => p - x) ⁻¹' unitCube) = volume unitCube := by
          have heq_sub : ((fun p : E4 => p - x) ⁻¹' unitCube) = ((fun p : E4 => p + (-x)) ⁻¹' unitCube) := by
            ext p; simp [sub_eq_add_neg]
          rw [heq_sub]
          exact (measurePreserving_add_right volume (-x)).measure_preimage unitCube_measurableSet.nullMeasurableSet
        rw [heq, lintegral_indicator hpre_m, setLIntegral_const, one_mul, hvol_pre, volume_unitCube]
      · simp [F, hx]
    simp_rw [hinner]
    rw [lintegral_indicator hA, setLIntegral_const, one_mul]
  -- RHS via direct evaluation of meanPairMeasure P: swaps p ↔ q to give autocorr P (-A)!
  have hbind_val : ∫⁻ px : E4 × E4, F px ∂(meanPairMeasure P) = autocorr P (Neg.neg ⁻¹' A) := by
    unfold meanPairMeasure autocorr
    rw [Measure.lintegral_bind measurable_pairMeasureOf.aemeasurable hF_meas.aemeasurable,
      Measure.bind_apply (hA.preimage measurable_neg) measurable_pairDiffMeasure.aemeasurable]
    congr 1; ext X
    rw [pairDiffMeasure_apply_eq X (hA.preimage measurable_neg)]
    unfold pairMeasureOf
    rw [lintegral_sum_measure, Measure.sum_apply _ (unitCube_measurableSet.prod (hA.preimage measurable_neg))]
    have hlhs : (∑' p : {x : E4 // X.mult x ≠ 0},
          ∫⁻ px, F px ∂((X.mult p.1 : ℝ≥0∞) • Measure.sum fun q : {y : E4 // X.mult y ≠ 0} =>
            (X.mult q.1 : ℝ≥0∞) • Measure.dirac (p.1, p.1 - q.1))) =
        ∑' p : {x : E4 // X.mult x ≠ 0}, ∑' q : {y : E4 // X.mult y ≠ 0},
          if q.1 ∈ unitCube ∧ p.1 - q.1 ∈ A then (X.mult p.1 : ℝ≥0∞) * (X.mult q.1 : ℝ≥0∞) else 0 := by
      congr 1; ext p
      rw [lintegral_smul_measure, smul_eq_mul, lintegral_sum_measure, ← ENNReal.tsum_mul_left]
      congr 1; ext q
      rw [lintegral_smul_measure, smul_eq_mul, lintegral_dirac' _ hF_meas]
      simp only [F, sub_sub_cancel]
      split_ifs <;> simp
    have hrhs : (∑' q : {y : E4 // X.mult y ≠ 0},
          ((X.mult q.1 : ℝ≥0∞) • Measure.sum fun p : {x : E4 // X.mult x ≠ 0} =>
            (X.mult p.1 : ℝ≥0∞) • Measure.dirac (q.1, q.1 - p.1)) (unitCube ×ˢ (Neg.neg ⁻¹' A))) =
        ∑' q : {y : E4 // X.mult y ≠ 0}, ∑' p : {x : E4 // X.mult x ≠ 0},
          if q.1 ∈ unitCube ∧ p.1 - q.1 ∈ A then (X.mult p.1 : ℝ≥0∞) * (X.mult q.1 : ℝ≥0∞) else 0 := by
      congr 1; ext q
      rw [Measure.smul_apply, smul_eq_mul,
        Measure.sum_apply _ (unitCube_measurableSet.prod (hA.preimage measurable_neg)), ← ENNReal.tsum_mul_left]
      congr 1; ext p
      simp only [Measure.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (unitCube_measurableSet.prod (hA.preimage measurable_neg)),
        Set.indicator, Set.mem_prod, Set.mem_preimage, neg_sub]
      split_ifs <;> simp [mul_comm]
    rw [hlhs, hrhs, ENNReal.tsum_comm]
  rw [← hbind_val, hprod_val]

/-- Uniform local translation bound on `autocorr P`: `autocorr P (ball t 1) ≤ C_γ` for all `t`. -/
lemma autocorr_ball_one_le (P : Measure CountingMeasure) (hP : StationaryUnitGapLaw P) :
    ∃ Cγ : ℝ, 0 ≤ Cγ ∧ ∀ t : E4, autocorr P (Metric.ball t 1) ≤ ENNReal.ofReal Cγ := by
  haveI : IsProbabilityMeasure P := hP.1
  obtain ⟨C₀, hC₀⟩ := unitGap_uniform_ball_bound
  -- If p ∈ unitCube and p - q ∈ ball t 1, then q ∈ ball (p - t) 1 ⊆ ball (-t) 3!
  -- Wait: ball (-t) 3 is covered by a fixed finite number of unit balls (e.g. (4*3+7)^4)!
  refine ⟨(C₀ : ℝ) * (4 * 3 + 7) ^ 4 * ((C₀ : ℝ) * (4 * 3 + 7) ^ 4), by positivity, fun t => ?_⟩
  unfold autocorr
  rw [Measure.bind_apply Metric.isOpen_ball.measurableSet measurable_pairDiffMeasure.aemeasurable]
  have hae : ∀ᵐ X ∂P, pairDiffMeasure X (Metric.ball t 1) ≤
      ENNReal.ofReal ((C₀ : ℝ) * (4 * 3 + 7) ^ 4 * ((C₀ : ℝ) * (4 * 3 + 7) ^ 4)) := by
    filter_upwards [hP.2.1] with X ⟨hXtb, hXgap⟩
    have hmap_m : Measurable (fun pq : E4 × E4 => (pq.1, pq.1 - pq.2)) :=
      continuous_fst.measurable.prodMk (continuous_fst.sub continuous_snd).measurable
    rw [pairDiffMeasure_apply_eq X Metric.isOpen_ball.measurableSet, pairMeasureOf_eq_prod_map X,
      Measure.map_apply hmap_m (unitCube_measurableSet.prod Metric.isOpen_ball.measurableSet)]
    have hsub : (fun pq : E4 × E4 => (pq.1, pq.1 - pq.2)) ⁻¹' (unitCube ×ˢ Metric.ball t 1) ⊆
        Metric.ball (0 : E4) 3 ×ˢ Metric.ball (-t) 3 := by
      rintro ⟨p, q⟩ ⟨hp, hpq⟩
      have hp2 : ‖p‖ < 2 := by
        have hsq : ‖p‖ ^ 2 < 4 := by
          rw [EuclideanSpace.norm_sq_eq]
          calc ∑ i : Fin 4, ‖p i‖ ^ 2 < ∑ _i : Fin 4, (1 : ℝ) :=
                Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => by
                  have ⟨h0, h1⟩ := hp i; rw [Real.norm_eq_abs, abs_of_nonneg h0]; nlinarith
            _ = 4 := by norm_num
        nlinarith [norm_nonneg p]
      refine ⟨by rw [Metric.mem_ball, dist_zero_right]; linarith, ?_⟩
      rw [Metric.mem_ball, dist_eq_norm] at hpq ⊢
      have h1 : q - (-t) = p - (p - q - t) := by abel
      rw [h1]
      calc ‖p - (p - q - t)‖ ≤ ‖p‖ + ‖p - q - t‖ := norm_sub_le _ _
        _ < 2 + 1 := by linarith
        _ = 3 := by norm_num
    haveI := countingMeasureOf_sigmaFinite X
    have hcnt_shift : ∀ c : E4, countingMeasureOf X (Metric.ball c 3) ≤
        ENNReal.ofReal ((C₀ : ℝ) * (4 * 3 + 7) ^ 4) := by
      intro c
      have hbc_trans : ∀ u : E4, (CountingMeasure.translate (-c) X).ballCount u 1 ≤ C₀ := by
        intro u
        have h1 := hC₀ X hXtb hXgap (u + c)
        have hball_eq : (CountingMeasure.translate (-c) X).ballCount u 1 = X.ballCount (u + c) 1 := by
          have hcm : ∀ (Y : CountingMeasure) (w : E4),
              (Y.ballCount w 1 : ℝ≥0∞) = countingMeasureOf Y (Metric.ball w 1) := by
            intro Y w
            rw [countingMeasureOf_apply Y Metric.isOpen_ball.measurableSet]
            unfold CountingMeasure.ballCount
            rw [Nat.cast_sum]
            let Sfin : Finset {x : E4 // Y.mult x ≠ 0} :=
              (Y.window (‖w‖ + 1)).attach.map ⟨fun x => ⟨x.1, ((Y.finite_support _).mem_toFinset.mp x.2).2⟩,
                fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
            rw [tsum_eq_sum (s := Sfin)]
            · rw [Finset.sum_map]
              symm
              change ∑ x ∈ (Y.window (‖w‖ + 1)).attach, (if x.1 ∈ Metric.ball w 1 then (Y.mult x.1 : ℝ≥0∞) else 0) = _
              rw [Finset.sum_attach (Y.window (‖w‖ + 1)) (fun x => if x ∈ Metric.ball w 1 then (Y.mult x : ℝ≥0∞) else 0)]
              refine Finset.sum_congr rfl fun x _ => by by_cases h : dist x w < 1 <;> simp [Metric.mem_ball, h]
            · intro p hp
              have hnot : p.1 ∉ Metric.ball w 1 := fun h => by
                apply hp
                have hnorm : ‖p.1‖ < ‖w‖ + 1 := by
                  rw [Metric.mem_ball, dist_eq_norm] at h
                  calc ‖p.1‖ = ‖(p.1 - w) + w‖ := by rw [sub_add_cancel]
                    _ ≤ ‖p.1 - w‖ + ‖w‖ := norm_add_le _ _
                    _ < 1 + ‖w‖ := by linarith
                    _ = ‖w‖ + 1 := add_comm _ _
                exact Finset.mem_map.mpr ⟨⟨p.1, (Y.finite_support _).mem_toFinset.mpr ⟨hnorm, p.2⟩⟩,
                  Finset.mem_attach _ _, rfl⟩
              simp [hnot]
          have heq_enn : ((CountingMeasure.translate (-c) X).ballCount u 1 : ℝ≥0∞) =
              (X.ballCount (u + c) 1 : ℝ≥0∞) := by
            rw [hcm, hcm, countingMeasureOf_translate (-c) X Metric.isOpen_ball.measurableSet]
            congr 1; ext x; simp [Metric.mem_ball, dist_eq_norm, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
          exact_mod_cast heq_enn
        rw [hball_eq]; exact h1
      have hpoly := ballCount_le_poly hbc_trans (by norm_num : (0 : ℝ) ≤ 3)
      have heq : countingMeasureOf X (Metric.ball c 3) =
          ((CountingMeasure.translate (-c) X).ballCount 0 3 : ℝ≥0∞) := by
        have hpre : ((-c + ·) ⁻¹' Metric.ball (0 : E4) 3) = Metric.ball c 3 := by
          ext x; simp [Metric.mem_ball, dist_eq_norm, add_comm, sub_eq_add_neg]
        rw [← hpre, ← countingMeasureOf_translate (-c) X Metric.isOpen_ball.measurableSet,
          countingMeasureOf_apply _ Metric.isOpen_ball.measurableSet]
        unfold CountingMeasure.ballCount
        simp only [norm_zero, zero_add, dist_zero_right, Nat.cast_sum]
        let Y := CountingMeasure.translate (-c) X
        let Sfin : Finset {x : E4 // Y.mult x ≠ 0} :=
          (Y.window 3).attach.map ⟨fun x => ⟨x.1, ((Y.finite_support _).mem_toFinset.mp x.2).2⟩,
            fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
        rw [tsum_eq_sum (s := Sfin)]
        · rw [Finset.sum_map]
          have hattach := Finset.sum_attach (Y.window 3)
            fun x : E4 => if x ∈ Metric.ball (0 : E4) 3 then (Y.mult x : ℝ≥0∞) else 0
          refine hattach.trans ?_
          refine Finset.sum_congr rfl fun x hx => ?_
          simp [Y, Metric.mem_ball, dist_zero_right, ((Y.finite_support _).mem_toFinset.mp hx).1]
        · intro p hp
          have hnot : p.1 ∉ Metric.ball (0 : E4) 3 := fun h => by
            apply hp; refine Finset.mem_map.mpr ⟨⟨p.1, (Y.finite_support _).mem_toFinset.mpr
              ⟨by simpa [Metric.mem_ball, dist_zero_right] using h, p.2⟩⟩, Finset.mem_attach _ _, rfl⟩
          simp [hnot]
      rw [heq, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hpoly
    calc ((countingMeasureOf X).prod (countingMeasureOf X)) _
        ≤ ((countingMeasureOf X).prod (countingMeasureOf X)) (Metric.ball (0 : E4) 3 ×ˢ Metric.ball (-t) 3) :=
          measure_mono hsub
      _ = countingMeasureOf X (Metric.ball (0 : E4) 3) * countingMeasureOf X (Metric.ball (-t) 3) :=
          Measure.prod_prod _ _
      _ ≤ ENNReal.ofReal ((C₀ : ℝ) * (4 * 3 + 7) ^ 4) * ENNReal.ofReal ((C₀ : ℝ) * (4 * 3 + 7) ^ 4) :=
          mul_le_mul' (hcnt_shift 0) (hcnt_shift (-t))
      _ = ENNReal.ofReal ((C₀ : ℝ) * (4 * 3 + 7) ^ 4 * ((C₀ : ℝ) * (4 * 3 + 7) ^ 4)) :=
          (ENNReal.ofReal_mul (by positivity)).symm
  calc ∫⁻ X, pairDiffMeasure X (Metric.ball t 1) ∂P
      ≤ ∫⁻ _, ENNReal.ofReal ((C₀ : ℝ) * (4 * 3 + 7) ^ 4 * ((C₀ : ℝ) * (4 * 3 + 7) ^ 4)) ∂P := lintegral_mono_ae hae
    _ = ENNReal.ofReal ((C₀ : ℝ) * (4 * 3 + 7) ^ 4 * ((C₀ : ℝ) * (4 * 3 + 7) ^ 4)) := by simp

/-! ### Part 4: Integrability of Schwartz functions against `autocorr P` and uniqueness/symmetry/gap of `η` -/

/-- Any function bounded by `C / (1 + ‖x‖)^6` is integrable against `autocorr P`. -/
lemma integrable_of_decay6_autocorr (P : Measure CountingMeasure) (hP : StationaryUnitGapLaw P)
    {E : Type*} [NormedAddCommGroup E] {f : E4 → E} (hf : AEStronglyMeasurable f (autocorr P))
    (C : ℝ) (hbd : ∀ x : E4, ‖f x‖ ≤ C / (1 + ‖x‖) ^ 6) :
    Integrable f (autocorr P) := by
  obtain ⟨Cγ, hCγ_nn, hCγ⟩ := autocorr_ball_one_le P hP
  -- Cover E4 by half-integer balls ball ((1/2)•z) 1 for z ∈ ℤ⁴!
  -- Wait: simpler! Cover E4 by integer cubes k + unitCube (k ∈ ℤ⁴)!
  -- Each k + unitCube ⊆ ball (intVec k) 3 ⊆ union of finitely many unit balls, OR just ball ((1/2)•z) 1!
  -- Actually k + unitCube ⊆ ball (intVec k + (1/2,...,1/2)) 1? Wait: √(4 * (1/2)²) = 1, so closedBall 1 ⊆ ball 2!
  -- Even simpler: cover by (1/2) • z + [0, 1/2)⁴ ⊆ ball ((1/2) • z) 1 (since √(4*(1/2)²) = 1, use (1/2)•z + [-1/4,1/4)⁴ ⊆ ball ((1/2)•z) 1!)
  -- For any x ∈ E4, let z i = ⌊2 * x i + 1/2⌋; then ‖x - (1/2) • intVec z‖ ≤ 1/2 < 1!
  have hcover : (Set.univ : Set E4) = ⋃ z : Fin 4 → ℤ, Metric.ball ((1 / 2 : ℝ) • intVec z) 1 := by
    ext x; simp only [Set.mem_univ, Set.mem_iUnion, Metric.mem_ball, dist_eq_norm, true_iff]
    refine ⟨fun i => round (2 * x i), ?_⟩
    have hsq : ‖x - (1 / 2 : ℝ) • intVec (fun i => round (2 * x i))‖ ^ 2 ≤ 1 / 4 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin 4, ‖(x - (1 / 2 : ℝ) • intVec (fun i => round (2 * x i))) i‖ ^ 2
          ≤ ∑ _i : Fin 4, (1 / 16 : ℝ) := Finset.sum_le_sum fun i _ => by
              rw [Real.norm_eq_abs, sq_abs]
              have h1 : (x - (1 / 2 : ℝ) • intVec (fun i => round (2 * x i))) i =
                  -((round (2 * x i) : ℝ) - 2 * x i) / 2 := by simp [intVec]; ring
              rw [h1]
              have hr := abs_sub_round (2 * x i)
              have hsq1 : ((round (2 * x i) : ℝ) - 2 * x i) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
                rw [← sq_abs, abs_sub_comm]; exact pow_le_pow_left₀ (abs_nonneg _) hr 2
              nlinarith
        _ = 1 / 4 := by norm_num
    nlinarith [norm_nonneg (x - (1 / 2 : ℝ) • intVec (fun i => round (2 * x i)))]
  refine ⟨hf, ?_⟩
  rw [HasFiniteIntegral, ← setLIntegral_univ, hcover]
  refine lt_of_le_of_lt (lintegral_iUnion_le _ _) ?_
  have hball_le : ∀ z : Fin 4 → ℤ,
      ∫⁻ x in Metric.ball ((1 / 2 : ℝ) • intVec z) 1, ‖f x‖ₑ ∂(autocorr P) ≤
      ENNReal.ofReal (Cγ * (max C 0 * 2 ^ 6 / (1 + ‖(1 / 2 : ℝ) • intVec z‖) ^ 6)) := by
    intro z
    have hpt : ∀ x ∈ Metric.ball ((1 / 2 : ℝ) • intVec z) 1,
        ‖f x‖ₑ ≤ ENNReal.ofReal (max C 0 * 2 ^ 6 / (1 + ‖(1 / 2 : ℝ) • intVec z‖) ^ 6) := by
      intro x hx
      rw [Metric.mem_ball, dist_eq_norm] at hx
      have htri : 1 + ‖(1 / 2 : ℝ) • intVec z‖ ≤ 2 * (1 + ‖x‖) := by
        have h1 : ‖(1 / 2 : ℝ) • intVec z‖ ≤ ‖x - (1 / 2 : ℝ) • intVec z‖ + ‖x‖ := by
          have hsub := norm_add_le ((1 / 2 : ℝ) • intVec z - x) x
          rw [sub_add_cancel, norm_sub_rev] at hsub
          exact hsub
        linarith [h1, hx, norm_nonneg x]
      have hpow : (1 + ‖(1 / 2 : ℝ) • intVec z‖) ^ 6 ≤ 2 ^ 6 * (1 + ‖x‖) ^ 6 := by
        calc (1 + ‖(1 / 2 : ℝ) • intVec z‖) ^ 6 ≤ (2 * (1 + ‖x‖)) ^ 6 :=
              pow_le_pow_left₀ (by positivity) htri 6
          _ = 2 ^ 6 * (1 + ‖x‖) ^ 6 := mul_pow 2 _ 6
      have hfx : ‖f x‖ ≤ max C 0 * 2 ^ 6 / (1 + ‖(1 / 2 : ℝ) • intVec z‖) ^ 6 := by
        calc ‖f x‖ ≤ C / (1 + ‖x‖) ^ 6 := hbd x
          _ ≤ max C 0 / (1 + ‖x‖) ^ 6 := div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
          _ = max C 0 * 2 ^ 6 / (2 ^ 6 * (1 + ‖x‖) ^ 6) := by field_simp
          _ ≤ max C 0 * 2 ^ 6 / (1 + ‖(1 / 2 : ℝ) • intVec z‖) ^ 6 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
      rw [enorm_eq_ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hfx
    calc ∫⁻ x in Metric.ball ((1 / 2 : ℝ) • intVec z) 1, ‖f x‖ₑ ∂(autocorr P)
        ≤ ∫⁻ _ in Metric.ball ((1 / 2 : ℝ) • intVec z) 1,
            ENNReal.ofReal (max C 0 * 2 ^ 6 / (1 + ‖(1 / 2 : ℝ) • intVec z‖) ^ 6) ∂(autocorr P) :=
          setLIntegral_mono' Metric.isOpen_ball.measurableSet hpt
      _ = ENNReal.ofReal (max C 0 * 2 ^ 6 / (1 + ‖(1 / 2 : ℝ) • intVec z‖) ^ 6) *
            autocorr P (Metric.ball ((1 / 2 : ℝ) • intVec z) 1) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (max C 0 * 2 ^ 6 / (1 + ‖(1 / 2 : ℝ) • intVec z‖) ^ 6) * ENNReal.ofReal Cγ :=
          mul_le_mul_right (hCγ _) _
      _ = ENNReal.ofReal (Cγ * (max C 0 * 2 ^ 6 / (1 + ‖(1 / 2 : ℝ) • intVec z‖) ^ 6)) := by
          rw [mul_comm, ← ENNReal.ofReal_mul hCγ_nn]
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hball_le) ?_
  have h1d : Summable (fun n : ℤ => ((1 + |(n : ℝ)|) ^ (3 / 2 : ℝ))⁻¹) := by
    have hnat : Summable (fun n : ℕ => ((1 + (n : ℝ)) ^ (3 / 2 : ℝ))⁻¹) := by
      have hp : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (3 / 2 : ℝ)) :=
        Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2)
      refine (hp.comp_injective Nat.succ_injective).congr fun n => ?_
      simp [one_div, add_comm]
    have hpos : Summable (fun n : ℕ => ((1 + |((n : ℤ) : ℝ)|) ^ (3 / 2 : ℝ))⁻¹) :=
      hnat.congr fun n => by simp
    have hneg : Summable (fun n : ℕ => ((1 + |((-(n : ℤ) : ℤ) : ℝ)|) ^ (3 / 2 : ℝ))⁻¹) :=
      hnat.congr fun n => by simp
    exact summable_int_iff_summable_nat_and_neg.mpr ⟨hpos, hneg⟩
  have h4d : Summable (fun z : Fin 4 → ℤ => ∏ i : Fin 4, ((1 + |(z i : ℝ)|) ^ (3 / 2 : ℝ))⁻¹) := by
    let g : ℤ → ℝ := fun n => ((1 + |(n : ℝ)|) ^ (3 / 2 : ℝ))⁻¹
    have h2 : Summable (fun p : ℤ × ℤ => g p.1 * g p.2) :=
      h1d.mul_of_nonneg h1d (fun _ => by positivity) (fun _ => by positivity)
    have h4 : Summable (fun q : (ℤ × ℤ) × (ℤ × ℤ) => (g q.1.1 * g q.1.2) * (g q.2.1 * g q.2.2)) :=
      h2.mul_of_nonneg h2 (fun _ => by positivity) (fun _ => by positivity)
    let e4 : ((ℤ × ℤ) × (ℤ × ℤ)) ≃ (Fin 4 → ℤ) :=
      { toFun := fun q i => match i with | 0 => q.1.1 | 1 => q.1.2 | 2 => q.2.1 | 3 => q.2.2
        invFun := fun z => ((z 0, z 1), (z 2, z 3))
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
        right_inv := fun z => by ext i; fin_cases i <;> rfl }
    refine e4.summable_iff.mp (h4.congr fun q => ?_)
    dsimp only [Function.comp_def]
    rw [Fin.prod_univ_four]; simp [e4, g]; ring
  have hsum_z : Summable (fun z : Fin 4 → ℤ =>
      Cγ * (max C 0 * 2 ^ 6 / (1 + ‖(1 / 2 : ℝ) • intVec z‖) ^ 6)) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun z => ?_)
      (h4d.mul_left (Cγ * (max C 0 * 2 ^ 12)))
    have hge_i : ∀ i : Fin 4, (1 + |(z i : ℝ)|) ^ (3 / 2 : ℝ) ≤ (2 * (1 + ‖(1 / 2 : ℝ) • intVec z‖)) ^ (3 / 2 : ℝ) := by
      intro i
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      have hi : |(1 / 2 : ℝ) * (z i : ℝ)| ≤ ‖(1 / 2 : ℝ) • intVec z‖ := by
        simpa [intVec, Real.norm_eq_abs] using PiLp.norm_apply_le ((1 / 2 : ℝ) • intVec z) i
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hi
      linarith
    have hprod_le : (∏ i : Fin 4, (1 + |(z i : ℝ)|) ^ (3 / 2 : ℝ)) ≤
        (2 * (1 + ‖(1 / 2 : ℝ) • intVec z‖)) ^ 6 := by
      have h0 := hge_i 0; have h1 := hge_i 1; have h2 := hge_i 2; have h3 := hge_i 3
      have hprod4 : (∏ i : Fin 4, (1 + |(z i : ℝ)|) ^ (3 / 2 : ℝ)) ≤
          ((2 * (1 + ‖(1 / 2 : ℝ) • intVec z‖)) ^ (3 / 2 : ℝ)) ^ (4 : ℕ) := by
        rw [Fin.prod_univ_four]
        have hm01 := mul_le_mul h0 h1 (by positivity) (by positivity)
        have hm23 := mul_le_mul h2 h3 (by positivity) (by positivity)
        have hm := mul_le_mul hm01 hm23 (by positivity) (by positivity)
        have heq : ((2 * (1 + ‖(1 / 2 : ℝ) • intVec z‖)) ^ (3 / 2 : ℝ)) ^ (4 : ℕ) =
            ((2 * (1 + ‖(1 / 2 : ℝ) • intVec z‖)) ^ (3 / 2 : ℝ) *
              (2 * (1 + ‖(1 / 2 : ℝ) • intVec z‖)) ^ (3 / 2 : ℝ)) *
            ((2 * (1 + ‖(1 / 2 : ℝ) • intVec z‖)) ^ (3 / 2 : ℝ) *
              (2 * (1 + ‖(1 / 2 : ℝ) • intVec z‖)) ^ (3 / 2 : ℝ)) := by ring
        linarith
      calc ∏ i : Fin 4, (1 + |(z i : ℝ)|) ^ (3 / 2 : ℝ)
          ≤ ((2 * (1 + ‖(1 / 2 : ℝ) • intVec z‖)) ^ (3 / 2 : ℝ)) ^ (4 : ℕ) := hprod4
        _ = (2 * (1 + ‖(1 / 2 : ℝ) • intVec z‖)) ^ ((3 / 2 : ℝ) * (4 : ℕ)) :=
            (Real.rpow_mul_natCast (by positivity) _ _).symm
        _ = (2 * (1 + ‖(1 / 2 : ℝ) • intVec z‖)) ^ 6 := by
            rw [show (3 / 2 : ℝ) * (4 : ℕ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hinv : ((2 * (1 + ‖(1 / 2 : ℝ) • intVec z‖)) ^ 6)⁻¹ ≤
        ∏ i : Fin 4, ((1 + |(z i : ℝ)|) ^ (3 / 2 : ℝ))⁻¹ := by
      rw [Finset.prod_inv_distrib]
      exact inv_anti₀ (Finset.prod_pos fun _ _ => by positivity) hprod_le
    rw [mul_pow] at hinv
    have hmul_eq : Cγ * (max C 0 * 2 ^ 6 / (1 + ‖(1 / 2 : ℝ) • intVec z‖) ^ 6) =
        Cγ * (max C 0 * 2 ^ 12) * (2 ^ 6 * (1 + ‖(1 / 2 : ℝ) • intVec z‖) ^ 6)⁻¹ := by
      have hpos : (1 + ‖(1 / 2 : ℝ) • intVec z‖) ^ 6 ≠ 0 := by positivity
      field_simp [hpos]
    rw [hmul_eq]
    exact mul_le_mul_of_nonneg_left hinv (by positivity)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum_z]
  exact ENNReal.ofReal_lt_top

lemma schwartz_integrable_autocorr (P : Measure CountingMeasure) (hP : StationaryUnitGapLaw P)
    (f : 𝓢(E4, ℂ)) : Integrable (fun x : E4 => f x) (autocorr P) := by
  obtain ⟨C0, hC0⟩ := f.decay' 0 0
  obtain ⟨C6, hC6⟩ := f.decay' 6 0
  refine integrable_of_decay6_autocorr P hP f.continuous.aestronglyMeasurable
    (2 ^ 6 * (max C0 0 + max C6 0)) fun x => ?_
  have h0 : ‖f x‖ ≤ max C0 0 := by
    have := hC0 x; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
    exact this.trans (le_max_left _ _)
  have h6 : ‖x‖ ^ 6 * ‖f x‖ ≤ max C6 0 := by
    have := hC6 x; simp only [norm_iteratedFDeriv_zero] at this
    exact this.trans (le_max_left _ _)
  have hpow : (1 + ‖x‖) ^ 6 ≤ 2 ^ 6 * (1 + ‖x‖ ^ 6) := by
    have hmax : 1 + ‖x‖ ≤ 2 * max 1 ‖x‖ := by
      have := le_max_left (1 : ℝ) ‖x‖; have := le_max_right (1 : ℝ) ‖x‖; linarith
    calc (1 + ‖x‖) ^ 6 ≤ (2 * max 1 ‖x‖) ^ 6 := pow_le_pow_left₀ (by positivity) hmax 6
      _ = 2 ^ 6 * (max 1 ‖x‖) ^ 6 := mul_pow 2 _ 6
      _ ≤ 2 ^ 6 * (1 + ‖x‖ ^ 6) := by
          gcongr
          rcases le_total 1 ‖x‖ with h | h
          · rw [max_eq_right h]; linarith
          · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (norm_nonneg x) 6]
  rw [le_div_iff₀ (by positivity)]
  calc ‖f x‖ * (1 + ‖x‖) ^ 6
      ≤ ‖f x‖ * (2 ^ 6 * (1 + ‖x‖ ^ 6)) := mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
    _ = 2 ^ 6 * (‖f x‖ + ‖x‖ ^ 6 * ‖f x‖) := by ring
    _ ≤ 2 ^ 6 * (max C0 0 + max C6 0) := by gcongr

/-! ### Part 5: Finite-box periodogram identity and existence, uniqueness, gap, symmetry of `η` -/

/-- Exact identity for the finite-box periodogram `μ_N` on `Q_N = [0, N)⁴`:
for every `f ∈ 𝓢(E4, ℂ)`, `∫ ξ, f(ξ) * g_N(ξ) dξ = 4 * ∫ x, w_N(x) * (𝓕 f)(x) dγ(x)`
where `w_N(x) = N⁻⁴ * vol(Q_N ∩ (Q_N + x))`. -/
def boxQ (N : ℕ) : Set E4 :=
  {x : E4 | ∀ i : Fin 4, 0 ≤ x i ∧ x i < (N : ℝ)}

lemma boxQ_measurableSet (N : ℕ) : MeasurableSet (boxQ N) := by
  have heq : boxQ N = ⋂ i : Fin 4, {x : E4 | 0 ≤ x i ∧ x i < (N : ℝ)} := by ext x; simp [boxQ]
  rw [heq]
  exact MeasurableSet.iInter fun i =>
    (isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)).measurableSet.inter
      (isOpen_lt (PiLp.continuous_apply 2 _ i) continuous_const).measurableSet

lemma boxQ_subset_ball (N : ℕ) : boxQ N ⊆ Metric.ball (0 : E4) (2 * (N : ℝ) + 1) := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ 4 * (N : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin 4, ‖x i‖ ^ 2 ≤ ∑ _i : Fin 4, (N : ℝ) ^ 2 := Finset.sum_le_sum fun i _ => by
          have ⟨h0, hN⟩ := hx i; rw [Real.norm_eq_abs, abs_of_nonneg h0]; nlinarith
      _ = 4 * (N : ℝ) ^ 2 := by norm_num
  nlinarith [norm_nonneg x]

def tentWeight (N : ℕ) (x : E4) : ℝ :=
  ((N : ℝ) ^ 4)⁻¹ * volume.real (boxQ N ∩ ((fun p => p - x) ⁻¹' boxQ N))

lemma tentWeight_nonneg (N : ℕ) (x : E4) : 0 ≤ tentWeight N x := by
  unfold tentWeight; positivity

lemma tentWeight_le_one {N : ℕ} (hN : 1 ≤ N) (x : E4) : tentWeight N x ≤ 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hvolQ : volume (boxQ N) = ENNReal.ofReal ((N : ℝ) ^ 4) := by
    have heq : boxQ N = {y : E4 | ∀ i : Fin 4, (0 : ℝ) ≤ y i ∧ y i < (N : ℝ)} := rfl
    rw [heq, volume_box_E4]
    simp [ENNReal.ofReal_pow hNpos.le]
  have hsub : volume.real (boxQ N ∩ ((fun p => p - x) ⁻¹' boxQ N)) ≤ (N : ℝ) ^ 4 := by
    have h1 : volume (boxQ N ∩ ((fun p => p - x) ⁻¹' boxQ N)) ≤ volume (boxQ N) :=
      measure_mono Set.inter_subset_left
    rw [hvolQ] at h1
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rwa [ENNReal.toReal_ofReal (by positivity)] at h2
  unfold tentWeight
  rw [← div_eq_inv_mul, div_le_one (by positivity)]
  exact hsub

lemma tentWeight_formula {N : ℕ} (hN : 1 ≤ N) (x : E4) :
    tentWeight N x = ∏ i : Fin 4, max 0 (1 - |x i| / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have heq : boxQ N ∩ ((fun p => p - x) ⁻¹' boxQ N) =
      {y : E4 | ∀ i : Fin 4, max 0 (x i) ≤ y i ∧ y i < min (N : ℝ) ((N : ℝ) + x i)} := by
    ext y
    simp only [Set.mem_inter_iff, boxQ, Set.mem_setOf_eq, Set.mem_preimage]
    constructor
    · intro ⟨h1, h2⟩ i
      have ⟨a1, b1⟩ := h1 i; have ⟨a2, b2⟩ := h2 i
      have hsub_i : (y - x) i = y i - x i := rfl
      rw [hsub_i] at a2 b2
      exact ⟨max_le a1 (by linarith), lt_min b1 (by linarith)⟩
    · intro h
      refine ⟨fun i => ⟨(le_max_left _ _).trans (h i).1, lt_of_lt_of_le (h i).2 (min_le_left _ _)⟩,
        fun i => ?_⟩
      have hsub_i : (y - x) i = y i - x i := rfl
      rw [hsub_i]
      exact ⟨by linarith [(le_max_right (0 : ℝ) (x i)).trans (h i).1],
        by linarith [lt_of_lt_of_le (h i).2 (min_le_right (N : ℝ) ((N : ℝ) + x i))]⟩
  rw [tentWeight, Measure.real, heq, volume_box_E4, ENNReal.toReal_prod]
  have hlen : ∀ i : Fin 4, (ENNReal.ofReal (min (N : ℝ) ((N : ℝ) + x i) - max 0 (x i))).toReal =
      (N : ℝ) * max 0 (1 - |x i| / (N : ℝ)) := by
    intro i
    have hdiff : min (N : ℝ) ((N : ℝ) + x i) - max 0 (x i) = (N : ℝ) - |x i| := by
      rcases le_or_gt 0 (x i) with h | h
      · rw [abs_of_nonneg h, max_eq_right h, min_eq_left (by linarith)]
      · rw [abs_of_neg h, max_eq_left h.le, min_eq_right (by linarith)]; ring
    rw [hdiff]
    rcases le_or_gt 0 ((N : ℝ) - |x i|) with h | h
    · rw [ENNReal.toReal_ofReal h, max_eq_right (by rw [sub_nonneg, div_le_one hNpos]; linarith)]
      field_simp [hNpos.ne']
    · rw [ENNReal.ofReal_of_nonpos h.le, ENNReal.toReal_zero,
        max_eq_left (by rw [sub_nonpos, one_le_div hNpos]; linarith), mul_zero]
  simp_rw [hlen, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  field_simp [hNpos.ne']

lemma tentWeight_tendsto_one (x : E4) :
    Tendsto (fun N : ℕ => tentWeight N x) atTop (𝓝 1) := by
  have htend : Tendsto (fun N : ℕ => ∏ i : Fin 4, max 0 (1 - |x i| / (N : ℝ))) atTop
      (𝓝 (∏ _i : Fin 4, (1 : ℝ))) := by
    refine tendsto_finset_prod' Finset.univ _ _ fun i _ => ?_
    have hdiv : Tendsto (fun N : ℕ => |x i| / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat |x i|
    have hsub : Tendsto (fun N : ℕ => 1 - |x i| / (N : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hdiv
    simpa using (tendsto_const_nhds (x := (0 : ℝ))).max hsub
  simp only [Finset.prod_const_one] at htend
  exact htend.congr' (eventually_atTop.mpr ⟨1, fun N hN => (tentWeight_formula hN x).symm⟩)

/-- Periodogram density on `E4` for box `[0, N)⁴`:
`g_N(ξ) = (4 / N⁴) * ∫ X, ‖∑_{p ∈ X ∩ Q_N} m(p) e^{-2π i ⟨p, ξ⟩}‖² ∂P`. -/
def periodogramDensity (P : Measure CountingMeasure) (N : ℕ) (ξ : E4) : ℝ :=
  (4 / (N : ℝ) ^ 4) * ∫ X : CountingMeasure,
    ‖∑ p ∈ (X.window (2 * (N : ℝ) + 1)).filter (fun p => p ∈ boxQ N),
      (X.mult p : ℂ) * (Real.fourierChar (-(inner ℝ p ξ : ℝ)) : ℂ)‖ ^ 2 ∂P

/-- Periodogram measure `μ_N = volume.withDensity (ofReal ∘ periodogramDensity P N)`. -/
def periodogramMeasure (P : Measure CountingMeasure) (N : ℕ) : Measure E4 :=
  volume.withDensity fun ξ => ENNReal.ofReal (periodogramDensity P N ξ)

lemma tentWeight_continuous {N : ℕ} (hN : 1 ≤ N) : Continuous (tentWeight N) := by
  have hform : tentWeight N = fun x : E4 => ∏ i : Fin 4, max 0 (1 - |x i| / (N : ℝ)) :=
    funext (tentWeight_formula hN)
  rw [hform]
  refine continuous_finset_prod' Finset.univ _ fun i _ => continuous_const.max (continuous_const.sub ?_)
  exact (continuous_abs.comp (PiLp.continuous_apply 2 _ i)).div_const _

private lemma tentWeight_zero_of_outside {N : ℕ} {x : E4}
    (hx : x ∉ Metric.ball (0 : E4) (2 * (2 * (N : ℝ) + 1))) : tentWeight N x = 0 := by
  have hemp : boxQ N ∩ ((fun p => p - x) ⁻¹' boxQ N) = ∅ := by
    ext p; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false, not_and]
    intro hp1 hp2
    apply hx
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : ‖p‖ < 2 * (N : ℝ) + 1 := by simpa [Metric.mem_ball, dist_zero_right] using boxQ_subset_ball N hp1
    have h2 : ‖p - x‖ < 2 * (N : ℝ) + 1 := by simpa [Metric.mem_ball, dist_zero_right] using boxQ_subset_ball N hp2
    have h3 : ‖x‖ ≤ ‖p‖ + ‖p - x‖ := by have := norm_sub_le p (p - x); simpa using this
    linarith
  simp [tentWeight, hemp]

/-- Key Fourier identity for the periodogram measure:
for every `N ≥ 1` and every `f ∈ 𝓢(E4, ℂ)`,
`∫ ξ, f ξ ∂(periodogramMeasure P N) = 4 * ∫ x, tentWeight N x * (𝓕 f) x ∂(autocorr P)`. -/
theorem periodogram_fourier_eq (P : Measure CountingMeasure) (hP : StationaryUnitGapLaw P)
    {N : ℕ} (hN : 1 ≤ N) (f : 𝓢(E4, ℂ)) :
    Integrable (fun ξ : E4 => f ξ) (periodogramMeasure P N) ∧
    ∫ ξ : E4, f ξ ∂(periodogramMeasure P N) =
      4 * ∫ x : E4, (tentWeight N x : ℂ) * (𝓕 f) x ∂(autocorr P) := by
  haveI : IsProbabilityMeasure P := hP.1
  haveI : SigmaFinite (autocorr P) := autocorr_sigmaFinite P hP
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let R : ℝ := 2 * (N : ℝ) + 1
  let trigSum : CountingMeasure → E4 → ℂ := fun X ξ =>
    ∑ p ∈ (X.window R).filter (fun p => p ∈ boxQ N),
      (X.mult p : ℂ) * (Real.fourierChar (-(inner ℝ p ξ : ℝ)) : ℂ)
  have hsq_complex : ∀ X : CountingMeasure, ∀ ξ : E4,
      ((‖trigSum X ξ‖ ^ 2 : ℝ) : ℂ) =
        ∑ p ∈ (X.window R).filter (fun p => p ∈ boxQ N),
          ∑ q ∈ (X.window R).filter (fun q => q ∈ boxQ N),
            ((X.mult p : ℝ) * (X.mult q : ℝ) : ℂ) *
              (Real.fourierChar (-(inner ℝ (p - q) ξ : ℝ)) : ℂ) := by
    intro X ξ
    have h1 : ((‖trigSum X ξ‖ ^ 2 : ℝ) : ℂ) = trigSum X ξ * starRingEnd ℂ (trigSum X ξ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h1]; dsimp only [trigSum]
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul, Complex.conj_natCast]
    have hchar_mul : (Real.fourierChar (-(inner ℝ p ξ : ℝ)) : ℂ) *
        starRingEnd ℂ (Real.fourierChar (-(inner ℝ q ξ : ℝ)) : ℂ) =
        (Real.fourierChar (-(inner ℝ (p - q) ξ : ℝ)) : ℂ) := by
      rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, ← Real.fourierChar.map_neg_eq_inv,
        ← Real.fourierChar.map_add_eq_mul]
      congr 2; rw [inner_sub_left]; ring
    calc ((X.mult p : ℂ) * (Real.fourierChar (-(inner ℝ p ξ : ℝ)) : ℂ)) *
            ((X.mult q : ℂ) * starRingEnd ℂ (Real.fourierChar (-(inner ℝ q ξ : ℝ)) : ℂ))
        = ((X.mult p : ℂ) * (X.mult q : ℂ)) *
            ((Real.fourierChar (-(inner ℝ p ξ : ℝ)) : ℂ) *
              starRingEnd ℂ (Real.fourierChar (-(inner ℝ q ξ : ℝ)) : ℂ)) := by ring
      _ = ((X.mult p : ℝ) * (X.mult q : ℝ) : ℂ) *
            (Real.fourierChar (-(inner ℝ (p - q) ξ : ℝ)) : ℂ) := by
            rw [hchar_mul]; push_cast; rfl
  -- Exact identity for periodogramDensity P N ξ via meanPairMeasure_eq_prod!
  have hdens_eq : ∀ ξ : E4,
      ((periodogramDensity P N ξ : ℝ) : ℂ) =
        4 * ∫ x : E4, (tentWeight N x : ℂ) *
          (Real.fourierChar (-(inner ℝ x ξ : ℝ)) : ℂ) ∂(autocorr P) := by
    intro ξ
    let H : E4 × E4 → ℂ := fun px =>
      if px.1 ∈ boxQ N ∧ px.1 - px.2 ∈ boxQ N then
        (Real.fourierChar (-(inner ℝ px.2 ξ : ℝ)) : ℂ)
      else 0
    have hHset : MeasurableSet {px : E4 × E4 | px.1 ∈ boxQ N ∧ px.1 - px.2 ∈ boxQ N} :=
      ((boxQ_measurableSet N).preimage measurable_fst).inter
        ((boxQ_measurableSet N).preimage (continuous_fst.sub continuous_snd).measurable)
    have hH_meas : Measurable H := by
      refine Measurable.ite hHset ?_ measurable_const
      exact (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
        (by fun_prop : Continuous fun px : E4 × E4 => -(inner ℝ px.2 ξ : ℝ)))).measurable
    have hX_int : ∀ X : CountingMeasure,
        ∫ px : E4 × E4, H px ∂(pairMeasureOf X) = ((‖trigSum X ξ‖ ^ 2 : ℝ) : ℂ) := by
      intro X
      rw [hsq_complex X ξ]
      let S := (X.window R).filter (fun p => p ∈ boxQ N)
      have hsub_fin : ∀ p : {x : E4 // X.mult x ≠ 0}, p.1 ∈ boxQ N → p.1 ∈ S := fun p hp =>
        Finset.mem_filter.mpr ⟨(X.finite_support R).mem_toFinset.mpr
          ⟨by simpa [Metric.mem_ball, dist_zero_right] using boxQ_subset_ball N hp, p.2⟩, hp⟩
      have hpair_H : ∫ px : E4 × E4, H px ∂(pairMeasureOf X) =
          ∫ px in {px : E4 × E4 | px.1 ∈ boxQ N ∧ px.1 - px.2 ∈ boxQ N}, H px ∂(pairMeasureOf X) := by
        rw [← integral_indicator hHset]
        refine integral_congr_ae (Eventually.of_forall fun px => ?_)
        by_cases hpx : px ∈ {px : E4 × E4 | px.1 ∈ boxQ N ∧ px.1 - px.2 ∈ boxQ N}
        · rw [Set.indicator_of_mem hpx]
        · rw [Set.indicator_of_notMem hpx]
          have hnot : ¬(px.1 ∈ boxQ N ∧ px.1 - px.2 ∈ boxQ N) := hpx
          simp [H, hnot]
      have hrest_eq : (pairMeasureOf X).restrict {px : E4 × E4 | px.1 ∈ boxQ N ∧ px.1 - px.2 ∈ boxQ N} =
          ∑ p ∈ S, ∑ q ∈ S, ((X.mult p * X.mult q : ℕ) : ℝ≥0∞) • Measure.dirac (p, p - q) := by
        ext A hA
        rw [Measure.restrict_apply hA, measure_finset_sum_apply]
        simp_rw [measure_finset_sum_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA]
        unfold pairMeasureOf
        rw [Measure.sum_apply _ (hA.inter hHset)]
        let Ssub : Finset {x : E4 // X.mult x ≠ 0} :=
          S.attach.map ⟨fun p => ⟨p.1, ((X.finite_support R).mem_toFinset.mp (Finset.mem_filter.mp p.2).1).2⟩,
            fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
        rw [tsum_eq_sum (s := Ssub)]
        · rw [Finset.sum_map]
          have hattach1 := Finset.sum_attach S fun p : E4 =>
            ((X.mult p : ℝ≥0∞) • Measure.sum fun q : {y : E4 // X.mult y ≠ 0} =>
              (X.mult q.1 : ℝ≥0∞) • Measure.dirac (p, p - q.1))
              (A ∩ {px : E4 × E4 | px.1 ∈ boxQ N ∧ px.1 - px.2 ∈ boxQ N})
          refine hattach1.trans ?_
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [Measure.smul_apply, smul_eq_mul, Measure.sum_apply _ (hA.inter hHset),
            tsum_eq_sum (s := Ssub)]
          · rw [Finset.sum_map, Finset.mul_sum]
            have hattach2 := Finset.sum_attach S fun q : E4 =>
              (X.mult p : ℝ≥0∞) * (((X.mult q : ℝ≥0∞) • Measure.dirac (p, p - q))
                (A ∩ {px : E4 × E4 | px.1 ∈ boxQ N ∧ px.1 - px.2 ∈ boxQ N}))
            refine hattach2.trans ?_
            refine Finset.sum_congr rfl fun q hq => ?_
            rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (hA.inter hHset)]
            have hpQ : p ∈ boxQ N := (Finset.mem_filter.mp hp).2
            have hqQ : q ∈ boxQ N := (Finset.mem_filter.mp hq).2
            have hmem : (p, p - q) ∈ {px : E4 × E4 | px.1 ∈ boxQ N ∧ px.1 - px.2 ∈ boxQ N} := by
              simp [hpQ, hqQ]
            simp only [Set.indicator, Set.mem_inter_iff, hmem, and_true, Nat.cast_mul, mul_assoc]
          · intro q hq
            have hnot : q.1 ∉ boxQ N := fun hm => hq (Finset.mem_map.mpr ⟨⟨q.1, hsub_fin q hm⟩, Finset.mem_attach _ _, rfl⟩)
            rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (hA.inter hHset)]
            simp [Set.indicator, hnot]
        · intro p hp
          have hnot : p.1 ∉ boxQ N := fun hm => hp (Finset.mem_map.mpr ⟨⟨p.1, hsub_fin p hm⟩, Finset.mem_attach _ _, rfl⟩)
          rw [Measure.smul_apply, smul_eq_mul, Measure.sum_apply _ (hA.inter hHset)]
          have h0 : ∀ q : {y : E4 // X.mult y ≠ 0},
              ((X.mult q.1 : ℝ≥0∞) • Measure.dirac (p.1, p.1 - q.1)) (A ∩ _) = 0 := fun q => by
            rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (hA.inter hHset)]
            simp [Set.indicator, hnot]
          simp [h0]
      rw [hpair_H, hrest_eq, integral_finset_sum_measure']
      · refine Finset.sum_congr rfl fun p hp => ?_
        rw [integral_finset_sum_measure']
        · refine Finset.sum_congr rfl fun q hq => ?_
          rw [integral_smul_measure, integral_dirac' _ _ hH_meas.stronglyMeasurable]
          have hpQ : p ∈ boxQ N := (Finset.mem_filter.mp hp).2
          have hqQ : q ∈ boxQ N := (Finset.mem_filter.mp hq).2
          simp [H, hpQ, hqQ, ENNReal.toReal_natCast, Complex.real_smul]
        · intro q _
          by_cases h0 : ((X.mult p * X.mult q : ℕ) : ℝ≥0∞) = 0
          · rw [h0, zero_smul]; exact integrable_zero_measure
          · exact (integrable_smul_measure h0 (ENNReal.natCast_ne_top _)).mpr (integrable_dirac (by simp))
      · intro p _
        exact integrable_finset_sum_measure_iff.mpr fun q _ => by
          by_cases h0 : ((X.mult p * X.mult q : ℕ) : ℝ≥0∞) = 0
          · rw [h0, zero_smul]; exact integrable_zero_measure
          · exact (integrable_smul_measure h0 (ENNReal.natCast_ne_top _)).mpr (integrable_dirac (by simp))
    have hH_int_prod : Integrable H (volume.prod (autocorr P)) := by
      refine ⟨hH_meas.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral, lintegral_prod _ hH_meas.enorm.aemeasurable]
      have hbound : ∀ p : E4, ∫⁻ x : E4, ‖H (p, x)‖ₑ ∂(autocorr P) ≤
          (boxQ N).indicator (fun _ => autocorr P (Metric.ball (0 : E4) (2 * R))) p := fun p => by
        by_cases hp : p ∈ boxQ N
        · rw [Set.indicator_of_mem hp]
          have hle : ∀ x : E4, ‖H (p, x)‖ₑ ≤ (Metric.ball (0 : E4) (2 * R)).indicator (fun _ => 1) x := fun x => by
            by_cases hx : p - x ∈ boxQ N
            · have hball : x ∈ Metric.ball (0 : E4) (2 * R) := by
                rw [Metric.mem_ball, dist_zero_right]
                have h1 : ‖p‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using boxQ_subset_ball N hp
                have h2 : ‖p - x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using boxQ_subset_ball N hx
                have h3 : ‖x‖ ≤ ‖p‖ + ‖p - x‖ := by have := norm_sub_le p (p - x); simpa using this
                linarith
              simp [H, hp, hx, Set.indicator_of_mem hball]
            · simp [H, hx]
          calc ∫⁻ x, ‖H (p, x)‖ₑ ∂(autocorr P)
              ≤ ∫⁻ x, (Metric.ball (0 : E4) (2 * R)).indicator (fun _ => 1) x ∂(autocorr P) :=
                lintegral_mono hle
            _ = autocorr P (Metric.ball (0 : E4) (2 * R)) := by
                rw [lintegral_indicator Metric.isOpen_ball.measurableSet, setLIntegral_const, one_mul]
        · rw [Set.indicator_of_notMem hp]; simp [H, hp]
      refine lt_of_le_of_lt (lintegral_mono hbound) ?_
      rw [lintegral_indicator (boxQ_measurableSet N), setLIntegral_const]
      exact ENNReal.mul_lt_top (autocorr_ball_lt_top P hP (2 * R))
        (lt_of_le_of_lt (measure_mono (boxQ_subset_ball N)) measure_ball_lt_top)
    have hH_int_M : Integrable H (meanPairMeasure P) := by
      rwa [meanPairMeasure_eq_prod P hP]
    have hway1 : ∫ px : E4 × E4, H px ∂(meanPairMeasure P) =
        ∫ X : CountingMeasure, ((‖trigSum X ξ‖ ^ 2 : ℝ) : ℂ) ∂P := by
      have hbind := integral_bind_complex (μ := P) (m := pairMeasureOf)
        measurable_pairMeasureOf.aemeasurable hH_meas hH_int_M
      unfold meanPairMeasure
      rw [hbind]
      refine integral_congr_ae (Eventually.of_forall fun X => hX_int X)
    have hway2 : ∫ px : E4 × E4, H px ∂(meanPairMeasure P) =
        ((N : ℝ) ^ 4 : ℂ) * ∫ x : E4, (tentWeight N x : ℂ) *
          (Real.fourierChar (-(inner ℝ x ξ : ℝ)) : ℂ) ∂(autocorr P) := by
      rw [meanPairMeasure_eq_prod P hP, integral_prod_symm H hH_int_prod]
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      have hinner : (∫ p : E4, H (p, x) ∂volume) =
          volume.real (boxQ N ∩ ((fun p => p - x) ⁻¹' boxQ N)) •
            (Real.fourierChar (-(inner ℝ x ξ : ℝ)) : ℂ) := by
        have hfn : (fun p : E4 => H (p, x)) =
            (boxQ N ∩ ((fun p => p - x) ⁻¹' boxQ N)).indicator
              (fun _ => (Real.fourierChar (-(inner ℝ x ξ : ℝ)) : ℂ)) := by
          ext p; by_cases hp : p ∈ boxQ N ∧ p - x ∈ boxQ N <;> simp [H, Set.indicator, hp]
        have hset_m : MeasurableSet (boxQ N ∩ ((fun p : E4 => p - x) ⁻¹' boxQ N)) :=
          (boxQ_measurableSet N).inter ((boxQ_measurableSet N).preimage (measurable_id.sub measurable_const))
        rw [hfn, integral_indicator hset_m, setIntegral_const]
      rw [hinner, Complex.real_smul]
      dsimp only [tentWeight]
      push_cast
      have hN4 : ((N : ℂ) ^ 4) ≠ 0 := by exact_mod_cast (pow_pos hNpos 4).ne'
      field_simp [hN4]
    have hcomb := hway1.symm.trans hway2
    unfold periodogramDensity
    have hint_norm2 : Integrable (fun X : CountingMeasure => ‖trigSum X ξ‖ ^ 2) P := by
      have hH_re : Integrable (fun X : CountingMeasure => (∫ px : E4 × E4, H px ∂(pairMeasureOf X)).re) P :=
        (integral_bind_real measurable_pairMeasureOf.aemeasurable
          (Complex.continuous_re.measurable.comp hH_meas) hH_int_M.re).1.congr
          ((integrable_bind_ae measurable_pairMeasureOf.aemeasurable hH_meas hH_int_M).mono fun X hX =>
            (integral_re_complex hX).symm)
      refine hH_re.congr (Eventually.of_forall fun X => by dsimp only; rw [hX_int X, Complex.ofReal_re])
    rw [Complex.ofReal_mul, ← integral_ofReal_complex hint_norm2, hcomb]
    have hN4 : ((N : ℂ) ^ 4) ≠ 0 := by exact_mod_cast (pow_pos hNpos 4).ne'
    push_cast; field_simp [hN4]
  have hdens_nn : ∀ ξ : E4, 0 ≤ periodogramDensity P N ξ := fun ξ => by
    unfold periodogramDensity
    exact mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
  have hint_tw : Integrable (tentWeight N) (autocorr P) := by
    have hint_ind : Integrable ((Metric.ball (0 : E4) (2 * R)).indicator (fun _ => (1 : ℝ))) (autocorr P) :=
      (integrableOn_const (autocorr_ball_lt_top P hP (2 * R)).ne).integrable_indicator
        Metric.isOpen_ball.measurableSet
    refine hint_ind.mono' (tentWeight_continuous hN).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (tentWeight_nonneg N x)]
    by_cases hx : x ∈ Metric.ball (0 : E4) (2 * R)
    · rw [Set.indicator_of_mem hx]; exact tentWeight_le_one hN x
    · rw [Set.indicator_of_notMem hx, tentWeight_zero_of_outside hx]
  have hdens_cont : Continuous (periodogramDensity P N) := by
    have hre_eq : periodogramDensity P N = fun ξ =>
        (4 * ∫ x : E4, (tentWeight N x : ℂ) *
          (Real.fourierChar (-(inner ℝ x ξ : ℝ)) : ℂ) ∂(autocorr P)).re := by
      ext ξ; rw [← hdens_eq ξ, Complex.ofReal_re]
    rw [hre_eq]
    refine Complex.continuous_re.comp (continuous_const.mul ?_)
    refine MeasureTheory.continuous_of_dominated (bound := tentWeight N) ?_ ?_ hint_tw ?_
    · intro ξ
      exact ((Complex.continuous_ofReal.comp (tentWeight_continuous hN)).mul
        (continuous_subtype_val.comp (Real.continuous_fourierChar.comp (by fun_prop)))).aestronglyMeasurable
    · intro ξ; refine Eventually.of_forall fun x => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (tentWeight_nonneg N x), Circle.norm_coe, mul_one]
    · refine Eventually.of_forall fun x => ?_
      exact (continuous_const.mul (continuous_subtype_val.comp
        (Real.continuous_fourierChar.comp (by fun_prop))) : Continuous fun ξ : E4 =>
          (tentWeight N x : ℂ) * (Real.fourierChar (-(inner ℝ x ξ : ℝ)) : ℂ))
  have hdens_le : ∀ ξ : E4, periodogramDensity P N ξ ≤ 4 * ∫ x : E4, tentWeight N x ∂(autocorr P) := fun ξ => by
    have hre := congrArg Complex.re (hdens_eq ξ)
    rw [Complex.ofReal_re] at hre
    rw [hre, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine (Complex.re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
    refine le_of_eq (integral_congr_ae (Eventually.of_forall fun x => ?_))
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (tentWeight_nonneg N x), Circle.norm_coe, mul_one]
  -- Fubini on E4 × E4 with (volume, autocorr P) for K(ξ, x) = f(ξ) * tentWeight N x * fourierChar(-⟨x, ξ⟩)!
  have hFub_int : Integrable (Function.uncurry fun ξ x : E4 =>
      f ξ * ((tentWeight N x : ℂ) * (Real.fourierChar (-(inner ℝ x ξ : ℝ)) : ℂ)))
      (volume.prod (autocorr P)) := by
    have hcont : Continuous (Function.uncurry fun ξ x : E4 =>
        f ξ * ((tentWeight N x : ℂ) * (Real.fourierChar (-(inner ℝ x ξ : ℝ)) : ℂ))) := by
      have h1 : Continuous fun p : E4 × E4 => f p.1 := f.continuous.comp continuous_fst
      have h2 : Continuous fun p : E4 × E4 => (tentWeight N p.2 : ℂ) :=
        Complex.continuous_ofReal.comp ((tentWeight_continuous hN).comp continuous_snd)
      have h3 : Continuous fun p : E4 × E4 => (Real.fourierChar (-(inner ℝ p.2 p.1 : ℝ)) : ℂ) :=
        continuous_subtype_val.comp (Real.continuous_fourierChar.comp
          (continuous_neg.comp (continuous_snd.inner continuous_fst)))
      exact h1.mul (h2.mul h3)
    have hprod_norm : Integrable (fun p : E4 × E4 => ‖f p.1‖ * tentWeight N p.2)
        (volume.prod (autocorr P)) := f.integrable.norm.mul_prod hint_tw
    refine hprod_norm.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun ⟨ξ, x⟩ => ?_)
    simp only [Function.uncurry_apply_pair, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (tentWeight_nonneg N x), Circle.norm_coe, mul_one, le_refl]
  have hdens_meas : Measurable (fun ξ : E4 => ENNReal.ofReal (periodogramDensity P N ξ)) :=
    ENNReal.measurable_ofReal.comp hdens_cont.measurable
  have hint_mu : Integrable (fun ξ : E4 => f ξ) (periodogramMeasure P N) := by
    unfold periodogramMeasure
    change Integrable (f : E4 → ℂ) (volume.withDensity fun ξ => ENNReal.ofReal (periodogramDensity P N ξ))
    rw [integrable_withDensity_iff_integrable_smul' hdens_meas (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine (f.integrable.norm.const_mul (4 * ∫ x : E4, tentWeight N x ∂(autocorr P))).mono'
      ((hdens_meas.ennreal_toReal.smul f.continuous.measurable).aestronglyMeasurable)
      (Eventually.of_forall fun ξ => ?_)
    rw [ENNReal.toReal_ofReal (hdens_nn ξ), norm_smul, Real.norm_of_nonneg (hdens_nn ξ)]
    exact mul_le_mul_of_nonneg_right (hdens_le ξ) (norm_nonneg _)
  refine ⟨hint_mu, ?_⟩
  unfold periodogramMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hdens_meas
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hlhs_eq : (∫ ξ : E4, (ENNReal.ofReal (periodogramDensity P N ξ)).toReal • f ξ ∂volume) =
      4 * ∫ ξ : E4, ∫ x : E4,
        f ξ * ((tentWeight N x : ℂ) * (Real.fourierChar (-(inner ℝ x ξ : ℝ)) : ℂ)) ∂(autocorr P) ∂volume := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hdens_nn ξ), Complex.real_smul, hdens_eq ξ, integral_const_mul]
    ring
  rw [hlhs_eq, integral_integral_swap hFub_int]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hinner : (∫ ξ : E4, f ξ * ((tentWeight N x : ℂ) * (Real.fourierChar (-(inner ℝ x ξ : ℝ)) : ℂ)) ∂volume) =
      (tentWeight N x : ℂ) * (𝓕 f) x := by
    rw [SchwartzMap.fourier_coe]
    change _ = (tentWeight N x : ℂ) * ∫ ξ : E4, Real.fourierChar (-(inner ℝ ξ x : ℝ)) • f ξ ∂volume
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [Circle.smul_def, smul_eq_mul, real_inner_comm x ξ]; ring
  exact hinner

/-! ### Part 6: Uniqueness, gap, symmetry, and existence of normalized diffraction `η` -/

/-- Uniqueness of the normalized diffraction measure `η` from `IsDiffraction P η`. -/
theorem diffraction_unique (P : Measure CountingMeasure) (hP : StationaryUnitGapLaw P)
    {η₁ η₂ : Measure E4} (h₁ : IsDiffraction P η₁) (h₂ : IsDiffraction P η₂) :
    η₁ = η₂ := by
  -- Every Schwartz function has the same integral against η₁ and η₂!
  have hsch : ∀ f : 𝓢(E4, ℂ), ∫ ξ, f ξ ∂η₁ = ∫ ξ, f ξ ∂η₂ := fun f =>
    (h₁ f).2.2.trans (h₂ f).2.2.symm
  -- First, both η₁ and η₂ are finite on compact sets (bounded above by gaussianSchwartz 1)!
  have hfin_comp : ∀ (η : Measure E4), IsDiffraction P η → IsFiniteMeasureOnCompacts η := by
    intro η hη
    refine ⟨fun K hK => ?_⟩
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E4)
    have hR0 : 0 ≤ max R 0 := le_max_right _ _
    have hsub : K ⊆ Metric.closedBall (0 : E4) (max R 0) :=
      hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
    have hint := (hη (gaussianSchwartz 1 one_pos)).1.re
    have hc_pos : 0 < Real.exp (-(max R 0) ^ 2) := Real.exp_pos _
    have hle : ENNReal.ofReal (Real.exp (-(max R 0) ^ 2)) * η K ≤
        ∫⁻ ξ : E4, ENNReal.ofReal (Real.exp (-‖ξ‖ ^ 2)) ∂η := by
      calc ENNReal.ofReal (Real.exp (-(max R 0) ^ 2)) * η K
          = ∫⁻ _ in K, ENNReal.ofReal (Real.exp (-(max R 0) ^ 2)) ∂η := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ ξ in K, ENNReal.ofReal (Real.exp (-‖ξ‖ ^ 2)) ∂η := by
            refine setLIntegral_mono' hK.measurableSet fun ξ hξ => ENNReal.ofReal_le_ofReal ?_
            apply Real.exp_le_exp.mpr
            have h1 : ‖ξ‖ ≤ max R 0 := by simpa [Metric.mem_closedBall, dist_zero_right] using hsub hξ
            nlinarith [norm_nonneg ξ]
        _ ≤ ∫⁻ ξ : E4, ENNReal.ofReal (Real.exp (-‖ξ‖ ^ 2)) ∂η := lintegral_mono' Measure.restrict_le_self le_rfl
    have hlt_top : ∫⁻ ξ : E4, ENNReal.ofReal (Real.exp (-‖ξ‖ ^ 2)) ∂η < ⊤ := by
      have hint_exp : Integrable (fun ξ : E4 => Real.exp (-‖ξ‖ ^ 2)) η :=
        hint.congr (Eventually.of_forall fun ξ => by simpa using gaussianSchwartz_re 1 one_pos ξ)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_exp (Eventually.of_forall fun _ => Real.exp_nonneg _)]
      exact ENNReal.ofReal_lt_top
    have hmul_lt := lt_of_le_of_lt hle hlt_top
    exact ENNReal.lt_top_of_mul_ne_top_right hmul_lt.ne (ENNReal.ofReal_pos.mpr hc_pos).ne'
  haveI : IsFiniteMeasureOnCompacts η₁ := hfin_comp η₁ h₁
  haveI : IsFiniteMeasureOnCompacts η₂ := hfin_comp η₂ h₂
  -- Equality on all continuous compactly supported real functions g via smooth convolution approximation!
  have hCc : ∀ (g : E4 → ℝ), Continuous g → HasCompactSupport g → ∫ ξ, g ξ ∂η₁ = ∫ ξ, g ξ ∂η₂ := by
    intro g hg hcs
    -- Smooth approximations g_n = convolution (bump_n) g converge uniformly to g with support in a fixed compact ball!
    obtain ⟨R, hR⟩ := hcs.isBounded.subset_closedBall (0 : E4)
    have hR0 : 0 ≤ max R 1 := by positivity
    let bn : ℕ → ContDiffBump (0 : E4) := fun n =>
      ⟨1 / (2 * (n + 1 : ℝ)), 1 / (n + 1 : ℝ), by positivity, by
        have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
        exact div_lt_div_of_pos_left one_pos hpos (by linarith)⟩
    let gn : ℕ → E4 → ℝ := fun n =>
      MeasureTheory.convolution ((bn n).normed volume) g (ContinuousLinearMap.mul ℝ ℝ) volume
    have hgn_eq : ∀ n : ℕ, ∫ ξ, gn n ξ ∂η₁ = ∫ ξ, gn n ξ ∂η₂ := by
      intro n
      have hgn_cd : ContDiff ℝ (⊤ : ℕ∞) (gn n) :=
        (bn n).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ)
          (bn n).contDiff_normed hg.locallyIntegrable
      have hgn_cs : HasCompactSupport (gn n) :=
        (bn n).hasCompactSupport_normed.convolution (ContinuousLinearMap.mul ℝ ℝ) hcs
      let fS : 𝓢(E4, ℂ) :=
        (hgn_cs.comp_left (g := Complex.ofReal) Complex.ofReal_zero).toSchwartzMap
          (Complex.ofRealCLM.contDiff.comp hgn_cd)
      have h1 := congrArg Complex.re (hsch fS)
      rw [integral_re_complex (h₁ fS).1, integral_re_complex (h₂ fS).1] at h1
      have hre_fS : (fun ξ : E4 => (fS ξ).re) = gn n := funext fun ξ => by
        change ((gn n ξ : ℂ)).re = gn n ξ; exact Complex.ofReal_re _
      simpa [hre_fS] using h1
    -- gn n → g pointwise (direct elementary proof from continuity of g + integral_normed = 1!)
    have hgn_tend : ∀ ξ : E4, Tendsto (fun n => gn n ξ) atTop (𝓝 (g ξ)) := by
      intro ξ
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨δ, hδ, hδ_spec⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := ξ)) (ε / 2) (by linarith)
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
      refine ⟨N, fun n hn => ?_⟩
      have hrOut_lt : (bn n).rOut < δ := by
        dsimp only [bn]
        rw [div_lt_iff₀ (by positivity)]
        have h1 : 1 / δ < (n : ℝ) + 1 := lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
        have h2 := (div_lt_iff₀ hδ).mp h1
        linarith
      have hgn_diff : gn n ξ - g ξ = ∫ u : E4, (bn n).normed volume u * (g (ξ - u) - g ξ) ∂volume := by
        dsimp only [gn]; rw [MeasureTheory.convolution_def]
        have hint1 : Integrable (fun u : E4 => (bn n).normed volume u * g (ξ - u)) volume :=
          ((bn n).continuous_normed.mul (hg.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
            ((bn n).hasCompactSupport_normed (μ := volume)).mul_right
        have hint2 : Integrable (fun u : E4 => (bn n).normed volume u * g ξ) volume :=
          ((bn n).continuous_normed.integrable_of_hasCompactSupport ((bn n).hasCompactSupport_normed (μ := volume))).mul_const _
        have hsub_fn : (fun u : E4 => (bn n).normed volume u * (g (ξ - u) - g ξ)) =
            fun u => (bn n).normed volume u * g (ξ - u) - (bn n).normed volume u * g ξ := by ext u; ring
        rw [hsub_fn, integral_sub hint1 hint2, integral_mul_const, (bn n).integral_normed (μ := volume), one_mul]
        rfl
      rw [Real.dist_eq, hgn_diff]
      calc |∫ u : E4, (bn n).normed volume u * (g (ξ - u) - g ξ) ∂volume|
          ≤ ∫ u : E4, |(bn n).normed volume u * (g (ξ - u) - g ξ)| ∂volume :=
            abs_integral_le_integral_abs
        _ ≤ ∫ u : E4, (bn n).normed volume u * (ε / 2) ∂volume := by
            refine integral_mono ?_ (((bn n).continuous_normed.integrable_of_hasCompactSupport
              ((bn n).hasCompactSupport_normed (μ := volume))).mul_const _) fun u => ?_
            · exact (((bn n).continuous_normed.mul ((hg.comp (continuous_const.sub continuous_id)).sub continuous_const)).integrable_of_hasCompactSupport
                ((bn n).hasCompactSupport_normed (μ := volume)).mul_right).abs
            · rw [abs_mul, abs_of_nonneg ((bn n).nonneg_normed u)]
              by_cases hu : (bn n).normed volume u = 0
              · simp [hu]
              · have hmem : u ∈ Metric.closedBall (0 : E4) (bn n).rOut := by
                  have hts : tsupport ((bn n).normed volume) = Metric.closedBall 0 (bn n).rOut :=
                    (bn n).tsupport_normed_eq (μ := volume)
                  rw [← hts]; exact subset_tsupport _ hu
                rw [Metric.mem_closedBall, dist_zero_right] at hmem
                have hdist : dist (ξ - u) ξ < δ := by
                  rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; linarith
                have hclose : |g (ξ - u) - g ξ| ≤ ε / 2 := (Real.dist_eq _ _ ▸ hδ_spec hdist).le
                exact mul_le_mul_of_nonneg_left hclose ((bn n).nonneg_normed u)
        _ = ε / 2 := by rw [integral_mul_const, (bn n).integral_normed (μ := volume), one_mul]
        _ < ε := by linarith
    have hgn_supp : ∀ n : ℕ, ∀ ξ : E4, ξ ∉ Metric.closedBall (0 : E4) (max R 1 + 2) → gn n ξ = 0 := by
      intro n ξ hξ
      dsimp only [gn]; rw [MeasureTheory.convolution_def]
      have h0 : ∀ u : E4, (bn n).normed volume u * g (ξ - u) = 0 := fun u => by
        by_cases hu : ‖u‖ ≤ 1
        · have hgu : g (ξ - u) = 0 := by
            by_contra hne
            have hm : ξ - u ∈ Metric.closedBall (0 : E4) R := hR (subset_tsupport g hne)
            rw [Metric.mem_closedBall, dist_zero_right] at hm
            apply hξ; rw [Metric.mem_closedBall, dist_zero_right]
            have h1 : ‖ξ‖ ≤ ‖ξ - u‖ + ‖u‖ := by have := norm_add_le (ξ - u) u; simpa using this
            have := le_max_left R 1
            linarith
          simp [hgu]
        · push Not at hu
          have hbu : (bn n).normed volume u = 0 := by
            by_contra hne
            have hm : u ∈ Metric.closedBall (0 : E4) (bn n).rOut := by
              have hts : tsupport ((bn n).normed volume) = Metric.closedBall 0 (bn n).rOut :=
                (bn n).tsupport_normed_eq (μ := volume)
              rw [← hts]; exact subset_tsupport _ hne
            rw [Metric.mem_closedBall, dist_zero_right] at hm
            have hle1 : (bn n).rOut ≤ 1 := by
              dsimp only [bn]; exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
            linarith
          simp [hbu]
      simp [h0]
    obtain ⟨Cg, hCg⟩ := hcs.exists_bound_of_continuous hg
    have hgn_bd : ∀ n : ℕ, ∀ ξ : E4, ‖gn n ξ‖ ≤ (Metric.closedBall (0 : E4) (max R 1 + 2)).indicator (fun _ => max Cg 0) ξ := by
      intro n ξ
      by_cases hξ : ξ ∈ Metric.closedBall (0 : E4) (max R 1 + 2)
      · rw [Set.indicator_of_mem hξ]
        dsimp only [gn]; rw [MeasureTheory.convolution_def]
        calc ‖∫ u : E4, (bn n).normed volume u * g (ξ - u) ∂volume‖
            ≤ ∫ u : E4, ‖(bn n).normed volume u * g (ξ - u)‖ ∂volume := norm_integral_le_integral_norm _
          _ ≤ ∫ u : E4, (bn n).normed volume u * max Cg 0 ∂volume := by
              refine integral_mono ?_ (((bn n).continuous_normed.integrable_of_hasCompactSupport
                ((bn n).hasCompactSupport_normed (μ := volume))).mul_const _) fun u => ?_
              · exact (((bn n).continuous_normed.mul (hg.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
                  ((bn n).hasCompactSupport_normed (μ := volume)).mul_right).norm
              · rw [norm_mul, Real.norm_of_nonneg ((bn n).nonneg_normed u)]
                exact mul_le_mul_of_nonneg_left ((hCg (ξ - u)).trans (le_max_left _ _)) ((bn n).nonneg_normed u)
          _ = max Cg 0 := by rw [integral_mul_const, (bn n).integral_normed (μ := volume), one_mul]
      · rw [Set.indicator_of_notMem hξ, hgn_supp n ξ hξ, norm_zero]
    have htend_η : ∀ (η : Measure E4) [IsFiniteMeasureOnCompacts η],
        Tendsto (fun n => ∫ ξ, gn n ξ ∂η) atTop (𝓝 (∫ ξ, g ξ ∂η)) := by
      intro η _
      have hmeas_gn : ∀ n, AEStronglyMeasurable (gn n) η := fun n =>
        (((bn n).hasCompactSupport_normed (μ := volume)).contDiff_convolution_left (n := 0)
          (ContinuousLinearMap.mul ℝ ℝ) ((bn n).contDiff_normed (n := 0)) hg.locallyIntegrable).continuous.aestronglyMeasurable
      have hbd_int : Integrable ((Metric.closedBall (0 : E4) (max R 1 + 2)).indicator (fun _ => max Cg 0)) η :=
        (integrableOn_const (isCompact_closedBall (0 : E4) (max R 1 + 2)).measure_lt_top.ne).integrable_indicator
          Metric.isClosed_closedBall.measurableSet
      exact tendsto_integral_of_dominated_convergence
        ((Metric.closedBall (0 : E4) (max R 1 + 2)).indicator (fun _ => max Cg 0))
        hmeas_gn hbd_int
        (fun n => Eventually.of_forall (hgn_bd n))
        (Eventually.of_forall hgn_tend)
    have hlim1 := htend_η η₁
    have hlim2 := htend_η η₂
    simp_rw [hgn_eq] at hlim1
    exact tendsto_nhds_unique hlim1 hlim2
  exact Measure.ext_of_integral_eq_on_compactlySupported fun f => hCc f f.continuous f.hasCompactSupport

/-- Existence of the normalized diffraction measure `η` via finite-box periodograms and Prokhorov. -/
theorem diffraction_exists (P : Measure CountingMeasure) (hP : StationaryUnitGapLaw P) :
    ∃ η : Measure E4, IsDiffraction P η := by
  haveI : IsProbabilityMeasure P := hP.1
  -- Step 1: Uniform polynomial ball bound μ_N(B(0, R)) ≤ C * R⁴ for all N ≥ 1, R ≥ 1!
  obtain ⟨Cγ, hCγ_nn, hCγ⟩ := autocorr_ball_one_le P hP
  -- Use gaussianSchwartz (1 / R^2): for R ≥ 1, 1_{B(0, R)} ≤ e * exp(-‖ξ‖² / R²),
  -- and (𝓕 (gaussianSchwartz (1 / R²)))(x) = (π R²)² * exp(-π² R² ‖x‖²) ≤ (π R²)² * exp(-π² ‖x‖²)!
  have hint_gpi : Integrable (fun x : E4 => Real.exp (-Real.pi ^ 2 * ‖x‖ ^ 2)) (autocorr P) := by
    have hs := schwartz_integrable_autocorr P hP (gaussianSchwartz (Real.pi ^ 2) (sq_pos_of_pos Real.pi_pos))
    refine hs.re.congr (Eventually.of_forall fun x => gaussianSchwartz_re (Real.pi ^ 2) (sq_pos_of_pos Real.pi_pos) x)
  set M_pi : ℝ := ∫ x : E4, Real.exp (-Real.pi ^ 2 * ‖x‖ ^ 2) ∂(autocorr P)
  have hMpi_nn : 0 ≤ M_pi := integral_nonneg fun _ => Real.exp_nonneg _
  set C_ball : ℝ := 4 * Real.exp 1 * Real.pi ^ 2 * M_pi
  have hCball_nn : 0 ≤ C_ball := by positivity
  have hμ_ball : ∀ {N : ℕ}, 1 ≤ N → ∀ {R : ℝ}, 1 ≤ R →
      periodogramMeasure P N (Metric.ball (0 : E4) R) ≤ ENNReal.ofReal (C_ball * R ^ 4) := by
    intro N hN R hR
    have hRpos : 0 < R := lt_of_lt_of_le one_pos hR
    have ha : 0 < (R ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hRpos)
    let fR : 𝓢(E4, ℂ) := gaussianSchwartz (R ^ 2)⁻¹ ha
    obtain ⟨hfR_int, hfR_eq⟩ := periodogram_fourier_eq P hP hN fR
    have hre := congrArg Complex.re hfR_eq
    rw [integral_re_complex hfR_int, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
    have hint_rhs : Integrable (fun x : E4 => (tentWeight N x : ℂ) * (𝓕 fR) x) (autocorr P) := by
      have hsch := schwartz_integrable_autocorr P hP (𝓕 fR)
      refine hsch.norm.mono' ?_ (Eventually.of_forall fun x => ?_)
      · exact (Complex.continuous_ofReal.comp (tentWeight_continuous hN)).aestronglyMeasurable.mul
          (𝓕 fR).continuous.aestronglyMeasurable
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (tentWeight_nonneg N x)]
        exact mul_le_of_le_one_left (norm_nonneg _) (tentWeight_le_one hN x)
    rw [integral_re_complex hint_rhs] at hre
    have hint_fR_le : ∫ ξ : E4, Real.exp (-(R ^ 2)⁻¹ * ‖ξ‖ ^ 2) ∂(periodogramMeasure P N) ≤
        4 * Real.pi ^ 2 * M_pi * R ^ 4 := by
      have h1 : (fun ξ : E4 => (fR ξ).re) = fun ξ => Real.exp (-(R ^ 2)⁻¹ * ‖ξ‖ ^ 2) :=
        funext fun ξ => gaussianSchwartz_re (R ^ 2)⁻¹ ha ξ
      rw [← h1, hre]
      have hF_re : ∀ x : E4, ((tentWeight N x : ℂ) * (𝓕 fR) x).re =
          tentWeight N x * ((Real.pi * R ^ 2) ^ 2 * Real.exp (-(Real.pi ^ 2 * R ^ 2) * ‖x‖ ^ 2)) := by
        intro x
        rw [fourier_gaussianSchwartz (R ^ 2)⁻¹ ha x, Complex.mul_re]
        simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, div_inv_eq_mul]
      simp_rw [hF_re]
      have hle_int : ∫ x : E4, tentWeight N x * ((Real.pi * R ^ 2) ^ 2 * Real.exp (-(Real.pi ^ 2 * R ^ 2) * ‖x‖ ^ 2)) ∂(autocorr P) ≤
          ∫ x : E4, (Real.pi * R ^ 2) ^ 2 * Real.exp (-Real.pi ^ 2 * ‖x‖ ^ 2) ∂(autocorr P) := by
        refine integral_mono (hint_rhs.re.congr (Eventually.of_forall hF_re))
          (hint_gpi.const_mul _) fun x => ?_
        have hexp : Real.exp (-(Real.pi ^ 2 * R ^ 2) * ‖x‖ ^ 2) ≤ Real.exp (-Real.pi ^ 2 * ‖x‖ ^ 2) := by
          apply Real.exp_le_exp.mpr
          have hR2 : 1 ≤ R ^ 2 := by nlinarith
          nlinarith [mul_nonneg (sq_nonneg Real.pi) (sq_nonneg ‖x‖)]
        calc tentWeight N x * ((Real.pi * R ^ 2) ^ 2 * Real.exp (-(Real.pi ^ 2 * R ^ 2) * ‖x‖ ^ 2))
            ≤ 1 * ((Real.pi * R ^ 2) ^ 2 * Real.exp (-(Real.pi ^ 2 * R ^ 2) * ‖x‖ ^ 2)) :=
              mul_le_mul_of_nonneg_right (tentWeight_le_one hN x) (by positivity)
          _ = (Real.pi * R ^ 2) ^ 2 * Real.exp (-(Real.pi ^ 2 * R ^ 2) * ‖x‖ ^ 2) := one_mul _
          _ ≤ (Real.pi * R ^ 2) ^ 2 * Real.exp (-Real.pi ^ 2 * ‖x‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hexp (by positivity)
      rw [integral_const_mul] at hle_int
      have halg : 4 * ((Real.pi * R ^ 2) ^ 2 * M_pi) = 4 * Real.pi ^ 2 * M_pi * R ^ 4 := by ring
      linarith
    have hball_le : ENNReal.ofReal (Real.exp (-1)) * periodogramMeasure P N (Metric.ball (0 : E4) R) ≤
        ENNReal.ofReal (4 * Real.pi ^ 2 * M_pi * R ^ 4) := by
      calc ENNReal.ofReal (Real.exp (-1)) * periodogramMeasure P N (Metric.ball (0 : E4) R)
          = ∫⁻ _ in Metric.ball (0 : E4) R, ENNReal.ofReal (Real.exp (-1)) ∂(periodogramMeasure P N) :=
            (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ ξ in Metric.ball (0 : E4) R, ENNReal.ofReal (Real.exp (-(R ^ 2)⁻¹ * ‖ξ‖ ^ 2)) ∂(periodogramMeasure P N) := by
            refine setLIntegral_mono' Metric.isOpen_ball.measurableSet fun ξ hξ => ENNReal.ofReal_le_ofReal ?_
            apply Real.exp_le_exp.mpr
            rw [Metric.mem_ball, dist_zero_right] at hξ
            have h1 : ‖ξ‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hξ.le 2
            have h2 : (R ^ 2)⁻¹ * ‖ξ‖ ^ 2 ≤ 1 := by
              rw [← div_eq_inv_mul, div_le_one (sq_pos_of_pos hRpos)]; exact h1
            linarith
        _ ≤ ∫⁻ ξ : E4, ENNReal.ofReal (Real.exp (-(R ^ 2)⁻¹ * ‖ξ‖ ^ 2)) ∂(periodogramMeasure P N) :=
            lintegral_mono' Measure.restrict_le_self le_rfl
        _ = ENNReal.ofReal (∫ ξ : E4, Real.exp (-(R ^ 2)⁻¹ * ‖ξ‖ ^ 2) ∂(periodogramMeasure P N)) := by
            have hintR : Integrable (fun ξ : E4 => Real.exp (-(R ^ 2)⁻¹ * ‖ξ‖ ^ 2)) (periodogramMeasure P N) :=
              hfR_int.re.congr (Eventually.of_forall fun ξ => gaussianSchwartz_re (R ^ 2)⁻¹ ha ξ)
            exact (ofReal_integral_eq_lintegral_ofReal hintR (Eventually.of_forall fun _ => Real.exp_nonneg _)).symm
        _ ≤ ENNReal.ofReal (4 * Real.pi ^ 2 * M_pi * R ^ 4) := ENNReal.ofReal_le_ofReal hint_fR_le
    have hmul := mul_le_mul_right hball_le (ENNReal.ofReal (Real.exp 1))
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (Real.exp_nonneg _)] at hmul
    refine hmul.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    dsimp only [C_ball]; ring
  -- Step 2: Uniform dyadic-shell bound on ∫⁻ (1 + ‖ξ‖²)^(-3) dμ_N ≤ C_3 and ∫⁻ (1 + ‖ξ‖²)^(-4) dμ_N ∈ [c_Z, C_3]!
  let w4 : E4 → ℝ := fun ξ => ((1 + ‖ξ‖ ^ 2) ^ 4)⁻¹
  let w3 : E4 → ℝ := fun ξ => ((1 + ‖ξ‖ ^ 2) ^ 3)⁻¹
  have hw4_cont : Continuous w4 :=
    Continuous.inv₀ ((continuous_const.add (continuous_norm.pow 2)).pow 4) fun _ => by positivity
  have hw3_cont : Continuous w3 :=
    Continuous.inv₀ ((continuous_const.add (continuous_norm.pow 2)).pow 3) fun _ => by positivity
  have hw4_pos : ∀ ξ : E4, 0 < w4 ξ := fun _ => by dsimp [w4]; positivity
  have hw3_pos : ∀ ξ : E4, 0 < w3 ξ := fun _ => by dsimp [w3]; positivity
  set C3 : ℝ := 32 * C_ball
  have hC3_nn : 0 ≤ C3 := by positivity
  have hμ_w3 : ∀ {N : ℕ}, 1 ≤ N →
      ∫⁻ ξ : E4, ENNReal.ofReal (w3 ξ) ∂(periodogramMeasure P N) ≤ ENNReal.ofReal C3 := by
    intro N hN
    -- Split E4 = ball 0 1 ∪ ⋃_{k : ℕ} (ball 0 (2^(k+1)) \ ball 0 (2^k))!
    have hunion : (Set.univ : Set E4) =
        Metric.ball (0 : E4) 1 ∪ ⋃ k : ℕ, (Metric.ball (0 : E4) ((2 : ℝ) ^ (k + 1)) \ Metric.ball (0 : E4) ((2 : ℝ) ^ k)) := by
      ext ξ; simp only [Set.mem_univ, Set.mem_union, Set.mem_iUnion, Set.mem_diff, Metric.mem_ball,
        dist_zero_right, true_iff]
      by_cases h1 : ‖ξ‖ < 1
      · exact Or.inl h1
      · push Not at h1
        right
        have hex : ∃ k : ℕ, ‖ξ‖ < (2 : ℝ) ^ (k + 1) := by
          obtain ⟨k, hk⟩ := exists_nat_gt ‖ξ‖
          refine ⟨k, lt_of_lt_of_le hk ?_⟩
          have : k ≤ 2 ^ (k + 1) := (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ k))
          exact_mod_cast this
        let k := Nat.find hex
        refine ⟨k, Nat.find_spec hex, not_lt.mpr ?_⟩
        rcases hk_def : Nat.find hex with _ | k'
        · simpa [k, hk_def] using h1
        · have hmin := not_lt.mp (Nat.find_min hex (by rw [hk_def]; exact Nat.lt_succ_self k'))
          simpa [k, hk_def] using hmin
    rw [← setLIntegral_univ, hunion]
    refine (lintegral_union_le _ _ _).trans ?_
    have hterm0 : ∫⁻ ξ in Metric.ball (0 : E4) 1, ENNReal.ofReal (w3 ξ) ∂(periodogramMeasure P N) ≤
        ENNReal.ofReal C_ball := by
      calc ∫⁻ ξ in Metric.ball (0 : E4) 1, ENNReal.ofReal (w3 ξ) ∂(periodogramMeasure P N)
          ≤ ∫⁻ _ in Metric.ball (0 : E4) 1, (1 : ℝ≥0∞) ∂(periodogramMeasure P N) :=
            setLIntegral_mono' Metric.isOpen_ball.measurableSet fun ξ _ =>
              ENNReal.ofReal_le_one.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [sq_nonneg ‖ξ‖])))
        _ = periodogramMeasure P N (Metric.ball (0 : E4) 1) := by rw [setLIntegral_const, one_mul]
        _ ≤ ENNReal.ofReal (C_ball * 1 ^ 4) := hμ_ball hN le_rfl
        _ = ENNReal.ofReal C_ball := by simp
    have htermk : ∀ k : ℕ,
        ∫⁻ ξ in Metric.ball (0 : E4) ((2 : ℝ) ^ (k + 1)) \ Metric.ball (0 : E4) ((2 : ℝ) ^ k),
          ENNReal.ofReal (w3 ξ) ∂(periodogramMeasure P N) ≤
        ENNReal.ofReal (16 * C_ball * (1 / 4 : ℝ) ^ k) := fun k => by
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have h2k_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
      calc ∫⁻ ξ in Metric.ball (0 : E4) ((2 : ℝ) ^ (k + 1)) \ Metric.ball (0 : E4) ((2 : ℝ) ^ k),
              ENNReal.ofReal (w3 ξ) ∂(periodogramMeasure P N)
          ≤ ∫⁻ _ in Metric.ball (0 : E4) ((2 : ℝ) ^ (k + 1)) \ Metric.ball (0 : E4) ((2 : ℝ) ^ k),
              ENNReal.ofReal (((2 : ℝ) ^ k) ^ 6)⁻¹ ∂(periodogramMeasure P N) := by
            refine setLIntegral_mono' (Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet)
              fun ξ hξ => ENNReal.ofReal_le_ofReal ?_
            have hge : (2 : ℝ) ^ k ≤ ‖ξ‖ := not_lt.mp (by simpa [Metric.mem_ball, dist_zero_right] using hξ.2)
            refine inv_anti₀ (by positivity) ?_
            calc ((2 : ℝ) ^ k) ^ 6 = (((2 : ℝ) ^ k) ^ 2) ^ 3 := by ring
              _ ≤ (1 + ‖ξ‖ ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity)
                  (by have := pow_le_pow_left₀ h2k_pos.le hge 2; linarith) 3
        _ = ENNReal.ofReal (((2 : ℝ) ^ k) ^ 6)⁻¹ *
              periodogramMeasure P N (Metric.ball (0 : E4) ((2 : ℝ) ^ (k + 1)) \ Metric.ball (0 : E4) ((2 : ℝ) ^ k)) :=
            setLIntegral_const _ _
        _ ≤ ENNReal.ofReal (((2 : ℝ) ^ k) ^ 6)⁻¹ *
              periodogramMeasure P N (Metric.ball (0 : E4) ((2 : ℝ) ^ (k + 1))) :=
            mul_le_mul_right (measure_mono Set.diff_subset) _
        _ ≤ ENNReal.ofReal (((2 : ℝ) ^ k) ^ 6)⁻¹ * ENNReal.ofReal (C_ball * ((2 : ℝ) ^ (k + 1)) ^ 4) :=
            mul_le_mul_right (hμ_ball hN h2k_ge1) _
        _ = ENNReal.ofReal (16 * C_ball * (1 / 4 : ℝ) ^ k) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have h4k : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
            have h2k1 : ((2 : ℝ) ^ (k + 1)) ^ 4 = 16 * ((2 : ℝ) ^ k) ^ 4 := by
              rw [pow_succ (2 : ℝ) k, mul_pow]; ring
            rw [h2k1, one_div, inv_pow, h4k]
            field_simp [h2k_pos.ne']
    have hsum_k : ∫⁻ ξ in ⋃ k : ℕ, (Metric.ball (0 : E4) ((2 : ℝ) ^ (k + 1)) \ Metric.ball (0 : E4) ((2 : ℝ) ^ k)),
          ENNReal.ofReal (w3 ξ) ∂(periodogramMeasure P N) ≤ ENNReal.ofReal (31 * C_ball) := by
      refine (lintegral_iUnion_le _ _).trans ((ENNReal.tsum_le_tsum htermk).trans ?_)
      have hgeom : Summable (fun k : ℕ => 16 * C_ball * (1 / 4 : ℝ) ^ k) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hgeom, tsum_mul_left,
        tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      linarith
    calc _ ≤ ENNReal.ofReal C_ball + ENNReal.ofReal (31 * C_ball) := add_le_add hterm0 hsum_k
      _ = ENNReal.ofReal C3 := by rw [← ENNReal.ofReal_add hCball_nn (by positivity)]; congr 1; dsimp [C3]; ring
  -- Step 3: Lower bound Z_N = ∫ w4 dμ_N ≥ c_Z > 0 for all sufficiently large N!
  -- Evaluate μ_N on stdBump self-convolution bumpConvSchwartz stdBump:
  -- ∫ bumpConv stdBump dμ_N = 4 * ∫ tentWeight N * (𝓕 bumpConv stdBump) dγ → 4 * ∫ (𝓕 bumpConv stdBump) dγ = bumpConv stdBump 0 > 0!
  --Wait: EVEN SIMPLER! Since 0 ≤ bumpConv stdBump ξ ≤ bumpConv stdBump 0 and tsupport ⊆ ball 0 1,
  -- on ball 0 1 we have w4 ξ ≥ (1 + 1)^(-4) = 1/16, AND 4 * ∫ (𝓕 bumpConv stdBump) dγ ≥ 4 * (bumpCosFourier stdBump 0)^2 * γ{0} ≥ 2 * (∫ stdBump)^2 > 0!!
  -- Even faster: just use gaussianSchwartz 1!
  -- ∫ exp(-‖ξ‖²) dμ_N = 4 * ∫ tentWeight N * π² exp(-π² ‖x‖²) dγ ≥ 4 * tentWeight N 0 * π² * γ{0} ≥ 2 * π² FOR ALL N ≥ 1!!
  -- AND exp(-‖ξ‖²) ≤ 24 * (1 + ‖ξ‖²)^(-4) (since (1 + t)^4 ≤ 24 * e^t? Wait: e^t ≥ t^4 / 24, so (1+t)^4 ≤ 8(1 + t^4) ≤ 8*24*e^t = 192 * e^t!)!
  -- OH!! NO N₀ NEEDED — WORKS FOR EVERY N ≥ 1 WITH ONE LINE OF ALGEBRA!!
  have hZ_lb : ∀ {N : ℕ}, 1 ≤ N →
      ENNReal.ofReal (Real.pi ^ 2 / 96) ≤ ∫⁻ ξ : E4, ENNReal.ofReal (w4 ξ) ∂(periodogramMeasure P N) := by
    intro N hN
    obtain ⟨hg1_int, hg1_eq⟩ := periodogram_fourier_eq P hP hN (gaussianSchwartz 1 one_pos)
    have hre := congrArg Complex.re hg1_eq
    rw [integral_re_complex hg1_int, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
    have hint_rhs : Integrable (fun x : E4 => (tentWeight N x : ℂ) * (𝓕 (gaussianSchwartz 1 one_pos)) x) (autocorr P) := by
      have hsch := schwartz_integrable_autocorr P hP (𝓕 (gaussianSchwartz 1 one_pos))
      refine hsch.norm.mono' ((Complex.continuous_ofReal.comp (tentWeight_continuous hN)).aestronglyMeasurable.mul
        (𝓕 (gaussianSchwartz 1 one_pos)).continuous.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (tentWeight_nonneg N x)]
      exact mul_le_of_le_one_left (norm_nonneg _) (tentWeight_le_one hN x)
    rw [integral_re_complex hint_rhs] at hre
    have htw0 : tentWeight N 0 = 1 := by
      rw [tentWeight_formula hN]; simp
    have hterm0_lb : Real.pi ^ 2 / 2 ≤
        ∫ x : E4, ((tentWeight N x : ℂ) * (𝓕 (gaussianSchwartz 1 one_pos)) x).re ∂(autocorr P) := by
      have hfn : ∀ x : E4, ((tentWeight N x : ℂ) * (𝓕 (gaussianSchwartz 1 one_pos)) x).re =
          tentWeight N x * (Real.pi ^ 2 * Real.exp (-Real.pi ^ 2 * ‖x‖ ^ 2)) := fun x => by
        rw [fourier_gaussianSchwartz 1 one_pos x, Complex.mul_re]
        simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, div_one]
      have hnn : ∀ x : E4, 0 ≤ ((tentWeight N x : ℂ) * (𝓕 (gaussianSchwartz 1 one_pos)) x).re := fun x => by
        rw [hfn x]; exact mul_nonneg (tentWeight_nonneg N x) (by positivity)
      have hset : ∫ x in ({0} : Set E4), ((tentWeight N x : ℂ) * (𝓕 (gaussianSchwartz 1 one_pos)) x).re ∂(autocorr P) ≤
          ∫ x : E4, ((tentWeight N x : ℂ) * (𝓕 (gaussianSchwartz 1 one_pos)) x).re ∂(autocorr P) :=
        setIntegral_le_integral hint_rhs.re (Eventually.of_forall hnn)
      have hsing : ∫ x in ({0} : Set E4), ((tentWeight N x : ℂ) * (𝓕 (gaussianSchwartz 1 one_pos)) x).re ∂(autocorr P) =
          (autocorr P {0}).toReal * Real.pi ^ 2 := by
        have hdir_m : StronglyMeasurable (fun x : E4 => ((tentWeight N x : ℂ) * (𝓕 (gaussianSchwartz 1 one_pos)) x).re) :=
          (Complex.continuous_re.comp ((Complex.continuous_ofReal.comp (tentWeight_continuous hN)).mul
            (𝓕 (gaussianSchwartz 1 one_pos)).continuous)).stronglyMeasurable
        rw [Measure.restrict_singleton, integral_smul_measure, integral_dirac' _ 0 hdir_m,
          smul_eq_mul, hfn 0, htw0, norm_zero, zero_pow two_ne_zero, mul_zero, Real.exp_zero, mul_one, one_mul]
      rw [hsing] at hset
      have hγ0_real : (1 / 2 : ℝ) ≤ (autocorr P {0}).toReal := by
        have hfin : autocorr P {0} ≠ ⊤ :=
          (lt_of_le_of_lt (measure_mono (Set.singleton_subset_iff.mpr (Metric.mem_ball_self one_pos)))
            (autocorr_ball_lt_top P hP 1)).ne
        have h1 := ENNReal.toReal_mono hfin (autocorr_zero_ge_half P hP)
        simpa [ENNReal.toReal_div] using h1
      nlinarith [sq_pos_of_pos Real.pi_pos]
    have hg1_lb : 2 * Real.pi ^ 2 ≤ ∫ ξ : E4, Real.exp (-‖ξ‖ ^ 2) ∂(periodogramMeasure P N) := by
      have h1 : (fun ξ : E4 => ((gaussianSchwartz 1 one_pos) ξ).re) = fun ξ => Real.exp (-‖ξ‖ ^ 2) :=
        funext fun ξ => by simpa using gaussianSchwartz_re 1 one_pos ξ
      rw [← h1, hre]; linarith
    -- Pointwise inequality: exp(-t) ≤ 192 * (1 + t)^(-4) for all t ≥ 0!
    have hexp_le_w4 : ∀ ξ : E4, Real.exp (-‖ξ‖ ^ 2) ≤ 192 * w4 ξ := fun ξ => by
      dsimp only [w4]
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), Real.exp_neg, ← div_eq_inv_mul,
        div_le_iff₀ (Real.exp_pos _)]
      have ht := sq_nonneg ‖ξ‖
      have htaylor := Real.sum_le_exp_of_nonneg ht 5
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at htaylor
      norm_num [Nat.factorial] at htaylor
      nlinarith
    have hlin_lb : ENNReal.ofReal (2 * Real.pi ^ 2) ≤
        ENNReal.ofReal 192 * ∫⁻ ξ : E4, ENNReal.ofReal (w4 ξ) ∂(periodogramMeasure P N) := by
      have hw4_m : Measurable fun ξ : E4 => ENNReal.ofReal (w4 ξ) := ENNReal.measurable_ofReal.comp hw4_cont.measurable
      rw [← lintegral_const_mul _ hw4_m]
      calc ENNReal.ofReal (2 * Real.pi ^ 2)
          ≤ ENNReal.ofReal (∫ ξ : E4, Real.exp (-‖ξ‖ ^ 2) ∂(periodogramMeasure P N)) :=
            ENNReal.ofReal_le_ofReal hg1_lb
        _ = ∫⁻ ξ : E4, ENNReal.ofReal (Real.exp (-‖ξ‖ ^ 2)) ∂(periodogramMeasure P N) := by
            have hintR : Integrable (fun ξ : E4 => Real.exp (-‖ξ‖ ^ 2)) (periodogramMeasure P N) :=
              hg1_int.re.congr (Eventually.of_forall fun ξ => by simpa using gaussianSchwartz_re 1 one_pos ξ)
            exact ofReal_integral_eq_lintegral_ofReal hintR (Eventually.of_forall fun _ => Real.exp_nonneg _)
        _ ≤ ∫⁻ ξ : E4, ENNReal.ofReal 192 * ENNReal.ofReal (w4 ξ) ∂(periodogramMeasure P N) := by
            refine lintegral_mono fun ξ => ?_
            rw [← ENNReal.ofReal_mul (by norm_num)]
            exact ENNReal.ofReal_le_ofReal (hexp_le_w4 ξ)
    have hmul := mul_le_mul_right hlin_lb (ENNReal.ofReal (192 : ℝ)⁻¹)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (192 : ℝ)⁻¹),
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (192 : ℝ)⁻¹),
      inv_mul_cancel₀ (by norm_num : (192 : ℝ) ≠ 0), ENNReal.ofReal_one, one_mul] at hmul
    refine (ENNReal.ofReal_le_ofReal (le_of_eq ?_)).trans hmul
    ring
  -- Step 4: Weighted probability measures π_N on E4 and Prokhorov compactness!
  let Z_of : ℕ → ℝ≥0∞ := fun N => ∫⁻ ξ : E4, ENNReal.ofReal (w4 ξ) ∂(periodogramMeasure P (N + 1))
  have hZ_bounds : ∀ N : ℕ, ENNReal.ofReal (Real.pi ^ 2 / 96) ≤ Z_of N ∧ Z_of N ≤ ENNReal.ofReal C3 := fun N => by
    refine ⟨hZ_lb (Nat.succ_pos N), ?_⟩
    calc Z_of N ≤ ∫⁻ ξ : E4, ENNReal.ofReal (w3 ξ) ∂(periodogramMeasure P (N + 1)) := by
            refine lintegral_mono fun ξ => ENNReal.ofReal_le_ofReal ?_
            dsimp only [w4, w3]
            exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith [sq_nonneg ‖ξ‖]) (by omega))
      _ ≤ ENNReal.ofReal C3 := hμ_w3 (Nat.succ_pos N)
  have hZ_ne0 : ∀ N : ℕ, Z_of N ≠ 0 := fun N =>
    (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) (hZ_bounds N).1).ne'
  have hZ_neTop : ∀ N : ℕ, Z_of N ≠ ⊤ := fun N =>
    (lt_of_le_of_lt (hZ_bounds N).2 ENNReal.ofReal_lt_top).ne
  let π_seq : ℕ → ProbabilityMeasure E4 := fun N =>
    ⟨(Z_of N)⁻¹ • (periodogramMeasure P (N + 1)).withDensity (fun ξ => ENNReal.ofReal (w4 ξ)), ⟨by
      rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      exact ENNReal.inv_mul_cancel (hZ_ne0 N) (hZ_neTop N)⟩⟩
  -- Tightness of {π_seq N | N : ℕ}: Markov on (1 + ‖ξ‖²) using w3 = (1 + ‖ξ‖²) * w4!
  have htight : IsTightMeasureSet {((μ : ProbabilityMeasure E4) : Measure E4) | μ ∈ Set.range π_seq} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    by_cases hεtop : ε = ⊤
    · subst hεtop; exact ⟨∅, isCompact_empty, fun _ _ => le_top⟩
    have hεR : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
    let R : ℝ := Real.sqrt (C3 * 96 / (Real.pi ^ 2 * ε.toReal) + 1)
    refine ⟨Metric.closedBall (0 : E4) R, isCompact_closedBall 0 R, ?_⟩
    rintro _ ⟨_, ⟨N, rfl⟩, rfl⟩
    change ((Z_of N)⁻¹ • (periodogramMeasure P (N + 1)).withDensity (fun ξ => ENNReal.ofReal (w4 ξ)))
      (Metric.closedBall (0 : E4) R)ᶜ ≤ ε
    rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ Metric.isClosed_closedBall.measurableSet.compl]
    have hle_w3 : ∫⁻ ξ in (Metric.closedBall (0 : E4) R)ᶜ, ENNReal.ofReal (w4 ξ) ∂(periodogramMeasure P (N + 1)) ≤
        ENNReal.ofReal ((1 + R ^ 2)⁻¹) * ∫⁻ ξ : E4, ENNReal.ofReal (w3 ξ) ∂(periodogramMeasure P (N + 1)) := by
      have hw3_m : Measurable fun ξ : E4 => ENNReal.ofReal (w3 ξ) := ENNReal.measurable_ofReal.comp hw3_cont.measurable
      rw [← lintegral_const_mul _ hw3_m]
      calc ∫⁻ ξ in (Metric.closedBall (0 : E4) R)ᶜ, ENNReal.ofReal (w4 ξ) ∂(periodogramMeasure P (N + 1))
          ≤ ∫⁻ ξ in (Metric.closedBall (0 : E4) R)ᶜ,
              ENNReal.ofReal ((1 + R ^ 2)⁻¹) * ENNReal.ofReal (w3 ξ) ∂(periodogramMeasure P (N + 1)) := by
            refine setLIntegral_mono' Metric.isClosed_closedBall.measurableSet.compl fun ξ hξ => ?_
            rw [← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hRlt : R < ‖ξ‖ := not_le.mp (by simpa [Metric.mem_closedBall, dist_zero_right] using hξ)
            have hR2 : R ^ 2 ≤ ‖ξ‖ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hRlt.le 2
            dsimp only [w4, w3]
            rw [← mul_inv]
            refine inv_anti₀ (by positivity) ?_
            have hpow : (1 + ‖ξ‖ ^ 2) ^ 4 = (1 + ‖ξ‖ ^ 2) * (1 + ‖ξ‖ ^ 2) ^ 3 := by ring
            rw [hpow]
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
    have hinv_Z : (Z_of N)⁻¹ ≤ ENNReal.ofReal (96 / Real.pi ^ 2) := by
      calc (Z_of N)⁻¹ ≤ (ENNReal.ofReal (Real.pi ^ 2 / 96))⁻¹ := ENNReal.inv_le_inv.mpr (hZ_bounds N).1
        _ = ENNReal.ofReal (96 / Real.pi ^ 2) := by
            rw [← ENNReal.ofReal_inv_of_pos (by positivity), inv_div]
    calc (Z_of N)⁻¹ * ∫⁻ ξ in (Metric.closedBall (0 : E4) R)ᶜ, ENNReal.ofReal (w4 ξ) ∂(periodogramMeasure P (N + 1))
        ≤ ENNReal.ofReal (96 / Real.pi ^ 2) * (ENNReal.ofReal ((1 + R ^ 2)⁻¹) * ENNReal.ofReal C3) :=
          mul_le_mul' hinv_Z (hle_w3.trans (mul_le_mul_right (hμ_w3 (Nat.succ_pos N)) _))
      _ = ENNReal.ofReal (96 / Real.pi ^ 2 * ((1 + R ^ 2)⁻¹ * C3)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal ε.toReal := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hRsq : R ^ 2 = C3 * 96 / (Real.pi ^ 2 * ε.toReal) + 1 := Real.sq_sqrt (by positivity)
          have hden_pos : 0 < 1 + R ^ 2 := by positivity
          have h1 : 96 / Real.pi ^ 2 * ((1 + R ^ 2)⁻¹ * C3) = (C3 * 96 / Real.pi ^ 2) / (1 + R ^ 2) := by ring
          rw [h1, div_le_iff₀ hden_pos, hRsq]
          have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
          have h2 : C3 * 96 / Real.pi ^ 2 = ε.toReal * (C3 * 96 / (Real.pi ^ 2 * ε.toReal)) := by
            field_simp [hpi2.ne', hεR.ne']
          nlinarith
      _ = ε := ENNReal.ofReal_toReal hεtop
  -- Extract a cluster point (ν_lim, Z) of (π_seq N, (Z_of N).toReal) in the compact product!
  have hcomp_π : IsCompact (closure (Set.range π_seq)) :=
    isCompact_closure_of_isTightMeasureSet htight
  have hcomp_Z : IsCompact (Set.Icc (Real.pi ^ 2 / 96) C3) := isCompact_Icc
  let pairSeq : ℕ → ProbabilityMeasure E4 × ℝ := fun N => (π_seq N, (Z_of N).toReal)
  have hpair_mem : ∀ N : ℕ, pairSeq N ∈ closure (Set.range π_seq) ×ˢ Set.Icc (Real.pi ^ 2 / 96) C3 := fun N => by
    refine ⟨subset_closure ⟨N, rfl⟩, ?_, ?_⟩
    · have h1 := ENNReal.toReal_mono (hZ_neTop N) (hZ_bounds N).1
      rwa [ENNReal.toReal_ofReal (by positivity)] at h1
    · have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hZ_bounds N).2
      rwa [ENNReal.toReal_ofReal hC3_nn] at h2
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have hl0_top : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  obtain ⟨⟨ν_lim, Z⟩, hmem_cl, hl_tend⟩ := (hcomp_π.prod hcomp_Z).ultrafilter_le_nhds
    (𝒰.map pairSeq) (by
      rw [Ultrafilter.coe_map, Filter.map_le_iff_le_comap, Filter.comap_principal, Filter.le_principal_iff]
      exact Filter.univ_mem' hpair_mem)
  have hZ_pos : 0 < Z := lt_of_lt_of_le (by positivity) hmem_cl.2.1
  let l0 : Filter ℕ := (𝒰 : Filter ℕ)
  have hl0_π : Tendsto π_seq l0 (𝓝 ν_lim) :=
    continuous_fst.continuousAt.tendsto.comp hl_tend
  have hl0_Z : Tendsto (fun N => (Z_of N).toReal) l0 (𝓝 Z) :=
    continuous_snd.continuousAt.tendsto.comp hl_tend
  -- Define η := ENNReal.ofReal Z • ν_lim.toMeasure.withDensity (fun ξ => ENNReal.ofReal ((1 + ‖ξ‖²) ^ 4))!
  let η : Measure E4 :=
    ENNReal.ofReal Z • (ν_lim : Measure E4).withDensity (fun ξ => ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ 4))
  refine ⟨η, fun f => ?_⟩
  have hinv_w4_meas : Measurable (fun ξ : E4 => ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ 4)) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  -- For any Schwartz f, g(ξ) = (1 + ‖ξ‖²)⁴ * f(ξ) is a BoundedContinuousFunction!
  have hg_bdd : ∃ C : ℝ, ∀ ξ : E4, ‖((1 + ‖ξ‖ ^ 2) ^ 4 : ℂ) * f ξ‖ ≤ C := by
    obtain ⟨C0, hC0⟩ := f.decay' 0 0
    obtain ⟨C8, hC8⟩ := f.decay' 8 0
    refine ⟨16 * (max C0 0 + max C8 0), fun ξ => ?_⟩
    have h0 : ‖f ξ‖ ≤ max C0 0 := by
      have := hC0 ξ; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
      exact this.trans (le_max_left _ _)
    have h8 : ‖ξ‖ ^ 8 * ‖f ξ‖ ≤ max C8 0 := by
      have := hC8 ξ; simp only [norm_iteratedFDeriv_zero] at this
      exact this.trans (le_max_left _ _)
    have hpow : (1 + ‖ξ‖ ^ 2) ^ 4 ≤ 16 * (1 + ‖ξ‖ ^ 8) := by
      have hmax : 1 + ‖ξ‖ ^ 2 ≤ 2 * max 1 (‖ξ‖ ^ 2) := by
        have := le_max_left (1 : ℝ) (‖ξ‖ ^ 2); have := le_max_right (1 : ℝ) (‖ξ‖ ^ 2); linarith
      calc (1 + ‖ξ‖ ^ 2) ^ 4 ≤ (2 * max 1 (‖ξ‖ ^ 2)) ^ 4 := pow_le_pow_left₀ (by positivity) hmax 4
        _ = 16 * (max 1 (‖ξ‖ ^ 2)) ^ 4 := by rw [mul_pow]; norm_num
        _ ≤ 16 * (1 + ‖ξ‖ ^ 8) := by
            gcongr; rcases le_total 1 (‖ξ‖ ^ 2) with h | h
            · rw [max_eq_right h]; have : (‖ξ‖ ^ 2) ^ 4 = ‖ξ‖ ^ 8 := by ring
              linarith
            · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (norm_nonneg ξ) 8]
    rw [norm_mul, norm_pow, show ‖(1 + (‖ξ‖ : ℂ) ^ 2)‖ = 1 + ‖ξ‖ ^ 2 from by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]]
    calc (1 + ‖ξ‖ ^ 2) ^ 4 * ‖f ξ‖
        ≤ 16 * (1 + ‖ξ‖ ^ 8) * ‖f ξ‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ = 16 * (‖f ξ‖ + ‖ξ‖ ^ 8 * ‖f ξ‖) := by ring
      _ ≤ 16 * (max C0 0 + max C8 0) := by gcongr
  obtain ⟨Cg, hCg⟩ := hg_bdd
  let gRe' : BoundedContinuousFunction E4 ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun ξ => ((1 + ‖ξ‖ ^ 2) ^ 4 : ℝ) * (f ξ).re) (by fun_prop) (max Cg 0) fun ξ => by
        rw [Real.norm_eq_abs]
        have h1 : |((1 + ‖ξ‖ ^ 2) ^ 4 : ℝ) * (f ξ).re| = |((((1 + ‖ξ‖ ^ 2) ^ 4 : ℂ) * f ξ).re)| := by
          congr 1
          rw [show ((1 + ‖ξ‖ ^ 2) ^ 4 : ℂ) = (((1 + ‖ξ‖ ^ 2) ^ 4 : ℝ) : ℂ) by push_cast; rfl,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [h1]; exact (Complex.abs_re_le_norm _).trans ((hCg ξ).trans (le_max_left _ _))
  let gIm' : BoundedContinuousFunction E4 ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun ξ => ((1 + ‖ξ‖ ^ 2) ^ 4 : ℝ) * (f ξ).im) (by fun_prop) (max Cg 0) fun ξ => by
        rw [Real.norm_eq_abs]
        have h1 : |((1 + ‖ξ‖ ^ 2) ^ 4 : ℝ) * (f ξ).im| = |((((1 + ‖ξ‖ ^ 2) ^ 4 : ℂ) * f ξ).im)| := by
          congr 1
          rw [show ((1 + ‖ξ‖ ^ 2) ^ 4 : ℂ) = (((1 + ‖ξ‖ ^ 2) ^ 4 : ℝ) : ℂ) by push_cast; rfl,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        rw [h1]; exact (Complex.abs_im_le_norm _).trans ((hCg ξ).trans (le_max_left _ _))
  -- Integrability of f against η and 𝓕 f against autocorr P
  have hf_int_η : Integrable (fun ξ : E4 => f ξ) η := by
    dsimp only [η]
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    change Integrable (f : E4 → ℂ) ((ν_lim : Measure E4).withDensity fun ξ => ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ 4))
    rw [integrable_withDensity_iff_integrable_smul' hinv_w4_meas (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine (integrable_const (max Cg 0)).mono'
      ((hinv_w4_meas.ennreal_toReal.smul f.continuous.measurable).aestronglyMeasurable)
      (Eventually.of_forall fun ξ => ?_)
    rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
    push_cast
    exact (hCg ξ).trans (le_max_left _ _)
  have hFf_int_γ : Integrable (fun x : E4 => (𝓕 f) x) (autocorr P) :=
    schwartz_integrable_autocorr P hP (𝓕 f)
  refine ⟨hf_int_η, hFf_int_γ, ?_⟩
  -- Limit of ∫ f ∂μ_{N+1} along l0: equals BOTH ∫ f ∂η AND 4 * ∫ (𝓕 f) ∂γ!
  have hw4_m : Measurable (fun ξ : E4 => ENNReal.ofReal (w4 ξ)) :=
    ENNReal.measurable_ofReal.comp hw4_cont.measurable
  have hμ_eq_π : ∀ N : ℕ, ∫ ξ : E4, f ξ ∂(periodogramMeasure P (N + 1)) =
      (((Z_of N).toReal : ℝ) : ℂ) *
        (((∫ ξ : E4, gRe' ξ ∂(π_seq N) : ℝ) : ℂ) + ((∫ ξ : E4, gIm' ξ ∂(π_seq N) : ℝ) : ℂ) * Complex.I) := by
    intro N
    have hπ_meas : (π_seq N : Measure E4) =
        (Z_of N)⁻¹ • (periodogramMeasure P (N + 1)).withDensity (fun ξ => ENNReal.ofReal (w4 ξ)) := rfl
    have hRe_eq : (Z_of N).toReal * ∫ ξ : E4, gRe' ξ ∂(π_seq N) =
        ∫ ξ : E4, (f ξ).re ∂(periodogramMeasure P (N + 1)) := by
      rw [hπ_meas, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ (ENNReal.toReal_pos (hZ_ne0 N) (hZ_neTop N)).ne', one_mul,
        integral_withDensity_eq_integral_toReal_smul hw4_m (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hw4_pos ξ).le, smul_eq_mul]
      change w4 ξ * (((1 + ‖ξ‖ ^ 2) ^ 4 : ℝ) * (f ξ).re) = (f ξ).re
      dsimp only [w4]; rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    have hIm_eq : (Z_of N).toReal * ∫ ξ : E4, gIm' ξ ∂(π_seq N) =
        ∫ ξ : E4, (f ξ).im ∂(periodogramMeasure P (N + 1)) := by
      rw [hπ_meas, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ (ENNReal.toReal_pos (hZ_ne0 N) (hZ_neTop N)).ne', one_mul,
        integral_withDensity_eq_integral_toReal_smul hw4_m (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hw4_pos ξ).le, smul_eq_mul]
      change w4 ξ * (((1 + ‖ξ‖ ^ 2) ^ 4 : ℝ) * (f ξ).im) = (f ξ).im
      dsimp only [w4]; rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    have hsplit_f := (periodogram_fourier_eq P hP (Nat.succ_pos N) f).1
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_mul]
      rw [hRe_eq, ← integral_re_complex hsplit_f]
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, zero_mul, add_zero]
      rw [hIm_eq, ← integral_im_complex hsplit_f]
  have hη_eq_π : ∫ ξ : E4, f ξ ∂η =
      (Z : ℂ) * (((∫ ξ : E4, gRe' ξ ∂ν_lim : ℝ) : ℂ) + ((∫ ξ : E4, gIm' ξ ∂ν_lim : ℝ) : ℂ) * Complex.I) := by
    have hRe_eq : Z * ∫ ξ : E4, gRe' ξ ∂ν_lim = ∫ ξ : E4, (f ξ).re ∂η := by
      dsimp only [η]
      rw [integral_smul_measure, ENNReal.toReal_ofReal hZ_pos.le, smul_eq_mul,
        integral_withDensity_eq_integral_toReal_smul hinv_w4_meas
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      congr 1; refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only; rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]; rfl
    have hIm_eq : Z * ∫ ξ : E4, gIm' ξ ∂ν_lim = ∫ ξ : E4, (f ξ).im ∂η := by
      dsimp only [η]
      rw [integral_smul_measure, ENNReal.toReal_ofReal hZ_pos.le, smul_eq_mul,
        integral_withDensity_eq_integral_toReal_smul hinv_w4_meas
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      congr 1; refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only; rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]; rfl
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_mul]
      rw [hRe_eq, ← integral_re_complex hf_int_η]
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, zero_mul, add_zero]
      rw [hIm_eq, ← integral_im_complex hf_int_η]
  -- Tendsto 1 (via Prokhorov weak convergence along l0): ∫ f dμ_{N+1} → ∫ f dη!
  have htend1 : Tendsto (fun N : ℕ => ∫ ξ : E4, f ξ ∂(periodogramMeasure P (N + 1))) l0 (𝓝 (∫ ξ : E4, f ξ ∂η)) := by
    simp_rw [hμ_eq_π, hη_eq_π]
    have hRe_t := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hl0_π gRe'
    have hIm_t := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hl0_π gIm'
    have hZ_c : Tendsto (fun N => ((Z_of N).toReal : ℂ)) l0 (𝓝 (Z : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hl0_Z
    have hRe_c : Tendsto (fun N => ((∫ ξ, gRe' ξ ∂(π_seq N) : ℝ) : ℂ)) l0
        (𝓝 ((∫ ξ, gRe' ξ ∂ν_lim : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hRe_t
    have hIm_c : Tendsto (fun N => ((∫ ξ, gIm' ξ ∂(π_seq N) : ℝ) : ℂ)) l0
        (𝓝 ((∫ ξ, gIm' ξ ∂ν_lim : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hIm_t
    exact hZ_c.mul (hRe_c.add (hIm_c.mul tendsto_const_nhds))
  -- Tendsto 2 (via periodogram_fourier_eq + DCT as N → ∞, restricted to l0 ≤ atTop): → 4 * ∫ (𝓕 f) dγ!
  have htend2 : Tendsto (fun N : ℕ => ∫ ξ : E4, f ξ ∂(periodogramMeasure P (N + 1))) l0
      (𝓝 (4 * ∫ x : E4, (𝓕 f) x ∂(autocorr P))) := by
    have ht_atTop : Tendsto (fun N : ℕ => 4 * ∫ x : E4, (tentWeight (N + 1) x : ℂ) * (𝓕 f) x ∂(autocorr P))
        atTop (𝓝 (4 * ∫ x : E4, (𝓕 f) x ∂(autocorr P))) := by
      refine tendsto_const_nhds.mul ?_
      refine tendsto_integral_of_dominated_convergence (fun x => ‖(𝓕 f) x‖)
        (fun N => (Complex.continuous_ofReal.comp (tentWeight_continuous (Nat.succ_pos N))).aestronglyMeasurable.mul
          (𝓕 f).continuous.aestronglyMeasurable)
        hFf_int_γ.norm
        (fun N => Eventually.of_forall fun x => by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (tentWeight_nonneg _ x)]
          exact mul_le_of_le_one_left (norm_nonneg _) (tentWeight_le_one (Nat.succ_pos N) x))
        (Eventually.of_forall fun x => by
          have h1 := (tentWeight_tendsto_one x).comp (tendsto_add_atTop_nat 1)
          have h2 := (Complex.continuous_ofReal.continuousAt.tendsto.comp h1).mul
            (tendsto_const_nhds (x := (𝓕 f) x))
          simpa using h2)
    have hcongr : (fun N : ℕ => ∫ ξ : E4, f ξ ∂(periodogramMeasure P (N + 1))) =
        fun N : ℕ => 4 * ∫ x : E4, (tentWeight (N + 1) x : ℂ) * (𝓕 f) x ∂(autocorr P) :=
      funext fun N => (periodogram_fourier_eq P hP (Nat.succ_pos N) f).2
    rw [hcongr]
    exact ht_atTop.mono_left hl0_top
  exact tendsto_nhds_unique htend1 htend2

/-- **Part I §§1, 4 (`autocorr_and_diffraction_props`):** -/
theorem autocorr_and_diffraction_props
    (P : Measure CountingMeasure) (hP : StationaryUnitGapLaw P) :
    (1 / 2 : ℝ≥0∞) ≤ autocorr P {0} ∧
    (∃! η : Measure E4, IsDiffraction P η) ∧
    (∀ η : Measure E4, IsDiffraction P η →
      η {0} = 1 ∧
      η (Metric.ball (0 : E4) 1 \ {0}) = 0 ∧
      (∀ s : Set E4, MeasurableSet s → η (Neg.neg ⁻¹' s) = η s)) := by
  haveI : IsProbabilityMeasure P := hP.1
  obtain ⟨η₀, hη₀⟩ := diffraction_exists P hP
  refine ⟨autocorr_zero_ge_half P hP, ⟨η₀, hη₀, fun η hη => diffraction_unique P hP hη hη₀⟩,
    fun η hη => ?_⟩
  -- Reflection symmetry: η.map Neg.neg also satisfies IsDiffraction P!
  have hsym : ∀ s : Set E4, MeasurableSet s → η (Neg.neg ⁻¹' s) = η s := by
    have hneg_diff : IsDiffraction P (η.map Neg.neg) := by
      intro f
      let fNeg : 𝓢(E4, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) f
      have hfNeg_val : ∀ ξ : E4, fNeg ξ = f (-ξ) := fun _ => rfl
      have hFfNeg : ∀ x : E4, (𝓕 fNeg) x = (𝓕 f) (-x) := fun x => by
        rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
        change ∫ ξ : E4, Real.fourierChar (-(inner ℝ ξ x : ℝ)) • f (-ξ) ∂volume =
               ∫ ξ : E4, Real.fourierChar (-(inner ℝ ξ (-x) : ℝ)) • f ξ ∂volume
        have h1 := MeasureTheory.integral_neg_eq_self
          (fun ξ : E4 => Real.fourierChar (-(inner ℝ ξ (-x) : ℝ)) • f ξ) volume
        rw [← h1]
        congr 1; ext ξ
        rw [inner_neg_left, inner_neg_right, neg_neg]
      have hmp_γ : MeasurePreserving Neg.neg (autocorr P) (autocorr P) :=
        ⟨measurable_neg, by ext s hs; rw [Measure.map_apply measurable_neg hs, autocorr_neg_invariant P hP s hs]⟩
      obtain ⟨h1, h2, h3⟩ := hη fNeg
      refine ⟨?_, (hη f).2.1, ?_⟩
      · rw [integrable_map_measure f.continuous.aestronglyMeasurable measurable_neg.aemeasurable]
        exact h1
      · rw [integral_map measurable_neg.aemeasurable f.continuous.aestronglyMeasurable]
        have heq1 : ∫ ξ : E4, f (-ξ) ∂η = ∫ ξ : E4, fNeg ξ ∂η := rfl
        rw [heq1, h3]
        congr 1
        have hcomp := hmp_γ.integral_comp (MeasurableEquiv.neg E4).measurableEmbedding (fun x => (𝓕 f) x)
        simpa [hFfNeg] using hcomp
    have heq_m := diffraction_unique P hP hneg_diff hη
    intro s hs
    have h1 := congrArg (fun μ : Measure E4 => μ s) heq_m
    rwa [Measure.map_apply measurable_neg hs] at h1
  -- Unit-ball identity: for every f ∈ 𝓢(E4, ℂ) with HasCompactSupport f and tsupport f ⊆ ball 0 1,
  -- ∫ f ∂η = f 0!
  have hball_id : ∀ f : 𝓢(E4, ℂ), HasCompactSupport f → tsupport f ⊆ Metric.ball (0 : E4) 1 →
      ∫ ξ : E4, f ξ ∂η = f 0 := by
    intro f hcs hsub
    rw [(hη f).2.2]
    -- Compute ∫ (𝓕 f) dγ = (1/4) * f 0 using X.UnitGap on f̃_p(ξ) = e^{2π i ⟨p, ξ⟩} f(-ξ)!
    have hFf_int : Integrable (fun x : E4 => (𝓕 f) x) (autocorr P) := (hη f).2.1
    have hbind := integral_bind_complex (μ := P) (m := pairDiffMeasure)
      measurable_pairDiffMeasure.aemeasurable (𝓕 f).continuous.measurable hFf_int
    have hae_int : ∀ᵐ X ∂P, Integrable (fun x : E4 => (𝓕 f) x) (pairDiffMeasure X) :=
      integrable_bind_ae measurable_pairDiffMeasure.aemeasurable (𝓕 f).continuous.measurable hFf_int
    have hX_eval : ∀ᵐ X ∂P,
        ∫ x : E4, (𝓕 f) x ∂(pairDiffMeasure X) =
          ((1 / 2 : ℂ) * f 0) * ((countingMeasureOf X unitCube).toReal : ℂ) := by
      filter_upwards [hP.2.1, hae_int] with X ⟨hXtb, hXgap⟩ hXint
      have hsingle_p : ∀ p : E4, HasSum (fun q : E4 => (X.mult q : ℂ) * (𝓕 f) (p - q)) ((1 / 2 : ℂ) * f 0) := by
        intro p
        let fp_fn : E4 → ℂ := fun ξ => (Real.fourierChar (inner ℝ p ξ : ℝ) : ℂ) * f (-ξ)
        have hfp_cd : ContDiff ℝ (⊤ : ℕ∞) fp_fn := by
          have heq : (fun ξ : E4 => (Real.fourierChar (inner ℝ p ξ : ℝ) : ℂ)) =
              fun ξ : E4 => Complex.exp (((2 * Real.pi * ⟪p, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
            ext ξ; rw [Real.fourierChar_apply]
          have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun ξ : E4 => (Real.fourierChar (inner ℝ p ξ : ℝ) : ℂ)) := by
            rw [heq]
            exact Complex.contDiff_exp.comp
              ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (innerSL ℝ p).contDiff)).mul contDiff_const)
          exact h1.mul (f.smooth'.comp contDiff_neg)
        have hfp_cs : HasCompactSupport fp_fn :=
          (hcs.comp_homeomorph (Homeomorph.neg E4)).mul_left
        let fp : 𝓢(E4, ℂ) := hfp_cs.toSchwartzMap hfp_cd
        have hfp_sub : tsupport (fp : E4 → ℂ) ⊆ Metric.ball (0 : E4) 1 := by
          refine (tsupport_mul_subset_right).trans ?_
          intro ξ hξ
          have h2 : (Homeomorph.neg E4) ⁻¹' tsupport (f : E4 → ℂ) = tsupport (fun u : E4 => f (-u)) := by
            unfold tsupport
            rw [(Homeomorph.neg E4).preimage_closure]
            rfl
          have hneg_mem : -ξ ∈ tsupport (f : E4 → ℂ) := by rw [← h2] at hξ; exact hξ
          have hb := hsub hneg_mem
          simpa [Metric.mem_ball, dist_zero_right] using hb
        have hhs := hXgap fp hfp_cs hfp_sub
        have hfp0 : fp 0 = f 0 := by simp [fp, fp_fn]
        rw [hfp0] at hhs
        refine hhs.congr_fun fun q => ?_
        congr 1
        rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
        symm
        change ∫ ξ : E4, Real.fourierChar (-(inner ℝ ξ q : ℝ)) •
            ((Real.fourierChar (inner ℝ p ξ : ℝ) : ℂ) * f (-ξ)) ∂volume =
          ∫ ξ : E4, Real.fourierChar (-(inner ℝ ξ (p - q) : ℝ)) • f ξ ∂volume
        have h1 := MeasureTheory.integral_neg_eq_self
          (fun ξ : E4 => Real.fourierChar (-(inner ℝ ξ (p - q) : ℝ)) • f ξ) volume
        rw [← h1]
        congr 1; ext ξ
        rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Circle.coe_mul,
          ← Real.fourierChar.map_add_eq_mul]
        congr 3
        rw [inner_neg_left, inner_sub_right, real_inner_comm p ξ]; ring
      -- pairDiffMeasure X is a finite sum over p ∈ X ∩ unitCube of m(p) • (∑_q m(q) • δ_{p - q})!
      have hfin_cube : {x : E4 | x ∈ unitCube ∧ X.mult x ≠ 0}.Finite := by
        refine (X.finite_support 3).subset fun x ⟨hxC, hxne⟩ => ⟨?_, hxne⟩
        have hsq : ‖x‖ ^ 2 < 4 := by
          rw [EuclideanSpace.norm_sq_eq]
          calc ∑ i : Fin 4, ‖x i‖ ^ 2 < ∑ _i : Fin 4, (1 : ℝ) :=
                Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => by
                  have ⟨h0, h1⟩ := hxC i; rw [Real.norm_eq_abs, abs_of_nonneg h0]; nlinarith
            _ = 4 := by norm_num
        nlinarith [norm_nonneg x]
      haveI : Fintype {x : E4 // x ∈ unitCube ∧ X.mult x ≠ 0} := hfin_cube.fintype
      have hpd_fin : pairDiffMeasure X = ∑ p : {x : E4 // x ∈ unitCube ∧ X.mult x ≠ 0},
          (X.mult p.1 : ℝ≥0∞) • Measure.sum fun q : {y : E4 // X.mult y ≠ 0} =>
            (X.mult q.1 : ℝ≥0∞) • Measure.dirac (p.1 - q.1) := by
        unfold pairDiffMeasure
        rw [Measure.sum_fintype]
      rw [hpd_fin] at hXint ⊢
      have hterm_int : ∀ p : {x : E4 // x ∈ unitCube ∧ X.mult x ≠ 0},
          Integrable (fun x : E4 => (𝓕 f) x)
            ((X.mult p.1 : ℝ≥0∞) • Measure.sum fun q : {y : E4 // X.mult y ≠ 0} =>
              (X.mult q.1 : ℝ≥0∞) • Measure.dirac (p.1 - q.1)) :=
        fun p => (integrable_finset_sum_measure_iff.mp hXint) p (Finset.mem_univ p)
      rw [integral_finset_sum_measure' (fun p _ => hterm_int p)]
      have heval_p : ∀ p : {x : E4 // x ∈ unitCube ∧ X.mult x ≠ 0},
          ∫ x : E4, (𝓕 f) x ∂((X.mult p.1 : ℝ≥0∞) • Measure.sum fun q : {y : E4 // X.mult y ≠ 0} =>
              (X.mult q.1 : ℝ≥0∞) • Measure.dirac (p.1 - q.1)) =
          (X.mult p.1 : ℂ) * ((1 / 2 : ℂ) * f 0) := by
        intro p
        have hinner_int : Integrable (fun x : E4 => (𝓕 f) x)
            (Measure.sum fun q : {y : E4 // X.mult y ≠ 0} =>
              (X.mult q.1 : ℝ≥0∞) • Measure.dirac (p.1 - q.1)) :=
          (integrable_smul_measure (by exact_mod_cast p.2.2) (ENNReal.natCast_ne_top _)).mp (hterm_int p)
        rw [integral_smul_measure, ENNReal.toReal_natCast, Complex.real_smul]
        congr 1
        rw [integral_sum_measure hinner_int]
        have hq_val : ∀ q : {y : E4 // X.mult y ≠ 0},
            ∫ x : E4, (𝓕 f) x ∂((X.mult q.1 : ℝ≥0∞) • Measure.dirac (p.1 - q.1)) =
            (X.mult q.1 : ℂ) * (𝓕 f) (p.1 - q.1) := fun q => by
          rw [integral_smul_measure, ENNReal.toReal_natCast, Complex.real_smul,
            integral_dirac' _ _ (𝓕 f).continuous.stronglyMeasurable]
          simp
        simp_rw [hq_val]
        have hsub_eq : (∑' q : {y : E4 // X.mult y ≠ 0}, (X.mult q.1 : ℂ) * (𝓕 f) (p.1 - q.1)) =
            ∑' q : E4, (X.mult q : ℂ) * (𝓕 f) (p.1 - q) :=
          tsum_subtype_eq_of_support_subset
            (f := fun q : E4 => (X.mult q : ℂ) * (𝓕 f) (p.1 - q))
            (s := {y : E4 | X.mult y ≠ 0}) fun q hq => by intro h0; exact hq (by simp [h0])
        rw [hsub_eq, (hsingle_p p.1).tsum_eq]
      simp_rw [heval_p, ← Finset.sum_mul, mul_comm _ ((1 / 2 : ℂ) * f 0)]
      congr 1
      have hcnt : countingMeasureOf X unitCube =
          ∑ p : {x : E4 // x ∈ unitCube ∧ X.mult x ≠ 0}, (X.mult p.1 : ℝ≥0∞) := by
        rw [countingMeasureOf_apply X unitCube_measurableSet]
        let e : {x : E4 // x ∈ unitCube ∧ X.mult x ≠ 0} ≃
            ↑{p : {x : E4 // X.mult x ≠ 0} | p.1 ∈ unitCube} :=
          { toFun := fun x => ⟨⟨x.1, x.2.2⟩, x.2.1⟩
            invFun := fun p => ⟨p.1.1, p.2, p.1.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← tsum_subtype_eq_of_support_subset (s := {p : {x : E4 // X.mult x ≠ 0} | p.1 ∈ unitCube})
          (fun p hp => by simp only [Function.mem_support, ne_eq, ite_eq_right_iff] at hp; by_contra h; exact hp fun h' => (h h').elim)]
        rw [← e.tsum_eq, tsum_fintype (L := SummationFilter.unconditional _)]
        refine Finset.sum_congr rfl fun p _ => by simp [e, p.2.1]
      rw [hcnt, ENNReal.toReal_sum (fun _ _ => ENNReal.natCast_ne_top _)]
      simp [ENNReal.toReal_natCast]
    have hint_cnt_real : Integrable (fun X : CountingMeasure => (countingMeasureOf X unitCube).toReal) P := by
      have hmi := congrArg (fun μ : Measure E4 => μ unitCube) (meanIntensity_eq_half_volume P hP)
      simp only [Measure.smul_apply, volume_unitCube, smul_eq_mul, mul_one] at hmi
      unfold meanIntensity at hmi
      rw [Measure.bind_apply unitCube_measurableSet measurable_countingMeasureOf.aemeasurable] at hmi
      refine ⟨(ENNReal.measurable_toReal.comp ((Measure.measurable_coe unitCube_measurableSet).comp measurable_countingMeasureOf)).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have hle : ∫⁻ X : CountingMeasure, ‖(countingMeasureOf X unitCube).toReal‖ₑ ∂P ≤
          ∫⁻ X : CountingMeasure, countingMeasureOf X unitCube ∂P :=
        lintegral_mono fun X => by
          rw [enorm_eq_ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg]
          exact ENNReal.ofReal_toReal_le
      rw [hmi] at hle
      exact lt_of_le_of_lt hle (by norm_num)
    unfold autocorr
    rw [hbind, integral_congr_ae hX_eval, integral_const_mul, integral_ofReal_complex hint_cnt_real]
    have hmean_cnt : ∫ X : CountingMeasure, (countingMeasureOf X unitCube).toReal ∂P = 1 / 2 := by
      have hmi := congrArg (fun μ : Measure E4 => μ unitCube) (meanIntensity_eq_half_volume P hP)
      simp only [Measure.smul_apply, smul_eq_mul, volume_unitCube, mul_one] at hmi
      unfold meanIntensity at hmi
      rw [Measure.bind_apply unitCube_measurableSet measurable_countingMeasureOf.aemeasurable] at hmi
      have hfin_ae : ∀ᵐ X ∂P, countingMeasureOf X unitCube ≠ ⊤ := by
        refine Eventually.of_forall fun X => ?_
        have hsub : unitCube ⊆ Metric.ball (0 : E4) 3 := fun x hx => by
          rw [Metric.mem_ball, dist_zero_right]
          have hsq : ‖x‖ ^ 2 < 4 := by
            rw [EuclideanSpace.norm_sq_eq]
            calc ∑ i : Fin 4, ‖x i‖ ^ 2 < ∑ _i : Fin 4, (1 : ℝ) :=
                  Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => by
                    have ⟨h0, h1⟩ := hx i; rw [Real.norm_eq_abs, abs_of_nonneg h0]; nlinarith
              _ = 4 := by norm_num
          nlinarith [norm_nonneg x]
        exact (lt_of_le_of_lt (measure_mono hsub) (countingMeasureOf_ball_lt_top X 3)).ne
      have h1 := integral_toReal ((Measure.measurable_coe unitCube_measurableSet).comp measurable_countingMeasureOf).aemeasurable
        (hfin_ae.mono fun _ h => lt_top_iff_ne_top.mpr h)
      dsimp only [Function.comp_def] at h1
      rw [h1, hmi]
      norm_num
    rw [hmean_cnt]; push_cast; ring
  -- Deduce IsFiniteMeasureOnCompacts η (so closedBall 0 1 has finite measure!)
  have hfin_η : IsFiniteMeasureOnCompacts η := by
    refine ⟨fun K hK => ?_⟩
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E4)
    have hsub : K ⊆ Metric.closedBall (0 : E4) (max R 0) :=
      hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
    have hint := (hη (gaussianSchwartz 1 one_pos)).1.re
    have hc_pos : 0 < Real.exp (-(max R 0) ^ 2) := Real.exp_pos _
    have hle : ENNReal.ofReal (Real.exp (-(max R 0) ^ 2)) * η K ≤
        ∫⁻ ξ : E4, ENNReal.ofReal (Real.exp (-‖ξ‖ ^ 2)) ∂η := by
      calc ENNReal.ofReal (Real.exp (-(max R 0) ^ 2)) * η K
          = ∫⁻ _ in K, ENNReal.ofReal (Real.exp (-(max R 0) ^ 2)) ∂η := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ ξ in K, ENNReal.ofReal (Real.exp (-‖ξ‖ ^ 2)) ∂η := by
            refine setLIntegral_mono' hK.measurableSet fun ξ hξ => ENNReal.ofReal_le_ofReal ?_
            apply Real.exp_le_exp.mpr
            have h1 : ‖ξ‖ ≤ max R 0 := by simpa [Metric.mem_closedBall, dist_zero_right] using hsub hξ
            nlinarith [norm_nonneg ξ]
        _ ≤ ∫⁻ ξ : E4, ENNReal.ofReal (Real.exp (-‖ξ‖ ^ 2)) ∂η := lintegral_mono' Measure.restrict_le_self le_rfl
    have hlt_top : ∫⁻ ξ : E4, ENNReal.ofReal (Real.exp (-‖ξ‖ ^ 2)) ∂η < ⊤ := by
      have hint_exp : Integrable (fun ξ : E4 => Real.exp (-‖ξ‖ ^ 2)) η :=
        hint.congr (Eventually.of_forall fun ξ => by simpa using gaussianSchwartz_re 1 one_pos ξ)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_exp (Eventually.of_forall fun _ => Real.exp_nonneg _)]
      exact ENNReal.ofReal_lt_top
    exact ENNReal.lt_top_of_mul_ne_top_right (lt_of_le_of_lt hle hlt_top).ne (ENNReal.ofReal_pos.mpr hc_pos).ne'
  -- Deduce η {0} = 1 from hball_id via shrinking bumps dominated by 1_{closedBall 0 1}!
  have hη0 : η {0} = 1 := by
    let bn : ℕ → ContDiffBump (0 : E4) := fun n =>
      ⟨1 / (4 * (n + 1 : ℝ)), 1 / (2 * (n + 1 : ℝ)), by positivity,
        div_lt_div_of_pos_left one_pos (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
    let fn : ℕ → 𝓢(E4, ℂ) := fun n =>
      ((bn n).hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp (bn n).contDiff)
    have hfn_int : ∀ n : ℕ, ∫ ξ : E4, (bn n ξ : ℝ) ∂η = 1 := fun n => by
      have hsub : tsupport (fn n : E4 → ℂ) ⊆ Metric.ball (0 : E4) 1 := by
        refine (tsupport_comp_subset Complex.ofReal_zero (bn n)).trans ?_
        rw [(bn n).tsupport_eq]
        refine Metric.closedBall_subset_ball ?_
        dsimp only [bn]
        rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have h1 := congrArg Complex.re
        (hball_id (fn n) ((bn n).hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero) hsub)
      rw [integral_re_complex (hη (fn n)).1] at h1
      have hre_fn : (fun ξ : E4 => (fn n ξ).re) = fun ξ => bn n ξ := funext fun ξ => by
        change ((bn n ξ : ℂ)).re = bn n ξ; exact Complex.ofReal_re _
      have hre0 : (fn n 0).re = 1 := by
        change ((bn n 0 : ℂ)).re = 1
        rw [Complex.ofReal_re, (bn n).one_of_mem_closedBall (Metric.mem_closedBall_self (bn n).rIn_pos.le)]
      rw [hre_fn, hre0] at h1
      exact h1
    have htend : Tendsto (fun n : ℕ => ∫ ξ : E4, (bn n ξ : ℝ) ∂η) atTop
        (𝓝 (∫ ξ : E4, ({0} : Set E4).indicator (fun _ => (1 : ℝ)) ξ ∂η)) := by
      refine tendsto_integral_of_dominated_convergence
        ((Metric.closedBall (0 : E4) 1).indicator (fun _ => (1 : ℝ)))
        (fun n => (bn n).continuous.aestronglyMeasurable)
        ((integrableOn_const (isCompact_closedBall (0 : E4) 1).measure_lt_top.ne).integrable_indicator
          Metric.isClosed_closedBall.measurableSet)
        (fun n => Eventually.of_forall fun ξ => ?_)
        (Eventually.of_forall fun ξ => ?_)
      · rw [Real.norm_eq_abs, abs_of_nonneg ((bn n).nonneg' ξ)]
        by_cases h1 : ξ ∈ Metric.closedBall (0 : E4) 1
        · rw [Set.indicator_of_mem h1]; exact (bn n).le_one
        · rw [Set.indicator_of_notMem h1]
          have h0 : bn n ξ = 0 := by
            by_contra hne
            have hm : ξ ∈ tsupport (bn n) := subset_tsupport _ hne
            rw [(bn n).tsupport_eq, Metric.mem_closedBall, dist_zero_right] at hm
            apply h1; rw [Metric.mem_closedBall, dist_zero_right]
            have hle : (bn n).rOut ≤ 1 := by
              dsimp only [bn]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
            linarith
          simp [h0]
      · by_cases h0 : ξ = 0
        · subst h0
          have h1 : (fun n : ℕ => (bn n 0 : ℝ)) = fun _ => (1 : ℝ) := funext fun n =>
            (bn n).one_of_mem_closedBall (Metric.mem_closedBall_self (bn n).rIn_pos.le)
          simp [h1]
        · rw [Set.indicator_of_notMem h0]
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / (2 * ‖ξ‖))
          refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
          symm
          by_contra hne
          have hm : ξ ∈ tsupport (bn n) := subset_tsupport _ hne
          rw [(bn n).tsupport_eq, Metric.mem_closedBall, dist_zero_right] at hm
          have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr h0
          have hlt : 1 / (2 * (n + 1 : ℝ)) < ‖ξ‖ := by
            rw [div_lt_iff₀ (by positivity)]
            have h1 : 1 / (2 * ‖ξ‖) < (n + 1 : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
            have h2 := (div_lt_iff₀ (by positivity)).mp h1
            linarith
          dsimp only [bn] at hm; linarith
    simp_rw [hfn_int] at htend
    have h1 := tendsto_nhds_unique htend tendsto_const_nhds
    rw [integral_indicator (measurableSet_singleton 0), setIntegral_const, smul_eq_mul, mul_one,
      Measure.real] at h1
    have hfin0 : η {0} ≠ ⊤ := (isCompact_singleton.measure_lt_top).ne
    rw [← ENNReal.ofReal_toReal hfin0, h1, ENNReal.ofReal_one]
  -- Deduce η (ball 0 1 \ {0}) = 0 via countable cover by zero-measure balls!
  have hηgap : η (Metric.ball (0 : E4) 1 \ {0}) = 0 := by
    let U : Set E4 := Metric.ball (0 : E4) 1 \ {0}
    have hloc : ∀ x ∈ U, ∃ r : ℝ, 0 < r ∧ η (Metric.ball x r) = 0 := by
      intro x hx
      have hx_norm : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx.1
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx.2
      let r : ℝ := min (‖x‖ / 2) ((1 - ‖x‖) / 2)
      have hr_pos : 0 < r := lt_min (by linarith) (by linarith)
      let bx : ContDiffBump x := ⟨r / 2, r, by linarith, by linarith⟩
      let fx : 𝓢(E4, ℂ) :=
        (bx.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero).toSchwartzMap
          (Complex.ofRealCLM.contDiff.comp bx.contDiff)
      have hsub : tsupport (fx : E4 → ℂ) ⊆ Metric.ball (0 : E4) 1 := by
        refine (tsupport_comp_subset Complex.ofReal_zero bx).trans ?_
        rw [bx.tsupport_eq]
        intro y hy
        rw [Metric.mem_closedBall, dist_eq_norm] at hy
        rw [Metric.mem_ball, dist_zero_right]
        have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by have := norm_add_le (y - x) x; simpa using this
        have hr_le : r ≤ (1 - ‖x‖) / 2 := min_le_right _ _
        dsimp only [bx] at hy; linarith
      have hbx0 : bx 0 = 0 := by
        by_contra hne
        have hm : (0 : E4) ∈ tsupport bx := subset_tsupport _ hne
        rw [bx.tsupport_eq, Metric.mem_closedBall, dist_zero_left] at hm
        have hr_le : r ≤ ‖x‖ / 2 := min_le_left _ _
        dsimp only [bx] at hm; linarith
      have hint0 : ∫ ξ : E4, (bx ξ : ℝ) ∂η = 0 := by
        have h1 := congrArg Complex.re
          (hball_id fx (bx.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero) hsub)
        rw [integral_re_complex (hη fx).1] at h1
        have hre_fx : (fun ξ : E4 => (fx ξ).re) = fun ξ => bx ξ := funext fun ξ => by
          change ((bx ξ : ℂ)).re = bx ξ; exact Complex.ofReal_re _
        have hre0 : (fx 0).re = 0 := by
          change ((bx 0 : ℂ)).re = 0; rw [Complex.ofReal_re, hbx0]
        rw [hre_fx, hre0] at h1
        exact h1
      have hle0 : η (Metric.ball x (r / 2)) ≤ 0 := by
        have h1 : η (Metric.ball x (r / 2)) ≤ ∫⁻ ξ : E4, ENNReal.ofReal (bx ξ) ∂η := by
          calc η (Metric.ball x (r / 2))
              = ∫⁻ _ in Metric.ball x (r / 2), (1 : ℝ≥0∞) ∂η := by rw [setLIntegral_const, one_mul]
            _ ≤ ∫⁻ ξ in Metric.ball x (r / 2), ENNReal.ofReal (bx ξ) ∂η := by
                refine setLIntegral_mono' Metric.isOpen_ball.measurableSet fun ξ hξ => ?_
                rw [bx.one_of_mem_closedBall (Metric.ball_subset_closedBall hξ), ENNReal.ofReal_one]
            _ ≤ ∫⁻ ξ : E4, ENNReal.ofReal (bx ξ) ∂η := lintegral_mono' Measure.restrict_le_self le_rfl
        have h2 : ∫⁻ ξ : E4, ENNReal.ofReal (bx ξ) ∂η = 0 := by
          have hint_r : Integrable (fun ξ : E4 => (bx ξ : ℝ)) η :=
            (hη fx).1.re.congr (Eventually.of_forall fun _ => rfl)
          rw [← ofReal_integral_eq_lintegral_ofReal hint_r (Eventually.of_forall bx.nonneg'), hint0,
            ENNReal.ofReal_zero]
        exact h1.trans h2.le
      exact ⟨r / 2, by linarith, le_antisymm hle0 bot_le⟩
    -- Lindelöf / second-countable cover of U by countably many zero-measure open balls!
    have hcov : ∃ s : Set E4, s.Countable ∧ s ⊆ U ∧
        U ⊆ ⋃ x ∈ s, Metric.ball x (if hx : x ∈ U then (hloc x hx).choose else 1) := by
      let rOf : E4 → ℝ := fun x => if hx : x ∈ U then (hloc x hx).choose else 1
      have hU_sub : U ⊆ ⋃ x ∈ U, Metric.ball x (rOf x) := fun x hx =>
        Set.mem_biUnion hx (Metric.mem_ball_self (by dsimp [rOf]; rw [dif_pos hx]; exact (hloc x hx).choose_spec.1))
      obtain ⟨s, hsU, hscnt, hscov⟩ := TopologicalSpace.isOpen_biUnion_countable U
        (fun x => Metric.ball x (rOf x)) (fun _ _ => Metric.isOpen_ball)
      exact ⟨s, hscnt, hsU, hU_sub.trans hscov.symm.subset⟩
    obtain ⟨s, hscnt, hsU, hscov⟩ := hcov
    have hle : η U ≤ ∑' x : s, η (Metric.ball x.1 (if hx : x.1 ∈ U then (hloc x.1 hx).choose else 1)) := by
      haveI : Countable s := hscnt.to_subtype
      calc η U ≤ η (⋃ x ∈ s, Metric.ball x (if hx : x ∈ U then (hloc x hx).choose else 1)) :=
            measure_mono hscov
        _ = η (⋃ x : s, Metric.ball x.1 (if hx : x.1 ∈ U then (hloc x.1 hx).choose else 1)) := by
            congr 1; ext y; simp only [Set.mem_iUnion, Subtype.exists]
        _ ≤ _ := measure_iUnion_le _
    have hzero : ∀ x : s, η (Metric.ball x.1 (if hx : x.1 ∈ U then (hloc x.1 hx).choose else 1)) = 0 := by
      intro x
      rw [dif_pos (hsU x.2)]
      exact (hloc x.1 (hsU x.2)).choose_spec.2
    simp_rw [hzero, tsum_zero] at hle
    exact le_antisymm hle bot_le
  exact ⟨hη0, hηgap, hsym⟩

end FirstShell.CampbellDiffraction

