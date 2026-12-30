-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.ProjectionSetup
public import ShellRigidity.FilterShift
public import ShellRigidity.FilterMeasurable
public import ShellRigidity.Multiplication
public import ShellRigidity.SmearL1
public import ShellRigidity.FilterSmear
public import ShellRigidity.ConvolutionIdentity
public import ShellRigidity.SquareToOne
public import ShellRigidity.SmearControl

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FirstShell.UnitGapBasics FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem smear_pass {P : Measure CountingMeasure} (hp : StationaryUnitGapLaw P)
    {g : ℕ → Test} (hg : ∀ n, probe (g n))
    (hw : ∀ᵐ X ∂P, weightOK (raw g X))
    (hl : convergesMS P (filterAt g 0) (fun X => raw g X 0))
    {B : Test} (hb : probe B) :
    (∀ n, Integrable (fun X =>
      |filtered (multiplyTest B (g n)) X 0 - projected g B X 0|) P) ∧
    Tendsto (fun n => ∫ X,
      |filtered (multiplyTest B (g n)) X 0 - projected g B X 0| ∂P)
      atTop (𝓝 0) := by
  haveI : IsProbabilityMeasure P := hp.1
  have hpair : Measurable (fun X : CountingMeasure => (X, (0 : E4))) :=
    measurable_id.prodMk measurable_const
  have hm (n : ℕ) : Measurable (filterAt g 0 n) :=
    (measurable_filtered (g n)).comp hpair
  have hv : Measurable (fun X => raw g X 0) :=
    (measurable_raw g).comp hpair
  obtain ⟨hi, hlim⟩ := ms_l1 hm hv hl
  let u (n : ℕ) (X : CountingMeasure) (y : E4) : ℝ :=
    filtered (g n) X y - raw g X y
  let a (n : ℕ) : ℝ := ∫ X, |u n X 0| ∂P
  change Tendsto a atTop (𝓝 0) at hlim
  have ha (n : ℕ) : 0 ≤ a n :=
    integral_nonneg fun X => abs_nonneg _
  have hslice (n : ℕ) (y : E4) :
      Integrable (fun X => |u n X y|) P ∧
      (∫ X, |u n X y| ∂P) = a n := by
    have ht : AEMeasurable (CountingMeasure.translate (-y)) P :=
      (measurable_translate (-y)).aemeasurable
    have h :
        Integrable (fun X => |u n X 0|) (P.map (CountingMeasure.translate (-y))) ∧
        (∫ X, |u n X 0| ∂(P.map (CountingMeasure.translate (-y)))) = a n := by
      rw [hp.2.2 (-y)]
      exact ⟨hi n, rfl⟩
    have hmeas := h.1.aestronglyMeasurable
    rw [integrable_map_measure hmeas ht, integral_map ht hmeas] at h
    simpa only [Function.comp_def, u, filtered_shift, raw_shift, zero_sub,
      neg_neg] using h
  have hk : Measurable (physical B) :=
    (Complex.continuous_re.comp (𝓕⁻ B).continuous).measurable
  have hraw (X : CountingMeasure) : Measurable (raw g X) := by
    have hpX : Measurable (fun y : E4 => (X, y)) :=
      measurable_const.prodMk measurable_id
    exact (measurable_raw g).comp hpX
  let C : ℝ := ∫ y, |physical B (-y)| ∂volume
  have hbound (n : ℕ) :
      Integrable (fun X =>
        |filtered (multiplyTest B (g n)) X 0 - projected g B X 0|) P ∧
      (∫ X, |filtered (multiplyTest B (g n)) X 0 - projected g B X 0| ∂P) ≤
        C * a n := by
    have hu : Measurable (Function.uncurry (u n)) :=
      (measurable_filtered (g n)).sub (measurable_raw g)
    obtain ⟨hs, hle⟩ := smear_l1 (u n) hu (physical B) hk
      (physical_neg_integrable B) (ha n) (hslice n)
    have he : (fun X => |smear (physical B) (u n X) 0|) =ᵐ[P]
        fun X => |filtered (multiplyTest B (g n)) X 0 - projected g B X 0| := by
      filter_upwards [hp.2.1, hw] with X hX hwX
      obtain ⟨hf, heq⟩ := smear_filtered hX.1 hX.2 hb (hg n)
      have hr := smear_integrable (hraw X) hwX B 0
      simp only [zero_sub] at hr
      rw [← heq]
      simp only [u, projected, smear, zero_sub, mul_sub]
      rw [integral_sub hf hr]
    exact ⟨hs.abs.congr he, (integral_congr_ae he).symm.le.trans hle⟩
  have hzero : Tendsto (fun n => C * a n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul C
  refine ⟨fun n => (hbound n).1, ?_⟩
  exact squeeze_zero (fun n => integral_nonneg fun X => abs_nonneg _)
    (fun n => (hbound n).2) hzero

end ShellRigidity
