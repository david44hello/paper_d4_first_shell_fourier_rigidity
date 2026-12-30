-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.ProjectionSetup
public import ShellRigidity.FilterShift
public import ShellRigidity.FilterMeasurable

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FirstShell.UnitGapBasics FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem raw_weight {P : Measure CountingMeasure} (hp : StationaryUnitGapLaw P)
    {g : ℕ → Test} (hi : Integrable (fun X => raw g X 0 ^ 2) P) :
    ∀ᵐ X ∂P, weightOK (raw g X) := by
  haveI : IsProbabilityMeasure P := hp.1
  have ha : Measurable (fun z : CountingMeasure × E4 => |raw g z.1 z.2|) := by
    have hc : Continuous (fun r : ℝ => |r|) := continuous_id.abs
    exact hc.measurable.comp (measurable_raw g)
  have hm : Measurable (fun X : CountingMeasure => |raw g X 0|) := by
    have he : Measurable (fun X : CountingMeasure => (X, (0 : E4))) :=
      measurable_id.prodMk measurable_const
    exact ha.comp he
  have hi₀ : Integrable (fun X => |raw g X 0|) P := by
    refine (hi.add (integrable_const (1 : ℝ))).mono'
      hm.aestronglyMeasurable (Eventually.of_forall fun X => ?_)
    change ‖|raw g X 0|‖ ≤ raw g X 0 ^ 2 + 1
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    have hs := sq_nonneg (|raw g X 0| - 1)
    rw [sub_sq, sq_abs] at hs
    linarith only [hs, abs_nonneg (raw g X 0)]
  have hpoint (y : E4) :
      Integrable (fun X => |raw g X y|) P ∧
      (∫ X, |raw g X y| ∂P) = ∫ X, |raw g X 0| ∂P := by
    have ht : AEMeasurable (CountingMeasure.translate (-y)) P :=
      (measurable_translate (-y)).aemeasurable
    have h₁ := integrable_map_measure hm.aestronglyMeasurable ht
    have h₂ := integral_map ht hm.aestronglyMeasurable
    rw [hp.2.2 (-y)] at h₁ h₂
    simp only [Function.comp_def, raw_shift, zero_sub, neg_neg] at h₁ h₂
    exact ⟨h₁.mp hi₀, h₂.symm⟩
  have hw : Measurable decayWeight := by
    unfold decayWeight
    simp_rw [zpow_neg]
    change Measurable (fun y : E4 => ((1 + ‖y‖) ^ (6 : ℕ))⁻¹)
    fun_prop
  let F : CountingMeasure × E4 → ℝ :=
    fun z => |raw g z.1 z.2| * decayWeight z.2
  have hF : AEStronglyMeasurable F (P.prod volume) :=
    (ha.mul (hw.comp measurable_snd)).aestronglyMeasurable
  have hmean (y : E4) :
      (∫ X, ‖F (X, y)‖ ∂P) =
        (∫ X, |raw g X 0| ∂P) * decayWeight y := by
    have hy : 0 ≤ decayWeight y := by
      unfold decayWeight
      positivity
    have hn (X : CountingMeasure) :
        ‖F (X, y)‖ = |raw g X y| * decayWeight y :=
      Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hy)
    simp_rw [hn]
    rw [integral_mul_const, (hpoint y).2]
  have hprod : Integrable F (P.prod volume) := by
    refine (integrable_prod_iff' hF).mpr ⟨?_, ?_⟩
    · exact Eventually.of_forall fun y =>
        (hpoint y).1.mul_const (decayWeight y)
    · simp_rw [hmean]
      exact weight_integrable.const_mul (∫ X, |raw g X 0| ∂P)
  exact ((integrable_prod_iff hF).mp hprod).1

theorem raw_square {P : Measure CountingMeasure} {η : Measure E4}
    {S K : Set E4} {g : ℕ → Test}
    (hp : StationaryUnitGapLaw P) (hη : IsDiffraction P η)
    (hf : fast η S K g)
    (hl : convergesMS P (filterAt g 0) (fun X => raw g X 0)) :
    Integrable (fun X => raw g X 0 ^ 2) P := by
  have hi := (spectral_isometry P η (g 0) hp hη (hf.2.1 0).2).1
  have hm : Measurable (fun X : CountingMeasure => raw g X 0 ^ 2) := by
    have he : Measurable (fun X : CountingMeasure => (X, (0 : E4))) :=
      measurable_id.prodMk measurable_const
    have hc : Continuous (fun r : ℝ => r ^ 2) := by fun_prop
    exact hc.measurable.comp ((measurable_raw g).comp he)
  refine ((hi.const_mul 2).add ((hl.1 0).const_mul 2)).mono'
    hm.aestronglyMeasurable (Eventually.of_forall fun X => ?_)
  change ‖raw g X 0 ^ 2‖ ≤
    2 * filtered (g 0) X 0 ^ 2 + 2 * (filtered (g 0) X 0 - raw g X 0) ^ 2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith only [sq_nonneg (2 * filtered (g 0) X 0 - raw g X 0)]

end ShellRigidity
