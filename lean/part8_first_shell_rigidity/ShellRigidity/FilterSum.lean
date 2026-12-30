-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.ProjectionSetup
public import ShellRigidity.Multiplication
public import ShellRigidity.TranslateGap

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FirstShell.UnitGapBasics FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

-- Uses the supplied signature of translated_gap. Lean verification was not run.
theorem filter_sum (g : Test) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : CountingMeasure), X.TranslationBounded → X.UnitGap →
      ∀ y : E4, Summable (fun p : E4 => 2 * (X.mult p : ℝ) * |physical g (y-p)|) ∧
        (∑' p : E4, 2 * (X.mult p : ℝ) * |physical g (y-p)|) ≤ C := by
  let f : Test :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) (𝓕⁻ g)
  obtain ⟨C, hC, hmass⟩ := schwartz_mass f
  refine ⟨2 * C, by positivity, ?_⟩
  intro X ht hx y
  let Y := CountingMeasure.translate (-y) X
  obtain ⟨ht', hx'⟩ := translated_gap ht hx (-y)
  obtain ⟨hs, hb⟩ := hmass Y ht' hx'
  let e : E4 ≃ E4 := Equiv.addRight (-y)
  let w : E4 → ℝ := fun q => (Y.mult q : ℝ) * ‖f q‖
  have hs' : Summable (fun p : E4 => w (e p)) :=
    hs.comp_injective e.injective
  have hb' : (∑' p : E4, w (e p)) ≤ C := by
    calc
      _ = ∑' q : E4, w q := e.tsum_eq w
      _ ≤ C := hb
  have hdom (p : E4) :
      2 * (X.mult p : ℝ) * |physical g (y-p)| ≤ 2 * w (e p) := by
    change 2 * (X.mult p : ℝ) * |((𝓕⁻ g) (y - p)).re| ≤
      2 * ((X.mult (p + (-y) - (-y)) : ℝ) * ‖(𝓕⁻ g) (-(p + (-y)))‖)
    rw [add_sub_cancel_right, ← sub_eq_add_neg p y, neg_sub, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)
  have hm := hs'.mul_left 2
  have hsum := Summable.of_nonneg_of_le (fun _ => by positivity) hdom hm
  refine ⟨hsum, (hsum.tsum_le_tsum hdom hm).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hb' (by norm_num)

end ShellRigidity
