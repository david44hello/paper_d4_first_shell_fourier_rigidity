-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.ProjectionSetup
public import ShellRigidity.Multiplication

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FirstShell.UnitGapBasics FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem smear_l1 {P : Measure CountingMeasure} [IsProbabilityMeasure P]
    (u : CountingMeasure → E4 → ℝ) (hu : Measurable (Function.uncurry u))
    (k : E4 → ℝ) (hk : Measurable k)
    (hi : Integrable (fun y => k (-y)) volume)
    {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ y, Integrable (fun X => |u X y|) P ∧
      (∫ X, |u X y| ∂P) = a) :
    Integrable (fun X => smear k (u X) 0) P ∧
      (∫ X, |smear k (u X) 0| ∂P) ≤ (∫ y, |k (-y)| ∂volume) * a := by
  let F : CountingMeasure × E4 → ℝ := fun p => k (-p.2) * u p.1 p.2
  have hm : Measurable F := by
    have hs : Measurable (fun p : CountingMeasure × E4 => -p.2) :=
      measurable_snd.neg
    exact (hk.comp hs).mul hu
  have hslice (y : E4) : Integrable (fun X => u X y) P := by
    have hp : Measurable (fun X : CountingMeasure => (X, y)) :=
      measurable_id.prodMk measurable_const
    have hy : Measurable (fun X => u X y) := hu.comp hp
    refine (h y).1.mono' hy.aestronglyMeasurable
      (Eventually.of_forall fun X => ?_)
    exact (Real.norm_eq_abs (u X y)).le
  have hmean (y : E4) :
      (∫ X, ‖F (X, y)‖ ∂P) = |k (-y) * a| := by
    simp only [F, Real.norm_eq_abs, abs_mul, abs_of_nonneg ha]
    rw [integral_const_mul, (h y).2]
  have hprod : Integrable F (P.prod volume) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact Eventually.of_forall fun y => (hslice y).const_mul (k (-y))
    · exact (hi.mul_const a).abs.congr
        (Eventually.of_forall fun y => (hmean y).symm)
  have hsm : Integrable (fun X => ∫ y, F (X, y) ∂volume) P := by
    first
    | exact hprod.integral_prod_left
    | exact hprod.integral_prod_right
  have hbound : Integrable (fun X => ∫ y, ‖F (X, y)‖ ∂volume) P :=
    ((integrable_prod_iff hm.aestronglyMeasurable).mp hprod).2
  simp only [smear, zero_sub]
  refine ⟨hsm, ?_⟩
  calc
    (∫ X, |∫ y, F (X, y) ∂volume| ∂P) ≤
        ∫ X, (∫ y, ‖F (X, y)‖ ∂volume) ∂P := by
      refine integral_mono hsm.abs hbound fun X => ?_
      change |∫ y, F (X, y) ∂volume| ≤ ∫ y, ‖F (X, y)‖ ∂volume
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_integral_norm _
    _ = ∫ p, ‖F p‖ ∂(P.prod volume) :=
      (integral_prod (fun p => ‖F p‖) hprod.norm).symm
    _ = ∫ y, (∫ X, ‖F (X, y)‖ ∂P) ∂volume :=
      integral_prod_symm (fun p => ‖F p‖) hprod.norm
    _ = (∫ y, |k (-y)| ∂volume) * a := by
      simp_rw [hmean, abs_mul, abs_of_nonneg ha]
      rw [integral_mul_const]

end ShellRigidity
