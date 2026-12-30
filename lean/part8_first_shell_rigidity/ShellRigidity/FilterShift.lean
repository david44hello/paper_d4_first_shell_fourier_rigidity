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

theorem filtered_shift (g : Test) (X : CountingMeasure) (p t : E4) :
    filtered g (CountingMeasure.translate t X) p = filtered g X (p - t) := by
  unfold filtered
  rw [← (Equiv.addRight t).tsum_eq]
  refine tsum_congr fun q => ?_
  change 2 * (X.mult (q + t - t) : ℝ) * ((𝓕⁻ g) (p - (q + t))).re =
    2 * (X.mult q : ℝ) * ((𝓕⁻ g) (p - t - q)).re
  rw [add_sub_cancel_right, show p - (q + t) = p - t - q by abel]

theorem raw_shift (g : ℕ → Test) (X : CountingMeasure) (p t : E4) :
    raw g (CountingMeasure.translate t X) p = raw g X (p - t) := by
  simp only [raw, filtered_shift]

theorem projected_shift (g : ℕ → Test) (B : Test) (X : CountingMeasure) (p t : E4) :
    projected g B (CountingMeasure.translate t X) p = projected g B X (p - t) := by
  unfold projected smear
  refine Eq.trans ?_ (MeasureTheory.integral_sub_right_eq_self (μ := volume)
    (fun y : E4 => physical B (p - t - y) * raw g X y) t)
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [raw_shift, sub_sub_sub_cancel_right]

theorem coupled_shift (g : ℕ → Test) (B : Test) (t : E4) :
    coupled g B ∘ CountingMeasure.translate t = shift t ∘ coupled g B := by
  funext X
  have hc : Continuous (projected g B (CountingMeasure.translate t X)) ↔
      Continuous (projected g B X) := by
    have he : projected g B (CountingMeasure.translate t X) =
        projected g B X ∘ (fun p : E4 => p - t) :=
      funext fun p => projected_shift g B X p t
    rw [he]
    constructor
    · intro h
      have hadd : Continuous (fun p : E4 => p + t) :=
        continuous_id.add continuous_const
      simpa only [Function.comp_def, add_sub_cancel_right] using h.comp hadd
    · intro h
      have hsub : Continuous (fun p : E4 => p - t) :=
        continuous_id.sub continuous_const
      exact h.comp hsub
  refine Prod.ext rfl (ContinuousMap.ext fun p => ?_)
  change smoothing g B (CountingMeasure.translate t X) p = smoothing g B X (p - t)
  unfold smoothing
  by_cases h : Continuous (projected g B X)
  · rw [dif_pos (hc.mpr h), dif_pos h]
    exact projected_shift g B X p t
  · rw [dif_neg (mt hc.mp h), dif_neg h] <;> rfl

end ShellRigidity
