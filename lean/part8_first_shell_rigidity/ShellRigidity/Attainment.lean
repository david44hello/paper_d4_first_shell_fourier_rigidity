-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ShellRigidity.Cell
public import ShellRigidity.CheckerRadii
public import ShellRigidity.D4Gap

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell MeasureTheory Filter
open scoped Classical Topology

private theorem continuous_orbit :
    Continuous (fun t : E4 => CountingMeasure.translate t CountingMeasure.d4) := by
  rw [continuous_induced_rng, continuous_pi_iff]
  rintro ⟨f, hf, hcs⟩
  change Continuous (fun t : E4 =>
    CountingMeasure.testEval f (CountingMeasure.translate t CountingMeasure.d4))
  obtain ⟨R, hR⟩ := hcs.isBounded.subset_ball (0 : E4)
  apply continuous_iff_continuousAt.mpr
  intro t
  let F (u : E4) := ∑ v ∈ CountingMeasure.d4.window (R + (‖t‖ + 1)),
      (CountingMeasure.d4.mult v : ℝ) * f (v + u)
  have hF : Continuous F := by unfold F; fun_prop
  apply hF.continuousAt.congr
  filter_upwards [continuous_norm.continuousAt.eventually
    (gt_mem_nhds (show ‖t‖ < ‖t‖ + 1 by linarith))] with u hu
  exact (testEval_moved_window CountingMeasure.d4 (LinearIsometryEquiv.refl ℝ E4) u hu.le hR).symm

theorem checker_example :
    ∃ (P : Measure CountingMeasure) (η : Measure E4),
      StationaryUnitGapLaw P ∧ IsDiffraction P η ∧ checkerboards P ∧
      shellMass η = 24 ∧ ∀ A, prescribed A → restrictedRadii η A := by
  have hg (X : CountingMeasure) (h : X.IsRigidD4) : X.TranslationBounded ∧ X.UnitGap := by
    obtain ⟨O, t, rfl⟩ := h
    have hgap := checkerboard_gap O t
    obtain ⟨C, hC⟩ := FirstShell.UnitGapBasics.gap_ball_bound
    exact ⟨⟨C, hC _ hgap⟩, hgap⟩
  obtain ⟨P, hp, hc⟩ := stationary_cell continuous_orbit.measurable hg
  obtain ⟨η, hη⟩ := FirstShell.CampbellDiffraction.diffraction_exists P hp
  exact ⟨P, η, hp, hη, hc, checker_mass P η hp hη hc,
    fun A => checker_radii P η A hp hη hc⟩

end ShellRigidity
