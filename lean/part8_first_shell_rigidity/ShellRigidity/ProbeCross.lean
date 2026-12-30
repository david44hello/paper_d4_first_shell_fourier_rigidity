-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Filters
public import ShellRigidity.Isometry
public import ShellRigidity.ProbeConstant
public import ShellRigidity.Normalize
public import ShellRigidity.FilterOps
public import ShellRigidity.FilterDistance
public import ShellRigidity.ProjectionMoment

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FirstShell.UnitGapBasics FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem filtered_cross {P : Measure CountingMeasure} {η : Measure E4}
    (hp : StationaryUnitGapLaw P) (hη : IsDiffraction P η)
    {B g : 𝓢(E4, ℂ)} (hb : probe B) (hg : probe g)
    (hone : ∀ ξ ∈ tsupport g, B ξ = 1) :
    Integrable (fun X => filtered B X 0 * filtered g X 0) P ∧
    (∫ X, filtered B X 0 * filtered g X 0 ∂P) = ∫ ξ, (g ξ).re ∂η := by
  obtain ⟨iB, eB⟩ := spectral_isometry P η B hp hη hb
  obtain ⟨ig, eg⟩ := spectral_isometry P η g hp hη hg
  obtain ⟨idiff, ediff⟩ := filter_distance hp hη hb hg
  haveI : IsFiniteMeasureOnCompacts η := local_finiteness P η hp hη
  have hi (u : 𝓢(E4, ℂ)) (hu : probe u) :
      Integrable (fun ξ => ‖u ξ‖ ^ 2) η := by
    have cs := hu.1.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)
    exact (show Continuous (fun z : ℂ => ‖z‖ ^ 2) by fun_prop).comp
      u.continuous |>.integrable_of_hasCompactSupport cs
  have isumP : Integrable
      (fun X => filtered B X 0 ^ 2 + filtered g X 0 ^ 2) P :=
    iB.add ig
  have isumη : Integrable (fun ξ => ‖B ξ‖ ^ 2 + ‖g ξ‖ ^ 2) η :=
    (hi B hb).add (hi g hg)
  have idiffη : Integrable (fun ξ => ‖B ξ - g ξ‖ ^ 2) η :=
    hi (B - g) (probe_sub hb hg)
  have hprod (X : CountingMeasure) :
      filtered B X 0 * filtered g X 0 =
        (1 / 2 : ℝ) * (filtered B X 0 ^ 2 + filtered g X 0 ^ 2 -
          (filtered B X 0 - filtered g X 0) ^ 2) := by
    ring
  have hfreq (ξ : E4) :
      (1 / 2 : ℝ) * (‖B ξ‖ ^ 2 + ‖g ξ‖ ^ 2 - ‖B ξ - g ξ‖ ^ 2) =
        (g ξ).re := by
    by_cases hξ : g ξ = 0
    · simp [hξ]
    rw [hone ξ (subset_tsupport g hξ)]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    ring
  simp_rw [hprod]
  refine ⟨(isumP.sub idiff).const_mul (1 / 2 : ℝ), ?_⟩
  rw [integral_const_mul, integral_sub isumP idiff, integral_add iB ig,
    eB, eg, ediff, ← integral_add (hi B hb) (hi g hg),
    ← integral_sub isumη idiffη, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall hfreq)

end ShellRigidity
