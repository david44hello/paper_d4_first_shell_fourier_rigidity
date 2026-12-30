-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Filters
public import ShellRigidity.Isometry
public import ShellRigidity.ProbeConstant
public import ShellRigidity.Normalize
public import ShellRigidity.FilterOps

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FirstShell.UnitGapBasics FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem filter_distance {P : Measure CountingMeasure} {η : Measure E4}
    {g f : 𝓢(E4, ℂ)} (hp : StationaryUnitGapLaw P) (hη : IsDiffraction P η)
    (hg : probe g) (hf : probe f) :
    Integrable (fun X => (filtered g X 0 - filtered f X 0) ^ 2) P ∧
    (∫ X, (filtered g X 0 - filtered f X 0) ^ 2 ∂P) =
      ∫ ξ, ‖g ξ - f ξ‖ ^ 2 ∂η := by
  obtain ⟨hi, he⟩ := spectral_isometry P η (g - f) hp hη (probe_sub hg hf)
  have hsub : (fun X => filtered (g - f) X 0 ^ 2) =ᵐ[P]
      fun X => (filtered g X 0 - filtered f X 0) ^ 2 :=
    hp.2.1.mono fun X hX =>
      congrArg (fun r : ℝ => r ^ 2) (filter_sub hX.1 hX.2 hg hf)
  exact ⟨hi.congr hsub, (integral_congr_ae hsub).symm.trans he⟩

theorem joint_distance {P : Measure CountingMeasure} {η : Measure E4}
    {J : Measure Sample} {g f : 𝓢(E4, ℂ)}
    (hp : StationaryUnitGapLaw P) (hη : IsDiffraction P η)
    (hj : joint P J) (hg : probe g) (hf : probe f) :
    Integrable (fun ω : Sample => (filtered g ω.1 0 - filtered f ω.1 0) ^ 2) J ∧
    (∫ ω, (filtered g ω.1 0 - filtered f ω.1 0) ^ 2 ∂J) =
      ∫ ξ, ‖g ξ - f ξ‖ ^ 2 ∂η := by
  obtain ⟨hi, he⟩ := filter_distance hp hη hg hf
  rw [← hj.2.1] at hi he
  have hm : AEMeasurable (Prod.fst : Sample → CountingMeasure) J :=
    measurable_fst.aemeasurable
  exact ⟨(integrable_map_measure hi.aestronglyMeasurable hm).mp hi,
    (integral_map hm hi.aestronglyMeasurable).symm.trans he⟩

end ShellRigidity
