-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.ProbeLimit
public import ShellRigidity.PairChecker
public import ShellRigidity.ShellPoisson
public import ShellRigidity.CubeCount
public import ShellRigidity.LocalFinite

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell MeasureTheory Filter FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

/-- For shell tests, Poisson summation gives 12 at every checkerboard site in every orientation.
Only the expected number of sites in the unit cube remains to be averaged. -/
theorem checker_mass : CheckerMass := by
  intro P η hp hη hc
  letI : IsFiniteMeasureOnCompacts η := local_finiteness P η hp hη
  apply shell_probe
  intro f hf
  obtain ⟨hi, havg⟩ := cube_mean hp
  rw [(hη f).2.2, pair_bind (f := 𝓕 f) (hη f).2.1]
  have hpair : (∫ X, (∫ x, (𝓕 f) x ∂pairDiffMeasure X) ∂P) =
      ∫ X, (cubeCount X : ℂ) * 12 ∂P := by
    apply integral_congr_ae
    filter_upwards [hc] with X hx
    obtain ⟨O,t,hX⟩ := hx
    exact (pair_checker O t X hX (𝓕 f)).trans (by rw [poisson_test f hf O])
  rw [hpair, integral_mul_const, integral_complex_ofReal, havg]
  norm_num

end ShellRigidity
