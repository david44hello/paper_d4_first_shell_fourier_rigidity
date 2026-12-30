-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Consequences
public import Cell.Recognition
public import Cell.Regular
public import Cell.Density
public import Cell.Interpolation
public import Cell.CentralPeak
public import Cell.Transfer

@[expose] public section
noncomputable section
namespace Cell
open MeasureTheory Metric Filter Set FourierTransform
open scoped ENNReal Topology RealInnerProductSpace Classical

/-- Test the gap at every translate with a normalized nonnegative Fourier transform. -/
theorem uniform_density : UniformDensity :=
  uniformDensity_of_integral_fourier_norm Gap.integral_fourier_norm

/-- Every autocorrelation limit at the specified density has a normalized
positive Fourier partner satisfying the hypotheses of Theorem 1. -/
theorem diffraction_existence : DiffractionExistence :=
  diffraction_exists finite_diffraction central_peak

theorem pair_and_support : PairAndSupport :=
  pair_support diffraction_existence testTransfer

/-- Local recognition via a band-limited interpolator for the checkerboard. -/
theorem patch_recognition : PatchRecognition := by
  obtain ⟨f,h⟩ := interpolation
  exact recognition_of_patchMass (Recognition.patch_of_cardinal (f := f) h)

/-- The part of Theorem 2 that does not require rigidity or the stability estimate. -/
theorem diffraction_limits :
    ClusterExistence ∧ DiffractionExistence ∧ PairAndSupport ∧ UniformDensity :=
  ⟨clusterExistence, diffraction_existence, pair_and_support, uniform_density⟩

/-- Theorem 2 from (1) and Part II, Theorem 2 of *One regular ball forces
global rigidity at a Fourier gap in four dimensions*, version 3.00. -/
theorem theorem_two_of_stability (hs : Stability) (hball : OneBall) : TheoremTwo :=
  from_diffraction_estimates hs finite_diffraction central_peak testTransfer
    uniform_density gapCount patch_recognition hball

end Cell
