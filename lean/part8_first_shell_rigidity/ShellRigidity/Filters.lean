-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.CheckerTests
public import ShellRigidity.LocalFinite

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell MeasureTheory Filter FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

/-! # Averaging a smooth spectral multiplier over the sites -/

open FirstShell.CampbellDiffraction

def probe (g : 𝓢(E4, ℂ)) : Prop :=
  HasCompactSupport g ∧ ∀ ξ, g (-ξ) = g ξ ∧ (g ξ).im = 0

def profile (g : 𝓢(E4, ℂ)) (p : E4) : ℝ := 2 * ((𝓕 g) p).re

def pairFn (f : E4 → ℝ) (px : E4 × E4) : ℝ := f px.1 * f (px.1 - px.2)

def aggregate (f : E4 → ℝ) (X : CountingMeasure) : ℝ :=
  ∑' p : E4, (X.mult p : ℝ) * f p

def sampleSum (g : 𝓢(E4, ℂ)) (X : CountingMeasure) : ℝ :=
  ∑' p : E4, if p ∈ unitCube then 2 * (X.mult p : ℝ) * filtered g X p else 0

def SpectralIsometry : Prop :=
  ∀ (P : Measure CountingMeasure) (η : Measure E4) (g : 𝓢(E4, ℂ)),
    StationaryUnitGapLaw P → IsDiffraction P η → probe g →
      Integrable (fun X => filtered g X 0 ^ 2) P ∧
      (∫ X, filtered g X 0 ^ 2 ∂P) = ∫ ξ, ‖g ξ‖ ^ 2 ∂η

def SpectralMean : Prop :=
  ∀ (P : Measure CountingMeasure) (η : Measure E4) (g : 𝓢(E4, ℂ)),
    StationaryUnitGapLaw P → IsDiffraction P η → probe g →
      Integrable (sampleSum g) P ∧ (∫ X, sampleSum g X ∂P) = ∫ ξ, (g ξ).re ∂η

def sameOnGap (g : 𝓢(E4, ℂ)) : Prop := ∀ ξ ∉ Metric.ball (0:E4) 1, g ξ = 0

end ShellRigidity
