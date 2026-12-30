-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.FilterOps
public import ShellRigidity.Spatial

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell MeasureTheory Filter FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

/-! # The law seen at sites -/

open FirstShell.CampbellDiffraction

abbrev Marked := Sample × E4

def tagged (ω : Sample) : Measure Marked :=
  ((2 : ℝ≥0∞) • countingMeasureOf ω.1).map (Prod.mk ω)

def sites (J : Measure Sample) : Measure Marked := J.bind tagged

def cubeSites (J : Measure Sample) : Measure Marked :=
  (sites J).restrict (Prod.snd ⁻¹' unitCube)

def move (t : E4) (a : Marked) : Marked := (shift t a.1, a.2 + t)

def siteValue (a : Marked) : ℝ := a.1.2 a.2

def actual (a : Marked) : Prop := a.1.1.mult a.2 ≠ 0

def localSignal (B : 𝓢(E4, ℂ)) (r : ℝ → ℝ) (a : Marked) : ℝ :=
  ∫ z : E4, ((𝓕⁻ B) (z - a.2)).re * r (a.1.2 z) ∂volume

def localSquare (B : 𝓢(E4, ℂ)) := localSignal B (fun x => x ^ 2)

def transportTest (B : 𝓢(E4, ℂ)) (r : ℝ → ℝ) (a : Marked) (z : E4) : ℝ :=
  if a.2 ∈ unitCube then ((𝓕⁻ B) (z-a.2)).re * r (a.1.2 z) else 0

def originTest (B : 𝓢(E4, ℂ)) (r : ℝ → ℝ) (a : Marked) (z : E4) : ℝ :=
  if a.2 + z ∈ unitCube then ((𝓕⁻ B) (-a.2)).re * r (a.1.2 0) else 0

def Transport : Prop :=
  ∀ {P : Measure CountingMeasure} {J : Measure Sample} (B : 𝓢(E4, ℂ)) (r : ℝ → ℝ),
    StationaryUnitGapLaw P → joint P J → Continuous r → Integrable (fun ω => r (ω.2 0)) J →
    Integrable (localSignal B r) (cubeSites J) ∧
    Integrable (fun ω => filtered B ω.1 0 * r (ω.2 0)) J ∧
    (∫ a, localSignal B r a ∂cubeSites J) = ∫ ω, filtered B ω.1 0 * r (ω.2 0) ∂J

end ShellRigidity
