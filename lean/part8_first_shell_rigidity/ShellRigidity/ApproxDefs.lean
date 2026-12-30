-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Weak

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell MeasureTheory Filter FourierTransform
open scoped Classical InnerProductSpace Topology ENNReal SchwartzMap

def supportedAway (g : Test) : Prop :=
  HasCompactSupport g ∧ ∀ u, ‖u‖ ≤ 1/2 → g u = 0

def radialSlope (i j : Fin 4) (u : E4) : ℝ :=
  (fderiv ℝ radialUnit u (axis i)) j

def slopeTest (g : Test) (i j : Fin 4) (u : E4) : ℂ := g u * radialSlope i j u

def fourierStep (i : Fin 4) : Prop :=
  ∀ g : Test, supportedAway g → ∃ (b : Test) (c : Fin 4 → Test),
    supportedAway b ∧ (∀ j, supportedAway (c j)) ∧ ∀ x y : E4,
      ((2 * Real.pi * y i : ℝ) * Complex.I) * (𝓕 (lifted g x)) y =
       (𝓕 (lifted b x)) y +
        ∑ j, ((2 * Real.pi * x j : ℝ) * Complex.I) * (𝓕 (lifted (c j) x)) y

def coordinateDecay (i : Fin 4) (k : ℕ) : Prop :=
  ∀ g : Test, supportedAway g → ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : E4,
    |y i| ^ k * ‖(𝓕 (lifted g x)) y‖ ≤ C * (1 + ‖x‖)^k

def cutoff (g : Test) : Prop :=
  HasCompactSupport g ∧ ∀ u : E4, ‖u‖ ≤ 2 → g u = 1

def dilate (g : Test) (R : ℝ) (u : E4) : ℂ := g (R⁻¹ • u)

def approxKernel (g : Test) (x : E4) (R : ℝ) (y : E4) : ℂ :=
  ((R^4 : ℝ) : ℂ) * (𝓕 g) (R • (y-x))

end ShellRigidity
