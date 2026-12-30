-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Energy
public import ShellRigidity.Torus

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell MeasureTheory Filter FourierTransform
open scoped Classical InnerProductSpace Topology ENNReal SchwartzMap

/-! # Testing the Helmholtz equation in the Schwartz space -/

abbrev Test := 𝓢(E4, ℂ)

def integrateTest (f : Field) (g : Test) : ℂ :=
  ∫ y : E4, (f y : ℂ) * g y ∂volume

def spec (f : Field) (g : Test) : ℂ := integrateTest f (𝓕 g)

def sphereEq (f : Field) : Prop :=
  ∀ (g k : Test), (∀ u, k u = (1 - (‖u‖:ℂ)^2) * g u) → spec f k = 0

def annular (χ : Test) : Prop :=
  HasCompactSupport χ ∧ (∀ u, ‖u‖ ≤ 1/2 → χ u = 0) ∧
    ∀ᶠ u in 𝓝ˢ (Metric.sphere (0:E4) 1), χ u = 1

def radialUnit (u : E4) := ‖u‖⁻¹ • u

def lifted (χ : Test) (x u : E4) : ℂ := χ u * phase (radialUnit u) x

def translated (g : Test) (x u : E4) : ℂ := g u * phase u x

def spectralIntegral (f : Field) (g : E4 → ℂ) : ℂ :=
  ∫ y : E4, (f y : ℂ) * (𝓕 g) y ∂volume

def spectralTail (n : ℕ) (f : Field) (g : E4 → ℂ) : ℂ :=
  ∫ y in Metric.closedBall (0:E4) (n:ℝ), (f y : ℂ) * (𝓕 g) y ∂volume

def annularBound (χ : Test) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : E4, ‖(𝓕 (lifted χ x)) y‖ ≤ C * (1+‖x‖)^6 * decayWeight y

def weakPDE (f : Field) : Prop :=
  ∀ g : Test, ∫ y : E4, (f y : ℂ) *
    ((∑ i : Fin 4, iteratedFDeriv ℝ 2 g y (fun _ => axis i)) +
      4 * (Real.pi : ℂ) ^ 2 * g y) ∂volume = 0

def polynomialBound (f : Field) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E4, |f x| ≤ C * (1 + ‖x‖) ^ 6

end ShellRigidity
