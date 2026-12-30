-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Energy
public import ShellRigidity.Torus

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell MeasureTheory Filter FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

/-! # Compact sublevels for monochromatic fields -/

def smoothKernel (k : E4 → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) k ∧ HasCompactSupport k

def regularize (k : E4 → ℝ) (f : Field) (x : E4) : ℝ :=
  ∫ y : E4, k (x-y) * f y ∂volume

def helm (k : E4 → ℝ) (x : E4) : ℝ :=
  (∑ i : Fin 4, iteratedFDeriv ℝ 2 k x (fun _ => axis i)) + 4 * Real.pi^2 * k x

def reproduces (k : E4 → ℝ) (f : Field) : Prop :=
  ∀ x, regularize k f x = f x

def InteriorKernel : Prop :=
  ∃ k : E4 → ℝ, smoothKernel k ∧ ∀ f : Field, mono f → temperate f → reproduces k f

def LevelsCompact : Prop := ∀ m : ℕ, IsCompact (level m)

def GoodClosed : Prop :=
  ∀ (B : 𝓢(E4, ℂ)) (m r : ℕ) (δ : ℝ),
    IsClosed ((Set.univ ×ˢ level m) ∩ good B r δ)

def BaseCompact : Prop := IsCompact base

def NearFailure (B : 𝓢(E4, ℂ)) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ J : Measure Sample, normalized J ∧
    Integrable (loss B) (cubeSites J) ∧ 0 ≤ᵐ[cubeSites J] loss B ∧
    (∫ a, loss B a ∂cubeSites J) < δ

end ShellRigidity
