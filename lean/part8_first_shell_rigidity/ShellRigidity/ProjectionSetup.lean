-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Weak
public import ShellRigidity.FilterDistance
public import ShellRigidity.ProjectionInt
public import ShellRigidity.WeightMass

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell MeasureTheory Filter FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

/-! # Construction of the spectral projection on a symmetric Borel set -/

def fast (η : Measure E4) (S K : Set E4) (g : ℕ → Test) : Prop :=
  IsCompact K ∧ (∀ n, tsupport (g n) ⊆ K ∧ probe (g n)) ∧
    (∀ n, Integrable (fun ξ => ‖g n ξ - S.indicator (fun _ => (1:ℂ)) ξ‖ ^ 2) η) ∧
    ∀ n : ℕ, (∫ ξ, ‖g n ξ - S.indicator (fun _ => (1:ℂ)) ξ‖ ^ 2 ∂η) ≤ (1/4:ℝ)^n

def raw (g : ℕ → Test) (X : CountingMeasure) (y : E4) : ℝ :=
  filtered (g 0) X y + ∑' n : ℕ, (filtered (g (n+1)) X y - filtered (g n) X y)

def weightOK (u : E4 → ℝ) := Integrable (fun y => |u y| * decayWeight y) volume

def smear (k u : E4 → ℝ) (x : E4) : ℝ :=
  ∫ y, k (x-y) * u y ∂volume

def physical (B : Test) (p : E4) : ℝ := ((𝓕⁻ B) p).re

def convergesMS {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (u : ℕ → Ω → ℝ) (v : Ω → ℝ) : Prop :=
  (∀ n, Integrable (fun X => (u n X - v X)^2) P) ∧
    Tendsto (fun n => ∫ X, (u n X - v X)^2 ∂P) atTop (𝓝 0)

def filterAt (g : ℕ → Test) (p : E4) (n : ℕ) (X : CountingMeasure) : ℝ :=
  filtered (g n) X p

def projected (g : ℕ → Test) (B : Test) (X : CountingMeasure) (p : E4) : ℝ :=
  smear (physical B) (raw g X) p

def smoothing (g : ℕ → Test) (B : Test) (X : CountingMeasure) : Field :=
  if h : Continuous (projected g B X) then ⟨projected g B X,h⟩ else 0

def coupled (g : ℕ → Test) (B : Test) (X : CountingMeasure) : Sample := (X, smoothing g B X)

def smoothBand (K : Set E4) (B : Test) : Prop := probe B ∧ ∀ ξ ∈ K, B ξ = 1

def zeroBand (B : Test) : Prop := probe B ∧ ∀ ξ, ‖ξ‖ = 1 → B ξ = 0

end ShellRigidity
