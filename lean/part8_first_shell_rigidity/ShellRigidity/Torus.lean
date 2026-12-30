-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import ShellRigidity.Spatial
public import ShellRigidity.SignSetup

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell MeasureTheory Filter FourierTransform
open scoped Classical InnerProductSpace Topology ENNReal SchwartzMap

/-! # Ordinary Fourier series in a basis of periods -/

variable {ι : Type} [Fintype ι]

def torusMap (z : ι → ℝ) : UnitAddTorus ι := fun i => (z i : UnitAddCircle)
def torusBox (ι : Type) : Set (ι → ℝ) := Set.univ.pi fun _ => Set.Ioc (0:ℝ) 1
def mode (m : ι → ℤ) (z : ι → ℝ) : ℂ := UnitAddTorus.mFourier (-m) (torusMap z)

def coeffAt (b : Module.Basis ι ℝ E4) (m : ι → ℤ) (g : E4 → ℝ) (y : E4) : ℂ :=
  ∫ z in torusBox ι, mode m z * (g (b.equivFun.symm z + y) : ℂ)

def direct (e : E4) (g : E4 → ℝ) (x : E4) : ℝ := fderiv ℝ g x e

def axis (i : Fin 4) : E4 := EuclideanSpace.single i (1:ℝ)

def torusFreq (b : Module.Basis ι ℝ E4) (ν : (ι → ℤ) → E4) : Prop :=
  ∀ m x, ⟪ν m, x⟫_ℝ = ∑ i, (m i : ℝ) * b.equivFun x i

def torusDesc (b : Module.Basis ι ℝ E4) (f : Field) (F : C(UnitAddTorus ι, ℂ)) : Prop :=
  ∀ z, F (torusMap z) = (f (b.equivFun.symm z) : ℂ)

end ShellRigidity
