-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Frequencies
public import ShellRigidity.CheckerTests

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell MeasureTheory Filter FourierTransform
open scoped Classical InnerProductSpace Topology ENNReal SchwartzMap

/-- Average over translates with a Gaussian weight. -/
def heatWeight (x : E4) : ℝ := Real.exp (-Real.pi * ‖x‖ ^ 2)

def spatial (n : ℕ) (f : Field) : ℝ :=
  ∫ x : E4, heatWeight x * f ((n:ℝ) • x) ^ 2 ∂volume

def finiteSpectrum (f : Field) : Prop := ∃ V c, band V c f

def temperate (f : Field) : Prop :=
  Integrable (fun x : E4 => (1 + ‖x‖) ^ (-(6:ℤ)) * f x ^ 2) volume

end ShellRigidity
