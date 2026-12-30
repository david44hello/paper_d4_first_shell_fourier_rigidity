-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Definitions

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell MeasureTheory Filter FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

/-! # Kernels for prescribed sets of squared radii -/

def qPoly (x : ℝ) := x^3 - 8*x^2 + 20*x - 15
def pPoly (x : ℝ) := x^3 - 7*x^2 + 14*x - 6

def evenPart (e t : ℝ) : ℝ :=
  (1-e) * (1 + 2 * cheb 2 t + cheb 4 t) + e * (1 + cheb 10 t)

def oddPart (u v w z t : ℝ) : ℝ :=
  u * cheb 1 t + v * cheb 3 t + w * cheb 5 t + z * cheb 9 t

def candidate (e u v w z c t : ℝ) : ℝ :=
  evenPart e t + oddPart u v w z t * Real.exp (c * (t^2 - 1))

def valid (e u v w z : ℝ) : Prop :=
  0 ≤ e ∧ e < 1 ∧ 0 < u ∧ 0 ≤ v ∧ 0 ≤ w ∧ 0 ≤ z ∧
    2*u + 4*v + 6*w + 10*z = 12

def vanishing (A : Set ℝ) : Prop :=
  ∃ e u v w z c, valid e u v w z ∧ 0 < c ∧
    ∀ s ∈ A, candidate e u v w z c (1 - s/2) = 0

def eParam (a : ℝ) := 1 / (1 - qPoly a)
def lowScale (a : ℝ) := 2 / (2 - pPoly a)
def highScale (a : ℝ) := 2 / (4 - a)
def lowOdd (a : ℝ) := oddPart ((1-pPoly a)*lowScale a) (-pPoly a*lowScale a) 0 (lowScale a)
def highOdd (a : ℝ) := oddPart ((3-a)*highScale a) ((3-a)*highScale a) (highScale a) 0

/-- The exact interpolation equation on the closed interval and the two
inequalities needed to pick the positive exponent. -/
def interpolationData (a d u v w z : ℝ) : Prop :=
  valid (eParam a) u v w z ∧
    (∀ t : ℝ, 4*t^2 = 0 ∨ 4*t^2 = 1 ∨ 4*t^2 = a →
      evenPart (eParam a) t = 0 ∧ oddPart u v w z t = 0) ∧
    (1 < d → d < 4 → 0 < evenPart (eParam a) (Real.sqrt d/2) ∧
      evenPart (eParam a) (Real.sqrt d/2) < oddPart u v w z (Real.sqrt d/2))

end ShellRigidity
