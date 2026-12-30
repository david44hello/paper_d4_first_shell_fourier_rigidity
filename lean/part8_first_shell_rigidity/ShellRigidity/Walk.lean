-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Kernels

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell MeasureTheory Filter FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

/-! # Rows of the Chebyshev expansion under multiplication by twice the variable -/

def delta (j n : ℕ) : ℝ := if n = j then 1 else 0

def walk : ℕ → ℕ → ℕ → ℝ
  | 0, j, n => delta j n
  | m+1, 0, n => walk m 1 n
  | m+1, j+1, n => walk m (j+2) n + walk m j n

def evenCoeff (e : ℝ) (n : ℕ) : ℝ :=
  delta 0 n + (2 * (1-e)) * delta 2 n + (1-e) * delta 4 n + e * delta 10 n

def oddRow (u v w z : ℝ) (k n : ℕ) : ℝ :=
  u * walk (2*k) 1 n + v * walk (2*k) 3 n + w * walk (2*k) 5 n + z * walk (2*k) 9 n

def taylor (c : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-c) * ((c / 4) ^ k / (Nat.factorial k : ℝ))

def kernelMatrix (e u v w z c : ℝ) (k n : ℕ) : ℝ :=
  delta 0 k * evenCoeff e n + taylor c k * oddRow u v w z k n

def kernelEval (e u v w z c : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  delta 0 k * evenPart e t + taylor c k * ((2*t) ^ (2*k) * oddPart u v w z t)

end ShellRigidity
