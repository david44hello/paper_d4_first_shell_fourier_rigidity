-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import FirstShell.Defs

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell MeasureTheory Filter FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

/-! # The finite phase calculation

Count oriented vectors, so a separated family has at most 24 members.  The
weight x of a class is the absolute value of its mean character. -/

variable {H : Type} [AddCommGroup H] [Fintype H]

def pairFree (x : H → ℝ) : Prop :=
  ∀ a b, a ≠ 0 → b ≠ 0 → a ≠ b → 0 < x a → 0 < x b → x (a+b) = 0

def independentMass (x : H → ℝ) : ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a : H => a ≠ 0), x a ^ 2

structure MeanData (x : H → ℝ) : Prop where
  size : Fintype.card H ≤ 16
  twice : ∀ a : H, a + a = 0
  unit : x 0 = 1
  range : ∀ a, x a ∈ Set.Icc (0:ℝ) 1
  small : ∀ a b, x (a+b) = 0 → x a + x b ≤ 1
  sat : ∀ a b, x a = 1 → x (a+b) = x b
  bessel : pairFree x → independentMass x ≤ 1

variable {ι : Type} [Fintype ι]

def goodCount (x : H → ℝ) (l : ι → H) : Prop :=
  ∀ S : Finset ι, (∀ i ∈ S, ∀ j ∈ S, 0 < x (l i + l j)) → S.card ≤ 24

def fullGroup (x : H → ℝ) (l : ι → H) : Prop :=
  ∃ K : AddSubgroup H, (∀ a ∈ K, 0 < x a) ∧
    (Finset.univ.filter (fun i => l i ∈ K)).card = 24

def binaryConclusion (x : H → ℝ) (l : ι → H) : Prop :=
  (∑ i, x (l i) ^ 2) ≤ 24 ∧ ((24:ℝ) ≤ ∑ i, x (l i) ^ 2 → fullGroup x l)

end ShellRigidity
