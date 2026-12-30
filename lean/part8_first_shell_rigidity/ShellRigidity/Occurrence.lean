-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import FirstShell.Proofs.UnitGapBasics
public import D4GaussianOptimality.Statements

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell MeasureTheory Filter FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

/-- For a simple counting measure, enumerate exactly its sites. -/
def enumerate (X : CountingMeasure) : FourierGaps.Config where
  Site := {p : E4 // X.mult p ≠ 0}
  pos p := p.1
  finite r := by
    refine ((X.finite_support r).preimage (f := fun p : {p // X.mult p ≠ 0} => p.val)
      Subtype.val_injective.injOn).subset ?_
    exact fun p hp => ⟨hp,p.property⟩

theorem multiplicity_one {X : CountingMeasure} (hs : X.Simple) {p : E4}
    (hp : X.mult p ≠ 0) : X.mult p = 1 := by
  have := hs p
  omega

end ShellRigidity
