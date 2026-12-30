-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.VagueBase
public import ShellRigidity.SchwartzToVague

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell MeasureTheory Filter FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

theorem compact_law (hB : RegularBall_OneBall) : CompactDiffractions := by
  intro P η hp
  obtain ⟨Q,ν,φ,hq,hφ,ht⟩ := FirstShell.UniformDispersion.compact_schwartz hB P η hp
  exact ⟨Q,ν,φ,hq,hφ,schwartz_vague (P := P ∘ φ) (fun n => hp _) hq ht⟩

end ShellRigidity
