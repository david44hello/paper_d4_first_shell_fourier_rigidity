-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import BallRigidity.Exact
public import ShellRigidity.Kissing24
public import ShellRigidity.OccurrenceLaw
public import ShellRigidity.OccurrenceWindow
public import ShellRigidity.OccurrenceRigid

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell MeasureTheory Filter FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

/-! # The one-ball theorem for counting measures -/

theorem regular_ball (hk : D4GaussianOptimality.DLMK_Kissing24) :
    RegularBall_OneBall := by
  obtain ⟨e,r,he,_,hr,_,hb⟩ := BallRigidity.one_regular_ball hk
  refine ⟨e,r,he,hr,?_⟩
  rintro X ht hx ⟨p,hw⟩
  have hs := FirstShell.UnitGapBasics.unitGap_simple ht hx
  exact enumerate_rigid hs (hb (enumerate X) (enumerate_bounded ht)
    (enumerate_gap hs hx) ⟨p,enumerate_window hs hw⟩)

end ShellRigidity
