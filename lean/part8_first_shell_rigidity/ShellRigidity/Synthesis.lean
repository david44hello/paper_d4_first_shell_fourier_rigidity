-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Values
public import ShellRigidity.Projection
public import ShellRigidity.CompactLaw
public import ShellRigidity.Sharp

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell MeasureTheory Filter FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

/-! # The field bound, the first shell and the uniform excess -/

theorem correlation_bound (hk : DLMK_Kissing4) (hb : RegularBall_OneBall) :
    UniformCorrelation :=
  correlation_of_fields (uniform_fields hk (FirstShell.UniformDispersion.base_from_ball hb))
    projection_exists projection_values

theorem first_shell (hk : DLMK_Kissing4) (hb : RegularBall_OneBall) : SharpBound :=
  sharp_of_correlation (correlation_bound hk hb)

theorem distance_excess (hk : DLMK_Kissing4) (hb : RegularBall_OneBall) : Quantitative :=
  quantitative_of_sharp (compact_law hb) (first_shell hk hb)

end ShellRigidity
