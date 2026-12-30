-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.ProjectionSetup

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell MeasureTheory Filter FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

def multiplyTest (B g : Test) : Test :=
  if h : HasCompactSupport (fun ξ => B ξ * g ξ) then
    h.toSchwartzMap (B.smooth'.mul g.smooth') else 0

theorem multiply_eval {B g : Test} (h : probe B) (ξ : E4) :
    multiplyTest B g ξ = B ξ * g ξ := by
  have hs : HasCompactSupport (fun x => B x * g x) := h.1.mul_right
  unfold multiplyTest
  rw [dif_pos hs]
  rfl

theorem multiply_probe {B g : Test} (hb : probe B) (hg : probe g) :
    probe (multiplyTest B g) := by
  have he : (multiplyTest B g : E4 → ℂ) = fun ξ => B ξ * g ξ :=
    funext (multiply_eval hb)
  constructor
  · rw [he]
    exact hb.1.mul_right
  · intro ξ
    simp [multiply_eval hb, (hb.2 ξ).1, (hb.2 ξ).2, (hg.2 ξ).1, (hg.2 ξ).2, Complex.mul_im]

end ShellRigidity
