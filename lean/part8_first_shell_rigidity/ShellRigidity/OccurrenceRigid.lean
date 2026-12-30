-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import FirstShell.Defs
public import ShellRigidity.Occurrence

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem enumerate_rigid {X : CountingMeasure} (hs : X.Simple)
    (hr : (enumerate X).Rigid) : X.IsRigidD4 := by
  change ∃ (g : E4 ≃ᵢ E4)
      (e : {p : E4 // X.mult p ≠ 0} ≃ FirstShell.D4),
      ∀ i : {p : E4 // X.mult p ≠ 0}, i.val = g (e i).val at hr
  obtain ⟨g, e, hpos⟩ := hr
  let A := IsometryEquiv.toRealAffineIsometryEquiv g
  let O : E4 ≃ₗᵢ[ℝ] E4 := A.linearIsometryEquiv
  have hO (x : E4) : g x - g 0 = O x := by
    apply sub_eq_iff_eq_add.mpr
    have h : g (x + 0) = O x + g 0 :=
      A.toAffineEquiv.toAffineMap.map_vadd _ _
    simpa only [add_zero] using h
  refine ⟨O, g 0, ?_⟩
  apply CountingMeasure.ext
  funext p
  obtain ⟨x, rfl⟩ := g.surjective p
  change X.mult (g x) =
    if O.symm (g x - g 0) ∈ FirstShell.D4 then 1 else 0
  rw [hO x, O.symm_apply_apply]
  by_cases hx : x ∈ FirstShell.D4
  · rw [if_pos hx]
    apply multiplicity_one hs
    obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
    have hi' : i.val = g x := by
      rw [hpos i, hi]
    rw [← hi']
    exact i.property
  · rw [if_neg hx]
    by_contra hp
    let i : {p : E4 // X.mult p ≠ 0} := ⟨g x, hp⟩
    have hi : x = (e i).val := g.injective (hpos i)
    apply hx
    rw [hi]
    exact (e i).property

end ShellRigidity
