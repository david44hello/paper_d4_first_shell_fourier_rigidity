-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import FirstShell.Defs
public import ShellRigidity.Claims

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem local_finiteness : LocalFiniteness := by
  intro P η _ hη
  refine ⟨fun K hK => ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E4)
  let b : ContDiffBump (0 : E4) :=
    ⟨max R 1, max R 1 + 1, lt_of_lt_of_le one_pos (le_max_right _ _),
      lt_add_of_pos_right _ one_pos⟩
  have hsub : K ⊆ Metric.closedBall (0 : E4) b.rIn :=
    hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 1))
  let f : 𝓢(E4, ℂ) :=
    (b.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp b.contDiff)
  have hone : IntegrableOn (fun _ : E4 => (1 : ℂ)) K η := by
    refine ((hη f).1.integrableOn (s := K)).congr_fun ?_ hK.measurableSet
    intro ξ hξ
    change (b ξ : ℂ) = 1
    rw [b.one_of_mem_closedBall (hsub hξ), Complex.ofReal_one]
  exact ((integrableOn_const_iff (C := (1 : ℂ))).mp hone).resolve_left
    (fun h => one_ne_zero (enorm_eq_zero.mp h))

end ShellRigidity
