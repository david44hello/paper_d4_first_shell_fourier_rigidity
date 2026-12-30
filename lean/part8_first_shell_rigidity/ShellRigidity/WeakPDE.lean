-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
public import FirstShell.Defs
public import ShellRigidity.Weak
public import ShellRigidity.TestPairing
public import ShellRigidity.CompactPDE

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap
open scoped InnerProductSpace
open FourierTransform

set_option autoImplicit false

theorem weak_of_mono {f : Field} (hm : mono f) (ht : temperate f) :
    weakPDE f := by
  let ev (v : E4) : (E4 →L[ℝ] ℂ) →L[ℝ] ℂ :=
    ContinuousLinearMap.apply ℝ ℂ v
  let d : Test →L[ℝ] 𝓢(E4, E4 →L[ℝ] ℂ) := by
    apply SchwartzMap.fderivCLM
  -- Bundle lineDerivOp by evaluating the Schwartz derivative at v.
  let D (v : E4) : Test →L[ℝ] Test :=
    (SchwartzMap.postcompCLM (ev v)).comp d
  have hsecond (v : E4) (g : Test) (y : E4) :
      D v (D v g) y =
        iteratedFDeriv ℝ 2 g y (fun _ => v) := by
    have hdg : ContDiff ℝ 1 (fderiv ℝ g) :=
      g.smooth'.fderiv_right (by simp)
    have he : fderiv ℝ (D v g) y =
        (ev v).comp (fderiv ℝ (fderiv ℝ g) y) :=
      ((ev v).hasFDerivAt.comp y
        (hdg.differentiable one_ne_zero y).hasFDerivAt).fderiv
    change fderiv ℝ (D v g) y v =
      iteratedFDeriv ℝ (0 + 1 + 1) g y (fun _ => v)
    rw [he, iteratedFDeriv_succ_apply_right,
      iteratedFDeriv_succ_apply_right, iteratedFDeriv_zero_apply] <;> rfl
  let L (g : Test) : Test :=
    (∑ i : Fin 4, D (axis i) (D (axis i) g)) +
      (4 * (Real.pi : ℂ) ^ 2) • g
  have hL : Continuous L := by
    unfold L
    fun_prop
  have hL_apply (g : Test) (y : E4) :
      L g y =
        (∑ i : Fin 4, iteratedFDeriv ℝ 2 g y (fun _ => axis i)) +
          4 * (Real.pi : ℂ) ^ 2 * g y := by
    change ((∑ i : Fin 4, D (axis i) (D (axis i) g)) : Test) y +
      4 * (Real.pi : ℂ) ^ 2 * g y = _
    simp only [SchwartzMap.sum_apply, hsecond]
  have hdense : Dense {g : Test | HasCompactSupport g} := by
    apply SchwartzMap.dense_hasCompactSupport
  have hclosed : IsClosed {g : Test | integrateTest f (L g) = 0} :=
    isClosed_eq ((continuous_test ht).comp hL)
      (show Continuous (fun _ : Test => (0 : ℂ)) from continuous_const)
  have hsub : {g : Test | HasCompactSupport g} ⊆
      {g : Test | integrateTest f (L g) = 0} := by
    intro g hg
    change integrateTest f (L g) = 0
    simpa only [integrateTest, hL_apply] using compact_pde hm g hg
  intro g
  have hg : integrateTest f (L g) = 0 :=
    closure_minimal hsub hclosed (hdense g)
  simpa only [integrateTest, hL_apply] using hg

end ShellRigidity

end

end
