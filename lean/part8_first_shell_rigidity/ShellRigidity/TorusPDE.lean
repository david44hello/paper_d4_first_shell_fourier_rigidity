-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Torus

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap
open scoped InnerProductSpace

set_option autoImplicit false

variable {ι : Type} [Fintype ι]

theorem integrated_pde (b : Module.Basis ι ℝ E4) (m : ι → ℤ) {f : Field}
    (hm : mono f) :
    (∑ i : Fin 4, coeffAt b m (direct (axis i) (direct (axis i) f)) 0) +
      4 * (Real.pi : ℂ)^2 * coeffAt b m f 0 = 0 := by
  have hDf : ContDiff ℝ 1 (fderiv ℝ f) :=
    hm.1.fderiv_right (by simp)
  let ev (e : E4) : (E4 →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ e
  have hcont (e : E4) : Continuous (direct e (direct e f)) := by
    have hD : ContDiff ℝ 1 (direct e f) :=
      (ev e).contDiff.comp hDf
    have hDD : ContDiff ℝ 0 (fderiv ℝ (direct e f)) :=
      hD.fderiv_right (by simp)
    exact (ev e).continuous.comp hDD.continuous
  have hsecond (e x : E4) :
      direct e (direct e f) x =
        iteratedFDeriv ℝ 2 f x (fun _ => e) := by
    have he : fderiv ℝ (direct e f) x =
        (ev e).comp (fderiv ℝ (fderiv ℝ f) x) :=
      ((ev e).hasFDerivAt.comp x
        (hDf.differentiable one_ne_zero x).hasFDerivAt).fderiv
    change fderiv ℝ (direct e f) x e =
      iteratedFDeriv ℝ (0 + 1 + 1) f x (fun _ => e)
    rw [he, iteratedFDeriv_succ_apply_right,
      iteratedFDeriv_succ_apply_right, iteratedFDeriv_zero_apply] <;> rfl
  have hpde (x : E4) :
      (∑ i : Fin 4, (direct (axis i) (direct (axis i) f) x : ℂ)) +
        4 * (Real.pi : ℂ)^2 * (f x : ℂ) = 0 := by
    simp_rw [hsecond]
    have h := congrArg Complex.ofReal (hm.2 x)
    simp only [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_zero,
      show ((4 : ℝ) : ℂ) = 4 by norm_num] at h
    exact h
  have hq : Continuous (torusMap (ι := ι)) :=
    continuous_pi fun i =>
      QuotientAddGroup.continuous_mk.comp (continuous_apply i)
  have hmode : Continuous (mode m) :=
    (UnitAddTorus.mFourier (-m)).continuous.comp hq
  have hb : Continuous (fun z : ι → ℝ => b.equivFun.symm z) :=
    b.equivFun.symm.toLinearMap.continuous_of_finiteDimensional
  have hbox : torusBox ι ⊆ Set.Icc (0 : ι → ℝ) 1 := by
    intro z hz
    have hi (i : ι) : 0 < z i ∧ z i ≤ 1 :=
      hz i (Set.mem_univ i)
    exact ⟨fun i => (hi i).1.le, fun i => (hi i).2⟩
  let U (i : Fin 4) (z : ι → ℝ) : ℂ :=
    mode m z * (direct (axis i) (direct (axis i) f) (b.equivFun.symm z) : ℂ)
  have hU (i : Fin 4) : IntegrableOn (U i) (torusBox ι) volume := by
    have hc : Continuous (U i) :=
      hmode.mul (Complex.ofRealCLM.continuous.comp ((hcont (axis i)).comp hb))
    have hi : IntegrableOn (U i) (Set.Icc (0 : ι → ℝ) 1) volume :=
      hc.continuousOn.integrableOn_compact isCompact_Icc
    exact hi.mono_set hbox
  have hsum :
      (∫ z in torusBox ι, ∑ i : Fin 4, U i z) =
        ∑ i : Fin 4, ∫ z in torusBox ι, U i z := by
    apply integral_finsetSum
    intro i _
    exact hU i
  have hpoint (z : ι → ℝ) :
      (∑ i : Fin 4, U i z) =
        -(4 * (Real.pi : ℂ)^2 *
          (mode m z * (f (b.equivFun.symm z) : ℂ))) := by
    apply eq_neg_of_add_eq_zero_left
    dsimp only [U]
    rw [← Finset.mul_sum, mul_left_comm (4 * (Real.pi : ℂ)^2) (mode m z),
      ← mul_add, hpde, mul_zero]
  unfold coeffAt
  simp only [add_zero]
  change (∑ i : Fin 4, ∫ z in torusBox ι, U i z) +
    4 * (Real.pi : ℂ)^2 *
      (∫ z in torusBox ι, mode m z * (f (b.equivFun.symm z) : ℂ)) = 0
  rw [← hsum]
  simp_rw [hpoint]
  rw [integral_neg, integral_const_mul, neg_add_cancel]

end ShellRigidity

end

end
