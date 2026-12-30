-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Weak

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap
open scoped InnerProductSpace
open FourierTransform

set_option autoImplicit false

theorem sphere_of_weak {f : Field} (hw : weakPDE f) : sphereEq f := by
  intro g k hk
  let c : ℂ := 4 * (Real.pi : ℂ) ^ 2
  let D (m : E4) (h : Test) : Test :=
    -(2 * π * Complex.I) •
      SchwartzMap.smulLeftCLM ℂ (fun u : E4 => ⟪u, m⟫_ℝ) h
  have hfirst (m : E4) (h : Test) (y : E4) :
      fderiv ℝ ⇑(𝓕 h : Test) y m = (𝓕 (D m h)) y := by
    unfold D
    rw [← SchwartzMap.lineDerivOp_fourier_eq] <;> rfl
  have hsecond (m y : E4) :
      iteratedFDeriv ℝ 2 ⇑(𝓕 g : Test) y (fun _ => m) =
        (𝓕 (D m (D m g))) y := by
    have hDf : ContDiff ℝ 1 (fderiv ℝ ⇑(𝓕 g : Test)) :=
      (𝓕 g).smooth'.fderiv_right (by simp)
    let ev : (E4 →L[ℝ] ℂ) →L[ℝ] ℂ :=
      ContinuousLinearMap.apply ℝ ℂ m
    have he : fderiv ℝ (fun x : E4 => fderiv ℝ ⇑(𝓕 g : Test) x m) y =
        ev.comp (fderiv ℝ (fderiv ℝ ⇑(𝓕 g : Test)) y) :=
      (ev.hasFDerivAt.comp y
        (hDf.differentiable one_ne_zero y).hasFDerivAt).fderiv
    have hfun : (fun x : E4 => fderiv ℝ ⇑(𝓕 g : Test) x m) =
        ⇑(𝓕 (D m g) : Test) :=
      funext (hfirst m g)
    rw [← hfirst m (D m g) y, ← hfun, he]
    change iteratedFDeriv ℝ (0 + 1 + 1) ⇑(𝓕 g : Test) y (fun _ => m) = _
    rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_succ_apply_right,
      iteratedFDeriv_zero_apply] <;> rfl
  have hsq : (-(2 * π * Complex.I)) ^ 2 = -c := by
    rw [neg_sq, mul_pow, Complex.I_sq]
    norm_num [c] <;> ring
  let q (i : Fin 4) : Test := D (axis i) (D (axis i) g)
  have hq (i : Fin 4) (u : E4) :
      q i u = -c * (⟪u, axis i⟫_ℝ : ℂ) ^ 2 * g u := by
    have ht : Function.HasTemperateGrowth
        (fun x : E4 => ⟪x, axis i⟫_ℝ) := by
      have he : (fun x : E4 => ⟪x, axis i⟫_ℝ) =
          (fun x : E4 => ⟪axis i, x⟫_ℝ) :=
        funext fun _ => real_inner_comm _ _
      rw [he]
      exact Function.hasTemperateGrowth_inner_right (axis i)
    simp only [q, D, SchwartzMap.smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply ht, Complex.real_smul, smul_eq_mul]
    rw [← hsq]
    ring
  have hsymbol : (∑ i : Fin 4, q i) + c • g = c • k := by
    ext u : 1
    have hs : ∑ i : Fin 4, ⟪u, axis i⟫_ℝ ^ 2 = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [axis, EuclideanSpace.inner_single_right, Real.norm_eq_abs, sq_abs]
    have hc : ∑ i : Fin 4, (⟪u, axis i⟫_ℝ : ℂ) ^ 2 =
        (‖u‖ : ℂ) ^ 2 := by
      exact_mod_cast hs
    change (∑ i : Fin 4, q i) u + c * g u = c * k u
    simp only [SchwartzMap.sum_apply, hq, hk]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hc]
    ring
  have hFourier : (∑ i : Fin 4, 𝓕 (q i)) + c • (𝓕 g) =
      c • (𝓕 k) := by
    let T : Test →L[ℂ] Test := SchwartzMap.fourierTransformCLM ℂ
    have h := congrArg T hsymbol
    rw [map_add, map_sum, map_smul, map_smul] at h
    exact h
  have hpde (y : E4) :
      (∑ i : Fin 4, iteratedFDeriv ℝ 2 ⇑(𝓕 g : Test) y (fun _ => axis i)) +
        c * (𝓕 g) y = c * (𝓕 k) y := by
    have hy := congrArg (fun h : Test => h y) hFourier
    change (∑ i : Fin 4, 𝓕 (q i)) y + c * (𝓕 g) y =
      c * (𝓕 k) y at hy
    rw [SchwartzMap.sum_apply] at hy
    simp_rw [hsecond]
    exact hy
  have hzero : c * spec f k = 0 := by
    unfold spec integrateTest
    rw [← integral_const_mul]
    refine (integral_congr_ae ?_).trans (hw (𝓕 g))
    filter_upwards with y
    rw [hpde, mul_left_comm]
  have hc : c ≠ 0 := by
    unfold c
    exact mul_ne_zero (by norm_num)
      (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  exact (mul_eq_zero.mp hzero).resolve_left hc

end ShellRigidity

end

end
