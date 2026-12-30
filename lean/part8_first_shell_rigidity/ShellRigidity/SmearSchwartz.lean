-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.ProjectionSetup

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FirstShell.UnitGapBasics FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap
open scoped InnerProductSpace

set_option autoImplicit false

theorem physical_smooth (B : Test) :
    ContDiff ℝ (⊤ : ℕ∞) (physical B) := by
  exact Complex.reCLM.contDiff.comp (𝓕⁻ B).smooth'

set_option maxHeartbeats 600000 in
theorem physical_laplace (B : Test) :
    ∃ D : Test,
      (∀ ξ, D ξ = 4 * (Real.pi : ℂ) ^ 2 * (1 - (‖ξ‖ : ℂ) ^ 2) * B ξ) ∧
      (∀ x, (∑ i : Fin 4, iteratedFDeriv ℝ 2 (physical B) x (fun _ => axis i)) +
        4 * Real.pi ^ 2 * physical B x = physical D x) ∧
      (probe B → zeroBand D) := by
  let c : ℂ := 4 * (Real.pi : ℂ) ^ 2
  have hc : c = ((4 * Real.pi ^ 2 : ℝ) : ℂ) := by
    simp only [c, Complex.ofReal_mul, Complex.ofReal_pow,
      show ((4 : ℝ) : ℂ) = 4 by norm_num]
  let L (m : E4) (g : Test) : Test :=
    (2 * π * Complex.I) •
      SchwartzMap.smulLeftCLM ℂ (fun u : E4 => ⟪u, m⟫_ℝ) g
  have hfirst (m : E4) (g : Test) :
      direct m (physical g) = physical (L m g) := by
    funext x
    have hproj : fderiv ℝ (physical g) x =
        Complex.reCLM.comp (fderiv ℝ ⇑(𝓕⁻ g : Test) x) :=
      (Complex.reCLM.hasFDerivAt.comp x
        ((𝓕⁻ g).smooth'.differentiable (by simp) x).hasFDerivAt).fderiv
    have hF : fderiv ℝ ⇑(𝓕⁻ g : Test) x m = (𝓕⁻ (L m g)) x := by
      unfold L
      rw [← SchwartzMap.lineDerivOp_fourierInv_eq] <;> rfl
    unfold direct
    rw [hproj]
    exact congrArg Complex.re hF
  have hsecond (m x : E4) :
      iteratedFDeriv ℝ 2 (physical B) x (fun _ => m) =
        physical (L m (L m B)) x := by
    have hDf : ContDiff ℝ 1 (fderiv ℝ (physical B)) :=
      (physical_smooth B).fderiv_right (by simp)
    let ev : (E4 →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ m
    have he : fderiv ℝ (direct m (physical B)) x =
        ev.comp (fderiv ℝ (fderiv ℝ (physical B)) x) :=
      (ev.hasFDerivAt.comp x
        (hDf.differentiable one_ne_zero x).hasFDerivAt).fderiv
    rw [← hfirst m (L m B), ← hfirst m B]
    change iteratedFDeriv ℝ (0 + 1 + 1) (physical B) x (fun _ => m) =
      fderiv ℝ (direct m (physical B)) x m
    rw [he, iteratedFDeriv_succ_apply_right,
      iteratedFDeriv_succ_apply_right, iteratedFDeriv_zero_apply] <;> rfl
  have hsq : (2 * π * Complex.I) ^ 2 = -c := by
    rw [mul_pow, Complex.I_sq]
    norm_num [c] <;> ring
  let q (i : Fin 4) : Test := L (axis i) (L (axis i) B)
  have hq (i : Fin 4) (ξ : E4) :
      q i ξ = -c * (⟪ξ, axis i⟫_ℝ : ℂ) ^ 2 * B ξ := by
    have ht : Function.HasTemperateGrowth
        (fun u : E4 => ⟪u, axis i⟫_ℝ) := by
      have he : (fun u : E4 => ⟪u, axis i⟫_ℝ) =
          (fun u : E4 => ⟪axis i, u⟫_ℝ) :=
        funext fun _ => real_inner_comm _ _
      rw [he]
      exact Function.hasTemperateGrowth_inner_right (axis i)
    simp only [q, L, SchwartzMap.smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply ht, Complex.real_smul, smul_eq_mul]
    rw [← hsq]
    ring
  let D : Test := (∑ i : Fin 4, q i) + c • B
  have hD (ξ : E4) :
      D ξ = c * (1 - (‖ξ‖ : ℂ) ^ 2) * B ξ := by
    have hs : ∑ i : Fin 4, ⟪ξ, axis i⟫_ℝ ^ 2 = ‖ξ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [axis, EuclideanSpace.inner_single_right, Real.norm_eq_abs, sq_abs]
    have hsum : ∑ i : Fin 4, (⟪ξ, axis i⟫_ℝ : ℂ) ^ 2 =
        (‖ξ‖ : ℂ) ^ 2 := by
      exact_mod_cast hs
    change (∑ i : Fin 4, q i) ξ + c * B ξ = _
    simp only [SchwartzMap.sum_apply, hq]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hsum]
    ring
  refine ⟨D, hD, ?_, ?_⟩
  · intro x
    have hlin :
        𝓕 ((∑ i : Fin 4, 𝓕⁻ (q i)) + c • (𝓕⁻ B)) = D := by
      let T : Test →L[ℂ] Test := SchwartzMap.fourierTransformCLM ℂ
      have hT (g : Test) : T (𝓕⁻ g) = g := by
        change (𝓕 (𝓕⁻ g : Test) : Test) = g
        rw [FourierTransform.fourier_fourierInv_eq]
      change T ((∑ i : Fin 4, 𝓕⁻ (q i)) + c • (𝓕⁻ B)) = D
      simp only [map_add, map_sum, map_smul, hT, D]
    have hinv : 𝓕⁻ D = (∑ i : Fin 4, 𝓕⁻ (q i)) + c • (𝓕⁻ B) := by
      rw [← hlin, FourierTransform.fourierInv_fourier_eq]
    simp_rw [hsecond]
    unfold physical
    rw [hinv]
    change (∑ i : Fin 4, ((𝓕⁻ (q i)) x).re) +
        4 * Real.pi ^ 2 * ((𝓕⁻ B) x).re =
      ((∑ i : Fin 4, 𝓕⁻ (q i)) x + c * (𝓕⁻ B) x).re
    rw [SchwartzMap.sum_apply, Complex.add_re, Complex.re_sum, hc,
      Complex.re_ofReal_mul]
  · intro hB
    have hr (ξ : E4) :
        D ξ = ((4 * Real.pi ^ 2 * (1 - ‖ξ‖ ^ 2) : ℝ) : ℂ) * B ξ := by
      simp only [hD, hc, Complex.ofReal_mul, Complex.ofReal_sub,
        Complex.ofReal_one, Complex.ofReal_pow]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have he : ⇑D = fun ξ : E4 =>
          ((4 * Real.pi ^ 2 * (1 - ‖ξ‖ ^ 2) : ℝ) : ℂ) * B ξ :=
        funext hr
      rw [he]
      exact hB.1.mul_left
    · intro ξ
      constructor
      · rw [hD (-ξ), hD ξ, norm_neg, (hB.2 ξ).1]
      · rw [hr, Complex.mul_im, Complex.ofReal_im, (hB.2 ξ).2,
          mul_zero, zero_mul, add_zero]
    · intro ξ hξ
      simp [hD, hξ]

end ShellRigidity

end

end
