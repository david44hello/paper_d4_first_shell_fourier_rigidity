-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Filters
public import ShellRigidity.ProfileBasic

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FirstShell.UnitGapBasics FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem profile_product {g : 𝓢(E4, ℂ)} (hg : probe g) :
    ∃ f : 𝓢(E4, ℂ), (∀ ξ, f ξ = Complex.ofReal (‖g ξ‖ ^ 2)) ∧
      ∀ x, (∫ p, pairFn (profile g) (p, x) ∂volume) = 4 * ((𝓕 f) x).re := by
  have hcs : HasCompactSupport (fun ξ : E4 => g ξ * g ξ) := hg.1.mul_left
  let f : 𝓢(E4, ℂ) := hcs.toSchwartzMap (g.smooth'.mul g.smooth')
  have hsq (ξ : E4) : f ξ = g ξ * g ξ := rfl
  refine ⟨f, ?_, ?_⟩
  · intro ξ
    rw [hsq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    apply Complex.ext <;>
      simp [Complex.mul_re, Complex.mul_im, (hg.2 ξ).2, pow_two]
  intro x
  have hinv (ξ : E4) :
      g ξ = ∫ p : E4, Real.fourierChar (inner ℝ p ξ) • (𝓕 g) p ∂volume := by
    have h := congrFun
      (g.continuous.fourierInv_fourier_eq g.integrable (𝓕 g).integrable) ξ
    rw [Real.fourierInv_eq, ← SchwartzMap.fourier_coe] at h
    exact h.symm
  let K (ξ p : E4) : ℂ :=
    (Real.fourierChar (-(inner ℝ ξ (x - p))) • g ξ) * (𝓕 g) p
  have hK : Integrable (Function.uncurry K) (volume.prod volume) := by
    have h₁ : Continuous fun q : E4 × E4 =>
        Real.fourierChar (-(inner ℝ q.1 (x - q.2))) • g q.1 :=
      (Real.continuous_fourierChar.comp (by fun_prop)).smul
        (g.continuous.comp continuous_fst)
    have hc : Continuous (Function.uncurry K) :=
      h₁.mul ((𝓕 g).continuous.comp continuous_snd)
    refine (g.integrable.norm.mul_prod (𝓕 g).integrable.norm).mono'
      hc.aestronglyMeasurable (Eventually.of_forall fun ⟨ξ, p⟩ => ?_)
    simp only [Function.uncurry_apply_pair, K, norm_mul, Circle.norm_smul, le_refl]
  have houter (ξ : E4) :
      Real.fourierChar (-(inner ℝ ξ x)) • f ξ =
        ∫ p : E4, K ξ p ∂volume := by
    calc
      _ = (Real.fourierChar (-(inner ℝ ξ x)) : ℂ) *
          (g ξ * ∫ p : E4, Real.fourierChar (inner ℝ p ξ) • (𝓕 g) p ∂volume) := by
        rw [hsq, Circle.smul_def, smul_eq_mul, ← hinv ξ]
      _ = _ := by
        rw [← integral_const_mul, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        have harg : -(inner ℝ ξ (x - p)) =
            -(inner ℝ ξ x) + inner ℝ p ξ := by
          rw [inner_sub_right, real_inner_comm p ξ]
          ring
        simp only [K, harg, Real.fourierChar.map_add_eq_mul, Circle.smul_def,
          Circle.coe_mul, smul_eq_mul]
        ring
  have hreal (p : E4) : Complex.ofReal ((𝓕 g) p).re = (𝓕 g) p := by
    apply Complex.ext
    · rfl
    · exact (probe_fourier hg p).2.2.symm
  have hinner (p : E4) :
      (∫ ξ : E4, K ξ p ∂volume) =
        Complex.ofReal (((𝓕 g) p).re * ((𝓕 g) (p - x)).re) := by
    have heven : (𝓕 g) (x - p) = (𝓕 g) (p - x) := by
      simpa only [neg_sub] using (probe_fourier hg (p - x)).2.1
    calc
      _ = (𝓕 g) (x - p) * (𝓕 g) p := by
        unfold K
        rw [integral_mul_const]
        exact congrArg (· * (𝓕 g) p)
          (congrFun (SchwartzMap.fourier_coe g) (x - p)).symm
      _ = _ := by
        rw [heven, Complex.ofReal_mul, hreal p, hreal (p - x), mul_comm]
  have hfourier : (𝓕 f) x =
      Complex.ofReal (∫ p : E4, ((𝓕 g) p).re * ((𝓕 g) (p - x)).re ∂volume) := by
    calc
      (𝓕 f) x =
          ∫ ξ : E4, Real.fourierChar (-(inner ℝ ξ x)) • f ξ ∂volume :=
        congrFun (SchwartzMap.fourier_coe f) x
      _ = ∫ ξ : E4, (∫ p : E4, K ξ p ∂volume) ∂volume := by
        rw [funext houter]
      _ = ∫ p : E4, (∫ ξ : E4, K ξ p ∂volume) ∂volume :=
        integral_integral_swap hK
      _ = _ := by
        rw [funext hinner, integral_complex_ofReal]
  rw [hfourier, Complex.ofReal_re, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only [pairFn, profile]
  ring

end ShellRigidity
