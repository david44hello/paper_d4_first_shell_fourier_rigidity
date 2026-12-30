-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.ProjectionSetup
public import ShellRigidity.Multiplication

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FirstShell.UnitGapBasics FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem physical_bounded (B : Test) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p, |physical B p| ≤ C := by
  obtain ⟨C, hC⟩ := (𝓕⁻ B).decay' 0 0
  have hbound (p : E4) : ‖(𝓕⁻ B) p‖ ≤ C := by
    have hh := hC p
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hh
    exact hh
  refine ⟨C, (norm_nonneg _).trans (hbound 0), fun p => ?_⟩
  exact (Complex.abs_re_le_norm _).trans (hbound p)

theorem physical_neg_integrable (B : Test) :
    Integrable (fun y => physical B (-y)) volume := by
  have h (y : E4) : (𝓕⁻ B) (-y) = (𝓕 B) y := by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
    simp only [inner_neg_right]
    exact (congrFun (SchwartzMap.fourier_coe B) y).symm
  simp_rw [physical, h]
  exact (𝓕 B).integrable.re

theorem physical_product {B g : Test} (hb : probe B) (hg : probe g) (p : E4) :
    (∫ y, physical B (-y) * physical g (y - p) ∂volume) =
      physical (multiplyTest B g) (-p) := by
  have hI (f : Test) (x : E4) :
      (𝓕⁻ f) x =
        ∫ ξ : E4, Real.fourierChar (inner ℝ ξ x) • f ξ ∂volume := by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  have hinv (ξ : E4) :
      B ξ = ∫ y : E4, Real.fourierChar (inner ℝ y ξ) • (𝓕 B) y ∂volume := by
    rw [← hI (𝓕 B) ξ, FourierTransform.fourierInv_fourier_eq]
  let K (ξ y : E4) : ℂ :=
    (Real.fourierChar (inner ℝ ξ (y - p)) • g ξ) * (𝓕 B) y
  have hK : Integrable (Function.uncurry K) (volume.prod volume) := by
    have h₁ : Continuous fun q : E4 × E4 =>
        Real.fourierChar (inner ℝ q.1 (q.2 - p)) • g q.1 :=
      (Real.continuous_fourierChar.comp (by fun_prop)).smul
        (g.continuous.comp continuous_fst)
    have hc : Continuous (Function.uncurry K) :=
      h₁.mul ((𝓕 B).continuous.comp continuous_snd)
    refine (g.integrable.norm.mul_prod (𝓕 B).integrable.norm).mono'
      hc.aestronglyMeasurable (Eventually.of_forall fun ⟨ξ, y⟩ => ?_)
    simp only [Function.uncurry_apply_pair, K, norm_mul, Circle.norm_smul, le_refl]
  have houter (ξ : E4) :
      Real.fourierChar (inner ℝ ξ (-p)) • multiplyTest B g ξ =
        ∫ y : E4, K ξ y ∂volume := by
    calc
      _ = (Real.fourierChar (inner ℝ ξ (-p)) : ℂ) *
          (g ξ * ∫ y : E4, Real.fourierChar (inner ℝ y ξ) • (𝓕 B) y ∂volume) := by
        rw [multiply_eval hb, Circle.smul_def, smul_eq_mul, ← hinv ξ,
          mul_comm (B ξ) (g ξ)]
      _ = _ := by
        rw [← integral_const_mul, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        have harg : inner ℝ ξ (y - p) =
            inner ℝ ξ (-p) + inner ℝ y ξ := by
          rw [inner_sub_right, inner_neg_right, real_inner_comm y ξ]
          ring
        simp only [K, harg, Real.fourierChar.map_add_eq_mul, Circle.smul_def,
          Circle.coe_mul, smul_eq_mul]
        ring
  have hreal {f : Test} (hf : probe f) (x : E4) :
      Complex.ofReal (physical f x) = (𝓕⁻ f) x := by
    rw [physical, (probe_fourier hf x).1]
    apply Complex.ext
    · rfl
    · exact (probe_fourier hf x).2.2.symm
  have hinner (y : E4) :
      (∫ ξ : E4, K ξ y ∂volume) =
        Complex.ofReal (physical B (-y) * physical g (y - p)) := by
    unfold K
    rw [integral_mul_const, ← hI g (y - p), Complex.ofReal_mul,
      hreal hb (-y), hreal hg (y - p), (probe_fourier hb (-y)).1,
      (probe_fourier hb y).2.1, mul_comm]
  have hprod : (𝓕⁻ (multiplyTest B g)) (-p) =
      Complex.ofReal (∫ y, physical B (-y) * physical g (y - p) ∂volume) := by
    calc
      _ = ∫ ξ : E4, (∫ y : E4, K ξ y ∂volume) ∂volume := by
        rw [hI (multiplyTest B g) (-p), funext houter]
      _ = ∫ y : E4, (∫ ξ : E4, K ξ y ∂volume) ∂volume :=
        integral_integral_swap hK
      _ = _ := by
        rw [funext hinner, integral_complex_ofReal]
  change _ = ((𝓕⁻ (multiplyTest B g)) (-p)).re
  rw [hprod, Complex.ofReal_re]

end ShellRigidity

end

end
