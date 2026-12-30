-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Weak

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap
open scoped InnerProductSpace

set_option autoImplicit false

theorem trunc_waves {χ : Test} (hχ : annular χ) (n : ℕ) (f : Field) :
    ∃ b : E4 → ℂ, Integrable b volume ∧ (∀ u, u = 0 → b u = 0) ∧
      ∀ x : E4, spectralTail n f (lifted χ x) =
        ∫ u, b u * phase (radialUnit u) x ∂volume := by
  let μ : Measure E4 := volume.restrict (Metric.closedBall (0 : E4) (n : ℝ))
  let b (u : E4) : ℂ :=
    χ u * ∫ y : E4, (f y : ℂ) * phase (-u) y ∂μ
  let K (x y u : E4) : ℂ :=
    ((f y : ℂ) * phase (-u) y) * lifted χ x u
  have hfc : Continuous (fun y : E4 => (f y : ℂ)) :=
    Complex.continuous_ofReal.comp f.continuous
  have hf : Integrable (fun y : E4 => (f y : ℂ)) μ := by
    change IntegrableOn (fun y : E4 => (f y : ℂ))
      (Metric.closedBall (0 : E4) (n : ℝ)) volume
    exact hfc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hr : Measurable radialUnit := by
    unfold radialUnit
    fun_prop
  have hp : Continuous (fun p : E4 × E4 => phase (-p.2) p.1) := by
    unfold phase
    fun_prop
  have hK (x : E4) :
      Integrable (Function.uncurry (K x)) (μ.prod volume) := by
    have hq : Continuous (fun v : E4 => phase v x) := by
      unfold phase
      fun_prop
    have hl : Measurable (lifted χ x) :=
      χ.continuous.measurable.mul (hq.measurable.comp hr)
    have hm : Measurable (Function.uncurry (K x)) :=
      ((hfc.comp continuous_fst).mul hp).measurable.mul
        (hl.comp measurable_snd)
    refine (hf.norm.mul_prod χ.integrable.norm).mono'
      hm.aestronglyMeasurable (Eventually.of_forall fun ⟨y, u⟩ => ?_)
    simp only [Function.uncurry_apply_pair, K, lifted, norm_mul, phase,
      Complex.norm_exp_ofReal_mul_I, mul_one, le_refl]
  have hinner (x u : E4) :
      (∫ y : E4, K x y u ∂μ) = b u * phase (radialUnit u) x := by
    dsimp only [K, lifted, b]
    rw [integral_mul_const]
    ac_rfl
  refine ⟨b, ?_, ?_, ?_⟩
  · have hi : Integrable (fun u : E4 => ∫ y : E4, K 0 y u ∂μ) volume := by
      first
      | exact (hK 0).integral_prod_left
      | exact (hK 0).integral_prod_right
    refine hi.congr (Eventually.of_forall fun u => ?_)
    change (∫ y : E4, K 0 y u ∂μ) = b u
    rw [hinner]
    simp [phase]
  · rintro u rfl
    have h0 : χ 0 = 0 := hχ.2.1 0 (by norm_num)
    simp only [b, h0, zero_mul]
  · intro x
    calc
      spectralTail n f (lifted χ x) =
          ∫ y : E4, (∫ u : E4, K x y u ∂volume) ∂μ := by
        change (∫ y : E4, (f y : ℂ) * (𝓕 (lifted χ x)) y ∂μ) = _
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only
        rw [Real.fourier_eq', ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        have harg : -2 * Real.pi * ⟪u, y⟫_ℝ =
            2 * Real.pi * ⟪-u, y⟫_ℝ := by
          rw [inner_neg_left]
          ring
        simp only [K, smul_eq_mul, harg, phase, mul_assoc]
      _ = ∫ u : E4, (∫ y : E4, K x y u ∂μ) ∂volume :=
        integral_integral_swap (hK x)
      _ = ∫ u : E4, b u * phase (radialUnit u) x ∂volume :=
        integral_congr_ae (Eventually.of_forall (hinner x))

end ShellRigidity

end

end
