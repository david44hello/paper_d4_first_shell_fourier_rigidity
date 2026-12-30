-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Levels
public import ShellRigidity.WeightMass
public import ShellRigidity.RegDeriv

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem helm_regularize {k : E4 → ℝ} (hk : smoothKernel k) (f : Field) (x : E4) :
    helm (regularize k f) x = regularize (helm k) f x := by
  have hhelm (g : E4 → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (z : E4) :
      helm g z =
        (∑ i : Fin 4, direct (axis i) (direct (axis i) g) z) +
          4 * Real.pi ^ 2 * g z := by
    have hDg : ContDiff ℝ 1 (fderiv ℝ g) :=
      hg.fderiv_right (by simp)
    let ev (e : E4) : (E4 →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ e
    have hsecond (e : E4) :
        direct e (direct e g) z =
          iteratedFDeriv ℝ 2 g z (fun _ => e) := by
      have he : fderiv ℝ (direct e g) z =
          (ev e).comp (fderiv ℝ (fderiv ℝ g) z) :=
        ((ev e).hasFDerivAt.comp z
          (hDg.differentiable one_ne_zero z).hasFDerivAt).fderiv
      change fderiv ℝ (direct e g) z e =
        iteratedFDeriv ℝ (0 + 1 + 1) g z (fun _ => e)
      rw [he, iteratedFDeriv_succ_apply_right,
        iteratedFDeriv_succ_apply_right, iteratedFDeriv_zero_apply] <;> rfl
    unfold helm
    simp_rw [hsecond]
  have hint {g : E4 → ℝ} (hg : smoothKernel g) :
      Integrable (fun y : E4 => g (x - y) * f y) volume := by
    have hc : Continuous (fun y : E4 => g (x - y)) :=
      hg.1.continuous.comp (continuous_const.sub continuous_id)
    have hs : HasCompactSupport (fun y : E4 => g (x - y)) :=
      hg.2.comp_homeomorph (Homeomorph.subLeft x)
    exact (hc.mul f.continuous).integrable_of_hasCompactSupport hs.mul_right
  let d (i : Fin 4) : E4 → ℝ := direct (axis i) (direct (axis i) k)
  have hcomm (i : Fin 4) :
      direct (axis i) (direct (axis i) (regularize k f)) x =
        regularize (d i) f x := by
    have hfirst : direct (axis i) (regularize k f) =
        regularize (direct (axis i) k) f :=
      funext (regularize_deriv hk f (axis i))
    rw [hfirst]
    exact regularize_deriv (direct_smooth hk (axis i)) f (axis i) x
  have hsum :
      (∫ y : E4, ∑ i : Fin 4, d i (x - y) * f y ∂volume) =
        ∑ i : Fin 4, regularize (d i) f x := by
    unfold regularize
    apply integral_finsetSum
    intro i _
    exact hint (direct_smooth (direct_smooth hk (axis i)) (axis i))
  rw [hhelm _ (regularize_smooth hk f) x]
  simp_rw [hcomm]
  rw [← hsum, ← eq_sub_iff_add_eq]
  unfold regularize
  rw [← integral_const_mul,
    ← integral_sub (hint (helm_smooth hk)) ((hint hk).const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only [d]
  rw [← Finset.sum_mul, hhelm k hk.1 (x - y), add_mul,
    mul_assoc (4 * Real.pi ^ 2), add_sub_cancel_right]

theorem mono_of_regularize {k : E4 → ℝ} (hk : smoothKernel k)
    {f : Field} (hr : reproduces k f) :
    mono f ↔ ∀ x, regularize (helm k) f x = 0 := by
  have hreg : regularize k f = (f : E4 → ℝ) := funext hr
  have hs := regularize_smooth hk f
  rw [hreg] at hs
  have he (x : E4) : helm f x = regularize (helm k) f x := by
    simpa only [hreg] using helm_regularize hk f x
  change (ContDiff ℝ (⊤ : ℕ∞) f ∧ ∀ x : E4, helm f x = 0) ↔ _
  simp only [hs, true_and, he]

end ShellRigidity

end

end
