-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Levels
public import ShellRigidity.WeightMass

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

-- The convolution API was checked against a local Mathlib source copy.
-- This module has not been compiled.

theorem helm_smooth {k : E4 → ℝ} (hk : smoothKernel k) :
    smoothKernel (helm k) := by
  have hD : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ k) :=
    hk.1.fderiv_right (by simp)
  have hDD : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (fderiv ℝ k)) :=
    hD.fderiv_right (by simp)
  have hsecond (x e : E4) :
      iteratedFDeriv ℝ 2 k x (fun _ => e) =
        fderiv ℝ (fderiv ℝ k) x e e := by
    change iteratedFDeriv ℝ (0 + 1 + 1) k x (fun _ => e) = _
    rw [iteratedFDeriv_succ_apply_right,
      iteratedFDeriv_succ_apply_right, iteratedFDeriv_zero_apply] <;> rfl
  have htrace : smoothKernel (fun x : E4 =>
      ∑ i : Fin 4, fderiv ℝ (fderiv ℝ k) x (axis i) (axis i)) := by
    constructor
    · refine ContDiff.sum fun i _ => ?_
      have he : ContDiff ℝ (⊤ : ℕ∞) (fun _ : E4 => axis i) :=
        contDiff_const
      exact (hDD.clm_apply he).clm_apply he
    · exact ((hk.2.fderiv ℝ).fderiv ℝ).comp_left
        (g := fun A : E4 →L[ℝ] E4 →L[ℝ] ℝ =>
          ∑ i : Fin 4, A (axis i) (axis i)) (by simp)
  have hmass : smoothKernel (fun x : E4 => 4 * Real.pi ^ 2 * k x) :=
    ⟨contDiff_const.mul hk.1, hk.2.mul_left⟩
  unfold helm
  simp_rw [hsecond]
  exact ⟨htrace.1.add hmass.1, htrace.2.add hmass.2⟩

theorem regularize_smooth {k : E4 → ℝ} (hk : smoothKernel k) (f : Field) :
    ContDiff ℝ (⊤ : ℕ∞) (regularize k f) := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  change ContDiff ℝ (⊤ : ℕ∞)
    (MeasureTheory.convolution (f : E4 → ℝ) k L.flip volume)
  rw [MeasureTheory.convolution_flip]
  exact hk.2.contDiff_convolution_left L hk.1 f.continuous.locallyIntegrable

theorem regularize_deriv {k : E4 → ℝ} (hk : smoothKernel k) (f : Field)
    (e x : E4) :
    direct e (regularize k f) x = regularize (direct e k) f x := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  have hk1 : ContDiff ℝ 1 k := hk.1.of_le (by simp)
  have hf : LocallyIntegrable (f : E4 → ℝ) volume :=
    f.continuous.locallyIntegrable
  have hd := hk.2.hasFDerivAt_convolution_left L hk1 hf x
  change fderiv ℝ
    (MeasureTheory.convolution (f : E4 → ℝ) k L.flip volume) x e =
      regularize (direct e k) f x
  rw [MeasureTheory.convolution_flip, hd.fderiv,
    ← MeasureTheory.convolution_flip]
  change (MeasureTheory.convolution (f : E4 → ℝ) (fderiv ℝ k)
    (L.flip.precompR E4) volume x) e = _
  rw [MeasureTheory.convolution_precompR_apply L.flip hf
    (hk.2.fderiv ℝ) (hk1.continuous_fderiv one_ne_zero)] <;> rfl

theorem direct_smooth {k : E4 → ℝ} (hk : smoothKernel k) (e : E4) :
    smoothKernel (direct e k) := by
  have hD : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ k) :=
    hk.1.fderiv_right (by simp)
  unfold direct
  constructor
  · exact hD.clm_apply contDiff_const
  · exact (hk.2.fderiv ℝ).comp_left
      (g := fun A : E4 →L[ℝ] ℝ => A e) (by simp)

end ShellRigidity

end

end
