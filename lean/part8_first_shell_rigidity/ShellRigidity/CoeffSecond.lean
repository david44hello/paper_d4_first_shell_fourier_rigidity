-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Torus
public import ShellRigidity.CoeffDerivative

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap
open scoped InnerProductSpace

set_option autoImplicit false

variable {ι : Type} [Fintype ι]

theorem coeff_second (b : Module.Basis ι ℝ E4) (m : ι → ℤ) {f : Field}
    (hm : mono f) (v : E4) (a : ℂ)
    (hs : ∀ y, coeffAt b m f y = phase v y * a) (e : E4) :
    coeffAt b m (direct e (direct e f)) 0 =
      -4 * (Real.pi : ℂ)^2 * (⟪v,e⟫_ℝ : ℂ)^2 * a := by
  have hf : ContDiff ℝ 1 f := hm.1.of_le (by simp)
  have hDf : ContDiff ℝ 1 (fderiv ℝ f) :=
    hm.1.fderiv_right (by simp)
  have hde : ContDiff ℝ 1 (direct e f) := by
    change ContDiff ℝ 1 (fun x : E4 => fderiv ℝ f x e)
    exact hDf.clm_apply contDiff_const
  let w : ℂ := 2 * (Real.pi : ℂ) * (⟪v,e⟫_ℝ : ℂ) * Complex.I
  let E (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * w)
  have hE (t : ℝ) : HasDerivAt E (E t * w) t := by
    have hcast : HasDerivAt (fun s : ℝ => (s : ℂ)) ((1 : ℝ) : ℂ) t :=
      Complex.ofRealCLM.hasFDerivAt.hasDerivAt
    rw [Complex.ofReal_one] at hcast
    have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * w) w t := by
      simpa only [one_mul] using hcast.mul_const w
    exact hlin.cexp
  have hline : (fun s : ℝ => coeffAt b m f (s • e)) =
      (fun s : ℝ => E s * a) := by
    funext s
    rw [hs, phase, real_inner_smul_right]
    unfold E w
    apply congrArg (fun z : ℂ => Complex.exp z * a)
    push_cast
    ring
  have hfirst : (fun s : ℝ => coeffAt b m (direct e f) (s • e)) =
      (fun s : ℝ => E s * w * a) := by
    funext t
    have hd := coeff_deriv b m f e t hf
    rw [hline] at hd
    exact hd.unique ((hE t).mul_const a)
  have hd := coeff_deriv b m (direct e f) e 0 hde
  rw [hfirst, zero_smul] at hd
  calc
    coeffAt b m (direct e (direct e f)) 0 = E 0 * w * w * a :=
      hd.unique (((hE 0).mul_const w).mul_const a)
    _ = w ^ 2 * a := by simp [E, pow_two]
    _ = -4 * (Real.pi : ℂ)^2 * (⟪v,e⟫_ℝ : ℂ)^2 * a := by
      unfold w
      rw [mul_pow, Complex.I_sq]
      ring

end ShellRigidity
