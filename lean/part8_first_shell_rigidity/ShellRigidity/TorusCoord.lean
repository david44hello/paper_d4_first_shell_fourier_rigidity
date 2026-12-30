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

theorem dual_exists (b : Module.Basis ι ℝ E4) : ∃ ν, torusFreq b ν := by
  let L (m : ι → ℤ) : E4 →ₗ[ℝ] ℝ := ∑ i, (m i : ℝ) • b.coord i
  choose ν hν using fun (m : ι → ℤ) =>
    (InnerProductSpace.toDual ℝ E4).surjective (L m).toContinuousLinearMap
  refine ⟨ν, ?_⟩
  intro m x
  calc
    ⟪ν m, x⟫_ℝ = L m x :=
      congrArg (fun f : E4 →L[ℝ] ℝ => f x) (hν m)
    _ = ∑ i, (m i : ℝ) * b.equivFun x i := by
      simp only [L, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] <;> rfl

theorem dual_pair {b : Module.Basis ι ℝ E4} {ν : (ι → ℤ) → E4}
    (h : torusFreq b ν) (m : ι → ℤ) (i : ι) :
    ⟪ν m, b i⟫_ℝ = (m i : ℝ) := by
  rw [h m (b i)]
  change (∑ j, (m j : ℝ) * b.repr (b i) j) = (m i : ℝ)
  rw [b.repr_self]
  simp [Finsupp.single_apply, mul_ite]

theorem dual_char {b : Module.Basis ι ℝ E4} {ν : (ι → ℤ) → E4}
    (h : torusFreq b ν) (m : ι → ℤ) (x : E4) :
    UnitAddTorus.mFourier m (torusMap (b.equivFun x)) = phase (ν m) x := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, torusMap,
    AddCircle.fourier_coe_apply]
  rw [← Complex.exp_sum, phase, h m x]
  apply congrArg Complex.exp
  simp only [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

theorem dual_cancel {b : Module.Basis ι ℝ E4} {ν : (ι → ℤ) → E4}
    (h : torusFreq b ν) (m : ι → ℤ) (z : ι → ℝ) (y : E4) :
    phase (ν m) y * mode m (z + b.equivFun y) = mode m z := by
  have hneg : ⟪ν (-m), y⟫_ℝ = -⟪ν m, y⟫_ℝ := by
    rw [h (-m) y, h m y]
    simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
  have hmode (w : ι → ℝ) :
      mode m w = phase (ν (-m)) (b.equivFun.symm w) := by
    simpa only [mode, LinearEquiv.apply_symm_apply] using
      dual_char h (-m) (b.equivFun.symm w)
  rw [hmode (z + b.equivFun y), hmode z, map_add, LinearEquiv.symm_apply_apply]
  unfold phase
  rw [inner_add_right, hneg, ← Complex.exp_add]
  apply congrArg Complex.exp
  push_cast
  ring

end ShellRigidity

end

end
