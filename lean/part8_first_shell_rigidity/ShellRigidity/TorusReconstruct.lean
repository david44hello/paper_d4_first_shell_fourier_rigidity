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

theorem reconstruct {b : Module.Basis ι ℝ E4} {ν : (ι → ℤ) → E4}
    {f : Field} {F : C(UnitAddTorus ι, ℂ)}
    (hd : torusDesc b f F)
    (hpair : ∀ m i, ⟪ν m, b i⟫_ℝ = (m i : ℝ))
    (hchar : ∀ m x, UnitAddTorus.mFourier m (torusMap (b.equivFun x)) =
      phase (ν m) x)
    (hu : ∀ m, UnitAddTorus.mFourierCoeff F m ≠ 0 → ‖ν m‖ = 1) :
    finiteSpectrum f := by
  have hinj : Function.Injective ν := by
    intro m n h
    funext i
    have hi : (m i : ℝ) = (n i : ℝ) := by
      rw [← hpair m i, ← hpair n i, h]
    exact Int.cast_injective hi
  let a : (ι → ℤ) → ℂ := UnitAddTorus.mFourierCoeff F
  choose N hN using fun i => exists_nat_gt ‖b i‖
  let R : Finset (ι → ℤ) :=
    Fintype.piFinset fun i => Finset.Icc (-(N i : ℤ)) (N i : ℤ)
  let S := R.filter fun m => a m ≠ 0
  have hsupp : ∀ m, a m ≠ 0 → m ∈ S := by
    intro m hm
    refine Finset.mem_filter.mpr ⟨?_, hm⟩
    refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
    have hi : |(m i : ℝ)| ≤ (N i : ℝ) := by
      rw [← hpair m i]
      have h := abs_real_inner_le_norm (ν m) (b i)
      rw [hu m hm, one_mul] at h
      exact h.trans (hN i).le
    constructor
    · exact (Int.cast_le (R := ℝ)).mp (by simpa using (abs_le.mp hi).1)
    · exact (Int.cast_le (R := ℝ)).mp (by simpa using (abs_le.mp hi).2)
  have hz : ∀ m ∉ S, a m = 0 := by
    intro m hm
    by_contra hn
    exact hm (hsupp m hn)
  have ha : Summable (UnitAddTorus.mFourierCoeff F) :=
    summable_of_ne_finset_zero (s := S) hz
  have hexp : ∀ x : E4, (f x : ℂ) = ∑ m ∈ S, a m * phase (ν m) x := by
    intro x
    have hsum := (UnitAddTorus.hasSum_mFourier_series_apply_of_summable ha
      (torusMap (b.equivFun x))).tsum_eq
    calc
      (f x : ℂ) = F (torusMap (b.equivFun x)) := by
        rw [hd (b.equivFun x), LinearEquiv.symm_apply_apply]
      _ = ∑' m : ι → ℤ, a m * phase (ν m) x := by
        rw [← hsum]
        refine tsum_congr fun m => ?_
        simp only [a, hchar m x, smul_eq_mul, mul_comm]
      _ = ∑ m ∈ S, a m * phase (ν m) x := by
        refine tsum_eq_sum (s := S) ?_
        intro m hm
        rw [hz m hm, zero_mul]
  let V := S.image ν
  let c : E4 → ℂ := fun v => a (Function.invFun ν v)
  have hc : ∀ m, c (ν m) = a m := by
    intro m
    exact congrArg a (Function.leftInverse_invFun hinj m)
  refine ⟨V, c, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hv
    exact hu m (Finset.mem_filter.mp hm).2
  · intro v hv
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hv
    rw [hc m]
    exact (Finset.mem_filter.mp hm).2
  · intro x
    change (f x : ℂ) = ∑ v ∈ S.image ν, c v * phase v x
    rw [hexp x, Finset.sum_image hinj.injOn]
    exact Finset.sum_congr rfl fun m _ => by rw [hc m]

end ShellRigidity

end

end
