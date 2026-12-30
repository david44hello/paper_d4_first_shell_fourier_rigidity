-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.CheckerTests
public import D4GaussianOptimality.Proofs.AppendixQ_Kernel

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem pair_checker (O : E4 ≃ₗᵢ[ℝ] E4) (t : E4) (X : CountingMeasure)
    (hX : X = CountingMeasure.translate t (CountingMeasure.pushIso O CountingMeasure.d4))
    (f : 𝓢(E4, ℂ)) :
    (∫ x, f x ∂(pairDiffMeasure X)) =
      (cubeCount X : ℂ) * ∑' v : D4, f (O (v : E4)) := by
  have hmult (x : E4) : X.mult x = if O.symm (x - t) ∈ D4 then 1 else 0 := by
    simp only [hX, CountingMeasure.translate, CountingMeasure.pushIso, CountingMeasure.d4]
  have hmem (x : E4) : X.mult x ≠ 0 ↔ O.symm (x - t) ∈ D4 := by
    by_cases hx : O.symm (x - t) ∈ D4 <;> simp [hmult, hx]
  let S := {x : E4 // X.mult x ≠ 0}
  have hone (q : S) : X.mult q.1 = 1 := by
    rw [hmult, if_pos ((hmem q.1).mp q.2)]
  have hdiff (p q : S) : O.symm (p.1 - q.1) ∈ D4 := by
    have h : O.symm (p.1 - t) - O.symm (q.1 - t) ∈ D4 :=
      D4GaussianOptimality.d4_sub_mem ((hmem p.1).mp p.2) ((hmem q.1).mp q.2)
    rwa [← map_sub, sub_sub_sub_cancel_right] at h
  have hinv (p : S) (v : D4) : X.mult (p.1 - O v.1) ≠ 0 := by
    apply (hmem _).mpr
    rw [show p.1 - O v.1 - t = p.1 - t - O v.1 by abel,
      map_sub, O.symm_apply_apply]
    exact D4GaussianOptimality.d4_sub_mem ((hmem p.1).mp p.2) v.2
  let e (p : S) : S ≃ D4 :=
    { toFun := fun q => ⟨O.symm (p.1 - q.1), hdiff p q⟩
      invFun := fun v => ⟨p.1 - O v.1, hinv p v⟩
      left_inv := fun q => by
        apply Subtype.ext
        change p.1 - O (O.symm (p.1 - q.1)) = q.1
        rw [O.apply_symm_apply, sub_sub_cancel]
      right_inv := fun v => by
        apply Subtype.ext
        change O.symm (p.1 - (p.1 - O v.1)) = v.1
        rw [sub_sub_cancel, O.symm_apply_apply] }
  have he (p q : S) : O (e p q).1 = p.1 - q.1 :=
    O.apply_symm_apply (p.1 - q.1)
  have hpair : pairDiffMeasure X =
      countingMeasureOf X unitCube •
        (Measure.sum fun v : D4 => Measure.dirac (O v.1)) := by
    ext A hA
    have hprod := unitCube_measurableSet.prod hA
    rw [pairDiffMeasure_apply_eq X hA, pairMeasureOf, Measure.sum_apply _ hprod,
      Measure.smul_apply, smul_eq_mul, countingMeasureOf_apply X unitCube_measurableSet,
      ← ENNReal.tsum_mul_right]
    refine tsum_congr fun p => ?_
    rw [Measure.smul_apply, smul_eq_mul, Measure.sum_apply _ hprod,
      Measure.sum_apply _ hA, ← (e p).tsum_eq]
    simp only [← ENNReal.tsum_mul_left]
    refine tsum_congr fun q => ?_
    by_cases hp : p.1 ∈ unitCube <;>
      simp [Measure.smul_apply, hone q, he p q, Measure.dirac_apply' _ hprod,
        Measure.dirac_apply' _ hA, Set.indicator, Set.mem_prod, hp]
  have hsum : Summable (fun v : D4 => ‖f (O v.1)‖) :=
    D4GaussianOptimality.summable_D4_norm_schwartz
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ O.toContinuousLinearEquiv f)
  have hint : Integrable (fun x : E4 => f x)
      (Measure.sum fun v : D4 => Measure.dirac (O v.1)) := by
    refine ⟨f.continuous.aestronglyMeasurable, ?_⟩
    have henorm (z : ℂ) : ‖z‖ₑ = ENNReal.ofReal ‖z‖ := by
      rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
    rw [HasFiniteIntegral, lintegral_sum_measure]
    simp only [lintegral_dirac, henorm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun v : D4 => norm_nonneg (f (O v.1))) hsum]
    exact ENNReal.ofReal_lt_top
  rw [cubeCount, Measure.real, hpair, integral_smul_measure, Complex.real_smul,
    integral_sum_measure hint]
  congr 1
  refine tsum_congr fun v => ?_
  rw [integral_dirac' _ _ f.continuous.stronglyMeasurable]

end ShellRigidity
