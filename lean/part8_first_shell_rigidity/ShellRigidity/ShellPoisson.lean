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
open D4GaussianOptimality (poisson_D4_schwartz Q0Mat Q0Mat_norm_sq_q
  d4_norm_sq_even d4Shell mem_d4Shell_iff card_d4Shell_one)
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem poisson_test (f : 𝓢(E4, ℂ)) (hf : shellTest f) (O : E4 ≃ₗᵢ[ℝ] E4) :
    (∑' v : D4, (𝓕 f) (O (v : E4))) = 12 := by
  let g : 𝓢(E4, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ O.toContinuousLinearEquiv (𝓕 f)
  have hO : MeasurePreserving O (volume : Measure E4) (volume : Measure E4) :=
    O.measurePreserving
  have hfourier (ξ : E4) : (𝓕 g) ξ = f (-(O ξ)) := by
    have hinv := congrFun
      (f.continuous.fourierInv_fourier_eq f.integrable (𝓕 f).integrable) (-(O ξ))
    rw [Real.fourierInv_eq, ← SchwartzMap.fourier_coe] at hinv
    rw [SchwartzMap.fourier_coe]
    change (∫ x : E4, Real.fourierChar (-(inner ℝ x ξ)) • (𝓕 f) (O x)) =
      f (-(O ξ))
    calc
      _ = ∫ x : E4, Real.fourierChar (inner ℝ (O x) (-(O ξ))) • (𝓕 f) (O x) := by
        simp only [inner_neg_right, O.inner_map_map]
      _ = ∫ y : E4, Real.fourierChar (inner ℝ y (-(O ξ))) • (𝓕 f) y :=
        hO.integral_comp O.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
          (fun y : E4 => Real.fourierChar (inner ℝ y (-(O ξ))) • (𝓕 f) y)
      _ = f (-(O ξ)) := hinv
  let dual : E4 → E4 := fun v =>
    (1 / Real.sqrt 2 : ℝ) • Q0Mat.toEuclideanLin v
  have hnorm (v : E4) (m : ℕ) (hv : ‖v‖ ^ 2 = 2 * (m : ℝ)) :
      ‖-(O (dual v))‖ ^ 2 = (m : ℝ) := by
    dsimp only [dual]
    rw [norm_neg, O.norm_map, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Q0Mat_norm_sq_q, hv]
    ring
  have hsum : (∑' v : D4, (𝓕 g) (dual (v : E4))) = 24 := by
    refine (tsum_subtype D4 (fun v : E4 => (𝓕 g) (dual v))).trans ?_
    rw [tsum_eq_sum (s := d4Shell 1)]
    · calc
        _ = ∑ _v ∈ d4Shell 1, (1 : ℂ) := by
          refine Finset.sum_congr rfl fun v hv => ?_
          obtain ⟨hvD, hvnorm⟩ := mem_d4Shell_iff.mp hv
          rw [Set.indicator_of_mem (show v ∈ D4 from hvD)]
          exact (hfourier (dual v)).trans
            (hf.1 _ (by simpa only [Nat.cast_one] using hnorm v 1 hvnorm))
        _ = 24 := by
          rw [Finset.sum_const, card_d4Shell_one, nsmul_eq_mul]
          norm_num
    · intro v hv
      by_cases hvD : v ∈ D4
      · obtain ⟨m, hm⟩ := d4_norm_sq_even v hvD
        have hm1 : m ≠ 1 := by
          intro heq
          subst m
          exact hv (mem_d4Shell_iff.mpr ⟨hvD, hm⟩)
        rw [Set.indicator_of_mem hvD]
        exact (hfourier (dual v)).trans (hf.2 _ m (hnorm v m hm) hm1)
      · rw [Set.indicator_of_notMem hvD]
  have hp := poisson_D4_schwartz g
  change (∑' v : D4, (𝓕 f) (O (v : E4))) =
      (1 / 2 : ℂ) * ∑' v : D4, (𝓕 g) (dual (v : E4)) at hp
  rw [hp, hsum]
  norm_num

end ShellRigidity
