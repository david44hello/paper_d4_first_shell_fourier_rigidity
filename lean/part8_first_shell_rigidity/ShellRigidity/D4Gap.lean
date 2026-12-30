-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import D4GaussianOptimality.Proofs.AppendixQ_Kernel

/-!
The checkerboard Poisson formula, absolute summability, and lattice norm
identities come from `D4GaussianOptimality`. The two definitions of `D4`
are definitionally equal.

The modulation argument adapts the smooth Fourier character calculation
in `FirstShell.MeasureBasics` and the change of variables in
`FirstShell.GaussianComparison`. Only the definitions are imported from
`FirstShell`.
-/

@[expose] public section
noncomputable section

namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap
open FourierTransform
open D4GaussianOptimality (Q0Mat Q0Mat_norm_sq_q d4_norm_sq_even d4_zero_mem
  poisson_D4_schwartz summable_D4_norm_schwartz)

set_option autoImplicit false

private lemma checkerboard_dual_minimum (v : D4GaussianOptimality.D4)
    (hv : (v : E4) ≠ 0) :
    1 ≤ ‖(1 / Real.sqrt 2 : ℝ) • Q0Mat.toEuclideanLin (v : E4)‖ := by
  obtain ⟨m, hm⟩ := d4_norm_sq_even _ v.property
  have hp : (0 : ℝ) < m := by
    nlinarith [norm_pos_iff.mpr hv]
  have hm1 : 1 ≤ m :=
    Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hp.ne')
  have he : ‖(1 / Real.sqrt 2 : ℝ) • Q0Mat.toEuclideanLin (v : E4)‖ ^ 2 =
      (m : ℝ) := by
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), one_div,
      inv_pow, Real.sq_sqrt (by norm_num), Q0Mat_norm_sq_q, hm]
    ring
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  nlinarith [norm_nonneg ((1 / Real.sqrt 2 : ℝ) • Q0Mat.toEuclideanLin (v : E4))]

private lemma checkerboard_schwartz_sum (g : 𝓢(E4, ℂ))
    (hg : ∀ ξ : E4, 1 ≤ ‖ξ‖ → g ξ = 0) :
    HasSum (fun v : D4 => (𝓕 g) (v : E4)) ((1 / 2 : ℂ) * g 0) := by
  change HasSum (fun v : D4GaussianOptimality.D4 => (𝓕 g) (v : E4))
    ((1 / 2 : ℂ) * g 0)
  have hp := poisson_D4_schwartz (𝓕 g)
  have hff (x : E4) : (𝓕 (𝓕 g)) x = g (-x) := by
    have he : 𝓕⁻ (𝓕 g) = g := FourierTransform.fourierInv_fourier_eq g
    have h := congrArg (fun h : 𝓢(E4, ℂ) => h (-x)) he
    change (𝓕 (𝓕 g)) (- -x) = g (-x) at h
    rwa [neg_neg] at h
  have hoff (v : D4GaussianOptimality.D4) (hv : v ≠ ⟨0, d4_zero_mem⟩) :
      (𝓕 (𝓕 g)) ((1 / Real.sqrt 2 : ℝ) • Q0Mat.toEuclideanLin (v : E4)) = 0 := by
    rw [hff]
    apply hg
    rw [norm_neg]
    exact checkerboard_dual_minimum v (fun h => hv (Subtype.ext h))
  rw [tsum_eq_single (⟨0, d4_zero_mem⟩ : D4GaussianOptimality.D4) hoff] at hp
  simp only [map_zero, smul_zero, hff, neg_zero] at hp
  rw [← hp]
  exact (Summable.of_norm (summable_D4_norm_schwartz (𝓕 g))).hasSum

/-- Pull back a modulated test by an orthogonal transformation. -/
lemma checkerboard_fourier_test (O : E4 ≃ₗᵢ[ℝ] E4) (t : E4)
    (f : 𝓢(E4, ℂ)) (hf : HasCompactSupport f) :
    ∃ g : 𝓢(E4, ℂ),
      (∀ ξ : E4, g ξ = (Real.fourierChar (-(inner ℝ t (O ξ))) : ℂ) * f (O ξ)) ∧
      ∀ x : E4, (𝓕 g) x = (𝓕 f) (O x + t) := by
  let F : E4 → ℂ := fun ξ =>
    (Real.fourierChar (-(inner ℝ t ξ)) : ℂ) * f ξ
  have hphase : ContDiff ℝ (⊤ : ℕ∞)
      (fun ξ : E4 => (Real.fourierChar (-(inner ℝ t ξ)) : ℂ)) := by
    have heq : (fun ξ : E4 => (Real.fourierChar (-(inner ℝ t ξ)) : ℂ)) =
        fun ξ : E4 =>
          Complex.exp (((2 * Real.pi * (-(inner ℝ t ξ)) : ℝ) : ℂ) * Complex.I) := by
      funext ξ
      rw [Real.fourierChar_apply]
    rw [heq]
    exact Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul ((innerSL ℝ t).contDiff.neg))).mul contDiff_const)
  have hFcd : ContDiff ℝ (⊤ : ℕ∞) F := hphase.mul f.smooth'
  have hFcs : HasCompactSupport F := hf.mul_left
  let u : 𝓢(E4, ℂ) := hFcs.toSchwartzMap hFcd
  let g : 𝓢(E4, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ O.toContinuousLinearEquiv u
  have hg (ξ : E4) :
      g ξ = (Real.fourierChar (-(inner ℝ t (O ξ))) : ℂ) * f (O ξ) := rfl
  refine ⟨g, hg, ?_⟩
  intro x
  have hvol : MeasurePreserving O (volume : Measure E4) (volume : Measure E4) :=
    O.measurePreserving
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
  change (∫ ξ : E4, Real.fourierChar (-(inner ℝ ξ x)) • g ξ) =
    ∫ ξ : E4, Real.fourierChar (-(inner ℝ ξ (O x + t))) • f ξ
  refine Eq.trans ?_ (hvol.integral_comp
    O.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
    (fun ξ : E4 => Real.fourierChar (-(inner ℝ ξ (O x + t))) • f ξ))
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  change Real.fourierChar (-(inner ℝ ξ x)) • g ξ =
    Real.fourierChar (-(inner ℝ (O ξ) (O x + t))) • f (O ξ)
  have harg : -(inner ℝ (O ξ) (O x + t)) =
      -(inner ℝ ξ x) + -(inner ℝ t (O ξ)) := by
    rw [inner_add_right, O.inner_map_map, real_inner_comm t (O ξ)]
    ring
  simp only [hg, harg, Real.fourierChar.map_add_eq_mul, Circle.smul_def,
    Circle.coe_mul, smul_eq_mul, mul_assoc]

/-- Every translated orthogonal image of the checkerboard has the open unit Fourier gap. -/
theorem checkerboard_gap (O : E4 ≃ₗᵢ[ℝ] E4) (t : E4) :
    (CountingMeasure.translate t
      (CountingMeasure.pushIso O CountingMeasure.d4)).UnitGap := by
  intro f hf hs
  obtain ⟨g, hg, hfg⟩ := checkerboard_fourier_test O t f hf
  have hg0 : g 0 = f 0 := by
    simp [hg]
  have hvanish (ξ : E4) (hξ : 1 ≤ ‖ξ‖) : g ξ = 0 := by
    have hz : f (O ξ) = 0 := by
      by_contra hn
      have hm := hs (subset_tsupport (f : E4 → ℂ)
        (show O ξ ∈ Function.support (f : E4 → ℂ) from hn))
      rw [Metric.mem_ball, dist_zero_right, O.norm_map] at hm
      exact (not_lt.mpr hξ) hm
    rw [hg, hz, mul_zero]
  have hsum := checkerboard_schwartz_sum g hvanish
  rw [hg0] at hsum
  let X := CountingMeasure.translate t (CountingMeasure.pushIso O CountingMeasure.d4)
  let term : E4 → ℂ := fun x => (X.mult x : ℂ) * (𝓕 f) x
  let j : D4 → E4 := fun v => O (v : E4) + t
  have hj : Function.Injective j := by
    intro u v huv
    change O (u : E4) + t = O (v : E4) + t at huv
    exact Subtype.ext (O.injective (add_right_cancel huv))
  have hoff : ∀ x ∉ Set.range j, term x = 0 := by
    intro x hx
    have hn : O.symm (x - t) ∉ D4 := by
      intro h
      exact hx ⟨⟨O.symm (x - t), h⟩, by simp [j]⟩
    rw [map_sub] at hn
    simp [term, X, CountingMeasure.translate, CountingMeasure.pushIso,
      CountingMeasure.d4, hn]
  have hcomp : term ∘ j = (fun v : D4 => (𝓕 g) (v : E4)) := by
    funext v
    simp [term, X, j, CountingMeasure.translate, CountingMeasure.pushIso,
      CountingMeasure.d4, v.property, hfg]
  change HasSum term ((1 / 2 : ℂ) * f 0)
  apply (hj.hasSum_iff hoff).mp
  rw [hcomp]
  exact hsum

end ShellRigidity
