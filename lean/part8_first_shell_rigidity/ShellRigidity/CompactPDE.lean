-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import FirstShell.Defs
public import ShellRigidity.Weak

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap
open scoped InnerProductSpace
open FourierTransform

set_option autoImplicit false

section

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

private def coordD (v : E4) (u : E4 → V) (x : E4) : V :=
  fderiv ℝ u x v

private lemma coordD_continuous {u : E4 → V} (hu : ContDiff ℝ 1 u)
    (v : E4) : Continuous (coordD v u) := by
  have h : ContDiff ℝ 0 (fderiv ℝ u) :=
    hu.fderiv_right (by simp)
  exact (ContinuousLinearMap.apply ℝ V v).continuous.comp h.continuous

private lemma coordD_one {u : E4 → V} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (v : E4) : ContDiff ℝ 1 (coordD v u) := by
  have h : ContDiff ℝ 1 (fderiv ℝ u) :=
    hu.fderiv_right (by simp)
  exact (ContinuousLinearMap.apply ℝ V v).contDiff.comp h

private lemma coordD_twice {u : E4 → V} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (v x : E4) :
    coordD v (coordD v u) x = iteratedFDeriv ℝ 2 u x (fun _ => v) := by
  let ev : (E4 →L[ℝ] V) →L[ℝ] V := ContinuousLinearMap.apply ℝ V v
  have h : ContDiff ℝ 1 (fderiv ℝ u) :=
    hu.fderiv_right (by simp)
  have he : fderiv ℝ (coordD v u) x =
      ev.comp (fderiv ℝ (fderiv ℝ u) x) :=
    (ev.hasFDerivAt.comp x
      (h.differentiable one_ne_zero x).hasFDerivAt).fderiv
  change fderiv ℝ (coordD v u) x v =
    iteratedFDeriv ℝ (0 + 1 + 1) u x (fun _ => v)
  rw [he, iteratedFDeriv_succ_apply_right,
    iteratedFDeriv_succ_apply_right, iteratedFDeriv_zero_apply] <;> rfl

end

private lemma coordD_ofReal {u : E4 → ℝ} (hu : ContDiff ℝ 1 u)
    (v : E4) :
    coordD v (fun x => (u x : ℂ)) = fun x => Complex.ofReal (coordD v u x) := by
  funext x
  have he : fderiv ℝ (fun y => (u y : ℂ)) x =
      Complex.ofRealCLM.comp (fderiv ℝ u x) :=
    (Complex.ofRealCLM.hasFDerivAt.comp x
      (hu.differentiable one_ne_zero x).hasFDerivAt).fderiv
  change fderiv ℝ (fun y => (u y : ℂ)) x v = _
  rw [he] <;> rfl

private lemma coordD_compact {u : E4 → ℂ} (hc : HasCompactSupport u)
    (v : E4) : HasCompactSupport (coordD v u) := by
  have hK : IsCompact (tsupport u) := hc
  refine HasCompactSupport.of_support_subset_isCompact hK ?_
  intro x hx
  change fderiv ℝ u x v ≠ 0 at hx
  by_contra hout
  have hn : (tsupport u)ᶜ ∈ 𝓝 x :=
    hK.isClosed.isOpen_compl.mem_nhds hout
  have he : u =ᶠ[𝓝 x] (fun _ => (0 : ℂ)) := by
    filter_upwards [hn] with y hy
    change u y = 0
    by_contra hne
    exact hy (subset_tsupport u hne)
  have hz : HasFDerivAt (fun _ : E4 => (0 : ℂ))
      (0 : E4 →L[ℝ] ℂ) x := by
    apply hasFDerivAt_const
  have hd : fderiv ℝ u x = 0 :=
    (hz.congr_of_eventuallyEq he).fderiv
  apply hx
  rw [hd] <;> rfl

-- Differentiate the translation-invariant integral of a compactly supported
-- function. All sufficiently small translates of its derivative have a
-- common compact support.
private lemma integral_compact_direction (v : E4) {p q : E4 → ℂ}
    (hp : Continuous p) (hpc : HasCompactSupport p)
    (hq : Continuous q) (hqc : HasCompactSupport q)
    (hd : ∀ (x : E4) (t : ℝ),
      HasDerivAt (fun s : ℝ => p (x + s • v)) (q (x + t • v)) t) :
    (∫ x : E4, q x ∂volume) = 0 := by
  let U (t : ℝ) (x : E4) := p (x + t • v)
  let W (t : ℝ) (x : E4) := q (x + t • v)
  let J : Set ℝ := Set.Icc (-1) 1
  have hJ : IsCompact J := isCompact_Icc
  have hJ0 : J ∈ 𝓝 (0 : ℝ) :=
    Icc_mem_nhds (by norm_num) (by norm_num)
  let K : Set E4 :=
    (fun z : ℝ × E4 => z.2 - z.1 • v) '' (J ×ˢ tsupport q)
  have hsq : IsCompact (tsupport q) := hqc
  have hK : IsCompact K := by
    have hsub : Continuous (fun z : ℝ × E4 => z.2 - z.1 • v) := by
      fun_prop
    exact (hJ.prod hsq).image hsub
  have htr (t : ℝ) : Continuous (fun x : E4 => x + t • v) :=
    continuous_id.add continuous_const
  have hW : Continuous (fun z : ℝ × E4 => W z.1 z.2) := by
    have ha : Continuous (fun z : ℝ × E4 => z.2 + z.1 • v) := by
      fun_prop
    exact hq.comp ha
  obtain ⟨M, hM⟩ :=
    (hJ.prod hK).exists_bound_of_continuousOn hW.continuousOn
  let B : E4 → ℝ := K.indicator (fun _ => M)
  have hfin : volume K < ∞ := hK.measure_lt_top
  have hB : Integrable B volume :=
    (integrableOn_const (C := M) hfin.ne).integrable_indicator hK.measurableSet
  have hbound : ∀ᵐ x ∂(volume : Measure E4), ∀ t ∈ J, ‖W t x‖ ≤ B x := by
    refine Eventually.of_forall fun x t ht => ?_
    by_cases hx : x ∈ K
    · unfold B
      rw [Set.indicator_of_mem hx]
      exact hM (t, x) ⟨ht, hx⟩
    · have hz : W t x = 0 := by
        by_contra hne
        have hy : x + t • v ∈ tsupport q := subset_tsupport q hne
        apply hx
        exact ⟨(t, x + t • v), ⟨ht, hy⟩, add_sub_cancel_right _ _⟩
      simp [B, hx, hz]
  have hmeas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (U t) volume :=
    Eventually.of_forall fun t => (hp.comp (htr t)).aestronglyMeasurable
  have hU0 : U 0 = p := by
    funext x
    simp [U]
  have hint : Integrable (U 0) volume := by
    rw [hU0]
    exact hp.integrable_of_hasCompactSupport hpc
  have hmeas' : AEStronglyMeasurable (W 0) volume :=
    (hq.comp (htr 0)).aestronglyMeasurable
  have hdiff : ∀ᵐ x ∂(volume : Measure E4), ∀ t ∈ J,
      HasDerivAt (fun s : ℝ => U s x) (W t x) t :=
    Eventually.of_forall fun x t _ => hd x t
  have hder := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := U) (F' := W) (bound := B)
    hJ0 hmeas hint hmeas' hbound hB hdiff).2
  have hconst : (fun t : ℝ => ∫ x : E4, U t x ∂volume) =
      (fun _ : ℝ => ∫ x : E4, p x ∂volume) := by
    funext t
    exact MeasureTheory.integral_add_right_eq_self (μ := volume) p (t • v)
  have hz : HasDerivAt (fun t : ℝ => ∫ x : E4, U t x ∂volume) 0 0 := by
    rw [hconst]
    exact hasDerivAt_const _ _
  have he : (∫ x : E4, W 0 x ∂volume) = 0 := hder.unique hz
  simpa only [W, zero_smul, add_zero] using he

private lemma compact_ibp (v : E4) {u w : E4 → ℂ}
    (hu : ContDiff ℝ 1 u) (hw : ContDiff ℝ 1 w)
    (hc : HasCompactSupport w) :
    (∫ x : E4, u x * coordD v w x ∂volume) =
      -(∫ x : E4, coordD v u x * w x ∂volume) := by
  let L (x : E4) := coordD v u x * w x
  let R (x : E4) := u x * coordD v w x
  have hL : Continuous L := (coordD_continuous hu v).mul hw.continuous
  have hR : Continuous R := hu.continuous.mul (coordD_continuous hw v)
  have cL : HasCompactSupport L := hc.mul_left
  have cR : HasCompactSupport R := (coordD_compact hc v).mul_left
  have hz : (∫ x : E4, L x + R x ∂volume) = 0 := by
    refine integral_compact_direction v
      (p := fun x => u x * w x) (q := fun x => L x + R x)
      (hu.continuous.mul hw.continuous) hc.mul_left
      (hL.add hR) (cL.add cR) ?_
    intro x t
    have hline : HasDerivAt (fun s : ℝ => x + s • v) v t := by
      simpa only [id_eq, one_smul] using
        ((hasDerivAt_id t).smul_const v).const_add x
    have hu' : HasDerivAt (fun s : ℝ => u (x + s • v))
        (coordD v u (x + t • v)) t :=
      (hu.differentiable one_ne_zero
        (x + t • v)).hasFDerivAt.comp_hasDerivAt t hline
    have hw' : HasDerivAt (fun s : ℝ => w (x + s • v))
        (coordD v w (x + t • v)) t :=
      (hw.differentiable one_ne_zero
        (x + t • v)).hasFDerivAt.comp_hasDerivAt t hline
    exact hu'.mul hw'
  rw [integral_add (hL.integrable_of_hasCompactSupport cL)
    (hR.integrable_of_hasCompactSupport cR), add_comm] at hz
  exact eq_neg_of_add_eq_zero_left hz

private lemma compact_ibp_twice (v : E4) {u w : E4 → ℂ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hc : HasCompactSupport w) :
    Integrable (fun x : E4 =>
      u x * coordD v (coordD v w) x - coordD v (coordD v u) x * w x) volume ∧
      (∫ x : E4, u x * coordD v (coordD v w) x -
        coordD v (coordD v u) x * w x ∂volume) = 0 := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by simp)
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by simp)
  have hdu := coordD_one hu v
  have hdw := coordD_one hw v
  have hcw := coordD_compact hc v
  have hleft : Integrable (fun x : E4 =>
      u x * coordD v (coordD v w) x) volume :=
    (hu.continuous.mul (coordD_continuous hdw v)).integrable_of_hasCompactSupport
      (coordD_compact hcw v).mul_left
  have hright : Integrable (fun x : E4 =>
      coordD v (coordD v u) x * w x) volume :=
    ((coordD_continuous hdu v).mul hw.continuous).integrable_of_hasCompactSupport
      hc.mul_left
  refine ⟨hleft.sub hright, ?_⟩
  rw [integral_sub hleft hright, compact_ibp v hu1 hdw hcw,
    compact_ibp v hdu hw1 hc, neg_neg, sub_self]

theorem compact_pde {f : Field} (hm : mono f) (g : Test)
    (hc : HasCompactSupport g) :
    ∫ y : E4, (f y : ℂ) *
      ((∑ i : Fin 4, iteratedFDeriv ℝ 2 g y (fun _ => axis i)) +
        4 * (Real.pi : ℂ)^2 * g y) ∂volume = 0 := by
  let F : E4 → ℂ := fun x => (f x : ℂ)
  have hF : ContDiff ℝ (⊤ : ℕ∞) F :=
    Complex.ofRealCLM.contDiff.comp hm.1
  have hf1 : ContDiff ℝ 1 f := hm.1.of_le (by simp)
  have hpde (x : E4) :
      (∑ i : Fin 4, coordD (axis i) (coordD (axis i) F) x) +
        4 * (Real.pi : ℂ)^2 * F x = 0 := by
    have hsecond (v : E4) :
        coordD v (coordD v F) x =
          (iteratedFDeriv ℝ 2 f x (fun _ => v) : ℂ) := by
      unfold F
      rw [coordD_ofReal hf1 v, coordD_ofReal (coordD_one hm.1 v) v]
      exact congrArg Complex.ofReal (coordD_twice hm.1 v x)
    simp_rw [hsecond]
    have h := congrArg Complex.ofReal (hm.2 x)
    simp only [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_zero,
      show ((4 : ℝ) : ℂ) = 4 by norm_num] at h
    exact h
  let U (i : Fin 4) (x : E4) : ℂ :=
    F x * coordD (axis i) (coordD (axis i) g) x -
      coordD (axis i) (coordD (axis i) F) x * g x
  have hU (i : Fin 4) :
      Integrable (U i) volume ∧ (∫ x : E4, U i x ∂volume) = 0 :=
    compact_ibp_twice (axis i) hF g.smooth' hc
  calc
    _ = ∫ y : E4, ∑ i : Fin 4, U i y ∂volume := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      change F y * ((∑ i : Fin 4, iteratedFDeriv ℝ 2 g y (fun _ => axis i)) +
        4 * (Real.pi : ℂ)^2 * g y) = ∑ i : Fin 4, U i y
      have htw (i : Fin 4) : coordD (axis i) (coordD (axis i) (⇑g)) y =
          iteratedFDeriv ℝ 2 (⇑g) y (fun _ => axis i) :=
        coordD_twice (u := ⇑g) g.smooth' (axis i) y
      simp only [U, htw, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul]
      rw [eq_neg_of_add_eq_zero_left (hpde y)]
      ring
    _ = ∑ i : Fin 4, ∫ y : E4, U i y ∂volume := by
      apply integral_finsetSum
      intro i _
      exact (hU i).1
    _ = 0 := Finset.sum_eq_zero fun i _ => (hU i).2

end ShellRigidity

end

end
