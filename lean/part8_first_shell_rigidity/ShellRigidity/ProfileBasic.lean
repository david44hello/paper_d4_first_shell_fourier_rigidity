-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Filters

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FirstShell.UnitGapBasics FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem probe_fourier {g : 𝓢(E4, ℂ)} (hg : probe g) (p : E4) :
    (𝓕⁻ g) p = (𝓕 g) p ∧ (𝓕 g) (-p) = (𝓕 g) p ∧ ((𝓕 g) p).im = 0 := by
  have hF (x : E4) : (𝓕 g) x =
      ∫ ξ : E4, Real.fourierChar (-(inner ℝ ξ x)) • g ξ ∂volume :=
    congrFun (SchwartzMap.fourier_coe g) x
  have hI : (𝓕⁻ g) p =
      ∫ ξ : E4, Real.fourierChar (inner ℝ ξ p) • g ξ ∂volume := by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  have heven : ∀ ξ : E4, g (-ξ) = g ξ := fun ξ => (hg.2 ξ).1
  have heq : (𝓕⁻ g) p = (𝓕 g) p := by
    rw [hI, hF]
    have hneg := MeasureTheory.integral_neg_eq_self
      (fun ξ : E4 => Real.fourierChar (-(inner ℝ ξ p)) • g ξ) volume
    rw [← hneg]
    simp only [inner_neg_left, neg_neg, heven]
  have hreflect : (𝓕 g) (-p) = (𝓕⁻ g) p := by
    rw [hF, hI]
    simp only [inner_neg_right, neg_neg]
  refine ⟨heq, hreflect.trans heq, ?_⟩
  have hconj : starRingEnd ℂ ((𝓕⁻ g) p) = (𝓕 g) p := by
    rw [hI, hF, ← integral_conj]
    congr 1
    funext ξ
    have hreal : starRingEnd ℂ (g ξ) = g ξ := by
      apply Complex.ext
      · rfl
      · change -(g ξ).im = (g ξ).im
        rw [(hg.2 ξ).2, neg_zero]
    rw [Circle.smul_def, smul_eq_mul, Circle.smul_def, smul_eq_mul,
      map_mul, hreal, ← Circle.coe_inv_eq_conj, Real.fourierChar.map_neg_eq_inv]
  rw [heq] at hconj
  have him := congrArg Complex.im hconj
  change -((𝓕 g) p).im = ((𝓕 g) p).im at him
  linarith

theorem filtered_profile {g : 𝓢(E4, ℂ)} (hg : probe g) (X : CountingMeasure) :
    filtered g X 0 = aggregate (profile g) X := by
  unfold filtered aggregate profile
  refine tsum_congr fun p => ?_
  simp only [zero_sub, (probe_fourier hg (-p)).1, (probe_fourier hg p).2.1]
  ring

theorem probe_sub {f g : 𝓢(E4, ℂ)} (hf : probe f) (hg : probe g) :
    probe (f - g) := by
  constructor
  · exact hf.1.sub hg.1
  · intro ξ
    change f (-ξ) - g (-ξ) = f ξ - g ξ ∧ (f ξ - g ξ).im = 0
    rw [(hf.2 ξ).1, (hg.2 ξ).1, Complex.sub_im, (hf.2 ξ).2, (hg.2 ξ).2, sub_zero]
    exact ⟨rfl, rfl⟩

end ShellRigidity
