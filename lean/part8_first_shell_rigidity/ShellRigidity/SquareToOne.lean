-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.ProjectionSetup
public import ShellRigidity.Multiplication

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FirstShell.UnitGapBasics FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem ms_l1 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {u : ℕ → Ω → ℝ} {v : Ω → ℝ} (hm : ∀ n, Measurable (u n)) (hv : Measurable v)
    (h : convergesMS P u v) :
    (∀ n, Integrable (fun X => |u n X - v X|) P) ∧
      Tendsto (fun n => ∫ X, |u n X - v X| ∂P) atTop (𝓝 0) := by
  obtain ⟨hsq, hlim⟩ := h
  have hquad (x t : ℝ) : 2 * t * |x| ≤ x ^ 2 + t ^ 2 := by
    rw [← sq_abs x]
    nlinarith only [sq_nonneg (|x| - t)]
  have hi (n : ℕ) : Integrable (fun X => |u n X - v X|) P := by
    have hd : Integrable (fun X => u n X - v X) P := by
      refine ((hsq n).add (integrable_const (1 : ℝ))).mono'
        ((hm n).sub hv).aestronglyMeasurable (Eventually.of_forall fun X => ?_)
      change ‖u n X - v X‖ ≤ (u n X - v X) ^ 2 + 1
      rw [Real.norm_eq_abs]
      linarith only [hquad (u n X - v X) 1, abs_nonneg (u n X - v X)]
    exact hd.abs
  refine ⟨hi, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  have hsmall : ∀ᶠ n in atTop, (∫ X, (u n X - v X) ^ 2 ∂P) < ε ^ 2 :=
    hlim.eventually (Iio_mem_nhds (sq_pos_of_pos hε))
  filter_upwards [hsmall] with n hn
  have hc : Integrable (fun _ : Ω => ε ^ 2) P := integrable_const _
  have hbound :
      2 * ε * (∫ X, |u n X - v X| ∂P) ≤
        (∫ X, (u n X - v X) ^ 2 ∂P) + ε ^ 2 := by
    calc
      _ ≤ ∫ X, ((u n X - v X) ^ 2 + ε ^ 2) ∂P := by
        rw [← integral_const_mul]
        exact integral_mono ((hi n).const_mul (2 * ε)) ((hsq n).add hc)
          (fun X => hquad (u n X - v X) ε)
      _ = _ := by
        rw [integral_add (hsq n) hc, integral_const]
        simp
  have hnn : 0 ≤ ∫ X, |u n X - v X| ∂P :=
    integral_nonneg fun _ => abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  refine lt_of_not_ge fun hle => ?_
  have hlow := mul_le_mul_of_nonneg_left hle (show 0 ≤ 2 * ε by positivity)
  nlinarith only [hlow, hbound, hn]

theorem l1_unique {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {u : ℕ → Ω → ℝ} {f g : Ω → ℝ}
    (hf : ∀ n, Integrable (fun X => |u n X - f X|) P)
    (hg : ∀ n, Integrable (fun X => |u n X - g X|) P)
    (hl : Tendsto (fun n => ∫ X, |u n X - f X| ∂P) atTop (𝓝 0))
    (hl' : Tendsto (fun n => ∫ X, |u n X - g X| ∂P) atTop (𝓝 0))
    (hm : Measurable f) (hm' : Measurable g) : f =ᵐ[P] g := by
  have htri (n : ℕ) (X : Ω) :
      |f X - g X| ≤ |u n X - f X| + |u n X - g X| := by
    have ht := dist_triangle (f X) (u n X) (g X)
    rw [dist_comm (f X) (u n X)] at ht
    simpa only [Real.dist_eq] using ht
  have hi : Integrable (fun X => |f X - g X|) P := by
    have hd : Integrable (fun X => f X - g X) P := by
      refine ((hf 0).add (hg 0)).mono' (hm.sub hm').aestronglyMeasurable
        (Eventually.of_forall fun X => ?_)
      change ‖f X - g X‖ ≤ |u 0 X - f X| + |u 0 X - g X|
      rw [Real.norm_eq_abs]
      exact htri 0 X
    exact hd.abs
  have hlim : Tendsto (fun n => (∫ X, |u n X - f X| ∂P) +
      (∫ X, |u n X - g X| ∂P)) atTop (𝓝 0) := by
    simpa only [add_zero] using hl.add hl'
  have hzero : (∫ X, |f X - g X| ∂P) = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun _ => abs_nonneg _)
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim
      (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [← integral_add (hf n) (hg n)]
    exact integral_mono hi ((hf n).add (hg n)) (htri n)
  have hnn : 0 ≤ᵐ[P] (fun X => |f X - g X|) :=
    Eventually.of_forall fun _ => abs_nonneg _
  have hae : ∀ᵐ X ∂P, |f X - g X| = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnn hi).mp hzero
  exact hae.mono fun X hX => sub_eq_zero.mp (abs_eq_zero.mp hX)

end ShellRigidity
