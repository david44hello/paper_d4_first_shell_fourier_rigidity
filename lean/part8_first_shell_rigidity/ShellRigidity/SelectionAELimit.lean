-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Projection

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem selection_ae {P : Measure CountingMeasure} {η : Measure E4}
    {S K : Set E4} {g : ℕ → Test} {J : Measure Sample}
    (hp : StationaryUnitGapLaw P) (hη : IsDiffraction P η)
    (hf : fast η S K g) (hj : projection P η S J) :
    ∀ᵐ ω ∂J, ω.2 0 = raw g ω.1 0 := by
  obtain ⟨hJ, g', K', hK', hg', hi', ht', hfi, hft⟩ := hj
  have hprobe (n : ℕ) : probe (g' n) :=
    ⟨HasCompactSupport.of_support_subset_isCompact hK'
      ((subset_tsupport (g' n)).trans (hg' n).1), (hg' n).2⟩
  let x (ω : Sample) : ℝ := ω.2 0
  let y (ω : Sample) : ℝ := raw g ω.1 0
  let u (n : ℕ) (ω : Sample) : ℝ := (filtered (g n) ω.1 0 - y ω) ^ 2
  let v (n : ℕ) (ω : Sample) : ℝ :=
    (filtered (g n) ω.1 0 - filtered (g' n) ω.1 0) ^ 2
  let w (n : ℕ) (ω : Sample) : ℝ := (filtered (g' n) ω.1 0 - x ω) ^ 2
  -- Transfer the mean-square limit through the first marginal.
  have hraw := raw_ms hp hη hf
  rw [← hJ.2.1] at hraw
  have hm : AEMeasurable (Prod.fst : Sample → CountingMeasure) J :=
    measurable_fst.aemeasurable
  have hu (n : ℕ) : Integrable (u n) J :=
    (integrable_map_measure (hraw.1 n).aestronglyMeasurable hm).mp (hraw.1 n)
  have htu : Tendsto (fun n => ∫ ω, u n ω ∂J) atTop (𝓝 0) :=
    hraw.2.congr' (Eventually.of_forall fun n =>
      integral_map hm (hraw.1 n).aestronglyMeasurable)
  have hw (n : ℕ) : Integrable (w n) J := hfi n
  have htw : Tendsto (fun n => ∫ ω, w n ω ∂J) atTop (𝓝 0) := hft
  -- Compare the two approximations through their common spectral target.
  have hv (n : ℕ) : Integrable (v n) J ∧
      (∫ ω, v n ω ∂J) = ∫ ξ, ‖g n ξ - g' n ξ‖ ^ 2 ∂η :=
    joint_distance hp hη hJ (hf.2.1 n).2 (hprobe n)
  have htv : Tendsto (fun n => ∫ ω, v n ω ∂J) atTop (𝓝 0) := by
    let χ : E4 → ℂ := S.indicator (fun _ => (1 : ℂ))
    let a (n : ℕ) (ξ : E4) : ℝ := ‖g n ξ - χ ξ‖ ^ 2
    let b (n : ℕ) (ξ : E4) : ℝ := ‖g' n ξ - χ ξ‖ ^ 2
    have ha (n : ℕ) : Integrable (a n) η := hf.2.2.1 n
    have hb (n : ℕ) : Integrable (b n) η := hi' n
    have ht : Tendsto
        (fun n => 2 * ((∫ ξ, a n ξ ∂η) + (∫ ξ, b n ξ ∂η)))
        atTop (𝓝 0) := by
      simpa only [add_zero, mul_zero] using
        ((fast_tendsto hf).add ht').const_mul (2 : ℝ)
    have hnn (n : ℕ) : 0 ≤ ∫ ω, v n ω ∂J :=
      integral_nonneg fun _ => sq_nonneg _
    refine squeeze_zero hnn ?_ ht
    intro n
    rw [(hv n).2]
    have hdom (ξ : E4) :
        ‖g n ξ - g' n ξ‖ ^ 2 ≤ 2 * (a n ξ + b n ξ) := by
      have htri : ‖g n ξ - g' n ξ‖ ≤ ‖g n ξ - χ ξ‖ + ‖g' n ξ - χ ξ‖ := by
        simpa only [sub_sub_sub_cancel_right] using
          norm_sub_le (g n ξ - χ ξ) (g' n ξ - χ ξ)
      refine (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans ?_
      dsimp only [a, b]
      nlinarith only [sq_nonneg (‖g n ξ - χ ξ‖ - ‖g' n ξ - χ ξ‖)]
    have hmajor : Integrable (fun ξ => 2 * (a n ξ + b n ξ)) η :=
      ((ha n).add (hb n)).const_mul 2
    have hc : Continuous (fun ξ => ‖g n ξ - g' n ξ‖ ^ 2) :=
      ((g n).continuous.sub (g' n).continuous).norm.pow 2
    have hd : Integrable (fun ξ => ‖g n ξ - g' n ξ‖ ^ 2) η := by
      refine hmajor.mono' hc.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hdom ξ
    calc
      _ ≤ ∫ ξ, 2 * (a n ξ + b n ξ) ∂η := integral_mono hd hmajor hdom
      _ = 2 * ((∫ ξ, a n ξ ∂η) + (∫ ξ, b n ξ ∂η)) := by
        rw [integral_const_mul, integral_add (ha n) (hb n)]
  -- The squared difference of the limits is dominated by the three errors.
  let D (n : ℕ) (ω : Sample) : ℝ := 3 * (u n ω + v n ω + w n ω)
  have hsq (s t a b : ℝ) :
      (s - t) ^ 2 ≤ 3 * ((a - t) ^ 2 + (a - b) ^ 2 + (b - s) ^ 2) := by
    nlinarith only [sq_nonneg ((a - t) - (b - a)),
      sq_nonneg ((b - a) - (s - b)), sq_nonneg ((s - b) - (a - t))]
  have hdom (n : ℕ) (ω : Sample) : (x ω - y ω) ^ 2 ≤ D n ω :=
    hsq (x ω) (y ω) (filtered (g n) ω.1 0) (filtered (g' n) ω.1 0)
  have huv (n : ℕ) : Integrable (fun ω => u n ω + v n ω) J :=
    (hu n).add (hv n).1
  have hD (n : ℕ) : Integrable (D n) J :=
    ((huv n).add (hw n)).const_mul 3
  have hi : Integrable (fun ω => (x ω - y ω) ^ 2) J := by
    have hx : Measurable x :=
      (show Continuous (fun F : C(E4, ℝ) => F 0) by fun_prop).measurable.comp
        measurable_snd
    have hp₀ : Measurable (fun ω : Sample => (ω.1, (0 : E4))) :=
      measurable_fst.prodMk measurable_const
    have hy : Measurable y := (measurable_raw g).comp hp₀
    refine (hD 0).mono' ((hx.sub hy).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hdom 0 ω
  have hlim : Tendsto (fun n => ∫ ω, D n ω ∂J) atTop (𝓝 0) := by
    have ht := ((htu.add htv).add htw).const_mul (3 : ℝ)
    simp only [add_zero, mul_zero] at ht
    refine ht.congr' (Eventually.of_forall fun n => ?_)
    dsimp only [D]
    rw [integral_const_mul, integral_add (huv n) (hw n),
      integral_add (hu n) (hv n).1]
  have hzero : (∫ ω, (x ω - y ω) ^ 2 ∂J) = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun _ => sq_nonneg _)
    exact ge_of_tendsto hlim
      (Eventually.of_forall fun n => integral_mono hi (hD n) (hdom n))
  have hnn : 0 ≤ᵐ[J] (fun ω => (x ω - y ω) ^ 2) :=
    Eventually.of_forall fun _ => sq_nonneg _
  have heq : ∀ᵐ ω ∂J, (x ω - y ω) ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnn hi).mp hzero
  exact heq.mono fun ω hω => sub_eq_zero.mp (sq_eq_zero_iff.mp hω)

end ShellRigidity
