-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import FirstShell.Defs
public import ShellRigidity.Claims
public import ShellRigidity.MaskBasic

@[expose] public section
noncomputable section

namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem mask_limit {μ : ℕ → Measure E4} {ν : Measure E4}
    [∀ n, IsFiniteMeasureOnCompacts (μ n)] [IsFiniteMeasureOnCompacts ν]
    (hv : vague μ ν) {A : ℕ → Set ℝ} {B : Set ℝ}
    (ha : ∀ n, prescribed (A n)) (hb : prescribed B)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hr0 : ∀ n, 0 ≤ r n)
    (hnear : ∀ n x, x ∈ A n → ∃ y ∈ B, dist x y ≤ r n)
    (ht : ∀ n, excess (μ n) (A n) ≤ 1 / ((n : ℝ) + 1)) :
    restrictedRadii ν B := by
  obtain ⟨hBc, hBs, hBn, hBz⟩ := mask_basic hb
  let χ : ContDiffBump (0 : E4) := ⟨2, 3, by norm_num, by norm_num⟩
  have hdist (n : ℕ) (t : ℝ) :
      Metric.infDist t B ^ 2 ≤
        2 * Metric.infDist t (A n) ^ 2 + 2 * (r n) ^ 2 := by
    have hA : (A n).Nonempty := by
      refine ⟨1, ?_⟩
      rcases ha n with h | ⟨b, _, h⟩ | ⟨a, d, _, h⟩
      · simp [h]
      · simp [h]
      · simp [h, radii]
    have hd : Metric.infDist t B ≤ Metric.infDist t (A n) + r n := by
      apply sub_le_iff_le_add.mp
      refine (Metric.le_infDist hA).mpr ?_
      intro x hx
      obtain ⟨y, hy, hxy⟩ := hnear n x hx
      have hB : B.Nonempty := ⟨y, hy⟩
      have hty : Metric.infDist t B ≤ dist t y :=
        (Metric.le_infDist hB).mp (le_refl (Metric.infDist t B)) hy
      exact sub_le_iff_le_add.mpr
        (hty.trans ((dist_triangle t x y).trans (add_le_add le_rfl hxy)))
    calc
      Metric.infDist t B ^ 2 ≤ (Metric.infDist t (A n) + r n) ^ 2 := by
        rw [sq, sq]
        exact mul_le_mul hd hd Metric.infDist_nonneg
          (add_nonneg Metric.infDist_nonneg (hr0 n))
      _ ≤ 2 * Metric.infDist t (A n) ^ 2 + 2 * (r n) ^ 2 := by
        nlinarith only [sq_nonneg (Metric.infDist t (A n) - r n)]
  have hpoint (n : ℕ) (x : E4) :
      defect B x ≤ 2 * defect (A n) x + 2 * (r n) ^ 2 * χ x := by
    by_cases hx : ‖x‖ ^ 2 ∈ Set.Icc (1 : ℝ) 4
    · have hm : x ∈ Metric.closedBall (0 : E4) χ.rIn := by
        rw [Metric.mem_closedBall, dist_zero_right]
        change ‖x‖ ≤ 2
        nlinarith only [hx.2, sq_nonneg (‖x‖ - 2)]
      simpa only [defect, if_pos hx, χ.one_of_mem_closedBall hm, mul_one]
        using hdist n (‖x‖ ^ 2)
    · simp only [defect, if_neg hx, mul_zero, zero_add]
      exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (χ.nonneg' x)
  have hint (n : ℕ) :
      (∫ x, defect B x ∂μ n) ≤
        2 * (1 / ((n : ℝ) + 1)) + 2 * (r n) ^ 2 * (∫ x, χ x ∂μ n) := by
    obtain ⟨hAc, hAs, _, _⟩ := mask_basic (ha n)
    have hiA : Integrable (defect (A n)) (μ n) :=
      hAc.integrable_of_hasCompactSupport hAs
    have hiB : Integrable (defect B) (μ n) :=
      hBc.integrable_of_hasCompactSupport hBs
    have hiχ : Integrable (fun x => χ x) (μ n) :=
      χ.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport
    calc
      (∫ x, defect B x ∂μ n) ≤
          ∫ x, (2 * defect (A n) x + 2 * (r n) ^ 2 * χ x) ∂μ n :=
        integral_mono hiB
          ((hiA.const_mul 2).add (hiχ.const_mul (2 * (r n) ^ 2))) (hpoint n)
      _ = 2 * excess (μ n) (A n) + 2 * (r n) ^ 2 * (∫ x, χ x ∂μ n) := by
        rw [excess, integral_add (hiA.const_mul 2) (hiχ.const_mul (2 * (r n) ^ 2)),
          integral_const_mul, integral_const_mul]
      _ ≤ 2 * (1 / ((n : ℝ) + 1)) + 2 * (r n) ^ 2 * (∫ x, χ x ∂μ n) :=
        add_le_add (mul_le_mul_of_nonneg_left (ht n) (by norm_num)) le_rfl
  have hχ := hv (fun x => χ x) χ.continuous χ.hasCompactSupport
  have hlim : Tendsto (fun n : ℕ =>
      2 * (1 / ((n : ℝ) + 1)) + 2 * (r n) ^ 2 * (∫ x, χ x ∂μ n))
      atTop (𝓝 0) := by
    have hu : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have htwo : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2) :=
      tendsto_const_nhds
    simpa only [zero_pow two_ne_zero, mul_zero, zero_mul, add_zero] using
      (htwo.mul hu).add ((htwo.mul (hr.pow 2)).mul hχ)
  have hzero : (∫ x, defect B x ∂ν) = 0 := by
    refine le_antisymm ?_ (integral_nonneg hBn)
    exact le_of_tendsto_of_tendsto (hv (defect B) hBc hBs) hlim
      (Eventually.of_forall hint)
  have hiB : Integrable (defect B) ν :=
    hBc.integrable_of_hasCompactSupport hBs
  have hnn : 0 ≤ᵐ[ν] defect B := Eventually.of_forall hBn
  have hae : ∀ᵐ x ∂ν, defect B x = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnn hiB).mp hzero
  exact hae.mono fun x hx => (hBz x).mp hx

end ShellRigidity
