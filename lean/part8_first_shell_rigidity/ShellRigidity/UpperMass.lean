-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Claims

@[expose] public section
noncomputable section

namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem upper_mass {μ : ℕ → Measure E4} {ν : Measure E4}
    [∀ n, IsFiniteMeasureOnCompacts (μ n)] [IsFiniteMeasureOnCompacts ν]
    (hv : vague μ ν)
    (h : ∀ᶠ n : ℕ in atTop, 24 - (1 : ℝ) / ((n : ℝ) + 1) ≤ shellMass (μ n)) :
    24 ≤ shellMass ν := by
  let S := Metric.sphere (0 : E4) 1
  have hS : MeasurableSet S := Metric.isClosed_sphere.measurableSet
  have hSc : IsCompact S := isCompact_sphere (0 : E4) 1
  have hmem (x : E4) : x ∈ S ↔ ‖x‖ = 1 := by
    simp only [S, Metric.mem_sphere, dist_zero_right]
  let χ : E4 → ℝ := S.indicator (fun _ => (1 : ℝ))
  have hmass (ρ : Measure E4) : shellMass ρ = ∫ x, χ x ∂ρ := by
    change ρ.real S = ∫ x, S.indicator (fun _ => (1 : ℝ)) x ∂ρ
    rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one]
  have hχint (ρ : Measure E4) [IsFiniteMeasureOnCompacts ρ] :
      Integrable χ ρ := by
    have hfin : ρ S ≠ ⊤ := hSc.measure_lt_top.ne
    exact (integrableOn_const hfin).integrable_indicator hS
  let f : ℕ → E4 → ℝ :=
    fun k x => max (1 - |‖x‖ - 1| * ((k : ℝ) + 1)) 0
  have hc (k : ℕ) : Continuous (f k) := by
    dsimp only [f]
    fun_prop
  have hnn (k : ℕ) (x : E4) : 0 ≤ f k x :=
    le_max_right _ _
  have hone (k : ℕ) (x : E4) (hx : x ∈ S) : f k x = 1 := by
    simp [f, (hmem x).mp hx]
  have hzero (k : ℕ) (x : E4)
      (hx : 1 / ((k : ℝ) + 1) ≤ |‖x‖ - 1|) : f k x = 0 := by
    have hk : 0 < (k : ℝ) + 1 := by positivity
    exact max_eq_right (sub_nonpos.mpr ((div_le_iff₀ hk).mp hx))
  have hcs (k : ℕ) : HasCompactSupport (f k) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : E4) 2) ?_
    intro x hx
    change f k x ≠ 0 at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! hnorm
    apply hx
    apply hzero
    have hr : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    exact hr.trans ((show 1 ≤ ‖x‖ - 1 by linarith).trans
      (le_abs_self (‖x‖ - 1)))
  have hdom (k : ℕ) (x : E4) : ‖f k x‖ ≤ f 0 x := by
    rw [Real.norm_of_nonneg (hnn k x)]
    dsimp only [f]
    refine max_le_max ?_ le_rfl
    simp only [Nat.cast_zero, zero_add, mul_add, mul_one]
    linarith [mul_nonneg (abs_nonneg (‖x‖ - 1)) (Nat.cast_nonneg (α := ℝ) k)]
  have hmajor (k : ℕ) (x : E4) : χ x ≤ f k x := by
    dsimp only [χ]
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, hone k x hx]
    · rw [Set.indicator_of_notMem hx]
      exact hnn k x
  have hε : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hpt (x : E4) : Tendsto (fun k => f k x) atTop (𝓝 (χ x)) := by
    dsimp only [χ]
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      exact tendsto_const_nhds.congr'
        (Eventually.of_forall fun k => (hone k x hx).symm)
    · rw [Set.indicator_of_notMem hx]
      have hd : 0 < |‖x‖ - 1| :=
        abs_pos.mpr (sub_ne_zero.mpr (mt (hmem x).mpr hx))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hε.eventually (Iio_mem_nhds hd)] with k hk
      have hlt : (1 : ℝ) / ((k : ℝ) + 1) < |‖x‖ - 1| := hk
      exact (hzero k x hlt.le).symm
  have hlim : Tendsto (fun k => ∫ x, f k x ∂ν) atTop
      (𝓝 (∫ x, χ x ∂ν)) := by
    exact tendsto_integral_of_dominated_convergence (f 0)
      (fun k => (hc k).aestronglyMeasurable)
      ((hc 0).integrable_of_hasCompactSupport (hcs 0))
      (fun k => Eventually.of_forall (hdom k))
      (Eventually.of_forall hpt)
  have h24 : Tendsto (fun n : ℕ => 24 - (1 : ℝ) / ((n : ℝ) + 1))
      atTop (𝓝 24) := by
    have ht : Tendsto (fun n : ℕ => 24 - (1 : ℝ) / ((n : ℝ) + 1))
        atTop (𝓝 (24 - (0 : ℝ))) :=
      tendsto_const_nhds.sub hε
    simpa only [sub_zero] using ht
  rw [hmass ν]
  refine ge_of_tendsto hlim (Eventually.of_forall fun k => ?_)
  refine le_of_tendsto_of_tendsto h24 (hv (f k) (hc k) (hcs k)) ?_
  filter_upwards [h] with n hn
  refine hn.trans ?_
  rw [hmass (μ n)]
  exact integral_mono (hχint (μ n))
    ((hc k).integrable_of_hasCompactSupport (hcs k)) (hmajor k)

end ShellRigidity
