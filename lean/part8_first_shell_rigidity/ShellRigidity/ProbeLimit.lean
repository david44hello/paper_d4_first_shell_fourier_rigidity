-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.CheckerTests

@[expose] public section
noncomputable section

namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem shell_probe {η : Measure E4} [IsFiniteMeasureOnCompacts η]
    (h : ∀ f : 𝓢(E4, ℂ), shellTest f → (∫ x, f x ∂η) = 24) :
    shellMass η = 24 := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hεpos (n : ℕ) : 0 < ε n := by
    dsimp only [ε]
    positivity
  have hεle (n : ℕ) : ε n ≤ 1 := by
    dsimp only [ε]
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hεlim : Tendsto ε atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  let b : ℕ → ContDiffBump (0 : ℝ) := fun n =>
    ⟨ε n / 4, ε n / 2, by linarith [hεpos n], by linarith [hεpos n]⟩
  have hr (n : ℕ) : (b n).rOut ≤ 1 / 2 := by
    change ε n / 2 ≤ 1 / 2
    linarith [hεle n]
  let g : ℕ → E4 → ℝ := fun n x => b n (‖x‖ ^ 2 - 1)
  have hq : ContDiff ℝ (⊤ : ℕ∞) (fun x : E4 => ‖x‖ ^ 2 - 1) :=
    (Function.hasTemperateGrowth_norm_sq E4).1.sub contDiff_const
  have hg (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (g n) :=
    (b n).contDiff.comp hq
  have hsmall (n : ℕ) (x : E4) (hx : g n x ≠ 0) :
      |‖x‖ ^ 2 - 1| ≤ (b n).rOut := by
    have hm : ‖x‖ ^ 2 - 1 ∈ tsupport (b n) :=
      subset_tsupport (b n) hx
    rw [(b n).tsupport_eq, Metric.mem_closedBall, dist_zero_right,
      Real.norm_eq_abs] at hm
    exact hm
  have hsupp (n : ℕ) :
      Function.support (g n) ⊆ Metric.closedBall (0 : E4) 2 := by
    intro x hx
    change g n x ≠ 0 at hx
    have hu := (abs_le.mp ((hsmall n x hx).trans (hr n))).2
    rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith only [hu, sq_nonneg (‖x‖ - 2)]
  have hcs (n : ℕ) : HasCompactSupport (g n) :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : E4) 2) (hsupp n)
  have hone (n : ℕ) (x : E4) (hx : ‖x‖ ^ 2 = 1) : g n x = 1 := by
    change b n (‖x‖ ^ 2 - 1) = 1
    rw [hx, sub_self]
    exact (b n).one_of_mem_closedBall (Metric.mem_closedBall_self (b n).rIn_pos.le)
  have hzero (n : ℕ) (x : E4) (k : ℕ)
      (hx : ‖x‖ ^ 2 = (k : ℝ)) (hk : k ≠ 1) : g n x = 0 := by
    by_contra hne
    obtain ⟨hl, hu⟩ := abs_le.mp ((hsmall n x hne).trans (hr n))
    have hkpos : 0 < k := by
      exact_mod_cast (show (0 : ℝ) < (k : ℝ) by linarith only [hl, hx])
    have hklt : k < 2 := by
      exact_mod_cast (show (k : ℝ) < 2 by linarith only [hu, hx])
    omega
  let f : ℕ → 𝓢(E4, ℂ) := fun n =>
    ((hcs n).comp_left (g := Complex.ofReal) Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (hg n))
  have htest (n : ℕ) : shellTest (f n) := by
    constructor
    · intro x hx
      change (g n x : ℂ) = 1
      rw [hone n x hx, Complex.ofReal_one]
    · intro x k hx hk
      change (g n x : ℂ) = 0
      rw [hzero n x k hx hk, Complex.ofReal_zero]
  have hint (n : ℕ) : (∫ x, g n x ∂η) = 24 := by
    have hc : (∫ x, (g n x : ℂ) ∂η) = 24 := h (f n) (htest n)
    rw [integral_complex_ofReal] at hc
    apply Complex.ofReal_injective
    exact hc.trans (by norm_num)
  let S := Metric.sphere (0 : E4) 1
  have hS : MeasurableSet S := Metric.isClosed_sphere.measurableSet
  have hmem (x : E4) : x ∈ S ↔ ‖x‖ ^ 2 = 1 := by
    simp only [S, Metric.mem_sphere, dist_zero_right]
    constructor
    · intro hx
      rw [hx, one_pow]
    · intro hx
      nlinarith [norm_nonneg x]
  have hdom (n : ℕ) (x : E4) :
      ‖g n x‖ ≤ (Metric.closedBall (0 : E4) 2).indicator (fun _ => (1 : ℝ)) x := by
    by_cases hx : x ∈ Metric.closedBall (0 : E4) 2
    · rw [Set.indicator_of_mem hx]
      change ‖b n (‖x‖ ^ 2 - 1)‖ ≤ 1
      rw [Real.norm_of_nonneg ((b n).nonneg' _)]
      exact (b n).le_one
    · have hz : g n x = 0 := by
        by_contra hne
        exact hx (hsupp n hne)
      simp [Set.indicator_of_notMem hx, hz]
  have hpt (x : E4) :
      Tendsto (fun n => g n x) atTop (𝓝 (S.indicator (fun _ => (1 : ℝ)) x)) := by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      exact tendsto_const_nhds.congr'
        (Eventually.of_forall fun n => (hone n x ((hmem x).mp hx)).symm)
    · rw [Set.indicator_of_notMem hx]
      have hd : 0 < |‖x‖ ^ 2 - 1| :=
        abs_pos.mpr (sub_ne_zero.mpr (mt (hmem x).mpr hx))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hεlim.eventually (Iio_mem_nhds hd)] with n hn
      have hlt : ε n < |‖x‖ ^ 2 - 1| := hn
      change 0 = g n x
      symm
      by_contra hne
      have hs : |‖x‖ ^ 2 - 1| ≤ ε n / 2 := hsmall n x hne
      linarith only [hs, hlt, hd]
  have hlim : Tendsto (fun n => ∫ x, g n x ∂η) atTop
      (𝓝 (∫ x, S.indicator (fun _ => (1 : ℝ)) x ∂η)) := by
    exact tendsto_integral_of_dominated_convergence
      ((Metric.closedBall (0 : E4) 2).indicator (fun _ => (1 : ℝ)))
      (fun n => (hg n).continuous.aestronglyMeasurable)
      ((integrableOn_const (isCompact_closedBall (0 : E4) 2).measure_lt_top.ne).integrable_indicator
        Metric.isClosed_closedBall.measurableSet)
      (fun n => Eventually.of_forall (hdom n))
      (Eventually.of_forall hpt)
  simp_rw [hint] at hlim
  have hmass := tendsto_nhds_unique hlim tendsto_const_nhds
  rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one] at hmass
  exact hmass

end ShellRigidity
