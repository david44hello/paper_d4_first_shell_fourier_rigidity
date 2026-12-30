-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.CheckerMass
public import ShellRigidity.ProbeLimit

@[expose] public section
noncomputable section

namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

set_option maxHeartbeats 800000 in
theorem checker_radii (P : Measure CountingMeasure) (η : Measure E4) (A : Set ℝ)
    (hp : StationaryUnitGapLaw P) (hη : IsDiffraction P η)
    (hc : checkerboards P) (ha : prescribed A) : restrictedRadii η A := by
  letI : IsFiniteMeasureOnCompacts η := local_finiteness P η hp hη
  have hA : ({1, 2, 3, 4} : Set ℝ) ⊆ A := by
    intro t ht
    rcases ha with rfl | ⟨b, _, rfl⟩ | ⟨a, d, _, rfl⟩
    all_goals
      simp only [radii, Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢
      tauto
  -- Every smooth compactly supported test with these sampled values has integral 24.
  have hint (u : E4 → ℝ) (hud : ContDiff ℝ (⊤ : ℕ∞) u)
      (hus : HasCompactSupport u)
      (hu : ∀ (x : E4) (k : ℕ), ‖x‖ ^ 2 = (k : ℝ) →
        u x = if k = 1 then 1 else 0) :
      (∫ x, u x ∂η) = 24 := by
    let f : 𝓢(E4, ℂ) :=
      (hus.comp_left (g := Complex.ofReal) Complex.ofReal_zero).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp hud)
    have hf : shellTest f := by
      constructor
      · intro x hx
        change (u x : ℂ) = 1
        rw [hu x 1 (by simpa only [Nat.cast_one] using hx), if_pos rfl,
          Complex.ofReal_one]
      · intro x k hx hk
        change (u x : ℂ) = 0
        rw [hu x k hx, if_neg hk, Complex.ofReal_zero]
    have he : (∫ x, (u x : ℂ) ∂η) = 24 := by
      change (∫ x, f x ∂η) = 24
      have havg := (cube_mean hp).2
      rw [(hη f).2.2, pair_bind (f := 𝓕 f) (hη f).2.1]
      have hpair : (∫ X, (∫ x, (𝓕 f) x ∂pairDiffMeasure X) ∂P) =
          ∫ X, (cubeCount X : ℂ) * 12 ∂P := by
        apply integral_congr_ae
        filter_upwards [hc] with X hX
        obtain ⟨O, t, hXt⟩ := hX
        exact (pair_checker O t X hXt (𝓕 f)).trans (by rw [poisson_test f hf O])
      rw [hpair, integral_mul_const, integral_complex_ofReal, havg]
      norm_num
    rw [integral_complex_ofReal] at he
    apply Complex.ofReal_injective
    exact he.trans (by norm_num)
  -- A smooth test isolating the first squared radius among the integers.
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let g : E4 → ℝ := fun x => b (‖x‖ ^ 2 - 1)
  have hq : ContDiff ℝ (⊤ : ℕ∞) (fun x : E4 => ‖x‖ ^ 2) :=
    (Function.hasTemperateGrowth_norm_sq E4).1
  have hgd : ContDiff ℝ (⊤ : ℕ∞) g := by
    have hs : ContDiff ℝ (⊤ : ℕ∞) (fun x : E4 => ‖x‖ ^ 2 - 1) :=
      hq.sub contDiff_const
    exact b.contDiff.comp hs
  have hsmall (x : E4) (hx : g x ≠ 0) : |‖x‖ ^ 2 - 1| ≤ 1 / 2 := by
    have hm : ‖x‖ ^ 2 - 1 ∈ tsupport b := subset_tsupport b hx
    rw [b.tsupport_eq, Metric.mem_closedBall, dist_zero_right,
      Real.norm_eq_abs] at hm
    exact hm
  have hgs : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : E4) 2) ?_
    intro x hx
    change g x ≠ 0 at hx
    have hu := (abs_le.mp (hsmall x hx)).2
    rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith only [hu, sq_nonneg (‖x‖ - 2)]
  have hgval (x : E4) (k : ℕ) (hx : ‖x‖ ^ 2 = (k : ℝ)) :
      g x = if k = 1 then 1 else 0 := by
    by_cases hk : k = 1
    · rw [if_pos hk]
      subst k
      change b (‖x‖ ^ 2 - 1) = 1
      rw [hx, Nat.cast_one, sub_self]
      exact b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    · rw [if_neg hk]
      by_contra hne
      obtain ⟨hl, hu⟩ := abs_le.mp (hsmall x hne)
      have hkpos : 0 < k := by
        exact_mod_cast (show (0 : ℝ) < (k : ℝ) by linarith only [hl, hx])
      have hklt : k < 2 := by
        exact_mod_cast (show (k : ℝ) < 2 by linarith only [hu, hx])
      omega
  -- The cutoff excludes every integer squared radius greater than four.
  let χ : ContDiffBump (0 : E4) := ⟨2, 21 / 10, by norm_num, by norm_num⟩
  let p : ℝ → ℝ := fun t => (t * (t - 1) * (t - 2) * (t - 3) * (t - 4)) ^ 2
  let w : E4 → ℝ := fun x => χ x * p (‖x‖ ^ 2)
  have hpd : ContDiff ℝ (⊤ : ℕ∞) p := by
    unfold p
    fun_prop
  have hwd : ContDiff ℝ (⊤ : ℕ∞) w :=
    χ.contDiff.mul (hpd.comp hq)
  have hws : HasCompactSupport w := χ.hasCompactSupport.mul_right
  have hwval (x : E4) (k : ℕ) (hx : ‖x‖ ^ 2 = (k : ℝ)) : w x = 0 := by
    change χ x * p (‖x‖ ^ 2) = 0
    by_cases hχ : χ x = 0
    · rw [hχ, zero_mul]
    have hm : x ∈ tsupport χ := subset_tsupport χ hχ
    rw [χ.tsupport_eq, Metric.mem_closedBall, dist_zero_right] at hm
    change ‖x‖ ≤ 21 / 10 at hm
    have hs := pow_le_pow_left₀ (norm_nonneg x) hm 2
    have hk : k < 5 := by
      exact_mod_cast (show (k : ℝ) < 5 by linarith only [hs, hx])
    have hpk : p (k : ℝ) = 0 := by
      interval_cases k <;> norm_num [p]
    rw [hx, hpk, mul_zero]
  have hgi : Integrable g η := hgd.continuous.integrable_of_hasCompactSupport hgs
  have hwi : Integrable w η := hwd.continuous.integrable_of_hasCompactSupport hws
  have hadd : (∫ x, g x + w x ∂η) = 24 := by
    refine hint (fun x => g x + w x) (hgd.add hwd) (hgs.add hws) ?_
    intro x k hx
    rw [hwval x k hx, add_zero, hgval x k hx]
  have hzero : (∫ x, w x ∂η) = 0 := by
    rw [integral_add hgi hwi, hint g hgd hgs hgval] at hadd
    linarith only [hadd]
  have hnn : 0 ≤ᵐ[η] w := by
    refine Eventually.of_forall fun x => ?_
    change 0 ≤ χ x * p (‖x‖ ^ 2)
    exact mul_nonneg (χ.nonneg' x) (sq_nonneg _)
  have hae : ∀ᵐ x ∂η, w x = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnn hwi).mp hzero
  have hroot (t : ℝ) :
      p t = 0 ↔ t = 0 ∨ t ∈ ({1, 2, 3, 4} : Set ℝ) := by
    simp only [p, sq_eq_zero_iff, mul_eq_zero, sub_eq_zero, or_assoc,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  unfold restrictedRadii
  filter_upwards [hae] with x hx
  intro hi
  have hm : x ∈ Metric.closedBall (0 : E4) χ.rIn := by
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖x‖ ≤ 2
    nlinarith only [hi.2, sq_nonneg (‖x‖ - 2)]
  change χ x * p (‖x‖ ^ 2) = 0 at hx
  rw [χ.one_of_mem_closedBall hm, one_mul] at hx
  have hpos : 0 < ‖x‖ ^ 2 := lt_of_lt_of_le zero_lt_one hi.1
  exact hA (((hroot _).mp hx).resolve_left hpos.ne')

end ShellRigidity

end

end
