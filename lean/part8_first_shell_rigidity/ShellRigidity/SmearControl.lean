-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.ProjectionSetup

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FirstShell.UnitGapBasics FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem physical_test (B : Test) :
    ∃ k : 𝓢(E4, ℝ), ∀ x, k x = physical B x := by
  exact ⟨SchwartzMap.postcompCLM Complex.reCLM (𝓕⁻ B), fun _ => rfl⟩

theorem smear_local_bound {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : 𝓢(E4, V)) (x : E4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Metric.ball x 1, ∀ y : E4,
      ‖g (z - y)‖ ≤ C * decayWeight y := by
  obtain ⟨A, hA⟩ := g.decay' 0 0
  obtain ⟨D, hD⟩ := g.decay' 6 0
  have h0 (p : E4) : ‖g p‖ ≤ A := by
    have hh := hA p
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hh
    exact hh
  have h6 (p : E4) : ‖p‖ ^ 6 * ‖g p‖ ≤ D := by
    have hh := hD p
    simp only [norm_iteratedFDeriv_zero] at hh
    exact hh
  have hmax (p : E4) : (max 1 ‖p‖) ^ 6 * ‖g p‖ ≤ max A D := by
    rcases le_total 1 ‖p‖ with h | h
    · rw [max_eq_right h]
      exact (h6 p).trans (le_max_right _ _)
    · rw [max_eq_left h, one_pow, one_mul]
      exact (h0 p).trans (le_max_left _ _)
  have hM : 0 ≤ max A D :=
    ((norm_nonneg (g 0)).trans (h0 0)).trans (le_max_left _ _)
  refine ⟨(‖x‖ + 3) ^ 6 * max A D, mul_nonneg (by positivity) hM, ?_⟩
  intro z hz y
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hz' := norm_add_le (z - x) x
  rw [sub_add_cancel] at hz'
  have hy : ‖y‖ ≤ ‖z‖ + ‖z - y‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le z (z - y)
  have hle : 1 + ‖y‖ ≤ (‖x‖ + 3) * max 1 ‖z - y‖ := by
    calc
      _ ≤ (‖x‖ + 2) * 1 + ‖z - y‖ := by
        linarith only [hz, hz', hy]
      _ ≤ (‖x‖ + 2) * max 1 ‖z - y‖ + max 1 ‖z - y‖ :=
        add_le_add
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
          (le_max_right _ _)
      _ = (‖x‖ + 3) * max 1 ‖z - y‖ := by ring
  rw [decayWeight, zpow_neg,
    show (1 + ‖y‖) ^ (6 : ℤ) = (1 + ‖y‖) ^ (6 : ℕ) from rfl,
    ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  calc
    _ ≤ ((‖x‖ + 3) * max 1 ‖z - y‖) ^ 6 * ‖g (z - y)‖ :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hle 6) (norm_nonneg _)
    _ ≤ (‖x‖ + 3) ^ 6 * max A D := by
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hmax (z - y)) (by positivity)

theorem smear_integrable {u : E4 → ℝ} (hu : Measurable u) (hi : weightOK u)
    (B : Test) (x : E4) :
    Integrable (fun y => physical B (x - y) * u y) volume := by
  obtain ⟨k, hk⟩ := physical_test B
  obtain ⟨C, _, hC⟩ := smear_local_bound k x
  have hs : Measurable (fun y : E4 => x - y) :=
    measurable_const.sub measurable_id
  have hm : Measurable (fun y : E4 => k (x - y) * u y) :=
    (k.continuous.measurable.comp hs).mul hu
  rw [← funext hk]
  unfold weightOK at hi
  refine (hi.const_mul C).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  change ‖k (x - y) * u y‖ ≤ C * (|u y| * decayWeight y)
  rw [norm_mul, ← Real.norm_eq_abs, mul_comm ‖u y‖, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (hC x (Metric.mem_ball_self zero_lt_one) y) (norm_nonneg _)

end ShellRigidity
