-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Basic
public import Cell.GapCount
public import Cell.SchwartzLimit
public import Cell.Consequences

@[expose] public section
namespace Cell
open MeasureTheory Metric Set Filter
open scoped FourierTransform ENNReal
noncomputable section

/-! # Uniform covering and phase control at a prescribed radius -/

/-- The open unit gap forces a common covering radius, even without discreteness.
At an empty ball the entire convolution would come from the Schwartz tail. -/
theorem uniform_covering_of_gap :
    ∃ R : ℝ, 0 < R ∧ ∀ μ : Measure X, Gap μ → ∀ x : X, 0 < μ (closedBall x R) := by
  let b := PhaseBump.ofAutocorrelation
  obtain ⟨M, hM, hm⟩ := uniform_mass_of_gap
  obtain ⟨C, hC, ht⟩ := uniform_schwartz_tail (𝓕 b.test)
  let R := 1 + 2 * C * M.toReal
  refine ⟨R, by unfold R; positivity, ?_⟩
  intro μ hg x
  let g := IsometryEquiv.subLeft x
  have hb (a : X) : μ.map g (closedBall a 1) ≤ M := by
    rw [Measure.map_apply g.continuous.measurable measurableSet_closedBall]
    refine (measure_mono ?_).trans (hm μ hg (g.symm a))
    intro y hy
    rwa [mem_closedBall, ← g.dist_eq y, g.apply_symm_apply]
  have htail := ht hM hb R (closedBall 0 R)ᶜ measurableSet_closedBall.compl (by
    intro z hz
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hz
    exact hz.le)
  have htotal : (∫ z, ‖𝓕 b.test z‖ ∂μ.map g) = rho := by
    rw [integral_map g.continuous.measurable.aemeasurable
      (𝓕 b.test).continuous.norm.aestronglyMeasurable]
    exact hg.integral_fourier_norm b x
  by_contra! h
  have hout : ∀ᵐ z ∂μ.map g, z ∈ (closedBall 0 R)ᶜ := by
    rw [ae_iff]
    simp only [mem_compl_iff, not_not, ofPred_mem_eq]
    rw [Measure.map_apply g.continuous.measurable measurableSet_closedBall]
    have he : g ⁻¹' closedBall 0 R = closedBall x R := by
      ext y
      change dist (x - y) 0 ≤ R ↔ dist y x ≤ R
      rw [dist_zero_right, ← dist_eq_norm, dist_comm]
    rw [he]
    exact le_antisymm h bot_le
  rw [Measure.restrict_eq_self_of_ae_mem hout, htotal] at htail
  unfold R rho at htail
  linarith only [htail]

/-- Every ball of this fixed radius contains an occurrence of each counting
measure with the open unit gap. -/
theorem uniform_covering :
    ∃ R : ℝ, 0 < R ∧ ∀ μ : Measure X, Counting μ → Gap μ →
      ∀ x : X, 0 < μ (closedBall x R) := by
  obtain ⟨R, hR, h⟩ := uniform_covering_of_gap
  exact ⟨R, hR, fun μ _ => h μ⟩

namespace IsPhaseKernel

variable {Φ W : X → ℝ}

/-- On any closed ball, the quadratic deficit bounds the mass missed by
the translated kernel. Positivity allows the translated integral on all of space. -/
theorem ball_mass_le (k : IsPhaseKernel Φ W) {A : ℝ}
    (hq : ∀ y, 1 - Φ y ≤ A * ‖y‖ ^ 2)
    (ν : Measure X) [IsFiniteMeasureOnCompacts ν] (u : X) (r : ℝ) :
    ν.real (closedBall u r) ≤ (∫ x, Φ (x - u) ∂ν) +
      A * ∫ x in closedBall u r, ‖x - u‖ ^ 2 ∂ν := by
  have hi := k.shift_integrable ν u
  have hs : IntegrableOn (fun x => ‖x - u‖ ^ 2) (closedBall u r) ν :=
    (show Continuous (fun x : X => ‖x - u‖ ^ 2) by fun_prop).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  calc
    _ = ∫ _ in closedBall u r, (1 : ℝ) ∂ν := by rw [setIntegral_const, smul_eq_mul, mul_one]
    _ ≤ ∫ x in closedBall u r, Φ (x - u) + A * ‖x - u‖ ^ 2 ∂ν := by
      refine integral_mono (integrableOn_const measure_closedBall_lt_top.ne)
        (hi.integrableOn.add (hs.const_mul A)) fun x => ?_
      exact sub_le_iff_le_add'.mp (hq (x - u))
    _ ≤ _ := by
      rw [integral_add hi.integrableOn (hs.const_mul A), integral_const_mul]
      exact add_le_add (setIntegral_le_integral hi (Eventually.of_forall fun x =>
        k.nonneg (x - u))) le_rfl

/-- Equation (8) for all radii in (7). The coefficient of the local second
moments depends only on the kernel and is chosen before the radius. -/
theorem phase_bound_all_radii (k : IsPhaseKernel Φ W) :
    ∃ A : ℝ, 0 < A ∧ ∀ r : ℝ, 0 < r → r < 1 / 10 →
      ∃ R : ℝ, 0 < R ∧ ∀ γ ν : Measure X, Pair γ ν →
        totalPhaseCost γ W ≤ R * (E ν + Real.sqrt (E ν * totalPhaseCost γ W)) +
          A * ∑ u ∈ finite_unitDirections.toFinset, ∫ x in closedBall u r, ‖x - u‖ ^ 2 ∂ν := by
  obtain ⟨A, hA, hq⟩ := k.quadratic
  obtain ⟨B, hB, hzero⟩ := k.integral_le_one_add
  have hρ : 0 < rho := by norm_num [rho]
  refine ⟨rho * A, mul_pos hρ hA, ?_⟩
  intro r hr hr'
  obtain ⟨C, hC, hmass⟩ := all_directions k hr hr'
  refine ⟨rho * 24 * (B + C), by positivity, ?_⟩
  intro γ ν hp
  let := hp.tbν.locallyFinite
  let F := E ν + Real.sqrt (E ν * totalPhaseCost γ W)
  calc
    totalPhaseCost γ W = _ := k.total hp
    _ ≤ rho * ∑ u ∈ finite_unitDirections.toFinset,
        ((B + C) * F + A * ∫ x in closedBall u r, ‖x - u‖ ^ 2 ∂ν) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) hρ.le
      intro u hu
      have hl := (hmass γ ν hp u (finite_unitDirections.mem_toFinset.mp hu)).trans
        (k.ball_mass_le hq ν u r)
      unfold F
      linarith only [hl, hzero hp, mul_nonneg hB.le (Real.sqrt_nonneg (E ν * totalPhaseCost γ W))]
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const,
        ← Set.ncard_eq_toFinset_card _ finite_unitDirections, ncard_U, nsmul_eq_mul,
        ← Finset.mul_sum]
      unfold F
      ring

end IsPhaseKernel
end
end Cell
