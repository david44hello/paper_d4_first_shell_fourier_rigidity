-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Statements
public import Cell.Budgets
public import Cell.Fourier
public import Cell.Reciprocal

@[expose] public section
namespace Cell
noncomputable section
open MeasureTheory Metric Set Filter
open scoped Pointwise RealInnerProductSpace ContDiff

namespace Estimates
open Absorption

/-!
# Local masses and squared displacements

The atom at the origin supplies the unit term in the mass. The even cutoff
transports this estimate to any dual point. Multiplying the cutoff by the
squared norm gives a test vanishing at zero, to which the reciprocal estimate
applies directly.
-/

private theorem integral_localized (ν : Measure X) (p : X) (f : X → ℝ) :
    (∫ x, f x ∂localized ν p) = ∫ x, χ (x - p) * f x ∂ν := by
  have hm : Measurable (fun x : X => χ (x - p)) :=
    χ_smooth.continuous.measurable.comp (measurable_id.sub measurable_const)
  rw [localized, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (χ_nonneg _), smul_eq_mul]

theorem localized_mass_eq (ν : Measure X) (p : X) :
    (localized ν p).real univ = ∫ x, χ (x - p) ∂ν := by
  calc
    _ = ∫ _ : X, (1 : ℝ) ∂localized ν p := by rw [integral_const, smul_eq_mul, mul_one]
    _ = _ := by rw [integral_localized]; simp only [mul_one]

theorem localized_Q_eq (ν : Measure X) (p : X) :
    Q p (localized ν p) = ∫ x, χ (x - p) * ‖x - p‖ ^ 2 ∂ν :=
  integral_localized ν p _

private theorem cutoff_ball_interior :
    closedBall (0 : X) (1 / 100) ⊆ interior ((2 : ℝ) • V) := by
  intro x hx
  rw [mem_closedBall, dist_zero_right] at hx
  refine mem_interior_two_smul_V_iff_inner_lt.mpr fun u hu => ?_
  apply (real_inner_le_norm x u).trans_lt
  rw [hu.2, mul_one]
  exact hx.trans_lt (by norm_num)

private theorem localized_mass_zero :
    ∃ A : ℝ, 0 < A ∧ ∀ {γ ν : Measure X}, Pair γ ν →
      |(localized ν 0).real univ - 1| ≤ A * E ν := by
  let B := closedBall (0 : X) (1 / 100)
  have hB : IsCompact B := isCompact_closedBall _ _
  obtain ⟨A, hA, ha⟩ := compact_mass_le_mul_E hB cutoff_ball_interior
  refine ⟨A, hA, ?_⟩
  intro γ ν H
  let := H.tbν.locallyFinite
  let μ := ν - Measure.dirac (0 : X)
  have hfin : μ B ≠ ⊤ := ne_top_of_le_ne_top hB.measure_lt_top.ne
    ((show μ ≤ ν from Measure.sub_le) B)
  have hi : Integrable χ ν := χ_smooth.continuous.integrable_of_hasCompactSupport χ_compact
  have hi' : Integrable χ μ := hi.mono_measure Measure.sub_le
  have he : (localized ν 0).real univ - 1 = ∫ x, χ x ∂μ := by
    rw [localized_mass_eq]
    simp only [sub_zero]
    conv_lhs => rw [← Measure.sub_add_cancel_of_le H.originν]
    rw [integral_add_measure hi' (integrable_dirac (by simp)), integral_dirac,
      χ_one 0 (by simp), add_sub_cancel_right]
  rw [he, abs_of_nonneg (integral_nonneg χ_nonneg)]
  refine le_trans ?_ (ha ν H.tbν)
  rw [← integral_indicator_one hB.measurableSet]
  refine integral_mono hi' ((integrable_indicator_iff hB.measurableSet).mpr
    (integrableOn_const hfin)) ?_
  intro x
  by_cases hx : x ∈ B
  · rw [indicator_of_mem hx]
    exact χ_le x
  · rw [indicator_of_notMem hx, χ_zero x (by simpa [B, mem_closedBall] using hx)]

variable {Φ W : X → ℝ}

private theorem localized_mass_shift (k : IsPhaseKernel Φ W) {p : X} (hp : p ∈ dual) :
    ∃ B : ℝ, 0 < B ∧ ∀ {γ ν : Measure X}, Pair γ ν →
      |(localized ν p).real univ - (localized ν 0).real univ| ≤ B * totalPhaseCost γ W := by
  let f : SchwartzMap X ℂ :=
    (χ_compact.comp_left (g := Complex.ofReal) (by simp)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp χ_smooth)
  have hf : Function.Even f := fun x => congrArg Complex.ofReal (χ_radial _ _ (norm_neg x))
  obtain ⟨c, hc, hlow⟩ := k.lower
  obtain ⟨B, hB, hb⟩ := evenDifference_le_total f hf hp hc
  refine ⟨B, hB, ?_⟩
  intro γ ν H
  have hI (q : X) : shiftIntegral ν f q = ((localized ν q).real univ : ℂ) := by
    change (∫ x, (χ (x - q) : ℂ) ∂ν) = _
    rw [integral_complex_ofReal, localized_mass_eq]
  have h := hb H (k.integrable H) hlow
  rw [hI, hI, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

private theorem localized_Q_le (k : IsPhaseKernel Φ W) {p : X} (hp : p ∈ dual) :
    ∃ D : ℝ, 0 < D ∧ ∀ {γ ν : Measure X}, Pair γ ν →
      Q p (localized ν p) ≤ D * (E ν + totalPhaseCost γ W) := by
  let f (x : X) := χ x * ‖x‖ ^ 2
  have hf : ContDiff ℝ ∞ f := χ_smooth.mul (contDiff_id.norm_sq ℝ)
  have hn (x : X) : 0 ≤ f x := mul_nonneg (χ_nonneg _) (sq_nonneg _)
  have hs : Function.support f ⊆ closedBall 0 (1 / 100) := by
    intro x hx
    rw [mem_closedBall, dist_zero_right]
    by_contra! h
    exact hx (by simp [f, χ_zero x h])
  obtain ⟨c, hc, hlow⟩ := k.lower
  obtain ⟨D, hD, hd⟩ := reciprocal_test_le_total hf hn (by simp [f])
    (isCompact_closedBall _ _) hs cutoff_ball_interior hp hc
  refine ⟨D, hD, ?_⟩
  intro γ ν H
  rw [localized_Q_eq]
  exact hd H (k.integrable H) hlow

/-- The mass and second moment bound in (6) at any fixed dual point. -/
theorem mass_estimate_at (k : IsPhaseKernel Φ W) {p : X} (hp : p ∈ dual) :
    ∃ C : ℝ, 0 < C ∧ ∀ {γ ν : Measure X}, Pair γ ν →
      |(localized ν p).real univ - 1| + Q p (localized ν p) ≤
        C * (E ν + totalPhaseCost γ W) := by
  obtain ⟨A, hA, ha⟩ := localized_mass_zero
  obtain ⟨B, hB, hb⟩ := localized_mass_shift k hp
  obtain ⟨D, hD, hd⟩ := localized_Q_le k hp
  refine ⟨A + B + D, by positivity, ?_⟩
  intro γ ν H
  have hm := (abs_sub_le ((localized ν p).real univ) ((localized ν 0).real univ) 1).trans
    (add_le_add (hb H) (ha H))
  have ht : 0 ≤ totalPhaseCost γ W := totalPhaseCost_nonneg k.weight_nonneg
  linarith only [hm, hd H, mul_nonneg hA.le ht, mul_nonneg hB.le (E_nonneg ν)]

/-- One constant works simultaneously at zero, the units and the second shell. -/
theorem mass_estimate (k : IsPhaseKernel Φ W) : massEstimate W := by
  choose C hC h using fun p : centers => mass_estimate_at k (center_dual p.property)
  have hne : (Finset.univ : Finset ↥centers).Nonempty :=
    ⟨⟨0, mem_centers.mpr (.inl rfl)⟩, Finset.mem_univ _⟩
  obtain ⟨q, _, hq⟩ := Finset.exists_max_image Finset.univ C hne
  refine ⟨C q, hC q, ?_⟩
  intro γ ν H p hp
  exact (h ⟨p, hp⟩ H).trans (mul_le_mul_of_nonneg_right (hq _ (Finset.mem_univ _))
    (add_nonneg (E_nonneg ν) (totalPhaseCost_nonneg k.weight_nonneg)))

end Estimates
end
end Cell
