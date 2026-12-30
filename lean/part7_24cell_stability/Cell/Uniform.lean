-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Testing

@[expose] public section
noncomputable section
namespace Cell
open MeasureTheory Metric Filter Set FourierTransform
open scoped ENNReal Topology RealInnerProductSpace Classical

/-- A common unit-ball bound on the physical side gives common bounds on
every fixed reciprocal ball. The constant depends on one Schwartz seminorm estimate. -/
theorem uniform_fourier_mass {M : ℝ≥0∞} (_hM : M ≠ ∞) (R : ℝ)
    (hweight : ∀ f : SchwartzMap X ℂ, ∃ C : ℝ, 0 < C ∧ ∀ {γ : Measure X},
      (∀ b : X, γ (closedBall b 1) ≤ M) → (∫ x, ‖f x‖ ∂γ) ≤ C) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ {γ ν : Measure X}, IsFiniteMeasureOnCompacts ν →
      FourierPair γ ν → (∀ b : X, γ (closedBall b 1) ≤ M) →
      ∀ b : X, ν (closedBall b R) ≤ B := by
  obtain ⟨f, _, hprobe⟩ := mass_probe (isCompact_closedBall (0 : X) R) isOpen_univ
    (subset_univ _)
  obtain ⟨C, hC, h⟩ := hweight (𝓕 f)
  have hr : 0 < rho := by norm_num [rho]
  refine ⟨ENNReal.ofReal (C / rho), ENNReal.ofReal_ne_top, ?_⟩
  intro γ ν hν hp hγ b
  let g := fun x : X => x - b
  have hg : Measurable g := measurable_id.sub measurable_const
  have hm : IsFiniteMeasureOnCompacts (ν.map g) := by
    constructor
    intro K hK
    rw [Measure.map_apply hg hK.measurableSet]
    have he : g ⁻¹' K = (fun x => x + b) '' K := by
      ext x
      exact ⟨fun hx => ⟨x - b, hx, sub_add_cancel x b⟩, by
        rintro ⟨y, hy, rfl⟩
        simpa [g] using hy⟩
    rw [he]
    exact (hK.image (continuous_id.add continuous_const)).measure_lt_top
  have hb := (hprobe (ν.map g) hm).1
  rw [Measure.map_apply hg measurableSet_closedBall,
    integral_map hg.aemeasurable f.continuous.aestronglyMeasurable] at hb
  have he : g ⁻¹' closedBall (0 : X) R = closedBall b R := by
    ext x
    simp [g, dist_eq_norm]
  rw [he] at hb
  refine hb.trans (ENNReal.ofReal_le_ofReal ((Complex.re_le_norm _).trans ?_))
  have hh : (rho : ℂ) * (∫ x, f (g x) ∂ν) = ∫ x, phase b x * 𝓕 f x ∂γ := by
    simpa only [fourier_shiftTest, shiftTest_apply, g] using (hp (shiftTest f b)).symm
  rw [le_div_iff₀ hr, mul_comm, ← Real.norm_of_nonneg hr.le, ← Complex.norm_real,
    ← norm_mul, hh]
  have hnorm := norm_integral_le_integral_norm (μ := γ) (fun x => phase b x * 𝓕 f x)
  simp only [norm_mul, norm_phase, one_mul] at hnorm
  exact hnorm.trans (h hγ)

theorem uniform_physical_mass {M : ℝ≥0∞} (hM : M ≠ ∞) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ {μ γ ν : Measure X}, Diffraction μ γ ν →
      (∀ b : X, μ (closedBall b 1) ≤ M) → ∀ b : X, γ (closedBall b 1) ≤ B := by
  obtain ⟨s, -, hs, hcover⟩ := (isCompact_closedBall (0 : X) 1).finite_cover_balls one_pos
  refine ⟨∑ _ ∈ hs.toFinset, M, ENNReal.sum_ne_top.mpr fun _ _ => hM, ?_⟩
  rintro μ γ ν ⟨⟨a, R, _, hd, hl⟩, _⟩ h b
  calc
    γ (closedBall b 1) ≤ γ (⋃ x ∈ hs.toFinset, ball (x + b) 1) := by
      apply measure_mono
      intro y hy
      have hy' : y - b ∈ closedBall (0 : X) 1 := by
        simpa only [mem_closedBall, dist_eq_norm, sub_zero] using hy
      obtain ⟨x, hx, hx'⟩ := mem_iUnion₂.mp (hcover hy')
      refine mem_iUnion₂.mpr ⟨x, hs.mem_toFinset.mpr hx, ?_⟩
      rw [mem_ball, dist_eq_norm, show y - (x + b) = y - b - x by abel]
      rwa [mem_ball, dist_eq_norm] at hx'
    _ ≤ ∑ x ∈ hs.toFinset, γ (ball (x + b) 1) := measure_biUnion_finset_le _ _
    _ ≤ _ := Finset.sum_le_sum fun x _ => hl.ball_le hd hM h _

end Cell
