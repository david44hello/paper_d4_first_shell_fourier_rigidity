-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Filters

@[expose] public section
noncomputable section

namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FirstShell.UnitGapBasics FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem isolating_probe {P : Measure CountingMeasure} {η : Measure E4} {A : Set ℝ}
    (hp : StationaryUnitGapLaw P) (hη : IsDiffraction P η)
    (ha : prescribed A) (hr : restrictedRadii η A) :
    ∃ g : 𝓢(E4, ℂ), probe g ∧
      (∀ᵐ ξ ∂η, g ξ = (Metric.sphere (0 : E4) 1).indicator (fun _ => (1 : ℂ)) ξ) := by
  have hfin : A.Finite := by
    rcases ha with rfl | ⟨c, _, rfl⟩ | ⟨a, d, _, rfl⟩
    · simp
    · simp
    · simp [radii]
  have hfin' : (A \ {1}).Finite := hfin.subset Set.diff_subset
  have hopen : IsOpen (A \ {1})ᶜ := hfin'.isClosed.isOpen_compl
  obtain ⟨δ, hδ, hsep⟩ := Metric.isOpen_iff.mp hopen 1 (by simp)
  let r : ℝ := min δ 1 / 2
  have hmin : 0 < min δ 1 := lt_min hδ one_pos
  have hrpos : 0 < r := half_pos hmin
  have hrδ : r < δ := lt_of_lt_of_le (half_lt_self hmin) (min_le_left _ _)
  have hr1 : r < 1 := lt_of_lt_of_le (half_lt_self hmin) (min_le_right _ _)
  let b : ContDiffBump (0 : ℝ) := ⟨r / 2, r, half_pos hrpos, half_lt_self hrpos⟩
  let f : E4 → ℝ := fun ξ => b (‖ξ‖ ^ 2 - 1)
  have hq : ContDiff ℝ (⊤ : ℕ∞) (fun ξ : E4 => ‖ξ‖ ^ 2 - 1) :=
    (Function.hasTemperateGrowth_norm_sq E4).1.sub contDiff_const
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := b.contDiff.comp hq
  have hsmall (ξ : E4) (hξ : f ξ ≠ 0) : |‖ξ‖ ^ 2 - 1| ≤ r := by
    have hm : ‖ξ‖ ^ 2 - 1 ∈ tsupport b := subset_tsupport b hξ
    rw [b.tsupport_eq, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hm
    exact hm
  have hbounds (ξ : E4) (hξ : f ξ ≠ 0) :
      0 < ‖ξ‖ ^ 2 ∧ ‖ξ‖ ^ 2 ≤ 4 := by
    obtain ⟨hl, hu⟩ := abs_lt.mp (lt_of_le_of_lt (hsmall ξ hξ) hr1)
    constructor <;> linarith only [hl, hu]
  have hcs : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : E4) 2) ?_
    intro ξ hξ
    have hu := (hbounds ξ hξ).2
    rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith only [hu, sq_nonneg (‖ξ‖ - 2)]
  have hcsC := hcs.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  let g : 𝓢(E4, ℂ) := hcsC.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hf)
  refine ⟨g, ⟨hcsC, ?_⟩, ?_⟩
  · intro ξ
    change (f (-ξ) : ℂ) = (f ξ : ℂ) ∧ (f ξ : ℂ).im = 0
    simp [f]
  · have hnull : η (Metric.ball (0 : E4) 1 \ {0}) = 0 :=
      ((FirstShell.CampbellDiffraction.autocorr_and_diffraction_props P hp).2.2 η hη).2.1
    have hgap : ∀ᵐ ξ ∂η, ξ ∉ Metric.ball (0 : E4) 1 \ {0} := by
      rw [ae_iff]
      exact measure_mono_null (fun _ h => not_not.mp h) hnull
    unfold restrictedRadii at hr
    filter_upwards [hr, hgap] with ξ hA hgapξ
    by_cases hs : ξ ∈ Metric.sphere (0 : E4) 1
    · rw [Set.indicator_of_mem hs]
      rw [Metric.mem_sphere, dist_zero_right] at hs
      change (b (‖ξ‖ ^ 2 - 1) : ℂ) = 1
      rw [hs, one_pow, sub_self,
        b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le),
        Complex.ofReal_one]
    · rw [Set.indicator_of_notMem hs]
      change (f ξ : ℂ) = 0
      suffices hz : f ξ = 0 by rw [hz, Complex.ofReal_zero]
      by_contra hne
      obtain ⟨hpos, hu⟩ := hbounds ξ hne
      have hξ0 : ξ ≠ 0 := by
        intro heq
        simp [heq] at hpos
      have hn : 1 ≤ ‖ξ‖ := by
        refine le_of_not_gt fun hlt => hgapξ ⟨?_, hξ0⟩
        rwa [Metric.mem_ball, dist_zero_right]
      have hne1 : ‖ξ‖ ≠ 1 := by
        simpa only [Metric.mem_sphere, dist_zero_right] using hs
      have hgt : 1 < ‖ξ‖ := lt_of_le_of_ne hn hne1.symm
      have hsq : 1 < ‖ξ‖ ^ 2 := by
        nlinarith only [hgt, sq_nonneg (‖ξ‖ - 1)]
      have hball : ‖ξ‖ ^ 2 ∈ Metric.ball (1 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq]
        exact lt_of_le_of_lt (hsmall ξ hne) hrδ
      have hout : ‖ξ‖ ^ 2 ∉ A \ {1} := hsep hball
      exact hout ⟨hA ⟨hsq.le, hu⟩, hsq.ne'⟩

end ShellRigidity
