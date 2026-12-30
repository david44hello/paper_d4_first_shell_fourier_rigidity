-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Cover

@[expose] public section
noncomputable section
namespace Cell
open MeasureTheory Metric Filter Set FourierTransform
open scoped ENNReal Topology RealInnerProductSpace Classical

open scoped Pointwise ContDiff
namespace Estimates
open Absorption

variable {d : Tests} {z : Sample} {γ ν : Measure X} {ε : ℝ} {Φ W : X → ℝ}

theorem restrict_no_origin {s : Set X} (h₀ : (0 : X) ∉ s) (hp : Pair γ ν) :
    ν.restrict s ≤ ν - Measure.dirac 0 := by
  have hd : (Measure.dirac (0 : X)).restrict s = 0 :=
    Measure.restrict_eq_zero.mpr (by simp [Measure.dirac_apply, h₀])
  conv_lhs => rw [← Measure.sub_add_cancel_of_le hp.originν, Measure.restrict_add, hd, add_zero]
  exact Measure.restrict_le_self

theorem overlap_budget {μ : Measure X} (hp : Pair γ ν) (hμ : μ ≤ ν - Measure.dirac 0) :
    (∫ x, h x ∂μ) ≤ E ν := by
  let := hp.tbν.locallyFinite
  have hi : Integrable h ν := continuous_h.integrable_of_hasCompactSupport hasCompactSupport_h
  exact integral_mono_measure hμ (Eventually.of_forall h_nonneg) (hi.mono_measure Measure.sub_le)

theorem moments_of_mass (a : Concrete d) (hp : Pair γ z.σ) {p : X} (hd : p ∈ dual) (hn : p ≠ 0)
    (hm : |(cut d z p).real univ - 1| + Q p (cut d z p) ≤ d.A * (E z.σ + z.T)) :
    Moments d z (E z.σ) p := by
  let := hp.tbν.locallyFinite
  have h₀ : (0 : X) ∉ closedBall p (1/100) := by
    rw [mem_closedBall, dist_zero_left, not_le]
    exact lt_of_lt_of_le (by norm_num) (one_le_norm_of_mem_dual hd hn)
  have hi : Integrable h z.σ := continuous_h.integrable_of_hasCompactSupport hasCompactSupport_h
  exact ⟨cut_finite a z p, hi.mono_measure (cut_le a z p),
    overlap_budget hp ((cut_le_restrict a z p).trans (restrict_no_origin h₀ hp)), hm⟩

theorem zero_mass :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : Tests), Concrete d → ∀ (γ : Measure X) (z : Sample),
      Pair γ z.σ → (cut d z 0).real univ ≤ 1 + C * E z.σ := by
  let B := closedBall (0 : X) (1/100)
  have hB : B ⊆ interior ((2 : ℝ) • V) := by
    intro x hx
    rw [mem_interior_two_smul_V_iff_inner_lt]
    intro u hu
    have hl := real_inner_le_norm x u
    rw [hu.2, mul_one] at hl
    rw [mem_closedBall,dist_zero_right] at hx
    linarith
  obtain ⟨C,hC,h⟩ := compact_mass_le_mul_E (isCompact_closedBall _ _) hB
  refine ⟨C,hC,?_⟩
  intro d a γ z hp
  let := hp.tbν.locallyFinite
  calc
    _ ≤ z.σ.real B := by
      have hle := cut_le_restrict a z 0 univ
      rw [Measure.restrict_apply_univ] at hle
      exact ENNReal.toReal_mono measure_closedBall_lt_top.ne hle
    _ = 1 + (z.σ - Measure.dirac (0 : X)).real B := by
      have hf : (z.σ - Measure.dirac (0 : X) : Measure X) B ≠ ⊤ :=
        ne_top_of_le_ne_top (measure_closedBall_lt_top (μ := z.σ)).ne
          ((show z.σ - Measure.dirac 0 ≤ z.σ from Measure.sub_le) B)
      conv_lhs => rw [← Measure.sub_add_cancel_of_le hp.originν, measureReal_add_apply hf]
      rw [add_comm]
      simp only [measureReal_def, Measure.dirac_apply_of_mem
        (show (0 : X) ∈ B from mem_closedBall_self (by norm_num)), ENNReal.toReal_one]
    _ ≤ _ := add_le_add le_rfl (h _ hp.tbν)

theorem away_le (hp : Pair γ ν) :
    ν.restrict away ≤ ν - Measure.dirac 0 :=
  restrict_no_origin (fun h => disjoint_left.mp disjoint_away h zero_mem_dual) hp

theorem phase_budget (k : IsPhaseKernel Φ W) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : Tests, Concrete d → d.Φ = Φ → C ≤ d.A →
      ∀ (γ : Measure X) (z : Sample), Pair γ z.σ → z.T = totalPhaseCost γ W →
        Phase d z (E z.σ) := by
  obtain ⟨a,ha,hq⟩ := k.quadratic
  obtain ⟨b,_,hb⟩ := k.integral_le_one_add
  refine ⟨max a b, lt_max_of_lt_left ha, ?_⟩
  intro d hd hf hA γ z hp ht
  let := hp.tbν.locallyFinite
  refine ⟨ht.symm ▸ totalPhaseCost_nonneg k.weight_nonneg,
    by rw [hf,hd.units,ht]; exact k.total hp, ?_, ?_, hf.symm ▸ k.nonneg, ?_⟩
  · rw [hf]
    exact (hb hp).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hA) (E_nonneg _)))
  · intro u _
    rw [hf]
    exact k.shift_integrable z.σ u
  · intro x
    rw [hf]
    exact (hq x).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans hA) (sq_nonneg _))

def localized (ν : Measure X) (p : X) : Measure X :=
  ν.withDensity (fun x => ENNReal.ofReal (χ (x - p)))

def massEstimate (W : X → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ γ ν : Measure X, Pair γ ν → ∀ p ∈ centers,
    |(localized ν p).real univ - 1| + Q p (localized ν p) ≤ C * (E ν + totalPhaseCost γ W)

def firstEstimate (W : X → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ γ ν : Measure X, Pair γ ν →
    (∀ O : Orientation, Symmetry.Preserves O → ν.map O = ν) →
    ∃ l : ℝ, (∀ u ∈ U, w u (localized ν u) = l • u) ∧
      ∀ p ∈ dualSecondShell, ‖w p (localized ν p) - l • p‖ ≤ C * totalPhaseCost γ W

theorem localized_cut (a : Concrete d) (z : Sample) (p : X) :
    cut d z p = localized z.σ p := by rw [cut, a.cutoff]; rfl

theorem χ_radial (x y : X) (h : ‖x‖ = ‖y‖) : χ x = χ y := by
  simp only [χ, h]

end Estimates
end Cell
