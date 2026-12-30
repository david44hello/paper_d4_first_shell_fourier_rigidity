-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Consequences

@[expose] public section
noncomputable section
namespace Cell
open MeasureTheory Metric Filter Set FourierTransform
open scoped ENNReal Topology RealInnerProductSpace Classical

namespace Estimates
open Absorption

def centers : Finset X := insert 0 (finite_unitDirections.toFinset ∪ dualSecondShell)

theorem mem_centers {p : X} :
    p ∈ centers ↔ p = 0 ∨ p ∈ U ∨ p ∈ dualSecondShell := by
  simp [centers]

theorem center_dual {p : X} (hp : p ∈ centers) : p ∈ dual := by
  rcases mem_centers.mp hp with rfl | h | h
  · exact zero_mem_dual
  · exact h.1
  · exact (mem_dualSecondShell.mp h).1

theorem small_dual {p : X} (hp : p ∈ dual) (hn : ‖p‖ ≤ 3/2 + 1/200) : p ∈ centers := by
  by_cases h₀ : p = 0
  · exact mem_centers.mpr (.inl h₀)
  by_cases hu : p ∈ U
  · exact mem_centers.mpr (.inr (.inl hu))
  have hmin := two_le_norm_sq_of_nonunit_dual hp h₀ hu
  obtain ⟨n, hn'⟩ := norm_sq_integral_dual hp
  have hn₁ : (2 : ℤ) ≤ n := by exact_mod_cast (show 2 ≤ (n : ℝ) by linarith)
  have hn₂ : n < 3 := by exact_mod_cast (show (n : ℝ) < 3 by nlinarith [norm_nonneg p])
  have he : n = 2 := by omega
  exact mem_centers.mpr (.inr (.inr (mem_dualSecondShell.mpr ⟨hp, by simpa [he] using hn'⟩)))

def away : Set X :=
  closedBall (0 : X) (3/2) \ ⋃ p ∈ (centers : Set X), ball p (1/200)

theorem compact_away : IsCompact away :=
  (isCompact_closedBall _ _).diff (isOpen_biUnion fun _ _ => isOpen_ball)

theorem disjoint_away : Disjoint away dual := by
  refine Set.disjoint_left.mpr fun p hp hd => hp.2 ?_
  have hn := hp.1
  rw [mem_closedBall, dist_zero_right] at hn
  exact mem_iUnion₂.mpr ⟨p, small_dual hd (by linarith), mem_ball_self (by norm_num)⟩

theorem cover : closedBall (0 : X) (3/2) ⊆ away ∪ ⋃ p ∈ centers, closedBall p (1/200) := by
  intro x hx
  by_cases ha : x ∈ away
  · exact Or.inl ha
  · have hu : x ∈ ⋃ p ∈ (centers : Set X), ball p (1/200) := by
      by_contra hn
      exact ha ⟨hx,hn⟩
    obtain ⟨p,hp,hxp⟩ := mem_iUnion₂.mp hu
    exact Or.inr (mem_iUnion₂.mpr ⟨p,hp,ball_subset_closedBall hxp⟩)

def χ (x : X) : ℝ := Real.smoothTransition ((1/10000 - ‖x‖^2) / (3/40000))

theorem χ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ := by
  unfold χ
  exact Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_id.norm_sq ℝ)).div_const _)

theorem χ_nonneg (x : X) : 0 ≤ χ x := Real.smoothTransition.nonneg _
theorem χ_le (x : X) : χ x ≤ 1 := Real.smoothTransition.le_one _
theorem χ_one (x : X) (hx : ‖x‖ ≤ 1 / 200) : χ x = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg x])
theorem χ_zero (x : X) (hx : 1 / 100 < ‖x‖) : χ x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith)
theorem χ_compact : HasCompactSupport χ := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : X) (1/100)) fun x hx => ?_
  exact χ_zero x (by simpa [mem_closedBall] using hx)
def H (ε : ℝ) := smoothH (dilateKernel overlapKernel ε)

structure Concrete (d : Tests) : Prop where
  units : d.units = finite_unitDirections.toFinset
  vertices : d.vertices = dualSecondShell
  cutoff : d.χ = χ
  smooth : d.H = H

variable {d : Tests} {z : Sample} {γ ν : Measure X} {ε : ℝ}

theorem cut_le (a : Concrete d) (z : Sample) (p : X) : cut d z p ≤ z.σ := by
  unfold cut
  rw [a.cutoff]
  refine le_trans (withDensity_mono ?_) withDensity_one.le
  exact Eventually.of_forall fun x => ENNReal.ofReal_le_one.mpr (χ_le _)

theorem cut_le_restrict (a : Concrete d) (z : Sample) (p : X) :
    cut d z p ≤ z.σ.restrict (closedBall p (1/100)) := by
  have h : ∀ᵐ x ∂cut d z p, x ∈ closedBall p (1/100) := by
    simpa only [mem_closedBall,dist_eq_norm] using cut_support d z p
  exact (Measure.restrict_eq_self_of_ae_mem h).symm.le.trans
    (Measure.restrict_mono (Subset.refl _) (cut_le a z p))

theorem cut_finite (a : Concrete d) (z : Sample) [IsFiniteMeasureOnCompacts z.σ] (p : X) :
    IsFiniteMeasure (cut d z p) := by
  constructor
  refine ((cut_le_restrict a z p) univ).trans_lt ?_
  rw [Measure.restrict_apply_univ]
  exact measure_closedBall_lt_top

theorem sum_centers (a : Concrete d) (f : X → ℝ) :
    (∑ p ∈ centers, f p) = f 0 + (∑ u ∈ d.units, f u) + ∑ p ∈ d.vertices, f p := by
  have h₀ : (0 : X) ∉ finite_unitDirections.toFinset ∪ dualSecondShell := by
    simp [U, mem_dualSecondShell]
  have hd : Disjoint finite_unitDirections.toFinset dualSecondShell := by
    refine Finset.disjoint_left.mpr fun p hp hv => ?_
    have h₁ := (finite_unitDirections.mem_toFinset.mp hp).2
    have h₂ := (mem_dualSecondShell.mp hv).2
    norm_num [h₁] at h₂
  rw [a.units, a.vertices, centers, Finset.sum_insert h₀, Finset.sum_union hd, add_assoc]

theorem ambient_le (d : Tests) (z : Sample) :
    z.σ.restrict (closedBall 0 (3/2)) ≤ (∑ p ∈ centers, cut d z p) + z.σ.restrict away := by
  apply Measure.le_intro
  intro s hs _
  rw [Measure.restrict_apply hs, add_apply, Measure.restrict_apply hs,
    sum_apply, add_comm]
  have hc : s ∩ closedBall (0 : X) (3/2) ⊆ (s ∩ away) ∪ ⋃ p ∈ centers, s ∩ closedBall p (1/200) := by
    rintro x ⟨hx,hb⟩
    rcases cover hb with ha | hi
    · exact Or.inl ⟨hx,ha⟩
    obtain ⟨p,hp,hx'⟩ := mem_iUnion₂.mp hi
    exact Or.inr (mem_iUnion₂.mpr ⟨p,hp,hx,hx'⟩)
  refine (measure_mono hc).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
  refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [← Measure.restrict_apply hs, ← cut_restrict d z p le_rfl]
  exact Measure.restrict_le_self _

theorem comparison (a : Concrete d) (hp : Pair γ z.σ)
    (hr : z.rest = z.σ.restrict away) (hε : 0 < ε) (h₀ : ε < d.ε₀) :
    Comparison d z ε := by
  let := hp.tbν.locallyFinite
  have hi : Integrable (d.H ε) z.σ := by
    rw [a.smooth, H]
    have hc := hasCompactSupport_dilateKernel hasCompactSupport_overlapKernel hε
    exact (contDiff_smoothH hc (contDiff_dilateKernel contDiff_overlapKernel ε)).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_smoothH hc)
  have hj (p : X) := hi.mono_measure (cut_le a z p)
  have hk : Integrable (d.H ε) z.rest := hr.symm ▸ hi.integrableOn
  refine ⟨by rw [a.smooth]; exact (hp.smooth_energy_lower hε).1, ?_, hj 0,
    fun u _ => hj u, fun p _ => hj p, hk⟩
  have hsum : Integrable (d.H ε) (∑ p ∈ centers, cut d z p) :=
    integrable_finsetSum_measure.mpr fun p _ => hj p
  have hpos (x : X) : 0 ≤ d.H ε x := by rw [a.smooth]; exact (smoothH_dilate_mem_Icc hε x).1
  have hs : ∀ x ∉ closedBall (0 : X) (3/2), d.H ε x = 0 := by
    intro x hx
    rw [a.smooth]
    by_contra hne
    have hm := support_smoothH_dilate hε (show x ∈ Function.support (H ε) from hne)
    rw [mem_ball, dist_zero_right] at hm
    rw [mem_closedBall, dist_zero_right, not_le] at hx
    have hsqrt : Real.sqrt 2 ≤ 10/7 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith only [hsqrt, hm, hx, h₀, d.ε₀_le]
  calc
    _ = ∫ x in closedBall (0 : X) (3/2), d.H ε x ∂z.σ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hs).symm
    _ ≤ ∫ x, d.H ε x ∂((∑ p ∈ centers, cut d z p) + z.rest) :=
      integral_mono_measure (by rw [hr]; exact ambient_le d z) (Eventually.of_forall hpos)
        (hsum.add_measure hk)
    _ = _ := by
      rw [integral_add_measure hsum hk, integral_finsetSum_measure (fun p _ => hj p),
        sum_centers a]

end Estimates
end Cell
