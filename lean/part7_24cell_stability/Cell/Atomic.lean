-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Sharp

@[expose] public section
noncomputable section
namespace Cell
open MeasureTheory Metric Filter Set FourierTransform
open scoped ENNReal Topology RealInnerProductSpace Classical

open scoped ContDiff

variable {μ γ ν : Measure X} {S : Set X}

private theorem finiteLocal (hμ : TB μ) : IsLocallyFiniteMeasure μ := by
  obtain ⟨M, hM, hm⟩ := hμ
  exact ⟨fun x => ⟨closedBall x 1, closedBall_mem_nhds x one_pos,
    (hm x).trans_lt (lt_top_iff_ne_top.mpr hM)⟩⟩

theorem origin_lower (hμ : TB μ) (h₀ : Measure.dirac 0 ≤ μ) : 1 ≤ μ.real {0} := by
  let := finiteLocal hμ
  rw [measureReal_def, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono (measure_singleton_lt_top (μ := μ)).ne
    (by simpa using h₀ {0})

theorem ae_mem_of_dev_zero (hb : TB μ) (hc : IsClosed S) (hne : S.Nonempty)
    (hd : ∀ D : ℝ, 0 < D → dev D S μ = 0) : ∀ᵐ x ∂μ, x ∈ S := by
  let := finiteLocal hb
  have hall (n : ℕ) : ∀ᵐ x ∂μ, x ∈ closedBall (0 : X) ((n : ℝ) + 1) → x ∈ S := by
    rw [← ae_restrict_iff' measurableSet_closedBall]
    have hi := ((continuous_infDist_pt S).pow 2).continuousOn.integrableOn_compact (μ := μ)
      (isCompact_closedBall (0 : X) ((n : ℝ) + 1))
    have hh := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (infDist x S)) hi).mp
      (hd _ (by positivity))
    filter_upwards [hh] with x hx
    exact (hc.mem_iff_infDist_zero hne).mpr (sq_eq_zero_iff.mp hx)
  filter_upwards [ae_all_iff.mpr hall] with x hx
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  exact hx n (by rw [mem_closedBall, dist_zero_right]; linarith)

theorem zero_rigidity_on_support (hs : Stability) (hp : Pair γ ν) (he : E ν = 0) :
    γ.real {0} = 1 ∧ ν.real {0} = 1 ∧ (∀ᵐ x ∂γ, x ∈ L) ∧ (∀ᵐ x ∂ν, x ∈ dual) := by
  have hg := origin_lower hp.tbγ hp.originγ
  have hn := origin_lower hp.tbν hp.originν
  have hD (D : ℝ) (hD : 0 < D) :
      γ.real {0} = 1 ∧ ν.real {0} = 1 ∧ dev D L γ = 0 ∧ dev D dual ν = 0 := by
    obtain ⟨C, _, hC⟩ := hs D hD
    have hl := hC γ ν hp
    rw [he, mul_zero, loss] at hl
    have hg' := dev_nonneg D L γ
    have hn' := dev_nonneg D dual ν
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  exact ⟨(hD 1 one_pos).1, (hD 1 one_pos).2.1,
    ae_mem_of_dev_zero hp.tbγ isClosed_L ⟨0, zero_mem_L⟩ (fun D hd => (hD D hd).2.2.1),
    ae_mem_of_dev_zero hp.tbν isClosed_dual ⟨0, zero_mem_dual⟩ (fun D hd => (hD D hd).2.2.2)⟩

private theorem countable_grid (hc : IsClosed S) (hd : IsDiscrete S) : S.Countable := by
  have h : S ⊆ ⋃ n : ℕ, closedBall (0 : X) n ∩ S := by
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    exact mem_iUnion.mpr ⟨n, by rw [mem_closedBall, dist_zero_right]; exact hn.le, hx⟩
  exact (Set.countable_iUnion fun n : ℕ =>
    (((isCompact_closedBall (0 : X) n).inter_right hc).finite
      (hd.mono inter_subset_right)).countable).mono h

theorem eq_comb_of_atoms (hc : IsClosed S) (hd : IsDiscrete S) (ha : ∀ᵐ x ∂μ, x ∈ S)
    (hatom : ∀ p ∈ S, μ.real {p} = 1) : μ = comb S := by
  ext t ht
  rw [comb, Measure.restrict_apply ht]
  have hi : μ t = μ (t ∩ S) := by
    rw [← Measure.restrict_apply ht, Measure.restrict_eq_self_of_ae_mem ha]
  rw [hi]
  let s := t ∩ S
  have hct : s.Countable := (countable_grid hc hd).mono inter_subset_right
  have hdisj : s.PairwiseDisjoint (fun x : X => ({x} : Set X)) := by
    intro x _ y _ hxy
    exact disjoint_singleton.mpr hxy
  have hu : (⋃ x ∈ s, ({x} : Set X)) = s := by ext; simp
  have hh (m : Measure X) : m s = ∑' p : s, m {(p : X)} :=
    (congrArg m hu.symm).trans (measure_biUnion (μ := m) hct hdisj (fun x _ => measurableSet_singleton x))
  rw [hh μ, hh Measure.count]
  exact tsum_congr fun p => by rw [Measure.count_singleton]; exact
    (ENNReal.toReal_eq_one_iff _).mp (hatom _ p.property.2)

def atomicProbe : SchwartzMap X ℂ :=
  let b : ContDiffBump (0 : X) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  (b.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff)

theorem probe_values (x : X) : (x = 0 → atomicProbe x = 1) ∧ (1 ≤ ‖x‖ → atomicProbe x = 0) := by
  let b : ContDiffBump (0 : X) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  change (x = 0 → (b x : ℂ) = 1) ∧ (1 ≤ ‖x‖ → (b x : ℂ) = 0)
  constructor
  · rintro rfl
    rw [b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le), Complex.ofReal_one]
  · intro hx
    rw [b.zero_of_le_dist (by rw [dist_zero_right]; exact hx), Complex.ofReal_zero]

theorem probe_integral (hS : S.Pairwise fun x y => 1 ≤ dist x y)
    (ha : ∀ᵐ x ∂μ, x ∈ S) {p : X} (hp : p ∈ S) :
    (∫ x, atomicProbe (x - p) ∂μ) = (μ.real {p} : ℂ) := by
  calc
    _ = ∫ x, ({p} : Set X).indicator (fun _ => (1 : ℂ)) x ∂μ := by
      apply integral_congr_ae
      filter_upwards [ha] with x hx
      by_cases he : x = p
      · subst x
        simpa using (probe_values (p - p)).1 (sub_self _)
      · rw [indicator_of_notMem he]
        exact (probe_values _).2 (by rw [← dist_eq_norm]; exact hS hx hp he)
    _ = _ := by rw [integral_indicator (measurableSet_singleton _), setIntegral_const,
      Complex.real_smul, mul_one]

end Cell
