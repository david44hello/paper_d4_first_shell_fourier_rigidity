-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Budgets
public import Cell.Average

@[expose] public section
noncomputable section
namespace Cell
open MeasureTheory Metric Filter Set FourierTransform
open scoped ENNReal Topology RealInnerProductSpace Classical

namespace Estimates
open Absorption Symmetry

variable {d : Tests} {z : Sample} {γ ν : Measure X} {ε : ℝ} {Φ W : X → ℝ}

def sample (W : X → ℝ) (γ ν : Measure X) : Sample :=
  ⟨average ν, (average ν).restrict away, totalPhaseCost γ W, unitSlope χ (average ν)⟩

theorem sample_moments (a : Concrete d) (hp : Pair γ z.σ)
    (ht : z.T = totalPhaseCost γ W) {C : ℝ} (hC : C ≤ d.A)
    (k : IsPhaseKernel Φ W)
    (hm : ∀ p ∈ centers, |(localized z.σ p).real univ - 1| + Q p (localized z.σ p) ≤
      C * (E z.σ + totalPhaseCost γ W)) {p : X} (hpc : p ∈ centers) (hp₀ : p ≠ 0) :
    Moments d z (E z.σ) p := by
  apply moments_of_mass a hp (center_dual hpc) hp₀
  rw [localized_cut a, ht]
  exact (hm p hpc).trans (mul_le_mul_of_nonneg_right hC
    (add_nonneg (E_nonneg _) (totalPhaseCost_nonneg k.weight_nonneg)))

/-- The five bounds on the common upper constant are fixed before
the smoothing radius and the observed measures are chosen. -/
theorem budget (k : IsPhaseKernel Φ W) (hw : ∀ x y : X, ‖x‖ = ‖y‖ → W x = W y)
    (hm : massEstimate W) :
    ∃ B : ℝ, 0 < B ∧ ∀ d : Tests, Concrete d → d.Φ = Φ → B ≤ d.A →
      ∀ γ ν, Pair γ ν → Bounds d (sample W γ ν) (E ν) := by
  obtain ⟨c,hc,hl⟩ := k.lower
  obtain ⟨a₁,ha₁,h₁⟩ := phase_budget k
  obtain ⟨a₂,ha₂,h₂⟩ := hm
  obtain ⟨a₃,ha₃,h₃⟩ := first_moments_of_symmetry k χ_smooth χ_compact χ_nonneg χ_radial
  obtain ⟨a₄,ha₄,h₄⟩ := zero_mass
  obtain ⟨a₅,ha₅,h₅⟩ := compact_mass_le_E_add_total compact_away disjoint_away hc
  refine ⟨a₁+a₂+a₃+a₄+a₅, by positivity, ?_⟩
  intro d a hΦ hA γ ν hp
  let b := sample W γ ν
  have hp' : Pair (average γ) b.σ := average_pair hp
  have hs : Invariant b.σ := invariant_average ν
  have ht : b.T = totalPhaseCost (average γ) W :=
    (totalPhaseCost_average (k.integrable hp) hw).symm
  have he : E b.σ = E ν := E_average hp
  have hr : b.rest = b.σ.restrict away := rfl
  let := hp'.tbν.locallyFinite
  have hf : IsFiniteMeasure b.rest := by
    rw [hr]
    exact ⟨by rw [Measure.restrict_apply_univ]; exact compact_away.measure_lt_top⟩
  obtain ⟨hu, hv⟩ := h₃ d a.cutoff a.vertices (by linarith) _ b hp' hs ht rfl
  have hlocal := @sample_moments d b (average γ) Φ W a hp' ht a₂ (by linarith) k (h₂ _ _ hp')
  rw [← he]
  refine ⟨h₁ d a hΦ (by linarith) _ b hp' ht, ?_, ?_, hu, hv, cut_finite a b 0,
    ?_, hf, ?_, continuous_h.integrable_of_hasCompactSupport hasCompactSupport_h,
    overlap_budget hp' (by rw [hr]; exact away_le hp'), fun _ hε h₀ => comparison a hp' hr hε h₀⟩
  · intro u h
    have hu' := (d.unit_iff u).mp h
    exact hlocal (mem_centers.mpr (.inr (.inl hu'))) (fun h0 => by
      have hn := hu'.2
      simp [h0] at hn)
  · intro p h
    rw [a.vertices] at h
    exact hlocal (mem_centers.mpr (.inr (.inr h))) (fun h0 => by
      have hn := (mem_dualSecondShell.mp h).2
      norm_num [h0] at hn)
  · exact (h₄ d a _ b hp').trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (by linarith) (E_nonneg _)))
  · change b.rest.real univ ≤ d.A * (E b.σ + b.T)
    rw [hr, measureReal_def, Measure.restrict_apply_univ, ht]
    exact (h₅ hp' (k.integrable hp') hl).trans (mul_le_mul_of_nonneg_right (by linarith)
      (add_nonneg (E_nonneg _) (totalPhaseCost_nonneg k.weight_nonneg)))

theorem recovered (k : IsPhaseKernel Φ W) (hw : ∀ x y : X, ‖x‖ = ‖y‖ → W x = W y)
    (d : Tests) (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 10) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ γ ν, Pair γ ν → ∀ u ∈ d.units,
      Recovered (sample W γ ν) (E ν) R r u := by
  obtain ⟨C,hC,h⟩ := all_directions k hr hr'
  refine ⟨C,hC.le,fun γ ν hp u hu => ?_⟩
  have hb := h _ _ (average_pair hp) u ((d.unit_iff _).mp hu)
  rw [totalPhaseCost_average (k.integrable hp) hw, E_average hp] at hb
  exact hb

theorem smoothing (a : Concrete d) (hA : 16 ≤ d.A) (hε : 0 < ε) (h₀ : ε < d.ε₀)
    (hf : ∀ u ∈ d.units, Facet d ε u)
    (hv : ∀ p ∈ d.vertices, ∃ g, Vertex d ε p g) : Smoothing d ε := by
  refine ⟨?_, ?_, ?_, ?_, hf, hv⟩
  · rw [a.units, a.vertices, a.smooth]
    exact sum_smoothH_dilate hε (by linarith only [h₀,d.ε₀_le])
  · rw [a.smooth]; exact smoothH_dilate_mem_Icc hε 0
  · rw [a.smooth]; exact smoothH_dilate_maximum hε
  · rw [a.smooth]
    exact fun x => (smoothH_dilate_le hε x).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hA hε.le))

def FacetEstimate : Prop :=
  ∃ A c c₀ ε₀ : ℝ, 0 < A ∧ 0 < c ∧ 0 < c₀ ∧ 0 < ε₀ ∧
    ∀ d : Tests, Concrete d → A ≤ d.A → d.c ≤ c → d.c₀ ≤ c₀ → d.ε₀ ≤ ε₀ →
    ∀ ε : ℝ, 0 < ε → ε < d.ε₀ → ∀ u ∈ d.units, Facet d ε u

def VertexEstimate : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ d : Tests, Concrete d → A ≤ d.A →
    ∀ ε : ℝ, 0 < ε → ε < d.ε₀ → ∀ p ∈ d.vertices, ∃ g, Vertex d ε p g

theorem assemble (hm : ∀ {Φ W : X → ℝ}, IsPhaseKernel Φ W → massEstimate W)
    (hf : FacetEstimate) (hv : VertexEstimate) : Stability := by
  obtain ⟨Φ,W,k,_,hw⟩ := exists_radial_phaseKernel
  obtain ⟨b,hb,h⟩ := budget k hw (hm k)
  obtain ⟨A,c,t,s,hA,hc,ht,hs,hf⟩ := hf
  obtain ⟨B,hB,hv⟩ := hv
  let d : Tests := {
    units := finite_unitDirections.toFinset
    vertices := dualSecondShell
    unit_iff := fun u => finite_unitDirections.mem_toFinset
    units_nonempty := ⟨Ridge.v, finite_unitDirections.mem_toFinset.mpr Ridge.v_mem_U⟩
    vertex_norm := by
      intro p hp
      nlinarith [(mem_dualSecondShell.mp hp).2]
    χ := χ
    χ_measurable := χ_smooth.continuous.measurable
    χ_one := χ_one
    χ_zero := χ_zero
    Φ := Φ
    H := H
    A := 16 + b + A + B
    c := min c 1
    c₀ := min t 1
    ε₀ := min s (1/200)
    one_le_A := by linarith
    c_pos := lt_min hc one_pos
    c_le := min_le_right _ _
    c₀_pos := lt_min ht one_pos
    c₀_le := min_le_right _ _
    ε₀_pos := lt_min hs (by norm_num)
    ε₀_le := min_le_right _ _ }
  have ha : Concrete d := ⟨rfl,rfl,rfl,rfl⟩
  have hd : d.A = 16 + b + A + B := rfl
  have hu : Uniform d (sample W) := by
    refine ⟨?_, h d ha rfl (by linarith), recovered k hw d⟩
    intro ε he he'
    exact smoothing ha (by linarith) he he'
      (hf d ha (by linarith) (min_le_left _ _) (min_le_left _ _) (min_le_left _ _) ε he he')
      (hv d ha (by linarith) ε he he')
  obtain ⟨C,hC,hc⟩ := uniform_phase hu
  exact stability_of_kernel k hC hc

end Estimates
end Cell
