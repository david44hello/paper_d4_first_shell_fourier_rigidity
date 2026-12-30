-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Stability
public import Cell.PhaseKernel
public import Cell.Symmetry
public import Cell.Translate

@[expose] public section
noncomputable section
namespace Cell
open MeasureTheory Metric Filter Set FourierTransform
open scoped ENNReal Topology RealInnerProductSpace Classical

variable {γ ν : Measure X} {Φ W : X → ℝ}

def kernelSquare (x : X) : ℝ := ‖(𝓕 (V.indicator (fun _ => (1 : ℂ)))) x / (rho : ℂ)‖ ^ 2

def EnergyFormula : Prop := ∀ γ ν : Measure X, Pair γ ν →
  Integrable kernelSquare γ ∧ (∫ z, kernelSquare z ∂(γ - Measure.dirac 0)) = E ν

theorem recovery (henergy : EnergyFormula) (k : IsPhaseKernel Φ W)
    {r : ℝ} (hr : 0 < r) (hu : r < 1/10) :
    ∃ C : ℝ, 0 < C ∧ ∀ γ ν : Measure X, Pair γ ν → ∀ u ∈ U,
      1 - C * (E ν + Real.sqrt (E ν * totalPhaseCost γ W)) ≤ ν.real (closedBall u r) := by
  obtain ⟨c, hc, hl⟩ := k.lower
  obtain ⟨β, hprob, hβ, B, _, hB⟩ := Ridge.exists_G_translate hr hc
  apply Symmetry.uniform_recovery (W := W) hr hu hβ (C := B)
  intro γ ν hp
  obtain ⟨hi, he⟩ := henergy γ ν hp
  exact hB hp hi he.le (k.integrable hp) hl

/-- At zero excess, recovery at every fixed radius forces a full atom at
each unit. This step does not use curvature or the quantitative absorption. -/
theorem Pair.unit_atom_of_zero (hp : Pair γ ν) (he : E ν = 0) (henergy : EnergyFormula)
    {u : X} (hu : u ∈ U) : 1 ≤ ν.real {u} := by
  let := hp.tbν.locallyFinite
  obtain ⟨Φ, W, k⟩ := exists_phaseKernel
  have hlow : 1 ≤ ν {u} := by
    rw [Set.measure_eq_iInf_isOpen ({u} : Set X)]
    refine le_iInf fun s => le_iInf fun hsub => le_iInf fun hs => ?_
    obtain ⟨d, hd, hd'⟩ := Metric.isOpen_iff.mp hs u (hsub (mem_singleton _))
    let r := min (d/2) (1/20)
    have hr : 0 < r := lt_min (half_pos hd) (by norm_num)
    have hr' : r < 1/10 := (min_le_right _ _).trans_lt (by norm_num)
    obtain ⟨C, _, hC⟩ := recovery henergy k hr hr'
    have h := hC γ ν hp u hu
    simp only [he, zero_mul, Real.sqrt_zero, add_zero, mul_zero, sub_zero, measureReal_def] at h
    have h' : 1 ≤ ν (closedBall u r) := by
      simpa only [ENNReal.ofReal_one, ENNReal.ofReal_toReal measure_closedBall_lt_top.ne] using
        ENNReal.ofReal_le_ofReal h
    exact h'.trans (measure_mono ((closedBall_subset_ball ((min_le_left _ _).trans_lt
      (half_lt_self hd))).trans hd'))
  simpa [measureReal_def] using ENNReal.toReal_mono measure_singleton_lt_top.ne hlow

theorem Pair.phase_zero_of_zero (hp : Pair γ ν) (he : E ν = 0) (henergy : EnergyFormula)
    (k : IsPhaseKernel Φ W) : totalPhaseCost γ W = 0 := by
  let := hp.tbν.locallyFinite
  apply le_antisymm _ (totalPhaseCost_nonneg k.weight_nonneg)
  obtain ⟨C, _, hC⟩ := k.integral_le_one_add
  have h₀ := hC hp
  rw [he, mul_zero, add_zero] at h₀
  rw [k.total hp]
  apply mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ rho by norm_num [rho])
  refine Finset.sum_nonpos fun u hu => sub_nonpos.mpr (h₀.trans ?_)
  have h := hp.unit_atom_of_zero he henergy (finite_unitDirections.mem_toFinset.mp hu)
  have hi := setIntegral_le_integral (s := {u}) (k.shift_integrable ν u)
    (Eventually.of_forall fun x => k.nonneg (x - u))
  rw [integral_singleton, sub_self, k.normalized, smul_eq_mul, mul_one] at hi
  exact h.trans hi

theorem equality_from_energy (henergy : EnergyFormula) : EqualityCase := by
  intro γ ν hp
  constructor
  · intro he
    obtain ⟨Φ,W,k⟩ := exists_phaseKernel
    obtain ⟨c, hc, hl⟩ := k.lower
    have ht := hp.phase_zero_of_zero he henergy k
    have hg := (totalPhaseCost_eq_zero_iff (k.integrable hp) (fun z =>
      (mul_pos hc (phaseWeight_pos z)).trans_le (hl z))).mp ht
    have hν : ∀ᵐ x ∂ν, x ∈ dual := by
      apply ae_mem_of_dev_zero hp.tbν isClosed_dual ⟨0,zero_mem_dual⟩
      intro D _
      obtain ⟨C, _, hC⟩ := reciprocal_dev_le_total D hc
      have hh := hC hp (k.integrable hp) hl
      rw [he, ht, add_zero, mul_zero] at hh
      exact le_antisymm hh (dev_nonneg _ _ _)
    have h₀ : ν.real {0} = 1 := by
      linarith only [origin_lower hp.tbν hp.originν, hp.reciprocal_atom, he]
    have hn := reciprocal_of_support hp hg hν h₀
    subst ν
    exact ⟨physical_of_support hp hg, rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact E_comb_dual

end Cell
