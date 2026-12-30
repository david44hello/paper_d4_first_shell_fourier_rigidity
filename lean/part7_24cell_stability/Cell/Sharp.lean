-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Statements
public import Cell.Comb
public import Cell.Geometry
public import Cell.Lattices

@[expose] public section
noncomputable section
namespace Cell
open MeasureTheory Metric Filter Set FourierTransform
open scoped ENNReal Topology RealInnerProductSpace Classical

/-- A joint witness, including the origin conditions and translation bounds. -/
theorem lattice_pair : Pair (comb L) (comb dual) :=
  ⟨comb_TB isClosed_L isDiscrete_L sub_mem_L, comb_TB isClosed_dual isDiscrete_dual sub_mem_dual,
    comb_fourier, comb_origin zero_mem_L, comb_origin zero_mem_dual⟩

theorem TB.scale {μ : Measure X} (ht : TB μ) {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    TB (a • μ) := by
  obtain ⟨M, hM, h⟩ := ht
  exact ⟨a * M, ENNReal.mul_ne_top ha hM, fun x => by
    rw [smul_apply, smul_eq_mul]
    exact mul_le_mul_right (h x) a⟩

theorem Pair.scale {γ ν : Measure X} (hp : Pair γ ν) {a : ℝ≥0∞} (ha : a ≠ ⊤) (ha1 : 1 ≤ a) :
    Pair (a • γ) (a • ν) := by
  have hmono (μ : Measure X) : μ ≤ a • μ := by
    intro s
    rw [smul_apply, smul_eq_mul]
    exact le_mul_of_one_le_left (by exact bot_le) ha1
  refine ⟨hp.tbγ.scale ha, hp.tbν.scale ha, ?_,
    hp.originγ.trans (hmono γ), hp.originν.trans (hmono ν)⟩
  intro f
  rw [integral_smul_measure, integral_smul_measure, hp.fourier f]
  simp only [Complex.real_smul]
  ring

private theorem comb_atom {S : Set X} (hz : (0 : X) ∈ S) :
    comb S {0} = 1 := by
  rw [comb, Measure.restrict_apply (measurableSet_singleton _),
    inter_eq_left.mpr (singleton_subset_iff.mpr hz), Measure.count_singleton]

theorem excess_add {ν : Measure X} (hν : Measure.dirac 0 ≤ ν)
    (hi : Integrable h ν) : E ν + h 0 = ∫ x, h x ∂ν := by
  conv_rhs => rw [← Measure.sub_add_cancel_of_le hν]
  rw [integral_add_measure (hi.mono_measure Measure.sub_le) (integrable_dirac (by simp)),
    integral_dirac]
  rfl

private theorem scale_excess {a : ℝ≥0∞} (ha : a ≠ ⊤) (ha1 : 1 ≤ a) :
    E (a • comb dual) = (a.toReal - 1) * h 0 := by
  have hf : IsLocallyFiniteMeasure (comb dual) := by
    obtain ⟨M, hM, h⟩ := lattice_pair.tbν
    exact ⟨fun x => ⟨closedBall x 1, closedBall_mem_nhds x one_pos, (h x).trans_lt
      (lt_top_iff_ne_top.mpr hM)⟩⟩
  have hi : Integrable h (comb dual) :=
    continuous_h.integrable_of_hasCompactSupport hasCompactSupport_h
  have h₁ := excess_add lattice_pair.originν hi
  rw [E_comb_dual, zero_add] at h₁
  have h₂ := excess_add (lattice_pair.scale ha ha1).originν (hi.smul_measure ha)
  rw [integral_smul_measure, smul_eq_mul, ← h₁] at h₂
  linarith

theorem dev_nonneg (D : ℝ) (S : Set X) (μ : Measure X) : 0 ≤ dev D S μ :=
  integral_nonneg (fun _ => sq_nonneg _)

/-- Scaling the two combs together gives sharpness even on balls too small to
contain the first nonzero shell, because the left side includes both origin masses. -/
theorem sharp (D : ℝ) : SharpAt D := by
  have hh := h_zero_pos
  refine ⟨(h 0)⁻¹, inv_pos.mpr hh, fun b hb => ?_⟩
  let t := b / 2 / h 0
  have ht : 0 < t := by unfold t; positivity
  let a := ENNReal.ofReal (1 + t)
  have ha : a ≠ ⊤ := ENNReal.ofReal_ne_top
  have ha1 : 1 ≤ a := ENNReal.one_le_ofReal.mpr (by linarith)
  have he : a.toReal = 1 + t := ENNReal.toReal_ofReal (by positivity)
  have hE : E (a • comb dual) = b / 2 := by
    rw [scale_excess ha ha1, he, add_sub_cancel_left]
    exact div_mul_cancel₀ _ hh.ne'
  refine ⟨_, _, lattice_pair.scale ha ha1, hE.symm ▸ half_pos hb, hE.symm ▸ half_lt_self hb, ?_⟩
  have hi : (h 0)⁻¹ * E (a • comb dual) = t := by rw [hE, inv_mul_eq_div]
  rw [hi, loss, measureReal_def, measureReal_def, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, comb_atom zero_mem_L, comb_atom zero_mem_dual,
    mul_one, he]
  linarith only [ht, dev_nonneg D L (a • comb L), dev_nonneg D dual (a • comb dual)]

end Cell
