-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Levels
public import ShellRigidity.WeightMass
public import ShellRigidity.EnergyCoercion

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem energy_crop :
    ∃ m : ℕ, ∀ f : Field, mono f →
      averagedEnergy f ≤ 25 * weightMass → f ∈ level m := by
  obtain ⟨c, hc, hct, hco⟩ := energy_coercive
  have hinv : c⁻¹ < ⊤ :=
    lt_top_iff_ne_top.mpr fun h => hc.ne' (ENNReal.inv_eq_top.mp h)
  have hfin : c⁻¹ * (25 * weightMass) < ⊤ :=
    ENNReal.mul_lt_top hinv (ENNReal.mul_lt_top (by norm_num) weightMass_bounds.2)
  obtain ⟨m, hm⟩ := exists_nat_gt (c⁻¹ * (25 * weightMass)).toReal
  have hm' := ENNReal.ofReal_le_ofReal hm.le
  rw [ENNReal.ofReal_toReal hfin.ne, ENNReal.ofReal_natCast] at hm'
  refine ⟨m, fun f hf he => ⟨hf, ?_⟩⟩
  calc
    weightedMass f = c⁻¹ * (c * weightedMass f) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hc.ne' hct.ne, one_mul]
    _ ≤ c⁻¹ * (25 * weightMass) :=
      mul_le_mul_of_nonneg_left ((hco f).trans he) bot_le
    _ ≤ (m : ℝ≥0∞) := hm'

theorem energy_order {e : ℝ≥0∞}
    (h : ∀ n : ℕ, e ≤ ENNReal.ofReal (24 + 1 / ((n : ℝ) + 1)) * weightMass) :
    e ≤ 24 * weightMass := by
  have hε : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h24 : Tendsto (fun n : ℕ => 24 + 1 / ((n : ℝ) + 1))
      atTop (𝓝 (24 : ℝ)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (24 : ℝ))).add hε
  have hlim : Tendsto
      (fun n : ℕ => ENNReal.ofReal ((24 + 1 / ((n : ℝ) + 1)) * weightMass.toReal))
      atTop (𝓝 (ENNReal.ofReal (24 * weightMass.toReal))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp (h24.mul_const weightMass.toReal)
  have hbound : e ≤ ENNReal.ofReal (24 * weightMass.toReal) := by
    refine ge_of_tendsto hlim (Eventually.of_forall fun n => ?_)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal weightMass_bounds.2.ne]
    exact h n
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_toReal weightMass_bounds.2.ne] at hbound
  exact hbound

end ShellRigidity
