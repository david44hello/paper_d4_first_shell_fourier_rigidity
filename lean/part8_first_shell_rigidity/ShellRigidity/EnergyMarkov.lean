-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Levels
public import ShellRigidity.WeightMass
public import ShellRigidity.ExpectedEnergy
public import ShellRigidity.EnergyCoercion
public import ShellRigidity.SpatialAverage

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem energy_markov {J : Measure Sample} (hj : normalized J)
    {δ : ℝ} (hd : 0 < δ) :
    J {ω : Sample | ENNReal.ofReal (24+δ) * weightMass < averagedEnergy ω.2} ≤
      ENNReal.ofReal (24 / (24+δ)) := by
  let t := ENNReal.ofReal (24 + δ) * weightMass
  have hpos : 0 < 24 + δ := by positivity
  have ht₀ : t ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_pos.mpr hpos).ne' weightMass_bounds.1.ne'
  have htfin : t ≠ ⊤ :=
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top weightMass_bounds.2).ne
  have hm : AEMeasurable (fun ω : Sample => averagedEnergy ω.2) J :=
    (energy_lsc.measurable.comp measurable_snd).aemeasurable
  have hratio : ENNReal.ofReal (24 / (24 + δ)) * t = 24 * weightMass := by
    dsimp only [t]
    rw [← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (24 : ℝ) / (24 + δ)),
      div_mul_cancel₀ _ hpos.ne', ENNReal.ofReal_ofNat]
  calc
    J {ω : Sample | ENNReal.ofReal (24+δ) * weightMass < averagedEnergy ω.2}
        ≤ J {ω : Sample | t ≤ averagedEnergy ω.2} :=
      measure_mono (fun {ω} hω => (show t < averagedEnergy ω.2 from hω).le)
    _ ≤ (∫⁻ ω, averagedEnergy ω.2 ∂J) / t :=
      meas_ge_le_lintegral_div hm ht₀ htfin
    _ = ENNReal.ofReal (24 / (24 + δ)) := by
      rw [expected_energy hj, ← hratio]
      change ENNReal.ofReal (24 / (24 + δ)) * t * t⁻¹ =
        ENNReal.ofReal (24 / (24 + δ))
      rw [mul_assoc, ENNReal.mul_inv_cancel ht₀ htfin, mul_one]

theorem base_ae {J : Measure Sample} (hj : normalized J) :
    ∀ᵐ ω ∂J, ω.1 ∈ base ∧ mono ω.2 := by
  obtain ⟨P, hp, hn, hjoint, _⟩ := hj
  have hP : ∀ᵐ X ∂J.map Prod.fst, (X.TranslationBounded ∧ X.UnitGap) ∧
      ¬ X.IsRigidD4 := by
    rw [hjoint.2.1]
    exact hp.2.1.and hn
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hP,
    hjoint.2.2.2] with ω hω hm
  exact ⟨⟨hω.1.1, hω.1.2, hω.2⟩, hm⟩

end ShellRigidity
