-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Levels
public import ShellRigidity.WeightMass
public import ShellRigidity.Separated
public import ShellRigidity.EnergyDiagonal
public import ShellRigidity.PeriodicSpectrum
public import ShellRigidity.Rigidity

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FourierTransform
open FirstShell.UnitGapBasics
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem energy_exact {X : CountingMeasure} (hx : X.UnitGap)
    {f : Field} (hs : flatSites X f)
    {V : Finset E4} {c : E4 → ℂ} (hb : band V c f) :
    averagedEnergy f =
      ENNReal.ofReal (∑ v ∈ V, ‖c v‖ ^ 2) * weightMass := by
  have hΓ := mem_phaseGroup hs hb
  have hsep : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → 1 / 2 ≤ ‖u - v‖ := by
    intro u hu v hv huv
    exact phase_separation hx
      ((phaseGroup X).sub_mem (hΓ u hu) (hΓ v hv)) (sub_ne_zero.mpr huv)
  have hsum : 0 ≤ ∑ v ∈ V, ‖c v‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hw (y : E4) : 0 ≤ decayWeight y := by
    unfold decayWeight
    positivity
  have hinner (y : E4) :
      (∫⁻ x : E4,
        ENNReal.ofReal (stdKernel x * decayWeight y * f (x + y) ^ 2) ∂volume) =
        ENNReal.ofReal ((∑ v ∈ V, ‖c v‖ ^ 2) * decayWeight y) := by
    obtain ⟨hi, he⟩ := energy_diagonal hb hsep y
    have hmul (x : E4) :
        stdKernel x * decayWeight y * f (x + y) ^ 2 =
          stdKernel x * f (x + y) ^ 2 * decayWeight y :=
      mul_right_comm _ _ _
    have hnonneg (x : E4) :
        0 ≤ stdKernel x * f (x + y) ^ 2 * decayWeight y :=
      mul_nonneg (mul_nonneg (stdKernel_nonneg x) (sq_nonneg _)) (hw y)
    simp_rw [hmul]
    rw [← ofReal_integral_eq_lintegral_ofReal (hi.mul_const (decayWeight y))
      (Eventually.of_forall hnonneg), integral_mul_const, he]
  unfold averagedEnergy weightMass
  simp_rw [hinner]
  rw [← ofReal_integral_eq_lintegral_ofReal
        (weight_integrable.const_mul (∑ v ∈ V, ‖c v‖ ^ 2))
        (Eventually.of_forall fun y => mul_nonneg hsum (hw y)),
      integral_const_mul, ENNReal.ofReal_mul hsum,
      ← ofReal_integral_eq_lintegral_ofReal weight_integrable
        (Eventually.of_forall hw)]

theorem flat_impossible (hk : DLMK_Kissing4) {X : CountingMeasure}
    (hx : X ∈ base) {f : Field} (hm : mono f) (hs : flatSites X f)
    (he : averagedEnergy f ≤ 24 * weightMass) : False := by
  obtain ⟨htb, hgap, hnr⟩ := hx
  obtain ⟨V, c, hb⟩ := finiteSpectrum_of_flatSites hm hs (site_span hgap)
  apply hnr
  apply (rigid_energy hk htb hgap hb hs).2
  rw [energy_exact hgap hs hb] at he
  obtain ⟨hw, hf⟩ := weightMass_bounds
  have hle := mul_le_mul_of_nonneg_right he
    (show 0 ≤ weightMass⁻¹ from bot_le)
  apply (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 24)).mp
  rw [ENNReal.ofReal_ofNat]
  simpa only [mul_assoc, ENNReal.mul_inv_cancel hw.ne' hf.ne, mul_one] using hle

end ShellRigidity

end

end
