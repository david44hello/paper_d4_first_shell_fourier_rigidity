-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Equality
public import Cell.Volume
public import Cell.Physical
public import Cell.Reciprocal
public import Cell.Absorption

@[expose] public section
noncomputable section
namespace Cell
open MeasureTheory Metric Filter Set FourierTransform
open scoped ENNReal Topology RealInnerProductSpace Classical

variable {γ ν : Measure X}

/-- The excess bounds the reciprocal origin mass minus one. -/
theorem Pair.reciprocal_atom (hp : Pair γ ν) : ν.real {0} - 1 ≤ E ν := by
  let := hp.tbν.locallyFinite
  have hi : Integrable h ν := continuous_h.integrable_of_hasCompactSupport hasCompactSupport_h
  have hle := setIntegral_le_integral (s := ({0} : Set X)) hi (Eventually.of_forall h_nonneg)
  rw [Measure.restrict_singleton, integral_smul_measure, integral_dirac, smul_eq_mul,
    h_zero, mul_one, ← measureReal_def, ← excess_add hp.originν hi, h_zero] at hle
  linarith

/-- It suffices to bound the full physical kernel integral from above. -/
theorem origin_of_kernel {k : X → ℝ} (hk : k 0 = 1) (hpos : ∀ x, 0 ≤ k x)
    (hi : Integrable k γ) (hle : (∫ x, k x ∂γ) ≤ E ν + 1) : γ.real {0} - 1 ≤ E ν := by
  have h₀ := setIntegral_le_integral (s := ({0} : Set X)) hi (Eventually.of_forall hpos)
  rw [Measure.restrict_singleton, integral_smul_measure, integral_dirac, smul_eq_mul,
    hk, mul_one, ← measureReal_def] at h₀
  linarith

/-- A single positive weight is enough. The localization constants may
depend on the observation radius but never on the Fourier pair. -/
theorem localization_of_weight {Z : Measure X → Measure X → Absorption.Sample}
    {W : X → ℝ} {c : ℝ} (hc : 0 < c)
    (hlow : ∀ z, c * phaseWeight z ≤ W z)
    (hint : ∀ γ ν, Pair γ ν → Integrable W γ)
    (hT : ∀ γ ν, Pair γ ν → (Z γ ν).T = totalPhaseCost γ W)
    (hγ : ∀ γ ν, Pair γ ν → γ.real {0} - 1 ≤ E ν) :
    Absorption.Localization Z := by
  refine ⟨hγ, fun _ _ hp => hp.reciprocal_atom, ?_, ?_⟩
  · intro D hd
    obtain ⟨G, hG, h⟩ := physical_localization_of_lower_bound D hd hc
    refine ⟨G, hG.le, fun γ ν hp => ?_⟩
    rw [hT γ ν hp]
    exact h hp.tbγ (hint γ ν hp) hlow
  · intro D _
    obtain ⟨C, hC, h⟩ := reciprocal_dev_le_total D hc
    refine ⟨C, hC.le, fun γ ν hp => ?_⟩
    rw [hT γ ν hp]
    exact h hp (hint γ ν hp) hlow

theorem stability_from_phase {W : X → ℝ} {c : ℝ} (hc : 0 < c)
    (hlow : ∀ z, c * phaseWeight z ≤ W z)
    (hint : ∀ γ ν, Pair γ ν → Integrable W γ)
    (hγ : ∀ γ ν, Pair γ ν → γ.real {0} - 1 ≤ E ν)
    {C : ℝ} (hC : 0 < C)
    (hbound : ∀ γ ν, Pair γ ν → totalPhaseCost γ W ≤ C * E ν) :
    Stability := by
  let Z : Measure X → Measure X → Absorption.Sample :=
    fun γ ν => ⟨ν, 0, totalPhaseCost γ W, 0⟩
  exact (localization_of_weight (Z := Z) hc hlow hint (fun _ _ _ => rfl) hγ).stability hC hbound

/-- Theorem 1 conditional on the physical atom estimate and the remaining
smoothing, local moment, and mass recovery estimates in Part III. -/
theorem from_uniform_estimates {d : Absorption.Tests}
    {Z : Measure X → Measure X → Absorption.Sample}
    {W : X → ℝ} {c : ℝ} (hc : 0 < c)
    (hlow : ∀ z, c * phaseWeight z ≤ W z)
    (hint : ∀ γ ν, Pair γ ν → Integrable W γ)
    (hT : ∀ γ ν, Pair γ ν → (Z γ ν).T = totalPhaseCost γ W)
    (hγ : ∀ γ ν, Pair γ ν → γ.real {0} - 1 ≤ E ν)
    (a : Absorption.Uniform d Z) : TheoremOne :=
  theorem_one_of_stability
    (stability_of_absorption a (localization_of_weight hc hlow hint hT hγ))

end Cell
