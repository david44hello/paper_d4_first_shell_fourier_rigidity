-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.ScaleField

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell MeasureTheory Filter FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

/-! # From normalized fields to spectral projections -/

def ProjectionExists : Prop :=
  ∀ (P : Measure CountingMeasure) (η : Measure E4) (S : Set E4),
    StationaryUnitGapLaw P → IsDiffraction P η → selection S → ∃ J, projection P η S J

def ProjectionValues : Prop :=
  ∀ (P : Measure CountingMeasure) (η : Measure E4) (S : Set E4) (J : Measure Sample),
    StationaryUnitGapLaw P → IsDiffraction P η → selection S → projection P η S J →
      moment J = η.real S ∧ meanSite J = η.real S

lemma centered_eq {J : Measure Sample} {B : 𝓢(E4, ℂ)}
    (hm : moment J ≠ 0) (hc : correlation B J ≠ 0) :
    centered B J = correlation B J - 24 * moment J := by
  have i₁ : Integrable (fun ω : Sample => filtered B ω.1 0 * ω.2 0 ^ 2) J :=
    Classical.byContradiction fun h => hc (integral_undef h)
  have i₂ : Integrable (fun ω : Sample => ω.2 0 ^ 2) J :=
    Classical.byContradiction fun h => hm (integral_undef h)
  unfold centered correlation moment
  simp_rw [sub_mul]
  rw [integral_sub i₁ (i₂.const_mul 24), integral_const_mul]

theorem projection_of_normalized {B : 𝓢(E4, ℂ)} {ε : ℝ}
    (hε : 0 < ε) (hε' : ε < 1) (hF : FieldBound B ε)
    (hex : ProjectionExists) (hval : ProjectionValues) : ProjectionBound B ε := by
  intro P η S hp hnc hη hS hm
  refine ⟨hex P η S hp hη hS, ?_⟩
  intro J hj
  obtain ⟨hv, hl⟩ := hval P η S J hp hη hS hj
  have hpos : 0 < η.real S := by linarith
  let a := (Real.sqrt (η.real S))⁻¹
  have ha : a^2 * η.real S = 1 := by
    unfold a
    rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  obtain ⟨K, hk, he, hℓ, hcorr⟩ := scale_field hj.1 a B
  have he1 : moment K = 1 := by rw [he, hv, ha]
  have hℓ1 : meanSite K ^ 2 = η.real S := by
    rw [hℓ, hl, mul_pow, sq (η.real S), ← mul_assoc, ha, one_mul]
  have h := hF P K hp hnc hk he1 (hℓ1.symm ▸ hm)
  rw [hcorr] at h
  have hc : (24 + ε) * η.real S ≤ correlation B J := by
    have := mul_le_mul_of_nonneg_right h hpos.le
    rwa [mul_right_comm (a^2), ha, one_mul] at this
  have hc0 : 0 < correlation B J := lt_of_lt_of_le (by positivity) hc
  rw [centered_eq (hv.symm ▸ hpos.ne') hc0.ne', hv]
  linarith

def UniformFields : Prop :=
  ∀ h : ℝ → ℝ, admissible h → ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
    ∀ B : 𝓢(E4, ℂ), multiplier h B → FieldBound B ε

theorem correlation_of_fields (hf : UniformFields) (hex : ProjectionExists)
    (hval : ProjectionValues) : UniformCorrelation := by
  intro h hh
  obtain ⟨ε, hε, hε', hB⟩ := hf h hh
  exact ⟨ε, hε, hε', fun B hb =>
    ⟨hB B hb, projection_of_normalized hε hε' (hB B hb) hex hval⟩⟩

end ShellRigidity
