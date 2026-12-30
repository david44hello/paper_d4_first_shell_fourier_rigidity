-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Levels
public import ShellRigidity.WeightMass
public import ShellRigidity.WindowLoss
public import ShellRigidity.EnergyMarkov

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem energy_choose {B : 𝓢(E4, ℂ)} (hf : NearFailure B) (r : ℕ)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ ω : Sample, ω.1 ∈ base ∧ mono ω.2 ∧ ω ∈ good B r δ ∧
      averagedEnergy ω.2 ≤ ENNReal.ofReal (24 + δ) * weightMass := by
  let n : ℕ := (2 * r + 1) ^ 4
  let q : ℝ := 24 / (24 + δ)
  have hn : 0 < (n : ℝ) := by
    unfold n
    positivity
  have hq0 : 0 ≤ q := by
    unfold q
    positivity
  have hq : q < 1 := by
    unfold q
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 24 + δ)]
    linarith
  obtain ⟨J, hj, hl, hp, hsmall⟩ :=
    hf (((1 - q) / (n : ℝ)) * δ) (mul_pos (div_pos (sub_pos.mpr hq) hn) hd)
  haveI : IsProbabilityMeasure J := by
    obtain ⟨_, _, _, hjoint, _⟩ := hj
    exact hjoint.1
  let L : ℝ := ∫ a, loss B a ∂cubeSites J
  have hL : 0 ≤ L := integral_nonneg_of_ae hp
  have hreal : (n : ℝ) * (L / δ) + q < 1 := by
    apply lt_sub_iff_add_lt.mp
    rw [mul_comm, ← lt_div_iff₀ hn, div_lt_iff₀ hd]
    exact hsmall
  have hbound :
      (n : ℝ≥0∞) * (ENNReal.ofReal L / ENNReal.ofReal δ) +
        ENNReal.ofReal q < 1 := by
    have h := (ENNReal.ofReal_lt_ofReal_iff
      (show (0 : ℝ) < 1 by norm_num)).mpr hreal
    rw [ENNReal.ofReal_add (mul_nonneg hn.le (div_nonneg hL hd.le)) hq0,
      ENNReal.ofReal_mul hn.le, ENNReal.ofReal_natCast,
      ENNReal.ofReal_div_of_pos hd, ENNReal.ofReal_one] at h
    exact h
  let E : Set Sample :=
    {ω | ENNReal.ofReal (24 + δ) * weightMass < averagedEnergy ω.2}
  let U : Set Sample := (good B r δ)ᶜ ∪ E
  have hU : J U < 1 := by
    calc
      J U ≤ J (good B r δ)ᶜ + J E := measure_union_le _ _
      _ ≤ (n : ℝ≥0∞) * (ENNReal.ofReal L / ENNReal.ofReal δ) +
          ENNReal.ofReal q :=
        add_le_add (window_bad hd hj hl hp r) (energy_markov hj hd)
      _ < 1 := hbound
  let A : Set Sample := {ω | ¬ (ω.1 ∈ base ∧ mono ω.2)}
  have hA : J A = 0 := ae_iff.mp (base_ae hj)
  by_contra hnone
  have hcover : (Set.univ : Set Sample) ⊆ A ∪ U := by
    intro ω _
    by_cases hω : ω.1 ∈ base ∧ mono ω.2
    · refine Or.inr ?_
      by_cases hg : ω ∈ good B r δ
      · refine Or.inr ?_
        change ENNReal.ofReal (24+δ) * weightMass < averagedEnergy ω.2
        apply lt_of_not_ge
        exact fun he => hnone ⟨ω, hω.1, hω.2, hg, he⟩
      · exact Or.inl hg
    · exact Or.inl hω
  have hle : J Set.univ ≤ J A + J U :=
    (measure_mono hcover).trans (measure_union_le _ _)
  rw [measure_univ, hA, zero_add] at hle
  exact hU.not_ge hle

end ShellRigidity

end

end
