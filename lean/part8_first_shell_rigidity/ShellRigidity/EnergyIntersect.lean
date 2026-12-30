-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Levels
public import ShellRigidity.WeightMass
public import ShellRigidity.EnergyChoose
public import ShellRigidity.EnergyCrop

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem energy_intersect (hb : BaseCompact) (hc : LevelsCompact) (hg : GoodClosed)
    {B : 𝓢(E4, ℂ)} (hf : NearFailure B) :
    ∃ ω : Sample, ω.1 ∈ base ∧ mono ω.2 ∧ temperate ω.2 ∧
      (∀ p, ω.1.mult p ≠ 0 → loss B (ω,p) ≤ 0) ∧
      averagedEnergy ω.2 ≤ 24 * weightMass := by
  obtain ⟨m, hm⟩ := energy_crop
  have hcompact : IsCompact (base ×ˢ level m) :=
    (show IsCompact base from hb).prod (hc m)
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hpos (n : ℕ) : 0 < δ n := by
    dsimp only [δ]
    positivity
  have hδ : Antitone δ := by
    intro i j hij
    dsimp only [δ]
    exact one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hδlim : Tendsto δ atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  let bound : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (24 + δ n) * weightMass
  have hbound : Antitone bound := by
    intro i j hij
    have h : 24 + δ j ≤ 24 + δ i := by
      linarith only [hδ hij]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal h) bot_le
  have hbound0 : bound 0 = 25 * weightMass := by
    have h : 24 + δ 0 = 25 := by norm_num [δ]
    dsimp only [bound]
    rw [h, ENNReal.ofReal_ofNat]
  let F : ℕ → Set Sample := fun n =>
    ((Set.univ ×ˢ level m) ∩ good B n (δ n)) ∩
      {ω : Sample | averagedEnergy ω.2 ≤ bound n}
  have hclosed (n : ℕ) : IsClosed (F n) := by
    have he : IsClosed {f : Field | averagedEnergy f ≤ bound n} := by
      apply isOpen_compl_iff.mp
      apply isOpen_iff_mem_nhds.mpr
      intro f hf'
      change ¬ averagedEnergy f ≤ bound n at hf'
      change ∀ᶠ g in 𝓝 f, ¬ averagedEnergy g ≤ bound n
      have hgt : ∀ᶠ g in 𝓝 f, bound n < averagedEnergy g :=
        energy_lsc f (bound n) (lt_of_not_ge hf')
      exact hgt.mono fun _ h => h.not_ge
    exact (hg B m n (δ n)).inter (he.preimage continuous_snd)
  have hnested : Antitone F := by
    intro i j hij ω hω
    have hw : ω ∈ good B j (δ j) := hω.1.2
    have he : averagedEnergy ω.2 ≤ bound j := hω.2
    refine ⟨⟨hω.1.1, ?_⟩, he.trans (hbound hij)⟩
    intro p hp hsite
    have hp' : ‖p‖ < (j : ℝ) :=
      hp.trans_le (by exact_mod_cast hij)
    exact (hw p hp' hsite).trans (hδ hij)
  have hnonempty (n : ℕ) :
      ∃ ω : Sample, ω ∈ base ×ˢ level m ∧ ω ∈ F n := by
    obtain ⟨ω, hx, hmono, hw, he⟩ := energy_choose hf n (hpos n)
    have he' : averagedEnergy ω.2 ≤ 25 * weightMass := by
      rw [← hbound0]
      exact he.trans (hbound (Nat.zero_le n))
    have hl := hm ω.2 hmono he'
    exact ⟨ω, ⟨hx, hl⟩, ⟨⟨Set.mem_univ _, hl⟩, hw⟩, he⟩
  choose u hu huF using hnonempty
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  obtain ⟨ω, hω, hlim⟩ := hcompact.ultrafilter_le_nhds (U.map u) (by
    rw [Ultrafilter.coe_map, Filter.map_le_iff_le_comap,
      Filter.comap_principal, Filter.le_principal_iff]
    exact Filter.univ_mem' hu)
  have ht : Tendsto u (U : Filter ℕ) (𝓝 ω) := hlim
  have hall (n : ℕ) : ω ∈ F n := by
    apply (hclosed n).mem_of_tendsto ht
    have hev : ∀ᶠ j in atTop, u j ∈ F n := by
      filter_upwards [eventually_ge_atTop n] with j hj
      exact hnested hj (huF j)
    exact hev.filter_mono hU
  have hl : ω.2 ∈ level m := hω.2
  have hmass : weightedMass ω.2 ≤ (m : ℝ≥0∞) := hl.2
  have htemp : temperate ω.2 :=
    (weightedMass_finite ω.2).mp
      (hmass.trans_lt (lt_top_iff_ne_top.mpr (ENNReal.natCast_ne_top m)))
  refine ⟨ω, hω.1, hl.1, htemp, ?_, energy_order (fun n => (hall n).2)⟩
  intro p hp
  obtain ⟨N, hN⟩ := exists_nat_gt ‖p‖
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hδlim ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hpn : ‖p‖ < (n : ℝ) :=
    hN.trans_le (by exact_mod_cast hn)
  have hw : ω ∈ good B n (δ n) := (hall n).1.2
  exact hw p hpn hp

end ShellRigidity
