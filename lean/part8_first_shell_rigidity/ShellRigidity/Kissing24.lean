-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Occurrence

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem kissing24 (hk : D4GaussianOptimality.DLMK_Kissing24) :
    FirstShell.DLMK_Kissing4 := by
  refine ⟨?_, hk⟩
  intro S hunit hsep
  apply le_of_not_gt
  intro hcard
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have hne : u ≠ -u := by
    intro heq
    have htwo : (2 : ℝ) • u = 0 := by
      rw [two_smul]
      exact (congrArg (u + ·) heq).trans (add_neg_cancel u)
    have hu0 : u = 0 := (smul_eq_zero.mp htwo).resolve_left (by norm_num)
    have hnorm := hunit u hu
    rw [hu0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hu' : u ∈ S.erase (-u) := Finset.mem_erase.mpr ⟨hne, hu⟩
  have h24 : 24 ≤ (S.erase (-u)).card := by
    by_cases h : -u ∈ S
    · rw [Finset.card_erase_of_mem h]
      omega
    · rw [Finset.erase_eq_of_notMem h]
      exact hcard.le
  have h23 : 23 ≤ ((S.erase (-u)).erase u).card := by
    rw [Finset.card_erase_of_mem hu']
    omega
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq h23
  have huT : u ∉ T := by
    intro h
    exact (Finset.mem_erase.mp (hT h)).1 rfl
  let U : Finset FirstShell.E4 := insert u T
  have hU : U ⊆ S.erase (-u) := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hvT
    · exact hu'
    · exact (Finset.mem_erase.mp (hT hvT)).2
  have hUS : U ⊆ S := fun _ hv => (Finset.mem_erase.mp (hU hv)).2
  have hUc : U.card = 24 := by
    rw [show U = insert u T from rfl, Finset.card_insert_of_notMem huT, hTc]
  obtain ⟨O, hO⟩ := hk U hUc
    (fun v hv => hunit v (hUS hv))
    (fun v hv w hw => hsep v (hUS hv) w (hUS hw))
  have huU : u ∈ (U : Set FirstShell.E4) := Finset.mem_insert_self u T
  have hneg : -u ∈ U := by
    change -u ∈ (U : Set FirstShell.E4)
    rw [hO] at huU ⊢
    obtain ⟨r, hr, hru⟩ := huU
    have hrneg : -r ∈ D4GaussianOptimality.D4Roots := by
      obtain ⟨⟨z, hz, heven⟩, hnorm⟩ := hr
      refine ⟨⟨fun i => -z i, fun i => ?_, ?_⟩, ?_⟩
      · simp [hz i]
      · simpa only [Finset.sum_neg_distrib] using heven.neg
      · rw [norm_neg, hnorm]
    refine ⟨-r, hrneg, ?_⟩
    change O ((1 / Real.sqrt 2 : ℝ) • r) = u at hru
    change O ((1 / Real.sqrt 2 : ℝ) • (-r)) = -u
    rw [smul_neg, map_neg, hru]
  exact (Finset.mem_erase.mp (hU hneg)).1 rfl

end ShellRigidity
