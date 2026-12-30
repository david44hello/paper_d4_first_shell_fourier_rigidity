-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Binary

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

variable {H : Type} [AddCommGroup H] [Fintype H]
variable {ι : Type} [Fintype ι] {x : H → ℝ} {l : ι → H}

theorem good_of_gap (hk : DLMK_Kissing4) (h : MeanData x)
    {Γ : AddSubgroup E4} (V : Finset E4) (hv : ∀ v ∈ V, ‖v‖ = 1)
    (hΓ : ∀ v ∈ V, v ∈ Γ) (L : Γ →+ H)
    (hg : ∀ u : Γ, (u : E4) ≠ 0 → ‖(u : E4)‖ < 1 → x (L u) = 0) :
    goodCount x (fun v : ↥V => L ⟨v.1, hΓ _ v.2⟩) := by
  intro S hS
  let e : ↥V ↪ E4 := ⟨Subtype.val, Subtype.val_injective⟩
  suffices hcard : (S.map e).card ≤ 24 by
    simpa only [Finset.card_map] using hcard
  apply hk.1
  · intro u hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu
    exact hv i.1 i.2
  · intro u hu v hv' huv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hv'
    apply le_of_not_gt
    intro hlt
    let a : Γ := ⟨i.1, hΓ _ i.2⟩
    let b : Γ := ⟨j.1, hΓ _ j.2⟩
    have hne : i.1 - j.1 ≠ 0 := sub_ne_zero.mpr huv
    have hz := hg (a - b) hne hlt
    have hsub : L a - L b = L a + L b := by
      rw [sub_eq_iff_eq_add, add_assoc, h.twice, add_zero]
    rw [map_sub, hsub] at hz
    exact (ne_of_gt (hS i hi j hj)) hz

end ShellRigidity
