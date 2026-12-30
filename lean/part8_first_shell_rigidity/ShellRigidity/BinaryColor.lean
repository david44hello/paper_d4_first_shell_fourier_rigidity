-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import FirstShell.Defs

@[expose] public section
noncomputable section

namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem binary_color {H : Type} [AddCommGroup H] [Fintype H]
    (hH : Fintype.card H ≤ 16) (h2 : ∀ a : H, a + a = 0)
    {a b : H} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    ∃ color : H → Fin 4, ∀ i j, color i = color j ↔
      i + j = 0 ∨ i + j = a ∨ i + j = b ∨ i + j = a + b := by
  have hneg (x : H) : -x = x :=
    add_left_cancel ((add_neg_cancel x).trans (h2 x).symm)
  have hab0 : a + b ≠ 0 := by
    intro h
    exact hab (add_right_cancel (h.trans (h2 b).symm))
  let S : Finset H := {0, a, b, a + b}
  have hS (x : H) :
      x ∈ S ↔ x = 0 ∨ x = a ∨ x = b ∨ x = a + b := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton]
  have hcardS : S.card = 4 := by
    have h0 : (0 : H) ∉ ({a, b, a + b} : Finset H) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨ha.symm, hb.symm, hab0.symm⟩
    have ha' : a ∉ ({b, a + b} : Finset H) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨hab, fun h => hb ?_⟩
      exact add_left_cancel (h.symm.trans (add_zero a).symm)
    have hb' : b ∉ ({a + b} : Finset H) := by
      intro h
      have he : b = a + b := Finset.mem_singleton.mp h
      exact ha (add_right_cancel (he.symm.trans (zero_add b).symm))
    unfold S
    rw [Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem ha',
      Finset.card_insert_of_notMem hb', Finset.card_singleton]
  have hA (x : H) (hx : x ∈ S) : a + x ∈ S := by
    rcases (hS x).mp hx with rfl | rfl | rfl | rfl <;>
      simp [hS, ← add_assoc, h2]
  have hB (x : H) (hx : x ∈ S) : b + x ∈ S := by
    rcases (hS x).mp hx with rfl | rfl | rfl | rfl
    · simp [hS]
    · rw [add_comm b]
      simp [hS]
    · simp [hS, h2]
    · rw [add_left_comm b a, h2, add_zero]
      simp [hS]
  let K : AddSubgroup H :=
    { carrier := {x | x ∈ S}
      zero_mem' := (hS 0).mpr (Or.inl rfl)
      add_mem' := by
        intro x y hx hy
        change x ∈ S at hx
        change y ∈ S at hy
        change x + y ∈ S
        rcases (hS x).mp hx with rfl | rfl | rfl | rfl
        · rw [zero_add]
          exact hy
        · exact hA y hy
        · exact hB y hy
        · rw [add_assoc]
          exact hA _ (hB y hy)
      neg_mem' := by
        intro x hx
        rw [hneg x]
        exact hx }
  have hK : Nat.card K = 4 := by
    change Nat.card ↥S = 4
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, hcardS]
  letI : Fintype (H ⧸ K) := Fintype.ofFinite _
  have hquot : Fintype.card (H ⧸ K) ≤ 4 := by
    have hmul : Nat.card (H ⧸ K) * Nat.card K = Nat.card H :=
      K.index_mul_card
    rw [hK] at hmul
    simp only [Nat.card_eq_fintype_card] at hmul
    omega
  obtain ⟨e⟩ : Nonempty ((H ⧸ K) ↪ Fin 4) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin]
      exact hquot)
  refine ⟨fun i => e (i : H ⧸ K), ?_⟩
  intro i j
  rw [e.injective.eq_iff, QuotientAddGroup.eq, hneg]
  exact hS (i + j)

end ShellRigidity
