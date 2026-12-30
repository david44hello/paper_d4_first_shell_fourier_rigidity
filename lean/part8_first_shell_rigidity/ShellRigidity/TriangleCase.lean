-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Binary
public import ShellRigidity.BinaryRounding
public import ShellRigidity.BinaryColor

@[expose] public section
noncomputable section

namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

variable {H : Type} [AddCommGroup H] [Fintype H]
  {ι : Type} [Fintype ι] {x : H → ℝ} {l : ι → H}

theorem triangle_case (h : MeanData x) (hc : goodCount x l) (hp : ¬pairFree x) :
    binaryConclusion x l := by
  obtain ⟨a, b, ha, hb, hab, hxa, hxb, hxab⟩ :
      ∃ a b : H, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
        0 < x a ∧ 0 < x b ∧ 0 < x (a + b) := by
    by_contra hn
    apply hp
    intro a b ha hb hab hxa hxb
    exact le_antisymm
      (le_of_not_gt fun hs => hn ⟨a, b, ha, hb, hab, hxa, hxb, hs⟩)
      (h.range (a + b)).1
  obtain ⟨color, hcolor⟩ := binary_color h.size h.twice ha hb hab
  have hneg (u : H) : -u = u :=
    add_left_cancel ((add_neg_cancel u).trans (h.twice u).symm)
  have hcoset (u v : H) :
      color (u + v) = color 0 ↔ color u = color v := by
    rw [hcolor (u + v) 0, add_zero, hcolor u v]
  -- The color class of zero is the subgroup {0, a, b, a + b}.
  let K : AddSubgroup H :=
    { carrier := {u | color u = color 0}
      zero_mem' := rfl
      add_mem' := by
        intro u v hu hv
        change color u = color 0 at hu
        change color v = color 0 at hv
        exact (hcoset u v).mpr (hu.trans hv.symm)
      neg_mem' := by
        intro u hu
        rw [hneg u]
        exact hu }
  have hK (u : H) (hu : u ∈ K) : 0 < x u := by
    have hu' := (hcolor u 0).mp hu
    rw [add_zero] at hu'
    rcases hu' with rfl | rfl | rfl | rfl
    · rw [h.unit]
      exact zero_lt_one
    · exact hxa
    · exact hxb
    · exact hxab
  have hsel (d : Fin 4) (t : ℝ) (_ht : 0 < t) (ht' : t < 1 / 2) :
      (Finset.univ.filter fun i =>
        1 - t < x (l i) ∨ (color (l i) = d ∧ t ≤ x (l i))).card ≤ 24 := by
    apply hc
    intro i hi j hj
    have hbig (hs : 1 < x (l i) + x (l j)) : 0 < x (l i + l j) := by
      apply lt_of_le_of_ne (h.range (l i + l j)).1
      intro hz
      exact (not_le_of_gt hs) (h.small (l i) (l j) hz.symm)
    rcases (Finset.mem_filter.mp hi).2 with hi₁ | ⟨hi₁, hi₂⟩ <;>
      rcases (Finset.mem_filter.mp hj).2 with hj₁ | ⟨hj₁, hj₂⟩
    · exact hbig (by linarith only [hi₁, hj₁, ht'])
    · exact hbig (by linarith only [hi₁, hj₂])
    · exact hbig (by linarith only [hi₂, hj₁])
    · exact hK _ ((hcoset (l i) (l j)).mpr (hi₁.trans hj₁.symm))
  obtain ⟨hbound, hlower⟩ :=
    color_average (fun i => x (l i)) (fun i => color (l i))
      (fun i => h.range (l i)) hsel
  refine ⟨hbound, ?_⟩
  intro hm
  -- Enlarge K by the subgroup of labels with saturated mean.
  let G : AddSubgroup H :=
    { carrier := {u | ∃ s k : H, x s = 1 ∧ k ∈ K ∧ s + k = u}
      zero_mem' := ⟨0, 0, h.unit, K.zero_mem, zero_add 0⟩
      add_mem' := by
        intro u v hu hv
        rcases hu with ⟨s, k, hs, hk, rfl⟩
        rcases hv with ⟨t, m, ht, hm', rfl⟩
        exact ⟨s + t, k + m, (h.sat s t hs).trans ht, K.add_mem hk hm',
          add_add_add_comm s t k m⟩
      neg_mem' := by
        intro u hu
        rw [hneg u]
        exact hu }
  have hG (u : H) (hu : u ∈ G) : 0 < x u := by
    rcases hu with ⟨s, k, hs, hk, rfl⟩
    rw [h.sat s k hs]
    exact hK k hk
  refine ⟨G, hG, le_antisymm ?_ ?_⟩
  · apply hc
    intro i hi j hj
    exact hG _ (G.add_mem (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
  · refine (hlower hm (color 0)).trans (Finset.card_le_card ?_)
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
    rcases (Finset.mem_filter.mp hi).2 with hs | ⟨hk, _⟩
    · exact ⟨l i, 0, hs, K.zero_mem, add_zero (l i)⟩
    · exact ⟨0, l i, h.unit, hk, zero_add (l i)⟩

end ShellRigidity
