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
  {ι : Type} [Fintype ι] {x : H → ℝ} {l : ι → H}

private def labelFiber (l : ι → H) (a : H) : Finset ι :=
  Finset.univ.filter (fun i => l i = a)

private theorem sum_by_label (h : MeanData x) :
    (∑ i, x (l i) ^ 2) = ((labelFiber l 0).card : ℝ) +
      ∑ a ∈ Finset.univ.filter (fun a : H => a ≠ 0),
        ((labelFiber l a).card : ℝ) * x a ^ 2 := by
  have herase : Finset.univ.erase (0 : H) =
      Finset.univ.filter (fun a : H => a ≠ 0) := by
    ext a
    simp
  calc
    (∑ i, x (l i) ^ 2) =
        ∑ a : H, ∑ i ∈ labelFiber l a, x (l i) ^ 2 := by
      unfold labelFiber
      exact (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
    _ = ∑ a : H, ((labelFiber l a).card : ℝ) * x a ^ 2 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      calc
        _ = ∑ _i ∈ labelFiber l a, x a ^ 2 := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi' : l i = a := (Finset.mem_filter.mp hi).2
          rw [hi']
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = _ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : H)),
        herase, h.unit, one_pow, mul_one]

private theorem positive_pair_subgroup (h : MeanData x) {a : H} (ha : 0 < x a) :
    ∃ K : AddSubgroup H, (∀ b ∈ K, 0 < x b) ∧
      ∀ b : H, b ∈ K ↔ b = 0 ∨ b = a := by
  let K : AddSubgroup H :=
    { carrier := {b | b = 0 ∨ b = a}
      zero_mem' := Or.inl rfl
      add_mem' := by
        intro b c hb hc
        change b = 0 ∨ b = a at hb
        change c = 0 ∨ c = a at hc
        change b + c = 0 ∨ b + c = a
        rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
          simp [h.twice]
      neg_mem' := by
        intro b hb
        have hneg : -b = b :=
          add_left_cancel ((add_neg_cancel b).trans (h.twice b).symm)
        rw [hneg]
        exact hb }
  refine ⟨K, ?_, fun _ => Iff.rfl⟩
  intro b hb
  change b = 0 ∨ b = a at hb
  rcases hb with rfl | rfl
  · rw [h.unit]
    exact zero_lt_one
  · exact ha

private theorem mass_le_of_subgroup_bound (h : MeanData x) (hp : pairFree x)
    {N : ℕ}
    (hN : ∀ K : AddSubgroup H, (∀ a ∈ K, 0 < x a) →
      (Finset.univ.filter (fun i => l i ∈ K)).card ≤ N) :
    (∑ i, x (l i) ^ 2) ≤ (N : ℝ) := by
  let n (a : H) := (labelFiber l a).card
  have hzero : n 0 ≤ N := by
    have hbot : ∀ a ∈ (⊥ : AddSubgroup H), 0 < x a := by
      intro a ha
      rw [AddSubgroup.mem_bot.mp ha, h.unit]
      exact zero_lt_one
    simpa only [n, labelFiber, AddSubgroup.mem_bot] using hN ⊥ hbot
  have hpair (a : H) (ha : a ≠ 0) (ha' : 0 < x a) :
      n 0 + n a ≤ N := by
    obtain ⟨K, hK, hmem⟩ := positive_pair_subgroup h ha'
    have hd : Disjoint (labelFiber l 0) (labelFiber l a) := by
      refine Finset.disjoint_left.mpr ?_
      intro i hi hj
      have hi' : l i = 0 := (Finset.mem_filter.mp hi).2
      have hj' : l i = a := (Finset.mem_filter.mp hj).2
      exact ha (hj'.symm.trans hi')
    have heq : labelFiber l 0 ∪ labelFiber l a =
        Finset.univ.filter (fun i => l i ∈ K) := by
      ext i
      simp only [labelFiber, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, hmem]
    unfold n
    rw [← Finset.card_union_of_disjoint hd, heq]
    exact hN K hK
  have hdiff : 0 ≤ (N : ℝ) - n 0 :=
    sub_nonneg.mpr (by exact_mod_cast hzero)
  rw [sum_by_label h]
  calc
    _ ≤ (n 0 : ℝ) + ((N : ℝ) - n 0) * independentMass x := by
      unfold independentMass
      rw [Finset.mul_sum]
      refine add_le_add le_rfl (Finset.sum_le_sum ?_)
      intro a ha
      by_cases hx : 0 < x a
      · have hn : (n 0 : ℝ) + n a ≤ (N : ℝ) := by
          exact_mod_cast hpair a (Finset.mem_filter.mp ha).2 hx
        have hna : (n a : ℝ) ≤ (N : ℝ) - n 0 := by
          linarith only [hn]
        exact mul_le_mul_of_nonneg_right hna (sq_nonneg _)
      · have hz : x a = 0 := le_antisymm (le_of_not_gt hx) (h.range a).1
        simp [hz]
    _ ≤ (n 0 : ℝ) + ((N : ℝ) - n 0) * 1 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (h.bessel hp) hdiff)
    _ = (N : ℝ) := by ring

theorem triangle_free (h : MeanData x) (hc : goodCount x l) (hp : pairFree x) :
    binaryConclusion x l := by
  have h24 (K : AddSubgroup H) (hK : ∀ a ∈ K, 0 < x a) :
      (Finset.univ.filter (fun i => l i ∈ K)).card ≤ 24 := by
    apply hc
    intro i hi j hj
    exact hK _ (K.add_mem (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
  constructor
  · simpa using mass_le_of_subgroup_bound h hp (N := 24) h24
  · intro hmass
    by_contra hnone
    have h23 (K : AddSubgroup H) (hK : ∀ a ∈ K, 0 < x a) :
        (Finset.univ.filter (fun i => l i ∈ K)).card ≤ 23 := by
      have hne : (Finset.univ.filter (fun i => l i ∈ K)).card ≠ 24 :=
        fun heq => hnone ⟨K, hK, heq⟩
      exact Nat.le_of_lt_succ (lt_of_le_of_ne (h24 K hK) hne)
    have hle : (∑ i, x (l i) ^ 2) ≤ 23 := by
      simpa using mass_le_of_subgroup_bound h hp (N := 23) h23
    linarith only [hmass, hle]

end ShellRigidity

end

end
