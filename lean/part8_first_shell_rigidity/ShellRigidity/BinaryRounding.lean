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

set_option maxHeartbeats 800000 in
theorem color_average {ι : Type} [Fintype ι] (x : ι → ℝ) (c : ι → Fin 4)
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hc : ∀ (a : Fin 4) (t : ℝ), 0 < t → t < 1 / 2 →
      (Finset.univ.filter fun i => 1 - t < x i ∨ (c i = a ∧ t ≤ x i)).card ≤ 24) :
    (∑ i, x i ^ 2) ≤ 24 ∧
      (24 ≤ ∑ i, x i ^ 2 → ∀ a : Fin 4,
        24 ≤ (Finset.univ.filter fun i => x i = 1 ∨ (c i = a ∧ 0 < x i)).card) := by
  -- Join consecutive intervals, retaining the equality condition on the first one.
  have hpartition (f : ℝ → ℝ) (P : Prop) (hf : f 0 = 0) (s : Finset ℝ)
      (hstep : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 / 2 →
        (∀ y ∈ s, y ≤ u ∨ v ≤ y) →
        f u ≤ f v ∧ (u = 0 → f v ≤ f u → P)) :
      0 ≤ f (1 / 2) ∧ (f (1 / 2) ≤ 0 → P) := by
    revert hstep
    induction s using Finset.induction_on with
    | empty =>
      intro hstep
      obtain ⟨hm, he⟩ :=
        hstep 0 (1 / 2) le_rfl (by norm_num) le_rfl (by simp)
      rw [hf] at hm he
      exact ⟨hm, he rfl⟩
    | @insert z s _hz ih =>
      intro hstep
      apply ih
      intro u v hu huv hv hs
      have hsub (l r : ℝ) (hul : u ≤ l) (hrv : r ≤ v)
          (hz : z ≤ l ∨ r ≤ z) :
          ∀ y ∈ insert z s, y ≤ l ∨ r ≤ y := by
        intro y hy
        rcases Finset.mem_insert.mp hy with he | hy
        · rw [he]
          exact hz
        · rcases hs y hy with h | h
          · exact Or.inl (h.trans hul)
          · exact Or.inr (hrv.trans h)
      by_cases hz : z ≤ u ∨ v ≤ z
      · exact hstep u v hu huv hv (hsub u v le_rfl le_rfl hz)
      have huz : u < z := lt_of_not_ge (fun h => hz (Or.inl h))
      have hzv : z < v := lt_of_not_ge (fun h => hz (Or.inr h))
      obtain ⟨hl, he⟩ := hstep u z hu huz (hzv.le.trans hv)
        (hsub u z le_rfl hzv.le (Or.inr le_rfl))
      have hr := (hstep z v (hu.trans huz.le) hzv hv
        (hsub z v huz.le le_rfl (Or.inl le_rfl))).1
      exact ⟨hl.trans hr, fun hu0 h => he hu0 (hr.trans h)⟩

  -- Cumulative inclusion weights for the density 8t on (0, 1/2).
  let W (a : Fin 4) (t : ℝ) (i : ι) : ℝ :=
    if c i = a then 4 * (min t (x i)) ^ 2
    else 4 * (t ^ 2 - (min t (1 - x i)) ^ 2)
  let D (a : Fin 4) (t : ℝ) : ℝ :=
    24 * (4 * t ^ 2) - ∑ i, W a t i
  let cuts : Finset ℝ :=
    Finset.univ.image x ∪ Finset.univ.image (fun i => 1 - x i)

  have hD (a : Fin 4) :
      0 ≤ D a (1 / 2) ∧
        (D a (1 / 2) ≤ 0 →
          24 ≤ (Finset.univ.filter fun i => x i = 1 ∨ (c i = a ∧ 0 < x i)).card) := by
    have hz : D a 0 = 0 := by
      have hw (i : ι) : W a 0 i = 0 := by
        simp [W, min_eq_left (hx i).1, min_eq_left (sub_nonneg.mpr (hx i).2)]
      simp [D, hw]
    refine hpartition (D a) _ hz cuts ?_
    intro u v hu huv hv hcut
    obtain ⟨t, hut, htv⟩ := exists_between huv
    have ht : 0 < t := hu.trans_lt hut
    have ht' : t < 1 / 2 := htv.trans_le hv
    have hxcut (i : ι) : x i ≤ u ∨ v ≤ x i :=
      hcut (x i) (Finset.mem_union.mpr (Or.inl
        (Finset.mem_image_of_mem x (Finset.mem_univ i))))
    have hycut (i : ι) : 1 - x i ≤ u ∨ v ≤ 1 - x i :=
      hcut (1 - x i) (Finset.mem_union.mpr (Or.inr
        (Finset.mem_image_of_mem (fun j => 1 - x j) (Finset.mem_univ i))))
    let S : Finset ι :=
      Finset.univ.filter fun i => 1 - t < x i ∨ (c i = a ∧ t ≤ x i)
    let d : ℝ := 4 * (v ^ 2 - u ^ 2)
    have hd : 0 < d := by
      have hp := mul_pos (sub_pos.mpr huv)
        (add_pos_of_pos_of_nonneg (hu.trans_lt huv) hu)
      dsimp only [d]
      nlinarith only [hp]

    -- Every selected index contributes exactly the weight of this interval.
    have hpoint (i : ι) :
        W a v i - W a u i =
          if 1 - t < x i ∨ (c i = a ∧ t ≤ x i) then d else 0 := by
      by_cases ha : c i = a
      · rcases hxcut i with h | h
        · have hn : ¬(1 - t < x i ∨ (c i = a ∧ t ≤ x i)) := by
            rintro (hp | ⟨_, hp⟩) <;> linarith only [hp, h, hut, ht']
          simp only [W, if_pos ha, if_neg hn, min_eq_right h,
            min_eq_right (h.trans huv.le), sub_self]
        · have hs : 1 - t < x i ∨ (c i = a ∧ t ≤ x i) :=
            Or.inr ⟨ha, htv.le.trans h⟩
          simp only [W, if_pos ha, if_pos hs, min_eq_left h,
            min_eq_left (huv.le.trans h), d]
          ring
      · rcases hycut i with h | h
        · have hs : 1 - t < x i ∨ (c i = a ∧ t ≤ x i) :=
            Or.inl (by linarith only [h, hut])
          simp only [W, if_neg ha, if_pos hs, min_eq_right h,
            min_eq_right (h.trans huv.le), d]
          ring
        · have hn : ¬(1 - t < x i ∨ (c i = a ∧ t ≤ x i)) := by
            rintro (hp | ⟨he, _⟩)
            · linarith only [hp, h, htv]
            · exact ha he
          simp only [W, if_neg ha, if_neg hn, min_eq_left h,
            min_eq_left (huv.le.trans h), sub_self, mul_zero]
    have hinc :
        (∑ i, W a v i) - (∑ i, W a u i) = (S.card : ℝ) * d := by
      calc
        _ = ∑ _i ∈ S, d := by
          rw [← Finset.sum_sub_distrib]
          dsimp only [S]
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun i _ => hpoint i
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hdiff : D a v - D a u = (24 - (S.card : ℝ)) * d := by
      calc
        D a v - D a u =
            24 * d - ((∑ i, W a v i) - (∑ i, W a u i)) := by
              dsimp only [D, d]
              ring
        _ = _ := by
          rw [hinc]
          ring
    constructor
    · have hs : S.card ≤ 24 := hc a t ht ht'
      have hsr : (S.card : ℝ) ≤ 24 := by exact_mod_cast hs
      apply sub_nonneg.mp
      rw [hdiff]
      exact mul_nonneg (sub_nonneg.mpr hsr) hd.le
    · intro hu0 he
      have hcard : 24 ≤ S.card := by
        have hle : (24 - (S.card : ℝ)) * d ≤ 0 := by
          rw [← hdiff]
          exact sub_nonpos.mpr he
        rw [sub_mul] at hle
        have hr : (24 : ℝ) ≤ (S.card : ℝ) :=
          le_of_mul_le_mul_right (sub_nonpos.mp hle) hd
        exact_mod_cast hr
      refine hcard.trans (Finset.card_le_card ?_)
      intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      rcases (Finset.mem_filter.mp hi).2 with hh | ⟨ha, hi'⟩
      · left
        apply le_antisymm (hx i).2
        rcases hycut i with h | h
        · linarith only [h, hu0]
        · linarith only [h, hh, htv]
      · exact Or.inr ⟨ha, ht.trans_le hi'⟩

  -- One color has the matching weight and the other three have the same weight.
  have hcolors (b : Fin 4) (p q : ℝ) :
      (∑ a : Fin 4, if b = a then p else q) = p + 3 * q := by
    calc
      _ = ∑ a : Fin 4, ((if b = a then p - q else 0) + q) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases h : b = a <;> simp [h]
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq,
          if_pos (Finset.mem_univ b), Fin.sum_univ_four]
        ring
  have hweight (i : ι) : 4 * x i ^ 2 ≤ ∑ a, W a (1 / 2) i := by
    dsimp only [W]
    rw [hcolors]
    rcases le_total (x i) (1 / 2) with h | h
    · have h' : (1 : ℝ) / 2 ≤ 1 - x i := by linarith only [h]
      rw [min_eq_right h, min_eq_left h']
      simp
    · have h' : 1 - x i ≤ 1 / 2 := by linarith only [h]
      rw [min_eq_left h, min_eq_right h']
      nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hx i).2)]

  have htotal : (∑ a, D a (1 / 2)) ≤ 96 - 4 * (∑ i, x i ^ 2) := by
    have hconst :
        (∑ _a : Fin 4, (24 : ℝ) * (4 * (1 / 2 : ℝ) ^ 2)) = 96 := by
      rw [Fin.sum_univ_four]
      norm_num
    dsimp only [D]
    rw [Finset.sum_sub_distrib, hconst, Finset.sum_comm, Finset.mul_sum]
    exact sub_le_sub le_rfl (Finset.sum_le_sum fun i _ => hweight i)
  have hnonneg : 0 ≤ ∑ a, D a (1 / 2) :=
    Finset.sum_nonneg fun a _ => (hD a).1
  constructor
  · linarith only [htotal, hnonneg]
  · intro he a
    apply (hD a).2
    have hsingle : D a (1 / 2) ≤ ∑ b, D b (1 / 2) :=
      Finset.single_le_sum (f := fun b => D b (1 / 2))
        (fun b _ => (hD b).1) (Finset.mem_univ a)
    linarith only [hsingle, htotal, he]

end ShellRigidity
