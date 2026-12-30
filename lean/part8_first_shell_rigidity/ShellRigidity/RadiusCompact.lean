-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Claims

@[expose] public section
noncomputable section

namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

private def tripleRadii (p : ℝ × ℝ × ℝ) : Set ℝ :=
  {1, 2, 3, 4, p.1, p.2.1, p.2.2}

private def rectangleTriple (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (2 - Real.sqrt p.1, 2 + Real.sqrt p.1, 2 + Real.sqrt p.2)

private def radiusTriples : Set (ℝ × ℝ × ℝ) :=
  {(3 / 2, 5 / 2, 7 / 2)} ∪
    ((fun b : ℝ => (b, b, b)) '' Set.Icc (1 : ℝ) 4 ∪
      rectangleTriple '' {p : ℝ × ℝ | rectangle p.1 p.2})

private theorem isCompact_radiusTriples : IsCompact radiusTriples := by
  have hrect : IsCompact {p : ℝ × ℝ | rectangle p.1 p.2} := by
    have heq : {p : ℝ × ℝ | rectangle p.1 p.2} =
        (Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (1 : ℝ) (9 / 4)) ∪
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (7 / 2 : ℝ) 4) := by
      ext p
      simp only [Set.mem_setOf_eq, rectangle, Set.mem_union, Set.mem_prod,
        Set.mem_Icc, and_assoc]
    rw [heq]
    exact (isCompact_Icc.prod isCompact_Icc).union
      (isCompact_Icc.prod isCompact_Icc)
  have hdiag : Continuous (fun b : ℝ => (b, b, b)) := by
    fun_prop
  have htriple : Continuous rectangleTriple := by
    unfold rectangleTriple
    fun_prop
  unfold radiusTriples
  exact isCompact_singleton.union
    ((isCompact_Icc.image hdiag).union (hrect.image htriple))

private theorem prescribed_iff_radiusTriple (A : Set ℝ) :
    prescribed A ↔ ∃ p ∈ radiusTriples, A = tripleRadii p := by
  have hfixed : tripleRadii (3 / 2, 5 / 2, 7 / 2) =
      {1, 3 / 2, 2, 5 / 2, 3, 7 / 2, 4} := by
    ext x
    simp only [tripleRadii, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hdiag (b : ℝ) : tripleRadii (b, b, b) = {1, 2, 3, 4, b} := by
    ext x
    simp [tripleRadii]
  unfold prescribed radiusTriples
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_image, Set.mem_setOf_eq]
  constructor
  · rintro (hA | ⟨b, hb, hA⟩ | ⟨a, d, had, hA⟩)
    · exact ⟨(3 / 2, 5 / 2, 7 / 2), Or.inl rfl, hA.trans hfixed.symm⟩
    · exact ⟨(b, b, b), Or.inr (Or.inl ⟨b, hb, rfl⟩), hA.trans (hdiag b).symm⟩
    · exact ⟨rectangleTriple (a, d), Or.inr (Or.inr ⟨(a, d), had, rfl⟩), hA⟩
  · rintro ⟨p, hp, hA⟩
    rcases hp with rfl | ⟨b, hb, rfl⟩ | ⟨⟨a, d⟩, had, rfl⟩
    · exact Or.inl (hA.trans hfixed)
    · exact Or.inr (Or.inl ⟨b, hb, hA.trans (hdiag b)⟩)
    · exact Or.inr (Or.inr ⟨a, d, had, hA⟩)

private theorem mem_tripleRadii (p : ℝ × ℝ × ℝ) (x : ℝ) :
    x ∈ tripleRadii p ↔
      x ∈ ({1, 2, 3, 4} : Set ℝ) ∨ x = p.1 ∨ x = p.2.1 ∨ x = p.2.2 := by
  simp only [tripleRadii, Set.mem_insert_iff, Set.mem_singleton_iff, or_assoc]

private theorem tripleRadii_dist (p q : ℝ × ℝ × ℝ) (x : ℝ)
    (hx : x ∈ tripleRadii p) :
    ∃ y ∈ tripleRadii q, dist x y ≤ dist p q := by
  have hd : max (dist p.1 q.1)
      (max (dist p.2.1 q.2.1) (dist p.2.2 q.2.2)) ≤ dist p q := le_rfl
  rw [max_le_iff, max_le_iff] at hd
  simp only [mem_tripleRadii] at hx ⊢
  rcases hx with hx | rfl | rfl | rfl
  · refine ⟨x, Or.inl hx, ?_⟩
    rw [dist_self]
    exact dist_nonneg
  · exact ⟨q.1, Or.inr (Or.inl rfl), hd.1⟩
  · exact ⟨q.2.1, Or.inr (Or.inr (Or.inl rfl)), hd.2.1⟩
  · exact ⟨q.2.2, Or.inr (Or.inr (Or.inr rfl)), hd.2.2⟩

theorem parameter_compact (A : ℕ → Set ℝ) (h : ∀ n, prescribed (A n)) :
    ∃ (B : Set ℝ) (φ : ℕ → ℕ) (r : ℕ → ℝ),
      prescribed B ∧ StrictMono φ ∧ Tendsto r atTop (𝓝 0) ∧
      (∀ n, 0 ≤ r n) ∧ ∀ n x, x ∈ A (φ n) → ∃ y ∈ B, dist x y ≤ r n := by
  choose p hp hA using fun n : ℕ => (prescribed_iff_radiusTriple (A n)).mp (h n)
  obtain ⟨q, hq, φ, hφ, hlim⟩ := isCompact_radiusTriples.tendsto_subseq hp
  refine ⟨tripleRadii q, φ, fun n => dist (p (φ n)) q,
    (prescribed_iff_radiusTriple _).mpr ⟨q, hq, rfl⟩, hφ,
    tendsto_iff_dist_tendsto_zero.mp hlim, fun _ => dist_nonneg, ?_⟩
  intro n x hx
  rw [hA (φ n)] at hx
  exact tripleRadii_dist (p (φ n)) q x hx

end ShellRigidity
