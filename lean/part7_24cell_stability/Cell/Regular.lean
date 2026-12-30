-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Statements
public import Cell.Patch

@[expose] public section
namespace Cell

/-! # Recognition of a regular ball from local masses

The block Hadamard map carries the unit vectors of the dual lattice to the
shortest vectors of the checkerboard. The outer neighbor test counts
disjoint neighborhoods of the site and its twenty-four root translates.
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal Classical
noncomputable section

section Roots

open D4GaussianOptimality

private def blockHadamard (x : X) : X := Real.sqrt 2 • Q0Mat.toEuclideanLin x

private theorem blockHadamard_norm_sq (x : X) :
    ‖blockHadamard x‖ ^ 2 = 2 * ‖x‖ ^ 2 := by
  rw [blockHadamard, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    Real.sq_sqrt (by norm_num), Q0Mat_norm_sq_q]

private theorem blockHadamard_injective : Function.Injective blockHadamard := by
  intro x y h
  have hz : blockHadamard (x - y) = 0 := by
    rw [blockHadamard, map_sub, smul_sub]
    exact sub_eq_zero.mpr h
  have hs := blockHadamard_norm_sq (x - y)
  rw [hz, norm_zero] at hs
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))

private theorem blockHadamard_image : blockHadamard '' dual = L := by
  rw [L_eq_D4]
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    rcases hu with hu | hu
    · choose z hz using hu
      have he : u = intVec z := by ext i; exact hz i
      rw [he]
      exact (d4FromInlQ z).property
    · choose z hz using hu
      have he : u = halfVecQ z := by ext i; exact hz i
      rw [he]
      exact (d4FromInrQ z).property
  · intro hx
    obtain ⟨s, hs⟩ := d4EquivSumQ.surjective ⟨x, hx⟩
    rcases s with z | z
    · exact ⟨intVec z, Or.inl (fun i => ⟨z i, rfl⟩), congrArg Subtype.val hs⟩
    · exact ⟨halfVecQ z, Or.inr (fun i => ⟨z i, rfl⟩), congrArg Subtype.val hs⟩

/-- Every nonzero checkerboard vector has squared length at least two. -/
theorem two_le_norm_sq_of_mem_L {v : X} (hv : v ∈ L) (hne : v ≠ 0) :
    2 ≤ ‖v‖ ^ 2 := by
  rw [← blockHadamard_image] at hv
  obtain ⟨u, hu, rfl⟩ := hv
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp [blockHadamard] at hne
  rw [blockHadamard_norm_sq]
  nlinarith [one_le_norm_of_mem_dual hu hu0]

private theorem blockHadamard_image_U :
    blockHadamard '' U = {v | v ∈ L ∧ ‖v‖ ^ 2 = 2} := by
  rw [← blockHadamard_image]
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨u, hu.1, rfl⟩, by rw [blockHadamard_norm_sq, hu.2]; norm_num⟩
  · rintro ⟨⟨u, hu, rfl⟩, hv⟩
    rw [blockHadamard_norm_sq] at hv
    exact ⟨u, ⟨hu, by nlinarith [norm_nonneg u]⟩, rfl⟩

theorem finite_roots_L : {v | v ∈ L ∧ ‖v‖ ^ 2 = 2}.Finite := by
  rw [← blockHadamard_image_U]
  exact finite_U.image _

/-- The checkerboard has exactly twenty-four roots. -/
theorem ncard_roots_L : {v | v ∈ L ∧ ‖v‖ ^ 2 = 2}.ncard = 24 := by
  rw [← blockHadamard_image_U, ncard_image_of_injective _ blockHadamard_injective, ncard_U]

private theorem short_vectors_L :
    ∃ s : Finset X, s.card = 25 ∧ ∀ v ∈ s, v ∈ L ∧ ‖v‖ ^ 2 ≤ 2 := by
  have hf := finite_roots_L
  have hz : (0 : X) ∉ hf.toFinset := by simp
  refine ⟨insert 0 hf.toFinset, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hz, ← Set.ncard_eq_toFinset_card _ hf, ncard_roots_L]
  · intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · simp
    · obtain ⟨hL, he⟩ := hf.mem_toFinset.mp hv
      exact ⟨hL, he.le⟩

end Roots

/-! ## The two neighbor tests -/

variable {μ : Measure X} {δ e : ℝ} {O : Orientation} {p : X}

/-- Almost every point for a counting measure is a site, even with repetitions. -/
theorem Counting.ae_site (hμ : Counting μ) : ∀ᵐ x ∂μ, 0 < μ {x} := by
  obtain ⟨_, I, _, q, hq⟩ := hμ
  rw [hq, Measure.ae_sum_iff]
  intro i
  rw [ae_dirac_eq, eventually_pure, Measure.sum_apply _ (measurableSet_singleton _)]
  exact lt_of_lt_of_le (by simp) (le_tsum (fun j => Measure.dirac (q j) {q i}) i)

private theorem sq_le_add_five_mul {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b + δ)
    (hb : b ^ 2 ≤ 2) (hδ : 0 < δ) (hδ' : δ < 1/4) :
    a ^ 2 ≤ b ^ 2 + 5 * δ := by
  have hb' : b ≤ 2 := by nlinarith [sq_nonneg (b - 1)]
  have hd : δ ≤ 1 := by linarith
  refine (pow_le_pow_left₀ ha hab 2).trans ?_
  nlinarith only [mul_le_mul_of_nonneg_right hb' hδ.le, mul_le_mul_of_nonneg_right hd hδ.le]

/-- Below the first shell, a sufficiently close lattice point must be zero. -/
theorem norm_lt_of_infDist_lt_L {z : X} (hδ : 0 < δ) (hδ' : δ < 1/4)
    (hz : ‖z‖ ^ 2 < 2 - 5 * δ) (hd : infDist z L < δ) : ‖z‖ < δ := by
  obtain ⟨v, hv, he⟩ := isClosed_L.exists_infDist_eq_dist ⟨0, zero_mem_L⟩ z
  rw [he] at hd
  by_cases hv0 : v = 0
  · simpa [hv0] using hd
  have hle : ‖v‖ ≤ ‖z‖ + δ := by
    have ht := dist_triangle v z 0
    rw [dist_zero_right, dist_zero_right, dist_comm v z] at ht
    linarith
  have hs := sq_le_add_five_mul (norm_nonneg v) hle (by linarith) hδ hδ'
  linarith [two_le_norm_sq_of_mem_L hv hv0]

/-- Unit masses at the center and its twenty-four neighboring lattice positions
give the outer neighbor bound by disjointness. -/
theorem outer_neighbor_bound (hδ : 0 < δ) (hδ' : δ < 1/4) (he : 5 * δ ≤ e)
    (hmass : ∀ v ∈ L, ‖v‖ ≤ 2 → μ (closedBall (p + O v) δ) = 1) :
    25 ≤ μ {x | dist x p ^ 2 ≤ 2 + e} := by
  obtain ⟨s, hcard, hs⟩ := short_vectors_L
  let B := fun v : X => closedBall (p + O v) δ
  have hd : (s : Set X).PairwiseDisjoint B := by
    intro v hv w hw hne
    apply Set.disjoint_left.mpr
    intro x hx hy
    have ht := dist_triangle_left (p + O v) (p + O w) x
    rw [dist_add_left, O.isometry.dist_eq] at ht
    have hsep := pairwise_L (hs v hv).1 (hs w hw).1 hne
    linarith [mem_closedBall.mp hx, mem_closedBall.mp hy]
  have hm : ∀ v ∈ s, μ (B v) = 1 := by
    intro v hv
    exact hmass v (hs v hv).1 (by nlinarith [(hs v hv).2, sq_nonneg (‖v‖ - 1)])
  calc
    25 = ∑ v ∈ s, μ (B v) := by
      rw [Finset.sum_congr rfl hm]
      simp [hcard]
    _ = μ (⋃ v ∈ s, B v) := (measure_biUnion_finset hd (fun _ _ => measurableSet_closedBall)).symm
    _ ≤ μ {x | dist x p ^ 2 ≤ 2 + e} := by
      apply measure_mono
      intro x hx
      obtain ⟨v, hv, hx⟩ := mem_iUnion₂.mp hx
      have hle : dist x p ≤ ‖v‖ + δ := by
        have ht := dist_triangle x (p + O v) p
        rw [dist_eq_norm (p + O v) p, add_sub_cancel_left, O.norm_map] at ht
        linarith [mem_closedBall.mp hx]
      exact (sq_le_add_five_mul dist_nonneg hle (hs v hv).2 hδ hδ').trans
        (add_le_add (hs v hv).2 he)

/-- The two neighbor tests require control of differences from just one site
and unit masses near the lattice positions within distance two. -/
theorem regular_of_local_masses (hμ : Counting μ) (hδ : 0 < δ) (hδ' : δ < 1/4)
    (he : 5 * δ ≤ e)
    (hnear : ∀ x ∈ closedBall p 2, 0 < μ {x} → infDist (O.symm (x - p)) L < δ)
    (hmass : ∀ v ∈ L, ‖v‖ ≤ 2 → μ (closedBall (p + O v) δ) = 1) :
    Regular μ p e := by
  refine ⟨?_, outer_neighbor_bound hδ hδ' he hmass⟩
  have hcenter : μ (closedBall p δ) = 1 := by
    simpa using hmass 0 zero_mem_L (by simp)
  refine le_trans ?_ hcenter.le
  apply measure_mono_ae
  filter_upwards [hμ.ae_site] with x hx hxp
  change dist x p ^ 2 < 2 - e at hxp
  have hx2 : x ∈ closedBall p 2 := by
    rw [mem_closedBall]
    nlinarith [sq_nonneg (dist x p - 1)]
  have hz : ‖O.symm (x - p)‖ ^ 2 < 2 - 5 * δ := by
    rw [O.symm.norm_map, ← dist_eq_norm]
    linarith
  have hdist := norm_lt_of_infDist_lt_L hδ hδ' hz (hnear x hx2 hx)
  rw [O.symm.norm_map, ← dist_eq_norm] at hdist
  exact mem_closedBall.mpr hdist.le

/-- For each prescribed radius and tolerance, a sufficiently large and accurate patch
with recovered local masses gives a regular ball of that radius.
-/
theorem recognition_of_patchMass (h : PatchMass) : PatchRecognition := by
  intro e r he he' hr
  let δ := e / 50
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ < 1/4 := by unfold δ; linarith
  obtain ⟨m, hm, hmδ, hmass⟩ := h δ hδ hδ' r hr
  refine ⟨m, by linarith, ?_⟩
  rintro μ O hμ hg ⟨a, ha⟩
  refine ⟨a, ?_⟩
  intro p hp hpμ
  refine regular_of_local_masses hμ hδ hδ' (by unfold δ; linarith) ?_
    (hmass μ O a hμ hg ha p hp hpμ)
  intro x hx hxμ
  have hp' := mem_closedBall.mp hp
  have hxm : x ∈ closedBall a m := by
    rw [mem_closedBall]
    linarith [dist_triangle x p a, mem_closedBall.mp hx]
  exact (ha x hxm hxμ p (mem_closedBall.mpr (by linarith)) hpμ).trans hmδ

end
end Cell
