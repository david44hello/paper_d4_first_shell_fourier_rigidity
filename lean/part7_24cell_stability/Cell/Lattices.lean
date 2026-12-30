-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Basic

@[expose] public section

/-! # The checkerboard lattice, its dual and the regular 24-cell

The unit vectors of the dual lattice determine both the arithmetic of
the checkerboard and the facets of the dual Voronoi cell. The half-space
tests below hold for both weak and strict inequalities. In particular,
they distinguish contact of two translated cells from overlap of their
interiors.
-/

namespace Cell

open Set Metric
open scoped RealInnerProductSpace

@[simp] theorem zero_mem_L : (0 : X) ∈ L :=
  ⟨fun _ => ⟨0, by simp⟩, 0, by simp⟩

@[simp] theorem zero_mem_dual : (0 : X) ∈ dual :=
  Or.inl fun _ => ⟨0, by simp⟩

theorem L_subset_dual : L ⊆ dual := fun _ hx => Or.inl hx.1

theorem sub_mem_L {x y : X} (hx : x ∈ L) (hy : y ∈ L) : x - y ∈ L := by
  obtain ⟨hx, m, hm⟩ := hx
  obtain ⟨hy, n, hn⟩ := hy
  constructor
  · intro i
    obtain ⟨a, ha⟩ := hx i
    obtain ⟨b, hb⟩ := hy i
    exact ⟨a - b, by simp [ha, hb]⟩
  · refine ⟨m - n, ?_⟩
    simp only [PiLp.sub_apply, Finset.sum_sub_distrib, hm, hn, Int.cast_sub, mul_sub]

theorem add_mem_L {x y : X} (hx : x ∈ L) (hy : y ∈ L) : x + y ∈ L := by
  simpa using sub_mem_L hx (sub_mem_L zero_mem_L hy)

theorem sub_mem_dual {p q : X} (hp : p ∈ dual) (hq : q ∈ dual) : p - q ∈ dual := by
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · left
    intro i
    obtain ⟨a, ha⟩ := hp i
    obtain ⟨b, hb⟩ := hq i
    exact ⟨a - b, by simp [ha, hb]⟩
  · right
    intro i
    obtain ⟨a, ha⟩ := hp i
    obtain ⟨b, hb⟩ := hq i
    exact ⟨a - b - 1, by simp [ha, hb]; ring⟩
  · right
    intro i
    obtain ⟨a, ha⟩ := hp i
    obtain ⟨b, hb⟩ := hq i
    exact ⟨a - b, by simp [ha, hb]; ring⟩
  · left
    intro i
    obtain ⟨a, ha⟩ := hp i
    obtain ⟨b, hb⟩ := hq i
    exact ⟨a - b, by simp [ha, hb]⟩

theorem add_mem_dual {p q : X} (hp : p ∈ dual) (hq : q ∈ dual) : p + q ∈ dual := by
  simpa using sub_mem_dual hp (sub_mem_dual zero_mem_dual hq)

/-- The even coordinate sum ensures integrality also on the half-integer coset. -/
theorem inner_integral {x p : X} (hx : x ∈ L) (hp : p ∈ dual) :
    ∃ n : ℤ, ⟪x, p⟫ = n := by
  obtain ⟨hx, m, hm⟩ := hx
  choose a ha using hx
  simp only [PiLp.inner_apply, Real.inner_apply]
  rcases hp with hp | hp
  · choose b hb using hp
    exact ⟨∑ i, a i * b i, by simp [ha, hb]⟩
  · choose b hb using hp
    refine ⟨(∑ i, a i * b i) + m, ?_⟩
    simp only [hb, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hm]
    simp only [ha, Int.cast_add, Int.cast_sum, Int.cast_mul]
    ring

/-- Squared lengths are integral even on the translated coset, since
the four constant terms in the squares sum to one. -/
theorem norm_sq_integral_dual {p : X} (hp : p ∈ dual) : ∃ n : ℤ, ‖p‖ ^ 2 = n := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rcases hp with hp | hp
  · choose a ha using hp
    exact ⟨∑ i, (a i) ^ 2, by simp [ha]⟩
  · choose a ha using hp
    refine ⟨(∑ i, ((a i) ^ 2 + a i)) + 1, ?_⟩
    simp only [ha, Fin.sum_univ_four, Int.cast_add, Int.cast_pow, Int.cast_one]
    ring

theorem one_le_norm_of_mem_dual {p : X} (hp : p ∈ dual) (h : p ≠ 0) : 1 ≤ ‖p‖ := by
  obtain ⟨n, hn⟩ := norm_sq_integral_dual hp
  have hpos : (0 : ℝ) < n := hn ▸ sq_pos_of_pos (norm_pos_iff.mpr h)
  have hn' : (1 : ℝ) ≤ n := by
    exact_mod_cast Int.add_one_le_of_lt (show 0 < n by exact_mod_cast hpos)
  nlinarith [norm_nonneg p]

theorem pairwise_dual : dual.Pairwise fun p q => 1 ≤ dist p q := by
  intro p hp q hq h
  rw [dist_eq_norm]
  exact one_le_norm_of_mem_dual (sub_mem_dual hp hq) (sub_ne_zero.mpr h)

theorem pairwise_L : L.Pairwise fun x y => 1 ≤ dist x y :=
  pairwise_dual.mono L_subset_dual

theorem isClosed_L : IsClosed L := isClosed_of_pairwise_le_dist one_pos pairwise_L

theorem isClosed_dual : IsClosed dual := isClosed_of_pairwise_le_dist one_pos pairwise_dual

theorem isDiscrete_dual : IsDiscrete dual := by
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro p hp
  refine ⟨ball p 1, isOpen_ball, ?_⟩
  ext q
  rw [mem_inter_iff, mem_ball, mem_singleton_iff]
  exact ⟨fun h => by_contra fun hne => (pairwise_dual h.2 hp hne).not_gt h.1,
    fun h => h.symm ▸ ⟨by simp, hp⟩⟩

theorem isDiscrete_L : IsDiscrete L := isDiscrete_dual.mono L_subset_dual

private theorem abs_int_ge_one {x : ℝ} (hx : ∃ n : ℤ, x = n) (h : x ≠ 0) :
    1 ≤ |x| := by
  obtain ⟨n, rfl⟩ := hx
  have hn : n ≠ 0 := by exact_mod_cast h
  exact_mod_cast Int.add_one_le_of_lt (abs_pos.mpr hn)

private theorem abs_half_int_ge_half {x : ℝ} (hx : ∃ n : ℤ, x = (n : ℝ) + 1 / 2) :
    1 / 2 ≤ |x| := by
  obtain ⟨n, rfl⟩ := hx
  by_cases h : 0 ≤ n
  · have h' : (0 : ℝ) ≤ n := by exact_mod_cast h
    linarith [le_abs_self ((n : ℝ) + 1 / 2)]
  · have h' : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    linarith [neg_le_abs ((n : ℝ) + 1 / 2)]

/-- A nonzero dual point violates at least one strict inequality for the double cell. -/
theorem dual_nonzero_outside_strict_two_V {p : X} (hp : p ∈ dual) (h : p ≠ 0) :
    (∃ i, 1 ≤ |p i|) ∨ 2 ≤ ∑ i, |p i| := by
  rcases hp with hp | hp
  · left
    obtain ⟨i, hi⟩ : ∃ i, p i ≠ 0 := by
      by_contra! hz
      exact h (by ext i; exact hz i)
    exact ⟨i, abs_int_ge_one (hp i) hi⟩
  · right
    calc
      (2 : ℝ) = ∑ _ : Fin 4, (1 / 2 : ℝ) := by norm_num
      _ ≤ ∑ i, |p i| := Finset.sum_le_sum fun i _ => abs_half_int_ge_half (hp i)

/-! ## The unit vectors -/

theorem neg_mem_U {u : X} (hu : u ∈ U) : -u ∈ U :=
  ⟨by simpa using sub_mem_dual zero_mem_dual hu.1, by rw [norm_neg, hu.2]⟩

/-- The two types of unit vectors are the signed coordinate vectors and
the vectors whose four coordinates are independently signed halves. -/
theorem mem_U_iff {u : X} : u ∈ U ↔
    (∃ i, |u i| = 1 ∧ ∀ j, j ≠ i → u j = 0) ∨ (∀ i, |u i| = 1 / 2) := by
  have norm_eq : ‖u‖ ^ 2 = ∑ i, (u i) ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs]
  constructor
  · rintro ⟨hu, hnorm⟩
    have hsum : ∑ i, (u i) ^ 2 = 1 := by rw [← norm_eq, hnorm, one_pow]
    rcases hu with hu | hu
    · left
      obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
        by_contra! hz
        simp [hz] at hsum
      have hge := abs_int_ge_one (hu i) hi
      have hle : |u i| ≤ 1 := by simpa [hnorm] using PiLp.norm_apply_le u i
      refine ⟨i, le_antisymm hle hge, ?_⟩
      have hsq : (u i) ^ 2 = 1 := by rw [← sq_abs, le_antisymm hle hge, one_pow]
      have hcmp : ∀ j ∈ Finset.univ, (if j = i then 1 else 0 : ℝ) ≤ (u j) ^ 2 := by
        intro j _
        split
        · subst j; exact hsq.ge
        · exact sq_nonneg _
      have heq := (Finset.sum_eq_sum_iff_of_le hcmp).mp (by simp [hsum])
      intro j hji
      simpa [hji] using (heq j (Finset.mem_univ _)).symm
    · right
      have hcmp : ∀ i ∈ Finset.univ, (1 / 2 : ℝ) ^ 2 ≤ (u i) ^ 2 := by
        intro i _
        rw [← sq_abs (u i)]
        exact pow_le_pow_left₀ (by norm_num) (abs_half_int_ge_half (hu i)) _
      have heq := (Finset.sum_eq_sum_iff_of_le hcmp).mp (by norm_num [hsum])
      intro i
      nlinarith [heq i (Finset.mem_univ _), sq_abs (u i), abs_nonneg (u i)]
  · rintro (⟨i, hi, hz⟩ | hu)
    · constructor
      · left
        intro j
        by_cases hji : j = i
        · subst j
          rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hi with h | h
          · exact ⟨1, by simpa using h⟩
          · exact ⟨-1, by simpa using h⟩
        · exact ⟨0, by simp [hz j hji]⟩
      · rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
            (fun j _ hji => by simp [hz j hji]), ← sq_abs (u i), hi] at norm_eq
        nlinarith [norm_nonneg u]
    · constructor
      · right
        intro i
        rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp (hu i) with h | h
        · exact ⟨0, by simpa using h⟩
        · exact ⟨-1, by rw [h]; norm_num⟩
      · have hsq : ‖u‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]
          norm_num [Real.norm_eq_abs, hu]
        nlinarith [norm_nonneg u]

/-- A sign encoded by a Boolean. -/
def signValue (b : Bool) : ℝ := if b then 1 else -1

theorem abs_signValue (b : Bool) : |signValue b| = 1 := by
  cases b <;> norm_num [signValue]

private theorem signValue_injective : Function.Injective signValue := by
  intro a b
  cases a <;> cases b <;> norm_num [signValue]

private theorem signValue_mul (x : ℝ) : x * signValue (decide (0 ≤ x)) = |x| := by
  by_cases h : 0 ≤ x
  · simp [signValue, h, abs_of_nonneg h]
  · simp [signValue, h, abs_of_neg (lt_of_not_ge h)]

/-- A signed coordinate vector, with `true` denoting the positive sign. -/
noncomputable def signedAxis (a : Fin 4 × Bool) : X :=
  WithLp.toLp 2 fun j => if j = a.1 then signValue a.2 else 0

/-- A half-sign vector, with `true` denoting the positive sign. -/
noncomputable def halfSigns (s : Fin 4 → Bool) : X :=
  WithLp.toLp 2 fun i => signValue (s i) / 2

theorem signedAxis_mem_U (a : Fin 4 × Bool) : signedAxis a ∈ U := by
  refine mem_U_iff.mpr (.inl ⟨a.1, ?_, ?_⟩)
  · simp [signedAxis, abs_signValue]
  · intro j hj
    simp [signedAxis, hj]

theorem halfSigns_mem_U (s : Fin 4 → Bool) : halfSigns s ∈ U := by
  refine mem_U_iff.mpr (.inr fun i => ?_)
  simp [halfSigns, abs_div, abs_signValue]

theorem U_eq : U = range signedAxis ∪ range halfSigns := by
  ext u
  constructor
  · intro hu
    rcases mem_U_iff.mp hu with ⟨i, hi, hz⟩ | h
    · refine .inl ⟨(i, decide (0 ≤ u i)), ?_⟩
      ext j
      by_cases hji : j = i
      · subst j
        rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hi with he | he <;>
          norm_num [signedAxis, signValue, he]
      · simp [signedAxis, hji, hz j hji]
    · refine .inr ⟨fun i => decide (0 ≤ u i), ?_⟩
      ext j
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp (h j) with he | he <;>
        norm_num [halfSigns, signValue, he]
  · rintro (⟨a, rfl⟩ | ⟨s, rfl⟩)
    · exact signedAxis_mem_U a
    · exact halfSigns_mem_U s

theorem finite_U : U.Finite := by
  rw [U_eq]
  exact (finite_range _).union (finite_range _)

theorem ncard_U : U.ncard = 24 := by
  have ha : Function.Injective signedAxis := by
    rintro ⟨i, b⟩ ⟨j, c⟩ he
    have h := congrArg (fun x : X => x i) he
    by_cases hij : i = j
    · subst j
      simp [signedAxis] at h
      rw [signValue_injective h]
    · simp [signedAxis, hij] at h
      simpa [h] using abs_signValue b
  have hs : Function.Injective halfSigns := by
    intro s t he
    funext i
    apply signValue_injective
    simpa [halfSigns] using congrArg (fun x : X => x i) he
  have hd : Disjoint (range signedAxis) (range halfSigns) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨s, he⟩
    have h := congrArg (fun x : X => |x a.1|) he
    norm_num [halfSigns, signedAxis, abs_div, abs_signValue] at h
  rw [U_eq, ncard_union_eq hd, ncard_range_of_injective ha, ncard_range_of_injective hs]
  simp [Nat.card_eq_fintype_card]

theorem inner_signedAxis (x : X) (a : Fin 4 × Bool) :
    ⟪x, signedAxis a⟫ = x a.1 * signValue a.2 := by
  simp [PiLp.inner_apply, signedAxis, mul_comm]

theorem inner_halfSigns (x : X) (s : Fin 4 → Bool) :
    ⟪x, halfSigns s⟫ = (∑ i, x i * signValue (s i)) / 2 := by
  simp only [PiLp.inner_apply, Real.inner_apply, halfSigns,
    mul_div_assoc, Finset.sum_div]

/-- It suffices to test integrality against the unit vectors.
The positive coordinate vectors test the coordinates, and the all-positive
half-sign vector tests the parity of their sum. -/
theorem mem_L_iff_inner_U_integral {x : X} :
    x ∈ L ↔ ∀ u ∈ U, ∃ n : ℤ, ⟪x, u⟫ = n := by
  refine ⟨fun hx _ hu => inner_integral hx hu.1, fun h => ⟨?_, ?_⟩⟩
  · intro i
    simpa [inner_signedAxis, signValue] using h _ (signedAxis_mem_U (i, true))
  · obtain ⟨m, hm⟩ := h _ (halfSigns_mem_U fun _ => true)
    refine ⟨m, ?_⟩
    simp only [inner_halfSigns, signValue, ite_true, mul_one] at hm
    linarith

theorem mem_L_iff_inner_dual_integral {x : X} :
    x ∈ L ↔ ∀ p ∈ dual, ∃ n : ℤ, ⟪x, p⟫ = n :=
  ⟨fun hx _ hp => inner_integral hx hp,
    fun h => mem_L_iff_inner_U_integral.mpr fun _ hu => h _ hu.1⟩

/-! ## Half-spaces and the Voronoi cell -/

private theorem test_unit_inner (x : X) (P : ℝ → Prop)
    (hP : ∀ {a b : ℝ}, a ≤ b → P b → P a) :
    (∀ u ∈ U, P ⟪x, u⟫) ↔ (∀ i, P |x i|) ∧ P ((∑ i, |x i|) / 2) := by
  constructor
  · intro h
    constructor
    · intro i
      simpa only [inner_signedAxis, signValue_mul] using
        h _ (signedAxis_mem_U (i, decide (0 ≤ x i)))
    · simpa only [inner_halfSigns, signValue_mul] using
        h _ (halfSigns_mem_U fun i => decide (0 ≤ x i))
  · rintro ⟨h, hsum⟩ u hu
    rw [U_eq] at hu
    rcases hu with ⟨a, rfl⟩ | ⟨s, rfl⟩
    · rw [inner_signedAxis]
      apply hP _ (h a.1)
      exact (le_abs_self _).trans_eq (by rw [abs_mul, abs_signValue, mul_one])
    · rw [inner_halfSigns]
      apply hP _ hsum
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact Finset.sum_le_sum fun i _ =>
        (le_abs_self _).trans_eq (by rw [abs_mul, abs_signValue, mul_one])

theorem forall_mem_U_inner_le_iff (x : X) (a : ℝ) :
    (∀ u ∈ U, ⟪x, u⟫ ≤ a) ↔ (∀ i, |x i| ≤ a) ∧ ∑ i, |x i| ≤ 2 * a := by
  rw [test_unit_inner x (· ≤ a) (fun h k => h.trans k)]
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm a]

theorem forall_mem_U_inner_lt_iff (x : X) (a : ℝ) :
    (∀ u ∈ U, ⟪x, u⟫ < a) ↔ (∀ i, |x i| < a) ∧ ∑ i, |x i| < 2 * a := by
  rw [test_unit_inner x (· < a) (fun h k => h.trans_lt k)]
  rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm a]

theorem mem_V_iff_inner_le {x : X} : x ∈ V ↔ ∀ u ∈ U, ⟪x, u⟫ ≤ 1 / 2 := by
  rw [forall_mem_U_inner_le_iff]
  norm_num [V]

theorem exists_unit_inner_ge_one {p : X} (hp : p ∈ dual) (h : p ≠ 0) :
    ∃ u ∈ U, 1 ≤ ⟪p, u⟫ := by
  by_contra! hlt
  obtain ⟨hc, hs⟩ := (forall_mem_U_inner_lt_iff p 1).mp hlt
  rcases dual_nonzero_outside_strict_two_V hp h with ⟨i, hi⟩ | hi
  · exact hi.not_gt (hc i)
  · linarith

open scoped Pointwise in
theorem mem_two_smul_V_iff_inner_le {x : X} :
    x ∈ (2 : ℝ) • V ↔ ∀ u ∈ U, ⟪x, u⟫ ≤ 1 := by
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ (by norm_num : (2 : ℝ) ≠ 0),
    mem_V_iff_inner_le]
  apply forall_congr'
  intro u
  apply forall_congr'
  intro _
  rw [real_inner_smul_left]
  constructor <;> intro h <;> linarith

private theorem inner_lt_of_mem_interior {S : Set X} {x u : X} {a : ℝ}
    (hx : x ∈ interior S) (hu : ‖u‖ = 1) (h : ∀ y ∈ S, ⟪y, u⟫ ≤ a) :
    ⟪x, u⟫ < a := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hy : x + (r / 2) • u ∈ ball x r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
      Real.norm_of_nonneg (by positivity)]
    linarith
  have hle := h _ (hball hy)
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu] at hle
  linarith

private theorem interior_iff_unit_inner_lt {S : Set X} {a : ℝ}
    (hS : ∀ x, x ∈ S ↔ ∀ u ∈ U, ⟪x, u⟫ ≤ a) {x : X} :
    x ∈ interior S ↔ ∀ u ∈ U, ⟪x, u⟫ < a := by
  refine ⟨fun hx u hu => inner_lt_of_mem_interior hx hu.2
    (fun y hy => (hS y).mp hy u hu), ?_⟩
  intro hx
  have ho : IsOpen (⋂ u ∈ U, {y : X | ⟪y, u⟫ < a}) :=
    finite_U.isOpen_biInter fun u _ => isOpen_lt (continuous_id.inner continuous_const)
      continuous_const
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset (ho.mem_nhds (show x ∈ _ by simpa using hx))
  intro y hy
  simp only [mem_iInter, mem_ofPred_eq] at hy
  exact (hS y).mpr fun u hu => (hy u hu).le

theorem mem_interior_V_iff_inner_lt {x : X} :
    x ∈ interior V ↔ ∀ u ∈ U, ⟪x, u⟫ < 1 / 2 :=
  interior_iff_unit_inner_lt fun _ => mem_V_iff_inner_le

open scoped Pointwise in
theorem mem_interior_two_smul_V_iff_inner_lt {x : X} :
    x ∈ interior ((2 : ℝ) • V) ↔ ∀ u ∈ U, ⟪x, u⟫ < 1 :=
  interior_iff_unit_inner_lt fun _ => mem_two_smul_V_iff_inner_le

open scoped Pointwise in
theorem dual_inter_interior_two_smul_V : dual ∩ interior ((2 : ℝ) • V) = {0} := by
  ext p
  rw [mem_inter_iff, mem_interior_two_smul_V_iff_inner_lt, mem_singleton_iff]
  constructor
  · rintro ⟨hp, hlt⟩
    by_contra h
    obtain ⟨u, hu, hle⟩ := exists_unit_inner_ge_one hp h
    exact hle.not_gt (hlt u hu)
  · rintro rfl
    exact ⟨zero_mem_dual, by simp⟩

theorem norm_sq_le_half_of_mem_V {x : X} (hx : x ∈ V) : ‖x‖ ^ 2 ≤ 1 / 2 := by
  calc
    ‖x‖ ^ 2 = ∑ i, |x i| ^ 2 := by simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs]
    _ ≤ ∑ i, |x i| * (1 / 2) := by
      apply Finset.sum_le_sum
      intro i _
      rw [sq]
      exact mul_le_mul_of_nonneg_left (hx.1 i) (abs_nonneg _)
    _ ≤ 1 / 2 := by rw [← Finset.sum_mul]; linarith [hx.2]

theorem two_le_norm_sq_of_nonunit_dual {p : X} (hp : p ∈ dual) (h : p ≠ 0)
    (hu : p ∉ U) : 2 ≤ ‖p‖ ^ 2 := by
  have hlt : 1 < ‖p‖ :=
    lt_of_le_of_ne (one_le_norm_of_mem_dual hp h) (fun he => hu ⟨hp, he.symm⟩)
  obtain ⟨n, hn⟩ := norm_sq_integral_dual hp
  have hgt : (1 : ℝ) < n := by nlinarith
  have hn' : 1 < n := by exact_mod_cast hgt
  rw [hn]
  exact_mod_cast (show 2 ≤ n by omega)

/-- The regular 24-cell is the closed Voronoi cell of the dual lattice. -/
theorem mem_V_iff_forall_dist_le {x : X} :
    x ∈ V ↔ ∀ p ∈ dual, dist x 0 ≤ dist x p := by
  simp only [dist_eq_norm, sub_zero]
  constructor
  · intro hx p hp
    by_cases h : p = 0
    · simp [h]
    by_cases hu : p ∈ U
    · have hi := mem_V_iff_inner_le.mp hx p hu
      have hs := norm_sub_sq_real x p
      rw [hu.2] at hs
      nlinarith [norm_nonneg (x - p)]
    · have hle : 2 * ‖x‖ ≤ ‖p‖ := by
        nlinarith [norm_sq_le_half_of_mem_V hx, two_le_norm_sq_of_nonunit_dual hp h hu,
          norm_nonneg p]
      have ht := norm_sub_le x (x - p)
      rw [sub_sub_cancel] at ht
      linarith
  · intro h
    apply mem_V_iff_inner_le.mpr
    intro u hu
    have hs := pow_le_pow_left₀ (norm_nonneg x) (h u hu.1) 2
    rw [norm_sub_sq_real, hu.2] at hs
    linarith

/-- Every point translates into the cell by a nearest dual lattice point. -/
theorem exists_dual_sub_mem_V (x : X) : ∃ p ∈ dual, x - p ∈ V := by
  obtain ⟨p, hp, he⟩ := isClosed_dual.exists_infDist_eq_dist ⟨0, zero_mem_dual⟩ x
  refine ⟨p, hp, mem_V_iff_forall_dist_le.mpr fun q hq => ?_⟩
  have h := infDist_le_dist_of_mem (x := x) (add_mem_dual hp hq)
  rw [he] at h
  simpa only [dist_eq_norm, sub_zero, sub_add_eq_sub_sub] using h

open scoped Pointwise in
theorem exists_dual_sub_mem_interior_two_smul_V (x : X) :
    ∃ p ∈ dual, x - p ∈ interior ((2 : ℝ) • V) := by
  obtain ⟨p, hp, hx⟩ := exists_dual_sub_mem_V x
  refine ⟨p, hp, mem_interior_two_smul_V_iff_inner_lt.mpr fun u hu => ?_⟩
  exact (mem_V_iff_inner_le.mp hx u hu).trans_lt (by norm_num)

/-- Contact with a nontrivial lattice translate forces equality on two
oppositely oriented facets, one in each cell. -/
theorem exists_unit_of_dual_contact {x p : X} (hp : p ∈ dual) (h : p ≠ 0)
    (hx : x ∈ V) (hy : x - p ∈ V) :
    ∃ u ∈ U, ⟪p, u⟫ = 1 ∧ ⟪x, u⟫ = 1 / 2 ∧ ⟪x - p, u⟫ = -(1 / 2) := by
  obtain ⟨u, hu, hle⟩ := exists_unit_inner_ge_one hp h
  have h₁ := mem_V_iff_inner_le.mp hx u hu
  have h₂ := mem_V_iff_inner_le.mp hy (-u) (neg_mem_U hu)
  rw [inner_neg_right, inner_sub_left] at h₂
  refine ⟨u, hu, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · rw [inner_sub_left]
    linarith

/-- An interior point of a dual translate belongs to no other closed tile. -/
theorem eq_of_dual_sub_mem_interior_V {x p q : X} (hp : p ∈ dual) (hq : q ∈ dual)
    (hx : x - p ∈ interior V) (hy : x - q ∈ V) : p = q := by
  by_contra h
  have hy' : x - p - (q - p) ∈ V := by rwa [sub_sub_sub_cancel_right]
  obtain ⟨u, hu, _, he, _⟩ := exists_unit_of_dual_contact (sub_mem_dual hq hp)
    (sub_ne_zero.mpr (Ne.symm h)) (interior_subset hx) hy'
  exact (mem_interior_V_iff_inner_lt.mp hx u hu).ne he

/-! ## Facets -/

/-- Distinct unit normals have angle at least sixty degrees. -/
theorem inner_le_half_of_ne_units {u v : X} (hu : u ∈ U) (hv : v ∈ U) (h : u ≠ v) :
    ⟪u, v⟫ ≤ 1 / 2 := by
  have hdist : 1 ≤ dist u v := pairwise_dual hu.1 hv.1 h
  rw [dist_eq_norm] at hdist
  have hs := norm_sub_sq_real u v
  rw [hu.2, hv.2] at hs
  nlinarith

/-- In the ball of radius one quarter about the center of each facet,
only its own half-space inequality is needed. -/
theorem mem_V_near_facet_iff {u y : X} (hu : u ∈ U)
    (hy : dist y ((1 / 2 : ℝ) • u) < 1 / 4) :
    y ∈ V ↔ ⟪y, u⟫ ≤ 1 / 2 := by
  rw [mem_V_iff_inner_le]
  refine ⟨fun h => h u hu, fun h v hv => ?_⟩
  by_cases he : u = v
  · rwa [← he]
  have hle := (le_abs_self _).trans (abs_real_inner_le_norm (y - (1 / 2 : ℝ) • u) v)
  rw [inner_sub_left, real_inner_smul_left, hv.2, mul_one, ← dist_eq_norm] at hle
  linarith [inner_le_half_of_ne_units hu hv he]

/-- A supporting hyperplane with unit normal contains a relatively open
disk in the cell exactly when its normal belongs to `U` and its offset
is one half. This characterizes all the facets, including their orientation. -/
theorem facet_normal_iff {n : X} (hn : ‖n‖ = 1) (a : ℝ) :
    ((∀ y ∈ V, ⟪y, n⟫ ≤ a) ∧
      ∃ x : X, ⟪x, n⟫ = a ∧ ∃ r : ℝ, 0 < r ∧
        ∀ y : X, dist y x < r → ⟪y, n⟫ = a → y ∈ V) ↔
    n ∈ U ∧ a = 1 / 2 := by
  constructor
  · rintro ⟨hsupp, x, hx, r, hr, hdisk⟩
    have hxV := hdisk x (by simpa using hr) hx
    have ha : 0 ≤ a := by
      simpa using hsupp 0 (mem_V_iff_inner_le.mpr (by simp))
    -- Some defining inequality is active at the center of the disk.
    obtain ⟨u, hu, hxu⟩ : ∃ u ∈ U, ⟪x, u⟫ = 1 / 2 := by
      by_contra! h
      have hi := mem_interior_V_iff_inner_lt.mpr fun u hu =>
        lt_of_le_of_ne (mem_V_iff_inner_le.mp hxV u hu) (h u hu)
      exact (inner_lt_of_mem_interior hi hn hsupp).ne hx
    -- A small step along the tangential component of u stays in the disk.
    let c := ⟪u, n⟫
    let z := u - c • n
    have hzn : ⟪z, n⟫ = 0 := by
      simp [z, inner_sub_left, real_inner_smul_left, hn, c]
    have hz : ‖z‖ ≤ 2 := by
      have hc := abs_real_inner_le_norm u n
      rw [hu.2, hn] at hc
      refine (norm_sub_le u (c • n)).trans ?_
      rw [norm_smul, hn, hu.2, Real.norm_eq_abs]
      unfold c
      linarith
    have hy : x + (r / 4) • z ∈ V := by
      apply hdisk
      · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
        nlinarith
      · rw [inner_add_left, real_inner_smul_left, hzn, mul_zero, add_zero, hx]
    have hzu : ⟪z, u⟫ ≤ 0 := by
      have h := mem_V_iff_inner_le.mp hy u hu
      rw [inner_add_left, real_inner_smul_left, hxu] at h
      by_contra! hpos
      linarith [mul_pos (show 0 < r / 4 by positivity) hpos]
    have hzero : z = 0 := by
      have hzz : ⟪z, z⟫ ≤ 0 := by
        change ⟪z, u - c • n⟫ ≤ 0
        rwa [inner_sub_right, real_inner_smul_right, hzn, mul_zero, sub_zero]
      rw [real_inner_self_eq_norm_sq] at hzz
      exact norm_eq_zero.mp (by nlinarith)
    have he : u = c • n := sub_eq_zero.mp hzero
    rw [he, real_inner_smul_right, hx] at hxu
    have hc : 0 < c := by
      by_contra! hc
      linarith [mul_nonpos_of_nonpos_of_nonneg hc ha]
    have hc1 := hu.2
    rw [he, norm_smul, hn, mul_one, Real.norm_of_nonneg hc.le] at hc1
    rw [hc1, one_smul] at he
    exact ⟨he ▸ hu, by rwa [hc1, one_mul] at hxu⟩
  · rintro ⟨hu, rfl⟩
    refine ⟨fun y hy => mem_V_iff_inner_le.mp hy n hu,
      (1 / 2 : ℝ) • n, ?_, 1 / 4, by norm_num, ?_⟩
    · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
    · exact fun y hy he => (mem_V_near_facet_iff hu hy).mpr he.le

end Cell
