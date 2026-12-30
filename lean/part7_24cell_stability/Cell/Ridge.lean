-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Basic

@[expose] public section

namespace Cell

/-! # Comparing two adjacent facets of the 24-cell

The first coordinate points along one normal. We orient the other three
coordinates so that the second normal has all coordinates equal to 1/2.

* `x₀_slack` and `x₀_sub_slack` bound every inactive facet at the two points.
* `xA_low`, `xA_persists` and `sector_at_xB` separate the contributions to the
  two translates for every displacement in the smoothing ball.
* `G_comparison` integrates the comparison against a probability measure.
  `recover_pair` bounds the mass near the first unit vector from below given
  a uniform estimate for the translation differences of `G`.
-/

open Metric Set
open scoped RealInnerProductSpace
noncomputable section
namespace Ridge

/-- The tangential estimate when the first of the three entries is largest. -/
theorem l1_max_three {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hab : b ≤ a) (hac : c ≤ a) (hl : a + b + c ≤ 51 / 100) :
    |1 / 3 - a| + |1 / 12 - b| + |1 / 12 - c| ≤ 1 / 2 - (a + b + c) / 4 := by
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

def p (j i : Fin 3) : ℝ := if i = j then 1 / 3 else 1 / 12

theorem l1_max (j : Fin 3) (w : Fin 3 → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hj : ∀ i, w i ≤ w j) (hl : ∑ i, w i ≤ 51 / 100) :
    ∑ i, |p j i - w i| ≤ 1 / 2 - (∑ i, w i) / 4 := by
  simp only [Fin.sum_univ_three] at hl ⊢
  fin_cases j
  · simpa [p] using l1_max_three (hw 0) (hw 1) (hw 2) (hj 1) (hj 2) hl
  · have h := l1_max_three (hw 1) (hw 0) (hw 2) (hj 0) (hj 2) (by linarith)
    norm_num [p]
    linarith
  · have h := l1_max_three (hw 2) (hw 0) (hw 1) (hj 0) (hj 1) (by linarith)
    norm_num [p]
    linarith

lemma p_bounds (j i : Fin 3) : 1 / 12 ≤ p j i ∧ p j i ≤ 1 / 3 := by
  unfold p
  split <;> norm_num

lemma sum_p (j : Fin 3) : ∑ i, p j i = 1 / 2 := by
  fin_cases j <;> norm_num [Fin.sum_univ_three, p]

/-! ## Oriented coordinates -/

abbrev Signs := Fin 3 → Bool

def sign (s : Signs) : Fin 4 → ℝ :=
  Fin.cons 1 (fun i => if s i then 1 else -1)

def q (s : Signs) (x : X) (i : Fin 4) : ℝ := sign s i * x i

/-- The point with first coordinate `a` and oriented tail `b`. -/
def point (s : Signs) (a : ℝ) (b : Fin 3 → ℝ) : X :=
  WithLp.toLp 2 (fun i => sign s i * Fin.cons (α := fun _ : Fin 4 => ℝ) a b i)

def tail (x : X) : ℝ := ∑ i : Fin 3, |x i.succ|

def v : X := point (fun _ => true) 1 (fun _ => 0)
def u (s : Signs) : X := point s (1 / 2) (fun _ => 1 / 2)
def xC (t : ℝ) : X := point (fun _ => true) (1 / 2 + t) (fun _ => 0)
def xA (s : Signs) (j : Fin 3) (t : ℝ) : X :=
  point s (1 / 2 - t) (fun i => p j i + t)
def xB (s : Signs) (j : Fin 3) (t : ℝ) : X :=
  point s (1 / 2 + 3 * t) (fun i => p j i + 5 * t)

variable (s : Signs) (j : Fin 3) {t : ℝ} {x y z ξ : X}

lemma sign_cases (i : Fin 4) : sign s i = 1 ∨ sign s i = -1 := by
  cases i using Fin.cases with
  | zero => exact Or.inl rfl
  | succ i => simp only [sign, Fin.cons_succ]; split <;> simp

@[simp] lemma q_zero (x : X) : q s x 0 = x 0 := one_mul _

@[simp] lemma abs_q (x : X) (i : Fin 4) : |q s x i| = |x i| := by
  unfold q
  rcases sign_cases s i with h | h <;> simp [h]

lemma q_le_norm (x : X) (i : Fin 4) : |q s x i| ≤ ‖x‖ := by
  rw [abs_q, ← Real.norm_eq_abs]
  exact PiLp.norm_apply_le x i

lemma q_add (x y : X) (i : Fin 4) : q s (x + y) i = q s x i + q s y i := by
  simp [q, mul_add]

lemma q_sub (x y : X) (i : Fin 4) : q s (x - y) i = q s x i - q s y i := by
  simp [q, mul_sub]

lemma q_point (a : ℝ) (b : Fin 3 → ℝ) (i : Fin 4) :
    q s (point s a b) i = Fin.cons (α := fun _ : Fin 4 => ℝ) a b i := by
  simp only [q, point, WithLp.ofLp_toLp]
  rcases sign_cases s i with h | h <;> simp [h]

@[simp] lemma point_zero (a : ℝ) (b : Fin 3 → ℝ) : point s a b 0 = a := by
  simpa using q_point s a b 0

@[simp] lemma point_succ (a : ℝ) (b : Fin 3 → ℝ) (i : Fin 3) :
    point s a b i.succ = sign s i.succ * b i := by
  simp [point]

lemma q_u (i : Fin 4) : q s (u s) i = 1 / 2 := by
  rw [u, q_point]
  cases i using Fin.cases <;> simp

lemma q_xA (i : Fin 3) : q s (xA s j t) i.succ = p j i + t := by
  simp [xA, q_point]

lemma q_xB (i : Fin 3) : q s (xB s j t) i.succ = p j i + 5 * t := by
  simp [xB, q_point]

lemma sum_abs_q (x : X) : ∑ i, |q s x i| = ∑ i, |x i| := by simp

lemma sum_q (x : X) : ∑ i, q s x i = 2 * ⟪x, u s⟫ := by
  rw [PiLp.inner_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hu : u s i = sign s i * (1 / 2) := by
    have h := q_u s i
    unfold q at h
    rcases sign_cases s i with he | he <;> rw [he] at h ⊢ <;> linarith
  rw [Real.inner_apply, hu, q]
  ring

lemma u_mem_U : u s ∈ U := by
  constructor
  · right
    intro i
    have h := q_u s i
    unfold q at h
    rcases sign_cases s i with he | he
    · exact ⟨0, by rw [he] at h; simpa using h⟩
    · exact ⟨-1, by rw [he] at h; norm_num; linarith⟩
  · have he := sum_q s (u s)
    simp [q_u] at he
    nlinarith [norm_nonneg (u s)]

lemma inner_xA : ⟪xA s j t, u s⟫ = 1 / 2 + t := by
  have he := sum_q s (xA s j t)
  rw [Fin.sum_univ_succ, q_zero] at he
  simp only [q_xA, Finset.sum_add_distrib, sum_p] at he
  rw [show xA s j t 0 = 1 / 2 - t from point_zero ..] at he
  norm_num at he
  linarith

lemma inner_xB : ⟪xB s j t, u s⟫ = 1 / 2 + 9 * t := by
  have he := sum_q s (xB s j t)
  rw [Fin.sum_univ_succ, q_zero] at he
  simp only [q_xB, Finset.sum_add_distrib, sum_p] at he
  rw [show xB s j t 0 = 1 / 2 + 3 * t from point_zero ..] at he
  norm_num at he
  linarith

lemma xB_eq : xB s j t = xA s j t + (8 * t) • u s := by
  ext i
  cases i using Fin.cases <;> simp [xB, xA, u] <;> ring

lemma inner_le_half (hz : z ∈ V) : ⟪z, u s⟫ ≤ 1 / 2 := by
  have hle := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => le_abs_self (q s z i))
  rw [sum_q, sum_abs_q] at hle
  linarith [hz.2]

lemma abs_inner_le (x : X) : |⟪x, u s⟫| ≤ ‖x‖ := by
  simpa only [(u_mem_U s).2, mul_one] using abs_real_inner_le_norm x (u s)

lemma v_mem_U : v ∈ U := by
  constructor
  · left
    intro i
    cases i using Fin.cases with
    | zero => exact ⟨1, by simp [v]⟩
    | succ i => exact ⟨0, by simp [v]⟩
  · simp [EuclideanSpace.norm_eq, Fin.sum_univ_succ, v]

/-! ## The ridge and its translate before displacement -/

/-- The point on the common ridge of the facets with normals `v` and `u s`. -/
def x₀ (s : Signs) (j : Fin 3) : X := xA s j 0

lemma xA_eq : xA s j t = x₀ s j + (2 * t) • (u s - v) := by
  ext i
  cases i using Fin.cases <;> simp [x₀, xA, u, v] <;> ring

lemma xC_eq : xC t = (1 / 2 + t) • v := by
  ext i
  cases i using Fin.cases <;> simp [xC, v]

lemma inner_v (x : X) : ⟪x, v⟫ = x 0 := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ, v]

lemma projections (t : ℝ) :
    (⟪xA s j t, v⟫, ⟪xA s j t, u s⟫) = (1 / 2 - t, 1 / 2 + t) ∧
    (⟪xB s j t, v⟫, ⟪xB s j t, u s⟫) = (1 / 2 + 3 * t, 1 / 2 + 9 * t) := by
  rw [inner_v, inner_v, inner_xA, inner_xB]
  simp [xA, xB]

lemma active :
    ⟪x₀ s j, v⟫ = 1 / 2 ∧ ⟪x₀ s j, u s⟫ = 1 / 2 ∧
    ⟪x₀ s j - u s, -u s⟫ = 1 / 2 ∧ ⟪x₀ s j - u s, v - u s⟫ = 1 / 2 := by
  have ha : ⟪x₀ s j, v⟫ = 1 / 2 := by rw [inner_v]; simp [x₀, xA]
  have hb : ⟪x₀ s j, u s⟫ = 1 / 2 := by rw [x₀, inner_xA, add_zero]
  have hc : ⟪u s, v⟫ = 1 / 2 := by rw [inner_v, u, point_zero]
  refine ⟨ha, hb, ?_, ?_⟩ <;>
    simp only [inner_neg_right, inner_sub_left, inner_sub_right, ha, hb, hc,
      real_inner_self_eq_norm_sq, (u_mem_U s).2] <;> norm_num

private lemma unit_coord {w : X} (hw : w ∈ U) (i : Fin 4) : |w i| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le w i).trans_eq hw.2

private lemma integer_unit {w : X} (hw : w ∈ U) (hz : ∀ i, ∃ n : ℤ, w i = n) :
    ∑ i, |w i| ≤ 1 := by
  have hs := EuclideanSpace.norm_sq_eq w
  rw [hw.2, one_pow] at hs
  simp only [Real.norm_eq_abs] at hs
  rw [hs]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨n, hn⟩ := hz i
  rw [hn]
  by_cases h : n = 0
  · simp [h]
  · have ha : (1 : ℝ) ≤ |(n : ℝ)| := by
      have hpos := abs_pos.mpr h
      exact_mod_cast (show 1 ≤ |n| by omega)
    nlinarith

private lemma first_nonpos {w : X} (hw : w ∈ U) (hz : ∀ i, ∃ n : ℤ, w i = n)
    (hv : w ≠ v) : w 0 ≤ 0 := by
  have hne : w 0 ≠ 1 := by
    intro he
    have he' : ‖w - v‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hw.2, v_mem_U.2,
        real_inner_comm w v, inner_v, he]
      norm_num
    exact hv (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith)))
  have hlt := lt_of_le_of_ne ((le_abs_self _).trans (unit_coord hw 0)) hne
  obtain ⟨n, hn⟩ := hz 0
  rw [hn] at hlt ⊢
  have h : n < 1 := by exact_mod_cast hlt
  exact_mod_cast (show n ≤ 0 by omega)

private lemma integer_slack {w : X} (hs : ∑ i, |w i| ≤ 1) (h0 : w 0 * x 0 ≤ 0)
    (hx : ∀ i : Fin 3, |x i.succ| ≤ 5 / 12) : ⟪x, w⟫ ≤ 1 / 2 - 1 / 12 := by
  rw [PiLp.inner_apply]
  simp only [Real.inner_apply]
  have h (i : Fin 4) : x i * w i ≤ 5 / 12 * |w i| := by
    rw [mul_comm (x i)]
    cases i using Fin.cases with
    | zero => linarith [abs_nonneg (w 0)]
    | succ i =>
      refine (le_abs_self _).trans ?_
      rw [abs_mul, mul_comm (5 / 12 : ℝ)]
      exact mul_le_mul_of_nonneg_left (hx i) (abs_nonneg _)
  refine (Finset.sum_le_sum (fun i _ => h i)).trans ?_
  rw [← Finset.mul_sum]
  linarith

private lemma half_unit {w : X} (hw : w ∈ U)
    (hz : ∀ i, ∃ n : ℤ, w i = (n : ℝ) + 1 / 2) (i : Fin 4) :
    q s w i = 1 / 2 ∨ q s w i = -(1 / 2) := by
  obtain ⟨n, hn⟩ := hz i
  obtain ⟨hl, hu⟩ := abs_le.mp (unit_coord hw i)
  have h₁ : (-2 : ℤ) < n := by exact_mod_cast (show (-2 : ℝ) < n by linarith)
  have h₂ : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
  have h : n = -1 ∨ n = 0 := by omega
  rw [q, hn]
  rcases sign_cases s i with he | he <;> rcases h with rfl | rfl <;> norm_num [he]

private lemma eq_of_q (h : ∀ i, q s x i = q s y i) : x = y := by
  ext i
  rcases sign_cases s i with he | he <;> simpa [q, he] using h i

private lemma inner_q (x y : X) : ∑ i, q s x i * q s y i = ⟪x, y⟫ := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rcases sign_cases s i with he | he <;> simp [q, he, mul_comm]

private lemma inner_gap (x a w : X) (h : ∀ i, 0 ≤ q s x i * (q s a i - q s w i))
    (k : Fin 4) (hk : 1 / 12 ≤ q s x k * (q s a k - q s w k)) :
    ⟪x, w⟫ ≤ ⟪x, a⟫ - 1 / 12 := by
  have hs := Finset.single_le_sum (f := fun i => q s x i * (q s a i - q s w i))
    (fun i _ => h i) (Finset.mem_univ k)
  simp only [mul_sub, Finset.sum_sub_distrib, inner_q] at hs
  rw [mul_sub] at hk
  linarith

lemma q_x₀ (i : Fin 3) : q s (x₀ s j) i.succ = p j i := by
  rw [x₀, q_xA, add_zero]

theorem ridge_mem : x₀ s j ∈ V ∧ x₀ s j - u s ∈ V := by
  have hz : x₀ s j 0 = 1 / 2 := by simp [x₀, xA]
  have hz' : (x₀ s j - u s) 0 = 0 := by simp [hz, u]
  have hp (i : Fin 3) : |x₀ s j i.succ| = p j i := by
    rw [← abs_q s, q_x₀, abs_of_nonneg (by linarith [(p_bounds j i).1] : 0 ≤ p j i)]
  have hp' (i : Fin 3) : |(x₀ s j - u s) i.succ| = 1 / 2 - p j i := by
    rw [← abs_q s, q_sub, q_x₀, q_u, abs_of_neg (by linarith [(p_bounds j i).2] :
      p j i - 1 / 2 < 0), neg_sub]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro i
    cases i using Fin.cases with
    | zero => rw [hz]; norm_num
    | succ i => rw [hp]; linarith [(p_bounds j i).2]
  · rw [Fin.sum_univ_succ, hz]
    simp only [hp, sum_p]
    norm_num
  · intro i
    cases i using Fin.cases with
    | zero => rw [hz']; norm_num
    | succ i => rw [hp']; linarith [(p_bounds j i).1]
  · rw [Fin.sum_univ_succ, hz']
    simp only [hp', Finset.sum_sub_distrib, sum_p]
    norm_num

theorem x₀_slack {w : X} (hw : w ∈ U) (hv : w ≠ v) (hu : w ≠ u s) :
    ⟪x₀ s j, w⟫ ≤ 1 / 2 - 1 / 12 := by
  rcases hw.1 with hz | hz
  · apply integer_slack (integer_unit hw hz)
    · rw [show x₀ s j 0 = 1 / 2 by simp [x₀, xA]]
      linarith [first_nonpos hw hz hv]
    · intro i
      rw [← abs_q s, q_x₀, abs_le]
      constructor <;> linarith [(p_bounds j i).1, (p_bounds j i).2]
  · have hpos (i : Fin 4) : 1 / 12 ≤ q s (x₀ s j) i := by
      cases i using Fin.cases with
      | zero => rw [q_zero]; norm_num [x₀, xA]
      | succ i => rw [q_x₀]; exact (p_bounds j i).1
    obtain ⟨k, hk⟩ : ∃ k, q s w k = -(1 / 2) := by
      by_contra! h
      apply hu
      apply eq_of_q s
      intro i
      rw [q_u]
      exact (half_unit s hw hz i).resolve_right (h i)
    rw [← (active s j).2.1]
    apply inner_gap s _ _ _ _ k
    · rw [q_u, hk]
      linarith [hpos k]
    · intro i
      apply mul_nonneg (by linarith [hpos i])
      rw [q_u]
      rcases half_unit s hw hz i with h | h <;> linarith

lemma q_neg_u (i : Fin 4) : q s (-u s) i = -(1 / 2) := by
  rw [show q s (-u s) i = -q s (u s) i by simp [q], q_u]

lemma q_v_succ (i : Fin 3) : q s v i.succ = 0 := by
  simp [q, v]

lemma other_normals : -u s ∈ U ∧ v - u s ∈ U := by
  have hu : v - u s = u (fun i => !(s i)) := by
    ext i
    cases i using Fin.cases with
    | zero => norm_num [v, u]
    | succ i => cases h : s i <;> simp [u, v, sign, h]
  refine ⟨⟨Or.inr ?_, by rw [norm_neg, (u_mem_U s).2]⟩, by rw [hu]; exact u_mem_U _⟩
  intro i
  have h := q_u s i
  unfold q at h
  rw [PiLp.neg_apply]
  rcases sign_cases s i with he | he
  · exact ⟨-1, by rw [he] at h; norm_num; linarith⟩
  · exact ⟨0, by rw [he] at h; norm_num; linarith⟩

theorem x₀_sub_slack {w : X} (hw : w ∈ U) (hn : w ≠ -u s) (hv : w ≠ v - u s) :
    ⟪x₀ s j - u s, w⟫ ≤ 1 / 2 - 1 / 12 := by
  have hz0 : (x₀ s j - u s) 0 = 0 := by simp [x₀, xA, u]
  rcases hw.1 with hz | hz
  · apply integer_slack (integer_unit hw hz)
    · rw [hz0, mul_zero]
    · intro i
      rw [← abs_q s, q_sub, q_x₀, q_u, abs_le]
      constructor <;> linarith [(p_bounds j i).1, (p_bounds j i).2]
  · obtain ⟨k, hk⟩ : ∃ k : Fin 3, q s w k.succ = 1 / 2 := by
      by_contra! h
      have ht (i : Fin 3) := (half_unit s hw hz i.succ).resolve_left (h i)
      rcases half_unit s hw hz 0 with h0 | h0
      · apply hv
        apply eq_of_q s
        intro i
        rw [q_sub, q_u]
        cases i using Fin.cases with
        | zero => rw [h0, q_zero, v, point_zero]; norm_num
        | succ i => rw [ht, q_v_succ, zero_sub]
      · apply hn
        apply eq_of_q s
        intro i
        rw [q_neg_u]
        cases i using Fin.cases with
        | zero => exact h0
        | succ i => exact ht i
    rw [← (active s j).2.2.1]
    apply inner_gap s _ _ _ _ k.succ
    · rw [q_neg_u, hk, q_sub, q_x₀, q_u]
      linarith [(p_bounds j k).2]
    · intro i
      apply mul_nonneg_of_nonpos_of_nonpos
      · cases i using Fin.cases with
        | zero => rw [q_zero, hz0]
        | succ i =>
          rw [q_sub, q_x₀, q_u]
          linarith [(p_bounds j i).2]
      · rw [q_neg_u]
        rcases half_unit s hw hz i with h | h <;> linarith

/-! ## Persistence

At least two of the four oriented coordinates must be at most `-4t`.
Their decrease in absolute value pays for the other two coordinates.
-/

private lemma shift_l1 {a b c d : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 2000)
    (ha : -(1 / 2) ≤ a) (hb : -(1 / 2) ≤ b) (hc : -(1 / 2) ≤ c) (hd : -(1 / 2) ≤ d)
    (hs : a + (b + c + d) ≤ -1 + 21 / 5 * t) :
    |a + 4 * t| + (|b + 4 * t| + |c + 4 * t| + |d + 4 * t|) ≤
      |a| + (|b| + |c| + |d|) := by
  have step (r : ℝ) : |r + 4 * t| = |r| - 4 * t ∨
      (-4 * t ≤ r ∧ |r + 4 * t| ≤ |r| + 4 * t) := by
    rcases le_total (r + 4 * t) 0 with h | h
    · left
      rw [abs_of_nonpos h, abs_of_nonpos (show r ≤ 0 by linarith)]
      ring
    · right
      rw [abs_of_nonneg h]
      exact ⟨by linarith, add_le_add_left (le_abs_self r) _⟩
  rcases step a with h₁ | ⟨h₁, h₁'⟩ <;>
    rcases step b with h₂ | ⟨h₂, h₂'⟩ <;>
    rcases step c with h₃ | ⟨h₃, h₃'⟩ <;>
    rcases step d with h₄ | ⟨h₄, h₄'⟩ <;> linarith

theorem persist (ht : 0 < t) (ht' : t ≤ 1 / 2000) (hz : z ∈ V)
    (hnear : ⟪z, u s⟫ ≤ -1 / 2 + 21 / 10 * t) :
    z + (8 * t) • u s ∈ V := by
  have hq (i) : |q s z i| ≤ 1 / 2 := by rw [abs_q]; exact hz.1 i
  have hs : ∑ i, q s z i ≤ -1 + 21 / 5 * t := by rw [sum_q]; linarith
  have hshift (i) : q s (z + (8 * t) • u s) i = q s z i + 4 * t := by
    rw [q_add, show q s ((8 * t) • u s) i = 8 * t * q s (u s) i by
      simp [q]; ring, q_u]
    ring
  constructor
  · intro i
    have hsingle := Finset.single_le_sum
      (f := fun k => q s z k + |q s z k|)
      (fun k _ => by linarith [neg_le_abs (q s z k)]) (Finset.mem_univ i)
    rw [Finset.sum_add_distrib, sum_abs_q] at hsingle
    rw [← abs_q s, hshift, abs_le]
    constructor
    · linarith [(abs_le.mp (hq i)).1]
    · linarith [hz.2, le_abs_self (q s z i)]
  · rw [← sum_abs_q s]
    simp only [hshift]
    have hlo (i) := (abs_le.mp (hq i)).1
    have hl : ∑ i, |q s z i| ≤ 1 := by rw [sum_abs_q]; exact hz.2
    rw [Fin.sum_univ_succ, Fin.sum_univ_three] at hl hs ⊢
    exact (shift_l1 ht ht' (hlo _) (hlo _) (hlo _) (hlo _) hs).trans hl

theorem xA_band (hy : ‖y‖ ≤ t / 10) (hA : xA s j t + y - ξ ∈ V)
    (hξ : 1 - t ≤ ⟪ξ, u s⟫) :
    -1 / 2 ≤ ⟪xA s j t + y - ξ, u s⟫ ∧
    ⟪xA s j t + y - ξ, u s⟫ ≤ -1 / 2 + 21 / 10 * t := by
  constructor
  · have h := Finset.abs_sum_le_sum_abs (q s (xA s j t + y - ξ)) Finset.univ
    rw [sum_q, sum_abs_q] at h
    linarith [(abs_le.mp (h.trans hA.2)).1]
  · rw [inner_sub_left, inner_add_left, inner_xA]
    linarith [(abs_le.mp (abs_inner_le s y)).2]

theorem xA_persists (ht : 0 < t) (ht' : t ≤ 1 / 2000) (hy : ‖y‖ ≤ t / 10)
    (hA : xA s j t + y - ξ ∈ V) (hξ : 1 - t ≤ ⟪ξ, u s⟫) :
    xB s j t + y - ξ ∈ V := by
  rw [xB_eq, show xA s j t + (8 * t) • u s + y - ξ =
    xA s j t + y - ξ + (8 * t) • u s by abel]
  exact persist s ht ht' hA (xA_band s j hy hA hξ).2

/-! ## The additional contributions at the second point -/

/-- The slab selected by the comparison at the centre of the first facet. -/
def A (t : ℝ) : Set X :=
  {ξ | 1 - t ≤ ξ 0 ∧ ξ 0 ≤ 1 + 2 * t ∧ tail ξ ≤ 51 / 100}

/-- One of the 24 pieces removed from the slab. Boundary ties are allowed. -/
def sector (s : Signs) (j : Fin 3) (t : ℝ) : Set X :=
  {ξ | ξ ∈ A t ∧ (∀ i : Fin 3, 0 ≤ q s ξ i.succ) ∧
    (∀ i : Fin 3, |ξ i.succ| ≤ |ξ j.succ|) ∧ 100 * t ≤ tail ξ}

lemma tail_le_sum (x : X) : tail x ≤ ∑ i, |x i| := by
  rw [Fin.sum_univ_succ]
  exact le_add_of_nonneg_left (abs_nonneg _)

lemma le_tail (x : X) (i : Fin 3) : |x i.succ| ≤ tail x :=
  Finset.single_le_sum (f := fun k : Fin 3 => |x k.succ|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

lemma sum_abs_le_norm (x : X) : ∑ i, |x i| ≤ 2 * ‖x‖ := by
  have he := EuclideanSpace.norm_sq_eq x
  simp only [Real.norm_eq_abs, Fin.sum_univ_four] at he ⊢
  have bound (a b c d : ℝ) : (a + b + c + d)^2 ≤ 4 * (a^2 + b^2 + c^2 + d^2) := by
    linarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
      sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]
  nlinarith [norm_nonneg x, bound |x 0| |x 1| |x 2| |x 3|]

lemma sector_inner_lt (ht' : t ≤ 1 / 2000) (hξ : ξ ∈ sector s j t) :
    ⟪ξ, u s⟫ < 1 - t := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => le_abs_self (q s ξ i))
  rw [sum_q, sum_abs_q, Fin.sum_univ_succ, abs_of_nonneg (by linarith [hξ.1.1] : 0 ≤ ξ 0)] at h
  change 2 * ⟪ξ, u s⟫ ≤ ξ 0 + tail ξ at h
  linarith [hξ.1.2.1, hξ.1.2.2]

lemma sector_l1 (hξ : ξ ∈ sector s j t) :
    ∑ i : Fin 3, |p j i - q s ξ i.succ| ≤ 1 / 2 - tail ξ / 4 := by
  have he (i : Fin 3) : q s ξ i.succ = |ξ i.succ| := by
    rw [← abs_q s, abs_of_nonneg (hξ.2.1 i)]
  simp only [he]
  exact l1_max j (fun i => |ξ i.succ|) (fun _ => abs_nonneg _)
    hξ.2.2.1 hξ.1.2.2

theorem xB_first (hy : ‖y‖ ≤ t / 10) (hξ : ξ ∈ A t) :
    -1 / 2 + 9 / 10 * t ≤ (xB s j t + y - ξ) 0 ∧
    (xB s j t + y - ξ) 0 ≤ -1 / 2 + 41 / 10 * t := by
  have h := q_le_norm s y 0
  rw [q_zero] at h
  simp only [PiLp.sub_apply, PiLp.add_apply, xB, point_zero]
  constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2, hξ.1, hξ.2.1]

theorem xB_tail (ht : 0 < t) (hy : ‖y‖ ≤ t / 10) (hξ : ξ ∈ sector s j t) :
    tail (xB s j t + y - ξ) ≤ 1 / 2 - tail ξ / 4 + 15 * t + t / 5 := by
  have h (i : Fin 3) : |(xB s j t + y - ξ) i.succ| ≤
      |p j i - q s ξ i.succ| + 5 * t + |y i.succ| := by
    rw [← abs_q s, q_sub, q_add, q_xB, ← abs_q s y]
    rw [show p j i + 5 * t + q s y i.succ - q s ξ i.succ =
      (p j i - q s ξ i.succ + 5 * t) + q s y i.succ by ring]
    refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
    simpa only [abs_of_pos (show 0 < 5 * t by positivity)] using
      abs_add_le (p j i - q s ξ i.succ) (5 * t)
  unfold tail
  refine (Finset.sum_le_sum (fun i _ => h i)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hsum : ∑ _ : Fin 3, 5 * t = 15 * t := by norm_num; ring
  rw [hsum]
  have htail := (tail_le_sum y).trans (sum_abs_le_norm y)
  have hp := sector_l1 s j hξ
  unfold tail at htail hp
  linarith

private lemma interior_of_strict (hb : ∀ i, |x i| < 1 / 2)
    (hl : ∑ i, |x i| < 1) : x ∈ interior V := by
  have ho : IsOpen {z : X | (∀ i, |z i| < 1 / 2) ∧ ∑ i, |z i| < 1} := by
    rw [ofPred_and, ofPred_forall]
    refine (isOpen_iInter_of_finite fun i => isOpen_lt ?_ continuous_const).inter
      (isOpen_lt ?_ continuous_const)
    · fun_prop
    · fun_prop
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (ho.mem_nhds ⟨hb, hl⟩)
    (fun _ h => ⟨fun i => (h.1 i).le, h.2.le⟩))

theorem sector_at_xB (ht : 0 < t) (ht' : t ≤ 1 / 2000) (hy : ‖y‖ ≤ t / 10)
    (hξ : ξ ∈ sector s j t) : xB s j t + y - ξ ∈ interior V := by
  obtain ⟨hlo, hhi⟩ := xB_first s j hy hξ.1
  have hzero : |(xB s j t + y - ξ) 0| < 1 / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have htail : tail (xB s j t + y - ξ) < 1 / 2 := by
    linarith [xB_tail s j ht hy hξ, hξ.2.2.2]
  apply interior_of_strict
  · intro i
    cases i using Fin.cases with
    | zero => exact hzero
    | succ k => exact (le_tail _ k).trans_lt htail
  · rw [Fin.sum_univ_succ]
    unfold tail at htail
    linarith

/-! ## The exceptional contributions at the first point -/

/-- A closed subset of the doubled cell with a uniform margin in both norms. -/
def core (t : ℝ) : Set X :=
  {ξ | (∀ i, |ξ i| ≤ 1 - 9 / 10 * t) ∧ ∑ i, |ξ i| ≤ 2 - 9 / 10 * t}

lemma half_core_interior (ht : 0 < t) (hξ : ξ ∈ core t) :
    (1 / 2 : ℝ) • ξ ∈ interior V := by
  apply interior_of_strict
  · intro i
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul,
      abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)]
    linarith [hξ.1 i]
  · simp only [PiLp.smul_apply, smul_eq_mul, abs_mul,
      abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num), ← Finset.mul_sum]
    linarith [hξ.2]

lemma norm_le_sum_abs (x : X) : ‖x‖ ≤ ∑ i, |x i| := by
  have he := EuclideanSpace.norm_sq_eq x
  rw [Fin.sum_univ_four] at he ⊢
  simp only [Real.norm_eq_abs] at he
  have h (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
      a^2 + b^2 + c^2 + d^2 ≤ (a + b + c + d)^2 := by
    nlinarith [mul_nonneg ha hb, mul_nonneg (add_nonneg ha hb) hc,
      mul_nonneg (add_nonneg (add_nonneg ha hb) hc) hd]
  apply le_of_sq_le_sq _ (by positivity)
  rw [he]
  exact h _ _ _ _ (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)

lemma core_compact (t : ℝ) : IsCompact (core t) := by
  have hc : IsClosed (core t) := by
    unfold core
    rw [ofPred_and, ofPred_forall]
    refine (isClosed_iInter fun i => isClosed_le ?_ continuous_const).inter
      (isClosed_le ?_ continuous_const) <;> fun_prop
  apply (isCompact_closedBall (0 : X) (2 - 9 / 10 * t)).of_isClosed_subset hc
  intro ξ hξ
  rw [mem_closedBall, dist_zero_right]
  exact (norm_le_sum_abs ξ).trans hξ.2

lemma inner_xA_add (hy : ‖y‖ ≤ t / 10) :
    1 / 2 + 9 / 10 * t ≤ ⟪xA s j t + y, u s⟫ ∧
    ⟪xA s j t + y, u s⟫ ≤ 1 / 2 + 11 / 10 * t := by
  rw [inner_add_left, inner_xA]
  have h := abs_le.mp (abs_inner_le s y)
  constructor <;> linarith [h.1, h.2]

lemma xA_coords (ht : 0 < t) (ht' : t ≤ 1 / 2000) (hy : ‖y‖ ≤ t / 10) (i : Fin 4) :
    1 / 12 ≤ q s (xA s j t + y) i ∧ q s (xA s j t + y) i ≤ 1 / 2 - 9 / 10 * t := by
  have h := abs_le.mp (q_le_norm s y i)
  rw [q_add]
  cases i using Fin.cases with
  | zero =>
    rw [q_zero, show xA s j t 0 = 1 / 2 - t from point_zero ..]
    constructor <;> linarith [h.1, h.2]
  | succ i =>
    rw [q_xA]
    constructor <;> linarith [h.1, h.2, (p_bounds j i).1, (p_bounds j i).2]

theorem xA_excludes_zero (ht : 0 < t) (hy : ‖y‖ ≤ t / 10) (hA : xA s j t + y - ξ ∈ V) :
    ξ ≠ 0 := by
  rintro rfl
  rw [sub_zero] at hA
  linarith [inner_le_half s hA, (inner_xA_add s j hy).1]

/-- A sign reversal loses at least twice the corresponding coordinate of
the centre in the triangle inequality. -/
private lemma reversal (a b : Fin 4 → ℝ) (ha : ∀ i, 1 / 12 ≤ a i)
    (k : Fin 4) (hk : a k - b k < 0) :
    ∑ i, |a i - b i| ≤ ∑ i, a i + ∑ i, |b i| - 1 / 6 := by
  have hle (i : Fin 4) : 0 ≤ a i + |b i| - |a i - b i| := by
    have h := abs_sub (a i) (b i)
    rw [abs_of_nonneg (by linarith [ha i] : 0 ≤ a i)] at h
    linarith
  have hs := Finset.single_le_sum (f := fun i => a i + |b i| - |a i - b i|)
    (fun i _ => hle i) (Finset.mem_univ k)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, abs_of_neg hk] at hs
  linarith [ha k, le_abs_self (b k)]

theorem xA_low (ht : 0 < t) (ht' : t ≤ 1 / 2000) (hy : ‖y‖ ≤ t / 10)
    (hA : xA s j t + y - ξ ∈ V) (hξ : ⟪ξ, u s⟫ < 1 - t) : ξ ∈ core t \ {0} := by
  refine ⟨?_, xA_excludes_zero s j ht hy hA⟩
  have ha := xA_coords s j ht ht' hy
  constructor
  · intro i
    have hz := hA.1 i
    rw [← abs_q s, q_sub, abs_le] at hz
    rw [← abs_q s, abs_le]
    constructor <;> linarith [hz.1, hz.2, (ha i).1, (ha i).2]
  · rw [← sum_abs_q s]
    by_cases h : ∀ i, 0 ≤ q s ξ i
    · simp only [abs_of_nonneg (h _), sum_q]
      linarith
    · push Not at h
      obtain ⟨k, hk⟩ := h
      have he (i) : q s (xA s j t + y) i - q s (xA s j t + y - ξ) i = q s ξ i := by
        rw [q_sub]; ring
      have hr := reversal (q s (xA s j t + y)) (q s (xA s j t + y - ξ))
        (fun i => (ha i).1) k (by rw [he]; exact hk)
      simp only [he, sum_q, sum_abs_q] at hr
      rw [sum_abs_q]
      linarith [hA.2, (inner_xA_add s j hy).2]

/-! ## Smoothing on the inner side of the facets -/

/-- The same margin as in `core`, now measured in the single cell. -/
def inside (t : ℝ) : Set X :=
  {x | (∀ i, |x i| ≤ 1 / 2 - 9 / 10 * t) ∧ ∑ i, |x i| ≤ 1 - 9 / 10 * t}

lemma inside_interior (ht : 0 < t) (hx : x ∈ inside t) : x ∈ interior V :=
  interior_of_strict (fun i => by linarith [hx.1 i]) (by linarith [hx.2])

lemma inside_sub (hx : x ∈ inside t) (hz : z ∈ V) : x - z ∈ core t := by
  constructor
  · intro i
    rw [PiLp.sub_apply]
    linarith [abs_sub (x i) (z i), hx.1 i, hz.1 i]
  · simp only [PiLp.sub_apply]
    refine (Finset.sum_le_sum (fun i _ => abs_sub (x i) (z i))).trans ?_
    rw [Finset.sum_add_distrib]
    linarith [hx.2, hz.2]

private lemma inside_add (ht : 0 < t) (hy : ‖y‖ ≤ t / 10)
    (hb : ∀ i, |x i| ≤ 1 / 2 - t) (hl : ∑ i, |x i| ≤ 1 - 2 * t) :
    x + y ∈ inside t := by
  constructor
  · intro i
    rw [PiLp.add_apply]
    have h : |y i| ≤ ‖y‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le y i
    linarith [abs_add_le (x i) (y i), hb i]
  · simp only [PiLp.add_apply]
    refine (Finset.sum_le_sum (fun i _ => abs_add_le (x i) (y i))).trans ?_
    rw [Finset.sum_add_distrib]
    linarith [sum_abs_le_norm y]

private lemma inside_ridge (ht : 0 < t) (ht' : t ≤ 1 / 2000) (hy : ‖y‖ ≤ t / 10)
    {b : ℝ} (hb : t ≤ b) (hb' : b ≤ 5 * t)
    (hzero : |x 0| + 2 * t ≤ 3 * b)
    (hx : ∀ i : Fin 3, q s x i.succ = p j i + b - 1 / 2) :
    x + y ∈ inside t := by
  have he (i : Fin 3) : |x i.succ| = 1 / 2 - b - p j i := by
    rw [← abs_q s, hx, abs_of_neg (by linarith [(p_bounds j i).2] :
      p j i + b - 1 / 2 < 0)]
    ring
  apply inside_add ht hy
  · intro i
    cases i using Fin.cases with
    | zero => linarith
    | succ k => rw [he]; linarith [(p_bounds j k).1]
  · rw [Fin.sum_univ_succ]
    simp only [he, Finset.sum_sub_distrib, sum_p]
    norm_num
    linarith

theorem xA_inside (ht : 0 < t) (ht' : t ≤ 1 / 2000) (hy : ‖y‖ ≤ t / 10) :
    xA s j t - u s + y ∈ inside t := by
  apply inside_ridge s j ht ht' hy (b := t) le_rfl (by linarith)
  · simp only [PiLp.sub_apply, xA, u, point_zero, abs_le, ← le_sub_iff_add_le]
    constructor <;> linarith
  · intro i
    rw [q_sub, q_xA, q_u]

theorem xB_inside (ht : 0 < t) (ht' : t ≤ 1 / 2000) (hy : ‖y‖ ≤ t / 10) :
    xB s j t - u s + y ∈ inside t := by
  apply inside_ridge s j ht ht' hy (b := 5 * t) (by linarith) le_rfl
  · simp only [PiLp.sub_apply, xB, u, point_zero, abs_le, ← le_sub_iff_add_le]
    constructor <;> linarith
  · intro i
    rw [q_sub, q_xB, q_u]

/-! ## The centre of the first facet -/

theorem xC_inside (ht : 0 < t) (ht' : t ≤ 1 / 2000) (hy : ‖y‖ ≤ t / 10) :
    xC t - v + y ∈ inside t := by
  apply inside_add ht hy
  · intro i
    cases i using Fin.cases with
    | zero =>
      simp only [PiLp.sub_apply, xC, v, point_zero, abs_le]
      constructor <;> linarith
    | succ i =>
      simp only [PiLp.sub_apply, xC, v, point_succ, mul_zero, sub_zero, abs_zero]
      linarith
  · rw [Fin.sum_univ_succ]
    simp only [PiLp.sub_apply, xC, v, point_zero, point_succ, mul_zero, sub_zero,
      abs_zero, Finset.sum_const_zero, add_zero, abs_le]
    constructor <;> linarith

theorem xC_comparison (ht : 0 < t) (ht' : t ≤ 1 / 2000) (hy : ‖y‖ ≤ t / 10)
    (hC : xC t + y - ξ ∈ V) : ξ ∈ A t ∨ ξ ∈ core t \ {0} := by
  have hy' (i : Fin 4) : |y i| ≤ t / 10 := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le y i).trans hy
  have hzero := hC.1 0
  simp only [PiLp.sub_apply, PiLp.add_apply, xC, point_zero, abs_le] at hzero
  have hy0 := abs_le.mp (hy' 0)
  have hpos : 0 < ξ 0 := by linarith [hy0.1, hzero.2]
  have hsum := hC.2
  rw [Fin.sum_univ_succ] at hsum
  simp only [PiLp.sub_apply, PiLp.add_apply, xC, point_zero, point_succ,
    mul_zero, zero_add] at hsum
  have htail : tail ξ ≤ tail y + ∑ i : Fin 3, |y i.succ - ξ i.succ| := by
    unfold tail
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    simpa using abs_sub (y i.succ) (y i.succ - ξ i.succ)
  have hsmall := (tail_le_sum y).trans (sum_abs_le_norm y)
  rcases le_total (1 - t) (ξ 0) with h | h
  · left
    refine ⟨h, by linarith [hzero.1, hy0.2], ?_⟩
    linarith [neg_le_abs (1 / 2 + t + y 0 - ξ 0), hy0.2]
  · right
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => rw [abs_of_pos hpos]; linarith
      | succ i =>
        have hc := hC.1 i.succ
        simp only [PiLp.sub_apply, PiLp.add_apply, xC, point_succ, mul_zero, zero_add] at hc
        have hb := abs_sub (y i.succ) (y i.succ - ξ i.succ)
        rw [sub_sub_cancel] at hb
        linarith [hy' i.succ]
    · rw [Fin.sum_univ_succ, abs_of_pos hpos]
      change ξ 0 + tail ξ ≤ _
      linarith [neg_le_abs (1 / 2 + t + y 0 - ξ 0), hy0.2]
    · rintro rfl
      simp at hpos

/-! ## Removing the 24 sectors -/

lemma small_tail (ht : 0 < t) (hξ : ξ ∈ A t) (hl : tail ξ ≤ 100 * t) :
    ξ ∈ closedBall v (101 * t) := by
  have hf : |ξ 0 - 1| ≤ 2 * t := by
    rw [abs_le]
    constructor <;> linarith [hξ.1, hξ.2.1]
  have htail : ∑ i : Fin 3, |ξ i.succ| ^ 2 ≤ (tail ξ) ^ 2 := by
    rw [tail, Fin.sum_univ_three, Fin.sum_univ_three]
    have h (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
        a^2 + b^2 + c^2 ≤ (a + b + c)^2 := by
      linarith [mul_nonneg ha hb, mul_nonneg (add_nonneg ha hb) hc]
    exact h _ _ _ (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
  have hn : 0 ≤ tail ξ := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  rw [mem_closedBall, dist_eq_norm]
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp only [Real.norm_eq_abs, PiLp.sub_apply, v, point_zero, point_succ, mul_zero, sub_zero]
  nlinarith [pow_le_pow_left₀ (abs_nonneg _) hf 2, pow_le_pow_left₀ hn hl 2]

theorem slab_cover (ht : 0 < t) :
    A t ⊆ closedBall v (101 * t) ∪ ⋃ s : Signs, ⋃ j : Fin 3, sector s j t := by
  intro ξ hξ
  rcases le_total (tail ξ) (100 * t) with h | h
  · exact Or.inl (small_tail ht hξ h)
  · let s : Signs := fun i => decide (0 ≤ ξ i.succ)
    obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun i : Fin 3 => |ξ i.succ|)
      Finset.univ_nonempty
    right
    refine mem_iUnion.mpr ⟨s, mem_iUnion.mpr ⟨j, hξ, ?_, fun i => hj i (Finset.mem_univ i), h⟩⟩
    intro i
    simp only [q, sign, Fin.cons_succ, s, decide_eq_true_eq]
    split <;> simp only [one_mul, neg_one_mul] <;> linarith

/-! ## Comparing masses of translates -/

open MeasureTheory
open scoped ENNReal

def hits (x : X) : Set X := {ξ | x - ξ ∈ V}

/-- The convolution of the indicator of the cell with the measure. -/
def g (ν : Measure X) (x : X) : ℝ := ν.real (hits x)

/-- For positive t this is the excess mass on a compact subset of the open double cell.
-/
def excess (ν : Measure X) (t : ℝ) : ℝ := (ν - Measure.dirac 0).real (core t)

private lemma sector_closed (t : ℝ) : IsClosed (sector s j t) := by
  unfold sector A tail q
  simp only [ofPred_and, ofPred_forall]
  repeat' first | apply IsClosed.inter | apply isClosed_iInter; intro i | apply isClosed_le
  all_goals fun_prop

lemma hits_ball (x : X) : hits x ⊆ closedBall x 1 := by
  intro ξ h
  rw [mem_closedBall, dist_comm, dist_eq_norm]
  exact (norm_le_sum_abs _).trans h.2

private lemma slab_ball (ht : 0 < t) (ht' : t ≤ 1 / 2000) : A t ⊆ closedBall (0 : X) 2 := by
  intro ξ h
  rw [mem_closedBall, dist_zero_right]
  refine (norm_le_sum_abs ξ).trans ?_
  rw [Fin.sum_univ_succ, abs_of_nonneg (by linarith [h.1] : 0 ≤ ξ 0)]
  change ξ 0 + tail ξ ≤ 2
  linarith [h.2.1, h.2.2]

variable {ν : Measure X} [IsLocallyFiniteMeasure ν]

omit [IsLocallyFiniteMeasure ν] in
private lemma split_mass (hν : Measure.dirac 0 ≤ ν) {S : Set X} (hS : ν S ≠ ∞) :
    ν.real S = (ν - Measure.dirac 0).real S + (Measure.dirac 0).real S := by
  have hle : ν - Measure.dirac 0 ≤ ν := Measure.sub_le
  have hs : (ν - Measure.dirac 0 : Measure X) S ≠ ∞ := ne_top_of_le_ne_top hS (hle S)
  rw [← measureReal_add_apply hs, Measure.sub_add_cancel_of_le hν]

private lemma error_bound (hν : Measure.dirac 0 ≤ ν) (t : ℝ) :
    ν.real (core t \ {0}) ≤ excess ν t := by
  have hfin : ν (core t) ≠ ∞ := (core_compact t).measure_lt_top.ne
  have hle : ν - Measure.dirac 0 ≤ ν := Measure.sub_le
  have hd : (Measure.dirac 0 : Measure X).real (core t \ {0}) = 0 := by
    simp [measureReal_def, Measure.dirac_apply' _ ((core_compact t).measurableSet.diff
      (measurableSet_singleton _))]
  rw [split_mass hν (ne_top_of_le_ne_top hfin (measure_mono sdiff_subset)), hd, add_zero]
  exact measureReal_mono sdiff_subset (ne_top_of_le_ne_top hfin (hle _))

theorem g_inside (hν : Measure.dirac 0 ≤ ν) (ht : 0 < t) (hx : x ∈ inside t) :
    1 ≤ g ν x ∧ g ν x ≤ 1 + excess ν t := by
  have hsub : hits x ⊆ core t := by
    intro ξ h
    simpa using inside_sub hx (show x - ξ ∈ V from h)
  have hz : 0 ∈ hits x := by
    change x - 0 ∈ V
    rw [sub_zero]
    exact interior_subset (inside_interior ht hx)
  have hle : ν - Measure.dirac 0 ≤ ν := Measure.sub_le
  have hfin : ν (core t) ≠ ∞ := (core_compact t).measure_lt_top.ne
  have h := measureReal_mono hsub (ne_top_of_le_ne_top hfin (hle _))
  unfold g excess
  rw [split_mass hν (ne_top_of_le_ne_top hfin (measure_mono hsub)),
    show (Measure.dirac 0 : Measure X).real (hits x) = 1 by
      simp [measureReal_def, Measure.dirac_apply_of_mem hz]]
  exact ⟨le_add_of_nonneg_left measureReal_nonneg, by linarith⟩

theorem g_xC (hν : Measure.dirac 0 ≤ ν) (ht : 0 < t) (ht' : t ≤ 1 / 2000)
    (hy : ‖y‖ ≤ t / 10) : g ν (xC t + y) ≤ ν.real (A t) + excess ν t := by
  have hsub : hits (xC t + y) ⊆ A t ∪ (core t \ {0}) :=
    fun _ h => xC_comparison ht ht' hy h
  have hf : ν (A t ∪ (core t \ {0})) < ∞ := measure_union_lt_top
    ((measure_mono (slab_ball ht ht')).trans_lt measure_closedBall_lt_top)
    ((measure_mono sdiff_subset).trans_lt (core_compact t).measure_lt_top)
  exact (measureReal_mono hsub hf.ne).trans
    ((measureReal_union_le _ _).trans (add_le_add_right (error_bound hν t) _))

/-- Each sector contributes in addition to all the persistent mass. -/
theorem g_comparison (hν : Measure.dirac 0 ≤ ν) (ht : 0 < t) (ht' : t ≤ 1 / 2000)
    (hy : ‖y‖ ≤ t / 10) :
    ν.real (sector s j t) + g ν (xA s j t + y) ≤ g ν (xB s j t + y) + excess ν t := by
  let P := {ξ | xA s j t + y - ξ ∈ V ∧ 1 - t ≤ ⟪ξ, u s⟫}
  have hA : hits (xA s j t + y) ⊆ P ∪ (core t \ {0}) := by
    intro ξ h
    rcases lt_or_ge ⟪ξ, u s⟫ (1 - t) with hlo | hhi
    · exact Or.inr (xA_low s j ht ht' hy h hlo)
    · exact Or.inl ⟨h, hhi⟩
  have hB : P ∪ sector s j t ⊆ hits (xB s j t + y) := by
    rintro ξ (h | h)
    · exact xA_persists s j ht ht' hy h.1 h.2
    · change xB s j t + y - ξ ∈ V
      exact interior_subset (sector_at_xB s j ht ht' hy h)
  have hd : Disjoint P (sector s j t) :=
    disjoint_left.mpr fun _ hp hs => (sector_inner_lt s j ht' hs).not_ge hp.2
  have hfin : ν (hits (xB s j t + y)) < ∞ :=
    (measure_mono (hits_ball _)).trans_lt measure_closedBall_lt_top
  have hP := (measure_mono (subset_union_left.trans hB)).trans_lt hfin
  have hS := (measure_mono (subset_union_right.trans hB)).trans_lt hfin
  have hf := measure_union_lt_top hP
    ((measure_mono (sdiff_subset (s := core t) (t := {0}))).trans_lt
      ((core_compact t).measure_lt_top (μ := ν)))
  have ha := (measureReal_mono hA hf.ne).trans (measureReal_union_le _ _)
  have hb := measureReal_mono hB hfin.ne
  rw [measureReal_union hd (sector_closed s j t).measurableSet hP.ne hS.ne] at hb
  unfold g
  linarith [error_bound hν t]

theorem slab_mass (ht : 0 < t) (ht' : t ≤ 1 / 2000) {M : ℝ}
    (h : ∀ s j, ν.real (sector s j t) ≤ M) :
    ν.real (A t) ≤ ν.real (closedBall v (101 * t)) + 24 * M := by
  have hs : (closedBall v (101 * t) ∪ ⋃ s : Signs, ⋃ j : Fin 3, sector s j t) ⊆
      closedBall (0 : X) 2 := by
    rintro ξ (hξ | hξ)
    · rw [mem_closedBall] at hξ ⊢
      have hv : dist v 0 = 1 := by rw [dist_zero_right, v_mem_U.2]
      linarith [dist_triangle ξ v 0]
    · obtain ⟨s, hs⟩ := mem_iUnion.mp hξ
      obtain ⟨j, hj⟩ := mem_iUnion.mp hs
      exact slab_ball ht ht' hj.1
  have hf := (measure_mono (μ := ν) hs).trans_lt measure_closedBall_lt_top
  refine ((measureReal_mono (slab_cover ht) hf.ne).trans
    (measureReal_union_le _ _)).trans (add_le_add_right ?_ _)
  refine (measureReal_iUnion_fintype_le _).trans ?_
  have hsum : ∑ _ : Signs, ∑ _ : Fin 3, M = 24 * M := by
    simp [Signs]
    ring
  rw [← hsum]
  apply Finset.sum_le_sum
  intro s _
  exact (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum (fun j _ => h s j))

/-! ## Averaging

The smoothing measure can be any probability measure supported on the
prescribed ball. The analytic input is a bound on translation differences.
-/

def G (ν β : Measure X) (x : X) : ℝ := ∫ y, g ν (x + y) ∂β

private lemma closed_V : IsClosed V := by
  unfold V
  rw [ofPred_and, ofPred_forall]
  refine (isClosed_iInter fun i => isClosed_le ?_ continuous_const).inter
    (isClosed_le ?_ continuous_const) <;> fun_prop

lemma measurable_g (ν : Measure X) [IsLocallyFiniteMeasure ν] : Measurable (g ν) := by
  have hm : MeasurableSet {p : X × X | p.1 - p.2 ∈ V} :=
    closed_V.measurableSet.preimage (measurable_fst.sub measurable_snd)
  exact (measurable_measure_prodMk_left (ν := ν) hm).ennreal_toReal

variable {β : Measure X} [IsProbabilityMeasure β]

lemma integrable_g_add (ν : Measure X) [IsLocallyFiniteMeasure ν] (x : X)
    (ht' : t ≤ 1 / 2000) (hβ : ∀ᵐ y ∂β, ‖y‖ ≤ t / 10) :
    Integrable (fun y => g ν (x + y)) β := by
  refine (integrable_const (ν.real (closedBall x 2))).mono'
    (((measurable_g ν).comp (measurable_const.add measurable_id)).aestronglyMeasurable) ?_
  filter_upwards [hβ] with y hy
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ g ν (x + y) from measureReal_nonneg)]
  refine measureReal_mono ((hits_ball (x + y)).trans ?_) measure_closedBall_lt_top.ne
  intro ξ hξ
  rw [mem_closedBall] at hξ ⊢
  have hd := dist_triangle ξ (x + y) x
  rw [show dist (x + y) x = ‖y‖ by rw [dist_eq_norm, add_sub_cancel_left]] at hd
  linarith

theorem G_inside (hν : Measure.dirac 0 ≤ ν) (ht : 0 < t) (ht' : t ≤ 1 / 2000)
    (hβ : ∀ᵐ y ∂β, ‖y‖ ≤ t / 10) (hx : ∀ y : X, ‖y‖ ≤ t / 10 → x + y ∈ inside t) :
    1 ≤ G ν β x ∧ G ν β x ≤ 1 + excess ν t := by
  have hi := integrable_g_add ν x ht' hβ
  constructor
  · have h := integral_mono_ae (integrable_const (1 : ℝ)) hi
      (hβ.mono (fun y hy => (g_inside hν ht (hx y hy)).1))
    simpa [G] using h
  · have h := integral_mono_ae hi (integrable_const (1 + excess ν t))
      (hβ.mono (fun y hy => (g_inside hν ht (hx y hy)).2))
    simpa [G] using h

theorem G_xC (hν : Measure.dirac 0 ≤ ν) (ht : 0 < t) (ht' : t ≤ 1 / 2000)
    (hβ : ∀ᵐ y ∂β, ‖y‖ ≤ t / 10) :
    G ν β (xC t) ≤ ν.real (A t) + excess ν t := by
  have h := integral_mono_ae (integrable_g_add ν (xC t) ht' hβ)
    (integrable_const (ν.real (A t) + excess ν t))
    (hβ.mono (fun _ hy => g_xC hν ht ht' hy))
  simpa [G] using h

theorem G_comparison (hν : Measure.dirac 0 ≤ ν) (ht : 0 < t) (ht' : t ≤ 1 / 2000)
    (hβ : ∀ᵐ y ∂β, ‖y‖ ≤ t / 10) :
    ν.real (sector s j t) ≤ G ν β (xB s j t) - G ν β (xA s j t) + excess ν t := by
  have hi := integrable_g_add ν (xA s j t) ht' hβ
  have hj := integrable_g_add ν (xB s j t) ht' hβ
  have h := integral_mono_ae ((integrable_const (ν.real (sector s j t))).add hi)
    (hj.add (integrable_const (excess ν t)))
    (hβ.mono (fun _ hy => g_comparison s j hν ht ht' hy))
  simp only [Pi.add_apply, integral_add (integrable_const _) hi,
    integral_add hj (integrable_const _), integral_const, probReal_univ, one_smul] at h
  unfold G
  linarith

/-- The loss of mass at the first unit vector, in terms of the two
errors common to the translated averages and to the compact core. -/
theorem recover_core (hν : Measure.dirac 0 ≤ ν) (ht : 0 < t) (ht' : t ≤ 1 / 2000)
    (hβ : ∀ᵐ y ∂β, ‖y‖ ≤ t / 10) {D : ℝ}
    (hD : ∀ x : X, ∀ w ∈ U, |G ν β x - G ν β (x - w)| ≤ D) :
    1 - 49 * (D + excess ν t) ≤ ν.real (closedBall v (101 * t)) := by
  have hC := G_inside hν ht ht' hβ (x := xC t - v)
    (fun _ hy => xC_inside ht ht' hy)
  have hA : 1 - D - excess ν t ≤ ν.real (A t) := by
    linarith [hC.1, (abs_le.mp (hD (xC t) v v_mem_U)).1, G_xC hν ht ht' hβ]
  have hsec (s : Signs) (j : Fin 3) : ν.real (sector s j t) ≤ 2 * (D + excess ν t) := by
    have ha := G_inside hν ht ht' hβ (x := xA s j t - u s)
      (fun _ hy => xA_inside s j ht ht' hy)
    have hb := G_inside hν ht ht' hβ (x := xB s j t - u s)
      (fun _ hy => xB_inside s j ht ht' hy)
    linarith [ha.1, hb.2, (abs_le.mp (hD (xA s j t) (u s) (u_mem_U s))).1,
      (abs_le.mp (hD (xB s j t) (u s) (u_mem_U s))).2, G_comparison s j hν ht ht' hβ]
  linarith [slab_mass ht ht' hsec]

/-! ## Charging the compact core to the overlap integral -/

private lemma V_ball : V ⊆ closedBall (0 : X) 1 := by
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  exact (norm_le_sum_abs x).trans hx.2

private lemma overlap_finite (ξ : X) :
    volume {x | x ∈ V ∧ x - ξ ∈ V} ≠ ∞ :=
  measure_ne_top_of_subset (fun _ hx => V_ball hx.1) measure_closedBall_lt_top.ne

private lemma measurable_overlap : Measurable h := by
  have hm : MeasurableSet {p : X × X | p.2 ∈ V ∧ p.2 - p.1 ∈ V} :=
    (closed_V.measurableSet.preimage measurable_snd).inter
      (closed_V.measurableSet.preimage (measurable_snd.sub measurable_fst))
  exact (measurable_measure_prodMk_left (ν := volume) hm).ennreal_toReal.div_const rho

private lemma overlap_nonneg (ξ : X) : 0 ≤ h ξ := by
  unfold h rho
  exact div_nonneg measureReal_nonneg (by norm_num)

private lemma overlap_zero (hξ : ξ ∉ closedBall (0 : X) 2) : h ξ = 0 := by
  have he : {x | x ∈ V ∧ x - ξ ∈ V} = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro x ⟨hx, hx'⟩
    apply hξ
    have ha := V_ball hx
    have hb := V_ball hx'
    rw [mem_closedBall, dist_zero_right] at ha hb ⊢
    have hle := norm_sub_le x (x - ξ)
    rw [sub_sub_cancel] at hle
    linarith
  simp [h, he]

private lemma integrable_overlap (ν : Measure X) [IsLocallyFiniteMeasure ν] : Integrable h ν := by
  let C := volume.real (closedBall (0 : X) 1) / rho
  have hi : Integrable ((closedBall (0 : X) 2).indicator (fun _ => C)) ν :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
  refine hi.mono' measurable_overlap.aestronglyMeasurable (Filter.Eventually.of_forall ?_)
  intro ξ
  by_cases hξ : ξ ∈ closedBall (0 : X) 2
  · rw [indicator_of_mem hξ, Real.norm_eq_abs, abs_of_nonneg (overlap_nonneg ξ)]
    exact div_le_div_of_nonneg_right
      (measureReal_mono (fun _ hx => V_ball hx.1) measure_closedBall_lt_top.ne)
      (show 0 ≤ rho by norm_num [rho])
  · rw [indicator_of_notMem hξ, overlap_zero hξ, norm_zero]

/-- The ball around the midpoint lies in the overlap. -/
lemma overlap_ball (ht : 0 < t) (hξ : ξ ∈ core t) :
    closedBall ((1 / 2 : ℝ) • ξ) (t / 10) ⊆ {x | x ∈ V ∧ x - ξ ∈ V} := by
  have half (w : X) (hw : w ∈ core t) (y : X) (hy : ‖y‖ ≤ t / 10) :
      (1 / 2 : ℝ) • w + y ∈ V := by
    have hpos : (0 : ℝ) < 1 / 2 := by norm_num
    constructor
    · intro i
      rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos hpos]
      have h : |y i| ≤ ‖y‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le y i
      linarith [hw.1 i]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      refine (Finset.sum_le_sum (fun i _ => abs_add_le (1 / 2 * w i) (y i))).trans ?_
      simp only [Finset.sum_add_distrib, abs_mul, abs_of_pos hpos, ← Finset.mul_sum]
      linarith [hw.2, sum_abs_le_norm y]
  intro x hx
  rw [mem_closedBall, dist_eq_norm] at hx
  constructor
  · simpa using half ξ hξ _ hx
  · have hneg : -ξ ∈ core t := by simpa [core] using hξ
    rw [show x - ξ = (1 / 2 : ℝ) • (-ξ) + (x - (1 / 2 : ℝ) • ξ) by module]
    exact half (-ξ) hneg _ hx

def overlapLower (t : ℝ) : ℝ := volume.real (closedBall (0 : X) (t / 10)) / rho

lemma overlapLower_pos (ht : 0 < t) : 0 < overlapLower t := by
  apply div_pos _ (show 0 < rho by norm_num [rho])
  exact ENNReal.toReal_pos (measure_closedBall_pos volume (0 : X) (by positivity : 0 < t / 10)).ne'
    measure_closedBall_lt_top.ne

lemma overlapLower_le (ht : 0 < t) (hξ : ξ ∈ core t) : overlapLower t ≤ h ξ := by
  have hle := measureReal_mono (overlap_ball ht hξ) (overlap_finite ξ)
  rw [measureReal_def, Measure.addHaar_closedBall_center] at hle
  exact div_le_div_of_nonneg_right hle (show 0 ≤ rho by norm_num [rho])

theorem excess_le (ν : Measure X) [IsLocallyFiniteMeasure ν] (ht : 0 < t) :
    excess ν t ≤ E ν / overlapLower t := by
  have hi : Integrable h (ν - Measure.dirac 0) :=
    (integrable_overlap ν).mono_measure Measure.sub_le
  have hfin : (ν - Measure.dirac 0 : Measure X) (core t) ≠ ∞ :=
    ne_top_of_le_ne_top ((core_compact t).measure_lt_top (μ := ν)).ne
      ((show ν - Measure.dirac 0 ≤ ν from Measure.sub_le) _)
  have hlow := setIntegral_ge_of_const_le (core_compact t).measurableSet hfin
    (fun _ hξ => overlapLower_le ht hξ) hi.integrableOn
  apply (le_div_iff₀ (overlapLower_pos ht)).mpr
  exact hlow.trans (setIntegral_le_integral hi (Filter.Eventually.of_forall overlap_nonneg))

/-- Recovery at the coordinate unit vector from a uniform bound on the
translation differences. The radius and the scale are related by `t = r / 200`. -/
theorem recover (hν : Measure.dirac 0 ≤ ν) {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 10)
    (hβ : ∀ᵐ y ∂β, ‖y‖ ≤ (r / 200) / 10) {D : ℝ}
    (hD : ∀ x : X, ∀ w ∈ U, |G ν β x - G ν β (x - w)| ≤ D) :
    1 - 49 * (D + E ν / overlapLower (r / 200)) ≤ ν.real (closedBall v r) := by
  have ht : 0 < r / 200 := by positivity
  have h := recover_core hν ht (by linarith) hβ hD
  have hsub : closedBall v (101 * (r / 200)) ⊆ closedBall v r :=
    closedBall_subset_closedBall (by linarith)
  exact le_trans (by linarith [excess_le ν ht] :
    1 - 49 * (D + E ν / overlapLower (r / 200)) ≤ ν.real (closedBall v (101 * (r / 200))))
      (measureReal_mono hsub measure_closedBall_lt_top.ne)

/-- The same recovery estimate with local finiteness supplied by the
translation bound of a Fourier pair. -/
theorem recover_pair {γ ν : Measure X} (H : Pair γ ν) {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 10)
    (hβ : ∀ᵐ y ∂β, ‖y‖ ≤ (r / 200) / 10) {D : ℝ}
    (hD : ∀ x : X, ∀ w ∈ U, |G ν β x - G ν β (x - w)| ≤ D) :
    1 - 49 * (D + E ν / overlapLower (r / 200)) ≤ ν.real (closedBall v r) := by
  obtain ⟨M, hM, hb⟩ := H.tbν
  let : IsLocallyFiniteMeasure ν := ⟨fun x =>
    ⟨closedBall x 1, closedBall_mem_nhds x (by norm_num), (hb x).trans_lt (lt_top_iff_ne_top.mpr hM)⟩⟩
  exact recover H.originν hr hr' hβ hD

end Ridge
end
end Cell
