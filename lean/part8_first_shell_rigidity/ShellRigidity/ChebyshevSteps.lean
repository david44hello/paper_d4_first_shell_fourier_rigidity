-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Walk

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

/-! # Chebyshev recurrences, walk evaluations and growth bounds -/

lemma cheb_zero (t : ℝ) : cheb 0 t = 1 := by
  simp [cheb, Polynomial.Chebyshev.U_zero]

lemma cheb_one (t : ℝ) : cheb 1 t = 2 * t := by
  change (Polynomial.Chebyshev.U ℝ 1).eval t = 2 * t
  rw [Polynomial.Chebyshev.U_one]
  simp [two_mul] <;> ring

lemma cheb_add_two (j : ℕ) (t : ℝ) :
    cheb (j + 2) t = 2 * t * cheb (j + 1) t - cheb j t := by
  simp only [cheb, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  rw [Polynomial.Chebyshev.U_add_two]
  simp [two_mul] <;> ring

lemma two_mul_cheb_zero (t : ℝ) :
    2 * t * cheb 0 t = cheb 1 t := by
  rw [cheb_zero, cheb_one, mul_one]

lemma two_mul_cheb_succ (j : ℕ) (t : ℝ) :
    2 * t * cheb (j + 1) t = cheb (j + 2) t + cheb j t := by
  rw [cheb_add_two j, sub_add_cancel]

lemma walk_nonneg (m j n : ℕ) :
    0 ≤ walk m j n := by
  induction m generalizing j with
  | zero =>
    rw [walk, delta]
    split <;> norm_num
  | succ m ih =>
    cases j with
    | zero =>
      rw [walk]
      exact ih 1
    | succ j =>
      rw [walk]
      exact add_nonneg (ih (j + 2)) (ih j)

lemma walk_parity (m j n : ℕ)
    (h : (j + m) % 2 ≠ n % 2) :
    walk m j n = 0 := by
  induction m generalizing j with
  | zero =>
    have hne : n ≠ j := by omega
    simp [walk, delta, hne]
  | succ m ih =>
    cases j with
    | zero =>
      rw [walk]
      exact ih 1 (by omega)
    | succ j =>
      rw [walk, ih (j + 2) (by omega), ih j (by omega), add_zero]

lemma walk_top_pos (m j : ℕ) :
    0 < walk m j (j + m) := by
  induction m generalizing j with
  | zero =>
    simp [walk, delta]
  | succ m ih =>
    cases j with
    | zero =>
      rw [walk, show 0 + (m + 1) = 1 + m by omega]
      exact ih 1
    | succ j =>
      rw [walk, show j + 1 + (m + 1) = j + 2 + m by omega]
      exact add_pos_of_pos_of_nonneg (ih (j + 2)) (walk_nonneg m j _)

lemma delta_hasSum (j : ℕ) (f : ℕ → ℝ) :
    HasSum (fun n => delta j n * f n) (f j) := by
  have hs : HasSum (fun n : ℕ => if n = j then f j else 0) (f j) := by
    first
    | exact hasSum_ite_eq' _ _
    | exact hasSum_ite_eq _ _
  refine hs.congr_fun fun n => ?_
  by_cases hn : n = j <;> simp [delta, hn]

lemma walk_hasSum (m j : ℕ) (t : ℝ) :
    HasSum (fun n => walk m j n * cheb n t)
      ((2 * t) ^ m * cheb j t) := by
  induction m generalizing j with
  | zero =>
    simpa only [walk, pow_zero, one_mul] using
      delta_hasSum j (fun n => cheb n t)
  | succ m ih =>
    cases j with
    | zero =>
      rw [pow_succ, mul_assoc, two_mul_cheb_zero]
      simpa only [walk] using ih 1
    | succ j =>
      rw [pow_succ, mul_assoc, two_mul_cheb_succ, mul_add]
      refine ((ih (j + 2)).add (ih j)).congr_fun fun n => ?_
      simp only [walk, add_mul]

lemma walk_even_odd_zero (k j : ℕ) :
    walk (2 * k) (2 * j + 1) 0 = 0 := by
  apply walk_parity
  omega

lemma walk_even_one_pos (k : ℕ) :
    0 < walk (2 * k) 1 (2 * k + 1) := by
  simpa only [Nat.add_comm 1 (2 * k)] using walk_top_pos (2 * k) 1

lemma cheb_ge_pow {R : ℝ} (hR : 1 ≤ R) (n : ℕ) :
    R ^ n ≤ cheb n R := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  suffices R ^ n ≤ cheb n R ∧ R * cheb n R ≤ cheb (n + 1) R from this.1
  induction n with
  | zero =>
    change R ^ 0 ≤ cheb 0 R ∧ R * cheb 0 R ≤ cheb 1 R
    rw [pow_zero, cheb_zero, cheb_one, mul_one]
    exact ⟨le_rfl, by linarith⟩
  | succ n ih =>
    have hn : 0 ≤ cheb n R := (pow_nonneg hR0 n).trans ih.1
    have hmul : cheb n R ≤ R * cheb n R := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hR hn
    have hmono : cheb n R ≤ cheb (n + 1) R := hmul.trans ih.2
    have hstep : cheb n R ≤ R * cheb (n + 1) R :=
      hmul.trans (mul_le_mul_of_nonneg_left hmono hR0)
    constructor
    · rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left ih.1 hR0).trans ih.2
    · change R * cheb (n + 1) R ≤ cheb (n + 2) R
      rw [cheb_add_two n, mul_assoc (2 : ℝ) R, two_mul, le_sub_iff_add_le]
      exact add_le_add le_rfl hstep

lemma abs_cheb_le_pow (t : ℝ) (n : ℕ) :
    |cheb n t| ≤ (2 * |t| + 1) ^ n := by
  let M : ℝ := 2 * |t| + 1
  have hM : 1 ≤ M := by
    dsimp only [M]
    linarith [abs_nonneg t]
  have htwo : |(2 : ℝ)| = 2 := by norm_num
  suffices |cheb n t| ≤ M ^ n ∧ |cheb (n + 1) t| ≤ M ^ (n + 1) from this.1
  induction n with
  | zero =>
    change |cheb 0 t| ≤ M ^ 0 ∧ |cheb 1 t| ≤ M ^ 1
    rw [cheb_zero, abs_one, pow_zero, cheb_one, abs_mul, htwo, pow_one]
    refine ⟨le_rfl, ?_⟩
    dsimp only [M]
    linarith
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    calc
      |cheb (n + 2) t|
          = |2 * t * cheb (n + 1) t - cheb n t| := by
            rw [cheb_add_two n]
      _ ≤ |2 * t * cheb (n + 1) t| + |cheb n t| := abs_sub _ _
      _ ≤ 2 * |t| * M ^ (n + 1) + M ^ n := by
        rw [abs_mul, abs_mul, htwo]
        exact add_le_add (mul_le_mul_of_nonneg_left ih.2 (by positivity)) ih.1
      _ ≤ 2 * |t| * M ^ (n + 1) + M ^ (n + 1) :=
        add_le_add le_rfl (pow_le_pow_right₀ hM (Nat.le_succ n))
      _ = (2 * |t| + 1) * M ^ (n + 1) := by
        rw [add_mul, one_mul]
      _ = M ^ (n + 2) := (pow_succ' M (n + 1)).symm

lemma abs_cheb_le_cheb (t : ℝ) (n : ℕ) :
    |cheb n t| ≤ cheb n (2 * |t| + 1) := by
  refine (abs_cheb_le_pow t n).trans (cheb_ge_pow ?_ n)
  linarith [abs_nonneg t]

lemma one_le_cheb_one (n : ℕ) :
    1 ≤ cheb n 1 := by
  simpa only [one_pow] using cheb_ge_pow (R := 1) le_rfl n

end ShellRigidity
