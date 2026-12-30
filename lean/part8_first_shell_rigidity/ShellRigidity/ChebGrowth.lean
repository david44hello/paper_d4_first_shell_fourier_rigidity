-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import FirstShell.Defs
public import ShellRigidity.Kernels

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

private lemma cheb_iterated_poly (k n : ℕ) :
    ∃ p : Polynomial ℝ,
      iteratedDeriv k (cheb n) = fun t : ℝ => p.eval t := by
  induction k with
  | zero =>
    exact ⟨Polynomial.Chebyshev.U ℝ (n : ℤ), by rw [iteratedDeriv_zero]; rfl⟩
  | succ k ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨Polynomial.derivative p, ?_⟩
    rw [iteratedDeriv_succ, hp]
    funext t
    exact (p.hasDerivAt t).deriv

private lemma cheb_iterated_hasDerivAt (k n : ℕ) (t : ℝ) :
    HasDerivAt (iteratedDeriv k (cheb n))
      (iteratedDeriv (k + 1) (cheb n) t) t := by
  obtain ⟨p, hp⟩ := cheb_iterated_poly k n
  rw [iteratedDeriv_succ, hp]
  exact (p.hasDerivAt t).differentiableAt.hasDerivAt

private lemma cheb_iterated_bounded (k n : ℕ) :
    ∃ M : ℝ, ∀ t ∈ Set.Icc (-2 : ℝ) 2,
      |iteratedDeriv k (cheb n) t| ≤ M := by
  have hc : Continuous (iteratedDeriv k (cheb n)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (cheb_iterated_hasDerivAt k n t).continuousAt
  have hI : IsCompact (Set.Icc (-2 : ℝ) 2) := isCompact_Icc
  obtain ⟨M, hM⟩ := hI.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨M, fun t ht => ?_⟩
  simpa only [Real.norm_eq_abs] using hM t ht

private lemma cheb_growth_recurrence (n : ℕ) :
    cheb (n + 2) = fun t : ℝ =>
      2 * (t * cheb (n + 1) t) - cheb n t := by
  funext t
  unfold cheb
  push_cast
  rw [Polynomial.Chebyshev.U_add_two]
  simp [two_mul] <;> ring

/-- The coefficient of the lower derivative vanishes at order zero. -/
private lemma cheb_iterated_recurrence (k n : ℕ) :
    iteratedDeriv k (cheb (n + 2)) = fun t : ℝ =>
      2 * (t * iteratedDeriv k (cheb (n + 1)) t +
        (k : ℝ) * iteratedDeriv (k - 1) (cheb (n + 1)) t) -
          iteratedDeriv k (cheb n) t := by
  induction k with
  | zero =>
    simpa using cheb_growth_recurrence n
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have hp := (hasDerivAt_id t).mul
      (cheb_iterated_hasDerivAt k (n + 1) t)
    have hq := (cheb_iterated_hasDerivAt (k - 1) (n + 1) t).const_mul
      (k : ℝ)
    have hd := ((hp.add hq).const_mul 2).sub
      (cheb_iterated_hasDerivAt k n t)
    refine hd.deriv.trans ?_
    cases k <;> simp <;> ring

private lemma cheb_growth_estimate (n : ℕ) {A t x y z : ℝ}
    (hA : 0 < A) (ht : |t| ≤ 2)
    (hx : |x| ≤ A * 8 ^ (n + 1))
    (hy : |y| ≤ A * 8 ^ (n + 1))
    (hz : |z| ≤ A * 8 ^ n) :
    |2 * (t * x + y) - z| ≤ A * 8 ^ (n + 2) := by
  have hs : |t * x + y| ≤
      2 * (A * 8 ^ (n + 1)) + A * 8 ^ (n + 1) := by
    refine (abs_add_le _ _).trans (add_le_add ?_ hy)
    rw [abs_mul]
    exact mul_le_mul ht hx (abs_nonneg _) (by norm_num)
  calc
    |2 * (t * x + y) - z| ≤ |2 * (t * x + y)| + |z| := abs_sub _ _
    _ ≤ 2 * (2 * (A * 8 ^ (n + 1)) + A * 8 ^ (n + 1)) +
        A * 8 ^ n := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact add_le_add (mul_le_mul_of_nonneg_left hs (by norm_num)) hz
    _ = 49 * (A * 8 ^ n) := by
      rw [pow_succ (8 : ℝ) n]
      ring
    _ ≤ 64 * (A * 8 ^ n) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = A * 8 ^ (n + 2) := by
      rw [pow_add (8 : ℝ) n 2]
      ring

private lemma cheb_growth_from_lower (k : ℕ) (B : ℝ)
    (hB : ∀ n : ℕ, ∀ t ∈ Set.Icc (-2 : ℝ) 2,
      |(k : ℝ) * iteratedDeriv (k - 1) (cheb n) t| ≤ B * 8 ^ n) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, ∀ t ∈ Set.Icc (-2 : ℝ) 2,
      |iteratedDeriv k (cheb n) t| ≤ A * 8 ^ n := by
  obtain ⟨M, hM⟩ := cheb_iterated_bounded k 0
  obtain ⟨N, hN⟩ := cheb_iterated_bounded k 1
  let A : ℝ := max (max 1 B) (max M N)
  have h₁ : max 1 B ≤ A := le_max_left _ _
  have h₂ : max M N ≤ A := le_max_right _ _
  have hA : 0 < A :=
    lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans h₁)
  have hBA : B ≤ A := (le_max_right _ _).trans h₁
  have hMA : M ≤ A := (le_max_left _ _).trans h₂
  have hNA : N ≤ A := (le_max_right _ _).trans h₂
  refine ⟨A, hA, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t ht
    cases n with
    | zero =>
      rw [pow_zero, mul_one]
      exact (hM t ht).trans hMA
    | succ n =>
      cases n with
      | zero =>
        change |iteratedDeriv k (cheb 1) t| ≤ A * 8 ^ (1 : ℕ)
        rw [pow_one]
        exact ((hN t ht).trans hNA).trans (by linarith only [hA])
      | succ n =>
        change |iteratedDeriv k (cheb (n + 2)) t| ≤ A * 8 ^ (n + 2)
        rw [cheb_iterated_recurrence k n]
        have ht' : |t| ≤ 2 := abs_le.mpr ⟨ht.1, ht.2⟩
        refine cheb_growth_estimate n hA ht'
          (ih (n + 1) (by omega) t ht) ?_ (ih n (by omega) t ht)
        exact (hB (n + 1) t ht).trans
          (mul_le_mul_of_nonneg_right hBA (by positivity))

private lemma cheb_growth_eight (k : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, ∀ t ∈ Set.Icc (-2 : ℝ) 2,
      |iteratedDeriv k (cheb n) t| ≤ A * 8 ^ n := by
  induction k with
  | zero =>
    refine cheb_growth_from_lower 0 0 ?_
    intro n t ht
    simp
  | succ k ih =>
    obtain ⟨A, _, hA⟩ := ih
    refine cheb_growth_from_lower (k + 1) (((k + 1 : ℕ) : ℝ) * A) ?_
    intro n t ht
    have hk : 0 ≤ ((k + 1 : ℕ) : ℝ) := by positivity
    rw [Nat.add_sub_cancel, abs_mul, abs_of_nonneg hk, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hA n t ht) hk

theorem cheb_growth (k : ℕ) :
    ∃ A R : ℝ, 0 < A ∧ 1 < R ∧ ∀ n : ℕ, ∀ t ∈ Set.Icc (-2 : ℝ) 2,
      |iteratedDeriv k (cheb n) t| ≤ A * R ^ n := by
  obtain ⟨A, hA, h⟩ := cheb_growth_eight k
  exact ⟨A, 8, hA, by norm_num, h⟩

end ShellRigidity
