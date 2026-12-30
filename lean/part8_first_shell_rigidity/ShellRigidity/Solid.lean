/-
Copyright (C) 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see third_party/calderon/LICENSE).
Modified extract from MathlibExt/Geometry/ThreePointPackingBound.lean,
ChironTheCentaur/rh-lab-haberman-tataru-c1-calderon-3d, commit 540ecb8029d9.
Imports, namespace and antidiagonal simplification changed. The last theorem exposes the Gram representation.
-/
module
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false
open MeasureTheory Real Complex Metric Polynomial
open scoped FourierTransform InnerProductSpace ComplexConjugate SchwartzMap Matrix
noncomputable section
namespace ShellRigidity.Solid

abbrev Space := EuclideanSpace ℝ (Fin 4)

/-! ### Positive-definite solid Chebyshev-U kernels on `ℝ⁴` for all degrees `k` -/

section SolidChebU

/-- Homogenized Chebyshev-U polynomials on `ℝ⁴`:
`solidChebU k x y = ‖x‖^k ‖y‖^k U_k(⟪x, y⟫ / (‖x‖ ‖y‖))`, defined polynomially without division
or square roots. -/
def solidChebU : ℕ → Space → Space → ℝ
  | 0, _, _ => 1
  | 1, x, y => 2 * ⟪x, y⟫_ℝ
  | k + 2, x, y =>
    2 * ⟪x, y⟫_ℝ * solidChebU (k + 1) x y - ‖x‖ ^ 2 * ‖y‖ ^ 2 * solidChebU k x y

@[simp] theorem solidChebU_zero (x y : Space) : solidChebU 0 x y = 1 := rfl
@[simp] theorem solidChebU_one (x y : Space) : solidChebU 1 x y = 2 * ⟪x, y⟫_ℝ := rfl

theorem solidChebU_add_two (k : ℕ) (x y : Space) :
    solidChebU (k + 2) x y =
      2 * ⟪x, y⟫_ℝ * solidChebU (k + 1) x y - ‖x‖ ^ 2 * ‖y‖ ^ 2 * solidChebU k x y := rfl

theorem solidChebU_zero_left : ∀ k : ℕ, 1 ≤ k → ∀ y : Space, solidChebU k 0 y = 0
  | 0, hk, _ => by omega
  | 1, _, y => by simp [solidChebU]
  | k + 2, _, y => by
    rw [solidChebU_add_two, inner_zero_left, norm_zero]
    simp

theorem solidChebU_zero_right : ∀ k : ℕ, 1 ≤ k → ∀ x : Space, solidChebU k x 0 = 0
  | 0, hk, _ => by omega
  | 1, _, x => by simp [solidChebU]
  | k + 2, _, x => by
    rw [solidChebU_add_two, inner_zero_right, norm_zero]
    simp

theorem solidChebU_self : ∀ (k : ℕ) (x : Space),
    solidChebU k x x = (k + 1 : ℝ) * (‖x‖ ^ 2) ^ k
  | 0, x => by simp [solidChebU]
  | 1, x => by
    rw [solidChebU_one, real_inner_self_eq_norm_sq]
    norm_num
  | k + 2, x => by
    rw [solidChebU_add_two, real_inner_self_eq_norm_sq, solidChebU_self (k + 1) x,
      solidChebU_self k x]
    push_cast
    ring

/-- Auxiliary two-parameter Chebyshev-U recurrence `U_k(s, p)` over `ℂ`. -/
private def chebU2 : ℕ → ℂ → ℂ → ℂ
  | 0, _, _ => 1
  | 1, s, _ => s
  | k + 2, s, p => s * chebU2 (k + 1) s p - p * chebU2 k s p

private lemma chebU2_eq_sum (l₁ l₂ : ℂ) : ∀ k : ℕ,
    ∑ n : Fin (k + 1), l₁ ^ n.val * l₂ ^ (k - n.val) = chebU2 k (l₁ + l₂) (l₁ * l₂)
  | 0 => by simp [chebU2]
  | 1 => by simp [chebU2, Fin.sum_univ_two]; ring
  | k + 2 => by
    rw [chebU2, ← chebU2_eq_sum l₁ l₂ (k + 1), ← chebU2_eq_sum l₁ l₂ k]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.sub_self, pow_zero, mul_one]
    have h1 : (l₁ + l₂) * ∑ n : Fin (k + 2), l₁ ^ n.val * l₂ ^ (k + 1 - n.val) =
        (∑ n : Fin (k + 2), l₁ ^ (n.val + 1) * l₂ ^ (k + 1 - n.val)) +
        (∑ n : Fin (k + 2), l₁ ^ n.val * l₂ ^ (k + 2 - n.val)) := by
      rw [add_mul, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun n _ => by rw [pow_succ]; ring
      · refine Finset.sum_congr rfl fun n _ => ?_
        have hle : n.val ≤ k + 1 := Nat.le_of_lt_succ n.isLt
        rw [show k + 2 - n.val = (k + 1 - n.val) + 1 by omega, pow_succ]
        ring
    have h2 : ∑ n : Fin (k + 2), l₁ ^ (n.val + 1) * l₂ ^ (k + 1 - n.val) =
        (l₁ * l₂) * (∑ n : Fin (k + 1), l₁ ^ n.val * l₂ ^ (k - n.val)) + l₁ ^ (k + 2) := by
      rw [Fin.sum_univ_castSucc, Finset.mul_sum]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.sub_self, pow_zero, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      have hle : n.val ≤ k := Nat.le_of_lt_succ n.isLt
      rw [show k + 1 - n.val = (k - n.val) + 1 by omega, pow_succ, pow_succ]
      ring
    rw [h1, h2]
    ring

/-- Polynomial generating the `n`-th column of `Sym^k(A)` for `A ∈ M₂(ℂ)`. -/
private def symPoly (k : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) : ℂ[X] :=
  (C (A 0 0) * X + C (A 1 0)) ^ n * (C (A 0 1) * X + C (A 1 1)) ^ (k - n)

/-- Matrix representation of the `k`-th symmetric power `Sym^k(A)` on `ℂ[u, v]_k`. -/
private def symMat (k : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  fun m n => (symPoly k A n.val).coeff m.val

private lemma natDegree_linear_le (a b : ℂ) : (C a * X + C b).natDegree ≤ 1 := by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
  exact (Polynomial.natDegree_mul_le).trans (by simp)

private lemma natDegree_linear_pow_le (a b : ℂ) (m : ℕ) :
    ((C a * X + C b) ^ m).natDegree ≤ m := by
  calc ((C a * X + C b) ^ m).natDegree
      ≤ m * (C a * X + C b).natDegree := natDegree_pow_le
    _ ≤ m * 1 := Nat.mul_le_mul_left m (natDegree_linear_le a b)
    _ = m := Nat.mul_one m

private lemma symPoly_natDegree_le (k : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) {n : ℕ} (hn : n ≤ k) :
    (symPoly k A n).natDegree ≤ k := by
  rw [symPoly]
  calc ((C (A 0 0) * X + C (A 1 0)) ^ n * (C (A 0 1) * X + C (A 1 1)) ^ (k - n)).natDegree
      ≤ ((C (A 0 0) * X + C (A 1 0)) ^ n).natDegree +
          ((C (A 0 1) * X + C (A 1 1)) ^ (k - n)).natDegree := natDegree_mul_le
    _ ≤ n + (k - n) := Nat.add_le_add (natDegree_linear_pow_le _ _ n)
        (natDegree_linear_pow_le _ _ (k - n))
    _ = k := by omega

private lemma coeff_mul_of_natDegree_le {p q : ℂ[X]} {a b : ℕ}
    (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b) :
    (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (a, b)]
  · rintro ⟨i, j⟩ hij hne
    simp at hij
    by_cases hi : a < i
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt hi), zero_mul]
    · have hj : b < j := by
        rcases lt_or_eq_of_le (not_lt.mp hi) with hlt | rfl
        · omega
        · have : j ≠ b := fun h => hne (by ext <;> simp [h])
          omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hq.trans_lt hj), mul_zero]
  · intro h
    exact (h (by simp)).elim

private lemma coeff_linear_pow (a b : ℂ) : ∀ n : ℕ,
    ((C a * X + C b) ^ n).coeff n = a ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, coeff_mul_of_natDegree_le (natDegree_linear_pow_le a b n)
      (natDegree_linear_le a b), coeff_linear_pow a b n]
    simp [pow_succ]

private lemma coeff_symPoly_top (k : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) {m : ℕ} (hm : m ≤ k) :
    (symPoly k A m).coeff k = A 0 0 ^ m * A 0 1 ^ (k - m) := by
  have h := coeff_mul_of_natDegree_le
    (natDegree_linear_pow_le (A 0 0) (A 1 0) m)
    (natDegree_linear_pow_le (A 0 1) (A 1 1) (k - m))
  rw [coeff_linear_pow, coeff_linear_pow, show m + (k - m) = k by omega] at h
  exact h

private lemma eval_sum_C_X_pow {ι : Type*} (s : Finset ι) (f : ι → ℂ) (e : ι → ℕ) (u : ℂ) :
    (∑ j ∈ s, C (f j) * X ^ e j).eval u = ∑ j ∈ s, f j * u ^ e j := by
  change Polynomial.evalRingHom u (∑ j ∈ s, C (f j) * X ^ e j) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => by simp

private lemma coeff_sum_C_X_pow {k : ℕ} (f : Fin (k + 1) → ℂ) (m : Fin (k + 1)) :
    (∑ j : Fin (k + 1), C (f j) * X ^ j.val).coeff m.val = f m := by
  change Polynomial.lcoeff ℂ m.val (∑ j : Fin (k + 1), C (f j) * X ^ j.val) = f m
  rw [map_sum, Finset.sum_eq_single m]
  · simp [Polynomial.lcoeff_apply]
  · intro j _ hj
    have hval : m.val ≠ j.val := fun h => hj (Fin.ext h.symm)
    simp [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow, hval]
  · intro h; exact absurd (Finset.mem_univ m) h

private lemma sum_symMat_mul_pow (k : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) (n : Fin (k + 1))
    (u v : ℂ) :
    ∑ m : Fin (k + 1), symMat k A m n * u ^ m.val * v ^ (k - m.val) =
      (A 0 0 * u + A 1 0 * v) ^ n.val * (A 0 1 * u + A 1 1 * v) ^ (k - n.val) := by
  have hn : n.val ≤ k := Nat.le_of_lt_succ n.isLt
  by_cases hv : v = 0
  · subst hv
    rw [Finset.sum_eq_single (Fin.last k)]
    · simp only [Fin.val_last, Nat.sub_self, pow_zero, mul_one, mul_zero, add_zero, symMat]
      rw [coeff_symPoly_top k A hn, mul_pow, mul_pow]
      have hk_eq : u ^ k = u ^ n.val * u ^ (k - n.val) := by rw [← pow_add]; congr 1; omega
      rw [hk_eq]; ring
    · intro m _ hm
      have hlt : m.val < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ m.isLt)
        (fun h => hm (Fin.ext h))
      rw [zero_pow (by omega : k - m.val ≠ 0), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have heval := Polynomial.eval_eq_sum_range' (p := symPoly k A n.val) (n := k + 1)
      (Nat.lt_succ_of_le (symPoly_natDegree_le k A hn)) (u / v)
    have hmul : v ^ k * (symPoly k A n.val).eval (u / v) =
        (A 0 0 * u + A 1 0 * v) ^ n.val * (A 0 1 * u + A 1 1 * v) ^ (k - n.val) := by
      simp only [symPoly, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X]
      have hk_eq : v ^ k = v ^ n.val * v ^ (k - n.val) := by rw [← pow_add]; congr 1; omega
      rw [hk_eq]
      calc v ^ n.val * v ^ (k - n.val) *
            ((A 0 0 * (u / v) + A 1 0) ^ n.val * (A 0 1 * (u / v) + A 1 1) ^ (k - n.val))
          = (v * (A 0 0 * (u / v) + A 1 0)) ^ n.val *
              (v * (A 0 1 * (u / v) + A 1 1)) ^ (k - n.val) := by rw [mul_pow, mul_pow]; ring
        _ = (A 0 0 * u + A 1 0 * v) ^ n.val * (A 0 1 * u + A 1 1 * v) ^ (k - n.val) := by
            congr 1 <;> [congr 1; congr 1] <;> field_simp
    rw [← hmul, heval, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hm : m.val ≤ k := Nat.le_of_lt_succ m.isLt
    have hvk : v ^ k = v ^ m.val * v ^ (k - m.val) := by rw [← pow_add]; congr 1; omega
    simp only [symMat, hvk]
    rw [div_pow]
    field_simp

private lemma symMat_mul (k : ℕ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    symMat k (A * B) = symMat k A * symMat k B := by
  ext m n
  let pL : ℂ[X] := symPoly k (A * B) n.val
  let pR : ℂ[X] := ∑ j : Fin (k + 1), C ((symMat k A * symMat k B) j n) * X ^ j.val
  have hpeq : pL = pR := by
    refine Polynomial.funext fun u => ?_
    have hL : pL.eval u =
        ((A * B) 0 0 * u + (A * B) 1 0) ^ n.val * ((A * B) 0 1 * u + (A * B) 1 1) ^ (k - n.val) :=
      by simp [pL, symPoly]
    have hR : pR.eval u = ∑ j : Fin (k + 1), (symMat k A * symMat k B) j n * u ^ j.val :=
      eval_sum_C_X_pow Finset.univ _ _ u
    rw [hL, hR]
    simp_rw [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ l : Fin (k + 1),
        ∑ j : Fin (k + 1), symMat k A j l * symMat k B l n * u ^ j.val =
          symMat k B l n * (A 0 0 * u + A 1 0) ^ l.val * (A 0 1 * u + A 1 1) ^ (k - l.val) := by
      intro l
      have h1 := sum_symMat_mul_pow k A l u 1
      simp only [one_pow, mul_one] at h1
      rw [mul_assoc, ← h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hinner]
    have h2 := sum_symMat_mul_pow k B n (A 0 0 * u + A 1 0) (A 0 1 * u + A 1 1)
    rw [h2]
    simp only [Fin.sum_univ_two]
    congr 1 <;> [congr 1; congr 1] <;> ring
  have hc := congrArg (fun p : ℂ[X] => p.coeff m.val) hpeq
  dsimp only [pL, pR] at hc
  rw [coeff_sum_C_X_pow] at hc
  exact hc

private lemma symMat_one (k : ℕ) : symMat k 1 = 1 := by
  ext m n
  simp only [symMat, symPoly, Matrix.one_apply, ↓reduceIte, zero_ne_one, one_ne_zero, map_one,
    map_zero, one_mul, add_zero, zero_mul, zero_add, one_pow, mul_one, Polynomial.coeff_X_pow]
  by_cases h : m = n
  · subst h; simp
  · have hval : m.val ≠ n.val := fun hv => h (Fin.ext hv)
    simp [h, hval]

private lemma symMat_transpose (k : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) (m n : Fin (k + 1)) :
    (k.choose n.val : ℂ) * symMat k A m n = (k.choose m.val : ℂ) * symMat k Aᵀ n m := by
  let pL : ℂ[X] := ∑ j : Fin (k + 1), C ((k.choose n.val : ℂ) * symMat k A j n) * X ^ j.val
  let pR : ℂ[X] := ∑ j : Fin (k + 1), C ((k.choose j.val : ℂ) * symMat k Aᵀ n j) * X ^ j.val
  have hp : pL = pR := by
    refine Polynomial.funext fun u => ?_
    let qL : ℂ[X] :=
      ∑ l : Fin (k + 1),
        C (∑ j : Fin (k + 1), (k.choose l.val : ℂ) * symMat k A j l * u ^ j.val) * X ^ l.val
    let qR : ℂ[X] :=
      ∑ l : Fin (k + 1),
        C (∑ j : Fin (k + 1), (k.choose j.val : ℂ) * symMat k Aᵀ l j * u ^ j.val) * X ^ l.val
    have hq : qL = qR := by
      refine Polynomial.funext fun ξ => ?_
      have h1 : qL.eval ξ = ((A 0 0 * u + A 1 0) * ξ + (A 0 1 * u + A 1 1)) ^ k := by
        rw [add_pow, ← Fin.sum_univ_eq_sum_range, eval_sum_C_X_pow]
        refine Finset.sum_congr rfl fun l _ => ?_
        have hs := sum_symMat_mul_pow k A l u 1
        simp only [one_pow, mul_one] at hs
        calc (∑ j : Fin (k + 1), (k.choose l.val : ℂ) * symMat k A j l * u ^ j.val) * ξ ^ l.val
            = (k.choose l.val : ℂ) * (∑ j : Fin (k + 1), symMat k A j l * u ^ j.val) *
                ξ ^ l.val := by rw [Finset.mul_sum]; simp_rw [mul_assoc]
          _ = (k.choose l.val : ℂ) *
                ((A 0 0 * u + A 1 0) ^ l.val * (A 0 1 * u + A 1 1) ^ (k - l.val)) *
                ξ ^ l.val := by rw [hs]
          _ = ((A 0 0 * u + A 1 0) * ξ) ^ l.val * (A 0 1 * u + A 1 1) ^ (k - l.val) *
                (k.choose l.val : ℂ) := by rw [mul_pow]; ring
      have h2 : qR.eval ξ = (u * (A 0 0 * ξ + A 0 1) + (A 1 0 * ξ + A 1 1)) ^ k := by
        rw [add_pow, ← Fin.sum_univ_eq_sum_range, eval_sum_C_X_pow]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hs := sum_symMat_mul_pow k Aᵀ j ξ 1
        simp only [one_pow, mul_one, Matrix.transpose_apply] at hs
        calc ∑ l : Fin (k + 1), (k.choose j.val : ℂ) * symMat k Aᵀ l j * u ^ j.val * ξ ^ l.val
            = (k.choose j.val : ℂ) * u ^ j.val *
                (∑ l : Fin (k + 1), symMat k Aᵀ l j * ξ ^ l.val) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => by ring
          _ = (k.choose j.val : ℂ) * u ^ j.val *
                ((A 0 0 * ξ + A 0 1) ^ j.val * (A 1 0 * ξ + A 1 1) ^ (k - j.val)) := by rw [hs]
          _ = (u * (A 0 0 * ξ + A 0 1)) ^ j.val * (A 1 0 * ξ + A 1 1) ^ (k - j.val) *
                (k.choose j.val : ℂ) := by rw [mul_pow]; ring
      rw [h1, h2]
      congr 1
      ring
    have hqc := congrArg (fun p : ℂ[X] => p.coeff n.val) hq
    simp only [qL, qR, coeff_sum_C_X_pow] at hqc
    rw [eval_sum_C_X_pow, eval_sum_C_X_pow]
    exact hqc
  have hpc := congrArg (fun p : ℂ[X] => p.coeff m.val) hp
  simpa only [pL, pR, coeff_sum_C_X_pow] using hpc

private lemma symMat_map_conj (k : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) (m n : Fin (k + 1)) :
    symMat k (A.map conj) m n = conj (symMat k A m n) := by
  have hpoly : symPoly k (A.map conj) n.val = (symPoly k A n.val).map (starRingEnd ℂ) := by
    simp [symPoly, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_C,
      Polynomial.map_X]
  simp only [symMat, hpoly, Polynomial.coeff_map]

private lemma symMat_conjTranspose (k : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) (m n : Fin (k + 1)) :
    (k.choose m.val : ℂ) * symMat k Aᴴ n m = (k.choose n.val : ℂ) * conj (symMat k A m n) := by
  have hct : Aᴴ = Aᵀ.map conj := rfl
  rw [hct, symMat_map_conj]
  have ht := congrArg conj (symMat_transpose k A m n)
  simp only [map_mul, map_natCast] at ht
  exact ht.symm

private lemma trace_symMat_upper (k : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) (h0 : A 1 0 = 0) :
    Matrix.trace (symMat k A) = ∑ n : Fin (k + 1), A 0 0 ^ n.val * A 1 1 ^ (k - n.val) := by
  simp only [Matrix.trace, Matrix.diag]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [symMat, symPoly, h0, map_zero, add_zero, mul_pow, ← C_pow]
  rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
  simp [Polynomial.coeff_zero_eq_eval_zero]

private lemma trace_symMat_eq (k : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace (symMat k A) =
      chebU2 k (A 0 0 + A 1 1) (A 0 0 * A 1 1 - A 0 1 * A 1 0) := by
  by_cases hc : A 1 0 = 0
  · rw [trace_symMat_upper k A hc, chebU2_eq_sum, hc, mul_zero, sub_zero]
  · set Δ : ℂ := (A 0 0 - A 1 1) ^ 2 + 4 * A 0 1 * A 1 0
    have hdeg : (X ^ 2 - C Δ : ℂ[X]).degree ≠ 0 := by
      rw [Polynomial.degree_X_pow_sub_C (by norm_num : 0 < 2)]; decide
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_root (X ^ 2 - C Δ) hdeg
    have hs2 : s ^ 2 = Δ := sub_eq_zero.mp (by simpa [Polynomial.IsRoot] using hs)
    set l₁ : ℂ := (A 0 0 + A 1 1 + s) / 2
    set l₂ : ℂ := A 0 0 + A 1 1 - l₁
    have hchar : l₁ ^ 2 - (A 0 0 + A 1 1) * l₁ + (A 0 0 * A 1 1 - A 0 1 * A 1 0) = 0 := by
      have : 4 * (l₁ ^ 2 - (A 0 0 + A 1 1) * l₁ + (A 0 0 * A 1 1 - A 0 1 * A 1 0)) = s ^ 2 - Δ := by
        simp only [l₁, Δ]; ring
      rw [hs2, sub_self] at this
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    set c : ℂ := A 1 0
    let P : Matrix (Fin 2) (Fin 2) ℂ := !![l₁ - A 1 1, 1; c, 0]
    let Q : Matrix (Fin 2) (Fin 2) ℂ := !![0, c⁻¹; 1, -(l₁ - A 1 1) * c⁻¹]
    let T : Matrix (Fin 2) (Fin 2) ℂ := !![l₁, 1; 0, l₂]
    have hQP : Q * P = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Q, P, Matrix.mul_apply, Fin.sum_univ_two, hc]
    have hPQ : P * Q = 1 := by
      ext i j; fin_cases i <;> fin_cases j
      all_goals simp [Q, P, Matrix.mul_apply, Fin.sum_univ_two, hc]
      ring
    have hQAP : Q * A * P = T := by
      have hc' : A 1 0 ≠ 0 := hc
      ext i j; fin_cases i <;> fin_cases j
      · simp [Q, P, T, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, c, l₂]
        field_simp [hc']; ring
      · simp [Q, P, T, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, c, l₂]
        field_simp [hc']
      · simp [Q, P, T, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, c, l₂]
        field_simp [hc']; simp only [c] at hchar; linear_combination -hchar
      · simp [Q, P, T, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, c, l₂]
        field_simp [hc']; ring
    have hAeq : A = P * T * Q := by
      calc A = 1 * A * 1 := by simp
        _ = (P * Q) * A * (P * Q) := by rw [hPQ]
        _ = P * (Q * A * P) * Q := by simp only [Matrix.mul_assoc]
        _ = P * T * Q := by rw [hQAP]
    have htr : Matrix.trace (symMat k A) = Matrix.trace (symMat k T) := by
      rw [hAeq, symMat_mul, symMat_mul, Matrix.trace_mul_comm (symMat k P * symMat k T),
        ← Matrix.mul_assoc, ← symMat_mul, hQP, symMat_one, one_mul]
    rw [htr, trace_symMat_upper k T (by simp [T]), chebU2_eq_sum]
    have hsum : T 0 0 + T 1 1 = A 0 0 + A 1 1 := by simp [T, l₂]
    have hprod : T 0 0 * T 1 1 = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
      simp only [T, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, l₂]
      linear_combination -hchar
    rw [hsum, hprod]

/-- Quaternion `2 × 2` complex matrix representation of `x ∈ ℝ⁴`. -/
private def quatMat (x : Space) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨x 0, x 1⟩, ⟨x 2, x 3⟩; ⟨-x 2, x 3⟩, ⟨x 0, -x 1⟩]

private lemma solidChebU_eq_chebU2 (x y : Space) : ∀ k : ℕ,
    ((solidChebU k x y : ℝ) : ℂ) =
      chebU2 k ((2 * ⟪x, y⟫_ℝ : ℝ) : ℂ) ((‖x‖ ^ 2 * ‖y‖ ^ 2 : ℝ) : ℂ)
  | 0 => by simp [solidChebU, chebU2]
  | 1 => by simp [solidChebU, chebU2]
  | k + 2 => by
    rw [solidChebU_add_two, chebU2, ← solidChebU_eq_chebU2 x y (k + 1),
      ← solidChebU_eq_chebU2 x y k]
    push_cast
    rfl

private lemma quatMat_mul_conjTranspose_trace_det (x y : Space) :
    let M := quatMat x * (quatMat y)ᴴ
    M 0 0 + M 1 1 = ((2 * ⟪x, y⟫_ℝ : ℝ) : ℂ) ∧
    M 0 0 * M 1 1 - M 0 1 * M 1 0 = ((‖x‖ ^ 2 * ‖y‖ ^ 2 : ℝ) : ℂ) := by
  have hinner : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
    simp; ring
  have hnx : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_four]
    simp [sq]
  have hny : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_four]
    simp [sq]
  constructor
  · apply Complex.ext <;>
      simp [quatMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hinner] <;>
      ring
  · rw [hnx, hny]
    apply Complex.ext <;>
      simp [quatMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        -Complex.ofReal_pow] <;> ring

/-- A finite weighted Gram representation. -/
theorem solid_gram (k : ℕ) :
    ∃ (f : Fin (k+1) → Fin (k+1) → Space → ℂ), ∀ x y : Space,
      solidChebU k x y = ∑ m : Fin (k+1), ∑ n : Fin (k+1),
        ((k.choose n.val : ℝ) / (k.choose m.val : ℝ)) *
        (f m n x * conj (f m n y)).re := by
  refine ⟨fun m n x => symMat k (quatMat x) m n, ?_⟩
  intro x y
  have htd := quatMat_mul_conjTranspose_trace_det x y
  have htr : ((solidChebU k x y : ℝ) : ℂ) =
      Matrix.trace (symMat k (quatMat x * (quatMat y)ᴴ)) := by
    rw [trace_symMat_eq, htd.1, htd.2, solidChebU_eq_chebU2]
  have hmul : Matrix.trace (symMat k (quatMat x * (quatMat y)ᴴ)) =
      ∑ m : Fin (k + 1), ∑ n : Fin (k + 1),
        (((k.choose n.val : ℝ) / (k.choose m.val : ℝ) : ℝ) : ℂ) *
          (symMat k (quatMat x) m n * conj (symMat k (quatMat y) m n)) := by
    rw [symMat_mul]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    have hpos : (k.choose m.val : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (Nat.le_of_lt_succ m.isLt)).ne'
    have hct := symMat_conjTranspose k (quatMat y) m n
    have hsol : symMat k (quatMat y)ᴴ n m =
        ((k.choose n.val : ℂ) / (k.choose m.val : ℂ)) * conj (symMat k (quatMat y) m n) := by
      rw [div_mul_eq_mul_div, eq_div_iff hpos, mul_comm]
      exact hct
    rw [hsol]
    push_cast
    ring
  have hre := congrArg Complex.re (htr.trans hmul)
  simpa only [Complex.ofReal_re, Complex.re_sum, Complex.re_ofReal_mul] using hre

end SolidChebU
end ShellRigidity.Solid
