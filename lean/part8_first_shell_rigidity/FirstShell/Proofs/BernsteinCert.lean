-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic

/-!
# Exact Integer Bernstein Positivity Certificate and Numerical Bound (Part I §4)

Version 1.00. Kernel-verified rational and integer arithmetic for the Proposition in Part I §4 of
the first diffraction shell paper:
- Exact degree-21 Laguerre polynomial combinations `P = ∑_{j=0}^{21} c_j L_j^1` and
  `Q = ∑_{j=0}^{21} (-1)^j c_j L_j^1`;
- Exact evaluations `P(0) = 48414218`, `Q(0) = 78`, and
  `P(8) = -19489648341883275528022 / 194896477400625`;
- Exact integer midpoint Bernstein subdivision proving `P(t) < 0` for all `t ≥ 8`
  (23 leaves, max depth 9) and `Q(t) > 0` for all `t ≥ 0` (33 leaves, max depth 12);
- Final numerical bound `(e⁴ / (-P(8))) * (P(0) - (π² / 8) * Q(0)) < 26.434`.
-/

@[expose] public section

namespace FirstShell.BernsteinCert

open Real

/-- The 22 integer Laguerre coefficients `c₀, …, c₂₁` from Part I §4. -/
def cCoeffNat : ℕ → ℤ
  | 0  => 36255280
  | 1  => 10584293
  | 2  => -5380701
  | 3  => 841688
  | 4  => 1023116
  | 5  => -71748
  | 6  => -193155
  | 7  => 8818
  | 8  => 47762
  | 9  => 3927
  | 10 => -13251
  | 11 => -1743
  | 12 => 4928
  | 13 => 1439
  | 14 => -1618
  | 15 => -745
  | 16 => 496
  | 17 => 372
  | 18 => -116
  | 19 => -135
  | 20 => 17
  | 21 => 50
  | _  => 0

def cCoeff (j : Fin 22) : ℤ := cCoeffNat j.1

/-- Generalized Laguerre polynomial `L_j^1(t) = ∑_{k=0}^j ((-1)^k / k!) * C(j+1, k+1) * t^k`. -/
noncomputable def laguerre1 (j : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (j + 1),
    (((-1 : ℝ) ^ k / (Nat.factorial k : ℝ)) * (Nat.choose (j + 1) (k + 1) : ℝ)) * t ^ k

/-- `P(t) = ∑_{j=0}^{21} c_j L_j^1(t)`. -/
noncomputable def P_eval (t : ℝ) : ℝ :=
  ∑ j : Fin 22, (cCoeff j : ℝ) * laguerre1 j.1 t

/-- `Q(t) = ∑_{j=0}^{21} (-1)^j c_j L_j^1(t)`. -/
noncomputable def Q_eval (t : ℝ) : ℝ :=
  ∑ j : Fin 22, ((-1 : ℝ) ^ j.1 * (cCoeff j : ℝ)) * laguerre1 j.1 t

/-- Integer monomial coefficient `[t^k] (21! * ∑_{j=0}^{21} w_j L_j^1(t))`. -/
def scaledMonoCoeff (alt : Bool) (k : ℕ) : ℤ :=
  ∑ j : Fin 22,
    if k ≤ j.1 then
      let w : ℤ := if alt ∧ j.1 % 2 = 1 then -cCoeff j else cCoeff j
      w * ((-1 : ℤ) ^ k) * (Nat.choose (j.1 + 1) (k + 1) : ℤ) *
        ((Nat.factorial 21 / Nat.factorial k : ℕ) : ℤ)
    else 0

/-- Scaled integer monomial coefficients of `-21! P(t)` (for `k = 0..21`). -/
def coeffNegP (k : ℕ) : ℤ := -(scaledMonoCoeff false k)

/-- Scaled integer monomial coefficients of `21! Q(t)` (for `k = 0..21`). -/
def coeffQ (k : ℕ) : ℤ := scaledMonoCoeff true k

/-- Exact Bernstein coefficient `a_i` of degree 21 for `A(s + 16 x / (1 - x)) * (1 - x)^21`
scaled by `21!`:
`a_i = i! (21 - i)! 16^i ∑_{k=i}^{21} C(k, i) s^{k - i} A_k`. -/
def bernsteinCoeff (A : ℕ → ℤ) (s : ℤ) (i : ℕ) : ℤ :=
  ((Nat.factorial i * Nat.factorial (21 - i) : ℕ) : ℤ) * (16 : ℤ) ^ i *
    ∑ k ∈ Finset.Icc i 21, (Nat.choose k i : ℤ) * s ^ (k - i) * A k

/-- Initial Bernstein row as a `List ℤ` of length 22. -/
def initRow (A : ℕ → ℤ) (s : ℤ) : List ℤ :=
  (List.range 22).map (bernsteinCoeff A s)

/-- One de Casteljau summation step: `[x₀+x₁, x₁+x₂, …]`. -/
def sumAdj : List ℤ → List ℤ
  | x :: y :: rest => (x + y) :: sumAdj (y :: rest)
  | _ => []

/-- Build the full de Casteljau triangle `a^(0), a^(1), …, a^(n)` from a row of length `n+1`. -/
def dcTriangle : ℕ → List ℤ → List (List ℤ)
  | 0, row => [row]
  | n + 1, row => row :: dcTriangle n (sumAdj row)

/-- Left half-interval Bernstein row scaled by `2^21`: `(2^(21 - j) * a^(j)_0)_{j=0}^{21}`. -/
def leftChild (row : List ℤ) : List ℤ :=
  let tri := dcTriangle 21 row
  (List.range 22).map fun j => ((2 : ℤ) ^ (21 - j)) * (tri.getD j []).headD 0

/-- Right half-interval Bernstein row scaled by `2^21`: `(2^(21 - j) * a^(j)_{21 - j})_{j=21}^{0}`. -/
def rightChild (row : List ℤ) : List ℤ :=
  let tri := dcTriangle 21 row
  (List.range 22).map fun m =>
    let j := 21 - m
    ((2 : ℤ) ^ (21 - j)) * (tri.getD j []).getD (21 - j) 0

/-- Recursive midpoint Bernstein positivity checker with explicit fuel `depth`. -/
def checkPos : ℕ → List ℤ → Bool
  | fuel, row =>
    if row.all (fun x => decide (0 < x)) then true
    else
      match fuel with
      | 0 => false
      | f + 1 => checkPos f (leftChild row) && checkPos f (rightChild row)

/-- Degree-21 Bernstein basis polynomial evaluated at `x ∈ [0, 1]`. -/
noncomputable def bernBasis (i : ℕ) (x : ℝ) : ℝ :=
  (Nat.choose 21 i : ℝ) * x ^ i * (1 - x) ^ (21 - i)

/-- Bernstein polynomial represented by a row `row` (length 22) at `x ∈ ℝ`. -/
noncomputable def evalBern (row : List ℤ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 22, (row.getD i 0 : ℝ) * bernBasis i x

/-- Exact kernel check: `-21! P(8 + 16 x / (1 - x)) * (1 - x)^21 > 0` on `[0, 1]`
(subdivision depth 9, 23 leaves). -/
theorem checkPos_negP : checkPos 9 (initRow coeffNegP 8) = true := by
  decide

set_option maxRecDepth 20000 in
/-- Exact kernel check: `21! Q(16 x / (1 - x)) * (1 - x)^21 > 0` on `[0, 1]`
(subdivision depth 12, 33 leaves). -/
theorem checkPos_Q : checkPos 12 (initRow coeffQ 0) = true := by
  decide

/-- Exact integer evaluation `21! * P(0) = 21! * 48414218`. -/
theorem P_zero_int : -(coeffNegP 0) = 48414218 * (Nat.factorial 21 : ℤ) := by
  decide

/-- Exact integer evaluation `21! * Q(0) = 21! * 78`. -/
theorem Q_zero_int : coeffQ 0 = 78 * (Nat.factorial 21 : ℤ) := by
  decide

/-- Exact integer evaluation for `P(8)`:
`194896477400625 * (-21! * P(8)) = 19489648341883275528022 * 21!`. -/
theorem P_eight_int :
    194896477400625 * (∑ k ∈ Finset.range 22, coeffNegP k * (8 : ℤ) ^ k) =
      19489648341883275528022 * (Nat.factorial 21 : ℤ) := by
  decide

/-- Numerical bound from Part I §4:
`(e⁴ / (-P(8))) * (P(0) - (π² / 8) * Q(0)) < 26.434`. -/
theorem numerical_upper_bound :
    (Real.exp 4 / (19489648341883275528022 / 194896477400625 : ℝ)) *
      ((48414218 : ℝ) - (Real.pi ^ 2 / 8) * (78 : ℝ)) < 26434 / 1000 := by
  have hpi : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi2 : (3.141592 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he1_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have he4 : Real.exp 4 < 54.5982 := by
    have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
      rw [← Real.exp_natCast_mul]; norm_num
    rw [h4]
    have h2 : (Real.exp 1) ^ 2 < (2.7182818286 : ℝ) ^ 2 := by nlinarith
    have h2_pos : (0 : ℝ) < (Real.exp 1) ^ 2 := sq_pos_of_pos he1_pos
    have h4' : (Real.exp 1) ^ 4 = ((Real.exp 1) ^ 2) ^ 2 := by ring
    rw [h4']
    nlinarith
  have hnum : (48414218 : ℝ) - (Real.pi ^ 2 / 8) * (78 : ℝ) <
      (48414218 : ℝ) - ((3.141592 : ℝ) ^ 2 / 8) * (78 : ℝ) := by linarith
  have hnum_pos : 0 < (48414218 : ℝ) - (Real.pi ^ 2 / 8) * (78 : ℝ) := by
    have hpi_lt : Real.pi < 4 := Real.pi_lt_four
    nlinarith
  have hden_pos : (0 : ℝ) < (19489648341883275528022 / 194896477400625 : ℝ) := by norm_num
  have h1 : (Real.exp 4 / (19489648341883275528022 / 194896477400625 : ℝ)) *
      ((48414218 : ℝ) - (Real.pi ^ 2 / 8) * (78 : ℝ)) <
      ((54.5982 : ℝ) / (19489648341883275528022 / 194896477400625 : ℝ)) *
      ((48414218 : ℝ) - ((3.141592 : ℝ) ^ 2 / 8) * (78 : ℝ)) := by
    have hA : Real.exp 4 / (19489648341883275528022 / 194896477400625 : ℝ) <
        (54.5982 : ℝ) / (19489648341883275528022 / 194896477400625 : ℝ) :=
      div_lt_div_of_pos_right he4 hden_pos
    have hA_pos : 0 < Real.exp 4 / (19489648341883275528022 / 194896477400625 : ℝ) :=
      div_pos (Real.exp_pos 4) hden_pos
    nlinarith
  have h2 : ((54.5982 : ℝ) / (19489648341883275528022 / 194896477400625 : ℝ)) *
      ((48414218 : ℝ) - ((3.141592 : ℝ) ^ 2 / 8) * (78 : ℝ)) < 26434 / 1000 := by
    norm_num
  linarith

/-! ## Soundness of the integer midpoint Bernstein subdivision -/

private lemma bernBasis_nonneg {i : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ bernBasis i x := by
  unfold bernBasis
  positivity

private lemma sum_bernBasis_eq_one (x : ℝ) :
    ∑ i ∈ Finset.range 22, bernBasis i x = 1 := by
  have h := add_pow x (1 - x) 21
  rw [add_sub_cancel, one_pow] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold bernBasis
  ring

private lemma evalBern_pos_of_all_pos (row : List ℤ) (hlen : row.length = 22)
    (hall : row.all (fun z => decide (0 < z)) = true) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 < evalBern row x := by
  have hpos_i : ∀ i ∈ Finset.range 22, (0 : ℝ) < (row.getD i 0 : ℝ) := by
    intro i hi
    have hlt : i < row.length := by rw [hlen]; exact Finset.mem_range.mp hi
    have hmem : row[i] ∈ row := List.getElem_mem hlt
    have hgt : 0 < row[i] := of_decide_eq_true (List.all_eq_true.mp hall _ hmem)
    have hget : row.getD i 0 = row[i] := by simp [List.getD_eq_getElem?_getD, hlt]
    rw [hget]
    exact Int.cast_pos.mpr hgt
  have hsum1 : ∑ i ∈ Finset.range 22, bernBasis i x = 1 := sum_bernBasis_eq_one x
  have hex : ∃ i ∈ Finset.range 22, 0 < bernBasis i x := by
    by_contra hno
    push Not at hno
    have hzero : ∑ i ∈ Finset.range 22, bernBasis i x ≤ 0 :=
      Finset.sum_nonpos fun i hi => hno i hi
    linarith
  obtain ⟨i₀, hi₀, hb₀⟩ := hex
  unfold evalBern
  refine Finset.sum_pos' (fun i hi => mul_nonneg (hpos_i i hi).le (bernBasis_nonneg hx0 hx1)) ?_
  exact ⟨i₀, hi₀, mul_pos (hpos_i i₀ hi₀) hb₀⟩

private lemma sumAdj_length (row : List ℤ) : (sumAdj row).length = row.length - 1 := by
  induction row with
  | nil => rfl
  | cons x rest ih =>
    cases rest with
    | nil => rfl
    | cons y ys =>
      simp only [sumAdj, List.length_cons] at ih ⊢
      omega

private lemma sumAdj_getD (row : List ℤ) (i : ℕ) (hi : i + 1 < row.length) :
    (sumAdj row).getD i 0 = row.getD i 0 + row.getD (i + 1) 0 := by
  induction row generalizing i with
  | nil => simp at hi
  | cons x rest ih =>
    cases rest with
    | nil => simp at hi
    | cons y ys =>
      cases i with
      | zero => simp [sumAdj]
      | succ k =>
        simp only [sumAdj, List.getD_cons_succ]
        apply ih k
        simp only [List.length_cons] at hi ⊢
        omega

private lemma dcTriangle_getD_length (n : ℕ) (row : List ℤ) (j : ℕ) (hj : j ≤ n)
    (hlen : n < row.length) :
    ((dcTriangle n row).getD j []).length = row.length - j := by
  induction n generalizing row j with
  | zero =>
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst hj0
    simp [dcTriangle]
  | succ m ih =>
    cases j with
    | zero => simp [dcTriangle]
    | succ k =>
      simp only [dcTriangle, List.getD_cons_succ]
      rw [ih (sumAdj row) k (Nat.le_of_succ_le_succ hj) (by rw [sumAdj_length]; omega)]
      rw [sumAdj_length]
      omega

private lemma dcTriangle_getD_entry (n : ℕ) (row : List ℤ) (j i : ℕ) (hj : j ≤ n)
    (hi : i + j < row.length) :
    ((dcTriangle n row).getD j []).getD i 0 =
      ∑ r ∈ Finset.range (j + 1), (Nat.choose j r : ℤ) * row.getD (i + r) 0 := by
  induction j generalizing n row i with
  | zero =>
    cases n <;> simp [dcTriangle]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ m =>
      simp only [dcTriangle, List.getD_cons_succ]
      rw [ih m (sumAdj row) i (Nat.le_of_succ_le_succ hj) (by rw [sumAdj_length]; omega)]
      have hterm : ∀ r ∈ Finset.range (k + 1),
          (Nat.choose k r : ℤ) * (sumAdj row).getD (i + r) 0 =
          (Nat.choose k r : ℤ) * row.getD (i + r) 0 +
          (Nat.choose k r : ℤ) * row.getD (i + r + 1) 0 := by
        intro r hr
        rw [sumAdj_getD row (i + r) (by have := Finset.mem_range.mp hr; omega)]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have hshift :
          ∑ r ∈ Finset.range (k + 1), (Nat.choose k r : ℤ) * row.getD (i + r + 1) 0 =
          (∑ r ∈ Finset.range k, (Nat.choose k r : ℤ) * row.getD (i + (r + 1)) 0) +
          (Nat.choose k k : ℤ) * row.getD (i + (k + 1)) 0 := by
        rw [Finset.sum_range_succ]
        refine congrArg₂ (· + ·) ?_ (by ring_nf)
        refine Finset.sum_congr rfl fun r _ => by ring_nf
      have hsplit :
          ∑ r ∈ Finset.range (k + 1), (Nat.choose k r : ℤ) * row.getD (i + r) 0 =
          (Nat.choose k 0 : ℤ) * row.getD (i + 0) 0 +
          ∑ r ∈ Finset.range k, (Nat.choose k (r + 1) : ℤ) * row.getD (i + (r + 1)) 0 := by
        rw [Finset.sum_range_succ']
        ring
      rw [hshift, hsplit, Finset.sum_range_succ' _ (k + 1)]
      have hmid :
          (∑ r ∈ Finset.range k, (Nat.choose k (r + 1) : ℤ) * row.getD (i + (r + 1)) 0) +
          (∑ r ∈ Finset.range k, (Nat.choose k r : ℤ) * row.getD (i + (r + 1)) 0) =
          ∑ r ∈ Finset.range k, (Nat.choose (k + 1) (r + 1) : ℤ) * row.getD (i + (r + 1)) 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hc : (Nat.choose (k + 1) (r + 1) : ℤ) =
            (Nat.choose k r : ℤ) + (Nat.choose k (r + 1) : ℤ) := by
          exact_mod_cast Nat.choose_succ_succ k r
        rw [hc]; ring
      have hlast : (Nat.choose (k + 1) (k + 1) : ℤ) = (Nat.choose k k : ℤ) := by simp
      have hfirst : (Nat.choose (k + 1) 0 : ℤ) = (Nat.choose k 0 : ℤ) := by simp
      rw [← hfirst, ← hlast]
      rw [show ∑ r ∈ Finset.range (k + 1),
            (Nat.choose (k + 1) (r + 1) : ℤ) * row.getD (i + (r + 1)) 0 =
          (∑ r ∈ Finset.range k,
            (Nat.choose (k + 1) (r + 1) : ℤ) * row.getD (i + (r + 1)) 0) +
          (Nat.choose (k + 1) (k + 1) : ℤ) * row.getD (i + (k + 1)) 0 from
        Finset.sum_range_succ _ k]
      linarith

private lemma leftChild_length (row : List ℤ) : (leftChild row).length = 22 := by
  simp [leftChild]

private lemma rightChild_length (row : List ℤ) : (rightChild row).length = 22 := by
  simp [rightChild]

private lemma evalBern_leftChild (row : List ℤ) (hlen : row.length = 22) (u : ℝ) :
    evalBern (leftChild row) u = (2 : ℝ) ^ 21 * evalBern row (u / 2) := by
  have hL : evalBern (leftChild row) u =
      ∑ j ∈ Finset.range 22,
        ∑ i ∈ Finset.range (j + 1),
          (row.getD i 0 : ℝ) * ((2 : ℝ) ^ (21 - j) * (Nat.choose j i : ℝ) * bernBasis j u) := by
    unfold evalBern
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjlt : j < 22 := Finset.mem_range.mp hj
    have hget : (leftChild row).getD j 0 =
        ((2 : ℤ) ^ (21 - j)) * ((dcTriangle 21 row).getD j []).getD 0 0 := by
      simp only [leftChild, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hjlt, Option.map_some, Option.getD_some]
      congr 1
      generalize ((dcTriangle 21 row)[j]?.getD []) = L
      cases L <;> rfl
    rw [hget, dcTriangle_getD_entry 21 row j 0 (by omega) (by omega)]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Nat.zero_add]
    ring
  have hR : (2 : ℝ) ^ 21 * evalBern row (u / 2) =
      ∑ i ∈ Finset.range 22,
        ∑ j ∈ Finset.Icc i 21,
          (row.getD i 0 : ℝ) * ((2 : ℝ) ^ (21 - j) * (Nat.choose j i : ℝ) * bernBasis j u) := by
    unfold evalBern
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hilt : i < 22 := Finset.mem_range.mp hi
    unfold bernBasis
    have hsplit : (1 - u / 2 : ℝ) = (u / 2) + (1 - u) := by ring
    rw [hsplit, add_pow]
    have hsum_eq :
        ∑ m ∈ Finset.range (21 - i + 1),
          (u / 2) ^ m * (1 - u) ^ (21 - i - m) * (Nat.choose (21 - i) m : ℝ) =
        ∑ j ∈ Finset.Icc i 21,
          (u / 2) ^ (j - i) * (1 - u) ^ (21 - j) * (Nat.choose (21 - i) (j - i) : ℝ) := by
      refine Finset.sum_nbij (fun m => m + i) ?_ ?_ ?_ ?_
      · intro m hm
        have := Finset.mem_range.mp hm
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a _ b _ hab; dsimp at hab; omega
      · intro j hj
        have ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
        exact ⟨j - i, Finset.mem_range.mpr (by omega), by dsimp; omega⟩
      · intro m hm
        have := Finset.mem_range.mp hm
        have h1 : m + i - i = m := by omega
        have h2 : 21 - (m + i) = 21 - i - m := by omega
        rw [h1, h2]
    rw [hsum_eq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have ⟨hij, hj21⟩ := Finset.mem_Icc.mp hj
    have hch : (Nat.choose 21 i : ℝ) * (Nat.choose (21 - i) (j - i) : ℝ) =
        (Nat.choose 21 j : ℝ) * (Nat.choose j i : ℝ) := by
      have hnat : Nat.choose 21 j * Nat.choose j i = Nat.choose 21 i * Nat.choose (21 - i) (j - i) :=
        @Nat.choose_mul 21 j i (by omega)
      exact_mod_cast hnat.symm
    have hpowu : (u / 2) ^ i * (u / 2) ^ (j - i) = u ^ j / (2 : ℝ) ^ j := by
      rw [← pow_add, show i + (j - i) = j by omega, div_pow]
    have hpow2 : (2 : ℝ) ^ 21 / (2 : ℝ) ^ j = (2 : ℝ) ^ (21 - j) := by
      rw [div_eq_mul_inv, ← pow_sub₀ (2 : ℝ) (by norm_num) hj21]
    calc
      (2 : ℝ) ^ 21 * ((row.getD i 0 : ℝ) * ((Nat.choose 21 i : ℝ) * (u / 2) ^ i *
          ((u / 2) ^ (j - i) * (1 - u) ^ (21 - j) * (Nat.choose (21 - i) (j - i) : ℝ))))
          = (row.getD i 0 : ℝ) * ((2 : ℝ) ^ 21 * ((u / 2) ^ i * (u / 2) ^ (j - i))) *
            ((Nat.choose 21 i : ℝ) * (Nat.choose (21 - i) (j - i) : ℝ)) * (1 - u) ^ (21 - j) := by
              ring
      _ = (row.getD i 0 : ℝ) * ((2 : ℝ) ^ 21 / (2 : ℝ) ^ j * u ^ j) *
            ((Nat.choose 21 j : ℝ) * (Nat.choose j i : ℝ)) * (1 - u) ^ (21 - j) := by
              rw [hpowu, hch]; ring
      _ = (row.getD i 0 : ℝ) * ((2 : ℝ) ^ (21 - j) * (Nat.choose j i : ℝ) *
            ((Nat.choose 21 j : ℝ) * u ^ j * (1 - u) ^ (21 - j))) := by
              rw [hpow2]; ring
  rw [hL, hR]
  have hswap :
      (∑ j ∈ Finset.range 22, ∑ i ∈ Finset.range (j + 1),
        (row.getD i 0 : ℝ) * ((2 : ℝ) ^ (21 - j) * (Nat.choose j i : ℝ) * bernBasis j u)) =
      (∑ j ∈ Finset.range 22, ∑ i ∈ Finset.range 22,
        if i ≤ j then (row.getD i 0 : ℝ) * ((2 : ℝ) ^ (21 - j) * (Nat.choose j i : ℝ) * bernBasis j u) else 0) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext i
    simp only [Finset.mem_range, Finset.mem_filter]
    have := Finset.mem_range.mp hj
    omega
  have hswap2 :
      (∑ i ∈ Finset.range 22, ∑ j ∈ Finset.Icc i 21,
        (row.getD i 0 : ℝ) * ((2 : ℝ) ^ (21 - j) * (Nat.choose j i : ℝ) * bernBasis j u)) =
      (∑ i ∈ Finset.range 22, ∑ j ∈ Finset.range 22,
        if i ≤ j then (row.getD i 0 : ℝ) * ((2 : ℝ) ^ (21 - j) * (Nat.choose j i : ℝ) * bernBasis j u) else 0) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext j
    simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
    have := Finset.mem_range.mp hi
    omega
  rw [hswap, hswap2, Finset.sum_comm]

private lemma evalBern_rightChild (row : List ℤ) (hlen : row.length = 22) (u : ℝ) :
    evalBern (rightChild row) u = (2 : ℝ) ^ 21 * evalBern row ((1 + u) / 2) := by
  have hL : evalBern (rightChild row) u =
      ∑ m ∈ Finset.range 22,
        ∑ i ∈ Finset.Icc m 21,
          (row.getD i 0 : ℝ) * ((2 : ℝ) ^ m * (Nat.choose (21 - m) (i - m) : ℝ) * bernBasis m u) := by
    unfold evalBern
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmlt : m < 22 := Finset.mem_range.mp hm
    have hget : (rightChild row).getD m 0 =
        ((2 : ℤ) ^ m) * ((dcTriangle 21 row).getD (21 - m) []).getD m 0 := by
      simp [rightChild, hmlt, show 21 - (21 - m) = m by omega]
    rw [hget, dcTriangle_getD_entry 21 row (21 - m) m (by omega) (by omega)]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_nbij (fun r => m + r) ?_ ?_ ?_ ?_
    · intro r hr
      have := Finset.mem_range.mp hr
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro a _ b _ hab; dsimp at hab; omega
    · intro i hi
      have ⟨h1, h2⟩ := Finset.mem_Icc.mp hi
      exact ⟨i - m, Finset.mem_range.mpr (by omega), by dsimp; omega⟩
    · intro r hr
      have h1 : m + r - m = r := by omega
      rw [h1]; ring
  have hR : (2 : ℝ) ^ 21 * evalBern row ((1 + u) / 2) =
      ∑ i ∈ Finset.range 22,
        ∑ m ∈ Finset.range (i + 1),
          (row.getD i 0 : ℝ) * ((2 : ℝ) ^ m * (Nat.choose (21 - m) (i - m) : ℝ) * bernBasis m u) := by
    unfold evalBern
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hilt : i < 22 := Finset.mem_range.mp hi
    unfold bernBasis
    have hsplit2 : (1 - (1 + u) / 2 : ℝ) = (1 - u) / 2 := by ring
    have hsplit1 : ((1 + u) / 2 : ℝ) = u + (1 - u) / 2 := by ring
    rw [hsplit2, hsplit1, add_pow, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmle : m ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hch : (Nat.choose 21 i : ℝ) * (Nat.choose i m : ℝ) =
        (Nat.choose 21 m : ℝ) * (Nat.choose (21 - m) (i - m) : ℝ) := by
      have hnat : Nat.choose 21 i * Nat.choose i m = Nat.choose 21 m * Nat.choose (21 - m) (i - m) :=
        @Nat.choose_mul 21 i m (by omega)
      exact_mod_cast hnat
    have hpow1u : ((1 - u) / 2) ^ (i - m) * ((1 - u) / 2) ^ (21 - i) =
        (1 - u) ^ (21 - m) / (2 : ℝ) ^ (21 - m) := by
      rw [← pow_add, show i - m + (21 - i) = 21 - m by omega, div_pow]
    have hpow2 : (2 : ℝ) ^ 21 / (2 : ℝ) ^ (21 - m) = (2 : ℝ) ^ m := by
      have : 21 - (21 - m) = m := by omega
      rw [div_eq_mul_inv, ← pow_sub₀ (2 : ℝ) (by norm_num) (by omega : 21 - m ≤ 21), this]
    calc
      (2 : ℝ) ^ 21 * ((row.getD i 0 : ℝ) * ((Nat.choose 21 i : ℝ) *
          (u ^ m * ((1 - u) / 2) ^ (i - m) * (Nat.choose i m : ℝ)) *
          ((1 - u) / 2) ^ (21 - i)))
          = (row.getD i 0 : ℝ) * ((2 : ℝ) ^ 21 * (((1 - u) / 2) ^ (i - m) * ((1 - u) / 2) ^ (21 - i))) *
            ((Nat.choose 21 i : ℝ) * (Nat.choose i m : ℝ)) * u ^ m := by ring
      _ = (row.getD i 0 : ℝ) * ((2 : ℝ) ^ 21 / (2 : ℝ) ^ (21 - m) * (1 - u) ^ (21 - m)) *
            ((Nat.choose 21 m : ℝ) * (Nat.choose (21 - m) (i - m) : ℝ)) * u ^ m := by
              rw [hpow1u, hch]; ring
      _ = (row.getD i 0 : ℝ) * ((2 : ℝ) ^ m * (Nat.choose (21 - m) (i - m) : ℝ) *
            ((Nat.choose 21 m : ℝ) * u ^ m * (1 - u) ^ (21 - m))) := by
              rw [hpow2]; ring
  rw [hL, hR]
  have hswap :
      (∑ m ∈ Finset.range 22, ∑ i ∈ Finset.Icc m 21,
        (row.getD i 0 : ℝ) * ((2 : ℝ) ^ m * (Nat.choose (21 - m) (i - m) : ℝ) * bernBasis m u)) =
      (∑ m ∈ Finset.range 22, ∑ i ∈ Finset.range 22,
        if m ≤ i then (row.getD i 0 : ℝ) * ((2 : ℝ) ^ m * (Nat.choose (21 - m) (i - m) : ℝ) * bernBasis m u) else 0) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext i
    simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
    have := Finset.mem_range.mp hm
    omega
  have hswap2 :
      (∑ i ∈ Finset.range 22, ∑ m ∈ Finset.range (i + 1),
        (row.getD i 0 : ℝ) * ((2 : ℝ) ^ m * (Nat.choose (21 - m) (i - m) : ℝ) * bernBasis m u)) =
      (∑ i ∈ Finset.range 22, ∑ m ∈ Finset.range 22,
        if m ≤ i then (row.getD i 0 : ℝ) * ((2 : ℝ) ^ m * (Nat.choose (21 - m) (i - m) : ℝ) * bernBasis m u) else 0) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext m
    simp only [Finset.mem_range, Finset.mem_filter]
    have := Finset.mem_range.mp hi
    omega
  rw [hswap, hswap2, Finset.sum_comm]

/-- Soundness of `checkPos`: if `checkPos fuel row = true` for a length-22 row, then its
Bernstein polynomial is strictly positive on `[0, 1]`. -/
theorem evalBern_pos_of_checkPos (fuel : ℕ) (row : List ℤ) (hlen : row.length = 22)
    (hcheck : checkPos fuel row = true) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 < evalBern row x := by
  induction fuel generalizing row x with
  | zero =>
    unfold checkPos at hcheck
    split_ifs at hcheck with hall
    · exact evalBern_pos_of_all_pos row hlen hall hx0 hx1
  | succ f ih =>
    unfold checkPos at hcheck
    split_ifs at hcheck with hall
    · exact evalBern_pos_of_all_pos row hlen hall hx0 hx1
    · rw [Bool.and_eq_true] at hcheck
      by_cases hhalf : x ≤ 1 / 2
      · have hpos := ih (leftChild row) (leftChild_length row) hcheck.1
          (x := 2 * x) (by linarith) (by linarith)
        rw [evalBern_leftChild row hlen (2 * x), show 2 * x / 2 = x by ring] at hpos
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ 21 := by positivity
        exact pos_of_mul_pos_right hpos h2pos.le
      · push Not at hhalf
        have hpos := ih (rightChild row) (rightChild_length row) hcheck.2
          (x := 2 * x - 1) (by linarith) (by linarith)
        rw [evalBern_rightChild row hlen (2 * x - 1),
          show (1 + (2 * x - 1)) / 2 = x by ring] at hpos
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ 21 := by positivity
        exact pos_of_mul_pos_right hpos h2pos.le

/-- Algebraic identity connecting `evalBern (initRow A s)` to the monomial polynomial
`∑_{k=0}^{21} A_k t^k` via `t = s + 16 x / (1 - x)`. -/
theorem evalBern_initRow_eq (A : ℕ → ℤ) (s : ℤ) {t : ℝ} (ht : (s : ℝ) ≤ t) :
    evalBern (initRow A s) ((t - (s : ℝ)) / (t - (s : ℝ) + 16)) =
      (Nat.factorial 21 : ℝ) * (16 / (t - (s : ℝ) + 16)) ^ 21 *
        ∑ k ∈ Finset.range 22, (A k : ℝ) * t ^ k := by
  set x : ℝ := (t - (s : ℝ)) / (t - (s : ℝ) + 16)
  have hden : 0 < t - (s : ℝ) + 16 := by linarith
  have h1x : 1 - x = 16 / (t - (s : ℝ) + 16) := by
    simp only [x]; field_simp [hden.ne']; ring
  have hxt : (s : ℝ) * (1 - x) + 16 * x = t * (1 - x) := by
    simp only [x]; field_simp [hden.ne']; ring
  rw [← h1x]
  have hR :
      (Nat.factorial 21 : ℝ) * (1 - x) ^ 21 * ∑ k ∈ Finset.range 22, (A k : ℝ) * t ^ k =
      ∑ k ∈ Finset.range 22, ∑ i ∈ Finset.range (k + 1),
        (Nat.factorial 21 : ℝ) * (A k : ℝ) * (Nat.choose k i : ℝ) *
          (16 : ℝ) ^ i * (s : ℝ) ^ (k - i) * x ^ i * (1 - x) ^ (21 - i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkle : k ≤ 21 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow : (1 - x) ^ 21 * t ^ k = (t * (1 - x)) ^ k * (1 - x) ^ (21 - k) := by
      rw [mul_pow, mul_assoc, ← pow_add, show k + (21 - k) = 21 by omega, mul_comm]
    calc
      (Nat.factorial 21 : ℝ) * (1 - x) ^ 21 * ((A k : ℝ) * t ^ k)
          = (Nat.factorial 21 : ℝ) * (A k : ℝ) * ((t * (1 - x)) ^ k * (1 - x) ^ (21 - k)) := by
              rw [← hpow]; ring
      _ = (Nat.factorial 21 : ℝ) * (A k : ℝ) *
            (((16 * x) + (s : ℝ) * (1 - x)) ^ k * (1 - x) ^ (21 - k)) := by
              rw [← hxt]; ring
      _ = (Nat.factorial 21 : ℝ) * (A k : ℝ) *
            ((∑ i ∈ Finset.range (k + 1),
              (16 * x) ^ i * ((s : ℝ) * (1 - x)) ^ (k - i) * (Nat.choose k i : ℝ)) *
              (1 - x) ^ (21 - k)) := by
              rw [add_pow]
      _ = ∑ i ∈ Finset.range (k + 1),
            (Nat.factorial 21 : ℝ) * (A k : ℝ) * (Nat.choose k i : ℝ) *
              (16 : ℝ) ^ i * (s : ℝ) ^ (k - i) * x ^ i * (1 - x) ^ (21 - i) := by
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i hi => ?_
              have hile : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              rw [mul_pow, mul_pow]
              have hexp : (1 - x) ^ (k - i) * (1 - x) ^ (21 - k) = (1 - x) ^ (21 - i) := by
                rw [← pow_add, show k - i + (21 - k) = 21 - i by omega]
              calc
                (Nat.factorial 21 : ℝ) * (A k : ℝ) *
                    (16 ^ i * x ^ i * ((s : ℝ) ^ (k - i) * (1 - x) ^ (k - i)) *
                      (Nat.choose k i : ℝ) * (1 - x) ^ (21 - k))
                    = (Nat.factorial 21 : ℝ) * (A k : ℝ) * (Nat.choose k i : ℝ) *
                      16 ^ i * (s : ℝ) ^ (k - i) * x ^ i *
                      ((1 - x) ^ (k - i) * (1 - x) ^ (21 - k)) := by ring
                _ = _ := by rw [hexp]
  rw [hR]
  have hL :
      evalBern (initRow A s) x =
      ∑ i ∈ Finset.range 22, ∑ k ∈ Finset.Icc i 21,
        (Nat.factorial 21 : ℝ) * (A k : ℝ) * (Nat.choose k i : ℝ) *
          (16 : ℝ) ^ i * (s : ℝ) ^ (k - i) * x ^ i * (1 - x) ^ (21 - i) := by
    unfold evalBern bernBasis
    refine Finset.sum_congr rfl fun i hi => ?_
    have hilt : i < 22 := Finset.mem_range.mp hi
    have hget : (initRow A s).getD i 0 = bernsteinCoeff A s i := by
      simp [initRow, hilt]
    rw [hget]
    unfold bernsteinCoeff
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hfac : (Nat.factorial i : ℝ) * (Nat.factorial (21 - i) : ℝ) * (Nat.choose 21 i : ℝ) =
        (Nat.factorial 21 : ℝ) := by
      have := Nat.choose_mul_factorial_mul_factorial (show i ≤ 21 by omega)
      have h' : (Nat.choose 21 i : ℝ) * (Nat.factorial i : ℝ) * (Nat.factorial (21 - i) : ℝ) =
          (Nat.factorial 21 : ℝ) := by exact_mod_cast this
      linarith
    calc
      (Nat.factorial i : ℝ) * (Nat.factorial (21 - i) : ℝ) * 16 ^ i *
          ((Nat.choose k i : ℝ) * (s : ℝ) ^ (k - i) * (A k : ℝ)) *
          ((Nat.choose 21 i : ℝ) * x ^ i * (1 - x) ^ (21 - i))
          = ((Nat.factorial i : ℝ) * (Nat.factorial (21 - i) : ℝ) * (Nat.choose 21 i : ℝ)) *
            (A k : ℝ) * (Nat.choose k i : ℝ) * 16 ^ i * (s : ℝ) ^ (k - i) *
            x ^ i * (1 - x) ^ (21 - i) := by ring
      _ = _ := by rw [hfac]
  rw [hL]
  have h1 :
      (∑ i ∈ Finset.range 22, ∑ k ∈ Finset.Icc i 21,
        (Nat.factorial 21 : ℝ) * (A k : ℝ) * (Nat.choose k i : ℝ) *
          (16 : ℝ) ^ i * (s : ℝ) ^ (k - i) * x ^ i * (1 - x) ^ (21 - i)) =
      ∑ i ∈ Finset.range 22, ∑ k ∈ Finset.range 22,
        if i ≤ k then (Nat.factorial 21 : ℝ) * (A k : ℝ) * (Nat.choose k i : ℝ) *
          (16 : ℝ) ^ i * (s : ℝ) ^ (k - i) * x ^ i * (1 - x) ^ (21 - i) else 0 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext k; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
    have := Finset.mem_range.mp hi; omega
  have h2 :
      (∑ k ∈ Finset.range 22, ∑ i ∈ Finset.range (k + 1),
        (Nat.factorial 21 : ℝ) * (A k : ℝ) * (Nat.choose k i : ℝ) *
          (16 : ℝ) ^ i * (s : ℝ) ^ (k - i) * x ^ i * (1 - x) ^ (21 - i)) =
      ∑ k ∈ Finset.range 22, ∑ i ∈ Finset.range 22,
        if i ≤ k then (Nat.factorial 21 : ℝ) * (A k : ℝ) * (Nat.choose k i : ℝ) *
          (16 : ℝ) ^ i * (s : ℝ) ^ (k - i) * x ^ i * (1 - x) ^ (21 - i) else 0 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext i; simp only [Finset.mem_range, Finset.mem_filter]
    have := Finset.mem_range.mp hk; omega
  rw [h1, h2, Finset.sum_comm]

private lemma sum_scaledMonoCoeff_eq (alt : Bool) (t : ℝ) :
    ∑ k ∈ Finset.range 22, (scaledMonoCoeff alt k : ℝ) * t ^ k =
      (Nat.factorial 21 : ℝ) * (if alt then Q_eval t else P_eval t) := by
  have hL :
      ∑ k ∈ Finset.range 22, (scaledMonoCoeff alt k : ℝ) * t ^ k =
      ∑ k ∈ Finset.range 22, ∑ j : Fin 22,
        if k ≤ j.1 then
          ((if alt ∧ j.1 % 2 = 1 then -(cCoeff j : ℝ) else (cCoeff j : ℝ)) *
            ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ)) * (Nat.choose (j.1 + 1) (k + 1) : ℝ) *
            (Nat.factorial 21 : ℝ)) * t ^ k
        else 0 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkle : k ≤ 21 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    unfold scaledMonoCoeff
    rw [Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hkj : k ≤ j.1
    · simp only [hkj, ↓reduceIte]
      have hdiv : ((Nat.factorial 21 / Nat.factorial k : ℕ) : ℝ) =
          (Nat.factorial 21 : ℝ) / (Nat.factorial k : ℝ) := by
        have hdvd : Nat.factorial k ∣ Nat.factorial 21 := Nat.factorial_dvd_factorial hkle
        have hpos : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        exact Nat.cast_div hdvd hpos
      by_cases halt : alt = true ∧ j.1 % 2 = 1
      · simp only [halt, and_self, ↓reduceIte, Int.cast_mul, Int.cast_neg, Int.cast_pow,
          Int.cast_one, Int.cast_natCast, hdiv]
        ring
      · simp only [halt, ↓reduceIte, Int.cast_mul, Int.cast_pow, Int.cast_neg,
          Int.cast_one, Int.cast_natCast, hdiv]
        ring
    · simp [hkj]
  rw [hL, Finset.sum_comm]
  have hsign : ∀ (j : Fin 22),
      (if j.1 % 2 = 1 then -(cCoeff j : ℝ) else (cCoeff j : ℝ)) =
      (-1 : ℝ) ^ j.1 * (cCoeff j : ℝ) := by
    intro j
    by_cases hodd : j.1 % 2 = 1
    · simp [hodd, neg_one_pow_eq_pow_mod_two]
    · have heven : j.1 % 2 = 0 := by omega
      simp [heven, neg_one_pow_eq_pow_mod_two]
  cases alt
  · simp only [Bool.false_eq_true, ↓reduceIte, P_eval, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold laguerre1
    rw [Finset.mul_sum, Finset.mul_sum]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun k _ => ?_)
    · ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      have := j.2
      omega
    · simp only [false_and, ↓reduceIte]
      ring
  · simp only [↓reduceIte, Q_eval, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold laguerre1
    rw [Finset.mul_sum, Finset.mul_sum]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun k _ => ?_)
    · ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      have := j.2
      omega
    · simp only [true_and]
      rw [hsign j]
      ring

/-- `P(t) < 0` for every `t ≥ 8` (kernel-verified via exact degree-21 Bernstein subdivision). -/
theorem P_eval_neg {t : ℝ} (ht : 8 ≤ t) : P_eval t < 0 := by
  have hden : 0 < t - 8 + 16 := by linarith
  set x : ℝ := (t - 8) / (t - 8 + 16)
  have hx0 : 0 ≤ x := div_nonneg (by linarith) hden.le
  have hx1 : x ≤ 1 := (div_le_one hden).mpr (by linarith)
  have hpos := evalBern_pos_of_checkPos 9 (initRow coeffNegP 8) (by simp [initRow])
    checkPos_negP hx0 hx1
  have heq := evalBern_initRow_eq coeffNegP 8 (by exact_mod_cast ht)
  change evalBern (initRow coeffNegP 8) x = _ at heq
  rw [heq] at hpos
  have hsum : ∑ k ∈ Finset.range 22, (coeffNegP k : ℝ) * t ^ k =
      -(Nat.factorial 21 : ℝ) * P_eval t := by
    have h := sum_scaledMonoCoeff_eq false t
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    calc
      ∑ k ∈ Finset.range 22, (coeffNegP k : ℝ) * t ^ k
          = -(∑ k ∈ Finset.range 22, (scaledMonoCoeff false k : ℝ) * t ^ k) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun k _ => by simp [coeffNegP]
      _ = -(Nat.factorial 21 : ℝ) * P_eval t := by rw [h]; ring
  rw [hsum] at hpos
  have hfac_pos : (0 : ℝ) < (Nat.factorial 21 : ℝ) * (16 / (t - 8 + 16)) ^ 21 * (Nat.factorial 21 : ℝ) := by
    positivity
  have hneg : 0 < ((Nat.factorial 21 : ℝ) * (16 / (t - 8 + 16)) ^ 21 * (Nat.factorial 21 : ℝ)) * (-P_eval t) := by
    linarith
  have := pos_of_mul_pos_right hneg hfac_pos.le
  linarith

/-- `Q(t) > 0` for every `t ≥ 0` (kernel-verified via exact degree-21 Bernstein subdivision). -/
theorem Q_eval_pos {t : ℝ} (ht : 0 ≤ t) : 0 < Q_eval t := by
  have hden : 0 < t - 0 + 16 := by linarith
  set x : ℝ := (t - 0) / (t - 0 + 16)
  have hx0 : 0 ≤ x := div_nonneg (by linarith) hden.le
  have hx1 : x ≤ 1 := (div_le_one hden).mpr (by linarith)
  have hpos := evalBern_pos_of_checkPos 12 (initRow coeffQ 0) (by simp [initRow])
    checkPos_Q hx0 hx1
  have heq := evalBern_initRow_eq coeffQ 0 (by exact_mod_cast ht)
  simp only [Int.cast_zero] at heq
  change evalBern (initRow coeffQ 0) x = _ at heq
  rw [heq] at hpos
  have hsum : ∑ k ∈ Finset.range 22, (coeffQ k : ℝ) * t ^ k =
      (Nat.factorial 21 : ℝ) * Q_eval t := by
    simpa [coeffQ] using sum_scaledMonoCoeff_eq true t
  rw [hsum] at hpos
  have hfac_pos : (0 : ℝ) < (Nat.factorial 21 : ℝ) * (16 / (t - 0 + 16)) ^ 21 * (Nat.factorial 21 : ℝ) := by
    positivity
  have hq : 0 < ((Nat.factorial 21 : ℝ) * (16 / (t - 0 + 16)) ^ 21 * (Nat.factorial 21 : ℝ)) * Q_eval t := by
    linarith
  exact pos_of_mul_pos_right hq hfac_pos.le

/-- Exact value `P(0) = 48414218`. -/
theorem P_eval_zero : P_eval 0 = 48414218 := by
  have h := sum_scaledMonoCoeff_eq false 0
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  have h0 : ∑ k ∈ Finset.range 22, (scaledMonoCoeff false k : ℝ) * (0 : ℝ) ^ k =
      (scaledMonoCoeff false 0 : ℝ) := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk; simp [zero_pow hk]
    · intro hmem; simp at hmem
  rw [h0] at h
  have hint : (scaledMonoCoeff false 0 : ℝ) = 48414218 * (Nat.factorial 21 : ℝ) := by
    have hz : scaledMonoCoeff false 0 = 48414218 * (Nat.factorial 21 : ℤ) := by
      simpa [coeffNegP] using P_zero_int
    exact_mod_cast hz
  have hfac : (Nat.factorial 21 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 21)
  apply mul_left_cancel₀ hfac
  linarith

/-- Exact value `Q(0) = 78`. -/
theorem Q_eval_zero : Q_eval 0 = 78 := by
  have h := sum_scaledMonoCoeff_eq true 0
  simp only [↓reduceIte] at h
  have h0 : ∑ k ∈ Finset.range 22, (scaledMonoCoeff true k : ℝ) * (0 : ℝ) ^ k =
      (scaledMonoCoeff true 0 : ℝ) := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk; simp [zero_pow hk]
    · intro hmem; simp at hmem
  rw [h0] at h
  have hint : (scaledMonoCoeff true 0 : ℝ) = 78 * (Nat.factorial 21 : ℝ) := by
    exact_mod_cast Q_zero_int
  have hfac : (Nat.factorial 21 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 21)
  apply mul_left_cancel₀ hfac
  linarith

/-- Exact value `P(8) = -19489648341883275528022 / 194896477400625`. -/
theorem P_eval_eight :
    P_eval 8 = -(19489648341883275528022 / 194896477400625 : ℝ) := by
  have h := sum_scaledMonoCoeff_eq false 8
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  have hneg : ∑ k ∈ Finset.range 22, (coeffNegP k : ℝ) * (8 : ℝ) ^ k =
      -(Nat.factorial 21 : ℝ) * P_eval 8 := by
    calc
      ∑ k ∈ Finset.range 22, (coeffNegP k : ℝ) * (8 : ℝ) ^ k
          = -(∑ k ∈ Finset.range 22, (scaledMonoCoeff false k : ℝ) * (8 : ℝ) ^ k) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun k _ => by simp [coeffNegP]
      _ = -(Nat.factorial 21 : ℝ) * P_eval 8 := by rw [h]; ring
  have hint : (194896477400625 : ℝ) * (∑ k ∈ Finset.range 22, (coeffNegP k : ℝ) * (8 : ℝ) ^ k) =
      (19489648341883275528022 : ℝ) * (Nat.factorial 21 : ℝ) := by
    exact_mod_cast P_eight_int
  rw [hneg] at hint
  have hfac : (Nat.factorial 21 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 21)
  have hden : (194896477400625 : ℝ) ≠ 0 := by norm_num
  have hmul : (194896477400625 : ℝ) * (-P_eval 8) = 19489648341883275528022 := by
    apply mul_right_cancel₀ hfac
    linarith
  field_simp [hden]
  linarith

end FirstShell.BernsteinCert
