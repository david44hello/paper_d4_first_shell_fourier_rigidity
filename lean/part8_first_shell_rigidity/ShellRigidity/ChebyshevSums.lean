-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Walk
public import ShellRigidity.ChebyshevSteps

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem cheb_matrix_hasSum
    (D : ℕ → ℕ → ℝ) (G : ℕ → ℝ → ℝ) (h : ℝ → ℝ)
    (hD : ∀ k n, 0 ≤ D k n)
    (hrow : ∀ k t, HasSum (fun n => D k n * cheb n t) (G k t))
    (houter : ∀ t, HasSum (fun k => G k t) (h t)) :
    (∀ n, Summable (fun k => D k n)) ∧
    (∀ R : ℝ, 1 < R →
      Summable (fun n => |∑' k, D k n| * R ^ n)) ∧
    (∀ t : ℝ, HasSum (fun n => (∑' k, D k n) * cheb n t) (h t)) := by
  let A (n : ℕ) : ℝ := ∑' k, D k n
  let F (t : ℝ) (p : ℕ × ℕ) : ℝ := D p.1 p.2 * cheb p.2 t
  let e := Equiv.prodComm ℕ ℕ
  have hA (n : ℕ) : 0 ≤ A n :=
    tsum_nonneg fun k => hD k n
  have hnonneg (R : ℝ) (hR : 1 ≤ R) (p : ℕ × ℕ) : 0 ≤ F R p :=
    mul_nonneg (hD p.1 p.2)
      ((pow_nonneg (zero_le_one.trans hR) p.2).trans (cheb_ge_pow hR p.2))
  have hmajor (R : ℝ) (hR : 1 ≤ R) : Summable (F R) := by
    refine (summable_prod_of_nonneg (hnonneg R hR)).mpr ⟨?_, ?_⟩
    · exact fun k => (hrow k R).summable
    · exact (houter R).summable.congr fun k => (hrow k R).tsum_eq.symm
  have htranspose (R : ℝ) (hR : 1 ≤ R) :
      (∀ n, Summable (fun k => D k n * cheb n R)) ∧
      Summable (fun n => ∑' k, D k n * cheb n R) := by
    have hs : Summable (F R ∘ e) :=
      (hmajor R hR).comp_injective e.injective
    have hn : ∀ p, 0 ≤ (F R ∘ e) p :=
      fun p => hnonneg R hR (e p)
    exact (summable_prod_of_nonneg hn).mp hs
  have hfactor (n : ℕ) (t : ℝ) :
      (∑' k, D k n * cheb n t) = A n * cheb n t := by
    unfold A
    rw [tsum_mul_right]
  have hweighted (R : ℝ) (hR : 1 ≤ R) :
      Summable (fun n => A n * cheb n R) :=
    (htranspose R hR).2.congr fun n => hfactor n R
  refine ⟨?_, ?_, ?_⟩
  · intro n
    have h1 : 1 ≤ cheb n 1 := by
      simpa only [one_pow] using cheb_ge_pow (R := 1) le_rfl n
    refine Summable.of_norm_bounded ((htranspose 1 le_rfl).1 n) fun k => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hD k n)]
    exact le_mul_of_one_le_right (hD k n) h1
  · intro R hR
    have hR0 : 0 ≤ R := zero_le_one.trans hR.le
    change Summable (fun n => |A n| * R ^ n)
    refine Summable.of_norm_bounded (hweighted R hR.le) fun n => ?_
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (abs_nonneg (A n)) (pow_nonneg hR0 n)),
      abs_of_nonneg (hA n)]
    exact mul_le_mul_of_nonneg_left (cheb_ge_pow hR.le n) (hA n)
  · intro t
    let M := 2 * |t| + 1
    have hM : 1 ≤ M := by
      unfold M
      exact le_add_of_nonneg_left (by positivity)
    have hbound (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
        ‖x * cheb n t‖ ≤ x * cheb n M := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx]
      exact mul_le_mul_of_nonneg_left (abs_cheb_le_cheb t n) hx
    have hs : Summable (F t) := by
      refine Summable.of_norm_bounded (hmajor M hM) fun p => ?_
      exact hbound (D p.1 p.2) (hD p.1 p.2) p.2
    have hs' : Summable (F t ∘ e) :=
      hs.comp_injective e.injective
    have hseries : Summable (fun n => A n * cheb n t) := by
      refine Summable.of_norm_bounded (hweighted M hM) fun n => ?_
      exact hbound (A n) (hA n) n
    have heq : (∑' n, A n * cheb n t) = h t := by
      calc
        (∑' n, A n * cheb n t) = ∑' n, ∑' k, D k n * cheb n t :=
          tsum_congr fun n => (hfactor n t).symm
        _ = ∑' p, (F t ∘ e) p := hs'.tsum_prod.symm
        _ = ∑' p, F t p := e.tsum_eq (F t)
        _ = ∑' k, ∑' n, D k n * cheb n t := hs.tsum_prod
        _ = ∑' k, G k t := tsum_congr fun k => (hrow k t).tsum_eq
        _ = h t := (houter t).tsum_eq
    rw [← heq]
    exact hseries.hasSum

end ShellRigidity
