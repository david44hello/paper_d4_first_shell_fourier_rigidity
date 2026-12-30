-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs

@[expose] public section
noncomputable section

namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap
open scoped InnerProductSpace

set_option autoImplicit false

theorem period_of_reflections {F : E4 → ℝ} {X : CountingMeasure}
    (h : ∀ p, X.mult p ≠ 0 → ∀ x : E4, F (p + x) = F (p - x)) :
    ∀ p q, X.mult p ≠ 0 → X.mult q ≠ 0 →
      Function.Periodic F ((2 : ℝ) • (p - q)) := by
  have hreflect (p : E4) (hp : X.mult p ≠ 0) (x : E4) :
      F (p + (p - x)) = F x := by
    rw [h p hp, sub_sub_cancel]
  intro p q hp hq x
  have heq : x + (2 : ℝ) • (p - q) = p + (p - (q + (q - x))) := by
    rw [two_smul]
    abel
  rw [heq, hreflect p hp, hreflect q hq]

theorem period_integer_phase {s : Finset E4} {c : E4 → ℂ} {d : E4}
    (hn : ∀ v ∈ s, c v ≠ 0)
    (h : Function.Periodic (fun p : E4 =>
      ∑ v ∈ s, c v * Complex.exp ((2 * Real.pi * ⟪v, p⟫_ℝ : ℝ) * Complex.I)) d) :
    ∀ v ∈ s, ∃ n : ℤ, ⟪v, d⟫_ℝ = n := by
  let χ (v p : E4) : ℂ :=
    Complex.exp ((2 * Real.pi * ⟪v, p⟫_ℝ : ℝ) * Complex.I)
  have hadd (v x y : E4) : χ v (x + y) = χ v x * χ v y := by
    dsimp only [χ]
    rw [inner_add_right, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
  have hinteger (v p : E4) (he : χ v p = 1) :
      ∃ n : ℤ, ⟪v, p⟫_ℝ = (n : ℝ) := by
    dsimp only [χ] at he
    obtain ⟨n, hexp⟩ := Complex.exp_eq_one_iff.mp he
    refine ⟨n, ?_⟩
    have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero
        (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have heq : (⟪v, p⟫_ℝ : ℂ) = (n : ℂ) := by
      apply mul_right_cancel₀ hne
      calc
        _ = ((2 * Real.pi * ⟪v, p⟫_ℝ : ℝ) : ℂ) * Complex.I := by
          push_cast
          ring
        _ = (n : ℂ) * (2 * Real.pi * Complex.I) := by
          simpa only [mul_assoc] using hexp
    simpa only [Complex.ofReal_re, Complex.intCast_re] using congrArg Complex.re heq
  -- A half-cycle in the difference direction separates two frequencies.
  have hsep (v w : E4) (hvw : v ≠ w) : ∃ y : E4, χ v y ≠ χ w y := by
    have hne : ⟪v - w, v - w⟫_ℝ ≠ 0 := by
      intro hzero
      exact hvw (sub_eq_zero.mp (inner_self_eq_zero.mp hzero))
    let y : E4 := ((1 / 2 : ℝ) / ⟪v - w, v - w⟫_ℝ) • (v - w)
    have hy : ⟪v - w, y⟫_ℝ = 1 / 2 := by
      dsimp only [y]
      rw [real_inner_smul_right, div_mul_cancel₀ _ hne]
    refine ⟨y, ?_⟩
    intro heq
    have hone : χ (v - w) y = 1 := by
      dsimp only [χ] at heq ⊢
      rw [inner_sub_left, mul_sub, Complex.ofReal_sub, sub_mul,
        Complex.exp_sub, heq, div_self (Complex.exp_ne_zero _)]
    obtain ⟨n, hn'⟩ := hinteger (v - w) y hone
    have hreal : (2 : ℝ) * (n : ℝ) = 1 := by
      rw [← hn', hy]
      norm_num
    have hint : 2 * n = 1 := by exact_mod_cast hreal
    omega
  have hshift (t : Finset E4) (b : E4 → ℂ) (x y : E4) (z : ℂ) :
      (∑ v ∈ t, b v * (χ v y - z) * χ v x) =
        (∑ v ∈ t, b v * χ v (x + y)) - (∑ v ∈ t, b v * χ v x) * z := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro v _
    rw [hadd]
    ring
  -- Subtract a scalar multiple of the original identity from its translate
  -- to eliminate the newly inserted frequency.
  have hind (t : Finset E4) (b : E4 → ℂ)
      (hz : ∀ x : E4, (∑ v ∈ t, b v * χ v x) = 0) :
      ∀ v ∈ t, b v = 0 := by
    induction t using Finset.induction_on generalizing b with
    | empty => simp
    | @insert w t hw ih =>
      have ht : ∀ v ∈ t, b v = 0 := by
        intro v hv
        have hvw : v ≠ w := by
          intro heq
          exact hw (heq ▸ hv)
        obtain ⟨y, hy⟩ := hsep v w hvw
        have hr (x : E4) :
            (∑ u ∈ t, b u * (χ u y - χ w y) * χ u x) = 0 := by
          have hs := hshift (insert w t) b x y (χ w y)
          rw [hz, hz, zero_mul, sub_zero, Finset.sum_insert hw,
            sub_self, mul_zero, zero_mul, zero_add] at hs
          exact hs
        have hprod := ih (fun u => b u * (χ u y - χ w y)) hr v hv
        exact (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hy)
      have htzero : (∑ u ∈ t, b u * χ u 0) = 0 :=
        Finset.sum_eq_zero fun u hu => by rw [ht u hu, zero_mul]
      have hwzero := hz 0
      rw [Finset.sum_insert hw, htzero, add_zero] at hwzero
      have hbw : b w = 0 :=
        (mul_eq_zero.mp hwzero).resolve_right (Complex.exp_ne_zero _)
      intro v hv
      rcases Finset.mem_insert.mp hv with heq | hv
      · rw [heq, hbw]
      · exact ht v hv
  have hdiff (x : E4) :
      (∑ u ∈ s, c u * (χ u d - 1) * χ u x) = 0 := by
    rw [hshift s c x d 1, mul_one]
    exact sub_eq_zero.mpr (h x)
  intro v hv
  have hprod := hind s (fun u => c u * (χ u d - 1)) hdiff v hv
  exact hinteger v d (sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (hn v hv)))

end ShellRigidity
