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

theorem site_cauchy (V : Finset E4) (hcard : V.card = 24) (c : E4 → ℂ)
    (henergy : ∑ v ∈ V, ‖c v‖ ^ 2 ≤ 24) (p : E4)
    (hsite : ∑ v ∈ V, c v * Complex.exp ((2 * Real.pi * ⟪v, p⟫_ℝ : ℝ) * Complex.I) = 24) :
    ∀ v ∈ V, c v * Complex.exp ((2 * Real.pi * ⟪v, p⟫_ℝ : ℝ) * Complex.I) = 1 := by
  let z (v : E4) : ℂ :=
    c v * Complex.exp ((2 * Real.pi * ⟪v, p⟫_ℝ : ℝ) * Complex.I)
  change (∑ v ∈ V, z v) = 24 at hsite
  have hre : (∑ v ∈ V, (z v).re) = 24 := by
    have h24 : (24 : ℂ) = ((24 : ℝ) : ℂ) := by norm_num
    rw [← Complex.re_sum, hsite, h24, Complex.ofReal_re]
  have hnorm (v : E4) : ‖z v‖ = ‖c v‖ := by
    dsimp only [z]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hsq (v : E4) :
      ‖z v - 1‖ ^ 2 = ‖c v‖ ^ 2 + 1 - 2 * (z v).re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      hnorm, norm_one, one_pow, map_one, mul_one]
  have hones : (∑ _v ∈ V, (1 : ℝ)) = 24 := by
    simp [hcard]
  have hsum : (∑ v ∈ V, ‖z v - 1‖ ^ 2) ≤ 0 := by
    simp only [hsq]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hre, hones]
    linarith only [henergy]
  intro v hv
  have hle : ‖z v - 1‖ ^ 2 ≤ ∑ w ∈ V, ‖z w - 1‖ ^ 2 :=
    Finset.single_le_sum (f := fun w => ‖z w - 1‖ ^ 2)
      (fun _ _ => sq_nonneg _) hv
  have hz : ‖z v - 1‖ ^ 2 = 0 :=
    le_antisymm (hle.trans hsum) (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))

theorem site_differences {c : ℂ} {v p q : E4}
    (hp : c * Complex.exp ((2 * Real.pi * ⟪v, p⟫_ℝ : ℝ) * Complex.I) = 1)
    (hq : c * Complex.exp ((2 * Real.pi * ⟪v, q⟫_ℝ : ℝ) * Complex.I) = 1) :
    ∃ n : ℤ, ⟪p - q, v⟫_ℝ = n := by
  have hc : c ≠ 0 := by
    intro hzero
    rw [hzero, zero_mul] at hp
    exact zero_ne_one hp
  have heq := mul_left_cancel₀ hc (hp.trans hq.symm)
  have he : Complex.exp ((2 * Real.pi * ⟪p - q, v⟫_ℝ : ℝ) * Complex.I) = 1 := by
    rw [real_inner_comm, inner_sub_right, mul_sub, Complex.ofReal_sub,
      sub_mul, Complex.exp_sub, heq, div_self (Complex.exp_ne_zero _)]
  obtain ⟨n, hexp⟩ := Complex.exp_eq_one_iff.mp he
  refine ⟨n, ?_⟩
  have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hint : (⟪p - q, v⟫_ℝ : ℂ) = (n : ℂ) := by
    apply mul_right_cancel₀ hne
    calc
      _ = ((2 * Real.pi * ⟪p - q, v⟫_ℝ : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      _ = (n : ℂ) * (2 * Real.pi * Complex.I) := by
        simpa only [mul_assoc] using hexp
  simpa only [Complex.ofReal_re, Complex.intCast_re] using congrArg Complex.re hint

end ShellRigidity
