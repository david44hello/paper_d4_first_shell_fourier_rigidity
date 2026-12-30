-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Normed.Group.Tannery
public import FirstShell.Defs
public import ShellRigidity.Waves
public import ShellRigidity.ChebyshevSteps
public import ShellRigidity.WaveTaylor

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap
open scoped InnerProductSpace

set_option autoImplicit false

theorem wave_odd_limit {f : Field} {w : ℕ → Waves} {C : ℝ}
    (ha : waveApprox f w C) (d p : E4)
    (hz : ∀ j : ℕ, Odd j →
      Tendsto (fun n => (w n).zonal d j p) atTop (𝓝 0))
    (hb : ∃ A R : ℝ, 0 ≤ A ∧ 0 ≤ R ∧
      ∀ n m : ℕ, ‖(w n).power d m p‖ ≤ A * R ^ m)
    (t : ℝ) : f (p + t • d) = f (p - t • d) := by
  -- Only odd zonal degrees contribute to an odd power.
  have hodd (m : ℕ) (hm : Odd m) :
      Tendsto (fun n => (w n).power d m p) atTop (𝓝 0) := by
    have hterm (j : ℕ) :
        Tendsto (fun n => (walk m 0 j : ℂ) * (w n).zonal d j p)
          atTop (𝓝 0) := by
      rcases Nat.even_or_odd j with ⟨k, hk⟩ | hj
      · obtain ⟨r, hr⟩ := hm
        have hw : walk m 0 j = 0 := walk_parity m 0 j (by omega)
        simp only [hw, Complex.ofReal_zero, zero_mul]
        exact tendsto_const_nhds
      · simpa only [mul_zero] using
          (hz j hj).const_mul (walk m 0 j : ℂ)
    have hsum (k : ℕ) :
        Tendsto (fun n => ∑ j ∈ Finset.range k,
          (walk m 0 j : ℂ) * (w n).zonal d j p) atTop (𝓝 0) := by
      induction k with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty]
        exact tendsto_const_nhds
      | succ k ih =>
        simpa only [Finset.sum_range_succ, add_zero] using
          ih.add (hterm k)
    have hmul : Tendsto (fun n => (2 : ℂ) ^ m * (w n).power d m p)
        atTop (𝓝 0) := by
      simpa only [zonal_power] using hsum (m + 1)
    have htwo : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
    simpa only [← mul_assoc, inv_mul_cancel₀ htwo, one_mul, mul_zero] using
      hmul.const_mul (((2 : ℂ) ^ m)⁻¹)
  -- Subtract the two Taylor series before passing to the limit.
  let z : ℂ := (2 * Real.pi * t : ℝ) * Complex.I
  let term (a : ℂ) (n m : ℕ) : ℂ :=
    a ^ m / (Nat.factorial m : ℂ) * (w n).power d m p
  let D (n m : ℕ) : ℂ := term z n m - term (-z) n m
  have hneg : ((2 * Real.pi * (-t) : ℝ) * Complex.I : ℂ) = -z := by
    simp only [z, mul_neg, Complex.ofReal_neg, neg_mul]
  have hseries (n : ℕ) :
      HasSum (D n)
        ((w n).value (p + t • d) - (w n).value (p - t • d)) := by
    have hminus := wave_taylor (w n) d p (-t)
    rw [hneg, neg_smul, ← sub_eq_add_neg] at hminus
    exact (wave_taylor (w n) d p t).sub hminus
  have hpoint (m : ℕ) :
      Tendsto (fun n => D n m) atTop (𝓝 0) := by
    rcases Nat.even_or_odd m with hm | hm
    · simp only [D, term, hm.neg_pow, sub_self]
      exact tendsto_const_nhds
    · have h := hodd m hm
      simpa only [D, term, mul_zero, sub_self] using
        (h.const_mul (z ^ m / (Nat.factorial m : ℂ))).sub
          (h.const_mul ((-z) ^ m / (Nat.factorial m : ℂ)))
  -- The exponential series gives a common summable majorant.
  obtain ⟨A, R, hA, hR, hpower⟩ := hb
  let b (m : ℕ) : ℝ := A * ((‖z‖ * R) ^ m / (Nat.factorial m : ℝ))
  have hsum : Summable b :=
    (Real.summable_pow_div_factorial (‖z‖ * R)).mul_left A
  have hterm (a : ℂ) (he : ‖a‖ = ‖z‖) (n m : ℕ) :
      ‖term a n m‖ ≤ b m := by
    dsimp only [term, b]
    rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast, he]
    calc
      _ ≤ ‖z‖ ^ m / (Nat.factorial m : ℝ) * (A * R ^ m) :=
        mul_le_mul_of_nonneg_left (hpower n m) (by positivity)
      _ = _ := by
        rw [mul_pow]
        ring
  have hbound (n m : ℕ) : ‖D n m‖ ≤ b m + b m :=
    (norm_sub_le (term z n m) (term (-z) n m)).trans
      (add_le_add (hterm z rfl n m) (hterm (-z) (norm_neg z) n m))
  have hlim : Tendsto (fun n => ∑' m, D n m) atTop
      (𝓝 (∑' _m : ℕ, (0 : ℂ))) :=
    tendsto_tsum_of_dominated_convergence (hsum.add hsum) hpoint
      (Eventually.of_forall hbound)
  simp only [tsum_zero] at hlim
  have hdiff : Tendsto (fun n =>
      (w n).value (p + t • d) - (w n).value (p - t • d))
      atTop (𝓝 0) :=
    hlim.congr' (Eventually.of_forall fun n => (hseries n).tsum_eq)
  apply Complex.ofReal_injective
  exact sub_eq_zero.mp (tendsto_nhds_unique
    ((ha.2.2 (p + t • d)).sub (ha.2.2 (p - t • d))) hdiff)

end ShellRigidity

end

end
