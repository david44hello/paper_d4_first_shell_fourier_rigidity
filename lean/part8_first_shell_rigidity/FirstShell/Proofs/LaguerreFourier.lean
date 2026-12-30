-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import FirstShell.Proofs.BernsteinCert
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Radial Laguerre–Gaussian Schwartz Function and 4D Fourier Pair (Part I §4)

Version 1.01. Constructs the radial Schwartz test function
`f(x) = exp(-4 ‖x‖²) P(8 ‖x‖²)` on `ℝ⁴` from Part I §4 of the first diffraction shell paper, proves its
exact 4D Fourier transform
`𝓕 f(y) = (π / 4)² exp(-π² ‖y‖² / 4) Q(π² ‖y‖² / 2)`
via the generating function `(1 - z)⁻² exp(-4 ‖x‖² (1 + z)/(1 - z))`, and derives the
unconditional Proposition bound `η(S³) < 26.434` once `γ({0}) ≥ 1/2` and `η|_{B₁} = δ₀`
are supplied.
-/

@[expose] public section
noncomputable section

namespace FirstShell.LaguerreFourier

open Real MeasureTheory Filter FourierTransform FirstShell.BernsteinCert
open scoped InnerProductSpace SchwartzMap ENNReal Topology

/-! ### Gaussian Schwartz functions on `E4` -/

private lemma exists_bound_one_add_norm_pow_mul_exp {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : E4, (1 + ‖x‖) ^ k * Real.exp (-c * ‖x‖ ^ 2) ≤ B := by
  refine ⟨2 ^ k * (2 + (Nat.factorial k : ℝ) / c ^ k), by positivity, fun x => ?_⟩
  have h1x : (1 + ‖x‖) ^ k ≤ 2 ^ k * (1 + ‖x‖ ^ k) := by
    have hmax : 1 + ‖x‖ ≤ 2 * max 1 ‖x‖ := by
      have := le_max_left (1 : ℝ) ‖x‖; have := le_max_right (1 : ℝ) ‖x‖; linarith
    calc (1 + ‖x‖) ^ k ≤ (2 * max 1 ‖x‖) ^ k := pow_le_pow_left₀ (by positivity) hmax k
      _ = 2 ^ k * (max 1 ‖x‖) ^ k := mul_pow 2 _ k
      _ ≤ 2 ^ k * (1 + ‖x‖ ^ k) := by
          gcongr
          rcases le_total 1 ‖x‖ with h | h
          · rw [max_eq_right h]; linarith
          · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (norm_nonneg x) k]
  have hexp_le1 : Real.exp (-c * ‖x‖ ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x‖])
  have hterm : ‖x‖ ^ k * Real.exp (-c * ‖x‖ ^ 2) ≤ 1 + (Nat.factorial k : ℝ) / c ^ k := by
    by_cases hx1 : ‖x‖ ≤ 1
    · calc ‖x‖ ^ k * Real.exp (-c * ‖x‖ ^ 2)
          ≤ 1 ^ k * 1 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg x) hx1 k) hexp_le1 (Real.exp_nonneg _) (pow_nonneg zero_le_one k)
        _ = 1 := by simp
        _ ≤ 1 + (Nat.factorial k : ℝ) / c ^ k := by linarith [show (0 : ℝ) ≤ (Nat.factorial k : ℝ) / c ^ k by positivity]
    · push Not at hx1
      have hpow_le : ‖x‖ ^ k ≤ (‖x‖ ^ 2) ^ k := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ hx1.le (by omega)
      have hfact : (c * ‖x‖ ^ 2) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (c * ‖x‖ ^ 2) := by
        simpa using Real.pow_div_factorial_le_exp (c * ‖x‖ ^ 2) (by positivity) k
      have hck : 0 < c ^ k := pow_pos hc k
      have hpos_e : 0 < Real.exp (c * ‖x‖ ^ 2) := Real.exp_pos _
      have hbd : (‖x‖ ^ 2) ^ k * Real.exp (-c * ‖x‖ ^ 2) ≤ (Nat.factorial k : ℝ) / c ^ k := by
        rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hpos_e]
        rw [mul_pow] at hfact
        have h1 : c ^ k * (‖x‖ ^ 2) ^ k ≤ Real.exp (c * ‖x‖ ^ 2) * (Nat.factorial k : ℝ) :=
          (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp hfact
        calc (‖x‖ ^ 2) ^ k = (c ^ k * (‖x‖ ^ 2) ^ k) / c ^ k := by field_simp
          _ ≤ (Real.exp (c * ‖x‖ ^ 2) * (Nat.factorial k : ℝ)) / c ^ k :=
            div_le_div_of_nonneg_right h1 hck.le
          _ = (Nat.factorial k : ℝ) / c ^ k * Real.exp (c * ‖x‖ ^ 2) := by ring
      calc ‖x‖ ^ k * Real.exp (-c * ‖x‖ ^ 2)
          ≤ (‖x‖ ^ 2) ^ k * Real.exp (-c * ‖x‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hpow_le (Real.exp_nonneg _)
        _ ≤ (Nat.factorial k : ℝ) / c ^ k := hbd
        _ ≤ 1 + (Nat.factorial k : ℝ) / c ^ k := by linarith
  calc (1 + ‖x‖) ^ k * Real.exp (-c * ‖x‖ ^ 2)
      ≤ 2 ^ k * (1 + ‖x‖ ^ k) * Real.exp (-c * ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_right h1x (Real.exp_nonneg _)
    _ = 2 ^ k * (Real.exp (-c * ‖x‖ ^ 2) + ‖x‖ ^ k * Real.exp (-c * ‖x‖ ^ 2)) := by ring
    _ ≤ 2 ^ k * (1 + (1 + (Nat.factorial k : ℝ) / c ^ k)) := by
        gcongr
    _ = 2 ^ k * (2 + (Nat.factorial k : ℝ) / c ^ k) := by ring

/-- Derivative norm of `s ↦ exp (-a * s)` on `ℝ`. -/
private lemma norm_iteratedFDeriv_exp_neg_mul (a : ℝ) (i : ℕ) (s : ℝ) :
    ‖iteratedFDeriv ℝ i (fun t : ℝ => Real.exp (-a * t)) s‖ = |a| ^ i * Real.exp (-a * s) := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hderiv : ∀ j : ℕ, iteratedDeriv j (fun t : ℝ => Real.exp (-a * t)) =
      fun t : ℝ => (-a) ^ j * Real.exp (-a * t) := by
    intro j
    induction j with
    | zero => ext t; simp
    | succ j ih =>
      rw [iteratedDeriv_succ, ih]
      ext t
      have h1 : HasDerivAt (fun u : ℝ => (-a) ^ j * Real.exp (-a * u))
          ((-a) ^ j * ((-a) * Real.exp (-a * t))) t := by
        have hlin : HasDerivAt (fun u : ℝ => -a * u) (-a) t := by
          simpa using (hasDerivAt_id t).const_mul (-a)
        have hexp : HasDerivAt (fun u : ℝ => Real.exp (-a * u)) (Real.exp (-a * t) * (-a)) t :=
          hlin.exp
        convert hexp.const_mul ((-a) ^ j) using 1
        ring
      rw [h1.deriv]
      ring
  rw [hderiv i, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_pos (Real.exp_pos _)]

private lemma exists_norm_iteratedFDeriv_gaussian_bound (n : ℕ) :
    ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (a : ℝ), 0 < a → ∀ ξ : E4,
      ‖iteratedFDeriv ℝ n (fun x : E4 => Real.exp (-a * ‖x‖ ^ 2)) ξ‖ ≤
        C * (max 1 a) ^ n * (1 + ‖ξ‖) ^ d * Real.exp (-a * ‖ξ‖ ^ 2) := by
  have htg : Function.HasTemperateGrowth (fun x : E4 => ‖x‖ ^ 2) :=
    Function.hasTemperateGrowth_norm_sq E4
  obtain ⟨k₁, C₁, hC₁, h₁⟩ := htg.norm_iteratedFDeriv_le_uniform n
  refine ⟨k₁ * n, (Nat.factorial n : ℝ) * (1 + C₁) ^ n, by positivity, fun a ha ξ => ?_⟩
  have hg : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => Real.exp (-a * t)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hf : ContDiff ℝ (⊤ : ℕ∞) (fun x : E4 => ‖x‖ ^ 2) := htg.1
  have hC_bound : ∀ i, i ≤ n →
      ‖iteratedFDeriv ℝ i (fun t : ℝ => Real.exp (-a * t)) (‖ξ‖ ^ 2)‖ ≤
        (max 1 a) ^ n * Real.exp (-a * ‖ξ‖ ^ 2) := by
    intro i hi
    rw [norm_iteratedFDeriv_exp_neg_mul, abs_of_pos ha]
    have hpow : a ^ i ≤ (max 1 a) ^ n :=
      (pow_le_pow_left₀ ha.le (le_max_right 1 a) i).trans (pow_le_pow_right₀ (le_max_left 1 a) hi)
    exact mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
  have hD_bound : ∀ i, 1 ≤ i → i ≤ n →
      ‖iteratedFDeriv ℝ i (fun x : E4 => ‖x‖ ^ 2) ξ‖ ≤
        ((1 + C₁) * (1 + ‖ξ‖) ^ k₁) ^ i := by
    intro i hi1 hin
    calc ‖iteratedFDeriv ℝ i (fun x : E4 => ‖x‖ ^ 2) ξ‖
        ≤ C₁ * (1 + ‖ξ‖) ^ k₁ := h₁ i hin ξ
      _ ≤ (1 + C₁) * (1 + ‖ξ‖) ^ k₁ :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ ((1 + C₁) * (1 + ‖ξ‖) ^ k₁) ^ i := by
          apply le_self_pow₀ _ (by omega)
          exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith [norm_nonneg ξ]))
  have hcomp := norm_iteratedFDeriv_comp_le hg hf (mod_cast le_top) ξ hC_bound hD_bound
  calc ‖iteratedFDeriv ℝ n (fun x : E4 => Real.exp (-a * ‖x‖ ^ 2)) ξ‖
      ≤ (Nat.factorial n : ℝ) * ((max 1 a) ^ n * Real.exp (-a * ‖ξ‖ ^ 2)) *
          ((1 + C₁) * (1 + ‖ξ‖) ^ k₁) ^ n := hcomp
    _ = (Nat.factorial n : ℝ) * (1 + C₁) ^ n * (max 1 a) ^ n * (1 + ‖ξ‖) ^ (k₁ * n) *
          Real.exp (-a * ‖ξ‖ ^ 2) := by
        rw [mul_pow, ← pow_mul]; ring

/-- Real Gaussian `x ↦ exp (-a * ‖x‖²)` as a Schwartz function `𝓢(E4, ℝ)`. -/
def gaussianSchwartzReal (a : ℝ) (ha : 0 < a) : 𝓢(E4, ℝ) where
  toFun x := Real.exp (-a * ‖x‖ ^ 2)
  smooth' := Real.contDiff_exp.comp (contDiff_const.mul (Function.hasTemperateGrowth_norm_sq E4).1)
  decay' k n := by
    obtain ⟨d, C, hC, hb⟩ := exists_norm_iteratedFDeriv_gaussian_bound n
    obtain ⟨B, hB, hBnd⟩ := exists_bound_one_add_norm_pow_mul_exp ha (k + d)
    refine ⟨C * (max 1 a) ^ n * B, fun x => ?_⟩
    have hnorm : ‖x‖ ^ k ≤ (1 + ‖x‖) ^ k := pow_le_pow_left₀ (norm_nonneg x) (by linarith) k
    calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun x : E4 => Real.exp (-a * ‖x‖ ^ 2)) x‖
        ≤ (1 + ‖x‖) ^ k * (C * (max 1 a) ^ n * (1 + ‖x‖) ^ d * Real.exp (-a * ‖x‖ ^ 2)) :=
          mul_le_mul hnorm (hb a ha x) (norm_nonneg _) (by positivity)
      _ = C * (max 1 a) ^ n * ((1 + ‖x‖) ^ (k + d) * Real.exp (-a * ‖x‖ ^ 2)) := by
          rw [pow_add]; ring
      _ ≤ C * (max 1 a) ^ n * B :=
          mul_le_mul_of_nonneg_left (hBnd x) (by positivity)

/-- Complex Gaussian `x ↦ exp (-a * ‖x‖²)` as a Schwartz function `𝓢(E4, ℂ)`. -/
def gaussianSchwartz (a : ℝ) (ha : 0 < a) : 𝓢(E4, ℂ) :=
  SchwartzMap.postcompCLM Complex.ofRealCLM (gaussianSchwartzReal a ha)

@[simp]
lemma gaussianSchwartz_apply (a : ℝ) (ha : 0 < a) (x : E4) :
    gaussianSchwartz a ha x = ((Real.exp (-a * ‖x‖ ^ 2) : ℝ) : ℂ) := rfl

lemma fourier_gaussianSchwartz (a : ℝ) (ha : 0 < a) (ξ : E4) :
    (𝓕 (gaussianSchwartz a ha)) ξ =
      (((Real.pi / a) ^ 2 * Real.exp (-(Real.pi ^ 2 / a) * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
  have hfun : (gaussianSchwartz a ha : E4 → ℂ) =
      fun v : E4 => Complex.exp (-(a : ℂ) * (‖v‖ ^ 2 : ℂ)) := by
    ext v
    simp only [gaussianSchwartz_apply]
    rw [Complex.ofReal_exp]
    congr 1; push_cast; ring
  rw [SchwartzMap.fourier_coe, hfun]
  have hfg := fourier_gaussian_innerProductSpace (V := E4) (b := (a : ℂ)) (by simpa using ha) ξ
  have hdim : (Module.finrank ℝ E4 / 2 : ℂ) = (2 : ℂ) := by
    have : Module.finrank ℝ E4 = 4 := by simp [finrank_euclideanSpace]
    rw [this]; norm_num
  rw [hfg, hdim]
  have hcpow : ((Real.pi : ℂ) / (a : ℂ)) ^ (2 : ℂ) = (((Real.pi / a) ^ 2 : ℝ) : ℂ) := by
    rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    push_cast; rfl
  have hexp_eq : Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖ξ‖ ^ 2 : ℂ) / (a : ℂ)) =
      ((Real.exp (-(Real.pi ^ 2 / a) * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1; push_cast; ring
  rw [hcpow, hexp_eq, ← Complex.ofReal_mul]

/-! ### Laguerre generating function and 4D radial Fourier eigenfunctions -/

/-- Hockey-stick identity: `∑_{k=0}^n C(k + m, m) = C(n + m + 1, m + 1)`. -/
private lemma sum_choose_add (m n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), Nat.choose (k + m) m = Nat.choose (n + m + 1) (m + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : n + 1 + m + 1 = (n + m + 1) + 1 := by omega
    have h2 : n + 1 + m = n + m + 1 := by omega
    rw [h1, h2, add_comm, ← Nat.choose_succ_succ]

/-- Negative binomial series: for `|z| < 1`, `∑_{n=0}^∞ C(n + m, m) z^n = (1 - z)⁻¹ ^ (m + 1)`. -/
private lemma hasSum_negBinom (m : ℕ) :
    ∀ {z : ℝ}, |z| < 1 →
      HasSum (fun n : ℕ => (Nat.choose (n + m) m : ℝ) * z ^ n) ((1 - z)⁻¹ ^ (m + 1)) := by
  induction m with
  | zero =>
    intro z hz
    simpa using hasSum_geometric_of_abs_lt_one hz
  | succ m ih =>
    intro z hz
    have hgeom : HasSum (fun n : ℕ => z ^ n) (1 - z)⁻¹ := hasSum_geometric_of_abs_lt_one hz
    have hnorm1 : Summable (fun n : ℕ => ‖(Nat.choose (n + m) m : ℝ) * z ^ n‖) := by
      have hpos := ih (z := |z|) (by rwa [abs_abs])
      exact hpos.summable.congr fun n => by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, Nat.abs_cast]
    have hnorm2 : Summable (fun n : ℕ => ‖z ^ n‖) :=
      (summable_geometric_of_lt_one (abs_nonneg z) hz).congr fun n => by
        rw [Real.norm_eq_abs, abs_pow]
    have hs_prod := (summable_norm_sum_mul_antidiagonal_of_summable_norm hnorm1 hnorm2).of_norm
    have htsum_eq := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hnorm1 hnorm2
    rw [(ih hz).tsum_eq, hgeom.tsum_eq, ← pow_succ] at htsum_eq
    have hhas : HasSum (fun n : ℕ => ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
        ((Nat.choose (kl.1 + m) m : ℝ) * z ^ kl.1) * z ^ kl.2) ((1 - z)⁻¹ ^ (m + 2)) := by
      rw [htsum_eq]; exact hs_prod.hasSum
    refine hhas.congr_fun fun n => ?_
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => ((Nat.choose (i + m) m : ℝ) * z ^ i) * z ^ j)]
    have h1 : ∀ k ∈ Finset.range (n + 1),
        (Nat.choose (k + m) m : ℝ) * z ^ k * z ^ (n - k) = (Nat.choose (k + m) m : ℝ) * z ^ n := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hkn]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, ← Nat.cast_sum, sum_choose_add, add_assoc]

/-- Generating function for `laguerre1`: for `|z| < 1/2` and `t ≥ 0`,
`∑' j, z^j * L_j^1(t) = (1 - z)⁻² * exp(-t * z / (1 - z))`. -/
private lemma hasSum_laguerre1 {z t : ℝ} (hz : |z| < 1 / 2) (ht : 0 ≤ t) :
    HasSum (fun j : ℕ => z ^ j * laguerre1 j t)
      ((1 - z)⁻¹ ^ 2 * Real.exp (-t * z / (1 - z))) := by
  have hz1 : |z| < 1 := by linarith
  have h1mz_pos : 0 < 1 - z := by linarith [(abs_lt.mp hz).2]
  have h1mabs_pos : 0 < 1 - |z| := by linarith
  -- Double sum term F(k, m) = ((-t)^k / k!) * C(k + m + 1, k + 1) * z^(k + m)
  let F : ℕ × ℕ → ℝ := fun p =>
    ((-t) ^ p.1 / (Nat.factorial p.1 : ℝ)) * (Nat.choose (p.2 + (p.1 + 1)) (p.1 + 1) : ℝ) * z ^ (p.1 + p.2)
  -- Absolute summability on ℕ × ℕ
  have hF_abs_inner : ∀ k : ℕ,
      HasSum (fun m : ℕ => ‖F (k, m)‖)
        ((1 - |z|)⁻¹ ^ 2 * ((t * |z| / (1 - |z|)) ^ k / (Nat.factorial k : ℝ))) := by
    intro k
    have hnb := hasSum_negBinom (k + 1) (z := |z|) (by rwa [abs_abs])
    have hmul := hnb.mul_left ((t ^ k / (Nat.factorial k : ℝ)) * |z| ^ k)
    have hconst : (t ^ k / (Nat.factorial k : ℝ)) * |z| ^ k * (1 - |z|)⁻¹ ^ (k + 1 + 1) =
        (1 - |z|)⁻¹ ^ 2 * ((t * |z| / (1 - |z|)) ^ k / (Nat.factorial k : ℝ)) := by
      rw [show k + 1 + 1 = k + 2 by omega, pow_add, div_pow, mul_pow, inv_pow, inv_pow]
      field_simp [h1mabs_pos.ne']
    rw [← hconst]
    refine hmul.congr_fun fun m => ?_
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_pow, abs_neg, abs_of_nonneg ht,
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _), abs_pow, pow_add]
    ring
  have hF_abs_outer : Summable (fun k : ℕ => ∑' m : ℕ, ‖F (k, m)‖) := by
    have hexp := (Real.summable_pow_div_factorial (t * |z| / (1 - |z|))).mul_left ((1 - |z|)⁻¹ ^ 2)
    exact hexp.congr fun k => (hF_abs_inner k).tsum_eq.symm
  have hF_summable_norm : Summable (fun p : ℕ × ℕ => ‖F p‖) :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨fun k => (hF_abs_inner k).summable, hF_abs_outer⟩
  have hF_summable : Summable F := hF_summable_norm.of_norm
  -- Sum 1: iterate over k then m -> (1 - z)⁻² * exp(-t * z / (1 - z))
  have hsum_iter : ∑' p : ℕ × ℕ, F p = (1 - z)⁻¹ ^ 2 * Real.exp (-t * z / (1 - z)) := by
    rw [hF_summable.tsum_prod' (fun k => hF_summable.comp_injective (fun _ _ h => (Prod.mk.inj h).2))]
    have hinner : ∀ k : ℕ, ∑' m : ℕ, F (k, m) =
        (1 - z)⁻¹ ^ 2 * ((-t * z / (1 - z)) ^ k / (Nat.factorial k : ℝ)) := by
      intro k
      have hnb := hasSum_negBinom (k + 1) hz1
      have hmul := hnb.mul_left (((-t) ^ k / (Nat.factorial k : ℝ)) * z ^ k)
      have heq : HasSum (fun m => F (k, m))
          (((-t) ^ k / (Nat.factorial k : ℝ)) * z ^ k * (1 - z)⁻¹ ^ (k + 1 + 1)) :=
        hmul.congr_fun fun m => by dsimp only [F]; rw [pow_add]; ring
      rw [heq.tsum_eq, show k + 1 + 1 = k + 2 by omega, pow_add, div_pow, mul_pow, inv_pow, inv_pow]
      field_simp [h1mz_pos.ne']
    simp_rw [hinner, tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  -- Sum 2: reindex via (Σ j : ℕ, Fin (j + 1)) ≃ ℕ × ℕ sending ⟨j, k⟩ ↦ (k.1, j - k.1)
  let e : (Σ j : ℕ, Fin (j + 1)) ≃ ℕ × ℕ :=
    { toFun := fun ⟨j, k⟩ => (k.1, j - k.1)
      invFun := fun ⟨k, m⟩ => ⟨k + m, ⟨k, by omega⟩⟩
      left_inv := fun ⟨j, k⟩ => by
        have hk : k.1 < j + 1 := k.2
        have hj : k.1 + (j - k.1) = j := by omega
        refine Sigma.ext hj ?_
        exact (Fin.heq_ext_iff (congrArg (· + 1) hj)).mpr rfl
      right_inv := fun ⟨k, m⟩ => by dsimp only; rw [Nat.add_sub_cancel_left] }
  have hF_sigma : Summable (F ∘ e) := hF_summable.comp_injective e.injective
  have hsum_diag : ∑' p : ℕ × ℕ, F p = ∑' j : ℕ, z ^ j * laguerre1 j t := by
    rw [← e.tsum_eq F]
    change ∑' p : (Σ j : ℕ, Fin (j + 1)), (F ∘ e) p = _
    rw [hF_sigma.tsum_sigma' (fun j => (hasSum_fintype _).summable)]
    congr 1; ext j
    rw [tsum_fintype, laguerre1, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Function.comp, e, F, Equiv.coe_fn_mk]
    have hkle : k.1 ≤ j := Nat.lt_succ_iff.mp k.2
    have hkj : k.1 + (j - k.1) = j := by omega
    have hkj1 : j - k.1 + (k.1 + 1) = j + 1 := by omega
    rw [hkj, hkj1, neg_eq_neg_one_mul t, mul_pow]
    ring
  have hsumm_j : Summable (fun j : ℕ => z ^ j * laguerre1 j t) := by
    have h1 := hF_sigma.sigma' (fun j => (hasSum_fintype _).summable)
    refine h1.congr fun j => ?_
    rw [tsum_fintype, laguerre1, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Function.comp, e, F, Equiv.coe_fn_mk]
    have hkle : k.1 ≤ j := Nat.lt_succ_iff.mp k.2
    have hkj : k.1 + (j - k.1) = j := by omega
    have hkj1 : j - k.1 + (k.1 + 1) = j + 1 := by omega
    rw [hkj, hkj1, neg_eq_neg_one_mul t, mul_pow]
    ring
  rw [← hsum_iter, hsum_diag] at *
  exact hsumm_j.hasSum

/-- Elementary upper bound: `|L_j^1(t)| ≤ 5^(j+1) * exp(t / 4)` for `t ≥ 0`. -/
private lemma abs_laguerre1_le (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    |laguerre1 j t| ≤ (5 : ℝ) ^ (j + 1) * Real.exp (t / 4) := by
  unfold laguerre1
  calc |∑ k ∈ Finset.range (j + 1),
          (((-1 : ℝ) ^ k / (Nat.factorial k : ℝ)) * (Nat.choose (j + 1) (k + 1) : ℝ)) * t ^ k|
      ≤ ∑ k ∈ Finset.range (j + 1),
          |(((-1 : ℝ) ^ k / (Nat.factorial k : ℝ)) * (Nat.choose (j + 1) (k + 1) : ℝ)) * t ^ k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k ∈ Finset.range (j + 1),
          ((t / 4) ^ k / (Nat.factorial k : ℝ)) * (4 : ℝ) ^ k * (Nat.choose (j + 1) (k + 1) : ℝ) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [abs_mul, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
          abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _),
          abs_pow, abs_of_nonneg ht, div_pow]
        field_simp
    _ ≤ ∑ k ∈ Finset.range (j + 1),
          Real.exp (t / 4) * (4 : ℝ) ^ (k + 1) * (Nat.choose (j + 1) (k + 1) : ℝ) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have h1 : (t / 4) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (t / 4) := by
          simpa using Real.pow_div_factorial_le_exp (t / 4) (by positivity) k
        have h4 : (4 : ℝ) ^ k ≤ (4 : ℝ) ^ (k + 1) := by
          rw [pow_succ]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) k]
        have hc : (0 : ℝ) ≤ (Nat.choose (j + 1) (k + 1) : ℝ) := Nat.cast_nonneg _
        have h2 : (t / 4) ^ k / (Nat.factorial k : ℝ) * (4 : ℝ) ^ k ≤ Real.exp (t / 4) * (4 : ℝ) ^ (k + 1) :=
          mul_le_mul h1 h4 (by positivity) (Real.exp_nonneg _)
        exact mul_le_mul_of_nonneg_right h2 hc
    _ ≤ (5 : ℝ) ^ (j + 1) * Real.exp (t / 4) := by
        have hbin : (5 : ℝ) ^ (j + 1) = ∑ m ∈ Finset.range (j + 2),
            (4 : ℝ) ^ m * (1 : ℝ) ^ (j + 1 - m) * (Nat.choose (j + 1) m : ℝ) := by
          rw [show (5 : ℝ) = 4 + 1 by norm_num, add_pow]
        simp only [one_pow, mul_one] at hbin
        have hsub : ∑ k ∈ Finset.range (j + 1), (4 : ℝ) ^ (k + 1) * (Nat.choose (j + 1) (k + 1) : ℝ) ≤
            (5 : ℝ) ^ (j + 1) := by
          rw [Finset.sum_range_succ'] at hbin
          have : (0 : ℝ) ≤ (4 : ℝ) ^ 0 * (Nat.choose (j + 1) 0 : ℝ) := by positivity
          linarith
        have hfact : ∑ k ∈ Finset.range (j + 1),
            Real.exp (t / 4) * (4 : ℝ) ^ (k + 1) * (Nat.choose (j + 1) (k + 1) : ℝ) =
            Real.exp (t / 4) * ∑ k ∈ Finset.range (j + 1),
              (4 : ℝ) ^ (k + 1) * (Nat.choose (j + 1) (k + 1) : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [hfact, mul_comm ((5 : ℝ) ^ (j + 1))]
        exact mul_le_mul_of_nonneg_left hsub (Real.exp_nonneg _)

/-- Uniqueness of coefficients for convergent power series on `(-δ, δ)`. -/
private lemma power_series_coeff_eq {a b : ℕ → ℂ} {δ M r : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hr : 0 < r)
    (hδr : δ * r ≤ 1 / 2)
    (ha : ∀ j, ‖a j‖ ≤ M * r ^ j) (hb : ∀ j, ‖b j‖ ≤ M * r ^ j)
    (heq : ∀ z : ℝ, |z| < δ → ∑' j : ℕ, (z : ℂ) ^ j * a j = ∑' j : ℕ, (z : ℂ) ^ j * b j) :
    ∀ j : ℕ, a j = b j := by
  let c : ℕ → ℂ := fun j => a j - b j
  have hc : ∀ j, ‖c j‖ ≤ (2 * M) * r ^ j := fun j => by
    calc ‖a j - b j‖ ≤ ‖a j‖ + ‖b j‖ := norm_sub_le _ _
      _ ≤ M * r ^ j + M * r ^ j := add_le_add (ha j) (hb j)
      _ = (2 * M) * r ^ j := by ring
  have hsum_c : ∀ z : ℝ, |z| < δ → Summable (fun j : ℕ => (z : ℂ) ^ j * c j) ∧
      ∑' j : ℕ, (z : ℂ) ^ j * c j = 0 := by
    intro z hz
    have hzr : |z| * r < 1 := by
      have h1 : |z| * r < δ * r := mul_lt_mul_of_pos_right hz hr
      linarith
    have hsn : ∀ f : ℕ → ℂ, (∀ j, ‖f j‖ ≤ (2 * M) * r ^ j) → Summable (fun j : ℕ => (z : ℂ) ^ j * f j) := by
      intro f hf
      refine Summable.of_norm_bounded (g := fun j => (2 * M) * (|z| * r) ^ j)
        ((summable_geometric_of_lt_one (by positivity) hzr).mul_left (2 * M)) fun j => ?_
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      calc |z| ^ j * ‖f j‖ ≤ |z| ^ j * ((2 * M) * r ^ j) :=
            mul_le_mul_of_nonneg_left (hf j) (by positivity)
        _ = (2 * M) * (|z| ^ j * r ^ j) := by ring
    have hsa : Summable (fun j : ℕ => (z : ℂ) ^ j * a j) :=
      hsn a fun j => (ha j).trans (by nlinarith [pow_nonneg hr.le j])
    have hsb : Summable (fun j : ℕ => (z : ℂ) ^ j * b j) :=
      hsn b fun j => (hb j).trans (by nlinarith [pow_nonneg hr.le j])
    refine ⟨hsn c hc, ?_⟩
    have h1 : (fun j : ℕ => (z : ℂ) ^ j * c j) = fun j => (z : ℂ) ^ j * a j - (z : ℂ) ^ j * b j := by
      ext j; simp [c, mul_sub]
    rw [h1, hsa.tsum_sub hsb, heq z hz, sub_self]
  -- Strong induction on j: show c j = 0
  suffices hzero : ∀ j : ℕ, c j = 0 by intro j; exact sub_eq_zero.mp (hzero j)
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    -- For every 0 < z < δ, ‖c j‖ ≤ z * (4 * M * r^(j+1))!
    have hbound : ∀ z : ℝ, 0 < z → z < δ → ‖c j‖ ≤ z * (4 * M * r ^ (j + 1)) := by
      intro z hz0 hzδ
      have habs : |z| < δ := by rwa [abs_of_pos hz0]
      have ⟨hs, htsum0⟩ := hsum_c z habs
      -- Shift by j: ∑' m, z^(j + m) * c (j + m) = 0
      have hshift : ∑' m : ℕ, (z : ℂ) ^ (j + m) * c (j + m) = 0 := by
        have hsplit := hs.sum_add_tsum_nat_add j
        have hinit : ∑ i ∈ Finset.range j, (z : ℂ) ^ i * c i = 0 :=
          Finset.sum_eq_zero fun i hi => by rw [ih i (Finset.mem_range.mp hi), mul_zero]
        rw [hinit, zero_add, htsum0] at hsplit
        simpa [add_comm] using hsplit
      -- Factor out z^j ≠ 0
      have hfact : ∑' m : ℕ, (z : ℂ) ^ m * c (j + m) = 0 := by
        have hzj : (z : ℂ) ^ j ≠ 0 := pow_ne_zero j (Complex.ofReal_ne_zero.mpr hz0.ne')
        have h1 : (z : ℂ) ^ j * ∑' m : ℕ, (z : ℂ) ^ m * c (j + m) = 0 := by
          rw [← tsum_mul_left]
          have heq_s : (fun m : ℕ => (z : ℂ) ^ j * ((z : ℂ) ^ m * c (j + m))) =
              fun m : ℕ => (z : ℂ) ^ (j + m) * c (j + m) := by
            ext m; rw [pow_add]; ring
          rw [heq_s]; exact hshift
        exact (mul_eq_zero.mp h1).resolve_left hzj
      have hs_shift : Summable (fun m : ℕ => (z : ℂ) ^ m * c (j + m)) := by
        have hzr : z * r ≤ 1 / 2 := by linarith [mul_le_mul_of_nonneg_right hzδ.le hr.le]
        refine Summable.of_norm_bounded (g := fun m => (2 * M * r ^ j) * (z * r) ^ m)
          ((summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left _) fun m => ?_
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz0, mul_pow]
        calc z ^ m * ‖c (j + m)‖ ≤ z ^ m * ((2 * M) * r ^ (j + m)) :=
              mul_le_mul_of_nonneg_left (hc (j + m)) (by positivity)
          _ = 2 * M * r ^ j * (z ^ m * r ^ m) := by rw [pow_add]; ring
      -- Split m = 0 and m ≥ 1
      have h01 := hs_shift.sum_add_tsum_nat_add 1
      rw [hfact, Finset.sum_range_one, pow_zero, one_mul, Nat.add_zero] at h01
      have hcj_eq : c j = -∑' m : ℕ, (z : ℂ) ^ (m + 1) * c (j + (m + 1)) := by
        exact eq_neg_of_add_eq_zero_left h01
      rw [hcj_eq, norm_neg]
      have hs_tail : Summable (fun m : ℕ => (2 * M * r ^ (j + 1) * z) * (1 / 2 : ℝ) ^ m) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have hzr : z * r ≤ 1 / 2 := by linarith [mul_le_mul_of_nonneg_right hzδ.le hr.le]
      calc ‖∑' m : ℕ, (z : ℂ) ^ (m + 1) * c (j + (m + 1))‖
          ≤ ∑' m : ℕ, ‖(z : ℂ) ^ (m + 1) * c (j + (m + 1))‖ :=
            norm_tsum_le_tsum_norm (hs_shift.comp_injective (add_left_injective 1) |>.norm)
        _ ≤ ∑' m : ℕ, (2 * M * r ^ (j + 1) * z) * (1 / 2 : ℝ) ^ m := by
            refine Summable.tsum_le_tsum (fun m => ?_)
              (hs_shift.comp_injective (add_left_injective 1) |>.norm) hs_tail
            rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz0]
            have hpow : (z * r) ^ m ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_left₀ (by positivity) hzr m
            calc z ^ (m + 1) * ‖c (j + (m + 1))‖
                ≤ z ^ (m + 1) * ((2 * M) * r ^ (j + (m + 1))) :=
                  mul_le_mul_of_nonneg_left (hc _) (by positivity)
              _ = (2 * M * r ^ (j + 1) * z) * (z * r) ^ m := by
                  rw [pow_succ, show j + (m + 1) = (j + 1) + m by omega, pow_add, mul_pow]; ring
              _ ≤ (2 * M * r ^ (j + 1) * z) * (1 / 2 : ℝ) ^ m :=
                  mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = (2 * M * r ^ (j + 1) * z) * (1 - 1 / 2 : ℝ)⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        _ = z * (4 * M * r ^ (j + 1)) := by norm_num; ring
    by_contra hne
    have hpos : 0 < ‖c j‖ := norm_pos_iff.mpr hne
    let K : ℝ := 4 * M * r ^ (j + 1) + 1
    have hKpos : 0 < K := by positivity
    let z0 : ℝ := min (δ / 2) (‖c j‖ / (2 * K))
    have hz0_pos : 0 < z0 := lt_min (by linarith) (by positivity)
    have hz0_lt : z0 < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have h1 := hbound z0 hz0_pos hz0_lt
    have h2 : z0 * (4 * M * r ^ (j + 1)) ≤ z0 * K :=
      mul_le_mul_of_nonneg_left (by linarith [show (0 : ℝ) ≤ 4 * M * r ^ (j + 1) by positivity]) hz0_pos.le
    have h3 : z0 * K ≤ (‖c j‖ / (2 * K)) * K :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hKpos.le
    have h4 : (‖c j‖ / (2 * K)) * K = ‖c j‖ / 2 := by field_simp
    linarith

/-- For each `j : ℕ`, the radial Laguerre–Gaussian `x ↦ exp(-4 ‖x‖²) L_j^1(8 ‖x‖²)` has
4D Fourier transform `(-1)^j (π/4)² exp(-π² ‖y‖² / 4) L_j^1(π² ‖y‖² / 2)`. -/
private lemma fourier_laguerre_gaussian (j : ℕ) (y : E4) :
    𝓕 (fun x : E4 => ((Real.exp (-4 * ‖x‖ ^ 2) * laguerre1 j (8 * ‖x‖ ^ 2) : ℝ) : ℂ)) y =
      (((-1 : ℝ) ^ j * (Real.pi / 4) ^ 2 * Real.exp (-Real.pi ^ 2 * ‖y‖ ^ 2 / 4) *
        laguerre1 j (Real.pi ^ 2 * ‖y‖ ^ 2 / 2) : ℝ) : ℂ) := by
  let g : ℕ → E4 → ℂ := fun k x =>
    ((Real.exp (-4 * ‖x‖ ^ 2) * laguerre1 k (8 * ‖x‖ ^ 2) : ℝ) : ℂ)
  let a : ℕ → ℂ := fun k => 𝓕 (g k) y
  let b : ℕ → ℂ := fun k =>
    (((-1 : ℝ) ^ k * (Real.pi / 4) ^ 2 * Real.exp (-Real.pi ^ 2 * ‖y‖ ^ 2 / 4) *
      laguerre1 k (Real.pi ^ 2 * ‖y‖ ^ 2 / 2) : ℝ) : ℂ)
  -- Integrability of exp(-2 ‖x‖²) on E4
  have hint_exp2 : Integrable (fun x : E4 => Real.exp (-2 * ‖x‖ ^ 2)) volume :=
    (gaussianSchwartzReal 2 (by norm_num)).integrable
  have hint_const : 0 ≤ ∫ x : E4, Real.exp (-2 * ‖x‖ ^ 2) :=
    integral_nonneg fun _ => Real.exp_nonneg _
  -- Uniform bound on g k x: ‖g k x‖ ≤ 5^(k+1) * exp(-2 ‖x‖²)
  have hg_bound : ∀ k : ℕ, ∀ x : E4, ‖g k x‖ ≤ (5 : ℝ) ^ (k + 1) * Real.exp (-2 * ‖x‖ ^ 2) := by
    intro k x
    dsimp only [g]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hL := abs_laguerre1_le k (show 0 ≤ 8 * ‖x‖ ^ 2 by positivity)
    calc Real.exp (-4 * ‖x‖ ^ 2) * |laguerre1 k (8 * ‖x‖ ^ 2)|
        ≤ Real.exp (-4 * ‖x‖ ^ 2) * ((5 : ℝ) ^ (k + 1) * Real.exp (8 * ‖x‖ ^ 2 / 4)) :=
          mul_le_mul_of_nonneg_left hL (Real.exp_nonneg _)
      _ = (5 : ℝ) ^ (k + 1) * (Real.exp (-4 * ‖x‖ ^ 2) * Real.exp (2 * ‖x‖ ^ 2)) := by
          ring_nf
      _ = (5 : ℝ) ^ (k + 1) * Real.exp (-2 * ‖x‖ ^ 2) := by
          rw [← Real.exp_add]; congr 2; ring
  have hg_int : ∀ k : ℕ, Integrable (g k) volume := by
    intro k
    refine (hint_exp2.const_mul ((5 : ℝ) ^ (k + 1))).mono' ?_ (Filter.Eventually.of_forall (hg_bound k))
    -- g k is continuous, hence AEStronglyMeasurable
    have hcont : Continuous (g k) := by
      dsimp only [g, laguerre1]
      fun_prop
    exact hcont.aestronglyMeasurable
  -- Growth bounds on a k and b k
  let I2 : ℝ := ∫ x : E4, Real.exp (-2 * ‖x‖ ^ 2)
  let M : ℝ := max (5 * I2) (5 * (Real.pi / 4) ^ 2 * Real.exp (-Real.pi ^ 2 * ‖y‖ ^ 2 / 4) *
      Real.exp (Real.pi ^ 2 * ‖y‖ ^ 2 / 8))
  have hM0 : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
  have ha_bd : ∀ k : ℕ, ‖a k‖ ≤ M * (5 : ℝ) ^ k := by
    intro k
    dsimp only [a]
    rw [Real.fourier_eq']
    calc ‖∫ x : E4, (Complex.exp (((-2 * Real.pi * ⟪x, y⟫_ℝ : ℝ) : ℂ) * Complex.I)) • g k x‖
        ≤ ∫ x : E4, ‖(Complex.exp (((-2 * Real.pi * ⟪x, y⟫_ℝ : ℝ) : ℂ) * Complex.I)) • g k x‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ x : E4, ‖g k x‖ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          dsimp only
          rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
      _ ≤ ∫ x : E4, (5 : ℝ) ^ (k + 1) * Real.exp (-2 * ‖x‖ ^ 2) :=
          integral_mono (hg_int k).norm (hint_exp2.const_mul _) (hg_bound k)
      _ = (5 * I2) * (5 : ℝ) ^ k := by rw [integral_const_mul, pow_succ]; ring
      _ ≤ M * (5 : ℝ) ^ k := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hb_bd : ∀ k : ℕ, ‖b k‖ ≤ M * (5 : ℝ) ^ k := by
    intro k
    dsimp only [b]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg,
      abs_one, one_pow, one_mul, abs_of_nonneg (by positivity), abs_of_pos (Real.exp_pos _)]
    have hL := abs_laguerre1_le k (show 0 ≤ Real.pi ^ 2 * ‖y‖ ^ 2 / 2 by positivity)
    calc (Real.pi / 4) ^ 2 * Real.exp (-Real.pi ^ 2 * ‖y‖ ^ 2 / 4) *
            |laguerre1 k (Real.pi ^ 2 * ‖y‖ ^ 2 / 2)|
        ≤ (Real.pi / 4) ^ 2 * Real.exp (-Real.pi ^ 2 * ‖y‖ ^ 2 / 4) *
            ((5 : ℝ) ^ (k + 1) * Real.exp (Real.pi ^ 2 * ‖y‖ ^ 2 / 2 / 4)) :=
          mul_le_mul_of_nonneg_left hL (by positivity)
      _ = (5 * (Real.pi / 4) ^ 2 * Real.exp (-Real.pi ^ 2 * ‖y‖ ^ 2 / 4) *
            Real.exp (Real.pi ^ 2 * ‖y‖ ^ 2 / 8)) * (5 : ℝ) ^ k := by
          rw [pow_succ]; ring_nf
      _ ≤ M * (5 : ℝ) ^ k := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  -- For every real z with |z| < 1/10, ∑' k, z^k * a k = ∑' k, z^k * b k via Fubini + Gaussian FT!
  have hgen_eq : ∀ z : ℝ, |z| < 1 / 10 →
      ∑' k : ℕ, (z : ℂ) ^ k * a k = ∑' k : ℕ, (z : ℂ) ^ k * b k := by
    intro z hz
    have hz_half : |z| < 1 / 2 := by linarith
    have h1mz_pos : 0 < 1 - z := by linarith [(abs_lt.mp hz).2]
    have h1pz_pos : 0 < 1 + z := by linarith [(abs_lt.mp hz).1]
    let α : ℝ := 4 * (1 + z) / (1 - z)
    have hα_pos : 0 < α := by positivity
    -- Pointwise generating function on space side
    have hspace : ∀ x : E4,
        ∑' k : ℕ, (z : ℂ) ^ k * g k x =
          (((1 - z)⁻¹ ^ 2 * Real.exp (-α * ‖x‖ ^ 2) : ℝ) : ℂ) := by
      intro x
      have hL := (hasSum_laguerre1 hz_half (show 0 ≤ 8 * ‖x‖ ^ 2 by positivity)).mul_left (Real.exp (-4 * ‖x‖ ^ 2))
      have hC := Complex.ofRealCLM.hasSum hL
      have heq_f : (fun k : ℕ => (((Real.exp (-4 * ‖x‖ ^ 2) * (z ^ k * laguerre1 k (8 * ‖x‖ ^ 2)) : ℝ) : ℂ))) =
          fun k : ℕ => (z : ℂ) ^ k * g k x := by
        ext k; dsimp only [g]; push_cast; ring
      change HasSum (fun k : ℕ => (((Real.exp (-4 * ‖x‖ ^ 2) * (z ^ k * laguerre1 k (8 * ‖x‖ ^ 2)) : ℝ) : ℂ)))
        (((Real.exp (-4 * ‖x‖ ^ 2) * ((1 - z)⁻¹ ^ 2 * Real.exp (-(8 * ‖x‖ ^ 2) * z / (1 - z))) : ℝ) : ℂ)) at hC
      rw [heq_f] at hC
      rw [hC.tsum_eq]
      congr 1
      have hexp_comb : Real.exp (-4 * ‖x‖ ^ 2) * Real.exp (-(8 * ‖x‖ ^ 2) * z / (1 - z)) =
          Real.exp (-α * ‖x‖ ^ 2) := by
        rw [← Real.exp_add]; congr 1; dsimp only [α]; field_simp [h1mz_pos.ne']; ring
      rw [← mul_assoc, mul_comm (Real.exp (-4 * ‖x‖ ^ 2)), mul_assoc, hexp_comb]
    -- Pointwise generating function on frequency side (using -z)
    have hfreq : ∑' k : ℕ, (z : ℂ) ^ k * b k =
        ((((1 - z)⁻¹ ^ 2 * (Real.pi / α) ^ 2 * Real.exp (-(Real.pi ^ 2 / α) * ‖y‖ ^ 2) : ℝ) : ℂ)) := by
      have hL := (hasSum_laguerre1 (z := -z) (by rwa [abs_neg])
        (show 0 ≤ Real.pi ^ 2 * ‖y‖ ^ 2 / 2 by positivity)).mul_left
        ((Real.pi / 4) ^ 2 * Real.exp (-Real.pi ^ 2 * ‖y‖ ^ 2 / 4))
      have hC := Complex.ofRealCLM.hasSum hL
      have heq_f : (fun k : ℕ => (((Real.pi / 4) ^ 2 * Real.exp (-Real.pi ^ 2 * ‖y‖ ^ 2 / 4) *
          ((-z) ^ k * laguerre1 k (Real.pi ^ 2 * ‖y‖ ^ 2 / 2)) : ℝ) : ℂ)) =
          fun k : ℕ => (z : ℂ) ^ k * b k := by
        ext k; dsimp only [b]; rw [neg_eq_neg_one_mul z, mul_pow]; push_cast; ring
      change HasSum (fun k : ℕ => (((Real.pi / 4) ^ 2 * Real.exp (-Real.pi ^ 2 * ‖y‖ ^ 2 / 4) *
          ((-z) ^ k * laguerre1 k (Real.pi ^ 2 * ‖y‖ ^ 2 / 2)) : ℝ) : ℂ))
        ((((Real.pi / 4) ^ 2 * Real.exp (-Real.pi ^ 2 * ‖y‖ ^ 2 / 4) *
          ((1 - -z)⁻¹ ^ 2 * Real.exp (-(Real.pi ^ 2 * ‖y‖ ^ 2 / 2) * -z / (1 - -z))) : ℝ) : ℂ)) at hC
      rw [heq_f] at hC
      rw [hC.tsum_eq]
      congr 1
      have hcoef : (Real.pi / 4) ^ 2 * (1 - -z)⁻¹ ^ 2 = (1 - z)⁻¹ ^ 2 * (Real.pi / α) ^ 2 := by
        dsimp only [α]; field_simp [h1mz_pos.ne', h1pz_pos.ne']; ring
      have hexp_comb : Real.exp (-Real.pi ^ 2 * ‖y‖ ^ 2 / 4) *
          Real.exp (-(Real.pi ^ 2 * ‖y‖ ^ 2 / 2) * (-z) / (1 - -z)) =
          Real.exp (-(Real.pi ^ 2 / α) * ‖y‖ ^ 2) := by
        rw [← Real.exp_add]; congr 1; dsimp only [α]; field_simp [h1mz_pos.ne', h1pz_pos.ne']; ring
      calc (Real.pi / 4) ^ 2 * Real.exp (-Real.pi ^ 2 * ‖y‖ ^ 2 / 4) *
              ((1 - -z)⁻¹ ^ 2 * Real.exp (-(Real.pi ^ 2 * ‖y‖ ^ 2 / 2) * -z / (1 - -z)))
          = ((Real.pi / 4) ^ 2 * (1 - -z)⁻¹ ^ 2) *
              (Real.exp (-Real.pi ^ 2 * ‖y‖ ^ 2 / 4) *
                Real.exp (-(Real.pi ^ 2 * ‖y‖ ^ 2 / 2) * -z / (1 - -z))) := by ring
        _ = (1 - z)⁻¹ ^ 2 * (Real.pi / α) ^ 2 * Real.exp (-(Real.pi ^ 2 / α) * ‖y‖ ^ 2) := by
            rw [hcoef, hexp_comb]
    -- Swap integral and tsum via MeasureTheory.integral_tsum!
    let term : ℕ → E4 → ℂ := fun k x =>
      Complex.exp (((-2 * Real.pi * ⟪x, y⟫_ℝ : ℝ) : ℂ) * Complex.I) * ((z : ℂ) ^ k * g k x)
    have hterm_meas : ∀ k, AEStronglyMeasurable (term k) volume := fun k => by
      have hcont : Continuous (term k) := by
        dsimp only [term, g, laguerre1]; fun_prop
      exact hcont.aestronglyMeasurable
    have hterm_sum_int : (∑' k : ℕ, ∫⁻ x : E4, ‖term k x‖ₑ) ≠ ⊤ := by
      have hle_k : ∀ k : ℕ, ∫⁻ x : E4, ‖term k x‖ₑ ≤
          ENNReal.ofReal (5 * (1 / 2 : ℝ) ^ k) * ∫⁻ x : E4, ENNReal.ofReal (Real.exp (-2 * ‖x‖ ^ 2)) := by
        intro k
        rw [← lintegral_const_mul _ (by fun_prop)]
        refine lintegral_mono fun x => ?_
        rw [enorm_eq_nnnorm, ← ENNReal.ofReal_coe_nnreal, coe_nnnorm]
        dsimp only [term]
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_eq_abs, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h5z : |z| ^ k * (5 : ℝ) ^ (k + 1) ≤ 5 * (1 / 2 : ℝ) ^ k := by
          rw [pow_succ, ← mul_assoc, ← mul_pow]
          have h1 : |z| * 5 ≤ 1 / 2 := by linarith
          have h2 : (|z| * 5) ^ k ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) h1 k
          linarith
        calc |z| ^ k * ‖g k x‖
            ≤ |z| ^ k * ((5 : ℝ) ^ (k + 1) * Real.exp (-2 * ‖x‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left (hg_bound k x) (by positivity)
          _ = (|z| ^ k * (5 : ℝ) ^ (k + 1)) * Real.exp (-2 * ‖x‖ ^ 2) := by ring
          _ ≤ 5 * (1 / 2 : ℝ) ^ k * Real.exp (-2 * ‖x‖ ^ 2) :=
              mul_le_mul_of_nonneg_right h5z (Real.exp_nonneg _)
      have hfin_I : ∫⁻ x : E4, ENNReal.ofReal (Real.exp (-2 * ‖x‖ ^ 2)) ≠ ⊤ := by
        have h := hint_exp2.hasFiniteIntegral.ne
        have heq : (fun x : E4 => ENNReal.ofReal (Real.exp (-2 * ‖x‖ ^ 2))) =
            fun x : E4 => ‖Real.exp (-2 * ‖x‖ ^ 2)‖ₑ := by
          ext x; rw [enorm_eq_nnnorm, ← ENNReal.ofReal_coe_nnreal, coe_nnnorm,
            Real.norm_of_nonneg (Real.exp_nonneg _)]
        rw [heq]; exact h
      have hsum_geo : (∑' k : ℕ, ENNReal.ofReal (5 * (1 / 2 : ℝ) ^ k)) ≠ ⊤ := by
        have h1 : ∑' k : ℕ, ENNReal.ofReal (5 * (1 / 2 : ℝ) ^ k) =
            ENNReal.ofReal (∑' k : ℕ, 5 * (1 / 2 : ℝ) ^ k) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
            ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 5)]
        rw [h1]; exact ENNReal.ofReal_ne_top
      refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum hle_k) ?_)
      rw [ENNReal.tsum_mul_right]
      exact ENNReal.mul_lt_top hsum_geo.lt_top hfin_I.lt_top
    have hswap := MeasureTheory.integral_tsum hterm_meas hterm_sum_int
    -- LHS of hswap = ∫ exp(-2πi ⟨x,y⟩) * ((1-z)⁻² exp(-α ‖x‖²)) = (1-z)⁻² * (𝓕 gaussianSchwartz α) y!
    have hlhs : ∫ x : E4, ∑' k : ℕ, term k x =
        ((((1 - z)⁻¹ ^ 2 * (Real.pi / α) ^ 2 * Real.exp (-(Real.pi ^ 2 / α) * ‖y‖ ^ 2) : ℝ) : ℂ)) := by
      have hpt : ∀ x : E4, ∑' k : ℕ, term k x =
          (((1 - z)⁻¹ ^ 2 : ℝ) : ℂ) *
            (Complex.exp (((-2 * Real.pi * ⟪x, y⟫_ℝ : ℝ) : ℂ) * Complex.I) * gaussianSchwartz α hα_pos x) := by
        intro x
        dsimp only [term]
        rw [tsum_mul_left, hspace x, gaussianSchwartz_apply]
        push_cast; ring
      simp_rw [hpt, integral_const_mul]
      have hft := fourier_gaussianSchwartz α hα_pos y
      rw [SchwartzMap.fourier_coe, Real.fourier_eq'] at hft
      simp only [smul_eq_mul] at hft
      rw [hft]; push_cast; ring
    -- RHS of hswap = ∑' k, z^k * a k!
    have hrhs : ∑' k : ℕ, ∫ x : E4, term k x = ∑' k : ℕ, (z : ℂ) ^ k * a k := by
      congr 1; ext k
      dsimp only [term, a]
      rw [Real.fourier_eq']
      have : (fun x : E4 => Complex.exp (((-2 * Real.pi * ⟪x, y⟫_ℝ : ℝ) : ℂ) * Complex.I) * ((z : ℂ) ^ k * g k x)) =
          fun x : E4 => (z : ℂ) ^ k * (Complex.exp (((-2 * Real.pi * ⟪x, y⟫_ℝ : ℝ) : ℂ) * Complex.I) • g k x) := by
        ext x; simp [smul_eq_mul]; ring
      rw [this, integral_const_mul]
    rw [← hrhs, ← hswap, hlhs, hfreq]
  exact power_series_coeff_eq (δ := 1 / 10) (M := M) (r := 5) (by norm_num) hM0 (by norm_num)
    (by norm_num) ha_bd hb_bd hgen_eq j

/-- Existence of the radial Schwartz function `f ∈ 𝓢(E4, ℂ)` with
`f(x) = exp(-4 ‖x‖²) P(8 ‖x‖²)` and
`(𝓕 f)(y) = (π / 4)² exp(-π² ‖y‖² / 4) Q(π² ‖y‖² / 2)`. -/
theorem exists_laguerre_fourier_pair :
    ∃ f : 𝓢(E4, ℂ),
      (∀ x : E4, f x = ((Real.exp (-4 * ‖x‖ ^ 2) * P_eval (8 * ‖x‖ ^ 2) : ℝ) : ℂ)) ∧
      (∀ y : E4, (𝓕 f) y =
        (((Real.pi / 4) ^ 2 * Real.exp (-Real.pi ^ 2 * ‖y‖ ^ 2 / 4) *
          Q_eval (Real.pi ^ 2 * ‖y‖ ^ 2 / 2) : ℝ) : ℂ)) := by
  -- Construct f as a finite linear combination of (x ↦ ‖x‖^(2k)) • gaussianSchwartz 4
  have htg_norm2 : Function.HasTemperateGrowth (fun x : E4 => (‖x‖ ^ 2 : ℝ)) :=
    Function.hasTemperateGrowth_norm_sq E4
  have htg_pow : ∀ k : ℕ, Function.HasTemperateGrowth (fun x : E4 => ((8 * ‖x‖ ^ 2) ^ k : ℝ)) := fun k => by
    have h8 : Function.HasTemperateGrowth (fun x : E4 => (8 : ℝ) * ‖x‖ ^ 2) :=
      (Function.HasTemperateGrowth.const (8 : ℝ)).mul htg_norm2
    exact h8.pow k
  have htg_lag : ∀ j : ℕ, Function.HasTemperateGrowth (fun x : E4 => laguerre1 j (8 * ‖x‖ ^ 2)) := by
    intro j
    unfold laguerre1
    refine Function.HasTemperateGrowth.sum fun k _ => ?_
    exact (Function.HasTemperateGrowth.const _).mul (htg_pow k)
  have htg_P : Function.HasTemperateGrowth (fun x : E4 => (P_eval (8 * ‖x‖ ^ 2) : ℂ)) := by
    have hR : Function.HasTemperateGrowth (fun x : E4 => P_eval (8 * ‖x‖ ^ 2)) := by
      unfold P_eval
      refine Function.HasTemperateGrowth.sum fun j _ => ?_
      exact (Function.HasTemperateGrowth.const _).mul (htg_lag j.1)
    exact Complex.ofRealCLM.hasTemperateGrowth.comp hR
  let g4 : 𝓢(E4, ℂ) := gaussianSchwartz 4 (by norm_num)
  let f : 𝓢(E4, ℂ) := SchwartzMap.smulLeftCLM ℂ (fun x : E4 => (P_eval (8 * ‖x‖ ^ 2) : ℂ)) g4
  refine ⟨f, ?_, ?_⟩
  · intro x
    simp only [f, SchwartzMap.smulLeftCLM_apply_apply htg_P, g4, gaussianSchwartz_apply, smul_eq_mul]
    push_cast; ring
  · intro y
    -- Write f as ∑ j : Fin 22, c_j • g_j and use linearity of 𝓕 + fourier_laguerre_gaussian!
    let gj : Fin 22 → 𝓢(E4, ℂ) := fun j =>
      SchwartzMap.smulLeftCLM ℂ (fun x : E4 => (laguerre1 j.1 (8 * ‖x‖ ^ 2) : ℂ)) g4
    have hgj_apply : ∀ (j : Fin 22) (x : E4),
        gj j x = ((Real.exp (-4 * ‖x‖ ^ 2) * laguerre1 j.1 (8 * ‖x‖ ^ 2) : ℝ) : ℂ) := fun j x => by
      have htg_j : Function.HasTemperateGrowth (fun x : E4 => (laguerre1 j.1 (8 * ‖x‖ ^ 2) : ℂ)) :=
        Complex.ofRealCLM.hasTemperateGrowth.comp (htg_lag j.1)
      simp only [gj, SchwartzMap.smulLeftCLM_apply_apply htg_j, g4, gaussianSchwartz_apply, smul_eq_mul]
      push_cast; ring
    have hf_eq : f = ∑ j : Fin 22, ((cCoeff j : ℝ) : ℂ) • gj j := by
      ext x
      have hl : f x = (P_eval (8 * ‖x‖ ^ 2) : ℂ) * ((Real.exp (-4 * ‖x‖ ^ 2) : ℝ) : ℂ) := by
        dsimp only [f]
        rw [SchwartzMap.smulLeftCLM_apply_apply htg_P]
        simp [g4, smul_eq_mul]
      rw [hl]
      simp only [SchwartzMap.sum_apply, SchwartzMap.smul_apply, smul_eq_mul, hgj_apply, P_eval]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hf_eq]
    have hFsum : 𝓕 (∑ j : Fin 22, ((cCoeff j : ℝ) : ℂ) • gj j) =
        ∑ j : Fin 22, ((cCoeff j : ℝ) : ℂ) • 𝓕 (gj j) := by
      change SchwartzMap.fourierTransformCLM ℂ (∑ j : Fin 22, ((cCoeff j : ℝ) : ℂ) • gj j) =
        ∑ j : Fin 22, ((cCoeff j : ℝ) : ℂ) • SchwartzMap.fourierTransformCLM ℂ (gj j)
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => map_smul _ _ _
    rw [hFsum]
    simp only [SchwartzMap.sum_apply, SchwartzMap.smul_apply, smul_eq_mul]
    have hterm : ∀ j : Fin 22, (𝓕 (gj j)) y =
        (((-1 : ℝ) ^ j.1 * (Real.pi / 4) ^ 2 * Real.exp (-Real.pi ^ 2 * ‖y‖ ^ 2 / 4) *
          laguerre1 j.1 (Real.pi ^ 2 * ‖y‖ ^ 2 / 2) : ℝ) : ℂ) := by
      intro j
      rw [SchwartzMap.fourier_coe]
      have hfun : (gj j : E4 → ℂ) = fun x => ((Real.exp (-4 * ‖x‖ ^ 2) * laguerre1 j.1 (8 * ‖x‖ ^ 2) : ℝ) : ℂ) :=
        funext (hgj_apply j)
      rw [hfun]
      exact fourier_laguerre_gaussian j.1 y
    simp_rw [hterm]
    unfold Q_eval
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring

/-- **Part I §4 (Fourier duality bound from the Laguerre–Gaussian pair):**
For any Borel measures `γ, η` on `E4` satisfying:
- `γ {0} ≥ 1 / 2`,
- `η|_{B(0, 1)} = δ₀` (meaning `η {0} = 1` and `η (Metric.ball 0 1 \ {0}) = 0`),
- `∫ f dη = 4 ∫ (𝓕 f) dγ` (with both sides integrable) for all `f : 𝓢(E4, ℂ)`,
we have `η (Metric.sphere 0 1) < ENNReal.ofReal (26434 / 1000)`. -/
theorem first_shell_mass_lt_of_duality (γ η : Measure E4)
    (hγ0 : (1 / 2 : ℝ≥0∞) ≤ γ {0})
    (hη0 : η {0} = 1)
    (hηgap : η (Metric.ball (0 : E4) 1 \ {0}) = 0)
    (hdual : ∀ f : 𝓢(E4, ℂ),
      Integrable f η ∧ Integrable (fun x : E4 => (𝓕 f) x) γ ∧
      ∫ ξ : E4, f ξ ∂η = 4 * ∫ x : E4, (𝓕 f) x ∂γ) :
    η (Metric.sphere (0 : E4) 1) < ENNReal.ofReal (26434 / 1000) := by
  obtain ⟨f, hf_val, hF_val⟩ := exists_laguerre_fourier_pair
  obtain ⟨hf_int, hF_int, heq_C⟩ := hdual f
  let fr : E4 → ℝ := fun x => Real.exp (-4 * ‖x‖ ^ 2) * P_eval (8 * ‖x‖ ^ 2)
  let Fr : E4 → ℝ := fun y =>
    (Real.pi / 4) ^ 2 * Real.exp (-Real.pi ^ 2 * ‖y‖ ^ 2 / 4) * Q_eval (Real.pi ^ 2 * ‖y‖ ^ 2 / 2)
  have hf_re : ∀ x, (f x).re = fr x := fun x => by rw [hf_val x]; rfl
  have hF_re : ∀ y, ((𝓕 f) y).re = Fr y := fun y => by rw [hF_val y]; rfl
  have hfr_int : Integrable fr η := by
    have := Complex.reCLM.integrable_comp hf_int
    simpa [hf_re] using this
  have hFr_int : Integrable Fr γ := by
    have := Complex.reCLM.integrable_comp hF_int
    simpa [hF_re] using this
  have hreal_eq : ∫ ξ : E4, fr ξ ∂η = 4 * ∫ x : E4, Fr x ∂γ := by
    have h1 := congrArg Complex.re heq_C
    have hL : (∫ ξ : E4, f ξ ∂η).re = ∫ ξ : E4, fr ξ ∂η := by
      have := Complex.reCLM.integral_comp_comm hf_int
      simpa [hf_re] using this.symm
    have hR : (4 * ∫ x : E4, (𝓕 f) x ∂γ).re = 4 * ∫ x : E4, Fr x ∂γ := by
      have hre := Complex.reCLM.integral_comp_comm hF_int
      have hre' : (∫ x : E4, (𝓕 f) x ∂γ).re = ∫ x : E4, Fr x ∂γ := by simpa [hF_re] using hre.symm
      rw [← hre']
      simp
    rw [← hL, ← hR, h1]
  -- Lower bound on RHS: Fr ≥ 0 everywhere, Fr 0 = (π/4)² * Q(0) > 0, so γ {0} < ⊤ and RHS ≥ (π²/8) * Q(0)!
  have hFr_pos : ∀ y : E4, 0 < Fr y := fun y => by
    dsimp only [Fr]
    have hQ : 0 < Q_eval (Real.pi ^ 2 * ‖y‖ ^ 2 / 2) := Q_eval_pos (by positivity)
    positivity
  have hγ0_fin : γ {0} < ⊤ := by
    have h1 := hFr_int.integrableOn (s := ({0} : Set E4))
    have hconst : IntegrableOn (fun _ : E4 => Fr 0) ({0} : Set E4) γ :=
      h1.congr_fun (fun x hx => by rw [Set.mem_singleton_iff.mp hx]) (measurableSet_singleton 0)
    have hlt := (integrableOn_const_iff (C := Fr 0)).mp hconst
    rcases hlt with h0 | hfin
    · exact ((hFr_pos 0).ne' (enorm_eq_zero.mp h0)).elim
    · exact hfin
  have hrhs_ge : (Real.pi ^ 2 / 8) * Q_eval 0 ≤ 4 * ∫ x : E4, Fr x ∂γ := by
    have h1 : ∫ x in ({0} : Set E4), Fr x ∂γ ≤ ∫ x : E4, Fr x ∂γ :=
      setIntegral_le_integral hFr_int (Filter.Eventually.of_forall fun x => (hFr_pos x).le)
    have h2 : ∫ x in ({0} : Set E4), Fr x ∂γ = (γ {0}).toReal * Fr 0 := by
      have hc : ∫ x in ({0} : Set E4), Fr x ∂γ = ∫ _ in ({0} : Set E4), Fr 0 ∂γ :=
        setIntegral_congr_fun (measurableSet_singleton 0) (fun x hx => by rw [Set.mem_singleton_iff.mp hx])
      rw [hc, setIntegral_const, smul_eq_mul, Measure.real]
    have hγ_real : (1 / 2 : ℝ) ≤ (γ {0}).toReal := by
      have h := ENNReal.toReal_mono hγ0_fin.ne hγ0
      simpa using h
    have hFr0 : Fr 0 = (Real.pi / 4) ^ 2 * Q_eval 0 := by simp [Fr]
    have hQ0 : 0 < Q_eval 0 := Q_eval_pos le_rfl
    have h3 : (1 / 2 : ℝ) * ((Real.pi / 4) ^ 2 * Q_eval 0) ≤ (γ {0}).toReal * Fr 0 := by
      rw [hFr0]; exact mul_le_mul_of_nonneg_right hγ_real (by positivity)
    linarith
  -- Upper bound on LHS: split E4 into {0}, ball 0 1 \ {0}, sphere 0 1, and {ξ | 1 < ‖ξ‖}!
  let S1 : Set E4 := Metric.sphere (0 : E4) 1
  let B0 : Set E4 := Metric.ball (0 : E4) 1 \ {0}
  let Out : Set E4 := {ξ : E4 | 1 < ‖ξ‖}
  have hS1_meas : MeasurableSet S1 := Metric.isClosed_sphere.measurableSet
  have hB0_meas : MeasurableSet B0 := Metric.isOpen_ball.measurableSet.diff (measurableSet_singleton 0)
  have hOut_meas : MeasurableSet Out := (isOpen_lt continuous_const continuous_norm).measurableSet
  have hP8_neg : P_eval 8 < 0 := P_eval_neg (by norm_num)
  have hfr_S1 : ∀ ξ ∈ S1, fr ξ = Real.exp (-4) * P_eval 8 := fun ξ hξ => by
    have hn : ‖ξ‖ = 1 := by simpa [S1] using hξ
    simp [fr, hn]
  have hS1_fin : η S1 < ⊤ := by
    have h1 := hfr_int.integrableOn (s := S1)
    have hconst : IntegrableOn (fun _ : E4 => Real.exp (-4) * P_eval 8) S1 η :=
      h1.congr_fun hfr_S1 hS1_meas
    have hlt := (integrableOn_const_iff (C := Real.exp (-4) * P_eval 8)).mp hconst
    rcases hlt with h0 | hfin
    · exfalso; have hne : Real.exp (-4) * P_eval 8 < 0 := mul_neg_of_pos_of_neg (Real.exp_pos _) hP8_neg
      have h0' : Real.exp (-4) * P_eval 8 = 0 := enorm_eq_zero.mp h0
      linarith
    · exact hfin
  have hOut_le0 : ∫ ξ in Out, fr ξ ∂η ≤ 0 := by
    refine setIntegral_nonpos hOut_meas fun ξ hξ => ?_
    have hn : 1 < ‖ξ‖ := hξ
    have h8 : (8 : ℝ) ≤ 8 * ‖ξ‖ ^ 2 := by nlinarith
    have hP : P_eval (8 * ‖ξ‖ ^ 2) < 0 := P_eval_neg h8
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) hP.le
  have hB0_eq0 : ∫ ξ in B0, fr ξ ∂η = 0 := by
    rw [Measure.restrict_eq_zero.mpr hηgap, integral_zero_measure]
  have h0_eq : ∫ ξ in ({0} : Set E4), fr ξ ∂η = P_eval 0 := by
    have hc : ∫ ξ in ({0} : Set E4), fr ξ ∂η = ∫ _ in ({0} : Set E4), fr 0 ∂η :=
      setIntegral_congr_fun (measurableSet_singleton 0) (fun x hx => by rw [Set.mem_singleton_iff.mp hx])
    rw [hc, setIntegral_const, smul_eq_mul, Measure.real, hη0]
    simp [fr]
  have hS1_eq : ∫ ξ in S1, fr ξ ∂η = (η S1).toReal * (Real.exp (-4) * P_eval 8) := by
    rw [setIntegral_congr_fun hS1_meas hfr_S1, setIntegral_const, smul_eq_mul, Measure.real]
  -- Partition E4 = ({0} ∪ B0) ∪ (S1 ∪ Out)
  have huniv_eq : (Set.univ : Set E4) = (({0} : Set E4) ∪ B0) ∪ (S1 ∪ Out) := by
    ext ξ; simp only [Set.mem_univ, Set.mem_union, Set.mem_singleton_iff, B0, Set.mem_diff,
      Metric.mem_ball, dist_zero_right, S1, Metric.mem_sphere, Out, Set.mem_setOf_eq, true_iff]
    rcases lt_trichotomy ‖ξ‖ 1 with hlt | heq | hgt
    · by_cases h0 : ξ = 0
      · exact Or.inl (Or.inl h0)
      · exact Or.inl (Or.inr ⟨hlt, h0⟩)
    · exact Or.inr (Or.inl heq)
    · exact Or.inr (Or.inr hgt)
  have hd1 : Disjoint ({0} : Set E4) B0 := Set.disjoint_left.mpr fun _ hx h => h.2 hx
  have hd2 : Disjoint S1 Out := Set.disjoint_left.mpr fun ξ hx h => by
    have h1 : ‖ξ‖ = 1 := by simpa [S1] using hx
    have h2 : 1 < ‖ξ‖ := h
    linarith
  have hd3 : Disjoint (({0} : Set E4) ∪ B0) (S1 ∪ Out) := Set.disjoint_left.mpr fun ξ h1 h2 => by
    have hlt1 : ‖ξ‖ < 1 := by
      rcases h1 with h0 | h
      · have hξ0 : ξ = 0 := Set.mem_singleton_iff.mp h0
        rw [hξ0, norm_zero]; norm_num
      · simpa [B0, Metric.mem_ball, dist_zero_right] using h.1
    have hge1 : 1 ≤ ‖ξ‖ := by
      rcases h2 with h | h
      · have h1 : ‖ξ‖ = 1 := by simpa [S1] using h
        exact le_of_eq h1.symm
      · exact le_of_lt h
    linarith
  have hsplit_all : ∫ ξ : E4, fr ξ ∂η =
      (∫ ξ in ({0} : Set E4), fr ξ ∂η) + (∫ ξ in B0, fr ξ ∂η) +
      ((∫ ξ in S1, fr ξ ∂η) + (∫ ξ in Out, fr ξ ∂η)) := by
    rw [← setIntegral_univ, huniv_eq,
      setIntegral_union hd3 (hS1_meas.union hOut_meas) hfr_int.integrableOn hfr_int.integrableOn,
      setIntegral_union hd1 hB0_meas hfr_int.integrableOn hfr_int.integrableOn,
      setIntegral_union hd2 hOut_meas hfr_int.integrableOn hfr_int.integrableOn]
  have hlhs_le : ∫ ξ : E4, fr ξ ∂η ≤ P_eval 0 + (η S1).toReal * (Real.exp (-4) * P_eval 8) := by
    rw [hsplit_all, h0_eq, hB0_eq0, hS1_eq, add_zero]
    linarith
  -- Combine with BernsteinCert.numerical_upper_bound!
  have hineq : (η S1).toReal * (Real.exp (-4) * (-P_eval 8)) ≤ P_eval 0 - (Real.pi ^ 2 / 8) * Q_eval 0 := by
    linarith
  have hpos_den : 0 < Real.exp (-4) * (-P_eval 8) := mul_pos (Real.exp_pos _) (by linarith)
  have htoReal_lt : (η S1).toReal < 26434 / 1000 := by
    have h1 : (η S1).toReal ≤ (P_eval 0 - (Real.pi ^ 2 / 8) * Q_eval 0) / (Real.exp (-4) * (-P_eval 8)) :=
      (le_div_iff₀ hpos_den).mpr hineq
    have h2 : (P_eval 0 - (Real.pi ^ 2 / 8) * Q_eval 0) / (Real.exp (-4) * (-P_eval 8)) =
        (Real.exp 4 / (-P_eval 8)) * (P_eval 0 - (Real.pi ^ 2 / 8) * Q_eval 0) := by
      rw [Real.exp_neg]; field_simp
    rw [P_eval_zero, Q_eval_zero, P_eval_eight] at h1 h2
    have hnum := BernsteinCert.numerical_upper_bound
    have hneg_eq : -(-(19489648341883275528022 / 194896477400625 : ℝ)) =
        19489648341883275528022 / 194896477400625 := by ring
    rw [hneg_eq] at h1 h2
    linarith
  rw [← ENNReal.ofReal_toReal hS1_fin.ne]
  exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr htoReal_lt

end FirstShell.LaguerreFourier
