-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import FirstShell.Proofs.CampbellDiffraction
public import FirstShell.Proofs.LaguerreFourier
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-!
# Determinant-One Gaussian Comparison (Part I §2, Theorem 2)

Version 1.00. Proves Theorem 2 Part 1 of the first diffraction shell paper:
if a stationary unit-gap law `P` (with diffraction `η`) satisfies
`∫_{S³} exp(-ξᵀ B ξ) dη(ξ) < 24` for some real symmetric trace-free `4 × 4` matrix `B`,
then for every sufficiently small `a > 0` there exists a simple locally finite configuration `Y`
of centered half-density with `Y.gaussianEnergy a < ENNReal.ofReal (energyD4 a)`.
-/

@[expose] public section
noncomputable section

namespace FirstShell.GaussianComparison

open Real MeasureTheory Filter FirstShell.UnitGapBasics FirstShell.CampbellDiffraction FirstShell.LaguerreFourier
open scoped InnerProductSpace Matrix ENNReal Classical
open FourierTransform
open scoped SchwartzMap Topology

private def deform (A : E4 ≃L[ℝ] E4) (X : CountingMeasure) :
    CountingMeasure where
  mult x := X.mult (A.symm x)
  finite_support r := by
    obtain ⟨C, hCpos, hC⟩ := A.symm.toContinuousLinearMap.bound
    refine ((X.finite_support (C * max 0 r + 1)).image A).subset ?_
    intro x hx
    refine ⟨A.symm x, ⟨?_, hx.2⟩, A.apply_symm_apply x⟩
    have h1 : ‖A.symm x‖ ≤ C * ‖x‖ := hC x
    have h2 : ‖x‖ < r := hx.1
    have hr0 : 0 ≤ r := le_trans (norm_nonneg x) h2.le
    have h3 : C * ‖x‖ ≤ C * max 0 r := by
      rw [max_eq_right hr0]
      exact mul_le_mul_of_nonneg_left h2.le hCpos.le
    linarith

private lemma deform_simple (A : E4 ≃L[ℝ] E4) {X : CountingMeasure}
    (hX : X.Simple) : (deform A X).Simple := by
  intro x
  exact hX (A.symm x)

private lemma deform_halfDensity (A : E4 ≃L[ℝ] E4)
    (hdet : |LinearMap.det (A : E4 →ₗ[ℝ] E4)| = 1)
    {X : CountingMeasure} (htb : X.TranslationBounded) (hgap : X.UnitGap) :
    (deform A X).HalfDensity := by
  exact unitGap_halfDensity_det_one htb hgap A hdet

private def spatialGaussian (A : E4 ≃L[ℝ] E4) (a : ℝ) (x : E4) : ℝ :=
  Real.exp (-a * ‖A x‖ ^ 2)

private def frequencyGaussian (A : E4 ≃L[ℝ] E4) (T : ℝ) (x : E4) : ℝ :=
  Real.exp (-T * ‖A.symm x‖ ^ 2)

private lemma spatialGaussian_nonneg (A : E4 ≃L[ℝ] E4) (a : ℝ) (x : E4) :
    0 ≤ spatialGaussian A a x :=
  (Real.exp_pos _).le

private lemma frequencyGaussian_nonneg (A : E4 ≃L[ℝ] E4) (T : ℝ) (x : E4) :
    0 ≤ frequencyGaussian A T x :=
  (Real.exp_pos _).le

private lemma spatialGaussian_continuous (A : E4 ≃L[ℝ] E4) (a : ℝ) :
    Continuous (spatialGaussian A a) := by
  unfold spatialGaussian
  fun_prop

private lemma frequencyGaussian_continuous (A : E4 ≃L[ℝ] E4) (T : ℝ) :
    Continuous (frequencyGaussian A T) := by
  unfold frequencyGaussian
  fun_prop

private lemma diagonal_inner
    (b : Module.Basis (Fin 4) ℝ E4)
    (hb : ∀ i j, ⟪b i, b j⟫_ℝ = if i = j then 1 else 0)
    (L : E4 →ₗ[ℝ] E4) (d : Fin 4 → ℝ)
    (hL : ∀ i, L (b i) = d i • b i) (x y : E4) :
    ⟪x, L y⟫_ℝ = ∑ i : Fin 4, d i * (b.repr y i * b.repr x i) := by
  have hcoord (z : E4) (i : Fin 4) :
      ⟪z, b i⟫_ℝ = b.repr z i := by
    calc
      ⟪z, b i⟫_ℝ =
          ⟪∑ j : Fin 4, b.repr z j • b j, b i⟫_ℝ := by
            rw [b.sum_repr]
      _ = b.repr z i := by
        rw [sum_inner]
        simp [real_inner_smul_left, hb]
  calc
    ⟪x, L y⟫_ℝ =
        ⟪x, L (∑ i : Fin 4, b.repr y i • b i)⟫_ℝ := by
          rw [b.sum_repr]
    _ = ∑ i : Fin 4, d i * (b.repr y i * b.repr x i) := by
      rw [map_sum, inner_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [map_smul, hL, real_inner_smul_right, real_inner_smul_right,
        hcoord]
      ring

private lemma diagonal_self_adjoint
    (b : Module.Basis (Fin 4) ℝ E4)
    (hb : ∀ i j, ⟪b i, b j⟫_ℝ = if i = j then 1 else 0)
    (L : E4 →ₗ[ℝ] E4) (d : Fin 4 → ℝ)
    (hL : ∀ i, L (b i) = d i • b i) (x y : E4) :
    ⟪L x, y⟫_ℝ = ⟪x, L y⟫_ℝ := by
  rw [← real_inner_comm (L x) y, diagonal_inner b hb L d hL,
    diagonal_inner b hb L d hL]
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

private lemma diagonal_det
    (b : Module.Basis (Fin 4) ℝ E4)
    (L : E4 →ₗ[ℝ] E4) (d : Fin 4 → ℝ)
    (hL : ∀ i, L (b i) = d i • b i) :
    LinearMap.det L = ∏ i : Fin 4, d i := by
  have hm : LinearMap.toMatrix b b L = Matrix.diagonal d := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [LinearMap.toMatrix_apply, hL]
    · simp [LinearMap.toMatrix_apply, hL, Matrix.diagonal_apply,
        hij, Ne.symm hij]
  rw [← LinearMap.det_toMatrix b, hm, Matrix.det_diagonal]

private lemma scaled_eigenvalue_bound (T w : ℝ) (hT : 0 < T) :
    T + w ≤ T * (Real.exp (w / (2 * T)) * Real.exp (w / (2 * T))) := by
  rw [← Real.exp_add]
  have he : w / (2 * T) + w / (2 * T) = w / T := by
    field_simp
    <;> ring
  rw [he]
  calc
    T + w = T * (w / T + 1) := by
      field_simp
      <;> ring
    _ ≤ T * Real.exp (w / T) :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hT.le

private lemma diagonal_deformation
    (B : E4 →ₗ[ℝ] E4)
    (b : Module.Basis (Fin 4) ℝ E4)
    (hb : ∀ i j, ⟪b i, b j⟫_ℝ = if i = j then 1 else 0)
    (w : Fin 4 → ℝ) (hw : ∑ i, w i = 0)
    (heig : ∀ i, B (b i) = w i • b i)
    (T : ℝ) (hT : 0 < T) :
    ∃ A : E4 ≃L[ℝ] E4,
      |LinearMap.det (A : E4 →ₗ[ℝ] E4)| = 1 ∧
      (∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) ∧
      ∀ x, T * ‖x‖ ^ 2 + ⟪x, B x⟫_ℝ ≤ T * ‖A.symm x‖ ^ 2 := by
  let d : Fin 4 → ℝ := fun i => Real.exp (-(w i) / (2 * T))
  let e : Fin 4 → ℝ := fun i => Real.exp (w i / (2 * T))
  let L : E4 →ₗ[ℝ] E4 := b.constr ℝ (fun i => d i • b i)
  let S : E4 →ₗ[ℝ] E4 := b.constr ℝ (fun i => e i • b i)
  have hL (i) : L (b i) = d i • b i := by
    simp [L]
  have hS (i) : S (b i) = e i • b i := by
    simp [S]
  have hde (i) : d i * e i = 1 := by
    dsimp [d, e]
    rw [← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]
  have hSL : S.comp L = LinearMap.id := by
    apply b.ext
    intro i
    simp only [LinearMap.comp_apply, hL, map_smul, hS, smul_smul,
      hde, one_smul, LinearMap.id_apply]
  have hLS : L.comp S = LinearMap.id := by
    apply b.ext
    intro i
    simp only [LinearMap.comp_apply, hS, map_smul, hL, smul_smul,
      mul_comm (e i) (d i), hde, one_smul, LinearMap.id_apply]
  let E : E4 ≃ₗ[ℝ] E4 :=
    { toLinearMap := L
      invFun := S
      left_inv := fun x => DFunLike.congr_fun hSL x
      right_inv := fun x => DFunLike.congr_fun hLS x }
  let A : E4 ≃L[ℝ] E4 := E.toContinuousLinearEquiv
  refine ⟨A, ?_, ?_, ?_⟩
  · change |LinearMap.det L| = 1
    rw [diagonal_det b L d hL]
    dsimp [d]
    rw [← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib,
      hw, neg_zero, zero_div, Real.exp_zero, abs_one]
  · intro x y
    exact diagonal_self_adjoint b hb L d hL x y
  · intro x
    change T * ‖x‖ ^ 2 + ⟪x, B x⟫_ℝ ≤ T * ‖S x‖ ^ 2
    have hSS (i) :
        (S.comp S) (b i) = (e i * e i) • b i := by
      rw [LinearMap.comp_apply, hS, map_smul, hS, smul_smul]
    have hid (i) : (LinearMap.id : E4 →ₗ[ℝ] E4) (b i) =
        (1 : ℝ) • b i := by simp
    have hx :
        ‖x‖ ^ 2 = ∑ i : Fin 4, (1 : ℝ) * (b.repr x i * b.repr x i) := by
      simpa only [LinearMap.id_apply, real_inner_self_eq_norm_sq] using
        diagonal_inner b hb LinearMap.id (fun _ => 1) hid x x
    have hsx : ‖S x‖ ^ 2 =
        ∑ i : Fin 4, (e i * e i) * (b.repr x i * b.repr x i) := by
      calc
        ‖S x‖ ^ 2 = ⟪S x, S x⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
        _ = ⟪x, (S.comp S) x⟫_ℝ :=
          diagonal_self_adjoint b hb S e hS x (S x)
        _ = _ := diagonal_inner b hb (S.comp S) (fun i => e i * e i) hSS x x
    rw [hx, hsx, diagonal_inner b hb B w heig, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum ?_
    intro i _
    have hi : T + w i ≤ T * (e i * e i) :=
      scaled_eigenvalue_bound T (w i) hT
    have hm := mul_le_mul_of_nonneg_right hi (mul_self_nonneg (b.repr x i))
    linarith

private lemma symmetric_eigenbasis
    (B : Matrix (Fin 4) (Fin 4) ℝ) (hBsym : B.IsSymm) (hBtr : B.trace = 0) :
    ∃ (b : Module.Basis (Fin 4) ℝ E4) (w : Fin 4 → ℝ),
      (∀ i j, ⟪b i, b j⟫_ℝ = if i = j then 1 else 0) ∧
      (∑ i, w i = 0) ∧
      ∀ i, B.toEuclideanLin (b i) = w i • b i := by
  have hB : B.IsHermitian := by
    change Bᴴ = B
    ext i j
    have h : B j i = B i j := congrFun (congrFun hBsym i) j
    simpa using h
  let b := hB.eigenvectorBasis
  refine ⟨b.toBasis, hB.eigenvalues, ?_, ?_, ?_⟩
  · intro i j
    change ⟪b i, b j⟫_ℝ = _
    exact (orthonormal_iff_ite.mp b.orthonormal) i j
  · simpa [hBtr] using hB.trace_eq_sum_eigenvalues.symm
  · intro i
    change B.toEuclideanLin (hB.eigenvectorBasis i) =
      hB.eigenvalues i • hB.eigenvectorBasis i
    ext j
    simpa using congrFun (hB.mulVec_eigenvectorBasis i) j

private lemma exists_deformation
    (B : Matrix (Fin 4) (Fin 4) ℝ) (hBsym : B.IsSymm) (hBtr : B.trace = 0)
    (T : ℝ) (hT : 0 < T) :
    ∃ A : E4 ≃L[ℝ] E4,
      |LinearMap.det (A : E4 →ₗ[ℝ] E4)| = 1 ∧
      (∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) ∧
      ∀ x, T * ‖x‖ ^ 2 + ⟪x, B.toEuclideanLin x⟫_ℝ ≤
        T * ‖A.symm x‖ ^ 2 := by
  obtain ⟨b, w, hb, hw, heig⟩ := symmetric_eigenbasis B hBsym hBtr
  exact diagonal_deformation B.toEuclideanLin b hb w hw heig T hT

private lemma det_one_preserves_volume
    (A : E4 ≃L[ℝ] E4)
    (hdet : |LinearMap.det (A : E4 →ₗ[ℝ] E4)| = 1) :
    MeasurePreserving A (volume : Measure E4) (volume : Measure E4) := by
  have hn : LinearMap.det (A : E4 →ₗ[ℝ] E4) ≠ 0 := by
    intro h
    rw [h, abs_zero] at hdet
    exact zero_ne_one hdet
  refine ⟨A.continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply A.continuous.measurable hs]
  change volume ((A : E4 →ₗ[ℝ] E4) ⁻¹' s) = volume s
  rw [Measure.addHaar_preimage_linearMap volume hn]
  simp [abs_inv, hdet]

private lemma gaussian_polynomial_bound (T : ℝ) (hT : 0 < T) (m : ℕ) :
    ∃ D : ℝ, ∀ r : ℝ, 0 ≤ r →
      (1 + r) ^ m * Real.exp (-T * r ^ 2) ≤ D := by
  let t := T / ((m : ℝ) + 1)
  have ht : 0 < t := by unfold t; positivity
  have htT : t * ((m : ℝ) + 1) = T := by
    unfold t
    exact div_mul_cancel₀ _ (by positivity)
  refine ⟨(2 + t⁻¹) ^ m, ?_⟩
  intro r hr
  have htr : 0 ≤ t * r ^ 2 := by positivity
  have hr' : 1 + r ≤ (2 + t⁻¹) * Real.exp (t * r ^ 2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp (t * r ^ 2)) (by positivity))
    have he : t⁻¹ * (t * r ^ 2) = r ^ 2 := inv_mul_cancel_left₀ ht.ne' _
    linarith only [he, htr, sq_nonneg (r - 1), sq_nonneg r,
      inv_nonneg.mpr ht.le]
  have hp := pow_le_pow_left₀ (by positivity) hr' m
  rw [mul_pow] at hp
  have he : Real.exp (t * r ^ 2) ^ m * Real.exp (-T * r ^ 2) ≤ 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_one_iff]
    have hh : t * ((m : ℝ) + 1) * r ^ 2 = T * r ^ 2 :=
      congrArg (fun u : ℝ => u * r ^ 2) htT
    linarith only [hh, htr]
  calc
    _ ≤ ((2 + t⁻¹) ^ m * Real.exp (t * r ^ 2) ^ m) *
        Real.exp (-T * r ^ 2) :=
      mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
    _ ≤ (2 + t⁻¹) ^ m := by
      rw [mul_assoc]
      exact mul_le_of_le_one_right (by positivity) he

private lemma uniform_temperate_bound
    (q : E4 → ℝ) (hq : q.HasTemperateGrowth) (n : ℕ) :
    ∃ (l : ℕ) (C : ℝ), 1 ≤ C ∧
      ∀ j : ℕ, j ≤ n → ∀ x : E4,
        ‖iteratedFDeriv ℝ j q x‖ ≤ C * (1 + ‖x‖) ^ l := by
  have hsingle (j : ℕ) :
      ∃ (l : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ x : E4,
        ‖iteratedFDeriv ℝ j q x‖ ≤ C * (1 + ‖x‖) ^ l := by
    obtain ⟨l, C, h⟩ := hq.2 j
    refine ⟨l, max 1 C, le_max_left _ _, ?_⟩
    intro x
    have hx : ‖iteratedFDeriv ℝ j q x‖ ≤ C * (1 + ‖x‖) ^ l := by
      first
      | exact h x
      | exact h.2 x
    exact hx.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  induction n with
  | zero =>
    obtain ⟨l, C, hC, h⟩ := hsingle 0
    refine ⟨l, C, hC, ?_⟩
    intro j hj
    rw [Nat.eq_zero_of_le_zero hj]
    exact h
  | succ n ih =>
    obtain ⟨l, C, hC, h⟩ := ih
    obtain ⟨k, D, hD, hd⟩ := hsingle (n + 1)
    have hmax : 1 ≤ max C D := hC.trans (le_max_left _ _)
    refine ⟨max l k, max C D, hmax, ?_⟩
    intro j hj x
    have hx : 1 ≤ 1 + ‖x‖ := by simp
    have hpos : 0 ≤ max C D := zero_le_one.trans hmax
    rcases Nat.eq_or_lt_of_le hj with he | he
    · subst j
      refine (hd x).trans ?_
      exact mul_le_mul (le_max_right _ _)
        (pow_le_pow_right₀ hx (le_max_right _ _)) (by positivity) hpos
    · refine (h j (Nat.le_of_lt_succ he) x).trans ?_
      exact mul_le_mul (le_max_left _ _)
        (pow_le_pow_right₀ hx (le_max_left _ _)) (by positivity) hpos

private lemma real_gaussian_schwartz (T : ℝ) (hT : 0 < T) :
    ∃ f : 𝓢(E4, ℝ), ∀ x, f x = Real.exp (-T * ‖x‖ ^ 2) := by
  let q : E4 → ℝ := fun x => -T * ‖x‖ ^ 2
  have hq : q.HasTemperateGrowth := by
    let p (i : Fin 4) : E4 →L[ℝ] ℝ := EuclideanSpace.proj i
    have he : q = (fun x : E4 => -T * ∑ i : Fin 4, (p i x) ^ 2) := by
      funext x
      unfold q
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      <;> rfl
    rw [he]
    simp [Fin.sum_univ_succ, pow_two]
    fun_prop
  have hexp (j : ℕ) : iteratedDeriv j Real.exp = Real.exp := by
    induction j with
    | zero => simp
    | succ j ih => rw [iteratedDeriv_succ, ih, Real.deriv_exp]
  refine ⟨⟨Real.exp ∘ q, Real.contDiff_exp.comp hq.1, ?_⟩, fun _ => rfl⟩
  intro k n
  obtain ⟨l, C, hC, hqbound⟩ := uniform_temperate_bound q hq n
  obtain ⟨D, hD⟩ := gaussian_polynomial_bound T hT (k + l * n)
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  refine ⟨D * ((n.factorial : ℝ) * C ^ n), ?_⟩
  intro x
  have hderiv :
      ‖iteratedFDeriv ℝ n (Real.exp ∘ q) x‖ ≤
        (n.factorial : ℝ) * Real.exp (q x) * (C * (1 + ‖x‖) ^ l) ^ n := by
    refine norm_iteratedFDeriv_comp_le (g := Real.exp) (f := q)
      (N := ↑(⊤ : ENat)) Real.contDiff_exp hq.1 (mod_cast le_top) x ?_ ?_
    · intro j _
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hexp,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      <;> exact le_rfl
    · intro j hj hjn
      have hbase : 1 ≤ C * (1 + ‖x‖) ^ l :=
        hC.trans (le_mul_of_one_le_right hC0 (one_le_pow₀ (by simp)))
      exact (hqbound j hjn x).trans
        (le_self_pow₀ hbase (by omega : j ≠ 0))
  have hx : ‖x‖ ^ k ≤ (1 + ‖x‖) ^ k :=
    pow_le_pow_left₀ (norm_nonneg _) (by linarith) _
  calc
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (Real.exp ∘ q) x‖ ≤
        (1 + ‖x‖) ^ k *
          ((n.factorial : ℝ) * Real.exp (q x) * (C * (1 + ‖x‖) ^ l) ^ n) :=
      mul_le_mul hx hderiv (norm_nonneg _) (by positivity)
    _ = ((1 + ‖x‖) ^ (k + l * n) * Real.exp (-T * ‖x‖ ^ 2)) *
        ((n.factorial : ℝ) * C ^ n) := by
      unfold q
      rw [mul_pow, pow_add, pow_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hD ‖x‖ (norm_nonneg _)) (by positivity)

private lemma complex_gaussian_schwartz (T : ℝ) (hT : 0 < T) :
    ∃ f : 𝓢(E4, ℂ), ∀ x, f x = (Real.exp (-T * ‖x‖ ^ 2) : ℂ) := by
  obtain ⟨g, hg⟩ := real_gaussian_schwartz T hT
  first
  | exact ⟨SchwartzMap.postcompCLM Complex.ofRealCLM g,
      fun x => congrArg Complex.ofReal (hg x)⟩
  | exact ⟨SchwartzMap.postcompCLM ℝ Complex.ofRealCLM g,
      fun x => congrArg Complex.ofReal (hg x)⟩
  | exact ⟨SchwartzMap.postcompCLM E4 Complex.ofRealCLM g,
      fun x => congrArg Complex.ofReal (hg x)⟩

private lemma gaussian_schwartz_pair
    (A : E4 ≃L[ℝ] E4)
    (hdet : |LinearMap.det (A : E4 →ₗ[ℝ] E4)| = 1)
    (hsym : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ)
    (T : ℝ) (hT : 0 < T) :
    ∃ f : 𝓢(E4, ℂ),
      (∀ ξ, f ξ = (frequencyGaussian A T ξ : ℂ)) ∧
      ∀ x, (𝓕 f) x =
        (((Real.pi / T) ^ 2 * spatialGaussian A (Real.pi ^ 2 / T) x : ℝ) : ℂ) := by
  obtain ⟨g, hg⟩ := complex_gaussian_schwartz T hT
  let f : 𝓢(E4, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A.symm g
  have hf (ξ : E4) : f ξ = (frequencyGaussian A T ξ : ℂ) :=
    hg (A.symm ξ)
  refine ⟨f, hf, ?_⟩
  intro x
  have hA := det_one_preserves_volume A hdet
  have hchange :
      (𝓕 (fun y : E4 => f y)) x =
        (𝓕 (fun y : E4 => Complex.exp (-(T : ℂ) * (‖y‖ : ℂ) ^ 2))) (A x) := by
    rw [Real.fourier_eq, Real.fourier_eq,
      ← hA.integral_comp A.toHomeomorph.measurableEmbedding]
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    simp only [Function.comp_apply, hf, frequencyGaussian,
      A.symm_apply_apply, hsym y x, ← hsym x y, Complex.ofReal_exp,
      Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow]
  have hd : (Module.finrank ℝ E4 : ℂ) / 2 = ((2 : ℕ) : ℂ) := by
    norm_num [finrank_euclideanSpace]
  change (𝓕 (fun y : E4 => f y)) x = _
  rw [hchange, fourier_gaussian_innerProductSpace
    (show 0 < (T : ℂ).re from hT), hd, Complex.cpow_natCast]
  unfold spatialGaussian
  rw [Complex.ofReal_mul, Complex.ofReal_exp]
  push_cast
  congr 2 <;> ring

private lemma integrable_of_complex_gaussian
    {μ : Measure E4} {g : E4 → ℝ}
    (hg : ∀ x, 0 ≤ g x)
    (hi : Integrable (fun x => (g x : ℂ)) μ) :
    Integrable g μ := by
  have h := hi.norm
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hg _)] using h

private lemma gaussian_duality
    (P : Measure CountingMeasure) (η : Measure E4) (hη : IsDiffraction P η)
    (A : E4 ≃L[ℝ] E4)
    (hdet : |LinearMap.det (A : E4 →ₗ[ℝ] E4)| = 1)
    (hsym : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ)
    (a : ℝ) (ha : 0 < a) :
    Integrable (frequencyGaussian A (Real.pi ^ 2 / a)) η ∧
    Integrable (spatialGaussian A a) (autocorr P) ∧
    4 * (∫ x, spatialGaussian A a x ∂autocorr P) =
      (Real.pi / a) ^ 2 *
        (∫ ξ, frequencyGaussian A (Real.pi ^ 2 / a) ξ ∂η) := by
  let T := Real.pi ^ 2 / a
  have hT : 0 < T := by unfold T; positivity
  have hπ : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hTa : Real.pi ^ 2 / T = a := by
    unfold T
    field_simp
  obtain ⟨f, hf, hF⟩ := gaussian_schwartz_pair A hdet hsym T hT
  obtain ⟨hi, hj, he⟩ := hη f
  let c := (Real.pi / T) ^ 2
  have hc : 0 < c := by unfold c; positivity
  have hf' : (fun x => f x) =
      (fun x => (frequencyGaussian A T x : ℂ)) := funext hf
  have hF' : (fun x => (𝓕 f) x) =
      (fun x => ((c * spatialGaussian A a x : ℝ) : ℂ)) := by
    funext x
    rw [hF, hTa]
  change Integrable (fun x => f x) η at hi
  rw [hf'] at hi
  rw [hF'] at hj
  have hi' := integrable_of_complex_gaussian
    (frequencyGaussian_nonneg A T) hi
  have hj' := integrable_of_complex_gaussian
    (fun x => mul_nonneg hc.le (spatialGaussian_nonneg A a x)) hj
  have hsp : Integrable (spatialGaussian A a) (autocorr P) := by
    have h := hj'.const_mul c⁻¹
    simpa only [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] using h
  refine ⟨hi', hsp, ?_⟩
  change (∫ x, f x ∂η) = 4 * ∫ x, (𝓕 f) x ∂autocorr P at he
  rw [hf', hF', integral_complex_ofReal, integral_complex_ofReal,
    integral_const_mul] at he
  have he' : (∫ ξ, frequencyGaussian A T ξ ∂η) =
      4 * (c * ∫ x, spatialGaussian A a x ∂autocorr P) := by
    apply Complex.ofReal_injective
    push_cast
    simpa only [Complex.ofReal_mul] using he
  have hc' : (Real.pi / a) ^ 2 * c = 1 := by
    dsimp [c, T]
    field_simp
    <;> ring
  change 4 * (∫ x, spatialGaussian A a x ∂autocorr P) =
    (Real.pi / a) ^ 2 * (∫ ξ, frequencyGaussian A T ξ ∂η)
  rw [he']
  calc
    4 * (∫ x, spatialGaussian A a x ∂autocorr P) =
        4 * ((Real.pi / a) ^ 2 * c) *
          (∫ x, spatialGaussian A a x ∂autocorr P) := by rw [hc', mul_one]
    _ = _ := by ring

private lemma diffraction_gaussian_integrable
    (P : Measure CountingMeasure) (η : Measure E4) (hη : IsDiffraction P η) :
    Integrable (fun ξ : E4 => Real.exp (-‖ξ‖ ^ 2)) η := by
  let A := ContinuousLinearEquiv.refl ℝ E4
  have hdet : |LinearMap.det (A : E4 →ₗ[ℝ] E4)| = 1 := by
    change |LinearMap.det (LinearMap.id : E4 →ₗ[ℝ] E4)| = 1
    simp
  have hsym : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ := fun _ _ => rfl
  obtain ⟨f, hf, _⟩ := gaussian_schwartz_pair A hdet hsym 1 one_pos
  have hi := (hη f).1
  change Integrable (fun x => f x) η at hi
  rw [show (fun x => f x) = (fun x => (frequencyGaussian A 1 x : ℂ))
    from funext hf] at hi
  have hi' := integrable_of_complex_gaussian (frequencyGaussian_nonneg A 1) hi
  have heq : frequencyGaussian A 1 =
      (fun ξ : E4 => Real.exp (-‖ξ‖ ^ 2)) := by
    funext ξ
    change Real.exp (-(1 : ℝ) * ‖ξ‖ ^ 2) = _
    simp
  rw [heq] at hi'
  exact hi'

private def shellTail (L : E4 →ₗ[ℝ] E4) (T : ℝ) : E4 → ℝ :=
  {x : E4 | 1 ≤ ‖x‖}.indicator
    (fun x => Real.exp (-T * (‖x‖ ^ 2 - 1) - ⟪x, L x⟫_ℝ))

private def shellLimit (L : E4 →ₗ[ℝ] E4) : E4 → ℝ :=
  (Metric.sphere (0 : E4) 1).indicator
    (fun x => Real.exp (-⟪x, L x⟫_ℝ))

private lemma shellTail_measurable (L : E4 →ₗ[ℝ] E4) (T : ℝ) :
    Measurable (shellTail L T) := by
  have hL := L.continuous_of_finiteDimensional
  have hs : MeasurableSet {x : E4 | 1 ≤ ‖x‖} :=
    measurableSet_le measurable_const continuous_norm.measurable
  unfold shellTail
  apply Measurable.indicator _ hs
  apply Continuous.measurable
  fun_prop

private lemma shellTail_nonneg (L : E4 →ₗ[ℝ] E4) (T : ℝ) (x : E4) :
    0 ≤ shellTail L T x := by
  unfold shellTail
  by_cases hx : 1 ≤ ‖x‖
  · rw [Set.indicator_of_mem hx]
    exact (Real.exp_pos _).le
  · rw [Set.indicator_of_notMem hx]

private lemma shellTail_limit (L : E4 →ₗ[ℝ] E4) (x : E4) :
    Tendsto (fun T : ℝ => shellTail L T x) atTop (𝓝 (shellLimit L x)) := by
  rcases lt_trichotomy ‖x‖ 1 with hx | hx | hx
  · have h1 : ¬ 1 ≤ ‖x‖ := not_le.mpr hx
    have h2 : ‖x‖ ≠ 1 := hx.ne
    simp [shellTail, shellLimit, Metric.mem_sphere, dist_zero_right, h1, h2,
      tendsto_const_nhds]
  · simp [shellTail, shellLimit, Metric.mem_sphere, dist_zero_right, hx,
      tendsto_const_nhds]
  · have hq : 0 < ‖x‖ ^ 2 - 1 := by nlinarith
    have ht : Tendsto
        (fun T : ℝ => T * (‖x‖ ^ 2 - 1) + ⟪x, L x⟫_ℝ) atTop atTop := by
      refine tendsto_atTop.2 ?_
      intro b
      filter_upwards [eventually_ge_atTop
        ((b - ⟪x, L x⟫_ℝ) / (‖x‖ ^ 2 - 1))] with T hT
      have hh := (div_le_iff₀ hq).mp hT
      linarith
    have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
    have h2 : ‖x‖ ≠ 1 := hx.ne'
    simpa [Function.comp_def, shellTail, shellLimit, Metric.mem_sphere,
      dist_zero_right, hx.le, h2, neg_add, sub_eq_add_neg, neg_mul,
      add_comm] using he

private lemma quadratic_lower_bound (L : E4 →ₗ[ℝ] E4) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, -(C * ‖x‖ ^ 2) ≤ ⟪x, L x⟫_ℝ := by
  let M := L.toContinuousLinearMap
  obtain ⟨C, hC, hM⟩ := M.bound
  refine ⟨C, hC, ?_⟩
  intro x
  have h₁ : |⟪x, L x⟫_ℝ| ≤ ‖x‖ * ‖L x‖ := abs_real_inner_le_norm x (L x)
  have h₂ : ‖L x‖ ≤ C * ‖x‖ := hM x
  have h₃ := mul_le_mul_of_nonneg_left h₂ (norm_nonneg x)
  have h₄ : |⟪x, L x⟫_ℝ| ≤ C * ‖x‖ ^ 2 := by
    calc
      _ ≤ ‖x‖ * ‖L x‖ := h₁
      _ ≤ ‖x‖ * (C * ‖x‖) := h₃
      _ = _ := by ring
  exact (abs_le.mp h₄).1

private lemma shellTail_bound
    (L : E4 →ₗ[ℝ] E4) (C : ℝ)
    (hC : ∀ x, -(C * ‖x‖ ^ 2) ≤ ⟪x, L x⟫_ℝ)
    (T : ℝ) (hT : C + 1 ≤ T) (x : E4) :
    ‖shellTail L T x‖ ≤ Real.exp (C + 1) * Real.exp (-‖x‖ ^ 2) := by
  rw [Real.norm_eq_abs, abs_of_nonneg (shellTail_nonneg L T x)]
  by_cases hx : 1 ≤ ‖x‖
  · unfold shellTail
    rw [Set.indicator_of_mem hx, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hq : 0 ≤ ‖x‖ ^ 2 - 1 := by nlinarith
    have hm := mul_le_mul_of_nonneg_right hT hq
    linarith [hC x]
  · unfold shellTail
    rw [Set.indicator_of_notMem hx]
    positivity

private lemma shellTail_asymptotic
    (η : Measure E4)
    (hint : Integrable (fun ξ : E4 => Real.exp (-‖ξ‖ ^ 2)) η)
    (L : E4 →ₗ[ℝ] E4) :
    (∀ᶠ T : ℝ in atTop, Integrable (shellTail L T) η) ∧
    Tendsto (fun T : ℝ => ∫ ξ, shellTail L T ξ ∂η) atTop
      (𝓝 (∫ ξ in Metric.sphere (0 : E4) 1, Real.exp (-⟪ξ, L ξ⟫_ℝ) ∂η)) := by
  obtain ⟨C, _, hC⟩ := quadratic_lower_bound L
  let bound : E4 → ℝ := fun x => Real.exp (C + 1) * Real.exp (-‖x‖ ^ 2)
  have hb : Integrable bound η := hint.const_mul _
  have hmeas : ∀ᶠ T : ℝ in atTop, AEStronglyMeasurable (shellTail L T) η :=
    Eventually.of_forall fun T => (shellTail_measurable L T).aestronglyMeasurable
  have hbound : ∀ᶠ T : ℝ in atTop, ∀ᵐ x ∂η, ‖shellTail L T x‖ ≤ bound x := by
    filter_upwards [eventually_ge_atTop (C + 1)] with T hT
    exact Eventually.of_forall (shellTail_bound L C hC T hT)
  constructor
  · filter_upwards [hmeas, hbound] with T hm hd
    exact hb.mono' hm hd
  · have hlim : ∀ᵐ x ∂η,
        Tendsto (fun T : ℝ => shellTail L T x) atTop (𝓝 (shellLimit L x)) :=
      Eventually.of_forall (shellTail_limit L)
    have h := tendsto_integral_filter_of_dominated_convergence
      bound hmeas hbound hb hlim
    have hs : MeasurableSet (Metric.sphere (0 : E4) 1) := by
      change MeasurableSet {x : E4 | dist x 0 = 1}
      exact (isClosed_eq (by fun_prop) continuous_const).measurableSet
    rw [← integral_indicator hs]
    exact h

private lemma frequencyGaussian_upper
    (η : Measure E4) (hzero : η {0} = 1)
    (hgap : η (Metric.ball (0 : E4) 1 \ {0}) = 0)
    (L : E4 →ₗ[ℝ] E4) (A : E4 ≃L[ℝ] E4) (T : ℝ)
    (hquad : ∀ x, T * ‖x‖ ^ 2 + ⟪x, L x⟫_ℝ ≤ T * ‖A.symm x‖ ^ 2)
    (hi : Integrable (frequencyGaussian A T) η)
    (ht : Integrable (shellTail L T) η) :
    (∫ ξ, frequencyGaussian A T ξ ∂η) ≤
      1 + Real.exp (-T) * (∫ ξ, shellTail L T ξ ∂η) := by
  let z : E4 → ℝ := ({0} : Set E4).indicator (fun _ => (1 : ℝ))
  have hz : Integrable z η := by
    unfold z
    rw [integrable_indicator_iff (measurableSet_singleton _)]
    exact integrableOn_const (by simp [hzero])
  have hzint : (∫ x, z x ∂η) = 1 := by
    unfold z
    rw [integral_indicator (measurableSet_singleton _), setIntegral_const]
    simp [Measure.real, hzero]
  have hae : ∀ᵐ x ∂η, x ∉ Metric.ball (0 : E4) 1 \ {0} := by
    rw [ae_iff]
    simp only [not_not]
    exact hgap
  have hle : ∀ᵐ x ∂η, frequencyGaussian A T x ≤
      z x + Real.exp (-T) * shellTail L T x := by
    filter_upwards [hae] with x hx
    by_cases hx0 : x = 0
    · subst x
      simp [frequencyGaussian, z, shellTail]
    · have hx1 : 1 ≤ ‖x‖ := by
        by_contra! hn
        apply hx
        exact ⟨by simpa [Metric.mem_ball] using hn, hx0⟩
      have hxz : x ∉ ({0} : Set E4) := hx0
      unfold z shellTail frequencyGaussian
      rw [Set.indicator_of_notMem hxz, zero_add, Set.indicator_of_mem hx1,
        ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith [hquad x]
  calc
    (∫ ξ, frequencyGaussian A T ξ ∂η) ≤
        ∫ ξ, z ξ + Real.exp (-T) * shellTail L T ξ ∂η :=
      integral_mono_ae hi (hz.add (ht.const_mul _)) hle
    _ = _ := by
      rw [integral_add hz (ht.const_mul _), hzint, integral_const_mul]

private lemma eventual_frequency_bound
    (P : Measure CountingMeasure) (hP : StationaryUnitGapLaw P)
    (η : Measure E4) (hη : IsDiffraction P η)
    (L : E4 →ₗ[ℝ] E4)
    (hI : (∫ ξ in Metric.sphere (0 : E4) 1,
      Real.exp (-⟪ξ, L ξ⟫_ℝ) ∂η) < 24) :
    ∀ᶠ T : ℝ in atTop,
      ∀ A : E4 ≃L[ℝ] E4,
        (∀ x, T * ‖x‖ ^ 2 + ⟪x, L x⟫_ℝ ≤ T * ‖A.symm x‖ ^ 2) →
        Integrable (frequencyGaussian A T) η →
        (∫ ξ, frequencyGaussian A T ξ ∂η) < 1 + 24 * Real.exp (-T) := by
  obtain ⟨hzero, hgap, _⟩ :=
    (autocorr_and_diffraction_props P hP).2.2 η hη
  have hint := diffraction_gaussian_integrable P η hη
  obtain ⟨hit, hlim⟩ := shellTail_asymptotic η hint L
  filter_upwards [hit, hlim.eventually (gt_mem_nhds hI)] with T ht hlt
  intro A hquad hi
  refine lt_of_le_of_lt (frequencyGaussian_upper η hzero hgap L A T hquad hi ht) ?_
  rw [mul_comm (24 : ℝ)]
  exact add_lt_add_right (mul_lt_mul_of_pos_left hlt (Real.exp_pos _)) _

private def integerThetaTerm (T : ℝ) (n : ℤ) : ℝ :=
  Real.exp (-T * (n : ℝ) ^ 2)

private def halfThetaTerm (T : ℝ) (n : ℤ) : ℝ :=
  Real.exp (-T * ((n : ℝ) + 1 / 2) ^ 2)

private lemma integerTheta_summable (a : ℝ) (ha : 0 < a) :
    Summable (integerThetaTerm a) := by
  have hg : Summable (fun n : ℕ => Real.exp (-a) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith))
  have h : Summable (fun n : ℕ => integerThetaTerm a (n : ℤ)) := by
    refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) ?_ hg
    intro n
    unfold integerThetaTerm
    rw [Int.cast_natCast, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      cases n with
      | zero => simp
      | succ n =>
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith [mul_le_mul_of_nonneg_left hn ha.le]
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨h, by simpa [integerThetaTerm] using h⟩

private lemma evenTheta_hasSum (a : ℝ) (ha : 0 < a) :
    HasSum (fun n : ℤ => if Even n then integerThetaTerm a n else 0)
      (∑' n : ℤ, integerThetaTerm (4 * a) n) := by
  let j : ℤ → ℤ := fun n => 2 * n
  let F : ℤ → ℝ := fun n => if Even n then integerThetaTerm a n else 0
  have hj : Function.Injective j := by
    intro m n h
    dsimp [j] at h
    omega
  have hoff : ∀ n ∉ Set.range j, F n = 0 := by
    intro n hn
    have hne : ¬Even n := by
      rintro ⟨m, hm⟩
      exact hn ⟨m, by dsimp [j]; omega⟩
    simp [F, hne]
  have heq : F ∘ j = integerThetaTerm (4 * a) := by
    funext n
    have he : Even (2 * n) := ⟨n, by ring⟩
    simp only [Function.comp_apply, F, j, he, if_true, integerThetaTerm]
    push_cast
    congr 1
    ring
  apply (hj.hasSum_iff hoff).mp
  rw [heq]
  exact (integerTheta_summable (4 * a) (by positivity)).hasSum

private lemma halfTheta_hasSum (T : ℝ) (hT : 0 < T) :
    HasSum (halfThetaTerm T)
      ((∑' n : ℤ, integerThetaTerm (T / 4) n) -
        ∑' n : ℤ, integerThetaTerm T n) := by
  have he := evenTheta_hasSum (T / 4) (by positivity)
  rw [show 4 * (T / 4) = T by ring] at he
  let F : ℤ → ℝ := fun n => integerThetaTerm (T / 4) n -
    (if Even n then integerThetaTerm (T / 4) n else 0)
  let j : ℤ → ℤ := fun n => 2 * n + 1
  have hj : Function.Injective j := by
    intro m n h
    dsimp [j] at h
    omega
  have hoff : ∀ n ∉ Set.range j, F n = 0 := by
    intro n hn
    have hev : Even n := by
      rw [Int.even_iff]
      by_contra h
      apply hn
      exact ⟨n / 2, by dsimp [j]; omega⟩
    simp [F, hev]
  have hF : HasSum F
      ((∑' n : ℤ, integerThetaTerm (T / 4) n) -
        ∑' n : ℤ, integerThetaTerm T n) :=
    (integerTheta_summable (T / 4) (by positivity)).hasSum.sub he
  have heq : F ∘ j = halfThetaTerm T := by
    funext n
    have hodd : ¬Even (2 * n + 1) := by
      rw [Int.even_iff]
      omega
    simp only [Function.comp_apply, F, j, hodd, if_false, sub_zero,
      integerThetaTerm, halfThetaTerm]
    push_cast
    congr 1
    ring
  rw [← heq]
  exact (hj.hasSum_iff hoff).mpr hF

private def paritySign (n : ℤ) (x : ℝ) : ℝ :=
  if Even n then x else -x

private lemma paritySign_mul (m n : ℤ) (x y : ℝ) :
    paritySign m x * paritySign n y = paritySign (m + n) (x * y) := by
  simp only [paritySign, Int.even_iff]
  split_ifs <;> first | ring1 | omega

private lemma signedTheta_hasSum (a : ℝ) (ha : 0 < a) :
    HasSum (fun n : ℤ => paritySign n (integerThetaTerm a n))
      (2 * (∑' n : ℤ, integerThetaTerm (4 * a) n) -
        ∑' n : ℤ, integerThetaTerm a n) := by
  have he := evenTheta_hasSum a ha
  have h := (he.add he).sub (integerTheta_summable a ha).hasSum
  rw [two_mul]
  convert h using 1
  funext n
  change paritySign n (integerThetaTerm a n) =
    (if Even n then integerThetaTerm a n else 0) +
    (if Even n then integerThetaTerm a n else 0) - integerThetaTerm a n
  unfold paritySign
  split <;> ring

private lemma integerTheta_poisson (a : ℝ) (ha : 0 < a) :
    (∑' n : ℤ, integerThetaTerm a n) =
      Real.sqrt (Real.pi / a) *
        ∑' n : ℤ, integerThetaTerm (Real.pi ^ 2 / a) n := by
  have h := Real.tsum_exp_neg_mul_int_sq
    (show 0 < a / Real.pi by positivity)
  have hπ := Real.pi_pos.ne'
  have h₁ : -Real.pi * (a / Real.pi) = -a := by
    field_simp
  have h₂ : -Real.pi / (a / Real.pi) = -(Real.pi ^ 2 / a) := by
    field_simp
    <;> ring
  have h₃ : 1 / (a / Real.pi) ^ (1 / 2 : ℝ) =
      Real.sqrt (Real.pi / a) := by
    rw [← Real.sqrt_eq_rpow, one_div, ← Real.sqrt_inv, inv_div]
  simp only [h₁, h₂, h₃] at h
  exact h

private lemma signedTheta_poisson (a : ℝ) (ha : 0 < a) :
    HasSum (fun n : ℤ => paritySign n (integerThetaTerm a n))
      (Real.sqrt (Real.pi / a) *
        ∑' n : ℤ, halfThetaTerm (Real.pi ^ 2 / a) n) := by
  let T := Real.pi ^ 2 / a
  have hT : 0 < T := by unfold T; positivity
  have hhalf := (halfTheta_hasSum T hT).tsum_eq
  have h4 := integerTheta_poisson (4 * a) (by positivity)
  have hdiv : Real.pi ^ 2 / (4 * a) = T / 4 := by
    unfold T
    ring
  have hsqrt : Real.sqrt (Real.pi / (4 * a)) =
      Real.sqrt (Real.pi / a) / 2 := by
    rw [show Real.pi / (4 * a) = Real.pi / a / 4 by ring,
      Real.sqrt_div (by positivity)]
    norm_num
  rw [hdiv, hsqrt] at h4
  have h1 : (∑' n : ℤ, integerThetaTerm a n) =
      Real.sqrt (Real.pi / a) * ∑' n : ℤ, integerThetaTerm T n :=
    integerTheta_poisson a ha
  have heq :
      2 * (∑' n : ℤ, integerThetaTerm (4 * a) n) -
        (∑' n : ℤ, integerThetaTerm a n) =
      Real.sqrt (Real.pi / a) * ∑' n : ℤ, halfThetaTerm T n := by
    rw [hhalf, h4, h1]
    ring
  have hs := signedTheta_hasSum a ha
  rw [heq] at hs
  exact hs

private lemma square_hasSum {ι : Type*} {f : ι → ℝ} {s : ℝ}
    (h : HasSum f s) :
    HasSum (fun p : ι × ι => f p.1 * f p.2) (s * s) := by
  have hs := h.summable.norm
  have hp : Summable (fun p : ι × ι => f p.1 * f p.2) := by
    apply Summable.of_norm
    simp only [norm_mul]
    refine (summable_prod_of_nonneg
      (fun p : ι × ι => mul_nonneg (norm_nonneg (f p.1))
        (norm_nonneg (f p.2)))).2 ⟨?_, ?_⟩
    · intro i
      exact hs.mul_left ‖f i‖
    · simp only [tsum_mul_left]
      exact hs.mul_right (∑' i, ‖f i‖)
  have he : (∑' p : ι × ι, f p.1 * f p.2) = s * s := by
    rw [hp.tsum_prod]
    simp only [tsum_mul_left, tsum_mul_right, h.tsum_eq]
  rw [← he]
  exact hp.hasSum

private def fourTerm (f : ℤ → ℝ) (z : Fin 4 → ℤ) : ℝ :=
  f (z 0) * (f (z 1) * (f (z 2) * f (z 3)))

private lemma fourTerm_hasSum {f : ℤ → ℝ} {s : ℝ} (h : HasSum f s) :
    HasSum (fourTerm f) (s ^ 4) := by
  let e : (Fin 4 → ℤ) ≃ (ℤ × ℤ) × (ℤ × ℤ) :=
    { toFun := fun z => ((z 0, z 1), (z 2, z 3))
      invFun := fun p => ![p.1.1, p.1.2, p.2.1, p.2.2]
      left_inv := by
        intro z
        funext i
        fin_cases i <;> rfl
      right_inv := by
        rintro ⟨⟨a, b⟩, c, d⟩
        rfl }
  have hh := (e.hasSum_iff).mpr (square_hasSum (square_hasSum h))
  convert hh using 1
  · funext z
    change fourTerm f z = (f (z 0) * f (z 1)) * (f (z 2) * f (z 3))
    unfold fourTerm
    ring
  · ring

private lemma intVec_injective : Function.Injective intVec := by
  intro z w h
  funext i
  have hi := congrArg (fun x : E4 => x i) h
  change (z i : ℝ) = (w i : ℝ) at hi
  exact_mod_cast hi

private lemma intVec_zero : intVec 0 = 0 := by
  ext i
  simp [intVec]

private lemma fourTerm_gaussian (a : ℝ) (z : Fin 4 → ℤ) :
    fourTerm (integerThetaTerm a) z = Real.exp (-a * ‖intVec z‖ ^ 2) := by
  unfold fourTerm integerThetaTerm
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  rw [EuclideanSpace.norm_sq_eq]
  simp [intVec, Real.norm_eq_abs, Fin.sum_univ_succ]
  <;> ring

private lemma fourTerm_signed (a : ℝ) (z : Fin 4 → ℤ) :
    fourTerm (fun n => paritySign n (integerThetaTerm a n)) z =
      paritySign (∑ i, z i) (fourTerm (integerThetaTerm a) z) := by
  unfold fourTerm
  rw [paritySign_mul, paritySign_mul, paritySign_mul]
  simp [Fin.sum_univ_succ]

private lemma checkerboard_series (a u v : ℝ)
    (hu : HasSum (integerThetaTerm a) u)
    (hv : HasSum (fun n => paritySign n (integerThetaTerm a n)) v) :
    1 + energyD4 a = (u ^ 4 + v ^ 4) * (1 / 2 : ℝ) := by
  let F : (Fin 4 → ℤ) → ℝ := fun z =>
    if Even (∑ i, z i) then Real.exp (-a * ‖intVec z‖ ^ 2) else 0
  have hF : HasSum F ((u ^ 4 + v ^ 4) * (1 / 2 : ℝ)) := by
    convert ((fourTerm_hasSum hu).add (fourTerm_hasSum hv)).mul_right
      (1 / 2 : ℝ) using 1
    funext z
    change F z = (fourTerm (integerThetaTerm a) z +
      fourTerm (fun n => paritySign n (integerThetaTerm a n)) z) * (1 / 2 : ℝ)
    rw [fourTerm_signed, fourTerm_gaussian]
    unfold F paritySign
    split <;> ring
  let G : (Fin 4 → ℤ) → ℝ := fun z => F z - if z = 0 then 1 else 0
  have hzero : HasSum (fun z : Fin 4 → ℤ => if z = 0 then (1 : ℝ) else 0) 1 := by
    first
    | exact hasSum_ite_eq' _ _
    | exact hasSum_ite_eq _ _
  have hG : HasSum G ((u ^ 4 + v ^ 4) * (1 / 2 : ℝ) - 1) :=
    hF.sub hzero
  let j : D4Nonzero → (Fin 4 → ℤ) := fun x => x.2.1.choose
  have hjx (x : D4Nonzero) : intVec (j x) = x.1 := by
    ext i
    exact (x.2.1.choose_spec.1 i).symm
  have hj : Function.Injective j := by
    intro x y h
    apply Subtype.ext
    rw [← hjx x, ← hjx y, h]
  have hoff : ∀ z ∉ Set.range j, G z = 0 := by
    intro z hz
    by_cases hz0 : z = 0
    · subst z
      simp [G, F, intVec_zero]
    have hodd : ¬Even (∑ i, z i) := by
      intro he
      have hne : intVec z ≠ 0 := by
        intro h
        exact hz0 (intVec_injective (h.trans intVec_zero.symm))
      let x : D4Nonzero := ⟨intVec z, ⟨z, fun _ => rfl, he⟩, hne⟩
      exact hz ⟨x, intVec_injective (hjx x)⟩
    simp [G, F, hz0, hodd]
  have he := (hj.hasSum_iff hoff).mpr hG
  have heq : G ∘ j =
      (fun x : D4Nonzero => Real.exp (-a * ‖(x : E4)‖ ^ 2)) := by
    funext x
    have hne : j x ≠ 0 := by
      intro hz
      apply x.2.2
      rw [← hjx x, hz, intVec_zero]
    have hev : Even (∑ i, j x i) := x.2.1.choose_spec.2
    simp only [Function.comp_apply, G, F, hne, hev, if_true, if_false,
      hjx, sub_zero]
  rw [heq] at he
  unfold energyD4
  rw [he.tsum_eq]
  ring

private lemma checkerboard_poisson
    (a : ℝ) (ha : 0 < a) :
    let T := Real.pi ^ 2 / a
    Summable (integerThetaTerm T) ∧
    Summable (halfThetaTerm T) ∧
    1 + energyD4 a =
      (1 / 2 : ℝ) * (Real.pi / a) ^ 2 *
        ((∑' n : ℤ, integerThetaTerm T n) ^ 4 +
          (∑' n : ℤ, halfThetaTerm T n) ^ 4) := by
  let T := Real.pi ^ 2 / a
  have hT : 0 < T := by unfold T; positivity
  refine ⟨integerTheta_summable T hT, (halfTheta_hasSum T hT).summable, ?_⟩
  have hu : HasSum (integerThetaTerm a)
      (Real.sqrt (Real.pi / a) * ∑' n : ℤ, integerThetaTerm T n) := by
    have h := (integerTheta_summable a ha).hasSum
    rw [integerTheta_poisson a ha] at h
    exact h
  have hv := signedTheta_poisson a ha
  have hsqrt : Real.sqrt (Real.pi / a) ^ 4 = (Real.pi / a) ^ 2 := by
    calc
      _ = (Real.sqrt (Real.pi / a) ^ 2) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt (by positivity)]
  change 1 + energyD4 a =
    (1 / 2 : ℝ) * (Real.pi / a) ^ 2 *
      ((∑' n : ℤ, integerThetaTerm T n) ^ 4 +
        (∑' n : ℤ, halfThetaTerm T n) ^ 4)
  have hv' : HasSum (fun n => paritySign n (integerThetaTerm a n))
      (Real.sqrt (Real.pi / a) * ∑' n : ℤ, halfThetaTerm T n) := hv
  rw [checkerboard_series a _ _ hu hv', mul_pow, mul_pow, hsqrt]
  ring

private lemma integerTheta_lower (T : ℝ) (hs : Summable (integerThetaTerm T)) :
    1 + 2 * Real.exp (-T) ≤ ∑' n : ℤ, integerThetaTerm T n := by
  let s : Finset ℤ := {0, 1, -1}
  have h := hs.sum_le_tsum s (fun n _ => (Real.exp_pos _).le)
  have he : ∑ n ∈ s, integerThetaTerm T n = 1 + 2 * Real.exp (-T) := by
    norm_num [s, integerThetaTerm]
    <;> ring
  rw [← he]
  exact h

private lemma halfTheta_lower (T : ℝ) (hs : Summable (halfThetaTerm T)) :
    2 * Real.exp (-T / 4) ≤ ∑' n : ℤ, halfThetaTerm T n := by
  let s : Finset ℤ := {0, -1}
  have h := hs.sum_le_tsum s (fun n _ => (Real.exp_pos _).le)
  have he : ∑ n ∈ s, halfThetaTerm T n = 2 * Real.exp (-T / 4) := by
    have h₁ : -T * ((0 : ℝ) + 1 / 2) ^ 2 = -T / 4 := by ring
    have h₂ : -T * ((-1 : ℝ) + 1 / 2) ^ 2 = -T / 4 := by ring
    simp only [s, Finset.sum_insert (by decide : (0 : ℤ) ∉ ({-1} : Finset ℤ)),
      Finset.sum_singleton, halfThetaTerm, Int.cast_zero, Int.cast_neg,
      Int.cast_one, h₁, h₂]
    ring
  rw [← he]
  exact h

private lemma fourth_power_exp (T : ℝ) :
    Real.exp (-T / 4) ^ 4 = Real.exp (-T) := by
  calc
    Real.exp (-T / 4) ^ 4 =
        (Real.exp (-T / 4) * Real.exp (-T / 4)) *
          (Real.exp (-T / 4) * Real.exp (-T / 4)) := by ring
    _ = Real.exp (-T) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

private lemma theta_fourth_lower (T u v : ℝ)
    (hu : 1 + 2 * Real.exp (-T) ≤ u)
    (hv : 2 * Real.exp (-T / 4) ≤ v) :
    1 + 24 * Real.exp (-T) ≤ u ^ 4 + v ^ 4 := by
  have h₁ : (1 + 2 * Real.exp (-T)) ^ 4 ≤ u ^ 4 :=
    pow_le_pow_left₀ (by positivity) hu _
  have h₂ : (2 * Real.exp (-T / 4)) ^ 4 ≤ v ^ 4 :=
    pow_le_pow_left₀ (by positivity) hv _
  have h₃ : 1 + 8 * Real.exp (-T) ≤ (1 + 2 * Real.exp (-T)) ^ 4 := by
    let x := Real.exp (-T)
    have hx : 0 ≤ x := (Real.exp_pos _).le
    change 1 + 8 * x ≤ (1 + 2 * x) ^ 4
    have hx₂ : 0 ≤ x ^ 2 := sq_nonneg _
    have hx₃ : 0 ≤ x ^ 3 := pow_nonneg hx _
    have hx₄ : 0 ≤ x ^ 4 := pow_nonneg hx _
    nlinarith
  have h₄ : (2 * Real.exp (-T / 4)) ^ 4 = 16 * Real.exp (-T) := by
    rw [mul_pow, fourth_power_exp]
    norm_num
  linarith

private lemma energyD4_lower (a : ℝ) (ha : 0 < a) :
    (1 / 2 : ℝ) * (Real.pi / a) ^ 2 *
      (1 + 24 * Real.exp (-(Real.pi ^ 2 / a))) ≤ 1 + energyD4 a := by
  obtain ⟨hi, hh, he⟩ := checkerboard_poisson a ha
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact theta_fourth_lower _ _ _ (integerTheta_lower _ hi) (halfTheta_lower _ hh)

private lemma energyD4_pos_small (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    0 < energyD4 a := by
  have hp : 3 < Real.pi / a := by
    rw [lt_div_iff₀ ha]
    linarith [Real.pi_gt_three]
  have hp' : 9 < (Real.pi / a) ^ 2 := by nlinarith
  have he := energyD4_lower a ha
  have hm : (1 / 2 : ℝ) * (Real.pi / a) ^ 2 ≤
      (1 / 2 : ℝ) * (Real.pi / a) ^ 2 *
        (1 + 24 * Real.exp (-(Real.pi ^ 2 / a))) := by
    exact le_mul_of_one_le_right (by positivity) (by
      have := Real.exp_pos (-(Real.pi ^ 2 / a))
      linarith)
  linarith

private def fullWindowSum (Y : CountingMeasure) (a r : ℝ) : ℝ :=
  ∑ x ∈ Y.window r, ∑ y ∈ Y.window r, Real.exp (-a * ‖x - y‖ ^ 2)

private lemma mult_of_mem_window {Y : CountingMeasure} (hs : Y.Simple)
    {r : ℝ} {x : E4} (hx : x ∈ Y.window r) : Y.mult x = 1 := by
  have hx' : ‖x‖ < r ∧ Y.mult x ≠ 0 := by
    simpa [CountingMeasure.window] using hx
  have h := hs x
  omega

private lemma ballCount_eq_card {Y : CountingMeasure} (hs : Y.Simple) (r : ℝ) :
    Y.ballCount 0 r = (Y.window r).card := by
  unfold CountingMeasure.ballCount
  rw [norm_zero, zero_add]
  calc
    (∑ x ∈ Y.window r, if dist x 0 < r then Y.mult x else 0) =
        ∑ _x ∈ Y.window r, (1 : ℕ) := by
      refine Finset.sum_congr rfl ?_
      intro x hx
      have hx' : ‖x‖ < r ∧ Y.mult x ≠ 0 := by
        simpa [CountingMeasure.window] using hx
      rw [dist_zero_right, if_pos hx'.1, mult_of_mem_window hs hx]
    _ = _ := by simp

private lemma fullWindowSum_split {Y : CountingMeasure} (hs : Y.Simple)
    (a r : ℝ) :
    fullWindowSum Y a r =
      (Y.ballCount 0 r : ℝ) +
        ∑ x ∈ Y.window r,
          ((Y.mult x : ℝ) * ((Y.mult x : ℝ) - 1) +
            ∑ y ∈ (Y.window r).erase x,
              (Y.mult x : ℝ) * (Y.mult y : ℝ) *
                Real.exp (-a * ‖x - y‖ ^ 2)) := by
  rw [ballCount_eq_card hs]
  unfold fullWindowSum
  have hc : ((Y.window r).card : ℝ) = ∑ _x ∈ Y.window r, (1 : ℝ) := by simp
  rw [hc, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro x hx
  rw [← Finset.add_sum_erase (Y.window r)
    (fun y => Real.exp (-a * ‖x - y‖ ^ 2)) hx]
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, Real.exp_zero, mult_of_mem_window hs hx,
    Nat.cast_one, one_mul, zero_add]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro y hy
  rw [mult_of_mem_window hs (Finset.mem_of_mem_erase hy), Nat.cast_one, one_mul]

private lemma fullWindowSum_energy {Y : CountingMeasure} (hs : Y.Simple)
    (a r : ℝ) :
    fullWindowSum Y a r =
      (Y.ballCount 0 r : ℝ) * (1 + Y.finiteGaussianEnergy a r) := by
  by_cases hc : Y.ballCount 0 r = 0
  · have hw : Y.window r = ∅ := by
      apply Finset.card_eq_zero.mp
      rw [← ballCount_eq_card hs, hc]
    simp [fullWindowSum, hw, hc]
  · have hc' : (Y.ballCount 0 r : ℝ) ≠ 0 := by exact_mod_cast hc
    rw [fullWindowSum_split hs]
    unfold CountingMeasure.finiteGaussianEnergy
    rw [mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hc', one_mul]

private def normalizedWindow (Y : CountingMeasure) (a r : ℝ) : ℝ :=
  fullWindowSum Y a r / volume.real (Metric.ball (0 : E4) r)

private lemma normalizedWindow_energy {Y : CountingMeasure} (hs : Y.Simple)
    (a r : ℝ) :
    normalizedWindow Y a r =
      ((Y.ballCount 0 r : ℝ) / volume.real (Metric.ball (0 : E4) r)) *
        (1 + Y.finiteGaussianEnergy a r) := by
  unfold normalizedWindow
  rw [fullWindowSum_energy hs]
  ring

private lemma eventual_window_lower
    {Y : CountingMeasure} (hs : Y.Simple) (hd : Y.HalfDensity)
    (a E c : ℝ) (hE : 0 < E)
    (henergy : ENNReal.ofReal E ≤ Y.gaussianEnergy a)
    (hc : c < (1 + E) / 2) :
    ∀ᶠ n : ℕ in atTop, c ≤ normalizedWindow Y a n := by
  let d := c + (1 + E) / 2
  have hd₁ : d - 1 < E := by unfold d; linarith
  have hd₂ : c < (1 / 2 : ℝ) * d := by unfold d; linarith
  have hen : ENNReal.ofReal (d - 1) < Y.gaussianEnergy a :=
    lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hE).2 hd₁) henergy
  unfold CountingMeasure.gaussianEnergy at hen
  have hfin : ∀ᶠ r : ℝ in atTop, d - 1 < Y.finiteGaussianEnergy a r := by
    filter_upwards [eventually_lt_of_lt_liminf hen] with r hr
    by_contra! h
    exact (not_le_of_gt hr) (ENNReal.ofReal_le_ofReal h)
  unfold CountingMeasure.HalfDensity at hd
  have hcount := (hd.mul_const d).eventually (lt_mem_nhds hd₂)
  have hreal : ∀ᶠ r : ℝ in atTop, c ≤ normalizedWindow Y a r := by
    filter_upwards [hfin, hcount] with r hr hcr
    rw [normalizedWindow_energy hs]
    have hnonneg :
        0 ≤ (Y.ballCount 0 r : ℝ) / volume.real (Metric.ball (0 : E4) r) :=
      div_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
    have hge : d ≤ 1 + Y.finiteGaussianEnergy a r := by linarith
    exact le_trans hcr.le (mul_le_mul_of_nonneg_left hge hnonneg)
  exact tendsto_natCast_atTop_atTop.eventually hreal

private def cubeGaussian (A : E4 ≃L[ℝ] E4) (a : ℝ)
    (t : E4) (X : CountingMeasure) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (spatialGaussian A a x)
    ∂pairDiffMeasure (CountingMeasure.translate (-t) X)

private lemma testEval_continuous (f : E4 → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) :
    Continuous (CountingMeasure.testEval f) := by
  let e : CountingMeasure →
      ({g : E4 → ℝ // Continuous g ∧ HasCompactSupport g} → ℝ) :=
    fun X g => CountingMeasure.testEval g.1 X
  have he : Continuous e := continuous_induced_dom
  exact (continuous_apply
    (⟨f, hf, hc⟩ : {g : E4 → ℝ // Continuous g ∧ HasCompactSupport g})).comp he

private lemma eventually_finset_all {α : Type*} (s : Finset α)
    (p : ℕ → α → Prop) (h : ∀ x ∈ s, ∀ᶠ n : ℕ in atTop, p n x) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ s, p n x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h₁ := h a (Finset.mem_insert_self a s)
    have h₂ := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    filter_upwards [h₁, h₂] with n hn hn' x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hn
    · exact hn' x hx

private lemma measurable_eventual_value
    (f : ℕ → CountingMeasure → ℝ) (g : CountingMeasure → ℝ)
    (hf : ∀ n, Measurable (f n))
    (he : ∀ X, ∀ᶠ n : ℕ in atTop, f n X = g X) :
    Measurable g := by
  intro s hs
  have hset : g ⁻¹' s = ⋃ n : ℕ, ⋂ m : ℕ, ⋂ (_ : n ≤ m), f m ⁻¹' s := by
    ext X
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_iInter]
    obtain ⟨N, hN⟩ := eventually_atTop.1 (he X)
    constructor
    · intro hx
      exact ⟨N, fun m hm => by rwa [hN m hm]⟩
    · rintro ⟨n, hn⟩
      have h := hn (max n N) (le_max_left _ _)
      rwa [hN _ (le_max_right _ _)] at h
  rw [hset]
  exact MeasurableSet.iUnion fun n =>
    MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => hf m hs

private def localSum {α : Type*} (s : CountingMeasure → Finset α)
    (w : CountingMeasure → α → ℝ) (u : Set α) (X : CountingMeasure) : ℝ :=
  ∑ x ∈ s X, u.indicator (w X) x

private lemma localSum_measurable {α : Type*} [m : MeasurableSpace α]
    (s : CountingMeasure → Finset α) (w : CountingMeasure → α → ℝ)
    (C : Set (Set α)) (hgen : m = MeasurableSpace.generateFrom C)
    (hpi : IsPiSystem C) (huniv : Set.univ ∈ C)
    (hbasic : ∀ u ∈ C, Measurable (localSum s w u))
    (u : Set α) (hu : MeasurableSet u) :
    Measurable (localSum s w u) := by
  induction u, hu using MeasurableSpace.induction_on_inter hgen hpi with
  | empty =>
    have he : localSum s w ∅ = fun _ : CountingMeasure => (0 : ℝ) := by
      funext X
      simp [localSum]
    rw [he]
    exact measurable_const
  | basic u hu => exact hbasic u hu
  | compl u _ ih =>
    have he : localSum s w uᶜ =
        fun X => localSum s w Set.univ X - localSum s w u X := by
      funext X
      unfold localSum
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro x _
      by_cases hx : x ∈ u <;> simp [hx]
    rw [he]
    exact (hbasic _ huniv).sub ih
  | iUnion f hd hm ih =>
    let F : ℕ → CountingMeasure → ℝ :=
      fun n X => ∑ k ∈ Finset.range n, localSum s w (f k) X
    have hF (n : ℕ) : Measurable (F n) :=
      Finset.measurable_fun_sum _ (fun k _ => ih k)
    refine measurable_eventual_value F _ hF ?_
    intro X
    have hdis : Pairwise (fun i j => Disjoint (f i) (f j)) := by
      first | exact hd | exact hm
    have hp (x : α) : ∀ᶠ n : ℕ in atTop,
        (∑ k ∈ Finset.range n, (f k).indicator (w X) x) =
          (⋃ k, f k).indicator (w X) x := by
      by_cases hx : x ∈ ⋃ k, f k
      · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
        filter_upwards [eventually_gt_atTop k] with n hn
        rw [Set.indicator_of_mem hx,
          Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hn)]
        · exact Set.indicator_of_mem hk _
        · intro j _ hj
          exact Set.indicator_of_notMem
            (fun hjx => Set.disjoint_left.mp (hdis hj) hjx hk) _
      · have hx' : ∀ k, x ∉ f k := fun k hk => hx (Set.mem_iUnion.mpr ⟨k, hk⟩)
        exact Eventually.of_forall fun n => by simp [hx, hx']
    filter_upwards [eventually_finset_all (s X)
      (fun n x => (∑ k ∈ Finset.range n, (f k).indicator (w X) x) =
        (⋃ k, f k).indicator (w X) x) (fun x _ => hp x)] with n hn
    unfold F localSum
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl hn

private lemma open_positive_function (u : Set E4) (hu : IsOpen u) :
    ∃ g : E4 → ℝ, Continuous g ∧
      (∀ x ∉ u, g x = 0) ∧ ∀ x ∈ u, 0 < g x := by
  by_cases hc : uᶜ.Nonempty
  · refine ⟨fun x => Metric.infDist x uᶜ, ?_, ?_, ?_⟩
    · exact Metric.continuous_infDist_pt (s := uᶜ)
    · intro x hx
      exact Metric.infDist_zero_of_mem (show x ∈ uᶜ from hx)
    · intro x hx
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hu x hx
      refine lt_of_lt_of_le hε ((Metric.le_infDist hc).mpr ?_)
      intro y hy
      by_contra! h
      apply hy
      apply hb
      rwa [Metric.mem_ball, dist_comm]
  · refine ⟨fun _ => 1, continuous_const, ?_, fun _ _ => one_pos⟩
    intro x hx
    exact (hc ⟨x, hx⟩).elim

private lemma window_count_open_measurable (r : ℝ) (u : Set E4) (hu : IsOpen u) :
    Measurable (localSum (fun X => X.window r)
      (fun X x => (X.mult x : ℝ)) u) := by
  obtain ⟨g, hg, hgzero, hgpos⟩ := open_positive_function u hu
  let f : ℕ → E4 → ℝ := fun n x =>
    min 1 ((n : ℝ) * (max 0 (r - ‖x‖) * g x))
  have hf (n : ℕ) : Continuous (f n) := by
    unfold f
    fun_prop
  have hzero (n : ℕ) (x : E4) (hx : r ≤ ‖x‖) : f n x = 0 := by
    simp [f, max_eq_left (sub_nonpos.mpr hx)]
  have hc (n : ℕ) : HasCompactSupport (f n) := by
    change IsCompact (tsupport (f n))
    refine (isCompact_closedBall (0 : E4) r).of_isClosed_subset
      (isClosed_tsupport _) (closure_minimal ?_ Metric.isClosed_closedBall)
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! h
    exact hx (hzero n x h.le)
  let F := fun n => CountingMeasure.testEval (f n)
  refine measurable_eventual_value F _
    (fun n => (testEval_continuous _ (hf n) (hc n)).measurable) ?_
  intro X
  have he (n : ℕ) : F n X =
      ∑ x ∈ X.window r, (X.mult x : ℝ) * f n x := by
    unfold F CountingMeasure.testEval
    refine tsum_eq_sum ?_
    intro x hx
    by_cases hm : X.mult x = 0
    · simp [hm]
    have hr : r ≤ ‖x‖ := by
      by_contra! h
      exact hx (by simpa [CountingMeasure.window] using And.intro h hm)
    rw [hzero n x hr, mul_zero]
  have hp (x : E4) (hx : x ∈ X.window r) :
      ∀ᶠ n : ℕ in atTop, (X.mult x : ℝ) * f n x =
        u.indicator (fun y => (X.mult y : ℝ)) x := by
    by_cases hxu : x ∈ u
    · have hx' : ‖x‖ < r ∧ X.mult x ≠ 0 := by
        simpa [CountingMeasure.window] using hx
      have hd : 0 < max 0 (r - ‖x‖) * g x :=
        mul_pos (lt_of_lt_of_le (sub_pos.mpr hx'.1) (le_max_right _ _)) (hgpos x hxu)
      filter_upwards [tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop (1 / (max 0 (r - ‖x‖) * g x)))] with n hn
      unfold f
      rw [min_eq_left ((div_le_iff₀ hd).mp hn), mul_one, Set.indicator_of_mem hxu]
    · exact Eventually.of_forall fun n => by simp [f, hgzero x hxu, hxu]
  filter_upwards [eventually_finset_all (X.window r)
    (fun n x => (X.mult x : ℝ) * f n x =
      u.indicator (fun y => (X.mult y : ℝ)) x) hp] with n hn
  rw [he]
  exact Finset.sum_congr rfl hn

private lemma window_count_measurable (r : ℝ) (u : Set E4) (hu : MeasurableSet u) :
    Measurable (localSum (fun X => X.window r)
      (fun X x => (X.mult x : ℝ)) u) := by
  have hU : Set.univ ∈ {s : Set E4 | IsOpen s} := by
    change IsOpen (Set.univ : Set E4)
    exact isOpen_univ
  refine localSum_measurable _ _ {s : Set E4 | IsOpen s} ?_ ?_
    hU (fun s hs => window_count_open_measurable r s hs) u hu
  · change (inferInstance : MeasurableSpace E4) = borel E4
    exact BorelSpace.measurable_eq
  · intro s hs t ht _
    change IsOpen s at hs
    change IsOpen t at ht
    change IsOpen (s ∩ t)
    exact hs.inter ht

private def pairWindow (r : ℝ) (X : CountingMeasure) : Finset (E4 × E4) :=
  (X.window r) ×ˢ (X.window r)

private def pairWeight (X : CountingMeasure) (z : E4 × E4) : ℝ :=
  (X.mult z.1 : ℝ) * (X.mult z.2 : ℝ)

private lemma pairWindow_measurable (r : ℝ) (u : Set (E4 × E4))
    (hu : MeasurableSet u) :
    Measurable (localSum (pairWindow r) pairWeight u) := by
  let C : Set (Set (E4 × E4)) :=
    {s | ∃ v w : Set E4, MeasurableSet v ∧ MeasurableSet w ∧ s = v ×ˢ w}
  have hgen : (inferInstance : MeasurableSpace (E4 × E4)) =
      MeasurableSpace.generateFrom C := by
    apply le_antisymm
    · change MeasurableSpace.comap (Prod.fst : E4 × E4 → E4) inferInstance ⊔
        MeasurableSpace.comap (Prod.snd : E4 × E4 → E4) inferInstance ≤ _
      apply sup_le
      · rintro _ ⟨v, hv, rfl⟩
        apply MeasurableSpace.measurableSet_generateFrom
        exact ⟨v, Set.univ, hv, MeasurableSet.univ, by ext; simp⟩
      · rintro _ ⟨w, hw, rfl⟩
        apply MeasurableSpace.measurableSet_generateFrom
        exact ⟨Set.univ, w, MeasurableSet.univ, hw, by ext; simp⟩
    · apply MeasurableSpace.generateFrom_le
      rintro _ ⟨v, w, hv, hw, rfl⟩
      exact hv.prod hw
  have hpi : IsPiSystem C := by
    rintro _ ⟨v, w, hv, hw, rfl⟩ _ ⟨v', w', hv', hw', rfl⟩ _
    refine ⟨v ∩ v', w ∩ w', hv.inter hv', hw.inter hw', ?_⟩
    ext z
    simp only [Set.mem_inter_iff, Set.mem_prod]
    tauto
  have huniv : Set.univ ∈ C :=
    ⟨Set.univ, Set.univ, MeasurableSet.univ, MeasurableSet.univ, by ext; simp⟩
  refine localSum_measurable _ _ C hgen hpi huniv ?_ u hu
  rintro _ ⟨v, w, hv, hw, rfl⟩
  let M := fun s => localSum (fun X => X.window r)
    (fun X x => (X.mult x : ℝ)) s
  have he : localSum (pairWindow r) pairWeight (v ×ˢ w) =
      fun X => M v X * M w X := by
    funext X
    unfold M localSum pairWindow
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro x _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro y _
    by_cases hx : x ∈ v <;> by_cases hy : y ∈ w <;>
      simp [pairWeight, hx, hy]
  rw [he]
  exact (window_count_measurable r v hv).mul (window_count_measurable r w hw)

private def pairRegion (u : Set E4) : Set (E4 × E4) :=
  {z | z.1 ∈ unitCube ∧ z.1 - z.2 ∈ u}

private def pairTerm (X : CountingMeasure) (u : Set E4) (z : E4 × E4) : ℝ≥0∞ :=
  if z ∈ pairRegion u then (X.mult z.1 : ℝ≥0∞) * X.mult z.2 else 0

private lemma tsum_support_subtype (s : Set E4) (f : E4 → ℝ≥0∞)
    (hoff : ∀ x ∉ s, f x = 0) :
    (∑' x : s, f x.1) = ∑' x, f x := by
  let j : s → E4 := fun x => x.1
  have hj : Function.Injective j := Subtype.val_injective
  have ho : ∀ x ∉ Set.range j, f x = 0 := by
    intro x hx
    exact hoff x (fun h => hx ⟨⟨x, h⟩, rfl⟩)
  exact ((hj.hasSum_iff ho).mpr ENNReal.summable.hasSum).tsum_eq

private lemma pairDiffMeasure_tsum (X : CountingMeasure)
    (u : Set E4) (hu : MeasurableSet u) :
    pairDiffMeasure X u = ∑' z, pairTerm X u z := by
  let F : E4 → ℝ≥0∞ := u.indicator (fun _ => 1)
  have he : pairDiffMeasure X u = ∫⁻ y, F y ∂pairDiffMeasure X := by
    simp [F, lintegral_indicator hu]
  have hp : ∀ p ∉ {p : E4 | p ∈ unitCube ∧ X.mult p ≠ 0},
      (∑' q : E4, pairTerm X u (p, q)) = 0 := by
    intro p h
    have h' : p ∉ unitCube ∨ X.mult p = 0 := by
      simp only [Set.mem_setOf_eq, not_and, ne_eq, not_not] at h
      by_cases hp : p ∈ unitCube
      · exact Or.inr (h hp)
      · exact Or.inl hp
    rcases h' with h' | h' <;> simp [pairTerm, pairRegion, h']
  have hq (p : E4) : ∀ q ∉ {q : E4 | X.mult q ≠ 0},
      pairTerm X u (p, q) = 0 := by
    intro q h
    have h' : X.mult q = 0 := by simpa using h
    simp [pairTerm, h']
  have hprod : (∑' z, pairTerm X u z) =
      ∑' p : E4, ∑' q : E4, pairTerm X u (p, q) := by
    exact ENNReal.tsum_prod' (f := pairTerm X u)
  rw [he, hprod, ← tsum_support_subtype _ _ hp]
  simp only [pairDiffMeasure, lintegral_sum_measure, lintegral_smul_measure,
    smul_eq_mul, lintegral_dirac]
  refine tsum_congr fun p => ?_
  rw [← tsum_support_subtype _ _ (hq p.1), ← ENNReal.tsum_mul_left]
  refine tsum_congr fun q => ?_
  by_cases h : p.1 - q.1 ∈ u <;>
    simp [F, pairTerm, pairRegion, p.2.1, h]

private lemma pairDiffMeasure_iSup (X : CountingMeasure)
    (u : Set E4) (hu : MeasurableSet u) :
    pairDiffMeasure X u =
      ⨆ n : ℕ, ENNReal.ofReal (localSum (pairWindow n) pairWeight (pairRegion u) X) := by
  have he (n : ℕ) :
      ENNReal.ofReal (localSum (pairWindow n) pairWeight (pairRegion u) X) =
        ∑ z ∈ pairWindow n X, pairTerm X u z := by
    unfold localSum
    rw [ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl ?_
      intro z _
      by_cases hz : z ∈ pairRegion u
      · rw [Set.indicator_of_mem hz]
        unfold pairWeight pairTerm
        rw [if_pos hz, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      · simp [pairTerm, hz]
    · intro z _
      by_cases hz : z ∈ pairRegion u
      · rw [Set.indicator_of_mem hz]
        unfold pairWeight
        positivity
      · simp [hz]
  rw [pairDiffMeasure_tsum X u hu]
  simp_rw [he]
  apply le_antisymm
  · rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    have hp (z : E4 × E4) : ∀ᶠ n : ℕ in atTop,
        z ∈ pairWindow n X ∨ pairTerm X u z = 0 := by
      by_cases h₁ : X.mult z.1 = 0
      · exact Eventually.of_forall fun _ => Or.inr (by simp [pairTerm, h₁])
      by_cases h₂ : X.mult z.2 = 0
      · exact Eventually.of_forall fun _ => Or.inr (by simp [pairTerm, h₂])
      filter_upwards [tendsto_natCast_atTop_atTop.eventually
        (eventually_gt_atTop ‖z.1‖), tendsto_natCast_atTop_atTop.eventually
        (eventually_gt_atTop ‖z.2‖)] with n hn hn'
      exact Or.inl (by simp [pairWindow, CountingMeasure.window, hn, hn', h₁, h₂])
    obtain ⟨n, hn⟩ := (eventually_finset_all s
      (fun n z => z ∈ pairWindow n X ∨ pairTerm X u z = 0)
      (fun z _ => hp z)).exists
    refine le_iSup_of_le n ?_
    calc
      (∑ z ∈ s, pairTerm X u z) =
          ∑ z ∈ s ∩ pairWindow n X, pairTerm X u z := by
        symm
        refine Finset.sum_subset Finset.inter_subset_left ?_
        intro z hz hnot
        exact (hn z hz).resolve_left (fun h => hnot (Finset.mem_inter.mpr ⟨hz, h⟩))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        (fun _ _ _ => bot_le)
  · refine iSup_le fun n => ?_
    exact ENNReal.summable.sum_le_tsum _ (fun _ _ => bot_le)

open MeasureTheory.Measure in
private lemma pairDiffMeasure_aemeasurable
    (P : Measure CountingMeasure) (hP : StationaryUnitGapLaw P) :
    AEMeasurable pairDiffMeasure P := by
  apply Measurable.aemeasurable
  apply Measure.measurable_of_measurable_coe
  intro u hu
  have hc : MeasurableSet unitCube := by
    have he : unitCube = ⋂ i : Fin 4,
        (fun x : E4 => x i) ⁻¹' Set.Ico (0 : ℝ) 1 := by
      ext x
      simp [unitCube]
    rw [he]
    exact MeasurableSet.iInter fun i =>
      measurableSet_Ico.preimage (EuclideanSpace.proj i).continuous.measurable
  have hr : MeasurableSet (pairRegion u) :=
    (hc.preimage measurable_fst).inter
      (hu.preimage (measurable_fst.sub measurable_snd))
  have he : (fun X => pairDiffMeasure X u) =
      fun X => ⨆ n : ℕ,
        ENNReal.ofReal (localSum (pairWindow n) pairWeight (pairRegion u) X) :=
    funext fun X => pairDiffMeasure_iSup X u hu
  rw [he]
  have hm (n : ℕ) : Measurable (fun X =>
      ENNReal.ofReal (localSum (pairWindow n) pairWeight (pairRegion u) X)) :=
    (pairWindow_measurable n _ hr).ennreal_ofReal
  first
  | exact Measurable.iSup hm
  | apply measurable_of_Ioi
    intro a
    simp only [Set.preimage, Set.mem_Ioi, lt_iSup_iff, Set.setOf_exists]
    exact MeasurableSet.iUnion fun n => hm n measurableSet_Ioi

private lemma translate_aemeasurable
    (P : Measure CountingMeasure) (hP : StationaryUnitGapLaw P) (t : E4) :
    AEMeasurable (CountingMeasure.translate t) P := by
  let e : CountingMeasure →
      ({g : E4 → ℝ // Continuous g ∧ HasCompactSupport g} → ℝ) :=
    fun X g => CountingMeasure.testEval g.1 X
  have he : Continuous (e ∘ CountingMeasure.translate t) := by
    apply continuous_pi
    intro f
    let g : E4 → ℝ := fun x => f.1 (x + t)
    have hg : Continuous g := f.2.1.comp (continuous_id.add continuous_const)
    have hc : HasCompactSupport g := by
      have hk : IsCompact (tsupport f.1) := f.2.2
      have hk' := hk.image (show Continuous (fun x : E4 => x - t) by fun_prop)
      change IsCompact (tsupport g)
      refine hk'.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ hk'.isClosed)
      intro x hx
      refine ⟨x + t, ?_, add_sub_cancel_right x t⟩
      exact subset_closure (show x + t ∈ Function.support f.1 from hx)
    have hfun : (fun X => CountingMeasure.testEval f.1 (CountingMeasure.translate t X)) =
        CountingMeasure.testEval g := by
      funext X
      unfold CountingMeasure.testEval
      refine ((Equiv.addRight t).tsum_eq
        (fun x : E4 => ((CountingMeasure.translate t X).mult x : ℝ) * f.1 x)).symm.trans ?_
      refine tsum_congr fun x => ?_
      change (X.mult (x + t - t) : ℝ) * f.1 (x + t) =
        (X.mult x : ℝ) * f.1 (x + t)
      rw [add_sub_cancel_right]
    change Continuous (fun X => CountingMeasure.testEval f.1 (CountingMeasure.translate t X))
    rw [hfun]
    exact testEval_continuous g hg hc
  have ht : Continuous (CountingMeasure.translate t) := continuous_induced_rng.2 he
  exact ht.measurable.aemeasurable

open MeasureTheory.Measure in
private lemma cubeGaussian_expectation
    (P : Measure CountingMeasure) (hP : StationaryUnitGapLaw P)
    (A : E4 ≃L[ℝ] E4) (a : ℝ)
    (hi : Integrable (spatialGaussian A a) (autocorr P)) (t : E4) :
    ∃ W : CountingMeasure → ℝ≥0∞,
      Measurable W ∧
      (∀ᵐ X ∂P, W X = cubeGaussian A a t X) ∧
      (∫⁻ X, W X ∂P) =
        ENNReal.ofReal (∫ x, spatialGaussian A a x ∂autocorr P) := by
  let g : E4 → ℝ≥0∞ := fun x => ENNReal.ofReal (spatialGaussian A a x)
  let F : CountingMeasure → ℝ≥0∞ :=
    fun X => ∫⁻ x, g x ∂pairDiffMeasure X
  let τ := CountingMeasure.translate (-t)
  have hg : Measurable g :=
    (spatialGaussian_continuous A a).measurable.ennreal_ofReal
  have hpair := pairDiffMeasure_aemeasurable P hP
  have hF : AEMeasurable F P :=
    (measurable_lintegral hg).comp_aemeasurable hpair
  have hτ : AEMeasurable τ P := translate_aemeasurable P hP (-t)
  have hmap : P.map τ = P := hP.2.2 (-t)
  have hF' : AEMeasurable F (P.map τ) := by
    rw [hmap]
    exact hF
  have hw : AEMeasurable (F ∘ τ) P := hF'.comp_aemeasurable hτ
  refine ⟨hw.mk _, hw.measurable_mk, hw.ae_eq_mk.symm, ?_⟩
  calc
    (∫⁻ X, hw.mk (F ∘ τ) X ∂P) =
        ∫⁻ X, F (τ X) ∂P := lintegral_congr_ae hw.ae_eq_mk.symm
    _ = ∫⁻ X, F X ∂P.map τ := (lintegral_map' hF' hτ).symm
    _ = ∫⁻ X, F X ∂P := by rw [hmap]
    _ = ∫⁻ x, g x ∂autocorr P := by
      unfold autocorr
      exact (lintegral_bind hpair hg.aemeasurable).symm
    _ = ENNReal.ofReal (∫ x, spatialGaussian A a x ∂autocorr P) := by
      exact (ofReal_integral_eq_lintegral_ofReal hi
        (Eventually.of_forall (spatialGaussian_nonneg A a))).symm

private lemma unitCube_norm_le {x : E4} (hx : x ∈ unitCube) :
    ‖x‖ ≤ 2 := by
  have h : ‖x‖ ^ 2 ≤ ∑ _i : Fin 4, (1 : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum ?_
    intro i _
    have hi := hx i
    rw [Real.norm_eq_abs, abs_of_nonneg hi.1]
    nlinarith [hi.1, hi.2]
  simp at h
  nlinarith [norm_nonneg x]

private def gridCell (z : Fin 4 → ℤ) : Set E4 :=
  {p : E4 | p - intVec z ∈ unitCube}

private lemma gridCell_coords (z : Fin 4 → ℤ) (p : E4) :
    p ∈ gridCell z ↔
      ∀ i : Fin 4, p i ∈ Set.Ico (z i : ℝ) ((z i : ℝ) + 1) := by
  change (∀ i : Fin 4, 0 ≤ p i - (z i : ℝ) ∧ p i - (z i : ℝ) < 1) ↔ _
  refine forall_congr' fun i => ?_
  rw [Set.mem_Ico, sub_nonneg, sub_lt_iff_lt_add, add_comm (1 : ℝ)]

private lemma gridCell_measure (z : Fin 4 → ℤ) :
    MeasurableSet (gridCell z) ∧ volume (gridCell z) = 1 := by
  let I : Fin 4 → Set ℝ := fun i => Set.Ico (z i : ℝ) ((z i : ℝ) + 1)
  let s : Set (Fin 4 → ℝ) := Set.univ.pi I
  have hs : MeasurableSet s := by
    have he : s = ⋂ i : Fin 4, (fun p : Fin 4 → ℝ => p i) ⁻¹' I i := by
      ext p
      simp [s, Set.mem_pi]
    rw [he]
    exact MeasurableSet.iInter fun i =>
      measurableSet_Ico.preimage (measurable_pi_apply i)
  have he : gridCell z = (fun p : E4 => WithLp.ofLp p) ⁻¹' s := by
    ext p
    rw [gridCell_coords]
    simp [s, I, Set.mem_pi]
  have hm : MeasurePreserving (fun p : E4 => WithLp.ofLp p)
      (volume : Measure E4) (volume : Measure (Fin 4 → ℝ)) := by
    first
    | exact PiLp.volume_preserving_ofLp (Fin 4)
    | exact PiLp.volume_preserving_ofLp
  rw [he]
  refine ⟨hs.preimage hm.measurable, ?_⟩
  rw [hm.measure_preimage hs.nullMeasurableSet]
  change Measure.pi (fun _ : Fin 4 => (volume : Measure ℝ))
    (Set.univ.pi I) = 1
  rw [Measure.pi_pi]
  simp [I, Real.volume_Ico]

private lemma gridCell_disjoint {z w : Fin 4 → ℤ} (hne : z ≠ w) :
    Disjoint (gridCell z) (gridCell w) := by
  refine Set.disjoint_left.mpr ?_
  intro p hp hq
  apply hne
  funext i
  have hz : ⌊p i⌋ = z i :=
    Int.floor_eq_iff.mpr ((gridCell_coords z p).mp hp i)
  have hw : ⌊p i⌋ = w i :=
    Int.floor_eq_iff.mpr ((gridCell_coords w p).mp hq i)
  exact hz.symm.trans hw

private lemma grid_volume_bound
    (A : E4 ≃L[ℝ] E4)
    (hdet : |LinearMap.det (A : E4 →ₗ[ℝ] E4)| = 1)
    (s : Finset (Fin 4 → ℤ)) (r R : ℝ) (hr : 0 < r) (hrR : r ≤ R)
    (hsub : ∀ z ∈ s, ∀ p : E4, p - intVec z ∈ unitCube → ‖A p‖ < R) :
    (s.card : ℝ) ≤ volume.real (Metric.ball (0 : E4) r) * (R / r) ^ 4 := by
  have hR : 0 < R := hr.trans_le hrR
  have hd : Pairwise (fun z w : ↥s => Disjoint (gridCell z.1) (gridCell w.1)) := by
    intro z w hne
    exact gridCell_disjoint (fun h => hne (Subtype.ext h))
  have hvol : volume (⋃ z : ↥s, gridCell z.1) = (s.card : ℝ≥0∞) := by
    rw [measure_iUnion hd (fun z => (gridCell_measure z.1).1)]
    simp [tsum_fintype, fun z => (gridCell_measure z).2]
  have hinc : (⋃ z : ↥s, gridCell z.1) ⊆
      A ⁻¹' Metric.ball (0 : E4) R := by
    intro p hp
    obtain ⟨z, hz⟩ := Set.mem_iUnion.mp hp
    change A p ∈ Metric.ball (0 : E4) R
    rw [Metric.mem_ball, dist_zero_right]
    exact hsub z.1 z.2 p hz
  have hcard : (s.card : ℝ≥0∞) ≤ volume (Metric.ball (0 : E4) R) := by
    calc
      _ = volume (⋃ z : ↥s, gridCell z.1) := hvol.symm
      _ ≤ volume (A ⁻¹' Metric.ball (0 : E4) R) := measure_mono hinc
      _ = _ := (det_one_preserves_volume A hdet).measure_preimage
        Metric.isOpen_ball.measurableSet.nullMeasurableSet
  have hfin : volume (Metric.ball (0 : E4) R) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      (isCompact_closedBall (0 : E4) R).measure_lt_top).ne
  have hscale := Measure.addHaar_ball_mul_of_pos (volume : Measure E4)
    (0 : E4) (show 0 < R / r by positivity) r
  rw [div_mul_cancel₀ _ hr.ne'] at hscale
  have h := ENNReal.toReal_mono hfin hcard
  rw [hscale, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h
  simpa [Measure.real, finrank_euclideanSpace, mul_comm] using h

private lemma grid_enlargement_eventually (D k b : ℝ) (hb : k < b) :
    ∀ᶠ n : ℕ in atTop, (1 + D / (n : ℝ)) ^ 4 * k ≤ b := by
  have hd : Tendsto (fun n : ℕ => D / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => (1 + D / (n : ℝ)) ^ 4 * k) atTop (𝓝 k) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add hd).pow 4).mul_const k
  filter_upwards [hl.eventually (gt_mem_nhds hb)] with n hn
  exact hn.le

private lemma ellipsoid_cube_cover
    (A : E4 ≃L[ℝ] E4)
    (hdet : |LinearMap.det (A : E4 →ₗ[ℝ] E4)| = 1)
    (k b : ℝ) (hk : 0 ≤ k) (hb : k < b) :
    ∀ᶠ n : ℕ in atTop, ∃ s : Finset E4,
      0 < volume.real (Metric.ball (0 : E4) (n : ℝ)) ∧
      (s.card : ℝ) * k ≤ volume.real (Metric.ball (0 : E4) (n : ℝ)) * b ∧
      ∀ p : E4, ‖A p‖ < (n : ℝ) → ∃ t ∈ s, p - t ∈ unitCube := by
  obtain ⟨C, hC, hCA⟩ := A.toContinuousLinearMap.bound
  obtain ⟨D, hD, hDA⟩ := A.symm.toContinuousLinearMap.bound
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    grid_enlargement_eventually (4 * C) k b hb] with n hn hlarge
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨N, hN⟩ := exists_nat_gt (D * (n : ℝ) + 2)
  let box : Finset (Fin 4 → ℤ) :=
    Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(N : ℤ)) (N : ℤ)
  let s := box.filter fun z =>
    ∃ q : E4, ‖A q‖ < (n : ℝ) ∧ q - intVec z ∈ unitCube
  have hvol : 0 < volume.real (Metric.ball (0 : E4) (n : ℝ)) := by
    apply ENNReal.toReal_pos
    · exact (Metric.isOpen_ball.measure_pos volume
        (Metric.nonempty_ball.mpr hn')).ne'
    · exact (lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
        (isCompact_closedBall (0 : E4) (n : ℝ)).measure_lt_top).ne
  refine ⟨s.image intVec, hvol, ?_, ?_⟩
  · have hsub : ∀ z ∈ s, ∀ p : E4, p - intVec z ∈ unitCube →
        ‖A p‖ < (n : ℝ) + 4 * C := by
      intro z hz p hp
      obtain ⟨q, hq, hqz⟩ := (Finset.mem_filter.mp hz).2
      have hp' : ‖A (p - intVec z)‖ ≤ C * 2 :=
        (hCA _).trans (mul_le_mul_of_nonneg_left (unitCube_norm_le hp) hC.le)
      have hq' : ‖A (q - intVec z)‖ ≤ C * 2 :=
        (hCA _).trans (mul_le_mul_of_nonneg_left (unitCube_norm_le hqz) hC.le)
      have heq : A p = A (p - intVec z) - A (q - intVec z) + A q := by
        rw [map_sub, map_sub]
        abel
      calc
        ‖A p‖ = ‖A (p - intVec z) - A (q - intVec z) + A q‖ := by
          rw [← heq]
        _ ≤ ‖A (p - intVec z) - A (q - intVec z)‖ + ‖A q‖ :=
          norm_add_le _ _
        _ ≤ ‖A (p - intVec z)‖ + ‖A (q - intVec z)‖ + ‖A q‖ :=
          add_le_add_left (norm_sub_le _ _) _
        _ < (n : ℝ) + 4 * C := by linarith
    have hc := grid_volume_bound A hdet s n ((n : ℝ) + 4 * C)
      hn' (by linarith) hsub
    have heq : ((n : ℝ) + 4 * C) / n = 1 + 4 * C / n := by
      rw [add_div, div_self hn'.ne']
    rw [heq] at hc
    rw [Finset.card_image_of_injective _ intVec_injective]
    calc
      (s.card : ℝ) * k ≤
          (volume.real (Metric.ball (0 : E4) (n : ℝ)) *
            (1 + 4 * C / n) ^ 4) * k :=
        mul_le_mul_of_nonneg_right hc hk
      _ = volume.real (Metric.ball (0 : E4) (n : ℝ)) *
          ((1 + 4 * C / n) ^ 4 * k) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hlarge hvol.le
  · intro p hp
    let z : Fin 4 → ℤ := fun i => ⌊p i⌋
    have hz : p - intVec z ∈ unitCube := by
      intro i
      change 0 ≤ p i - (⌊p i⌋ : ℝ) ∧ p i - (⌊p i⌋ : ℝ) < 1
      exact ⟨sub_nonneg.mpr (Int.floor_le _), by
        linarith [Int.lt_floor_add_one (p i)]⟩
    have hp' : ‖p‖ ≤ D * ‖A p‖ := by
      have hd : ‖A.symm (A p)‖ ≤ D * ‖A p‖ := hDA (A p)
      rwa [A.symm_apply_apply] at hd
    have hz' : ‖intVec z‖ < (N : ℝ) := by
      have heq : p - (p - intVec z) = intVec z := by abel
      have hnorm := norm_sub_le p (p - intVec z)
      rw [heq] at hnorm
      linarith [unitCube_norm_le hz, mul_lt_mul_of_pos_left hp hD]
    have hzbox : z ∈ box := by
      refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
      have hi : |(z i : ℝ)| ≤ (N : ℝ) := by
        rw [← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le (intVec z) i).trans hz'.le
      constructor
      · exact (Int.cast_le (R := ℝ)).mp (by simpa using (abs_le.mp hi).1)
      · exact (Int.cast_le (R := ℝ)).mp (by simpa using (abs_le.mp hi).2)
    have hzs : z ∈ s := Finset.mem_filter.mpr ⟨hzbox, p, hp, hz⟩
    exact ⟨intVec z, Finset.mem_image.mpr ⟨z, hzs, rfl⟩, hz⟩

private lemma finite_subseries_le {α β : Type*}
    (s : Finset α) (f : α → ℝ≥0∞) (g : β → ℝ≥0∞)
    (j : ↥s → β) (hj : Function.Injective j)
    (hle : ∀ x : ↥s, f x.1 ≤ g (j x)) :
    ∑ x ∈ s, f x ≤ ∑' y, g y := by
  classical
  calc
    ∑ x ∈ s, f x = ∑ x : ↥s, f x.1 := by
      simpa using (Finset.sum_attach s f).symm
    _ ≤ ∑ x : ↥s, g (j x) := Finset.sum_le_sum fun x _ => hle x
    _ = ∑ y ∈ Finset.univ.image j, g y := by
      rw [Finset.sum_image hj.injOn]
    _ ≤ ∑' y, g y :=
      ENNReal.summable.sum_le_tsum _ (fun _ _ => bot_le)

private lemma cubeGaussian_dominates
    (A : E4 ≃L[ℝ] E4) (a r : ℝ) (X : CountingMeasure)
    (hs : X.Simple) (t : E4) :
    (∑ x ∈ ((deform A X).window r).filter
        (fun x => A.symm x - t ∈ unitCube),
      ∑ y ∈ (deform A X).window r,
        ENNReal.ofReal (Real.exp (-a * ‖x - y‖ ^ 2))) ≤
          cubeGaussian A a t X := by
  let Y := deform A X
  let Z := CountingMeasure.translate (-t) X
  let p : E4 → E4 := fun x => A.symm x - t
  let s := (Y.window r).filter (fun x => p x ∈ unitCube)
  have hY : Y.Simple := deform_simple A hs
  have hp (x : E4) (hx : x ∈ Y.window r) : Z.mult (p x) = 1 := by
    change X.mult (A.symm x - t - -t) = 1
    rw [sub_neg_eq_add, sub_add_cancel]
    exact mult_of_mem_window hY hx
  have hinj : Function.Injective p := by
    intro x y h
    apply A.symm.injective
    simpa [p] using h
  let j : ↥s → {z : E4 // z ∈ unitCube ∧ Z.mult z ≠ 0} :=
    fun x => ⟨p x.1, (Finset.mem_filter.mp x.2).2,
      by rw [hp x.1 (Finset.mem_filter.mp x.2).1]; decide⟩
  let l : ↥(Y.window r) → {z : E4 // Z.mult z ≠ 0} :=
    fun y => ⟨p y.1, by rw [hp y.1 y.2]; decide⟩
  have hj : Function.Injective j := by
    intro x y h
    apply Subtype.ext
    exact hinj (congrArg Subtype.val h)
  have hl : Function.Injective l := by
    intro x y h
    apply Subtype.ext
    exact hinj (congrArg Subtype.val h)
  change (∑ x ∈ s, ∑ y ∈ Y.window r,
    ENNReal.ofReal (Real.exp (-a * ‖x - y‖ ^ 2))) ≤
      ∫⁻ x, ENNReal.ofReal (spatialGaussian A a x) ∂pairDiffMeasure Z
  simp only [pairDiffMeasure, lintegral_sum_measure, lintegral_smul_measure,
    smul_eq_mul, lintegral_dirac]
  refine finite_subseries_le s _ _ j hj ?_
  intro x
  have hx := (Finset.mem_filter.mp x.2).1
  have hjx : Z.mult (j x).1 = 1 := hp x.1 hx
  rw [hjx, Nat.cast_one, one_mul]
  refine finite_subseries_le (Y.window r) _ _ l hl ?_
  intro y
  have hly : Z.mult (l y).1 = 1 := hp y.1 y.2
  rw [hly, Nat.cast_one, one_mul]
  have hdiff : A ((j x).1 - (l y).1) = x.1 - y.1 := by
    change A ((A.symm x.1 - t) - (A.symm y.1 - t)) = x.1 - y.1
    rw [sub_sub_sub_cancel_right, map_sub, A.apply_symm_apply, A.apply_symm_apply]
  unfold spatialGaussian
  rw [hdiff]

private lemma window_le_cubes
    (A : E4 ≃L[ℝ] E4) (a r : ℝ) (X : CountingMeasure)
    (hs : X.Simple) (s : Finset E4)
    (hcover : ∀ p : E4, ‖A p‖ < r → ∃ t ∈ s, p - t ∈ unitCube) :
    ENNReal.ofReal (fullWindowSum (deform A X) a r) ≤
      ∑ t ∈ s, cubeGaussian A a t X := by
  let Y := deform A X
  let F : E4 → ℝ≥0∞ := fun x =>
    ∑ y ∈ Y.window r, ENNReal.ofReal (Real.exp (-a * ‖x - y‖ ^ 2))
  have hfull : ENNReal.ofReal (fullWindowSum Y a r) =
      ∑ x ∈ Y.window r, F x := by
    unfold fullWindowSum
    rw [ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl ?_
      intro x _
      exact ENNReal.ofReal_sum_of_nonneg fun y _ => (Real.exp_pos _).le
    · intro x _
      exact Finset.sum_nonneg fun y _ => (Real.exp_pos _).le
  change ENNReal.ofReal (fullWindowSum Y a r) ≤ _
  rw [hfull]
  calc
    (∑ x ∈ Y.window r, F x) ≤
        ∑ x ∈ Y.window r, ∑ t ∈ s, if A.symm x - t ∈ unitCube then F x else 0 := by
      refine Finset.sum_le_sum ?_
      intro x hx
      have hx' : ‖x‖ < r ∧ Y.mult x ≠ 0 := by
        simpa [CountingMeasure.window] using hx
      obtain ⟨t, ht, htx⟩ := hcover (A.symm x) (by
        rw [A.apply_symm_apply]
        exact hx'.1)
      calc
        F x = (if A.symm x - t ∈ unitCube then F x else 0) := by rw [if_pos htx]
        _ ≤ ∑ u ∈ s, if A.symm x - u ∈ unitCube then F x else 0 :=
          Finset.single_le_sum
            (f := fun u => if A.symm x - u ∈ unitCube then F x else 0)
            (fun _ _ => bot_le) ht
    _ = ∑ t ∈ s, ∑ x ∈ (Y.window r).filter
          (fun x => A.symm x - t ∈ unitCube), F x := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro t _
      rw [Finset.sum_filter]
    _ ≤ ∑ t ∈ s, cubeGaussian A a t X := by
      refine Finset.sum_le_sum ?_
      intro t _
      exact cubeGaussian_dominates A a r X hs t

private lemma stationary_window_majorants
    (P : Measure CountingMeasure) (hP : StationaryUnitGapLaw P)
    (A : E4 ≃L[ℝ] E4)
    (hdet : |LinearMap.det (A : E4 →ₗ[ℝ] E4)| = 1)
    (a : ℝ) (hi : Integrable (spatialGaussian A a) (autocorr P))
    (b : ℝ) (hb : (∫ x, spatialGaussian A a x ∂autocorr P) < b) :
    ∃ U : ℕ → CountingMeasure → ℝ≥0∞,
      (∀ n, Measurable (U n)) ∧
      (∀ᵐ X ∂P, ∀ᶠ n : ℕ in atTop,
        ENNReal.ofReal (normalizedWindow (deform A X) a n) ≤ U n X) ∧
      ∀ᶠ n : ℕ in atTop, (∫⁻ X, U n X ∂P) ≤ ENNReal.ofReal b := by
  let k := ∫ x, spatialGaussian A a x ∂autocorr P
  have hk : 0 ≤ k := integral_nonneg (spatialGaussian_nonneg A a)
  have hb0 : 0 < b := lt_of_le_of_lt hk hb
  let V : ℕ → ℝ := fun n => volume.real (Metric.ball (0 : E4) (n : ℝ))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ellipsoid_cube_cover A hdet k b hk hb)
  have hex (n : ℕ) : ∃ s : Finset E4, N ≤ n →
      0 < V n ∧ (s.card : ℝ) * k ≤ V n * b ∧
      ∀ p : E4, ‖A p‖ < (n : ℝ) → ∃ t ∈ s, p - t ∈ unitCube := by
    by_cases hn : N ≤ n
    · obtain ⟨s, hs⟩ := hN n hn
      exact ⟨s, fun _ => hs⟩
    · exact ⟨∅, fun h => (hn h).elim⟩
  choose s hs using hex
  choose W hWmeas hWae hWint using cubeGaussian_expectation P hP A a hi
  let U : ℕ → CountingMeasure → ℝ≥0∞ :=
    fun n X => ENNReal.ofReal (V n)⁻¹ * ∑ t ∈ s n, W t X
  refine ⟨U, ?_, ?_, ?_⟩
  · intro n
    unfold U
    exact measurable_const.mul (Finset.measurable_fun_sum _ (fun t _ => hWmeas t))
  · have heq : ∀ᵐ X ∂P, ∀ n : ℕ, ∀ t : ↥(s n),
        W t.1 X = cubeGaussian A a t.1 X := by
      refine ae_all_iff.2 fun n => ?_
      exact ae_all_iff.2 fun t => hWae t.1
    filter_upwards [hP.2.1, heq] with X hX hXeq
    have hsimple := unitGap_simple hX.1 hX.2
    filter_upwards [eventually_ge_atTop N] with n hn
    obtain ⟨hv, _, hc⟩ := hs n hn
    have hle := window_le_cubes A a n X hsimple (s n) hc
    have hw : (∑ t ∈ s n, W t X) = ∑ t ∈ s n, cubeGaussian A a t X := by
      refine Finset.sum_congr rfl ?_
      intro t ht
      exact hXeq n ⟨t, ht⟩
    change ENNReal.ofReal (fullWindowSum (deform A X) a n / V n) ≤
      ENNReal.ofReal (V n)⁻¹ * ∑ t ∈ s n, W t X
    rw [hw, div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hv.le)]
    exact mul_le_mul_right hle _
  · filter_upwards [eventually_ge_atTop N] with n hn
    obtain ⟨hv, hcard, _⟩ := hs n hn
    have hsum : (∫⁻ X, ∑ t ∈ s n, W t X ∂P) =
        (s n).card * ENNReal.ofReal k := by
      rw [lintegral_finsetSum _ (fun t _ => hWmeas t)]
      simp [hWint, k, nsmul_eq_mul]
    have hr : (V n)⁻¹ * ((s n).card * k) ≤ b := by
      rw [← div_eq_inv_mul, div_le_iff₀ hv]
      linarith
    have hr' := ENNReal.ofReal_le_ofReal hr
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hv.le),
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast] at hr'
    unfold U
    rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ (fun t _ => hWmeas t)),
      hsum]
    exact hr'

private lemma fatou_constant_lower
    (P : Measure CountingMeasure) [IsProbabilityMeasure P]
    (U : ℕ → CountingMeasure → ℝ≥0∞) (hU : ∀ n, Measurable (U n))
    (b c : ℝ) (hc : 0 < c) (hbc : b < c)
    (hlower : ∀ᵐ X ∂P, ∀ᶠ n : ℕ in atTop, ENNReal.ofReal c ≤ U n X)
    (hupper : ∀ᶠ n : ℕ in atTop, (∫⁻ X, U n X ∂P) ≤ ENNReal.ofReal b) :
    False := by
  have hpoint : ∀ᵐ X ∂P,
      ENNReal.ofReal c ≤ liminf (fun n => U n X) atTop := by
    filter_upwards [hlower] with X hX
    have hh : (fun _ : ℕ => ENNReal.ofReal c) ≤ᶠ[atTop] (fun n => U n X) := hX
    simpa using liminf_le_liminf hh
  have hlim : liminf (fun n => ∫⁻ X, U n X ∂P) atTop ≤ ENNReal.ofReal b := by
    have hh : (fun n => ∫⁻ X, U n X ∂P) ≤ᶠ[atTop]
        (fun _ : ℕ => ENNReal.ofReal b) := hupper
    simpa using liminf_le_liminf hh
  have hfatou :
      (∫⁻ X, liminf (fun n => U n X) atTop ∂P) ≤
        liminf (fun n => ∫⁻ X, U n X ∂P) atTop := by
    first
    | exact lintegral_liminf_le U hU
    | exact lintegral_liminf_le hU
  have hle : ENNReal.ofReal c ≤ ENNReal.ofReal b := by
    calc
      ENNReal.ofReal c = ∫⁻ _X, ENNReal.ofReal c ∂P := by simp
      _ ≤ ∫⁻ X, liminf (fun n => U n X) atTop ∂P :=
        lintegral_mono_ae hpoint
      _ ≤ _ := hfatou.trans hlim
  exact (not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff hc).2 hbc)) hle

private lemma exists_improvement_of_spatial_bound
    (P : Measure CountingMeasure) (hP : StationaryUnitGapLaw P)
    (A : E4 ≃L[ℝ] E4)
    (hdet : |LinearMap.det (A : E4 →ₗ[ℝ] E4)| = 1)
    (a E : ℝ) (hE : 0 < E)
    (hi : Integrable (spatialGaussian A a) (autocorr P))
    (hmean : (∫ x, spatialGaussian A a x ∂autocorr P) < (1 + E) / 2) :
    ∃ Y : CountingMeasure, Y.Simple ∧ Y.HalfDensity ∧
      Y.gaussianEnergy a < ENNReal.ofReal E := by
  letI : IsProbabilityMeasure P := hP.1
  obtain ⟨b, hb, hb'⟩ := exists_between hmean
  obtain ⟨c, hbc, hc⟩ := exists_between hb'
  have hk : 0 ≤ ∫ x, spatialGaussian A a x ∂autocorr P :=
    integral_nonneg (spatialGaussian_nonneg A a)
  have hc0 : 0 < c := lt_trans (lt_of_le_of_lt hk hb) hbc
  obtain ⟨U, hU, hdom, hupper⟩ :=
    stationary_window_majorants P hP A hdet a hi b hb
  by_contra hnone
  apply fatou_constant_lower P U hU b c hc0 hbc _ hupper
  filter_upwards [hP.2.1, hdom] with X hX hXdom
  have hs := deform_simple A (unitGap_simple hX.1 hX.2)
  have hd := deform_halfDensity A hdet hX.1 hX.2
  have he : ENNReal.ofReal E ≤ (deform A X).gaussianEnergy a := by
    by_contra! h
    exact hnone ⟨deform A X, hs, hd, h⟩
  have hl := eventual_window_lower hs hd a E c hE he hc
  filter_upwards [hl, hXdom] with n hn hd' 
  exact le_trans (ENNReal.ofReal_le_ofReal hn) hd'

private lemma spatial_bound_of_frequency_bound
    (P : Measure CountingMeasure) (η : Measure E4) (hη : IsDiffraction P η)
    (A : E4 ≃L[ℝ] E4)
    (hdet : |LinearMap.det (A : E4 →ₗ[ℝ] E4)| = 1)
    (hsym : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ)
    (a : ℝ) (ha : 0 < a)
    (hfreq : (∫ ξ, frequencyGaussian A (Real.pi ^ 2 / a) ξ ∂η) <
      1 + 24 * Real.exp (-(Real.pi ^ 2 / a))) :
    (∫ x, spatialGaussian A a x ∂autocorr P) < (1 + energyD4 a) / 2 := by
  obtain ⟨_, _, he⟩ := gaussian_duality P η hη A hdet hsym a ha
  have hp : 0 < (Real.pi / a) ^ 2 := by positivity
  have hm := mul_lt_mul_of_pos_left hfreq hp
  have hd := energyD4_lower a ha
  linarith

private lemma small_parameter_of_atTop
    (Q : ℝ → Prop) (hQ : ∀ᶠ T : ℝ in atTop, Q T) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a < a₀ →
      a < 1 ∧ Q (Real.pi ^ 2 / a) := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 hQ
  let K := max M 1
  have hK : 0 < K := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨min 1 (Real.pi ^ 2 / K), by positivity, ?_⟩
  intro a ha ha₀
  obtain ⟨ha₁, ha₂⟩ := lt_min_iff.mp ha₀
  refine ⟨ha₁, hM _ ?_⟩
  have hmul : a * K < Real.pi ^ 2 := (lt_div_iff₀ hK).mp ha₂
  have hKa : K < Real.pi ^ 2 / a := by
    rw [lt_div_iff₀ ha, mul_comm]
    exact hmul
  exact le_trans (le_max_left _ _) hKa.le

/-- **Theorem 2 Part 1 (Determinant-one Gaussian comparison):**
If `P` is a stationary unit-gap law with diffraction `η` and `B` is a symmetric trace-free
`4 × 4` real matrix with `∫_{S³} exp(-ξᵀ B ξ) dη(ξ) < 24`, then for all sufficiently small
`a > 0` there is a simple half-density configuration `Y` strictly beating `energyD4 a`. -/
theorem gaussian_improvement_of_reweighted_mass_lt_24
    (P : Measure CountingMeasure) (hP : StationaryUnitGapLaw P)
    (η : Measure E4) (hη : IsDiffraction P η)
    (B : Matrix (Fin 4) (Fin 4) ℝ) (hBsym : B.IsSymm) (hBtr : B.trace = 0)
    (hI : (∫ ξ in Metric.sphere (0 : E4) 1,
      Real.exp (-⟪ξ, B.toEuclideanLin ξ⟫_ℝ) ∂η) < 24) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a < a₀ →
      ∃ Y : CountingMeasure, Y.Simple ∧ Y.HalfDensity ∧
        Y.gaussianEnergy a < ENNReal.ofReal (energyD4 a) := by
  have hfreq := eventual_frequency_bound P hP η hη B.toEuclideanLin hI
  obtain ⟨a₀, ha₀, hsmall⟩ := small_parameter_of_atTop _ hfreq
  refine ⟨a₀, ha₀, ?_⟩
  intro a ha ha'
  obtain ⟨ha₁, hbound⟩ := hsmall a ha ha'
  have hT : 0 < Real.pi ^ 2 / a := by positivity
  obtain ⟨A, hdet, hsym, hquad⟩ :=
    exists_deformation B hBsym hBtr (Real.pi ^ 2 / a) hT
  obtain ⟨hfi, hsi, _⟩ := gaussian_duality P η hη A hdet hsym a ha
  have hlt := hbound A hquad hfi
  have hmean := spatial_bound_of_frequency_bound P η hη A hdet hsym a ha hlt
  exact exists_improvement_of_spatial_bound P hP A hdet a (energyD4 a)
    (energyD4_pos_small a ha ha₁) hsi hmean

end FirstShell.GaussianComparison
