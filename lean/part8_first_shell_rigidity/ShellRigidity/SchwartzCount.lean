-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.PSeries
public import FirstShell.Defs
public import ShellRigidity.Filters

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FirstShell.UnitGapBasics FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

/-- The absolute mass of a Schwartz function is uniformly bounded over
translation-bounded unit-gap counting measures. -/
theorem schwartz_mass (f : 𝓢(E4, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : CountingMeasure, X.TranslationBounded → X.UnitGap →
      Summable (fun p : E4 => (X.mult p : ℝ) * ‖f p‖) ∧
      (∑' p : E4, (X.mult p : ℝ) * ‖f p‖) ≤ C := by
  obtain ⟨B, hB⟩ := unitGap_uniform_ball_bound
  obtain ⟨A, hA⟩ := f.decay' 0 0
  obtain ⟨D, hD⟩ := f.decay' 6 0
  have h0 (p : E4) : ‖f p‖ ≤ A := by
    have hh := hA p
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hh
    exact hh
  have h6 (p : E4) : ‖p‖ ^ 6 * ‖f p‖ ≤ D := by
    have hh := hD p
    simp only [norm_iteratedFDeriv_zero] at hh
    exact hh
  let K : ℝ := 2 ^ 6 * max A D
  have hK : 0 ≤ K :=
    mul_nonneg (by norm_num)
      (((norm_nonneg (f 0)).trans (h0 0)).trans (le_max_left _ _))
  let shell : E4 → ℕ := fun p => ⌊‖p‖⌋₊
  have hdecay (p : E4) : ‖f p‖ ≤ K / ((shell p : ℝ) + 1) ^ 6 := by
    have hp : (shell p : ℝ) ≤ ‖p‖ := Nat.floor_le (norm_nonneg p)
    have hle : (shell p : ℝ) + 1 ≤ 2 * max 1 ‖p‖ := by
      linarith only [hp, le_max_left (1 : ℝ) ‖p‖, le_max_right (1 : ℝ) ‖p‖]
    have hmax : (max 1 ‖p‖) ^ 6 * ‖f p‖ ≤ max A D := by
      rcases le_total 1 ‖p‖ with h | h
      · rw [max_eq_right h]
        exact (h6 p).trans (le_max_right _ _)
      · rw [max_eq_left h, one_pow, one_mul]
        exact (h0 p).trans (le_max_left _ _)
    rw [le_div_iff₀ (by positivity), mul_comm]
    calc
      _ ≤ (2 * max 1 ‖p‖) ^ 6 * ‖f p‖ :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) hle 6) (norm_nonneg _)
      _ ≤ K := by
        rw [mul_pow, mul_assoc]
        exact mul_le_mul_of_nonneg_left hmax (by norm_num)
  let major : ℕ → ℝ := fun n =>
    (B : ℝ) * 11 ^ 4 * K * (1 / ((n : ℝ) + 1) ^ 2)
  have hmajor_nn (n : ℕ) : 0 ≤ major n := by
    unfold major
    positivity
  have hmajor : Summable major := by
    have hp : Summable (fun n : ℕ => 1 / (n : ℝ) ^ ((2 : ℕ) : ℝ)) :=
      Real.summable_one_div_nat_rpow.mpr (by norm_num)
    have hshift : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
      refine (hp.comp_injective Nat.succ_injective).congr fun n => ?_
      change 1 / (n.succ : ℝ) ^ ((2 : ℕ) : ℝ) = 1 / ((n : ℝ) + 1) ^ 2
      rw [Nat.cast_succ, Real.rpow_natCast]
    exact hshift.mul_left ((B : ℝ) * 11 ^ 4 * K)
  refine ⟨∑' n : ℕ, major n, tsum_nonneg hmajor_nn, ?_⟩
  intro X htb hgap
  let w : E4 → ℝ := fun p => (X.mult p : ℝ) * ‖f p‖
  have hw (p : E4) : 0 ≤ w p :=
    mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
  have hannulus (n : ℕ) (s : Finset E4) (hs : ∀ p ∈ s, shell p = n) :
      ∑ p ∈ s, w p ≤ major n := by
    have hsub : s.filter (fun p => X.mult p ≠ 0) ⊆ X.window ((n : ℝ) + 1) := by
      intro p hp
      obtain ⟨hps, hne⟩ := Finset.mem_filter.mp hp
      refine (X.finite_support _).mem_toFinset.mpr ⟨?_, hne⟩
      rw [← hs p hps]
      exact Nat.lt_floor_add_one ‖p‖
    have hlin : 4 * ((n : ℝ) + 1) + 7 ≤ 11 * ((n : ℝ) + 1) := by
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpoly := ballCount_le_poly (hB X htb hgap)
      (by positivity : 0 ≤ (n : ℝ) + 1)
    have hcount : (∑ p ∈ s, (X.mult p : ℝ)) ≤
        (B : ℝ) * (11 * ((n : ℝ) + 1)) ^ 4 := by
      calc
        (∑ p ∈ s, (X.mult p : ℝ)) =
            ∑ p ∈ s.filter (fun p => X.mult p ≠ 0), (X.mult p : ℝ) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases hm : X.mult p = 0 <;> simp [hm]
        _ ≤ ∑ p ∈ X.window ((n : ℝ) + 1), (X.mult p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun _ _ _ => Nat.cast_nonneg _)
        _ = (X.ballCount 0 ((n : ℝ) + 1) : ℝ) := by
          unfold CountingMeasure.ballCount
          simp only [norm_zero, zero_add, dist_zero_right, Nat.cast_sum,
            Nat.cast_ite, Nat.cast_zero]
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [if_pos ((X.finite_support _).mem_toFinset.mp hp).1]
        _ ≤ (B : ℝ) * (4 * ((n : ℝ) + 1) + 7) ^ 4 := hpoly
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hlin 4) (Nat.cast_nonneg _)
    calc
      (∑ p ∈ s, w p) ≤
          (∑ p ∈ s, (X.mult p : ℝ)) * (K / ((n : ℝ) + 1) ^ 6) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun p hp => ?_
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        rw [← hs p hp]
        exact hdecay p
      _ ≤ (B : ℝ) * (11 * ((n : ℝ) + 1)) ^ 4 * (K / ((n : ℝ) + 1) ^ 6) :=
        mul_le_mul_of_nonneg_right hcount (by positivity)
      _ = major n := by
        unfold major
        have hn : 0 < (n : ℝ) + 1 := by positivity
        rw [mul_pow]
        field_simp [hn.ne'] <;> ring
  have hfin (s : Finset E4) : (∑ p ∈ s, w p) ≤ ∑' n : ℕ, major n := by
    calc
      (∑ p ∈ s, w p) =
          ∑ n ∈ s.image shell, ∑ p ∈ s.filter (fun p => shell p = n), w p :=
        (Finset.sum_fiberwise_of_maps_to (g := shell)
          (fun p hp => Finset.mem_image_of_mem shell hp) w).symm
      _ ≤ ∑ n ∈ s.image shell, major n := by
        refine Finset.sum_le_sum fun n _ => ?_
        exact hannulus n _ (fun p hp => (Finset.mem_filter.mp hp).2)
      _ ≤ ∑' n : ℕ, major n :=
        hmajor.sum_le_tsum _ (fun n _ => hmajor_nn n)
  have hsum : Summable w := summable_of_sum_le hw hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

end ShellRigidity
