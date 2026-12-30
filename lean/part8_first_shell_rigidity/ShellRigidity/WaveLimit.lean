-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Waves

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap
open scoped InnerProductSpace

set_option autoImplicit false

theorem wave_limit {f : Field} {w : ℕ → Waves} {C : ℝ}
    (ha : waveApprox f w C) (B : 𝓢(E4, ℂ)) (p : E4) :
    Tendsto (fun n => quadratic B (w n).value p) atTop
      (𝓝 (quadratic B (fun x => f x) p)) := by
  let g : 𝓢(E4, ℂ) := 𝓕⁻ B
  have hg : Continuous (fun z : E4 => g (z - p)) :=
    g.continuous.comp (continuous_id.sub continuous_const)
  have hweight : Integrable (fun z : E4 => ((1 + ‖z‖) ^ 6)⁻¹) volume := by
    have h := integrable_one_add_norm (μ := volume) (E := E4) (r := (6 : ℝ)) (by
      rw [finrank_euclideanSpace_fin]
      norm_num)
    refine h.congr (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [Real.rpow_neg (by positivity),
      show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hkernel :
      Integrable (fun z : E4 => ‖g (z - p)‖ * (1 + ‖z‖) ^ 12) volume := by
    obtain ⟨A, hA⟩ := g.decay' 0 0
    obtain ⟨D, hD⟩ := g.decay' 18 0
    have hdecay (z : E4) :
        (1 + ‖z‖) ^ 18 * ‖g (z - p)‖ ≤ (2 + ‖p‖) ^ 18 * max A D := by
      have hle : 1 + ‖z‖ ≤ (2 + ‖p‖) * max 1 ‖z - p‖ := by
        have hz := norm_add_le (z - p) p
        rw [sub_add_cancel] at hz
        have h₁ := le_max_left (1 : ℝ) ‖z - p‖
        have h₂ := le_max_right (1 : ℝ) ‖z - p‖
        linarith only [hz, h₁, h₂,
          mul_le_mul_of_nonneg_left h₁ (norm_nonneg p)]
      have hmax : (max 1 ‖z - p‖) ^ 18 * ‖g (z - p)‖ ≤ max A D := by
        rcases le_total 1 ‖z - p‖ with h | h
        · rw [max_eq_right h]
          have hd := hD (z - p)
          simp only [norm_iteratedFDeriv_zero] at hd
          exact hd.trans (le_max_right _ _)
        · rw [max_eq_left h, one_pow, one_mul]
          have hd := hA (z - p)
          simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hd
          exact hd.trans (le_max_left _ _)
      calc
        _ ≤ ((2 + ‖p‖) * max 1 ‖z - p‖) ^ 18 * ‖g (z - p)‖ :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) hle 18) (norm_nonneg _)
        _ ≤ (2 + ‖p‖) ^ 18 * max A D := by
          rw [mul_pow, mul_assoc]
          exact mul_le_mul_of_nonneg_left hmax (by positivity)
    have hc : Continuous (fun z : E4 => ‖g (z - p)‖ * (1 + ‖z‖) ^ 12) :=
      hg.norm.mul ((continuous_const.add continuous_id.norm).pow 12)
    refine (hweight.const_mul ((2 + ‖p‖) ^ 18 * max A D)).mono'
      hc.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    change ‖‖g (z - p)‖ * (1 + ‖z‖) ^ 12‖ ≤
      (2 + ‖p‖) ^ 18 * max A D * ((1 + ‖z‖) ^ 6)⁻¹
    rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv,
      le_div_iff₀ (by positivity), mul_assoc, ← pow_add, mul_comm]
    exact hdecay z
  have hvalue (v : Waves) : Continuous v.value := by
    have hterm (i : Fin v.n) : Continuous (fun z : E4 => v.amplitude z i) := by
      unfold Waves.amplitude phase
      fun_prop
    have hsum (s : Finset (Fin v.n)) :
        Continuous (fun z : E4 => ∑ i ∈ s, v.amplitude z i) := by
      induction s using Finset.induction_on with
      | empty => simp [continuous_const]
      | @insert i s hi ih =>
        simp_rw [Finset.sum_insert hi]
        exact (hterm i).add ih
    exact hsum Finset.univ
  unfold quadratic
  refine tendsto_integral_of_dominated_convergence
    (fun z : E4 => ‖g (z - p)‖ * (1 + ‖z‖) ^ 12 * C ^ 2)
    ?_ (hkernel.mul_const (C ^ 2)) ?_ ?_
  · intro n
    exact ((Complex.continuous_re.comp hg).mul
      ((hvalue (w n)).norm.pow 2)).aestronglyMeasurable
  · intro n
    refine Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖(w n).value z‖)]
    calc
      _ ≤ ‖g (z - p)‖ * (C * (1 + ‖z‖) ^ 6) ^ 2 :=
        mul_le_mul (Complex.abs_re_le_norm _)
          (pow_le_pow_left₀ (norm_nonneg _) (ha.2.1 n z) 2)
          (sq_nonneg _) (norm_nonneg _)
      _ = ‖g (z - p)‖ * (1 + ‖z‖) ^ 12 * C ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm (C ^ 2), ← mul_assoc]
  · refine Eventually.of_forall fun z => ?_
    exact ((ha.2.2 z).norm.pow 2).const_mul (g (z - p)).re

end ShellRigidity

end

end
