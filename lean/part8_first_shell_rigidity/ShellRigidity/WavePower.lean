-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Waves
public import ShellRigidity.DirectionalProbe

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap
open scoped InnerProductSpace

set_option autoImplicit false

theorem wave_power_bound {f : Field} {w : ℕ → Waves} {C : ℝ}
    (ha : waveApprox f w C) (d p : E4) :
    ∃ A R : ℝ, 0 ≤ A ∧ 0 ≤ R ∧ ∀ n m : ℕ,
      ‖(w n).power d m p‖ ≤ A * R ^ m := by
  obtain ⟨K, hK⟩ := directional_probe d
  have hphase (u q x : E4) :
      phase u (q - x) = phase u q * phase u (-x) := by
    unfold phase
    rw [sub_eq_add_neg, inner_add_right, mul_add, Complex.ofReal_add,
      add_mul, Complex.exp_add]
  have hint (u : E4) :
      Integrable (fun x : E4 => K x * phase u (-x)) volume := by
    have hc : Continuous (fun x : E4 => phase u (-x)) := by
      unfold phase
      fun_prop
    refine K.integrable.norm.mono' (K.continuous.mul hc).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    simp only [norm_mul, phase, Complex.norm_exp_ofReal_mul_I, mul_one, le_refl]
  have hstep (v : Waves) (m : ℕ) (q : E4) :
      v.power d (m + 1) q =
        ∫ x : E4, K x * v.power d m (q - x) ∂volume := by
    let b (i : Fin v.n) : ℂ :=
      v.amplitude q i * (⟪v.u i, d⟫_ℝ : ℂ) ^ m
    let T (i : Fin v.n) (x : E4) : ℂ :=
      b i * (K x * phase (v.u i) (-x))
    have hsum (x : E4) :
        K x * v.power d m (q - x) = ∑ i, T i x := by
      unfold Waves.power
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [T, b, Waves.amplitude]
      rw [hphase]
      ring
    calc
      v.power d (m + 1) q = ∑ i, ∫ x : E4, T i x ∂volume := by
        unfold Waves.power
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [T, b]
        rw [integral_const_mul, hK (v.u i) (v.unit i), pow_succ]
        exact (mul_assoc _ _ _).symm
      _ = ∫ x : E4, (∑ i, T i x) ∂volume := by
        symm
        apply integral_finsetSum
        intro i _
        exact (hint (v.u i)).const_mul (b i)
      _ = ∫ x : E4, K x * v.power d m (q - x) ∂volume :=
        integral_congr_ae (Eventually.of_forall fun x => (hsum x).symm)
  let g (x : E4) : ℝ := ‖K x‖ * (1 + ‖x‖) ^ 6
  have hg : Integrable g volume := directional_integrable K
  let R : ℝ := ∫ x : E4, g x ∂volume
  have hR : 0 ≤ R := by
    have hg0 (x : E4) : 0 ≤ g x := by
      unfold g
      positivity
    exact integral_nonneg hg0
  have hC : 0 ≤ C := ha.1
  refine ⟨C * (1 + ‖p‖) ^ 6, R, by positivity, hR, ?_⟩
  intro n m
  induction m generalizing p with
  | zero =>
      simpa only [Waves.power, Waves.value, pow_zero, mul_one] using ha.2.1 n p
  | succ m ih =>
      have hbound (x : E4) :
          ‖K x * (w n).power d m (p - x)‖ ≤
            (C * (1 + ‖p‖) ^ 6 * R ^ m) * g x := by
        have hlin : 1 + ‖p - x‖ ≤ (1 + ‖p‖) * (1 + ‖x‖) := by
          nlinarith only [norm_sub_le p x, mul_nonneg (norm_nonneg p) (norm_nonneg x)]
        rw [norm_mul]
        calc
          _ ≤ ‖K x‖ * (C * (1 + ‖p - x‖) ^ 6 * R ^ m) :=
            mul_le_mul_of_nonneg_left (ih (p - x)) (norm_nonneg _)
          _ ≤ ‖K x‖ * (C * ((1 + ‖p‖) * (1 + ‖x‖)) ^ 6 * R ^ m) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (by positivity) hlin 6) hC)
                (pow_nonneg hR m))
              (norm_nonneg _)
          _ = (C * (1 + ‖p‖) ^ 6 * R ^ m) * g x := by
            dsimp only [g]
            rw [mul_pow]
            ac_rfl
      rw [hstep (w n) m p]
      calc
        _ ≤ ∫ x : E4, (C * (1 + ‖p‖) ^ 6 * R ^ m) * g x ∂volume := by
          apply norm_integral_le_of_norm_le
          · exact hg.const_mul _
          · exact Eventually.of_forall hbound
        _ = C * (1 + ‖p‖) ^ 6 * R ^ (m + 1) := by
          rw [integral_const_mul, pow_succ R m]
          exact mul_assoc _ _ R

end ShellRigidity

end

end
