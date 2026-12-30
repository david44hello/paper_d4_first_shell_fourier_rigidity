-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import FirstShell.Proofs.CampbellDiffraction
public import ShellRigidity.Spatial
public import ShellRigidity.GaussFourier

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap
open scoped InnerProductSpace

set_option autoImplicit false

private lemma spatial_measurable_shift (t : E4) : Measurable (shift t) := by
  let F : C(C(E4, ℝ) × E4, ℝ) :=
    ⟨fun p => p.1 (p.2 - t), by fun_prop⟩
  change Measurable (fun ω : Sample =>
    (CountingMeasure.translate t ω.1, F.curry ω.2))
  exact ((FirstShell.CampbellDiffraction.measurable_translate t).comp
    measurable_fst).prodMk (F.curry.continuous.measurable.comp measurable_snd)

private lemma spatial_square_moment {P : Measure CountingMeasure}
    {J : Measure Sample} (hj : joint P J)
    (hi : Integrable (fun ω => ω.2 0 ^ 2) J) (x : E4) :
    Integrable (fun ω => ω.2 x ^ 2) J ∧
      (∫ ω, ω.2 x ^ 2 ∂J) = moment J := by
  have hs := spatial_measurable_shift (-x)
  have h : Integrable (fun ω => ω.2 0 ^ 2) (J.map (shift (-x))) ∧
      (∫ ω, ω.2 0 ^ 2 ∂(J.map (shift (-x)))) = moment J := by
    rw [hj.2.2.1 (-x)]
    exact ⟨hi, rfl⟩
  have hm := h.1.aestronglyMeasurable
  rw [integrable_map_measure hm hs.aemeasurable,
    integral_map hs.aemeasurable hm] at h
  change Integrable (fun ω => ω.2 (0 - (-x)) ^ 2) J ∧
    (∫ ω, ω.2 (0 - (-x)) ^ 2 ∂J) = moment J at h
  simpa only [zero_sub, neg_neg] using h

/-- A nonnegative integrable weight gives an integrable spatial average,
with expectation determined by its mass and the stationary second moment. -/
private lemma weighted_square_average {P : Measure CountingMeasure}
    {J : Measure Sample} (hj : joint P J)
    (hi : Integrable (fun ω => ω.2 0 ^ 2) J)
    {w : E4 → ℝ} (hm : Measurable w) (hw : Integrable w volume)
    (hw₀ : ∀ x, 0 ≤ w x) (T : E4 → E4) (hT : Measurable T) :
    (∀ᵐ ω ∂J, Integrable (fun x => w x * ω.2 (T x) ^ 2) volume) ∧
      Integrable (fun ω => ∫ x, w x * ω.2 (T x) ^ 2 ∂volume) J ∧
      (∫ ω, (∫ x, w x * ω.2 (T x) ^ 2 ∂volume) ∂J) =
        (∫ x, w x ∂volume) * moment J := by
  haveI : IsProbabilityMeasure J := hj.1
  let F : E4 × Sample → ℝ := fun p => w p.1 * p.2.2 (T p.1) ^ 2
  have hF : Measurable F := by
    have heval : Continuous (fun p : C(E4, ℝ) × E4 => p.1 p.2 ^ 2) := by
      fun_prop
    have hpair : Measurable (fun p : E4 × Sample => (p.2.2, T p.1)) :=
      (measurable_snd.comp measurable_snd).prodMk (hT.comp measurable_fst)
    exact (hm.comp measurable_fst).mul (heval.measurable.comp hpair)
  have hFm : AEStronglyMeasurable F (volume.prod J) :=
    hF.aestronglyMeasurable
  have hnorm (x : E4) (ω : Sample) : ‖F (x, ω)‖ = F (x, ω) :=
    Real.norm_of_nonneg (mul_nonneg (hw₀ x) (sq_nonneg (ω.2 (T x))))
  have hmean (x : E4) : (∫ ω, F (x, ω) ∂J) = w x * moment J := by
    change (∫ ω, w x * ω.2 (T x) ^ 2 ∂J) = _
    rw [integral_const_mul, (spatial_square_moment hj hi (T x)).2]
  have hprod : Integrable F (volume.prod J) := by
    refine (integrable_prod_iff hFm).mpr ⟨?_, ?_⟩
    · exact Eventually.of_forall fun x =>
        (spatial_square_moment hj hi (T x)).1.const_mul (w x)
    · simp_rw [hnorm, hmean]
      exact hw.mul_const (moment J)
  obtain ⟨hae, havg⟩ := (integrable_prod_iff' hFm).mp hprod
  simp_rw [hnorm] at havg
  refine ⟨hae, havg, ?_⟩
  calc
    (∫ ω, (∫ x, F (x, ω) ∂volume) ∂J) =
        ∫ p, F p ∂(volume.prod J) :=
      (integral_prod_symm F hprod).symm
    _ = ∫ x, (∫ ω, F (x, ω) ∂J) ∂volume :=
      integral_prod F hprod
    _ = (∫ x, w x ∂volume) * moment J := by
      simp_rw [hmean]
      rw [integral_mul_const]

theorem spatial_average {P : Measure CountingMeasure} {J : Measure Sample}
    (hj : joint P J) (hi : Integrable (fun ω => ω.2 0 ^ 2) J) (n : ℕ) :
    Integrable (fun ω => spatial n ω.2) J ∧
      (∫ ω, spatial n ω.2 ∂J) = moment J := by
  have hc : Continuous heatWeight := by
    unfold heatWeight
    fun_prop
  have h₀ (x : E4) : 0 ≤ heatWeight x := (Real.exp_pos _).le
  obtain ⟨_, havg, heq⟩ := weighted_square_average hj hi hc.measurable
    heat_integrable h₀ (fun x : E4 => (n : ℝ) • x) (by fun_prop)
  rw [heat_mass, one_mul] at heq
  exact ⟨havg, heq⟩

theorem temperate_ae {P : Measure CountingMeasure} {J : Measure Sample}
    (hj : joint P J) (hi : Integrable (fun ω => ω.2 0 ^ 2) J) :
    ∀ᵐ ω ∂J, temperate ω.2 := by
  let w : E4 → ℝ := fun x => (1 + ‖x‖) ^ (-(6 : ℤ))
  have hm : Measurable w := by
    unfold w
    simp_rw [zpow_neg]
    change Measurable (fun x : E4 => ((1 + ‖x‖) ^ (6 : ℕ))⁻¹)
    fun_prop
  have hw : Integrable w volume := by
    have h := integrable_one_add_norm (μ := volume) (E := E4) (r := (6 : ℝ)) (by
      rw [finrank_euclideanSpace_fin]
      norm_num)
    refine h.congr (Eventually.of_forall fun x => ?_)
    dsimp only [w]
    rw [show (-(6 : ℝ)) = ((-(6 : ℤ) : ℤ) : ℝ) by norm_num,
      Real.rpow_intCast]
  have h₀ (x : E4) : 0 ≤ w x := by
    unfold w
    positivity
  exact (weighted_square_average hj hi hm hw h₀ id measurable_id).1

end ShellRigidity
