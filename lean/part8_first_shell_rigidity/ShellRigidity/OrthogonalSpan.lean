-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.SignSetup
public import ShellRigidity.ShortMean

@[expose] public section

noncomputable section

namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap
open scoped InnerProductSpace

set_option autoImplicit false

theorem sign_gap {X : CountingMeasure} (hx : X.UnitGap) (o : E4) {v : E4}
    (hn : v ≠ 0) (hv : ‖v‖ < 1) :
    ∀ᶠ T : ℝ in atTop, HasSum (fun p => weight X T p * signAt o p v) 0 := by
  have hphase (p : E4) : phase v (p - o) = phase v p * phase v (-o) := by
    unfold phase
    rw [sub_eq_add_neg, inner_add_right, mul_add, Complex.ofReal_add,
      add_mul, Complex.exp_add]
  filter_upwards [short_mean hx hn hv] with T hT
  have hshift : HasSum (fun p => (weight X T p : ℂ) * phase v (p - o)) 0 := by
    simpa only [hphase, mul_assoc, zero_mul] using hT.mul_right (phase v (-o))
  have hre := Complex.reCLM.hasSum hshift
  rw [map_zero] at hre
  refine hre.congr_fun fun p => ?_
  simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, signAt]

theorem site_span {X : CountingMeasure} (hx : X.UnitGap) : SiteSpan X := by
  intro v horth
  by_contra hn
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr hn
  let u : E4 := ((1 / 2 : ℝ) / ‖v‖) • v
  have hu : ‖u‖ = 1 / 2 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
      div_mul_cancel₀ _ hv.ne']
  have hun : u ≠ 0 := norm_pos_iff.mp (by rw [hu]; norm_num)
  have hul : ‖u‖ < 1 := by rw [hu]; norm_num
  obtain ⟨o, ho⟩ := has_site hx
  obtain ⟨T, hT, hgap⟩ :=
    ((eventually_ge_atTop (1 : ℝ)).and (sign_gap hx o hun hul)).exists
  have hzero : HasSum (weight X T) 0 := by
    refine hgap.congr_fun fun p => ?_
    by_cases hp : X.mult p = 0
    · simp [weight, hp]
    · have hi : ⟪u, p - o⟫_ℝ = 0 := by
        simp only [u, real_inner_smul_left, horth p o hp ho, mul_zero]
      have hphase : phase u (p - o) = 1 := by
        simp [phase, hi]
      simp [signAt, hphase]
  exact zero_ne_one (hzero.unique (weight_sum hx hT))

end ShellRigidity

end

end
