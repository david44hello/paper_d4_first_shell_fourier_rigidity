-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Weak
public import ShellRigidity.ApproxDefs
public import ShellRigidity.TestPairing
public import ShellRigidity.ApproxTail
public import ShellRigidity.DilateKernel

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap
open scoped InnerProductSpace

set_option autoImplicit false

theorem approximate_identity {f : Field} (ht : temperate f) {g : Test}
    (hg : cutoff g) (x : E4) :
    Tendsto (fun R : ℝ => ∫ y, (f y : ℂ) * approxKernel g x R y ∂volume)
      atTop (𝓝 (f x : ℂ)) := by
  have hw : Integrable decayWeight volume := by
    have h := integrable_one_add_norm (μ := volume) (E := E4) (r := (6 : ℝ)) (by
      rw [finrank_euclideanSpace_fin]
      norm_num)
    refine h.congr (Eventually.of_forall fun y => ?_)
    dsimp only [decayWeight]
    rw [show (-(6 : ℝ)) = ((-(6 : ℤ) : ℤ) : ℝ) by norm_num,
      Real.rpow_intCast]
  let W : E4 → ℝ := fun y => (|f y| + |f x|) * decayWeight y
  have hW : Integrable W volume := by
    refine ((weighted_l1 ht).add (hw.const_mul |f x|)).congr
      (Eventually.of_forall fun y => ?_)
    change |f y| * decayWeight y + |f x| * decayWeight y =
      (|f y| + |f x|) * decayWeight y
    rw [add_mul]
  let M : ℝ := ∫ y, ‖(𝓕 g) y‖ ∂volume
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  have hc : Continuous (fun y : E4 => (f y : ℂ)) :=
    Complex.continuous_ofReal.comp f.continuous
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  let η := ε / (M + 1)
  have hM1 : 0 < M + 1 := by positivity
  have hη : 0 < η := div_pos hε hM1
  have hηM : η * (M + 1) = ε := div_mul_cancel₀ ε hM1.ne'
  obtain ⟨δ, hδ, hnear⟩ :=
    Metric.continuousAt_iff.mp (hc.continuousAt (x := x)) η hη
  obtain ⟨C, hC, htail⟩ := approx_tail g x hδ
  have hquot : Tendsto (fun R : ℝ => C / R ^ 2) atTop (𝓝 0) := by
    have hi : Tendsto (fun R : ℝ => 1 / R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa [div_eq_mul_inv, inv_pow] using (hi.pow 2).const_mul C
  have hlim : Tendsto (fun R : ℝ => C / R ^ 2 * (∫ y, W y ∂volume))
      atTop (𝓝 0) := by
    simpa only [zero_mul] using hquot.mul_const (∫ y, W y ∂volume)
  have hsmall : ∀ᶠ R : ℝ in atTop,
      C / R ^ 2 * (∫ y, W y ∂volume) < η :=
    hlim.eventually (gt_mem_nhds hη)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hsmall] with R hR hsmallR
  let K : E4 → ℂ := approxKernel g x R
  have hK : Integrable K volume := approx_integrable g x hR
  obtain ⟨hmass, hnorm⟩ := approx_mass hg x hR
  change (∫ y, K y ∂volume) = 1 at hmass
  change (∫ y, ‖K y‖ ∂volume) = M at hnorm
  let D : E4 → ℂ := fun y => ((f y : ℂ) - (f x : ℂ)) * K y
  have hbound (y : E4) :
      ‖D y‖ ≤ η * ‖K y‖ + C / R ^ 2 * W y := by
    dsimp only [D]
    rw [norm_mul]
    rcases lt_or_ge ‖y - x‖ δ with hy | hy
    · have hy' : dist y x < δ := by rwa [dist_eq_norm]
      have hclose : ‖(f y : ℂ) - (f x : ℂ)‖ < η := by
        simpa only [dist_eq_norm] using hnear hy'
      refine (mul_le_mul_of_nonneg_right hclose.le (norm_nonneg (K y))).trans
        (le_add_of_nonneg_right ?_)
      dsimp only [W, decayWeight]
      positivity
    · have hdiff : ‖(f y : ℂ) - (f x : ℂ)‖ ≤ |f y| + |f x| := by
        simpa only [Complex.norm_real, Real.norm_eq_abs] using
          norm_sub_le (f y : ℂ) (f x : ℂ)
      calc
        _ ≤ (|f y| + |f x|) * (C / R ^ 2 * decayWeight y) :=
          mul_le_mul hdiff (htail R hR y hy) (norm_nonneg _) (by positivity)
        _ = C / R ^ 2 * W y := mul_left_comm _ _ _
        _ ≤ η * ‖K y‖ + C / R ^ 2 * W y :=
          le_add_of_nonneg_left (mul_nonneg hη.le (norm_nonneg _))
  have hmajor :
      Integrable (fun y => η * ‖K y‖ + C / R ^ 2 * W y) volume :=
    (hK.norm.const_mul η).add (hW.const_mul (C / R ^ 2))
  have hdiff : Continuous (fun y : E4 => (f y : ℂ) - (f x : ℂ)) :=
    hc.sub continuous_const
  have hD : Integrable D volume :=
    hmajor.mono' (hdiff.aestronglyMeasurable.mul hK.aestronglyMeasurable)
      (Eventually.of_forall hbound)
  have heq :
      (∫ y, (f y : ℂ) * K y ∂volume) - (f x : ℂ) =
        ∫ y, D y ∂volume := by
    have hsplit : (fun y => (f y : ℂ) * K y) =
        (fun y => D y + (f x : ℂ) * K y) := by
      funext y
      dsimp only [D]
      rw [sub_mul, sub_add_cancel]
    rw [hsplit, integral_add hD (hK.const_mul (f x : ℂ)),
      integral_const_mul, hmass, mul_one, add_sub_cancel_right]
  change dist (∫ y, (f y : ℂ) * K y ∂volume) (f x : ℂ) < ε
  rw [dist_eq_norm, heq]
  calc
    ‖∫ y, D y ∂volume‖ ≤
        ∫ y, (η * ‖K y‖ + C / R ^ 2 * W y) ∂volume :=
      norm_integral_le_of_norm_le hmajor (Eventually.of_forall hbound)
    _ = η * M + C / R ^ 2 * (∫ y, W y ∂volume) := by
      rw [integral_add (hK.norm.const_mul η) (hW.const_mul (C / R ^ 2)),
        integral_const_mul, integral_const_mul, hnorm]
    _ < η * M + η := add_lt_add_of_le_of_lt le_rfl hsmallR
    _ = ε := by
      rw [mul_add, mul_one] at hηM
      exact hηM

end ShellRigidity

end

end
