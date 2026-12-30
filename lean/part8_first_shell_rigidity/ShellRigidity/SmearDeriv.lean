-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import FirstShell.Defs
public import ShellRigidity.ProjectionSetup
public import ShellRigidity.SmearControl

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FirstShell.UnitGapBasics FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

section

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {u : E4 → ℝ}

private def vectorSmear (k : E4 → V) (u : E4 → ℝ) (x : E4) : V :=
  ∫ y : E4, u y • k (x - y) ∂volume

private lemma vectorSmear_bound (hi : weightOK u) (k : 𝓢(E4, V)) (x : E4) :
    ∃ B : E4 → ℝ, Integrable B volume ∧
      ∀ z ∈ Metric.ball x 1, ∀ y : E4, ‖u y • k (z - y)‖ ≤ B y := by
  obtain ⟨C, _, hC⟩ := smear_local_bound k x
  unfold weightOK at hi
  refine ⟨fun y => C * (|u y| * decayWeight y), hi.const_mul C, ?_⟩
  intro z hz y
  change ‖u y • k (z - y)‖ ≤ C * (|u y| * decayWeight y)
  rw [norm_smul, Real.norm_eq_abs, mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hC z hz y) (abs_nonneg _)

private lemma vectorSmear_integrable (hu : Measurable u) (hi : weightOK u)
    (k : 𝓢(E4, V)) (x : E4) :
    Integrable (fun y : E4 => u y • k (x - y)) volume := by
  obtain ⟨B, hB, hb⟩ := vectorSmear_bound hi k x
  have hc : Continuous (fun y : E4 => k (x - y)) :=
    k.continuous.comp (continuous_const.sub continuous_id)
  have hm : AEStronglyMeasurable (fun y : E4 => u y • k (x - y)) volume :=
    hu.aestronglyMeasurable.smul hc.aestronglyMeasurable
  exact hB.mono' hm
    (Eventually.of_forall (hb x (Metric.mem_ball_self zero_lt_one)))

variable [CompleteSpace V]

private lemma vectorSmear_hasFDerivAt (hu : Measurable u) (hi : weightOK u)
    (k : 𝓢(E4, V)) (x : E4) :
    HasFDerivAt (vectorSmear k u)
      (vectorSmear (SchwartzMap.fderivCLM ℝ E4 V k) u x) x := by
  let dk : 𝓢(E4, E4 →L[ℝ] V) := SchwartzMap.fderivCLM ℝ E4 V k
  let F (z y : E4) : V := u y • k (z - y)
  let F' (z y : E4) : E4 →L[ℝ] V := u y • dk (z - y)
  obtain ⟨B, hB, hb⟩ := vectorSmear_bound hi dk x
  have hx : Metric.ball x 1 ∈ 𝓝 x :=
    Metric.ball_mem_nhds x zero_lt_one
  have hmeas : ∀ᶠ z in 𝓝 x, AEStronglyMeasurable (F z) volume :=
    Eventually.of_forall fun z =>
      (vectorSmear_integrable hu hi k z).aestronglyMeasurable
  have hint : Integrable (F x) volume :=
    vectorSmear_integrable hu hi k x
  have hmeas' : AEStronglyMeasurable (F' x) volume :=
    (vectorSmear_integrable hu hi dk x).aestronglyMeasurable
  have hbound : ∀ᵐ y ∂(volume : Measure E4), ∀ z ∈ Metric.ball x 1,
      ‖F' z y‖ ≤ B y :=
    Eventually.of_forall fun y z hz => hb z hz y
  have hdiff : ∀ᵐ y ∂(volume : Measure E4), ∀ z ∈ Metric.ball x 1,
      HasFDerivAt (fun t => F t y) (F' z y) z := by
    refine Eventually.of_forall fun y z _ => ?_
    have hid : HasFDerivAt (fun t : E4 => t)
        (ContinuousLinearMap.id ℝ E4) z :=
      hasFDerivAt_id z
    have hsub : HasFDerivAt (fun t : E4 => t - y)
        (ContinuousLinearMap.id ℝ E4) z := hid.sub_const y
    have hk : HasFDerivAt k (dk (z - y)) (z - y) :=
      (k.smooth'.differentiable (by simp) (z - y)).hasFDerivAt
    exact (hk.comp z hsub).const_smul (u y)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := F) (F' := F') (bound := B)
    hx hmeas hint hmeas' hbound hB hdiff

private lemma vectorSmear_contDiff_nat (hu : Measurable u) (hi : weightOK u)
    (k : 𝓢(E4, V)) (n : ℕ) :
    ContDiff ℝ n (vectorSmear k u) := by
  induction n generalizing V with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero, continuous_iff_continuousAt]
    exact fun x => (vectorSmear_hasFDerivAt hu hi k x).continuousAt
  | succ n ih =>
    have hd : Differentiable ℝ (vectorSmear k u) :=
      fun x => (vectorSmear_hasFDerivAt hu hi k x).differentiableAt
    have he : fderiv ℝ (vectorSmear k u) =
        vectorSmear (SchwartzMap.fderivCLM ℝ E4 V k) u :=
      funext fun x => (vectorSmear_hasFDerivAt hu hi k x).fderiv
    have hc : ContDiff ℝ n (fderiv ℝ (vectorSmear k u)) := by
      rw [he]
      apply ih
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv] <;> simp [hd, hc]

private lemma vectorSmear_smooth (hu : Measurable u) (hi : weightOK u)
    (k : 𝓢(E4, V)) :
    ContDiff ℝ (⊤ : ℕ∞) (vectorSmear k u) := by
  rw [contDiff_infty]
  exact fun n => vectorSmear_contDiff_nat hu hi k n

end

private lemma smear_eq_vectorSmear (k u : E4 → ℝ) :
    smear k u = vectorSmear k u := by
  funext x
  unfold smear vectorSmear
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  exact mul_comm _ _

theorem smear_smooth {u : E4 → ℝ} (hu : Measurable u) (hi : weightOK u)
    (k : 𝓢(E4, ℝ)) :
    ContDiff ℝ (⊤ : ℕ∞) (smear k u) := by
  rw [smear_eq_vectorSmear]
  exact vectorSmear_smooth hu hi k

theorem smear_derivative {u : E4 → ℝ} (hu : Measurable u) (hi : weightOK u)
    (k : 𝓢(E4, ℝ)) (e x : E4) :
    direct e (smear k u) x = smear (direct e k) u x := by
  let dk : 𝓢(E4, E4 →L[ℝ] ℝ) := SchwartzMap.fderivCLM ℝ E4 ℝ k
  let ev : (E4 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ e
  rw [smear_eq_vectorSmear k u, smear_eq_vectorSmear (direct e k) u]
  change fderiv ℝ (vectorSmear k u) x e = _
  rw [(vectorSmear_hasFDerivAt hu hi k x).fderiv]
  exact (ev.integral_comp_comm (vectorSmear_integrable hu hi dk x)).symm

end ShellRigidity

end

end
