-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import FirstShell.Defs
public import ShellRigidity.Claims

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

private def scaleSample (a : ℝ) (ω : Sample) : Sample :=
  (ω.1, a • ω.2)

private lemma measurable_scaleSample (a : ℝ) : Measurable (scaleSample a) := by
  have hc : Continuous (fun f : C(E4, ℝ) => a • f) :=
    continuous_id.const_smul a
  unfold scaleSample
  exact measurable_fst.prodMk (hc.measurable.comp measurable_snd)

private lemma scale_measurable_translate (t : E4) :
    Measurable (CountingMeasure.translate t) := by
  apply Continuous.measurable
  rw [continuous_induced_rng, continuous_pi_iff]
  rintro ⟨f, hf, hcs⟩
  let g : {g : E4 → ℝ // Continuous g ∧ HasCompactSupport g} :=
    ⟨fun x => f (x + t), hf.comp (continuous_id.add continuous_const),
      hcs.comp_homeomorph (Homeomorph.addRight t)⟩
  have heq : (fun X : CountingMeasure =>
      CountingMeasure.testEval f (CountingMeasure.translate t X)) =
      CountingMeasure.testEval g.1 := by
    funext X
    change (∑' y : E4, (X.mult (y - t) : ℝ) * f y) =
      ∑' x : E4, (X.mult x : ℝ) * f (x + t)
    simpa [Function.comp_def] using
      ((Equiv.addRight t).tsum_eq
        (fun y : E4 => (X.mult (y - t) : ℝ) * f y)).symm
  have hc : Continuous (fun X : CountingMeasure =>
      fun u : {u : E4 → ℝ // Continuous u ∧ HasCompactSupport u} =>
        CountingMeasure.testEval u.1 X) :=
    continuous_induced_dom
  change Continuous (fun X : CountingMeasure =>
    CountingMeasure.testEval f (CountingMeasure.translate t X))
  rw [heq]
  exact (continuous_apply g).comp hc

private lemma scale_measurable_shift (t : E4) : Measurable (shift t) := by
  let F : C(C(E4, ℝ) × E4, ℝ) :=
    ⟨fun p => p.1 (p.2 - t), by fun_prop⟩
  change Measurable (fun ω : Sample =>
    (CountingMeasure.translate t ω.1, F.curry ω.2))
  exact ((scale_measurable_translate t).comp measurable_fst).prodMk
    (F.curry.continuous.measurable.comp measurable_snd)

private lemma scaleSample_embedding (a : ℝ) (ha : a ≠ 0) :
    MeasurableEmbedding (scaleSample a) := by
  let e : Sample ≃ᵐ Sample :=
    { toFun := scaleSample a
      invFun := scaleSample a⁻¹
      left_inv := by
        intro ω
        simp [scaleSample, smul_smul, ha]
      right_inv := by
        intro ω
        simp [scaleSample, smul_smul, ha]
      measurable_toFun := measurable_scaleSample a
      measurable_invFun := measurable_scaleSample a⁻¹ }
  exact e.measurableEmbedding

private lemma scaleSample_zero_ae (J : Measure Sample) :
    ∀ᵐ ω ∂(J.map (scaleSample 0)), ω.2 = (0 : C(E4, ℝ)) := by
  have hs : MeasurableSet {ω : Sample | ω.2 = (0 : C(E4, ℝ))} :=
    (measurableSet_singleton (0 : C(E4, ℝ))).preimage
      (measurable_snd : Measurable (Prod.snd : Sample → C(E4, ℝ)))
  rw [ae_map_iff (measurable_scaleSample 0).aemeasurable hs]
  exact Eventually.of_forall fun ω => zero_smul ℝ ω.2

private lemma scale_second_derivative (g : E4 → ℝ) (x v : E4) :
    iteratedFDeriv ℝ 2 g x (fun _ => v) =
      fderiv ℝ (fderiv ℝ g) x v v := by
  change iteratedFDeriv ℝ (0 + 1 + 1) g x (fun _ => v) = _
  rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_succ_apply_right,
    iteratedFDeriv_zero_apply] <;> rfl

private lemma scale_mono (a : ℝ) {f : C(E4, ℝ)} (hf : mono f) :
    mono (a • f) := by
  refine ⟨?_, ?_⟩
  · change ContDiff ℝ (⊤ : ℕ∞) (fun y => a * f y)
    exact contDiff_const.mul hf.1
  intro x
  have hDf : ContDiff ℝ 1 (fderiv ℝ f) :=
    hf.1.fderiv_right (by simp)
  have hfirst : fderiv ℝ (fun y => a • f y) =
      fun y => a • fderiv ℝ f y := by
    funext y
    exact ((hf.1.differentiable (by simp) y).hasFDerivAt.const_smul a).fderiv
  have hnext : fderiv ℝ (fun y => a • fderiv ℝ f y) x =
      a • fderiv ℝ (fderiv ℝ f) x :=
    ((hDf.differentiable one_ne_zero x).hasFDerivAt.const_smul a).fderiv
  have hsecond (v : E4) :
      iteratedFDeriv ℝ 2 (a • f : C(E4, ℝ)) x (fun _ => v) =
        a * iteratedFDeriv ℝ 2 f x (fun _ => v) := by
    rw [scale_second_derivative, scale_second_derivative]
    change fderiv ℝ (fderiv ℝ (fun y => a • f y)) x v v = _
    rw [hfirst, hnext] <;> rfl
  have hval : (a • f : C(E4, ℝ)) x = a * f x := rfl
  simp_rw [hsecond]
  rw [← Finset.mul_sum, hval, mul_left_comm (4 * Real.pi ^ 2) a,
    ← mul_add, hf.2 x, mul_zero]

private lemma scale_joint {P : Measure CountingMeasure} {J : Measure Sample}
    (hj : joint P J) (a : ℝ) : joint P (J.map (scaleSample a)) := by
  haveI : IsProbabilityMeasure J := hj.1
  have hs := measurable_scaleSample a
  refine ⟨(Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr hj.1,
    ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hs]
    exact hj.2.1
  · intro t
    have hcomm : shift t ∘ scaleSample a = scaleSample a ∘ shift t := by
      funext ω
      exact Prod.ext rfl (ContinuousMap.ext fun _ => rfl)
    rw [Measure.map_map (scale_measurable_shift t) hs, hcomm,
      ← Measure.map_map hs (scale_measurable_shift t), hj.2.2.1 t]
  · by_cases ha : a = 0
    · subst a
      obtain ⟨ω, hω⟩ := hj.2.2.2.exists
      have hz : mono (0 : C(E4, ℝ)) := by
        simpa only [zero_smul] using scale_mono 0 hω
      filter_upwards [scaleSample_zero_ae J] with u hu
      rw [hu]
      exact hz
    · rw [ae_iff, (scaleSample_embedding a ha).map_apply]
      have hm : ∀ᵐ ω ∂J, mono (scaleSample a ω).2 :=
        hj.2.2.2.mono fun ω hω => scale_mono a hω
      exact ae_iff.mp hm

private lemma scale_site (a : ℝ) (ω : Sample) :
    site (scaleSample a ω) = a * site ω := by
  unfold site
  rw [← tsum_mul_left]
  refine tsum_congr fun p => ?_
  by_cases hp : p ∈ unitCube
  · simp only [if_pos hp]
    change 2 * (ω.1.mult p : ℝ) * (a * ω.2 p) =
      a * (2 * (ω.1.mult p : ℝ) * ω.2 p)
    ring
  · simp [hp]

-- A measurable embedding gives the change of variables for arbitrary
-- integrands, including those whose Bochner integral is defined to be zero.
private lemma scale_integral (J : Measure Sample) (a c : ℝ) (g : Sample → ℝ)
    (hc : a = 0 → c = 0)
    (hg : ∀ ω : Sample, g (scaleSample a ω) = c * g ω) :
    (∫ ω, g ω ∂(J.map (scaleSample a))) = c * ∫ ω, g ω ∂J := by
  by_cases ha : a = 0
  · subst a
    have hzero : g =ᵐ[J.map (scaleSample 0)] (fun _ => (0 : ℝ)) := by
      filter_upwards [scaleSample_zero_ae J] with ω hω
      have hfix : scaleSample 0 ω = ω :=
        Prod.ext rfl ((zero_smul ℝ ω.2).trans hω.symm)
      simpa only [hfix, hc rfl, zero_mul] using hg ω
    rw [integral_congr_ae hzero]
    simp [hc rfl]
  · have hmp : MeasurePreserving (scaleSample a) J (J.map (scaleSample a)) :=
      ⟨measurable_scaleSample a, rfl⟩
    rw [← hmp.integral_comp (scaleSample_embedding a ha) g, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall hg)

theorem scale_field {P : Measure CountingMeasure} {J : Measure Sample}
    (hj : joint P J) (a : ℝ) (B : 𝓢(E4, ℂ)) :
    ∃ K : Measure Sample, joint P K ∧
      moment K = a ^ 2 * moment J ∧
      meanSite K = a * meanSite J ∧
      correlation B K = a ^ 2 * correlation B J := by
  refine ⟨J.map (scaleSample a), scale_joint hj a, ?_, ?_, ?_⟩
  · unfold moment
    refine scale_integral J a (a ^ 2) (fun ω => ω.2 0 ^ 2)
      (fun ha => by simp [ha]) ?_
    intro ω
    change (a * ω.2 0) ^ 2 = a ^ 2 * ω.2 0 ^ 2
    exact mul_pow _ _ _
  · unfold meanSite
    exact scale_integral J a a site (fun ha => ha) (scale_site a)
  · unfold correlation
    refine scale_integral J a (a ^ 2)
      (fun ω => filtered B ω.1 0 * ω.2 0 ^ 2)
      (fun ha => by simp [ha]) ?_
    intro ω
    change filtered B ω.1 0 * (a * ω.2 0) ^ 2 =
      a ^ 2 * (filtered B ω.1 0 * ω.2 0 ^ 2)
    ring

end ShellRigidity
