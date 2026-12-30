-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Filters
public import ShellRigidity.Isometry
public import ShellRigidity.ProbeConstant
public import ShellRigidity.Normalize
public import ShellRigidity.FilterOps
public import ShellRigidity.FilterDistance
public import ShellRigidity.ProjectionMoment
public import ShellRigidity.Waves

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FirstShell.UnitGapBasics FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap
open scoped InnerProductSpace

set_option autoImplicit false

theorem big_probe {K : Set E4} (hk : IsCompact K) :
    ∃ B : 𝓢(E4, ℂ), probe B ∧ (∀ ξ ∈ K, B ξ = 1) ∧
      ∀ᶠ u in 𝓝ˢ (Metric.sphere (0 : E4) 1), B u = 1 := by
  obtain ⟨R, hR⟩ := hk.isBounded.subset_closedBall (0 : E4)
  let b : ContDiffBump (0 : E4) :=
    ⟨max R 2, max R 2 + 1,
      lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_right R 2),
      lt_add_of_pos_right _ one_pos⟩
  have hc := b.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  let B : 𝓢(E4, ℂ) :=
    hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff)
  have hone {ξ : E4} (hξ : ξ ∈ Metric.closedBall (0 : E4) b.rIn) :
      B ξ = 1 := by
    change (b ξ : ℂ) = 1
    rw [b.one_of_mem_closedBall hξ, Complex.ofReal_one]
  refine ⟨B, ⟨hc, ?_⟩, ?_, ?_⟩
  · intro ξ
    exact ⟨congrArg Complex.ofReal (bump_even b ξ), Complex.ofReal_im (b ξ)⟩
  · intro ξ hξ
    exact hone (Metric.closedBall_subset_closedBall (le_max_left R 2) (hR hξ))
  · have hnear : Metric.ball (0 : E4) b.rIn ∈
        𝓝ˢ (Metric.sphere (0 : E4) 1) := by
      refine mem_nhdsSet_iff_forall.mpr ?_
      intro u hu
      apply Metric.isOpen_ball.mem_nhds
      rw [Metric.mem_ball, Metric.mem_sphere.mp hu]
      exact lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_right R 2)
    filter_upwards [hnear] with u hu
    exact hone (Metric.ball_subset_closedBall hu)

set_option maxHeartbeats 800000 in
theorem big_reproduce (hd : WaveDensity) {B : 𝓢(E4, ℂ)} (hb : probe B)
    (h1 : ∀ᶠ u in 𝓝ˢ (Metric.sphere (0 : E4) 1), B u = 1) :
    ∀ f : Field, mono f → temperate f → ∀ p,
      (∫ z : E4, ((𝓕⁻ B) (z-p)).re * f z ∂volume) = f p := by
  intro f hm ht p
  obtain ⟨w, C, ha⟩ := hd f hm ht
  let K : 𝓢(E4, ℂ) := 𝓕⁻ B
  have hreal (x : E4) : Complex.ofReal (K x).re = K x := by
    have hx := probe_fourier hb x
    change Complex.ofReal ((𝓕⁻ B) x).re = (𝓕⁻ B) x
    rw [hx.1]
    apply Complex.ext
    · rfl
    · exact hx.2.2.symm
  have hFourier (u : E4) (hu : ‖u‖ = 1) :
      (∫ x : E4, K x * phase u x ∂volume) = 1 := by
    have hmem : -u ∈ Metric.sphere (0 : E4) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_neg, hu]
    have hs : {v : E4 | B v = 1} ∈ 𝓝 (-u) :=
      mem_nhdsSet_iff_forall.mp h1 (-u) hmem
    have hBu : B (-u) = 1 := mem_of_mem_nhds hs
    have hF : (𝓕 (𝓕⁻ B)) (-u) =
        ∫ x : E4, Real.fourierChar (-⟪x, -u⟫_ℝ) • K x ∂volume :=
      congrFun (SchwartzMap.fourier_coe (𝓕⁻ B)) (-u)
    rw [FourierTransform.fourier_fourierInv_eq] at hF
    refine Eq.trans ?_ (hF.symm.trans hBu)
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hc : (Real.fourierChar (-⟪x, -u⟫_ℝ) : ℂ) = phase u x := by
      unfold phase
      rw [inner_neg_right, neg_neg, real_inner_comm, Real.fourierChar_apply]
    change K x * phase u x = Real.fourierChar (-⟪x, -u⟫_ℝ) • K x
    rw [Circle.smul_def, smul_eq_mul, hc, mul_comm]
  have hint (u : E4) :
      Integrable (fun x : E4 => K x * phase u x) volume := by
    have hc : Continuous (fun x : E4 => phase u x) := by
      unfold phase
      fun_prop
    refine K.integrable.norm.mono' (K.continuous.mul hc).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    simp only [norm_mul, phase, Complex.norm_exp_ofReal_mul_I, mul_one, le_refl]
  have hphase (u x : E4) :
      phase u (p + x) = phase u p * phase u x := by
    unfold phase
    rw [inner_add_right, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
  have hfinite (v : Waves) :
      Integrable (fun x : E4 => K x * v.value (p + x)) volume ∧
      (∫ x : E4, K x * v.value (p + x) ∂volume) = v.value p := by
    let T (i : Fin v.n) (x : E4) : ℂ :=
      v.amplitude p i * (K x * phase (v.u i) x)
    have hexpand (x : E4) :
        K x * v.value (p + x) = ∑ i, T i x := by
      unfold Waves.value
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [T, Waves.amplitude]
      rw [hphase]
      ring
    have hsum (s : Finset (Fin v.n)) :
        Integrable (fun x : E4 => ∑ i ∈ s, T i x) volume ∧
        (∫ x : E4, (∑ i ∈ s, T i x) ∂volume) =
          ∑ i ∈ s, v.amplitude p i := by
      induction s using Finset.induction_on with
      | empty => simp [integrable_zero]
      | @insert i s hi ih =>
        have hiT : Integrable (T i) volume :=
          (hint (v.u i)).const_mul (v.amplitude p i)
        have hval : (∫ x : E4, T i x ∂volume) = v.amplitude p i := by
          dsimp only [T]
          rw [integral_const_mul, hFourier (v.u i) (v.unit i), mul_one]
        simp_rw [Finset.sum_insert hi]
        refine ⟨hiT.add ih.1, ?_⟩
        rw [integral_add hiT ih.1, hval, ih.2]
    simp_rw [hexpand]
    exact hsum Finset.univ
  let W : E4 → ℝ := fun x => (2 + ‖p‖ + ‖x‖ ^ 2) ^ 6
  have hW : Function.HasTemperateGrowth W :=
    ((Function.HasTemperateGrowth.const (2 + ‖p‖)).add
      (Function.hasTemperateGrowth_norm_sq E4)).pow 6
  have hWC : Function.HasTemperateGrowth (fun x : E4 => (W x : ℂ)) :=
    Complex.ofRealCLM.hasTemperateGrowth.comp hW
  let L : 𝓢(E4, ℂ) :=
    SchwartzMap.smulLeftCLM ℂ (fun x : E4 => (W x : ℂ)) K
  have hL (x : E4) : ‖L x‖ = W x * ‖K x‖ := by
    have hW0 : 0 ≤ W x := by
      unfold W
      positivity
    simp only [L, SchwartzMap.smulLeftCLM_apply_apply hWC, smul_eq_mul,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hW0]
  have hlim :
      Tendsto (fun n => ∫ x : E4, K x * (w n).value (p + x) ∂volume)
        atTop (𝓝 (∫ x : E4, K x * (f (p + x) : ℂ) ∂volume)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x : E4 => C * ‖L x‖) ?_ (L.integrable.norm.const_mul C) ?_ ?_
    · intro n
      exact (hfinite (w n)).1.aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun x => ?_
      have hlin : 1 + ‖p + x‖ ≤ 2 + ‖p‖ + ‖x‖ ^ 2 := by
        nlinarith only [norm_add_le p x, sq_nonneg (‖x‖ - 1 / 2)]
      have hv : ‖(w n).value (p + x)‖ ≤ C * W x :=
        (ha.2.1 n (p + x)).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hlin 6) ha.1)
      change ‖K x * (w n).value (p + x)‖ ≤ C * ‖L x‖
      rw [norm_mul, hL, ← mul_assoc, mul_comm (C * W x)]
      exact mul_le_mul_of_nonneg_left hv (norm_nonneg _)
    · refine Eventually.of_forall fun x => ?_
      exact (ha.2.2 (p + x)).const_mul (K x)
  have hlim' :
      Tendsto (fun n => (w n).value p) atTop
        (𝓝 (∫ x : E4, K x * (f (p + x) : ℂ) ∂volume)) :=
    hlim.congr' (Eventually.of_forall fun n => (hfinite (w n)).2)
  have hconv :
      (∫ x : E4, K x * (f (p + x) : ℂ) ∂volume) = (f p : ℂ) :=
    tendsto_nhds_unique hlim' (ha.2.2 p)
  let F : E4 → ℝ := fun z => (K (z - p)).re * f z
  have hshift : (∫ x : E4, F (p + x) ∂volume) = ∫ z : E4, F z ∂volume :=
    MeasureTheory.integral_add_left_eq_self F p
  change (∫ z : E4, F z ∂volume) = f p
  rw [← hshift]
  simp only [F, add_sub_cancel_left]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [Complex.ofReal_mul, hreal]
  exact hconv

end ShellRigidity

end

end
