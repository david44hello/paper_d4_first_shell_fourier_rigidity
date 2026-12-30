-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Weak
public import ShellRigidity.ApproxDefs

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap
open scoped InnerProductSpace

set_option autoImplicit false

theorem lift_derivative {g : Test} (hg : supportedAway g) (i : Fin 4) (x u : E4) :
    fderiv ℝ (lifted g x) u (axis i) =
      (fderiv ℝ g u (axis i)) * phase (radialUnit u) x +
        ∑ j, ((2 * Real.pi * x j : ℝ) * Complex.I) *
          (slopeTest g i j u * phase (radialUnit u) x) := by
  by_cases hu : u = 0
  · subst u
    have hz : (g : E4 → ℂ) =ᶠ[𝓝 (0 : E4)] (fun _ => (0 : ℂ)) := by
      filter_upwards [Metric.ball_mem_nhds (0 : E4)
        (by norm_num : (0 : ℝ) < 1 / 2)] with v hv
      rw [Metric.mem_ball, dist_zero_right] at hv
      exact hg.2 v hv.le
    have hz' : lifted g x =ᶠ[𝓝 (0 : E4)] (fun _ => (0 : ℂ)) := by
      filter_upwards [hz] with v hv
      change g v = 0 at hv
      simp only [lifted, hv, zero_mul]
    have hc : HasFDerivAt (fun _ : E4 => (0 : ℂ))
        (0 : E4 →L[ℝ] ℂ) (0 : E4) := by
      apply hasFDerivAt_const
    have hg0 : g 0 = 0 := hz.self_of_nhds
    rw [(hc.congr_of_eventuallyEq hz').fderiv,
      (hc.congr_of_eventuallyEq hz).fderiv]
    simp [slopeTest, hg0]
  have hr : DifferentiableAt ℝ radialUnit u := by
    unfold radialUnit
    have hn : ContDiffAt ℝ (⊤ : ℕ∞) (fun v : E4 => ‖v‖) u := contDiffAt_norm ℝ hu
    exact ((hn.differentiableAt (by simp)).inv (norm_ne_zero_iff.mpr hu)).smul differentiableAt_id
  have hdg : DifferentiableAt ℝ (g : E4 → ℂ) u :=
    g.smooth'.differentiable (by simp) u
  let A : E4 →L[ℝ] ℂ :=
    (((2 * Real.pi : ℝ) : ℂ) * Complex.I) •
      (Complex.ofRealCLM.comp (innerSL ℝ x))
  have hA (v : E4) :
      A v = (2 * Real.pi * ⟪v,x⟫_ℝ : ℝ) * Complex.I := by
    change (((2 * Real.pi : ℝ) : ℂ) * Complex.I) * (⟪x,v⟫_ℝ : ℂ) = _
    rw [real_inner_comm x v]
    push_cast
    ring
  have hp (v : E4) : Complex.exp (A v) = phase v x := by
    rw [hA, phase]
  have hpc : ContDiff ℝ 1 (fun v : E4 => phase v x) := by
    have h : ContDiff ℝ 1 (fun v : E4 => Complex.exp (A v)) :=
      Complex.contDiff_exp.comp A.contDiff
    simpa only [hp] using h
  have hd : DifferentiableAt ℝ (lifted g x) u :=
    hdg.mul ((hpc.differentiable one_ne_zero (radialUnit u)).comp u hr)
  let l (t : ℝ) : E4 := u + t • axis i
  have hl0 : l 0 = u := by simp [l]
  have hl : HasDerivAt l (axis i) 0 := by
    simpa only [l, id_eq, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (axis i)).const_add u
  have hline {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {f : E4 → F} (hf : DifferentiableAt ℝ f u) :
      HasDerivAt (fun t => f (l t)) (fderiv ℝ f u (axis i)) 0 := by
    have hf' : DifferentiableAt ℝ f (l 0) := by rwa [hl0]
    rw [← hl0]
    exact hf'.hasFDerivAt.comp_hasDerivAt 0 hl
  let v : E4 := fderiv ℝ radialUnit u (axis i)
  have hlin : HasDerivAt (fun t => A (radialUnit (l t))) (A v) 0 :=
    A.hasFDerivAt.comp_hasDerivAt 0 (hline hr)
  have he : HasDerivAt (fun t => phase (radialUnit (l t)) x)
      (phase (radialUnit u) x * A v) 0 := by
    simpa only [hl0, hp] using hlin.cexp
  have hprod : HasDerivAt (fun t => lifted g x (l t))
      (fderiv ℝ g u (axis i) * phase (radialUnit (l 0)) x +
        g (l 0) * (phase (radialUnit u) x * A v)) 0 :=
    (hline hdg).mul he
  have hdot : ⟪v,x⟫_ℝ = ∑ j : Fin 4, x j * radialSlope i j u := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [v, radialSlope, star_trivial, mul_comm]
  rw [(hline hd).unique hprod, hl0, hA v, hdot]
  congr 1
  simp only [slopeTest, Complex.ofReal_mul, Complex.ofReal_sum,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem test_derivative {g : Test} (hg : supportedAway g) (i : Fin 4) :
    ∃ b : Test, supportedAway b ∧ ∀ u, b u = fderiv ℝ g u (axis i) := by
  let D (u : E4) : ℂ := fderiv ℝ g u (axis i)
  have hzero (u : E4)
      (hz : (g : E4 → ℂ) =ᶠ[𝓝 u] (fun _ => (0 : ℂ))) :
      D u = 0 := by
    have hc : HasFDerivAt (fun _ : E4 => (0 : ℂ))
        (0 : E4 →L[ℝ] ℂ) u := by
      apply hasFDerivAt_const
    simp [D, (hc.congr_of_eventuallyEq hz).fderiv]
  have hK : HasCompactSupport D := by
    have hk : IsCompact (tsupport (g : E4 → ℂ)) := hg.1
    refine HasCompactSupport.of_support_subset_isCompact hk ?_
    intro u hu
    change D u ≠ 0 at hu
    by_contra hn
    apply hu
    apply hzero
    have hn' : (tsupport (g : E4 → ℂ))ᶜ ∈ 𝓝 u :=
      (isClosed_tsupport (g : E4 → ℂ)).isOpen_compl.mem_nhds hn
    filter_upwards [hn'] with v hv
    change g v = 0
    by_contra hne
    exact hv (subset_tsupport (g : E4 → ℂ) hne)
  obtain ⟨b, hb⟩ : ∃ b : Test, (b : E4 → ℂ) = D := by
    first
    | exact ⟨SchwartzMap.lineDerivOp (axis i) g, rfl⟩
    | exact ⟨lineDerivOp (axis i) g, rfl⟩
    | exact ⟨SchwartzMap.lineDerivOp ℂ (axis i) g, rfl⟩
    | have hf : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ g) :=
        g.smooth'.fderiv_right (by simp)
      have hs : ContDiff ℝ (⊤ : ℕ∞) D :=
        hf.clm_apply contDiff_const
      exact ⟨hK.toSchwartzMap hs, rfl⟩
  refine ⟨b, ⟨?_, ?_⟩, fun u => congrFun hb u⟩
  · rw [hb]
    exact hK
  · have hball : Metric.ball (0 : E4) (1 / 2) ⊆ {v : E4 | b v = 0} := by
      intro v hv
      change b v = 0
      rw [hb]
      apply hzero
      filter_upwards [Metric.isOpen_ball.mem_nhds hv] with w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      exact hg.2 w hw.le
    have hc : IsClosed {v : E4 | b v = 0} :=
      isClosed_eq b.continuous continuous_const
    have hcl : closure (Metric.ball (0 : E4) (1 / 2)) =
        Metric.closedBall (0 : E4) (1 / 2) := by
      apply closure_ball
      norm_num
    intro u hu
    have hu' : u ∈ closure (Metric.ball (0 : E4) (1 / 2)) := by
      rw [hcl, Metric.mem_closedBall, dist_zero_right]
      exact hu
    exact closure_minimal hball hc hu'

end ShellRigidity

end

end
