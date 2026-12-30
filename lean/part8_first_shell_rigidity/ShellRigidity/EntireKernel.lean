-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Complex.CauchyIntegral
public import FirstShell.Defs
public import ShellRigidity.Kernels
public import ShellRigidity.ChebIdentities

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

private theorem polynomial_entire (p : Polynomial ℝ) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      ∀ t : ℝ, f t = Complex.ofReal (p.eval t) := by
  let ι : ℝ →+* ℂ := algebraMap ℝ ℂ
  refine ⟨fun x => (p.map ι).eval x, (p.map ι).differentiable, ?_⟩
  intro t
  change (p.map ι).eval (ι t) = ι (p.eval t)
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]

open Polynomial in
theorem candidate_entire (e u v w z c : ℝ) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ t : ℝ, g t = (candidate e u v w z c t : ℂ) := by
  let U (j : ℕ) : Polynomial ℝ := Polynomial.Chebyshev.U ℝ (j : ℤ)
  let P : Polynomial ℝ :=
    C (1 - e) * (C 1 + C 2 * U 2 + U 4) + C e * (C 1 + U 10)
  let Q : Polynomial ℝ :=
    C u * U 1 + C v * U 3 + C w * U 5 + C z * U 9
  have hP (t : ℝ) : P.eval t = evenPart e t := by
    simp only [P, U, eval_add, eval_mul, eval_C, evenPart, cheb]
  have hQ (t : ℝ) : Q.eval t = oddPart u v w z t := by
    simp only [Q, U, eval_add, eval_mul, eval_C, oddPart, cheb]
  obtain ⟨f, hf, hfReal⟩ := polynomial_entire P
  obtain ⟨g, hg, hgReal⟩ := polynomial_entire Q
  refine ⟨fun x => f x + g x * Complex.exp ((c : ℂ) * (x ^ 2 - 1)), ?_, ?_⟩
  · fun_prop
  · intro t
    dsimp only
    rw [hfReal, hgReal, hP, hQ, candidate]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_exp,
      Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one]

theorem candidate_one {e u v w z c : ℝ} (h : valid e u v w z) :
    candidate e u v w z c 1 = 24 := by
  have he : evenPart e 1 = 12 := by
    rw [even_id, qPoly]
    ring
  have ho : oddPart u v w z 1 = 12 := by
    rw [odd_one]
    exact h.2.2.2.2.2.2
  rw [candidate, he, ho, one_pow, sub_self, mul_zero, Real.exp_zero, mul_one]
  norm_num

private theorem admissible_contDiff {h : ℝ → ℝ} (ha : admissible h) :
    ContDiff ℝ (⊤ : ℕ∞) h := by
  obtain ⟨g, hg, hgReal⟩ := ha.1
  have hgC : ContDiff ℂ (⊤ : ℕ∞) g := by
    apply hg.contDiff
  have hgR : ContDiff ℝ (⊤ : ℕ∞) g := by
    first
    | exact hgC.restrictScalars ℝ
    | exact hgC.restrict_scalars ℝ
  have heq : h = fun t : ℝ => (g t).re := by
    funext t
    rw [hgReal, Complex.ofReal_re]
  rw [heq]
  exact Complex.reCLM.contDiff.comp (hgR.comp Complex.ofRealCLM.contDiff)

private theorem radial_cutoff :
    ∃ χ : E4 → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      (∀ ξ ζ : E4, ‖ξ‖ = ‖ζ‖ → χ ξ = χ ζ) ∧
      ∀ ξ : E4, ‖ξ‖ ≤ 3 → χ ξ = 1 := by
  let b : ContDiffBump (0 : E4) := ⟨3, 4, by norm_num, by norm_num⟩
  let a : E4 := EuclideanSpace.single (0 : Fin 4) (1 : ℝ)
  have ha : ‖a‖ = 1 := by simp [a]
  -- This smooth function of the squared norm takes 3 and 4 to themselves.
  let r : E4 → ℝ := fun ξ => (‖ξ‖ ^ 2 + 12) / 7
  let F : E4 → E4 := fun ξ => r ξ • a
  have hr : ContDiff ℝ (⊤ : ℕ∞) r :=
    ((Function.hasTemperateGrowth_norm_sq E4).1.add contDiff_const).div_const 7
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := hr.smul contDiff_const
  have hnorm (ξ : E4) : ‖F ξ‖ = r ξ := by
    have hpos : 0 ≤ r ξ := by
      dsimp only [r]
      positivity
    dsimp only [F]
    rw [norm_smul, ha, mul_one, Real.norm_of_nonneg hpos]
  refine ⟨fun ξ => b (F ξ), b.contDiff.comp hF, ?_, ?_, ?_⟩
  · refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : E4) 4) ?_
    intro ξ hξ
    have hm : F ξ ∈ tsupport b := subset_tsupport b hξ
    rw [b.tsupport_eq, Metric.mem_closedBall, dist_zero_right, hnorm] at hm
    change (‖ξ‖ ^ 2 + 12) / 7 ≤ 4 at hm
    rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith only [hm, sq_nonneg (‖ξ‖ - 4)]
  · intro ξ ζ hξζ
    simp only [F, r, hξζ]
  · intro ξ hξ
    apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right, hnorm]
    change (‖ξ‖ ^ 2 + 12) / 7 ≤ 3
    nlinarith only [pow_le_pow_left₀ (norm_nonneg ξ) hξ 2]

theorem extension_exists {h : ℝ → ℝ} (ha : admissible h) :
    ∃ B, multiplier h B := by
  obtain ⟨χ, hχd, hχc, hχr, hχone⟩ := radial_cutoff
  let F : E4 → ℝ := fun ξ => χ ξ * h (1 - ‖ξ‖ ^ 2 / 2)
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun ξ : E4 => 1 - ‖ξ‖ ^ 2 / 2) :=
    contDiff_const.sub ((Function.hasTemperateGrowth_norm_sq E4).1.div_const 2)
  have hFd : ContDiff ℝ (⊤ : ℕ∞) F :=
    hχd.mul ((admissible_contDiff ha).comp hs)
  have hFc : HasCompactSupport F := hχc.mul_right
  have hcs := hFc.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  let B : 𝓢(E4, ℂ) :=
    hcs.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hFd)
  refine ⟨B, hcs, ?_, ?_, ?_⟩
  · intro ξ
    change (F ξ : ℂ).im = 0
    exact Complex.ofReal_im _
  · intro ξ ζ hξζ
    change (F ξ : ℂ) = (F ζ : ℂ)
    simp only [F, hχr ξ ζ hξζ, hξζ]
  · have hball : Metric.ball (0 : E4) 3 ∈ 𝓝ˢ (Metric.closedBall (0 : E4) 2) := by
      refine mem_nhdsSet_iff_forall.mpr ?_
      intro ξ hξ
      exact Metric.isOpen_ball.mem_nhds
        (Metric.closedBall_subset_ball (by norm_num : (2 : ℝ) < 3) hξ)
    filter_upwards [hball] with ξ hξ
    rw [Metric.mem_ball, dist_zero_right] at hξ
    change (F ξ : ℂ) = (h (1 - ‖ξ‖ ^ 2 / 2) : ℂ)
    dsimp only [F]
    rw [hχone ξ hξ.le, one_mul]

end ShellRigidity
