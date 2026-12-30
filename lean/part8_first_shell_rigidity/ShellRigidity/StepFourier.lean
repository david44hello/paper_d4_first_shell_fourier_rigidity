-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Weak
public import ShellRigidity.ApproxDefs
public import ShellRigidity.SlopeSmooth
public import ShellRigidity.StepDerivative

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap
open scoped InnerProductSpace

set_option autoImplicit false

theorem fourier_step (i : Fin 4) : fourierStep i := by
  intro g hg
  obtain ⟨b, hb, hbval⟩ := test_derivative hg i
  choose c hc hcval using slope_smooth hg i
  refine ⟨b, c, hb, hc, ?_⟩
  intro x y
  let L (q : Test) (hq : supportedAway q) : Test :=
    (away_lift hq x).2.toSchwartzMap (away_lift hq x).1
  have hL (q : Test) (hq : supportedAway q) (u : E4) :
      L q hq u = q u * phase (radialUnit u) x := rfl
  have hFL (q : Test) (hq : supportedAway q) :
      (𝓕 (L q hq)) y = (𝓕 (lifted q x)) y :=
    congrFun (SchwartzMap.fourier_coe (L q hq)) y
  let a (j : Fin 4) : ℂ := (2 * Real.pi * x j : ℝ) * Complex.I
  let D : Test := L b hb + ∑ j, a j • L (c j) (hc j)
  have hD (u : E4) :
      D u = fderiv ℝ (lifted g x) u (axis i) := by
    change L b hb u + (∑ j, a j • L (c j) (hc j)) u = _
    rw [lift_derivative hg i x u]
    simp only [SchwartzMap.sum_apply, SchwartzMap.smul_apply, smul_eq_mul,
      hL, hbval, hcval, a]
  have hF : (𝓕 D) y =
      ((2 * Real.pi * y i : ℝ) * Complex.I) * (𝓕 (L g hg)) y := by
    have h := SchwartzMap.fourier_lineDerivOp_eq (L g hg) (axis i)
    refine Eq.trans ?_ ((congrArg (fun q : Test => q y) h).trans ?_)
    · refine congrArg (fun q : Test => (𝓕 q : Test) y) ?_
      ext u : 1
      exact hD u
    · have ht : Function.HasTemperateGrowth
          (fun v : E4 => ⟪axis i, v⟫_ℝ) :=
        Function.hasTemperateGrowth_inner_right (axis i)
      have hcomm (v : E4) : ⟪v, axis i⟫_ℝ = ⟪axis i, v⟫_ℝ :=
        real_inner_comm _ _
      have hy : ⟪axis i, y⟫_ℝ = y i := by
        rw [← hcomm]
        simp [axis, EuclideanSpace.inner_single_right]
      simp only [hcomm, SchwartzMap.smul_apply,
        SchwartzMap.smulLeftCLM_apply_apply ht, Complex.real_smul,
        smul_eq_mul, hy]
      push_cast
      ring
  have hlin : 𝓕 D =
      𝓕 (L b hb) + ∑ j, a j • 𝓕 (L (c j) (hc j)) := by
    let T : Test →L[ℂ] Test := SchwartzMap.fourierTransformCLM ℂ
    change T (L b hb + ∑ j, a j • L (c j) (hc j)) =
      T (L b hb) + ∑ j, a j • T (L (c j) (hc j))
    simp only [map_add, map_sum, map_smul]
  rw [hlin] at hF
  change (𝓕 (L b hb)) y + (∑ j, a j • 𝓕 (L (c j) (hc j))) y = _ at hF
  simp only [SchwartzMap.sum_apply, SchwartzMap.smul_apply, smul_eq_mul,
    hFL, a] at hF
  exact hF.symm

end ShellRigidity

end

end
