-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Energy

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.UnitGapBasics FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap
open scoped InnerProductSpace

set_option autoImplicit false

theorem std_phase {v : E4} (h : 1 / 2 ≤ ‖v‖) :
    (∫ x, (stdKernel x : ℂ) * phase v x ∂volume) = 0 := by
  let f : 𝓢(E4, ℂ) := bumpConvSchwartz stdBump
  have hv : f v = 0 := by
    by_contra hne
    have hm := bumpConvSchwartz_tsupport_subset stdBump
      (subset_tsupport (f : E4 → ℂ)
        (show v ∈ Function.support (f : E4 → ℂ) from hne))
    have hr : 2 * stdBump.rOut = (1 / 4 : ℝ) := by
      norm_num [stdBump]
    rw [Metric.mem_closedBall, dist_zero_right, hr] at hm
    linarith only [h, hm]
  calc
    _ = Complex.ofReal ((bumpConv stdBump 0)⁻¹) * (𝓕⁻ (𝓕 f)) v := by
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have hphase : (Real.fourierChar (inner ℝ x v) : ℂ) = phase v x := by
        unfold phase
        rw [real_inner_comm, Real.fourierChar_apply]
      simp only [stdKernel, Complex.ofReal_mul, Circle.smul_def, smul_eq_mul,
        hphase, f, fourier_bumpConvSchwartz]
      ring
    _ = 0 := by
      rw [FourierTransform.fourierInv_fourier_eq, hv, mul_zero]

theorem std_mass : (∫ x, (stdKernel x : ℂ) ∂volume) = 1 := by
  rw [integral_complex_ofReal, stdKernel_integral_one, Complex.ofReal_one]

end ShellRigidity

end

end
