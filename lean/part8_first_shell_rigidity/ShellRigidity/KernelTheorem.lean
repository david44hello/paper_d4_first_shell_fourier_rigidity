-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.EntireKernel
public import ShellRigidity.LowInterpolation
public import ShellRigidity.HighInterpolation
public import ShellRigidity.LogChoice
public import ShellRigidity.ExtraZero
public import ShellRigidity.ChebSmooth
public import ShellRigidity.ChebyshevSums
public import ShellRigidity.MatrixPositive
public import ShellRigidity.RowSums

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell MeasureTheory Filter FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

/-! # Interpolating positive-semidefinite zonal kernels -/

theorem candidate_admissible {e u v w z c : ℝ} (hv : valid e u v w z) (hc : 0 < c) :
    admissible (candidate e u v w z c) := by
  obtain ⟨hs, hgeom, heval⟩ := cheb_matrix_hasSum (kernelMatrix e u v w z c)
    (kernelEval e u v w z c) (candidate e u v w z c)
    (matrix_nonneg hv hc) (kernel_row_hasSum e u v w z c) (kernel_outer_hasSum e u v w z c)
  exact ⟨candidate_entire e u v w z c, candidate_one hv, _, matrix_signs hv hc hs,
    smooth_expansion hgeom heval⟩

theorem prescribed_vanishing {A : Set ℝ} (ha : prescribed A) : vanishing A := by
  apply reduce_prescribed _ ha
  intro a d had
  rcases had with ⟨ha, ha', hd, hd'⟩ | ⟨ha, ha', hd, hd'⟩
  · exact interpolation_zero ha hd (by linarith) (low_interpolation ha ha' hd hd')
  · exact interpolation_zero ha (by linarith) hd' (high_interpolation ha ha' hd hd')

theorem kernel_exists {A : Set ℝ} (ha : prescribed A) :
    ∃ h : ℝ → ℝ, admissible h ∧ ∀ s ∈ A, h (1 - s/2) = 0 := by
  obtain ⟨e,u,v,w,z,c,hv,hc,hzero⟩ := prescribed_vanishing ha
  exact ⟨_, candidate_admissible hv hc, hzero⟩

end ShellRigidity
