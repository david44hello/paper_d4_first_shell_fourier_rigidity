-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Recovery

@[expose] public section
noncomputable section
namespace Cell
open MeasureTheory Metric Filter Set FourierTransform
open scoped ENNReal Topology RealInnerProductSpace Classical

variable {γ ν : Measure X}

theorem orientation_embedding (O : Orientation) : MeasurableEmbedding O :=
  O.toHomeomorph.measurableEmbedding

theorem fourier_orientation (O : Orientation) (f : SchwartzMap X ℂ) (z : X) :
    𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ O.toContinuousLinearEquiv f) z =
    𝓕 f (O z) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq, SchwartzMap.fourier_coe, Real.fourier_eq,
    ← O.measurePreserving.integral_comp (orientation_embedding O)
      (fun x => Real.fourierChar (-⟪x, O z⟫) • f x)]
  simp_rw [O.inner_map_map]
  rfl

theorem Pair.oriented (hp : Pair γ ν) (O : Orientation) :
    Pair (γ.map O) (ν.map O) := by
  have ht (μ : Measure X) (hb : TB μ) : TB (μ.map O) := by
    obtain ⟨M, hM, h⟩ := hb
    refine ⟨M, hM, fun a => ?_⟩
    rw [Measure.map_apply O.continuous.measurable measurableSet_closedBall, O.preimage_closedBall]
    exact h _
  have hz (μ : Measure X) (h : Measure.dirac 0 ≤ μ) : Measure.dirac 0 ≤ μ.map O := by
    simpa using Measure.map_mono h O.continuous.measurable
  refine ⟨ht _ hp.tbγ, ht _ hp.tbν, ?_, hz _ hp.originγ, hz _ hp.originν⟩
  intro f
  rw [(orientation_embedding O).integral_map, (orientation_embedding O).integral_map]
  simp_rw [← fourier_orientation O f]
  exact hp.fourier _

theorem map_without_atom (hν : Measure.dirac 0 ≤ ν) (O : Orientation) :
    ν.map O - Measure.dirac 0 = (ν - Measure.dirac 0).map O := by
  have he := congrArg (Measure.map O) (Measure.sub_add_cancel_of_le hν)
  rw [Measure.map_add _ _ O.continuous.measurable, Measure.map_dirac, map_zero] at he
  rw [← he, Measure.add_sub_cancel]

theorem rotatePairs : RotatePairs := by
  intro γ ν hp O
  refine ⟨hp.oriented O.symm, ?_⟩
  rw [E, map_without_atom hp.originν, (orientation_embedding O.symm).integral_map]
  rfl

end Cell
