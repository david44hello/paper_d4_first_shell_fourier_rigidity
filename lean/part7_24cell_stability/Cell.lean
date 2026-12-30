-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Complete
public import Cell.SmallRotation
public import Cell.RotatedExcess
public import Cell.CubeError
public import Cell.CountRate
public import Cell.KernelUpper
public import Cell.ExtraRadius
public import Cell.Example

@[expose] public section
noncomputable section
namespace Cell
open MeasureTheory Metric Filter Set FourierTransform
open scoped ENNReal Topology RealInnerProductSpace Classical

/-- A first-plane rotation of angle θ, for 0 < θ ≤ 1/4 and D ≥ √2,
gives a positive excess of order at most θ² and physical error at least θ². -/
theorem rotated_sharpness {D θ : ℝ} (hD : Real.sqrt 2 ≤ D) (hθ : 0 < θ) (hsmall : θ ≤ 1/4) :
    let γ := (comb L).map (planeRotationCoords θ)
    let ν := (comb dual).map (planeRotationCoords θ)
    Pair γ ν ∧ 0 < E ν ∧ E ν ≤ 3072 * θ^2 ∧ θ^2 ≤ dev D L γ := by
  have he : planeRotationCoords θ = ⇑(planeRotation θ) := rfl
  dsimp only
  rw [he]
  have hdev := planeRotation_dev_ge_sq hθ hsmall hD
  have hu : E ((comb dual).map (planeRotation θ)) ≤ 3072 * θ^2 := by
    apply rotated_excess_le
    intro x
    refine (planeRotation_le_angle θ x).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [abs_of_pos hθ]
    linarith
  exact ⟨lattice_pair.oriented (planeRotation θ), rotated_pos (D := D) (O := planeRotation θ) ((sq_pos_of_pos hθ).trans_le hdev),
    hu, hdev⟩

end Cell
