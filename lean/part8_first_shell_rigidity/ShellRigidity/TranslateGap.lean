-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.ProjectionSetup
public import ShellRigidity.Multiplication
public import ShellRigidity.D4Gap

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FirstShell.UnitGapBasics FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem translated_gap {X : CountingMeasure} (ht : X.TranslationBounded)
    (hx : X.UnitGap) (t : E4) :
    (CountingMeasure.translate t X).TranslationBounded ∧
      (CountingMeasure.translate t X).UnitGap := by
  constructor
  · obtain ⟨C, hC⟩ := ht
    refine ⟨C, fun c => le_trans ?_ (hC (c - t))⟩
    let Y := CountingMeasure.translate t X
    let S := (Y.window (‖c‖ + 1)).filter (fun x => dist x c < 1)
    let T := (X.window (‖c - t‖ + 1)).filter (fun x => dist x (c - t) < 1)
    have hsub : S.image (fun x => x - t) ⊆ T := by
      intro y hy
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hxW, hxc⟩ := Finset.mem_filter.mp hxS
      have hm : X.mult (x - t) ≠ 0 :=
        ((Y.finite_support (‖c‖ + 1)).mem_toFinset.mp hxW).2
      have hd : dist (x - t) (c - t) < 1 := by
        simpa only [dist_eq_norm, sub_sub_sub_cancel_right] using hxc
      refine Finset.mem_filter.mpr
        ⟨(X.finite_support (‖c - t‖ + 1)).mem_toFinset.mpr ⟨?_, hm⟩, hd⟩
      calc
        ‖x - t‖ = dist (x - t) 0 := (dist_zero_right _).symm
        _ ≤ dist (x - t) (c - t) + dist (c - t) 0 := dist_triangle _ _ _
        _ < ‖c - t‖ + 1 := by
          rw [dist_zero_right]
          linarith
    have hinj : Function.Injective (fun x : E4 => x - t) := by
      intro x y h
      exact sub_left_injective h
    have hle : (∑ y ∈ S.image (fun x => x - t), X.mult y) ≤
        ∑ y ∈ T, X.mult y :=
      Finset.sum_le_sum_of_subset hsub
    rw [Finset.sum_image hinj.injOn] at hle
    simp only [S, T, Finset.sum_filter] at hle
    exact hle
  · intro f hf hs
    obtain ⟨g, hg, hfg⟩ :=
      checkerboard_fourier_test (LinearIsometryEquiv.refl ℝ E4) t f hf
    have he : (g : E4 → ℂ) =
        fun ξ => (Real.fourierChar (-(inner ℝ t ξ)) : ℂ) * f ξ :=
      funext hg
    have hgc : HasCompactSupport (g : E4 → ℂ) := by
      rw [he]
      exact hf.mul_left
    have hgs : tsupport (g : E4 → ℂ) ⊆ Metric.ball (0 : E4) 1 := by
      rw [he]
      exact tsupport_mul_subset_right.trans hs
    have hg0 : g 0 = f 0 := by
      simp [hg]
    have hshift (x : E4) : (𝓕 g) x = (𝓕 f) (x + t) := hfg x
    apply ((Equiv.addRight t).hasSum_iff).mp
    change HasSum (fun x : E4 => (X.mult (x + t - t) : ℂ) * (𝓕 f) (x + t))
      ((1 / 2 : ℂ) * f 0)
    simpa only [add_sub_cancel_right, hg0, hshift] using hx g hgc hgs

end ShellRigidity
