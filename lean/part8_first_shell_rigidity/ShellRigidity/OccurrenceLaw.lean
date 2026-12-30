-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Occurrence

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem enumerate_bounded {X : CountingMeasure} (ht : X.TranslationBounded) :
    (enumerate X).TranslationBounded := by
  obtain ⟨C, hC⟩ := ht
  refine ⟨C, fun t => ?_⟩
  let S := {p : E4 // X.mult p ≠ 0}
  let W : Finset S := ((enumerate X).translate t).window 1
  let B := (X.window (‖-t‖ + 1)).filter (fun p => dist p (-t) < 1)
  change W.card ≤ C
  calc
    W.card ≤ B.card := by
      refine Finset.card_le_card_of_injOn (Subtype.val : S → E4) ?_
        Subtype.val_injective.injOn
      intro p hp
      have hp' : ‖p.val + t‖ < 1 :=
        (((enumerate X).translate t).finite 1).mem_toFinset.mp hp
      have hd : dist p.val (-t) < 1 := by
        rw [dist_eq_norm, sub_neg_eq_add]
        exact hp'
      refine Finset.mem_filter.mpr
        ⟨(X.finite_support (‖-t‖ + 1)).mem_toFinset.mpr ⟨?_, p.property⟩, hd⟩
      calc
        ‖p.val‖ = dist p.val 0 := (dist_zero_right _).symm
        _ ≤ dist p.val (-t) + dist (-t) 0 := dist_triangle _ _ _
        _ < ‖-t‖ + 1 := by
          rw [dist_zero_right]
          linarith only [hd]
    _ = ∑ _p ∈ B, (1 : ℕ) := by simp
    _ ≤ ∑ p ∈ B, X.mult p := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hpW : p ∈ X.window (‖-t‖ + 1) := (Finset.mem_filter.mp hp).1
      exact Nat.one_le_iff_ne_zero.mpr
        ((X.finite_support (‖-t‖ + 1)).mem_toFinset.mp hpW).2
    _ = X.ballCount (-t) 1 := by
      simp only [B, Finset.sum_filter, CountingMeasure.ballCount]
    _ ≤ C := hC (-t)

open FourierTransform in
theorem enumerate_gap {X : CountingMeasure} (hs : X.Simple) (hx : X.UnitGap) :
    (enumerate X).UnitGap := by
  intro f hf hsub
  let S := {p : E4 // X.mult p ≠ 0}
  let g : E4 → ℂ := fun p => (X.mult p : ℂ) * (𝓕 f) p
  have hinj : Function.Injective (Subtype.val : S → E4) :=
    Subtype.val_injective
  have hoff (p : E4) (hp : p ∉ Set.range (Subtype.val : S → E4)) :
      g p = 0 := by
    have hz : X.mult p = 0 := by
      by_contra h
      exact hp ⟨⟨p, h⟩, rfl⟩
    simp [g, hz]
  have hsum : HasSum (fun p : S => g p.val) ((1 / 2 : ℂ) * f 0) :=
    (hinj.hasSum_iff hoff).mpr (hx f hf hsub)
  change HasSum (fun p : S => (𝓕 f) p.val) ((1 / 2 : ℂ) * f 0)
  refine hsum.congr_fun ?_
  intro p
  simp [g, multiplicity_one hs p.property]

end ShellRigidity
