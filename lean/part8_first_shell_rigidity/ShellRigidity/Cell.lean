-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import D4GaussianOptimality.Proofs.AppendixQ_Kernel
public import ShellRigidity.MeasurableChecker

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell MeasureTheory
open scoped Classical

/-! # The checkerboard translated by Haar measure on a period cell -/

private abbrev Cell := UnitAddTorus (Fin 4)

private def representative (x : Cell) : E4 :=
  WithLp.toLp 2 (fun i => 2 * ((UnitAddTorus.measurableEquivPiIoc 0 x).1 i))

private theorem rep_measurable : Measurable representative := by
  have hm := measurable_subtypeVal.comp (UnitAddTorus.measurableEquivPiIoc (0 : Fin 4 → ℝ)).measurable
  have h : Measurable (fun x : Cell => fun i => 2 * ((UnitAddTorus.measurableEquivPiIoc 0 x).1 i)) :=
    Measurable.of_eval fun i => measurable_const.mul ((measurable_pi_apply i).comp hm)
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).measurable.comp h

private def shiftClass (t : E4) : Cell := fun i => ((t i / 2 : ℝ) : UnitAddCircle)

private theorem rep_period (x : Cell) (t : E4) :
    (representative x + t) - representative (shiftClass t + x) ∈ D4 := by
  let y (z : Cell) := (UnitAddTorus.measurableEquivPiIoc 0 z).1
  have hy (z : Cell) (i : Fin 4) : (y z i : UnitAddCircle) = z i :=
    AddCircle.coe_equivIoc
  have hi (i : Fin 4) : ∃ k : ℤ, (k : ℝ) =
      y x i + t i / 2 - y (shiftClass t + x) i := by
    have hz : ((y x i + t i / 2 - y (shiftClass t + x) i : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, AddCircle.coe_add, hy, hy, Pi.add_apply]
      simp only [shiftClass, add_comm, sub_self]
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff 1).mp hz
    exact ⟨k, by simpa using hk⟩
  choose k hk using hi
  refine ⟨fun i => k i + k i, fun i => ?_, ⟨∑ i, k i, Finset.sum_add_distrib⟩⟩
  change 2 * y x i + t i - 2 * y (shiftClass t + x) i = ((k i + k i : ℤ) : ℝ)
  rw [Int.cast_add, hk]
  ring

private theorem same_board {s u : E4} (h : s - u ∈ D4) :
    CountingMeasure.translate s CountingMeasure.d4 =
    CountingMeasure.translate u CountingMeasure.d4 := by
  apply CountingMeasure.ext
  funext p
  have he : p - s ∈ D4 ↔ p - u ∈ D4 := by
    constructor
    · intro hps
      have ha : p - s + (s - u) ∈ D4 := D4GaussianOptimality.d4_add_mem hps h
      simpa using ha
    · intro hpu
      have hs : p - u - (s - u) ∈ D4 := D4GaussianOptimality.d4_sub_mem hpu h
      simpa using hs
  simp only [CountingMeasure.translate, CountingMeasure.d4, he]

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem stationary_cell
    (hm : Measurable (fun t : E4 => CountingMeasure.translate t CountingMeasure.d4))
    (hg : ∀ X : CountingMeasure, X.IsRigidD4 → X.TranslationBounded ∧ X.UnitGap) :
    ∃ P, StationaryUnitGapLaw P ∧ checkerboards P := by
  let φ (x : Cell) := CountingMeasure.translate (representative x) CountingMeasure.d4
  have hmφ : Measurable φ := hm.comp rep_measurable
  have hc : checkerboards ((volume : Measure Cell).map φ) := by
    unfold checkerboards
    rw [ae_map_iff hmφ.aemeasurable checker_measurable]
    exact Filter.Eventually.of_forall fun x =>
      ⟨LinearIsometryEquiv.refl ℝ E4, representative x, rfl⟩
  refine ⟨(volume : Measure Cell).map φ,
    ⟨(Measure.isProbabilityMeasure_map_iff hmφ.aemeasurable).mpr inferInstance,
      Filter.Eventually.mono hc hg, ?_⟩, hc⟩
  · intro t
    have hs : CountingMeasure.translate t ∘ φ = φ ∘ (shiftClass t + ·) := by
      funext x
      refine Eq.trans ?_ (same_board (rep_period x t))
      apply CountingMeasure.ext
      funext p
      simp only [Function.comp_apply, φ, CountingMeasure.translate]
      rw [← sub_add_eq_sub_sub, add_comm]
    have ht := measurePreserving_add_left (volume : Measure Cell) (shiftClass t)
    rw [Measure.map_map (FirstShell.CampbellDiffraction.measurable_translate t) hmφ,
      hs, ← Measure.map_map hmφ ht.measurable, ht.map_eq]

end ShellRigidity
