-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.CheckerTests
public import ShellRigidity.LawSplit
public import ShellRigidity.DiffractionSplit
public import ShellRigidity.Quantitative

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem sharp_of_strict
    (hmeas : MeasurableSet {X : CountingMeasure | X.IsRigidD4})
    (hc : CheckerMass) (hs : StrictBound) : SharpBound := by
  intro P η A hp hη ha hrad
  by_cases hcheck : checkerboards P
  · have heq := hc P η hp hη hcheck
    exact ⟨heq.le, ⟨fun _ => hcheck, fun _ => heq⟩⟩
  have hlt : shellMass η < 24 := by
    by_cases hn : nonChecker P
    · exact hs P η A ⟨hp, hn, hη⟩ ha hrad
    obtain ⟨Q, R, t, ht, ht1, hq, hr, hqc, hrn, he⟩ :=
      law_split hp hmeas hcheck hn
    obtain ⟨μ, ν, hμ, hν, heη⟩ :=
      diffraction_split ht ht1 hp hq hr he hη
    have hu : 0 < 1 - t := sub_pos.mpr ht1
    have hnull (s : Set E4) (hz : η s = 0) : ν s = 0 := by
      rw [heη, Measure.add_apply] at hz
      have hz' : (ENNReal.ofReal (1 - t) • ν) s = 0 := by
        refine le_antisymm ?_ bot_le
        rw [← hz]
        exact le_add_of_nonneg_left bot_le
      rw [Measure.smul_apply, smul_eq_mul] at hz'
      exact (mul_eq_zero.mp hz').resolve_left (ENNReal.ofReal_pos.mpr hu).ne'
    have hνrad : restrictedRadii ν A := by
      unfold restrictedRadii at hrad ⊢
      rw [ae_iff] at hrad ⊢
      exact hnull _ hrad
    have hμmass := hc Q μ hq hμ hqc
    have hνmass := hs R ν A ⟨hr, hrn, hν⟩ ha hνrad
    letI : IsFiniteMeasureOnCompacts μ := local_finiteness Q μ hq hμ
    letI : IsFiniteMeasureOnCompacts ν := local_finiteness R ν hr hν
    let S := Metric.sphere (0 : E4) 1
    have hS : IsCompact S := isCompact_sphere (0 : E4) 1
    have hμS : μ S < ⊤ := hS.measure_lt_top
    have hνS : ν S < ⊤ := hS.measure_lt_top
    have hmass : shellMass η = t * shellMass μ + (1 - t) * shellMass ν := by
      change (η S).toReal = t * (μ S).toReal + (1 - t) * (ν S).toReal
      rw [heη, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
        smul_eq_mul, smul_eq_mul,
        ENNReal.toReal_add
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμS).ne
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hνS).ne,
        ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal ht.le, ENNReal.toReal_ofReal hu.le]
    rw [hmass, hμmass]
    calc
      t * 24 + (1 - t) * shellMass ν < t * 24 + (1 - t) * 24 :=
        add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left hνmass hu)
      _ = 24 := by ring
  exact ⟨hlt.le, iff_of_false hlt.ne hcheck⟩

end ShellRigidity
