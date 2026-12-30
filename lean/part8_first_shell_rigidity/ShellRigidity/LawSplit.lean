-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Claims
public import FirstShell.Proofs.CampbellDiffraction

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem law_split {P : Measure CountingMeasure} (hp : StationaryUnitGapLaw P)
    (hmeas : MeasurableSet {X : CountingMeasure | X.IsRigidD4})
    (hc : ¬checkerboards P) (hn : ¬nonChecker P) :
    ∃ (Q R : Measure CountingMeasure) (t : ℝ),
      0 < t ∧ t < 1 ∧ StationaryUnitGapLaw Q ∧ StationaryUnitGapLaw R ∧
      checkerboards Q ∧ nonChecker R ∧
      P = ENNReal.ofReal t • Q + ENNReal.ofReal (1 - t) • R := by
  letI : IsProbabilityMeasure P := hp.1
  let S : Set CountingMeasure := {X | X.IsRigidD4}
  have hs : MeasurableSet S := hmeas
  have hcomp (u v : E4) (X : CountingMeasure) :
      CountingMeasure.translate u (CountingMeasure.translate v X) =
        CountingMeasure.translate (u + v) X := by
    apply CountingMeasure.ext
    funext x
    change X.mult (x - u - v) = X.mult (x - (u + v))
    rw [show x - u - v = x - (u + v) by abel]
  have hzero (X : CountingMeasure) : CountingMeasure.translate 0 X = X := by
    apply CountingMeasure.ext
    funext x
    change X.mult (x - 0) = X.mult x
    rw [sub_zero]
  have hinv (u : E4) : CountingMeasure.translate u ⁻¹' S = S := by
    apply Set.ext
    intro X
    change (CountingMeasure.translate u X).IsRigidD4 ↔ X.IsRigidD4
    constructor
    · rintro ⟨O, v, hv⟩
      refine ⟨O, -u + v, ?_⟩
      simpa only [hcomp, neg_add_cancel, hzero] using
        congrArg (CountingMeasure.translate (-u)) hv
    · rintro ⟨O, v, hv⟩
      refine ⟨O, u + v, ?_⟩
      rw [hv, hcomp]
  have hinv' (u : E4) : CountingMeasure.translate u ⁻¹' Sᶜ = Sᶜ := by
    change (CountingMeasure.translate u ⁻¹' S)ᶜ = Sᶜ
    rw [hinv u]
  have hs0 : P S ≠ 0 := by
    intro h
    apply hn
    unfold nonChecker
    rw [ae_iff]
    simpa only [S, not_not] using h
  have hsc0 : P Sᶜ ≠ 0 := by
    intro h
    apply hc
    unfold checkerboards
    rw [ae_iff]
    exact h
  have restrictLaw (A : Set CountingMeasure) (hA : MeasurableSet A)
      (hA0 : P A ≠ 0)
      (hAi : ∀ u : E4, CountingMeasure.translate u ⁻¹' A = A) :
      ∃ Q : Measure CountingMeasure, StationaryUnitGapLaw Q ∧
        (∀ᵐ X ∂Q, X ∈ A) ∧ P A • Q = P.restrict A := by
    have hscaled {p : CountingMeasure → Prop}
        (h : ∀ᵐ X ∂(P.restrict A), p X) :
        ∀ᵐ X ∂((P A)⁻¹ • P.restrict A), p X := by
      rw [ae_iff, Measure.smul_apply, smul_eq_mul, ae_iff.mp h, mul_zero]
    refine ⟨(P A)⁻¹ • P.restrict A, ?_, ?_, ?_⟩
    · refine ⟨⟨?_⟩, hscaled (ae_restrict_of_ae hp.2.1), ?_⟩
      · rw [Measure.smul_apply, smul_eq_mul,
          Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
        exact ENNReal.inv_mul_cancel hA0 (measure_ne_top P A)
      · intro u
        have hu := FirstShell.CampbellDiffraction.measurable_translate u
        apply Measure.ext
        intro B hB
        have hpre : CountingMeasure.translate u ⁻¹' (B ∩ A) =
            (CountingMeasure.translate u ⁻¹' B) ∩ A := by
          rw [Set.preimage_inter, hAi u]
        rw [Measure.map_apply hu hB, Measure.smul_apply, Measure.smul_apply,
          Measure.restrict_apply (hB.preimage hu), Measure.restrict_apply hB,
          ← hpre, ← Measure.map_apply hu (hB.inter hA), hp.2.2 u]
    · exact hscaled (ae_restrict_mem hA)
    · rw [smul_smul, ENNReal.mul_inv_cancel hA0 (measure_ne_top P A), one_smul]
  obtain ⟨Q, hQ, hQc, hQeq⟩ := restrictLaw S hs hs0 hinv
  obtain ⟨R, hR, hRn, hReq⟩ := restrictLaw Sᶜ hs.compl hsc0 hinv'
  have hsplit : P.restrict S + P.restrict Sᶜ = P := by
    apply Measure.restrict_add_restrict_compl
    exact hs
  have hmass : P S + P Sᶜ = 1 := by
    simpa only [Measure.add_apply, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, measure_univ] using
      congrArg (fun M : Measure CountingMeasure => M Set.univ) hsplit
  have hsum : (P S).toReal + (P Sᶜ).toReal = 1 := by
    rw [← ENNReal.toReal_add (measure_ne_top P S) (measure_ne_top P Sᶜ),
      hmass, ENNReal.toReal_one]
  have ht : 0 < (P S).toReal :=
    ENNReal.toReal_pos hs0 (measure_ne_top P S)
  have hu : 0 < (P Sᶜ).toReal :=
    ENNReal.toReal_pos hsc0 (measure_ne_top P Sᶜ)
  have ht1 : (P S).toReal < 1 := by
    linarith only [hsum, hu]
  have hsub : 1 - (P S).toReal = (P Sᶜ).toReal := by
    linarith only [hsum]
  refine ⟨Q, R, (P S).toReal, ht, ht1, hQ, hR, hQc, hRn, ?_⟩
  rw [hsub, ENNReal.ofReal_toReal (measure_ne_top P S),
    ENNReal.ofReal_toReal (measure_ne_top P Sᶜ), hQeq, hReq]
  exact hsplit.symm

end ShellRigidity
