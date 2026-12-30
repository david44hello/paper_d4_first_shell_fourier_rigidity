-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Projection
public import ShellRigidity.SelectionAELimit

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem projection_unique {P : Measure CountingMeasure} {η : Measure E4} {S : Set E4}
    (hp : StationaryUnitGapLaw P) (hη : IsDiffraction P η) (hs : selection S) :
    ∃! J, projection P η S J := by
  obtain ⟨g, K, hK, hg, hi, hfast⟩ := projection_approximants hp hη hs
  have hf : fast η S K g := ⟨hK, hg, hi, hfast⟩
  obtain ⟨B, hb, hB, _⟩ := big_probe hK
  have hl := raw_ms hp hη hf
  have hw := raw_weight hp (raw_square hp hη hf hl)
  have hcont : ∀ᵐ X ∂P, Continuous (projected g B X) :=
    hw.mono fun X hX => (projected_smooth hX B).continuous
  have hraw : ∀ᵐ X ∂P, projected g B X 0 = raw g X 0 := by
    filter_upwards [projected_raw hp hη hf (B := B) ⟨hb,hB⟩, hcont] with X hx hX
    rw [smoothing, dif_pos hX] at hx
    exact hx
  have hc := coupled_aemeasurable (P := P) (g := g) (B := B) hcont
  let c : CountingMeasure → Sample := hc.mk (coupled g B)
  have hcm : Measurable c := hc.measurable_mk
  have he : coupled g B =ᵐ[P] c := hc.ae_eq_mk
  have hmap (J : Measure Sample) (hj : projection P η S J) :
      J = P.map (coupled g B) := by
    have hpull {q : CountingMeasure → Prop} (hq : ∀ᵐ X ∂P, q X) :
        ∀ᵐ ω ∂J, q ω.1 := by
      rw [← hj.1.2.1] at hq
      exact ae_of_ae_map measurable_fst.aemeasurable hq
    have hzero : ∀ᵐ ω ∂J, ω.2 0 = projected g B ω.1 0 := by
      filter_upwards [selection_ae hp hη hf hj, hpull hraw] with ω hω hX
      exact hω.trans hX.symm
    -- Stationarity gives the same identification at each fixed point.
    have hpoint (p : E4) : ∀ᵐ ω ∂J, ω.2 p = projected g B ω.1 p := by
      have ht : ∀ᵐ ω ∂(J.map (shift (-p))), ω.2 0 = projected g B ω.1 0 := by
        rw [hj.1.2.2.1 (-p)]
        exact hzero
      filter_upwards [ae_of_ae_map (measurable_shift (-p)).aemeasurable ht] with ω hω
      change ω.2 (0 - (-p)) =
        projected g B (CountingMeasure.translate (-p) ω.1) 0 at hω
      simpa only [projected_shift, zero_sub, neg_neg] using hω
    -- A countable dense set determines both continuous functions.
    obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq E4
    have hgood : ∀ᵐ X ∂P, Continuous (projected g B X) ∧ coupled g B X = c X := by
      filter_upwards [hcont, he] with X hX heX
      exact ⟨hX, heX⟩
    have hid : (id : Sample → Sample) =ᵐ[J] c ∘ Prod.fst := by
      filter_upwards [ae_all_iff.mpr (fun n => hpoint (d n)), hpull hgood]
        with ω hω hX
      change ω = c ω.1
      rw [← hX.2]
      refine Prod.ext rfl ?_
      change ω.2 = smoothing g B ω.1
      rw [smoothing, dif_pos hX.1]
      have hfun : (ω.2 : E4 → ℝ) = projected g B ω.1 := by
        apply Continuous.ext_on hd ω.2.continuous hX.1
        rintro _ ⟨n, rfl⟩
        exact hω n
      exact ContinuousMap.ext (congrFun hfun)
    calc
      J = J.map id := by simp
      _ = J.map (c ∘ Prod.fst) := Measure.map_congr hid
      _ = (J.map Prod.fst).map c := by rw [Measure.map_map hcm measurable_fst]
      _ = P.map c := by rw [hj.1.2.1]
      _ = P.map (coupled g B) := (Measure.map_congr he).symm
  obtain ⟨J, hj⟩ := projection_exists P η S hp hη hs
  exact ⟨J, hj, fun J' hj' => (hmap J' hj').trans (hmap J hj).symm⟩

end ShellRigidity
