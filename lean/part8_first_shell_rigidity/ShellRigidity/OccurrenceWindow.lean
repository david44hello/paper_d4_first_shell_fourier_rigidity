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

theorem enumerate_window {X : CountingMeasure} (hs : X.Simple) {e r : ℝ} {x : E4}
    (hw : FirstShell.RegularWindow X e r x) :
    BallRigidity.Window (enumerate X) e r x := by
  dsimp only [BallRigidity.Window, BallRigidity.RegularAt, enumerate]
  intro i hi
  obtain ⟨_, hsep, hcount⟩ := hw i.val i.property hi
  constructor
  · intro j hji
    exact hsep j.val j.property (fun h => hji (Subtype.ext h))
  · let R := ‖i.val‖ + Real.sqrt (max 0 (2 + e)) + 1
    let S := (X.window R).filter fun q =>
      q ≠ i.val ∧ dist i.val q ^ 2 ≤ 2 + e
    have hmem {q : E4} (hq : q ∈ S) : X.mult q ≠ 0 :=
      ((X.finite_support R).mem_toFinset.mp (Finset.mem_filter.mp hq).1).2
    have hcard : 24 ≤ S.card := by
      calc
        24 ≤ ∑ q ∈ S, X.mult q := by
          unfold S
          rw [Finset.sum_filter]
          exact hcount
        _ = ∑ _q ∈ S, (1 : ℕ) := by
          refine Finset.sum_congr rfl ?_
          intro q hq
          exact multiplicity_one hs (hmem hq)
        _ = S.card := by simp
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hcard
    let f : {q : E4 // q ∈ T} ↪ {q : E4 // X.mult q ≠ 0} :=
      ⟨fun q => ⟨q.val, hmem (hTS q.property)⟩, by
        intro a b hab
        exact Subtype.ext (congrArg (fun q : {q : E4 // X.mult q ≠ 0} => q.val) hab)⟩
    refine ⟨T.attach.map f, ?_, ?_, ?_⟩
    · rw [Finset.card_map, Finset.card_attach, hTcard]
    · intro hiT
      obtain ⟨q, _, hqi⟩ := Finset.mem_map.mp hiT
      exact (Finset.mem_filter.mp (hTS q.property)).2.1 (congrArg Subtype.val hqi)
    · intro j hj
      obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hj
      exact (Finset.mem_filter.mp (hTS q.property)).2.2

end ShellRigidity
