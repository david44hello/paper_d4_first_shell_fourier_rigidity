-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.FiniteEnergy
public import ShellRigidity.TriangleCase
public import ShellRigidity.TriangleFree
public import ShellRigidity.OrthogonalSpan
public import ShellRigidity.SignCollect
public import ShellRigidity.GroupSize
public import ShellRigidity.DiscretePhases

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell MeasureTheory Filter FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

/-- The two alternatives in the finite character calculation. -/
theorem phase_estimate {H ι : Type} [AddCommGroup H] [Fintype H] [Fintype ι]
    {x : H → ℝ} {l : ι → H} (h : MeanData x) (hc : goodCount x l) :
    binaryConclusion x l := by
  by_cases p : pairFree x
  · exact triangle_free h hc p
  · exact triangle_case h hc p

theorem sign_model {X : CountingMeasure} (hx : X.UnitGap) : HasSigns X := by
  obtain ⟨o, ho⟩ := has_site hx
  have hs := site_span hx
  letI := discrete_phase hs
  obtain ⟨H, G, fH, ⟨L⟩⟩ := phase_labels ho
  letI := G
  letI := fH
  let s : Set E4 := {v | v ∈ phaseGroup X ∧ v ≠ 0 ∧ ‖v‖ < 1}
  have hfin : s.Finite := short_finite hs
  have hall : ∀ᶠ T : ℝ in atTop, ∀ v ∈ s, HasSum (fun p => weight X T p * signAt o p v) 0 :=
    (eventually_all_finite hfin).mpr fun _ hv => sign_gap hx o hv.2.1 hv.2.2
  obtain ⟨T, hT, ht⟩ := (hall.and (eventually_ge_atTop 1)).exists
  exact collect_signs hx ho ht L fun v hn hl => hT v ⟨v.2, hn, hl⟩

/-- If the sum of squared absolute phase means reaches 24, the positive subgroup supplies 24
separated vectors. The kissing theorem and the squared-norm-eight calculation put every
frequency in that same set. Sitewise equality then gives rigidity. -/
theorem rigid_energy (hk : DLMK_Kissing4) {X : CountingMeasure}
    (htb : X.TranslationBounded) (hx : X.UnitGap)
    {V : Finset E4} {c : E4 → ℂ} {f : Field} (hb : band V c f) (hs : flatSites X f) :
    24 ≤ ∑ v ∈ V, ‖c v‖ ^ 2 ∧
      ((∑ v ∈ V, ‖c v‖ ^ 2) ≤ 24 → X.IsRigidD4) :=
  energy_or_rigid hk @phase_estimate htb hx (sign_model hx) hb hs

end ShellRigidity
