-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Levels
public import ShellRigidity.WeightMass
public import ShellRigidity.RegEquicont
public import ShellRigidity.RegClosed

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

/-- The weighted mass sublevels are compact in the compact-open topology.
Take the pointwise closure in a product of compact intervals, then use
equicontinuity to obtain joint continuity of evaluation on this closure. -/
theorem level_compact (hi : InteriorKernel) : LevelsCompact := by
  intro m
  obtain ⟨C, _, hC⟩ := level_bound hi m
  let F : ↥(level m) → E4 → ℝ := fun f => (f.val : E4 → ℝ)
  let K : Set (E4 → ℝ) := closure (Set.range F)
  have hK : IsCompact K := by
    let R (x : E4) : ℝ := C * (1 + ‖x‖) ^ 6
    have hbox : IsCompact
        (Set.pi Set.univ (fun x : E4 => Set.Icc (-(R x)) (R x))) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    refine hbox.of_isClosed_subset isClosed_closure
      (closure_minimal ?_ hbox.isClosed)
    rintro _ ⟨f, rfl⟩ x _
    exact abs_le.mp (hC f.val f.property x)
  letI : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  have heq : Equicontinuous F := level_equicont hi m
  have ev (x : E4) : Continuous (fun g : E4 → ℝ => g x) :=
    continuous_apply x
  have hc : Continuous (fun p : ↥K × E4 => p.1.val p.2) := by
    rw [continuous_iff_continuousAt]
    intro p
    change Tendsto (fun q : ↥K × E4 => q.1.val q.2)
      (𝓝 p) (𝓝 (p.1.val p.2))
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    have hosc : ∀ᶠ y in 𝓝 p.2,
        ∀ i : ↥(level m), dist (F i y) (F i p.2) < ε / 2 := by
      simpa only [Filter.Eventually, Metric.mem_nhds_iff, Set.subset_def,
        Set.mem_setOf_eq, Metric.mem_ball, dist_comm] using
        (Metric.equicontinuousAt_iff.mp (heq p.2) (ε / 2) (half_pos hε))
    have hmove : ∀ᶠ q in 𝓝 p,
        ∀ i : ↥(level m), dist (F i q.2) (F i p.2) < ε / 2 :=
      (continuous_snd.tendsto p).eventually hosc
    have hcoord : Continuous (fun q : ↥K × E4 => q.1.val p.2) :=
      (ev p.2).comp (continuous_subtypeVal.comp continuous_fst)
    have hfix : ∀ᶠ q in 𝓝 p,
        dist (q.1.val p.2) (p.1.val p.2) < ε / 2 :=
      Metric.tendsto_nhds.mp (hcoord.tendsto p) (ε / 2) (half_pos hε)
    filter_upwards [hmove, hfix] with q hq hqp
    -- The non-strict oscillation bound passes to the pointwise closure.
    have hd : dist (q.1.val q.2) (q.1.val p.2) ≤ ε / 2 := by
      let S : Set (E4 → ℝ) :=
        {g | dist (g q.2) (g p.2) ≤ ε / 2}
      have hs : IsClosed S :=
        isClosed_le ((ev q.2).dist (ev p.2)) continuous_const
      have hsub : Set.range F ⊆ S := by
        rintro _ ⟨i, rfl⟩
        exact (hq i).le
      exact closure_minimal hsub hs q.1.property
    calc
      dist (q.1.val q.2) (p.1.val p.2)
          ≤ dist (q.1.val q.2) (q.1.val p.2) +
            dist (q.1.val p.2) (p.1.val p.2) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hd hqp
      _ = ε := add_halves ε
  -- Currying gives a continuous map into the compact-open function space.
  let E : C(↥K × E4, ℝ) := ⟨fun p => p.1.val p.2, hc⟩
  refine (isCompact_range E.curry.continuous).of_isClosed_subset
    (level_closed hi m) ?_
  intro f hf
  have hmem : (f : E4 → ℝ) ∈ Set.range F := ⟨⟨f, hf⟩, rfl⟩
  refine ⟨⟨(f : E4 → ℝ), subset_closure hmem⟩, ?_⟩
  apply ContinuousMap.ext
  intro x
  rfl

end ShellRigidity
