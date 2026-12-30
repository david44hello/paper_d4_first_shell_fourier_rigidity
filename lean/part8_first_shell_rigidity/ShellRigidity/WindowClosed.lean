-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Levels
public import ShellRigidity.WeightMass
public import ShellRigidity.RegClosed
public import ShellRigidity.LossContinuous

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

private lemma window_site_near {X : CountingMeasure} {p : E4}
    (hp : X.mult p ≠ 0) {V : Set E4} (hV : V ∈ 𝓝 p) :
    ∀ᶠ Y in 𝓝 X, ∃ q ∈ V, Y.mult q ≠ 0 := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hV
  let b : ContDiffBump p := ⟨ε / 4, ε / 2, by linarith, by linarith⟩
  have hb (x : E4) (hx : b x ≠ 0) : dist x p < ε := by
    have hmem := subset_tsupport b hx
    rw [b.tsupport_eq, Metric.mem_closedBall] at hmem
    exact lt_of_le_of_lt hmem (half_lt_self hε)
  have hc : Continuous (CountingMeasure.testEval b) := by
    have h : Continuous (fun Y : CountingMeasure =>
        fun g : {g : E4 → ℝ // Continuous g ∧ HasCompactSupport g} =>
          CountingMeasure.testEval g.1 Y) :=
      continuous_induced_dom
    exact (continuous_apply ⟨b, b.continuous, b.hasCompactSupport⟩).comp h
  have hpos : 0 < CountingMeasure.testEval b X := by
    unfold CountingMeasure.testEval
    rw [tsum_eq_sum (s := X.window (‖p‖ + ε))]
    · refine Finset.sum_pos'
        (fun x _ => mul_nonneg (Nat.cast_nonneg _) (b.nonneg' x)) ?_
      refine ⟨p, (X.finite_support (‖p‖ + ε)).mem_toFinset.mpr
        ⟨lt_add_of_pos_right _ hε, hp⟩, ?_⟩
      rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le),
        mul_one]
      exact_mod_cast Nat.pos_of_ne_zero hp
    · intro x hx
      by_cases hm : X.mult x = 0
      · simp [hm]
      suffices hz : b x = 0 by rw [hz, mul_zero]
      by_contra hne
      apply hx
      refine (X.finite_support (‖p‖ + ε)).mem_toFinset.mpr ⟨?_, hm⟩
      have hd := hb x hne
      rw [dist_eq_norm] at hd
      have htri := norm_add_le (x - p) p
      rw [sub_add_cancel] at htri
      linarith
  have hev : ∀ᶠ Y in 𝓝 X, 0 < CountingMeasure.testEval b Y :=
    (hc.tendsto X).eventually (Ioi_mem_nhds hpos)
  filter_upwards [hev] with Y hY
  by_contra hn
  have hzero (x : E4) : (Y.mult x : ℝ) * b x = 0 := by
    by_cases hm : Y.mult x = 0
    · simp [hm]
    have hx : b x = 0 := by
      by_contra hne
      exact hn ⟨x, hsub (Metric.mem_ball.mpr (hb x hne)), hm⟩
    rw [hx, mul_zero]
  exact hY.ne' (by simp [CountingMeasure.testEval, hzero])

theorem good_closed (hi : InteriorKernel) : GoodClosed := by
  intro B m r δ
  let F : ↥(level m) × E4 → ℝ :=
    fun z => loss B ((CountingMeasure.d4, z.1.val), z.2)
  have hF : Continuous F := by
    have hv : Continuous (fun z : ↥(level m) × E4 =>
        48 * z.1.val z.2) := by
      fun_prop
    have ha : Continuous (fun _ : ↥(level m) × E4 =>
        (24 : ℝ) ^ 2) := continuous_const
    exact ((loss_continuous hi B m).sub hv).add ha
  let W : Set (↥(level m) × E4) :=
    {z | ‖z.2‖ < (r : ℝ)} ∩ {z | δ < F z}
  have hW : IsOpen W :=
    (isOpen_lt continuous_snd.norm continuous_const).inter
      (isOpen_lt continuous_const hF)
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro ω hω
  by_cases hf : ω.2 ∈ level m
  · have hbad : ¬ ∀ p : E4, ‖p‖ < (r : ℝ) →
        ω.1.mult p ≠ 0 → loss B (ω, p) ≤ δ :=
      fun hg => hω ⟨⟨Set.mem_univ _, hf⟩, hg⟩
    push Not at hbad
    obtain ⟨p, hpr, hp, hl⟩ := hbad
    let f : ↥(level m) := ⟨ω.2, hf⟩
    have hwp : (f, p) ∈ W := ⟨hpr, hl⟩
    have hn : W ∈ 𝓝 (f, p) := hW.mem_nhds hwp
    rw [nhds_prod_eq] at hn
    obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp hn
    rw [nhds_subtype_eq_comap] at hU
    obtain ⟨A, hA, hAU⟩ := Filter.mem_comap.mp hU
    have hfield : ∀ᶠ η in 𝓝 ω, η.2 ∈ A :=
      (continuous_snd.tendsto ω).eventually
        (show ∀ᶠ g in 𝓝 ω.2, g ∈ A from hA)
    have hsites : ∀ᶠ η in 𝓝 ω, ∃ q ∈ V, η.1.mult q ≠ 0 :=
      (continuous_fst.tendsto ω).eventually (window_site_near hp hV)
    filter_upwards [hfield, hsites] with η hη hsite
    intro hgood
    obtain ⟨q, hq, hm⟩ := hsite
    let g : ↥(level m) := ⟨η.2, hgood.1.2⟩
    have hg : g ∈ U := by
      apply hAU
      exact hη
    have hfail : (g, q) ∈ W := hUV ⟨hg, hq⟩
    have hlt : δ < loss B (η, q) := hfail.2
    exact hlt.not_ge (hgood.2 q hfail.1 hm)
  · have hs : IsClosed (Set.univ ×ˢ level m : Set Sample) :=
      isClosed_univ.prod (level_closed hi m)
    have hout : ω ∈ (Set.univ ×ˢ level m : Set Sample)ᶜ :=
      fun h => hf h.2
    filter_upwards [hs.isOpen_compl.mem_nhds hout] with η hη
    exact fun h => hη h.1

end ShellRigidity
