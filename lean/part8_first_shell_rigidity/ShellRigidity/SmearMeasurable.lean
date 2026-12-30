-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.ProjectionSetup
public import ShellRigidity.FilterMeasurable

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FirstShell.UnitGapBasics FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem projected_measurable (g : ℕ → Test) (B : Test) :
    Measurable (Function.uncurry (projected g B)) := by
  let H (z : CountingMeasure × E4) (y : E4) :=
    physical B (z.2 - y) * raw g z.1 y
  have hk : Measurable (physical B) :=
    (Complex.continuous_re.comp (𝓕⁻ B).continuous).measurable
  have hd : Measurable (fun z : (CountingMeasure × E4) × E4 =>
      z.1.2 - z.2) :=
    (measurable_snd.comp measurable_fst).sub measurable_snd
  have hp : Measurable (fun z : (CountingMeasure × E4) × E4 =>
      (z.1.1, z.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hH : Measurable (Function.uncurry H) :=
    (hk.comp hd).mul ((measurable_raw g).comp hp)
  have hi : StronglyMeasurable (fun z => ∫ y, H z y ∂volume) := by
    first
    | exact hH.stronglyMeasurable.integral_prod_right
    | exact hH.stronglyMeasurable.integral_prod_left
  exact hi.measurable

private lemma dense_ball_inside {α : Type} [MetricSpace α]
    {d : ℕ → α} (hd : DenseRange d)
    {s : Set α} (hs : IsOpen s) {x : α} (hx : x ∈ s) :
    ∃ i : ℕ × ℚ, x ∈ Metric.ball (d i.1) (i.2 : ℝ) ∧
      Metric.closedBall (d i.1) (i.2 : ℝ) ⊆ s := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hs x hx
  obtain ⟨q, hq, hqr⟩ := exists_rat_btwn (half_pos hr)
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ :=
    Metric.mem_closure_iff.mp (hd x) (q : ℝ) hq
  refine ⟨(n, q), Metric.mem_ball.mpr hn, ?_⟩
  intro y hy
  have hy' : dist y (d n) ≤ (q : ℝ) := Metric.mem_closedBall.mp hy
  apply hsub
  apply Metric.mem_ball.mpr
  have ht := dist_triangle y (d n) x
  rw [dist_comm (d n) x] at ht
  linarith only [ht, hn, hy', hqr]

/-- Pointwise measurability suffices for the compact-open Borel structure.
Use countably many tests that an open ball maps into a closed ball. -/
private lemma measurable_field_of_evaluations {α : Type} [MeasurableSpace α]
    {F : α → Field} (hF : ∀ x : E4, Measurable (fun a => F a x)) :
    Measurable F := by
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq E4
  obtain ⟨v, hv⟩ := TopologicalSpace.exists_dense_seq ℝ
  let U (i : ℕ × ℚ) : Set E4 := Metric.ball (u i.1) (i.2 : ℝ)
  let V (j : ℕ × ℚ) : Set ℝ := Metric.closedBall (v j.1) (j.2 : ℝ)
  have hU (i : ℕ × ℚ) : IsOpen (U i) := Metric.isOpen_ball
  have hV (j : ℕ × ℚ) : IsClosed (V j) := Metric.isClosed_closedBall
  let A (k : (ℕ × ℚ) × (ℕ × ℚ)) : Set α :=
    ⋂ n : {n : ℕ // u n ∈ U k.1},
      (fun a => F a (u n.1)) ⁻¹' V k.2
  have hA (k : (ℕ × ℚ) × (ℕ × ℚ)) : MeasurableSet (A k) :=
    MeasurableSet.iInter fun n =>
      (hV k.2).measurableSet.preimage (hF (u n.1))
  have htest (k : (ℕ × ℚ) × (ℕ × ℚ)) (a : α) (ha : a ∈ A k)
      (x : E4) (hx : x ∈ U k.1) : F a x ∈ V k.2 := by
    let s : Set E4 := (U k.1)ᶜ ∪ ((F a) ⁻¹' V k.2)
    have hs : IsClosed s :=
      (hU k.1).isClosed_compl.union ((hV k.2).preimage (F a).continuous)
    have hsub : Set.range u ⊆ s := by
      rintro _ ⟨n, rfl⟩
      by_cases hn : u n ∈ U k.1
      · exact Or.inr (Set.mem_iInter.mp ha ⟨n, hn⟩)
      · exact Or.inl hn
    rcases closure_minimal hsub hs (hu x) with hx' | hx'
    · exact (hx' hx).elim
    · exact hx'
  -- The topology induced by these tests has measurable open sets.
  let code : α → ((ℕ × ℚ) × (ℕ × ℚ) → ℝ) :=
    fun a k => (A k).indicator (fun _ => (1 : ℝ)) a
  have hcode : Measurable code := by
    apply measurable_pi_lambda
    intro k
    exact measurable_const.indicator (hA k)
  letI : TopologicalSpace α := TopologicalSpace.induced code inferInstance
  haveI : OpensMeasurableSpace α := by
    constructor
    apply MeasurableSpace.generateFrom_le
    intro s hs
    change ∃ t, IsOpen t ∧ code ⁻¹' t = s at hs
    obtain ⟨t, ht, rfl⟩ := hs
    exact ht.measurableSet.preimage hcode
  have hc : Continuous code := continuous_induced_dom
  have hAo (k : (ℕ × ℚ) × (ℕ × ℚ)) : IsOpen (A k) := by
    have he : A k = (fun a => code a k) ⁻¹' Set.Ioi (0 : ℝ) := by
      ext a
      by_cases ha : a ∈ A k <;> simp [code, Set.indicator, ha]
    rw [he]
    exact isOpen_Ioi.preimage ((continuous_apply k).comp hc)
  -- In this topology evaluation is jointly continuous.
  have hev : Continuous (fun p : α × E4 => F p.1 p.2) := by
    rw [continuous_iff_continuousAt]
    intro p
    change Tendsto (fun z : α × E4 => F z.1 z.2)
      (𝓝 p) (𝓝 (F p.1 p.2))
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have h0 : F p.1 p.2 ∈ Metric.ball (F p.1 p.2) ε :=
      Metric.mem_ball_self hε
    obtain ⟨j, hj, hjsub⟩ :=
      dense_ball_inside hv Metric.isOpen_ball h0
    have hx : p.2 ∈ (F p.1) ⁻¹' Metric.ball (v j.1) (j.2 : ℝ) := hj
    obtain ⟨i, hi, hisub⟩ := dense_ball_inside hu
      (Metric.isOpen_ball.preimage (F p.1).continuous) hx
    have ha : p.1 ∈ A (i, j) := by
      apply Set.mem_iInter.mpr
      intro n
      have hn : u n.1 ∈ Metric.closedBall (u i.1) (i.2 : ℝ) :=
        Metric.ball_subset_closedBall n.2
      have hn' : F p.1 (u n.1) ∈ Metric.ball (v j.1) (j.2 : ℝ) :=
        hisub hn
      exact Metric.ball_subset_closedBall hn'
    have hp : p ∈ A (i, j) ×ˢ U i := ⟨ha, hi⟩
    filter_upwards [((hAo (i, j)).prod (hU i)).mem_nhds hp] with z hz
    exact Metric.mem_ball.mp
      (hjsub (htest (i, j) z.1 hz.1 z.2 hz.2))
  let G : C(α × E4, ℝ) := ⟨fun p => F p.1 p.2, hev⟩
  have he : F = (fun a => G.curry a) := by
    funext a
    exact ContinuousMap.ext fun _ => rfl
  rw [he]
  exact G.curry.continuous.measurable

set_option maxHeartbeats 800000 in
theorem coupled_aemeasurable {P : Measure CountingMeasure} {g : ℕ → Test}
    {B : Test} (hc : ∀ᵐ X ∂P, Continuous (projected g B X)) :
    AEMeasurable (coupled g B) P := by
  obtain ⟨N, hsub, hN, hN0⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hc)
  have hgood : ∀ᵐ X ∂P, X ∈ Nᶜ := by
    rw [ae_iff]
    exact measure_mono_null (fun _ hn => not_not.mp hn) hN0
  let F : CountingMeasure → Field := Nᶜ.indicator (smoothing g B)
  have hF : Measurable F := by
    apply measurable_field_of_evaluations
    intro p
    have hp : Measurable (fun X : CountingMeasure => (X, p)) :=
      measurable_id.prodMk measurable_const
    have hm : Measurable (fun X => projected g B X p) :=
      by simpa only [Function.comp_def, Function.uncurry_apply_pair] using (projected_measurable g B).comp hp
    have he : (fun X => F X p) =
        Nᶜ.indicator (fun X => projected g B X p) := by
      funext X
      by_cases hX : X ∈ Nᶜ
      · have hcont : Continuous (projected g B X) := by
          by_contra hn
          exact hX (hsub hn)
        simp only [F, Set.indicator_of_mem hX, smoothing, dif_pos hcont] <;> rfl
      · simp only [F, Set.indicator_of_notMem hX] <;> rfl
    rw [he]
    exact hm.indicator hN.compl
  refine ⟨fun X => (X, F X), measurable_id.prodMk hF, ?_⟩
  filter_upwards [hgood] with X hX
  change (X, smoothing g B X) = (X, F X)
  unfold F
  rw [Set.indicator_of_mem hX]

end ShellRigidity
