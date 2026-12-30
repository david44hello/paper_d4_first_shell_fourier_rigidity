-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import FirstShell.Defs
public import FirstShell.Proofs.UnitGapBasics
public import FirstShell.Proofs.CampbellDiffraction
public import ShellRigidity.Levels
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-! # Vague compactness and continuity of autocorrelation

Adapted from the proof of uniform angular dispersion in the first diffraction shell paper. -/

@[expose] public section
noncomputable section

namespace FirstShell.UniformDispersion

open Real MeasureTheory Filter FourierTransform
open FirstShell.UnitGapBasics FirstShell.CampbellDiffraction
open scoped InnerProductSpace SchwartzMap Topology ENNReal Classical

private lemma integral_re_complex {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : Integrable f μ) : (∫ a, f a ∂μ).re = ∫ a, (f a).re ∂μ :=
  (Complex.reCLM.integral_comp_comm hf).symm

private lemma continuous_finset_sum' {ι α E : Type*} [TopologicalSpace α] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) (f : ι → α → E)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a => ∑ i ∈ s, f i a) := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma contDiff_finset_prod' {ι : Type*} (s : Finset ι) (f : ι → E4 → ℝ)
    (hf : ∀ i ∈ s, ContDiff ℝ (⊤ : ℕ∞) (f i)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp [contDiff_const]
  | @insert x s hx ih =>
    simp_rw [Finset.prod_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma list_sum_flatMap_real {α : Type*} (l : List α) (f : α → List ℝ) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]

/-! ### Section 1: Basic properties of `CountingMeasure` vague topology -/

private lemma continuous_testEval {f : E4 → ℝ} (hf : Continuous f) (hcs : HasCompactSupport f) :
    Continuous (CountingMeasure.testEval f) := by
  have h1 : Continuous (fun X : CountingMeasure =>
      (fun g : {g : E4 → ℝ // Continuous g ∧ HasCompactSupport g} => CountingMeasure.testEval g.1 X)) :=
    continuous_induced_dom
  exact (continuous_apply ⟨f, hf, hcs⟩).comp h1

private lemma testEval_eq_sum_window (X : CountingMeasure) {f : E4 → ℝ} {R : ℝ}
    (hsupp : ∀ x : E4, R ≤ ‖x‖ → f x = 0) :
    CountingMeasure.testEval f X = ∑ x ∈ X.window R, (X.mult x : ℝ) * f x := by
  unfold CountingMeasure.testEval
  rw [tsum_eq_sum]
  intro x hx
  by_cases hlt : ‖x‖ < R
  · have hm : X.mult x = 0 := by
      by_contra hne
      exact hx ((X.finite_support R).mem_toFinset.mpr ⟨hlt, hne⟩)
    simp [hm]
  · push Not at hlt
    simp [hsupp x hlt]

private lemma testEval_translate (t : E4) (f : E4 → ℝ) (X : CountingMeasure) :
    CountingMeasure.testEval f (X.translate t) =
      CountingMeasure.testEval (fun x => f (x + t)) X := by
  unfold CountingMeasure.testEval CountingMeasure.translate
  let e : E4 ≃ E4 := Equiv.addRight t
  rw [← e.tsum_eq (fun y => (X.mult (y - t) : ℝ) * f y)]
  congr 1; ext x; simp [e]

private lemma continuous_translate (t : E4) : Continuous (CountingMeasure.translate t) := by
  rw [continuous_induced_rng, continuous_pi_iff]
  rintro ⟨f, hf, hcs⟩
  have hft : Continuous (fun x : E4 => f (x + t)) := hf.comp (continuous_id.add continuous_const)
  have hcst : HasCompactSupport (fun x : E4 => f (x + t)) :=
    hcs.comp_homeomorph (Homeomorph.addRight t)
  simpa [Function.comp_def, testEval_translate] using continuous_testEval hft hcst

private lemma ballCount_translate (t c : E4) (r : ℝ) (X : CountingMeasure) :
    (X.translate t).ballCount c r = X.ballCount (c - t) r := by
  unfold CountingMeasure.ballCount
  have h1 : ∀ x ∈ (X.translate t).window (‖c‖ + r),
      (if dist x c < r then (X.translate t).mult x else 0) =
      (if dist (x - t) (c - t) < r then X.mult (x - t) else 0) := fun x _ => by
    simp [CountingMeasure.translate, dist_eq_norm]
  rw [Finset.sum_congr rfl h1]
  refine Finset.sum_bij_ne_zero (fun x _ _ => x - t) ?_ ?_ ?_ ?_
  · intro x hx hne
    have hlt : dist (x - t) (c - t) < r := by
      by_contra h; exact hne (by simp only [h, ↓reduceIte])
    have hm : X.mult (x - t) ≠ 0 := by
      intro h; exact hne (by simp [h])
    refine (X.finite_support (‖c - t‖ + r)).mem_toFinset.mpr ⟨?_, hm⟩
    rw [dist_eq_norm] at hlt
    calc ‖x - t‖ = ‖(x - t - (c - t)) + (c - t)‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - t - (c - t)‖ + ‖c - t‖ := norm_add_le _ _
      _ < r + ‖c - t‖ := by linarith
      _ = ‖c - t‖ + r := add_comm _ _
  · intro x₁ _ _ x₂ _ _ h; exact sub_left_injective h
  · intro y hy hne
    have hlt : dist y (c - t) < r := by
      by_contra h; exact hne (by simp only [h, ↓reduceIte])
    have hm : X.mult y ≠ 0 := by
      intro h; exact hne (by simp [h])
    refine ⟨y + t, ?_, ?_, by simp⟩
    · refine ((X.translate t).finite_support (‖c‖ + r)).mem_toFinset.mpr
        ⟨?_, by simpa [CountingMeasure.translate] using hm⟩
      have hdist : dist (y + t) c < r := by
        simpa [dist_eq_norm, sub_sub_eq_add_sub, add_sub_right_comm] using hlt
      rw [dist_eq_norm] at hdist
      calc ‖y + t‖ = ‖(y + t - c) + c‖ := by rw [sub_add_cancel]
        _ ≤ ‖y + t - c‖ + ‖c‖ := norm_add_le _ _
        _ < r + ‖c‖ := by linarith
        _ = ‖c‖ + r := add_comm _ _
    · simpa [sub_add_cancel_right] using hne
  · intro x _ _; rfl

/-- Auxiliary isolating bump at `x₀` avoiding a finite set `F` of other points. -/
private lemma exists_isolating_bump (x₀ : E4) (F : Finset E4) {rMax : ℝ} (hrMax : 0 < rMax) :
    ∃ b : ContDiffBump x₀, b.rOut ≤ rMax ∧ ∀ y ∈ F, y ≠ x₀ → b y = 0 := by
  let F' := F.erase x₀
  have hex_r : ∃ r : ℝ, 0 < r ∧ r ≤ rMax ∧ ∀ y ∈ F', r < dist y x₀ := by
    by_cases hne : F'.Nonempty
    · obtain ⟨y₀, hy₀, hmin⟩ := F'.exists_min_image (fun y => dist y x₀) hne
      have hdpos : 0 < dist y₀ x₀ := dist_pos.mpr (Finset.ne_of_mem_erase hy₀)
      refine ⟨min (dist y₀ x₀ / 2) rMax, lt_min (by linarith) hrMax, min_le_right _ _, fun y hy => ?_⟩
      have h1 : dist y₀ x₀ ≤ dist y x₀ := hmin y hy
      have h2 : min (dist y₀ x₀ / 2) rMax ≤ dist y₀ x₀ / 2 := min_le_left _ _
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨rMax, hrMax, le_rfl, fun y hy => (Finset.notMem_empty y (hne ▸ hy)).elim⟩
  obtain ⟨r, hr_pos, hr_le, hdist⟩ := hex_r
  refine ⟨⟨r / 2, r, by linarith, by linarith⟩, hr_le, fun y hy hne => ?_⟩
  have hd : r < dist y x₀ := hdist y (Finset.mem_erase.mpr ⟨hne, hy⟩)
  by_contra h0
  have hmem : y ∈ Metric.closedBall x₀ r := by
    have := subset_tsupport _ h0
    rwa [ContDiffBump.tsupport_eq] at this
  rw [Metric.mem_closedBall] at hmem
  linarith

private instance instT2SpaceCountingMeasure : T2Space CountingMeasure := by
  rw [t2Space_iff_disjoint_nhds]
  intro X Y hne
  have hex : ∃ x₀ : E4, X.mult x₀ ≠ Y.mult x₀ := by
    by_contra hall; push Not at hall
    exact hne (CountingMeasure.ext (funext hall))
  obtain ⟨x₀, hx₀⟩ := hex
  let F := X.window (‖x₀‖ + 1) ∪ Y.window (‖x₀‖ + 1)
  obtain ⟨b, hb_le, hb_zero⟩ := exists_isolating_bump x₀ F (rMax := 1 / 2) (by norm_num)
  have hsupp_ball : ∀ y : E4, ‖x₀‖ + 1 ≤ ‖y‖ → b y = 0 := fun y hy => by
    by_contra h0
    have hmem : y ∈ Metric.closedBall x₀ b.rOut := by
      have := subset_tsupport _ h0; rwa [b.tsupport_eq] at this
    rw [Metric.mem_closedBall, dist_eq_norm] at hmem
    have : ‖y‖ ≤ ‖y - x₀‖ + ‖x₀‖ := by
      have := norm_add_le (y - x₀) x₀; simpa using this
    linarith
  have hval : ∀ Z : CountingMeasure, (Z = X ∨ Z = Y) →
      CountingMeasure.testEval b Z = (Z.mult x₀ : ℝ) := fun Z hZ => by
    rw [testEval_eq_sum_window Z hsupp_ball]
    by_cases hm : Z.mult x₀ = 0
    · rw [hm, Nat.cast_zero]
      refine Finset.sum_eq_zero fun y hy => ?_
      by_cases hyx : y = x₀
      · subst hyx; simp [hm]
      · have hyF : y ∈ F := by
          rcases hZ with rfl | rfl
          · exact Finset.mem_union_left _ hy
          · exact Finset.mem_union_right _ hy
        simp [hb_zero y hyF hyx]
    · have hxW : x₀ ∈ Z.window (‖x₀‖ + 1) :=
        (Z.finite_support _).mem_toFinset.mpr ⟨by linarith, hm⟩
      rw [Finset.sum_eq_single x₀]
      · simp [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]
      · intro y hy hyx
        have hyF : y ∈ F := by
          rcases hZ with rfl | rfl
          · exact Finset.mem_union_left _ hy
          · exact Finset.mem_union_right _ hy
        simp [hb_zero y hyF hyx]
      · intro h; exact (h hxW).elim
  have hneR : CountingMeasure.testEval b X ≠ CountingMeasure.testEval b Y := by
    rw [hval X (Or.inl rfl), hval Y (Or.inr rfl)]
    exact (Nat.cast_injective (R := ℝ)).ne hx₀
  obtain ⟨U, V, hU, hV, hUX, hVY, hUV⟩ := t2_separation hneR
  have hcont := continuous_testEval b.continuous b.hasCompactSupport
  exact Filter.disjoint_iff.mpr
    ⟨_, (hU.preimage hcont).mem_nhds hUX, _, (hV.preimage hcont).mem_nhds hVY,
      hUV.preimage (CountingMeasure.testEval b)⟩

/-! ### Section 2: Uniformly translation-bounded class `K_tb`: compactness and second-countability -/

/-- Universal ball-count bound `C₀` from `unitGap_uniform_ball_bound`. -/
private def C₀ : ℕ := Classical.choose FirstShell.UnitGapBasics.unitGap_uniform_ball_bound

private lemma unitGap_le_C₀ {X : CountingMeasure} (htb : X.TranslationBounded) (hgap : X.UnitGap)
    (t : E4) : X.ballCount t 1 ≤ C₀ :=
  Classical.choose_spec FirstShell.UnitGapBasics.unitGap_uniform_ball_bound X htb hgap t

/-- The uniformly translation-bounded class `{X | ∀ t, X.ballCount t 1 ≤ C₀}`. -/
private def K_tb : Set CountingMeasure :=
  {X : CountingMeasure | ∀ t : E4, X.ballCount t 1 ≤ C₀}

/-- Upper bound on the total multiplicity of any `X ∈ K_tb` inside `B(0, k + 2)`. -/
private def M_bound (k : ℕ) : ℕ :=
  C₀ * (4 * (k + 2) + 7) ^ 4

private lemma ballCount_le_M_bound {X : CountingMeasure} (hX : X ∈ K_tb) (k : ℕ) :
    X.ballCount 0 ((k + 2 : ℕ) : ℝ) ≤ M_bound k := by
  have h1 := ballCount_le_poly hX (by positivity : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ))
  have h2 : (C₀ : ℝ) * (4 * ((k + 2 : ℕ) : ℝ) + 7) ^ 4 = ((M_bound k : ℕ) : ℝ) := by
    unfold M_bound; push_cast; ring
  rw [h2] at h1
  exact_mod_cast h1

/-- Finite list of points (with multiplicity) of `X` in `Metric.closedBall 0 (k + 1)`. -/
private def closedBallList (k : ℕ) (X : CountingMeasure) :
    List (Metric.closedBall (0 : E4) ((k + 1 : ℕ) : ℝ)) :=
  ((X.window ((k + 2 : ℕ) : ℝ)).filter (fun x => ‖x‖ ≤ ((k + 1 : ℕ) : ℝ))).toList.flatMap
    fun x =>
      if hx : ‖x‖ ≤ ((k + 1 : ℕ) : ℝ) then
        List.replicate (X.mult x) ⟨x, by simpa [Metric.mem_closedBall, dist_zero_right] using hx⟩
      else []

private lemma closedBallList_length_le {X : CountingMeasure} (hX : X ∈ K_tb) (k : ℕ) :
    (closedBallList k X).length ≤ M_bound k := by
  have hlen : (closedBallList k X).length =
      ∑ x ∈ (X.window ((k + 2 : ℕ) : ℝ)).filter (fun x => ‖x‖ ≤ ((k + 1 : ℕ) : ℝ)), X.mult x := by
    unfold closedBallList
    rw [List.length_flatMap]
    have hmap : ∀ x ∈ ((X.window ((k + 2 : ℕ) : ℝ)).filter (fun x => ‖x‖ ≤ ((k + 1 : ℕ) : ℝ))).toList,
        (if hx : ‖x‖ ≤ ((k + 1 : ℕ) : ℝ) then
          List.replicate (X.mult x) (⟨x, by simpa [Metric.mem_closedBall, dist_zero_right] using hx⟩ :
            Metric.closedBall (0 : E4) ((k + 1 : ℕ) : ℝ))
        else []).length = X.mult x := fun x hx => by
      have hle : ‖x‖ ≤ ((k + 1 : ℕ) : ℝ) := (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).2
      rw [dif_pos hle, List.length_replicate]
    rw [List.map_congr_left hmap, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
  rw [hlen]
  refine le_trans ?_ (ballCount_le_M_bound hX k)
  unfold CountingMeasure.ballCount
  simp only [norm_zero, zero_add, dist_zero_right]
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun x _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; apply h2; push_cast at h1 ⊢; linarith
  · exact Nat.zero_le _
  · exact Nat.zero_le _

/-- Compact slot space `Unit ⊕ closedBall 0 (k + 1)` (disjoint-union topology). -/
private abbrev Slot (k : ℕ) := Unit ⊕ Metric.closedBall (0 : E4) ((k + 1 : ℕ) : ℝ)

/-- Encode `X ∈ K_tb` on `closedBall 0 (k + 1)` as a fixed-length `Slot k`-tuple. -/
private def tupleOf (k : ℕ) (X : CountingMeasure) : Fin (M_bound k) → Slot k :=
  fun i => match (closedBallList k X)[i.1]? with
    | none => Sum.inl ()
    | some y => Sum.inr y

private lemma sum_tupleOf_eq_testEval {X : CountingMeasure} (hX : X ∈ K_tb) (k : ℕ)
    {f : E4 → ℝ} (hsupp : ∀ x : E4, ((k + 1 : ℕ) : ℝ) ≤ ‖x‖ → f x = 0) :
    (∑ i : Fin (M_bound k),
      Sum.elim (fun _ : Unit => (0 : ℝ))
        (fun y : Metric.closedBall (0 : E4) ((k + 1 : ℕ) : ℝ) => f y.1)
        (tupleOf k X i)) = CountingMeasure.testEval f X := by
  have hlen := closedBallList_length_le hX k
  let g : Option (Metric.closedBall (0 : E4) ((k + 1 : ℕ) : ℝ)) → ℝ :=
    fun o => match o with | none => 0 | some y => f y.1
  have hsum_list : (∑ i : Fin (M_bound k),
      Sum.elim (fun _ : Unit => (0 : ℝ))
        (fun y : Metric.closedBall (0 : E4) ((k + 1 : ℕ) : ℝ) => f y.1)
        (tupleOf k X i)) = ((closedBallList k X).map fun y => f y.1).sum := by
    have h0 : ∀ i : Fin (M_bound k),
        Sum.elim (fun _ : Unit => (0 : ℝ))
          (fun y : Metric.closedBall (0 : E4) ((k + 1 : ℕ) : ℝ) => f y.1)
          (tupleOf k X i) = g ((closedBallList k X)[i.1]?) := fun i => by
      dsimp only [tupleOf, g]
      cases (closedBallList k X)[i.1]? <;> rfl
    simp_rw [h0]
    rw [Fin.sum_univ_eq_sum_range (fun j => g ((closedBallList k X)[j]?)) (M_bound k)]
    have hsplit : Finset.range (M_bound k) =
        Finset.range (closedBallList k X).length ∪
          (Finset.range (M_bound k) \ Finset.range (closedBallList k X).length) :=
      (Finset.union_sdiff_of_subset (Finset.range_mono hlen)).symm
    rw [hsplit, Finset.sum_union Finset.disjoint_sdiff]
    have hrest : ∑ i ∈ Finset.range (M_bound k) \ Finset.range (closedBallList k X).length,
        g ((closedBallList k X)[i]?) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hge : (closedBallList k X).length ≤ i := by
        have := (Finset.mem_sdiff.mp hi).2
        simp only [Finset.mem_range, not_lt] at this; exact this
      rw [List.getElem?_eq_none hge]
    rw [hrest, add_zero]
    rw [← Fin.sum_univ_eq_sum_range]
    have hls : ∀ (l : List (Metric.closedBall (0 : E4) ((k + 1 : ℕ) : ℝ))),
        (∑ i : Fin l.length, g l[i.1]?) = (l.map fun y => f y.1).sum := by
      intro l
      induction l with
      | nil => simp only [List.length_nil, Fin.sum_univ_zero, List.map_nil, List.sum_nil]
      | cons a t ih =>
        simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
          List.getElem?_cons_zero, List.getElem?_cons_succ, List.map_cons, List.sum_cons, g]
        rw [ih]
    exact hls (closedBallList k X)
  have hsum_flat : ((closedBallList k X).map fun y => f y.1).sum =
      ∑ x ∈ (X.window ((k + 2 : ℕ) : ℝ)).filter (fun x => ‖x‖ ≤ ((k + 1 : ℕ) : ℝ)),
        (X.mult x : ℝ) * f x := by
    unfold closedBallList
    rw [List.map_flatMap, list_sum_flatMap_real]
    have hmap : ∀ x ∈ ((X.window ((k + 2 : ℕ) : ℝ)).filter (fun x => ‖x‖ ≤ ((k + 1 : ℕ) : ℝ))).toList,
        ((if hx : ‖x‖ ≤ ((k + 1 : ℕ) : ℝ) then
            List.replicate (X.mult x) (⟨x, by simpa [Metric.mem_closedBall, dist_zero_right] using hx⟩ :
              Metric.closedBall (0 : E4) ((k + 1 : ℕ) : ℝ))
          else []).map fun y => f y.1).sum = (X.mult x : ℝ) * f x := fun x hx => by
      have hle : ‖x‖ ≤ ((k + 1 : ℕ) : ℝ) := (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).2
      rw [dif_pos hle, List.map_replicate, List.sum_replicate, nsmul_eq_mul]
    rw [List.map_congr_left hmap, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
  rw [hsum_list, hsum_flat, testEval_eq_sum_window X (R := ((k + 2 : ℕ) : ℝ))
    (fun x hx => hsupp x (by push_cast at hx ⊢; linarith))]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs with hle
  · rfl
  · push Not at hle; simp [hsupp x hle.le]

private lemma sum_tupleOf_pair_eq {X : CountingMeasure} (hX : X ∈ K_tb) (k : ℕ)
    {h : E4 × E4 → ℝ}
    (hsupp : ∀ p q : E4, (((k + 1 : ℕ) : ℝ) ≤ ‖p‖ ∨ ((k + 1 : ℕ) : ℝ) ≤ ‖q‖) → h (p, q) = 0) :
    (∑ i : Fin (M_bound k), ∑ j : Fin (M_bound k),
      match tupleOf k X i, tupleOf k X j with
      | Sum.inr y, Sum.inr z => h (y.1, z.1)
      | _, _ => 0) =
    ∑' p : E4, ∑' q : E4, (X.mult p : ℝ) * (X.mult q : ℝ) * h (p, q) := by
  have hinner : ∀ i : Fin (M_bound k),
      (∑ j : Fin (M_bound k),
        match tupleOf k X i, tupleOf k X j with
        | Sum.inr y, Sum.inr z => h (y.1, z.1)
        | _, _ => 0) =
      Sum.elim (fun _ : Unit => (0 : ℝ))
        (fun y : Metric.closedBall (0 : E4) ((k + 1 : ℕ) : ℝ) =>
          CountingMeasure.testEval (fun q => h (y.1, q)) X) (tupleOf k X i) := fun i => by
    cases ho : tupleOf k X i with
    | inl u => simp
    | inr y =>
      simp only [Sum.elim_inr]
      have hsub : (∑ j : Fin (M_bound k),
          match (Sum.inr y : Slot k), tupleOf k X j with
          | Sum.inr y, Sum.inr z => h (y.1, z.1)
          | _, _ => 0) =
        ∑ j : Fin (M_bound k),
          Sum.elim (fun _ : Unit => (0 : ℝ))
            (fun z : Metric.closedBall (0 : E4) ((k + 1 : ℕ) : ℝ) => h (y.1, z.1))
            (tupleOf k X j) := by
        refine Finset.sum_congr rfl fun j _ => by cases tupleOf k X j <;> rfl
      exact hsub.trans (sum_tupleOf_eq_testEval hX k (f := fun q => h (y.1, q))
        (fun q hq => hsupp y.1 q (Or.inr hq)))
  simp_rw [hinner]
  rw [sum_tupleOf_eq_testEval hX k
    (f := fun p => CountingMeasure.testEval (fun q => h (p, q)) X)
    (fun p hp => by unfold CountingMeasure.testEval; simp [hsupp p _ (Or.inl hp)])]
  unfold CountingMeasure.testEval
  congr 1; ext p
  rw [← tsum_mul_left]
  congr 1; ext q; ring

/-- Helper: given any tuple `q : Fin (M_bound k) → Slot k` and `f : E4 → ℝ` vanishing outside
`B(0, k + 1)`, evaluating `Sum.elim 0 (f ∘ Subtype.val)` over `q` depends only on the
pointwise multiplicities inside `B(0, k + 1)`. -/
private lemma sum_slot_eq_sum_mult (k : ℕ) (q : Fin (M_bound k) → Slot k)
    {f : E4 → ℝ} (hsupp : ∀ x : E4, ((k + 1 : ℕ) : ℝ) ≤ ‖x‖ → f x = 0) :
    let pts : Finset E4 := (Finset.univ.image fun i : Fin (M_bound k) =>
      match q i with | Sum.inl _ => (0 : E4) | Sum.inr y => y.1).filter
        (fun x => ‖x‖ < ((k + 1 : ℕ) : ℝ))
    let m : E4 → ℕ := fun x => (Finset.univ.filter fun i : Fin (M_bound k) =>
      match q i with | Sum.inl _ => False | Sum.inr y => y.1 = x).card
    (∑ i : Fin (M_bound k),
      Sum.elim (fun _ : Unit => (0 : ℝ))
        (fun y : Metric.closedBall (0 : E4) ((k + 1 : ℕ) : ℝ) => f y.1) (q i)) =
    ∑ x ∈ pts, (m x : ℝ) * f x := by
  intro pts m
  have h1 : (∑ x ∈ pts, (m x : ℝ) * f x) =
      ∑ x ∈ pts, ∑ i ∈ Finset.univ.filter (fun i : Fin (M_bound k) =>
        match q i with | Sum.inl _ => False | Sum.inr y => y.1 = x), f x := by
    refine Finset.sum_congr rfl fun x _ => by simp [m]
  rw [h1]
  have h2 : ∀ x ∈ pts,
      (∑ i ∈ Finset.univ.filter (fun i : Fin (M_bound k) =>
        match q i with | Sum.inl _ => False | Sum.inr y => y.1 = x), f x) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (M_bound k) =>
        match q i with | Sum.inl _ => False | Sum.inr y => y.1 = x),
        Sum.elim (fun _ : Unit => (0 : ℝ))
          (fun y : Metric.closedBall (0 : E4) ((k + 1 : ℕ) : ℝ) => f y.1) (q i) := fun x _ => by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hqi := (Finset.mem_filter.mp hi).2
    cases hq : q i with
    | inl u => simp [hq] at hqi
    | inr y => simp [hq] at hqi ⊢; rw [hqi]
  rw [Finset.sum_congr rfl h2, ← Finset.sum_biUnion]
  · symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    cases hq : q i with
    | inl u => rfl
    | inr y =>
      simp only [Sum.elim_inr]
      by_cases hlt : ‖y.1‖ < ((k + 1 : ℕ) : ℝ)
      · exfalso; apply hi
        refine Finset.mem_biUnion.mpr ⟨y.1, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by simp [hq]⟩, hlt⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hq]⟩
      · push Not at hlt; exact hsupp y.1 hlt
  · intro x₁ _ x₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have h1 := (Finset.mem_filter.mp hi1).2
    have h2 := (Finset.mem_filter.mp hi2).2
    cases hq : q i with
    | inl u => simp [hq] at h1
    | inr y => simp [hq] at h1 h2; exact hne (h1.symm.trans h2)

/-- Compactness of `K_tb` in the vague topology on `CountingMeasure`. -/
private lemma isCompact_K_tb : IsCompact K_tb := by
  rw [isCompact_iff_ultrafilter_le_nhds]
  intro 𝒰 h𝒰
  have hp_ex : ∀ k : ℕ, ∃ p : Fin (M_bound k) → Slot k,
      Tendsto (tupleOf k) (𝒰 : Filter CountingMeasure) (𝓝 p) := fun k => by
    haveI : CompactSpace (Metric.closedBall (0 : E4) ((k + 1 : ℕ) : ℝ)) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall 0 _)
    haveI : CompactSpace (Slot k) := inferInstance
    haveI : CompactSpace (Fin (M_bound k) → Slot k) := Pi.compactSpace
    obtain ⟨p, -, hp⟩ := isCompact_univ.ultrafilter_le_nhds (𝒰.map (tupleOf k)) (by simp)
    exact ⟨p, hp⟩
  choose p hp_lim using hp_ex
  let multK (k : ℕ) (x : E4) : ℕ :=
    (Finset.univ.filter fun i : Fin (M_bound k) =>
      match p k i with | Sum.inl _ => False | Sum.inr y => y.1 = x).card
  let ptsK (k : ℕ) : Finset E4 :=
    (Finset.univ.image fun i : Fin (M_bound k) =>
      match p k i with | Sum.inl _ => (0 : E4) | Sum.inr y => y.1).filter
        (fun x => ‖x‖ < ((k + 1 : ℕ) : ℝ))
  have hlim_f : ∀ (k : ℕ) {f : E4 → ℝ}, Continuous f →
      (∀ x : E4, ((k + 1 : ℕ) : ℝ) ≤ ‖x‖ → f x = 0) →
      Tendsto (CountingMeasure.testEval f) (𝒰 : Filter CountingMeasure)
        (𝓝 (∑ x ∈ ptsK k, (multK k x : ℝ) * f x)) := by
    intro k f hf hsupp
    let G : (Fin (M_bound k) → Slot k) → ℝ := fun q =>
      ∑ i : Fin (M_bound k),
        Sum.elim (fun _ : Unit => (0 : ℝ))
          (fun y : Metric.closedBall (0 : E4) ((k + 1 : ℕ) : ℝ) => f y.1) (q i)
    have hG_cont : Continuous G :=
      continuous_finset_sum' Finset.univ _ fun i _ =>
        (Continuous.sumElim continuous_const (hf.comp continuous_subtypeVal)).comp
          (continuous_apply i)
    have hlim := (hG_cont.continuousAt.tendsto.comp (hp_lim k)).congr'
      (Filter.eventually_of_mem (Filter.le_principal_iff.mp h𝒰) fun X hX => sum_tupleOf_eq_testEval hX k hsupp)
    dsimp only [G] at hlim
    rwa [sum_slot_eq_sum_mult k (p k) hsupp] at hlim
  -- Consistency: multK k₁ x = multK k₂ x whenever ‖x‖ < k₁ + 1 and ‖x‖ < k₂ + 1!
  have hcons : ∀ k₁ k₂ : ℕ, ∀ x : E4, ‖x‖ < ((k₁ + 1 : ℕ) : ℝ) → ‖x‖ < ((k₂ + 1 : ℕ) : ℝ) →
      multK k₁ x = multK k₂ x := by
    intro k₁ k₂ x hx₁ hx₂
    let rMax : ℝ := min (((k₁ + 1 : ℕ) : ℝ) - ‖x‖) (((k₂ + 1 : ℕ) : ℝ) - ‖x‖) / 2
    have hrMax : 0 < rMax := by dsimp [rMax]; positivity
    obtain ⟨b, hb_le, hb_zero⟩ := exists_isolating_bump x (ptsK k₁ ∪ ptsK k₂) hrMax
    have hsupp1 : ∀ y : E4, ((k₁ + 1 : ℕ) : ℝ) ≤ ‖y‖ → b y = 0 := fun y hy => by
      by_contra h0
      have hmem : y ∈ Metric.closedBall x b.rOut := by
        have := subset_tsupport _ h0; rwa [b.tsupport_eq] at this
      rw [Metric.mem_closedBall, dist_eq_norm] at hmem
      have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
        have := norm_add_le (y - x) x; simpa using this
      have : rMax ≤ (((k₁ + 1 : ℕ) : ℝ) - ‖x‖) / 2 := by
        dsimp [rMax]; gcongr; exact min_le_left _ _
      linarith
    have hsupp2 : ∀ y : E4, ((k₂ + 1 : ℕ) : ℝ) ≤ ‖y‖ → b y = 0 := fun y hy => by
      by_contra h0
      have hmem : y ∈ Metric.closedBall x b.rOut := by
        have := subset_tsupport _ h0; rwa [b.tsupport_eq] at this
      rw [Metric.mem_closedBall, dist_eq_norm] at hmem
      have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
        have := norm_add_le (y - x) x; simpa using this
      have : rMax ≤ (((k₂ + 1 : ℕ) : ℝ) - ‖x‖) / 2 := by
        dsimp [rMax]; gcongr; exact min_le_right _ _
      linarith
    have heval : ∀ (k : ℕ) (hk : ‖x‖ < ((k + 1 : ℕ) : ℝ)) (hsub : ptsK k ⊆ ptsK k₁ ∪ ptsK k₂),
        (∑ y ∈ ptsK k, (multK k y : ℝ) * b y) = (multK k x : ℝ) := fun k hk hsub => by
      by_cases hm : multK k x = 0
      · rw [hm, Nat.cast_zero]
        refine Finset.sum_eq_zero fun y hy => ?_
        by_cases hyx : y = x
        · subst hyx; simp [hm]
        · simp [hb_zero y (hsub hy) hyx]
      · have hxmem : x ∈ ptsK k := by
          have hne : (Finset.univ.filter fun i : Fin (M_bound k) =>
              match p k i with | Sum.inl _ => False | Sum.inr y => y.1 = x).Nonempty :=
            Finset.card_pos.mp (Nat.pos_of_ne_zero hm)
          obtain ⟨i, hi⟩ := hne
          have hpi := (Finset.mem_filter.mp hi).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩, hk⟩
          cases hq : p k i with
          | inl u => simp [hq] at hpi
          | inr y => simp [hq] at hpi ⊢; exact hpi
        rw [Finset.sum_eq_single x]
        · simp [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]
        · intro y hy hyx; simp [hb_zero y (hsub hy) hyx]
        · intro h; exact (h hxmem).elim
    have h1 := hlim_f k₁ b.continuous hsupp1
    have h2 := hlim_f k₂ b.continuous hsupp2
    rw [heval k₁ hx₁ Finset.subset_union_left] at h1
    rw [heval k₂ hx₂ Finset.subset_union_right] at h2
    exact_mod_cast tendsto_nhds_unique h1 h2
  -- Build X₀
  let X₀ : CountingMeasure := {
    mult := fun x => multK ⌊‖x‖⌋₊ x
    finite_support := fun r => by
      obtain ⟨k, hk⟩ := exists_nat_gt r
      refine (ptsK k).finite_toSet.subset fun x hx => ?_
      have hxlt : ‖x‖ < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith [hx.1]
      have hxfloor : ‖x‖ < ((⌊‖x‖⌋₊ + 1 : ℕ) : ℝ) := by
        push_cast; exact Nat.lt_floor_add_one ‖x‖
      have heq := hcons ⌊‖x‖⌋₊ k x hxfloor hxlt
      have hm_ne : multK k x ≠ 0 := by rw [← heq]; exact hx.2
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hm_ne)
      have hpi := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩, hxlt⟩
      cases hq : p k i with
      | inl u => simp [hq] at hpi
      | inr y => simp [hq] at hpi ⊢; exact hpi
  }
  have hX₀_tendsto : (𝒰 : Filter CountingMeasure) ≤ 𝓝 X₀ := by
    rw [nhds_induced, ← Filter.map_le_iff_le_comap]
    rw [nhds_pi]
    refine le_iInf fun ⟨f, hf, hcs⟩ => ?_
    obtain ⟨R, hR⟩ := hcs.isBounded.subset_ball (0 : E4)
    obtain ⟨k, hk⟩ := exists_nat_gt R
    have hsupp : ∀ x : E4, ((k + 1 : ℕ) : ℝ) ≤ ‖x‖ → f x = 0 := fun x hx => by
      by_contra hne
      have hm := hR (subset_tsupport f hne)
      rw [Metric.mem_ball, dist_zero_right] at hm
      push_cast at hx; linarith
    have hlim := hlim_f k hf hsupp
    have heq : (∑ x ∈ ptsK k, (multK k x : ℝ) * f x) = CountingMeasure.testEval f X₀ := by
      rw [testEval_eq_sum_window X₀ hsupp]
      have hpts_eq : ∀ x ∈ ptsK k, multK k x = X₀.mult x := fun x hx => by
        have hxlt := (Finset.mem_filter.mp hx).2
        have hxfl : ‖x‖ < ((⌊‖x‖⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one ‖x‖
        exact hcons k ⌊‖x‖⌋₊ x hxlt hxfl
      have hsub1 : X₀.window ((k + 1 : ℕ) : ℝ) ⊆ ptsK k := fun x hx => by
        have ⟨hxlt, hxne⟩ := (X₀.finite_support _).mem_toFinset.mp hx
        have hxfl : ‖x‖ < ((⌊‖x‖⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one ‖x‖
        have hm_ne : multK k x ≠ 0 := by rw [hcons k ⌊‖x‖⌋₊ x hxlt hxfl]; exact hxne
        obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hm_ne)
        have hpi := (Finset.mem_filter.mp hi).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩, hxlt⟩
        cases hq : p k i with
        | inl u => simp [hq] at hpi
        | inr y => simp [hq] at hpi ⊢; exact hpi
      rw [Finset.sum_subset hsub1]
      · refine Finset.sum_congr rfl fun x hx => by rw [hpts_eq x hx]
      · intro x hx hnot
        have hxlt := (Finset.mem_filter.mp hx).2
        have hm0 : X₀.mult x = 0 := by
          by_contra hne
          exact hnot ((X₀.finite_support _).mem_toFinset.mpr ⟨hxlt, hne⟩)
        rw [hm0]; simp
    rw [heq] at hlim
    exact Filter.tendsto_comap_iff.mpr hlim
  -- Show X₀ ∈ K_tb
  have hX₀_mem : X₀ ∈ K_tb := by
    intro t
    let F := (X₀.window (‖t‖ + 1)).filter fun x => dist x t < 1
    have hrIn_ex : ∃ rIn : ℝ, 0 < rIn ∧ rIn < 1 ∧ ∀ x ∈ F, dist x t ≤ rIn := by
      by_cases hne : F.Nonempty
      · obtain ⟨x₀, hx₀, hmax⟩ := F.exists_max_image (fun x => dist x t) hne
        have hlt1 : dist x₀ t < 1 := (Finset.mem_filter.mp hx₀).2
        refine ⟨max (1 / 2) (dist x₀ t), by positivity, max_lt (by norm_num) hlt1,
          fun x hx => (hmax x hx).trans (le_max_right _ _)⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        exact ⟨1 / 2, by norm_num, by norm_num, fun x hx => (Finset.notMem_empty x (hne ▸ hx)).elim⟩
    obtain ⟨rIn, hrIn_pos, hrIn_lt1, hF_le⟩ := hrIn_ex
    let b : ContDiffBump t := ⟨rIn, (rIn + 1) / 2, hrIn_pos, by linarith⟩
    have hX₀_eq : (X₀.ballCount t 1 : ℝ) = CountingMeasure.testEval b X₀ := by
      have hsupp_b : ∀ x : E4, ‖t‖ + 1 ≤ ‖x‖ → b x = 0 := fun x hx => by
        by_contra h0
        have hmem : x ∈ Metric.closedBall t b.rOut := by
          have := subset_tsupport _ h0; rwa [b.tsupport_eq] at this
        rw [Metric.mem_closedBall, dist_eq_norm] at hmem
        have : ‖x‖ ≤ ‖x - t‖ + ‖t‖ := by have := norm_add_le (x - t) t; simpa using this
        have : b.rOut < 1 := by dsimp [b]; linarith
        linarith
      rw [testEval_eq_sum_window X₀ hsupp_b]
      unfold CountingMeasure.ballCount
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      split_ifs with hdx
      · have hxF : x ∈ F := Finset.mem_filter.mpr ⟨hx, hdx⟩
        rw [b.one_of_mem_closedBall (Metric.mem_closedBall.mpr (hF_le x hxF)), mul_one]
      · have hb0 : b x = 0 := by
          by_contra h0
          have hmem : x ∈ Metric.closedBall t b.rOut := by
            have := subset_tsupport _ h0; rwa [b.tsupport_eq] at this
          rw [Metric.mem_closedBall] at hmem
          have : b.rOut < 1 := by dsimp [b]; linarith
          linarith [not_lt.mp hdx]
        simp [hb0]
    have hlim_b : Tendsto (CountingMeasure.testEval b) (𝒰 : Filter CountingMeasure)
        (𝓝 (CountingMeasure.testEval b X₀)) :=
      ((continuous_testEval b.continuous b.hasCompactSupport).continuousAt.tendsto).mono_left hX₀_tendsto
    have hle_ev : ∀ᶠ X in (𝒰 : Filter CountingMeasure), CountingMeasure.testEval b X ≤ (C₀ : ℝ) := by
      refine Filter.eventually_of_mem (Filter.le_principal_iff.mp h𝒰) fun X hX => ?_
      have hsupp_b : ∀ x : E4, ‖t‖ + 1 ≤ ‖x‖ → b x = 0 := fun x hx => by
        by_contra h0
        have hmem : x ∈ Metric.closedBall t b.rOut := by
          have := subset_tsupport _ h0; rwa [b.tsupport_eq] at this
        rw [Metric.mem_closedBall, dist_eq_norm] at hmem
        have : ‖x‖ ≤ ‖x - t‖ + ‖t‖ := by have := norm_add_le (x - t) t; simpa using this
        have : b.rOut < 1 := by dsimp [b]; linarith
        linarith
      rw [testEval_eq_sum_window X hsupp_b]
      have h1 : ∑ x ∈ X.window (‖t‖ + 1), (X.mult x : ℝ) * b x ≤ (X.ballCount t 1 : ℝ) := by
        unfold CountingMeasure.ballCount
        rw [Nat.cast_sum]
        refine Finset.sum_le_sum fun x _ => ?_
        split_ifs with hdx
        · have := b.le_one (x := x); nlinarith [Nat.cast_nonneg (α := ℝ) (X.mult x)]
        · have hb0 : b x = 0 := by
            by_contra h0
            have hmem : x ∈ Metric.closedBall t b.rOut := by
              have := subset_tsupport _ h0; rwa [b.tsupport_eq] at this
            rw [Metric.mem_closedBall] at hmem
            have : b.rOut < 1 := by dsimp [b]; linarith
            linarith [not_lt.mp hdx]
          simp [hb0]
      exact h1.trans (by exact_mod_cast hX t)
    have hle_real : (X₀.ballCount t 1 : ℝ) ≤ (C₀ : ℝ) := by
      rw [hX₀_eq]; exact le_of_tendsto hlim_b hle_ev
    exact_mod_cast hle_real
  exact ⟨X₀, hX₀_mem, hX₀_tendsto⟩

private lemma isClosed_K_tb : IsClosed K_tb := isCompact_K_tb.isClosed

private instance instCompactSpaceKtb : CompactSpace K_tb :=
  isCompact_iff_compactSpace.mp isCompact_K_tb

/-- Continuity of finite-range pair sums `X ↦ ∑' p, ∑' q, mult p * mult q * h(p, q)` on `K_tb`. -/
private lemma continuous_pairSum_K_tb (k : ℕ) {h : E4 × E4 → ℝ} (hh : Continuous h)
    (hsupp : ∀ p q : E4, (((k + 1 : ℕ) : ℝ) ≤ ‖p‖ ∨ ((k + 1 : ℕ) : ℝ) ≤ ‖q‖) → h (p, q) = 0) :
    Continuous (fun X : K_tb =>
      ∑' p : E4, ∑' q : E4, (X.1.mult p : ℝ) * (X.1.mult q : ℝ) * h (p, q)) := by
  rw [continuous_iff_ultrafilter]
  intro X₀ 𝒰 h𝒰
  haveI : CompactSpace (Metric.closedBall (0 : E4) ((k + 1 : ℕ) : ℝ)) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 _)
  haveI : CompactSpace (Slot k) := inferInstance
  haveI : CompactSpace (Fin (M_bound k) → Slot k) := Pi.compactSpace
  obtain ⟨p, -, hp⟩ := isCompact_univ.ultrafilter_le_nhds
    (𝒰.map (fun X : K_tb => tupleOf k X.1)) (by simp)
  -- Identify multiplicities of p inside B(0, k + 1) with X₀.1.mult!
  let m (x : E4) : ℕ := (Finset.univ.filter fun i : Fin (M_bound k) =>
    match p i with | Sum.inl _ => False | Sum.inr y => y.1 = x).card
  let pts : Finset E4 := (Finset.univ.image fun i : Fin (M_bound k) =>
    match p i with | Sum.inl _ => (0 : E4) | Sum.inr y => y.1).filter
      (fun x => ‖x‖ < ((k + 1 : ℕ) : ℝ))
  have hm_eq : ∀ x : E4, ‖x‖ < ((k + 1 : ℕ) : ℝ) → m x = X₀.1.mult x := by
    intro x hx
    let rMax : ℝ := (((k + 1 : ℕ) : ℝ) - ‖x‖) / 2
    obtain ⟨b, hb_le, hb_zero⟩ := exists_isolating_bump x
      (pts ∪ X₀.1.window ((k + 1 : ℕ) : ℝ)) (rMax := rMax) (by dsimp [rMax]; linarith)
    have hsupp_b : ∀ y : E4, ((k + 1 : ℕ) : ℝ) ≤ ‖y‖ → b y = 0 := fun y hy => by
      by_contra h0
      have hmem : y ∈ Metric.closedBall x b.rOut := by
        have := subset_tsupport _ h0; rwa [b.tsupport_eq] at this
      rw [Metric.mem_closedBall, dist_eq_norm] at hmem
      have : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by have := norm_add_le (y - x) x; simpa using this
      dsimp only [rMax] at hb_le; linarith
    have hlim1 : Tendsto (fun X : K_tb => CountingMeasure.testEval b X.1) (𝒰 : Filter K_tb)
        (𝓝 (CountingMeasure.testEval b X₀.1)) :=
      ((continuous_testEval b.continuous b.hasCompactSupport).comp continuous_subtypeVal).continuousAt.tendsto.mono_left h𝒰
    let G : (Fin (M_bound k) → Slot k) → ℝ := fun q =>
      ∑ i : Fin (M_bound k),
        Sum.elim (fun _ : Unit => (0 : ℝ))
          (fun y : Metric.closedBall (0 : E4) ((k + 1 : ℕ) : ℝ) => b y.1) (q i)
    have hG_cont : Continuous G :=
      continuous_finset_sum' Finset.univ _ fun i _ =>
        (Continuous.sumElim continuous_const (b.continuous.comp continuous_subtypeVal)).comp
          (continuous_apply i)
    have hlim2 : Tendsto (fun X : K_tb => CountingMeasure.testEval b X.1) (𝒰 : Filter K_tb)
        (𝓝 (∑ y ∈ pts, (m y : ℝ) * b y)) := by
      have h := (hG_cont.continuousAt.tendsto.comp hp).congr
        (fun X : K_tb => sum_tupleOf_eq_testEval X.2 k hsupp_b)
      dsimp only [G] at h
      rwa [sum_slot_eq_sum_mult k p hsupp_b] at h
    have heqR : (∑ y ∈ pts, (m y : ℝ) * b y) = CountingMeasure.testEval b X₀.1 :=
      tendsto_nhds_unique hlim2 hlim1
    have hlhs : (∑ y ∈ pts, (m y : ℝ) * b y) = (m x : ℝ) := by
      by_cases hm0 : m x = 0
      · rw [hm0, Nat.cast_zero]
        refine Finset.sum_eq_zero fun y hy => ?_
        by_cases hyx : y = x
        · subst hyx; simp [hm0]
        · simp [hb_zero y (Finset.mem_union_left _ hy) hyx]
      · have hxmem : x ∈ pts := by
          obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hm0)
          have hpi := (Finset.mem_filter.mp hi).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩, hx⟩
          cases hq : p i with
          | inl u => simp [hq] at hpi
          | inr y => simp [hq] at hpi ⊢; exact hpi
        rw [Finset.sum_eq_single x]
        · simp [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]
        · intro y hy hyx; simp [hb_zero y (Finset.mem_union_left _ hy) hyx]
        · intro h; exact (h hxmem).elim
    have hrhs : CountingMeasure.testEval b X₀.1 = (X₀.1.mult x : ℝ) := by
      rw [testEval_eq_sum_window X₀.1 hsupp_b]
      by_cases hm0 : X₀.1.mult x = 0
      · rw [hm0, Nat.cast_zero]
        refine Finset.sum_eq_zero fun y hy => ?_
        by_cases hyx : y = x
        · subst hyx; simp [hm0]
        · simp [hb_zero y (Finset.mem_union_right _ hy) hyx]
      · have hxmem : x ∈ X₀.1.window ((k + 1 : ℕ) : ℝ) :=
          (X₀.1.finite_support _).mem_toFinset.mpr ⟨hx, hm0⟩
        rw [Finset.sum_eq_single x]
        · simp [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]
        · intro y hy hyx; simp [hb_zero y (Finset.mem_union_right _ hy) hyx]
        · intro h; exact (h hxmem).elim
    rw [hlhs, hrhs] at heqR
    exact_mod_cast heqR
  -- Now evaluate the continuous double-sum function on (Fin (M_bound k) → Slot k)!
  let pairFn : Slot k × Slot k → ℝ := fun s =>
    match s.1, s.2 with
    | Sum.inr y, Sum.inr z => h (y.1, z.1)
    | _, _ => 0
  have hpairFn_cont : Continuous pairFn := by
    let e : Slot k × Slot k ≃
        ((Unit × Unit) ⊕ (Unit × Metric.closedBall (0 : E4) ((k + 1 : ℕ) : ℝ))) ⊕
        ((Metric.closedBall (0 : E4) ((k + 1 : ℕ) : ℝ) × Unit) ⊕
          (Metric.closedBall (0 : E4) ((k + 1 : ℕ) : ℝ) × Metric.closedBall (0 : E4) ((k + 1 : ℕ) : ℝ))) :=
      (Equiv.sumProdDistrib _ _ _).trans
        (Equiv.sumCongr (Equiv.prodSumDistrib _ _ _) (Equiv.prodSumDistrib _ _ _))
    -- Directly prove ContinuousAt on each of the 4 clopen cases!
    rw [continuous_iff_continuousAt]
    rintro ⟨s₁, s₂⟩
    cases s₁ with
    | inl u₁ =>
      have hopen : IsOpen ((Sum.inl '' (Set.univ : Set Unit)) ×ˢ (Set.univ : Set (Slot k))) :=
        (isOpenMap_inl (Y := Metric.closedBall (0 : E4) ((k + 1 : ℕ) : ℝ)) _ isOpen_univ).prod isOpen_univ
      have hmem : ((Sum.inl u₁ : Slot k), s₂) ∈ (Sum.inl '' (Set.univ : Set Unit)) ×ˢ (Set.univ : Set (Slot k)) :=
        ⟨⟨u₁, trivial, rfl⟩, trivial⟩
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hopen.mem_nhds hmem] with ⟨a, b⟩ hab
      obtain ⟨_, -, rfl⟩ := hab.1; rfl
    | inr y =>
      cases s₂ with
      | inl u₂ =>
        have hopen : IsOpen ((Set.univ : Set (Slot k)) ×ˢ (Sum.inl '' (Set.univ : Set Unit))) :=
          isOpen_univ.prod (isOpenMap_inl (Y := Metric.closedBall (0 : E4) ((k + 1 : ℕ) : ℝ)) _ isOpen_univ)
        have hmem : ((Sum.inr y : Slot k), (Sum.inl u₂ : Slot k)) ∈
            (Set.univ : Set (Slot k)) ×ˢ (Sum.inl '' (Set.univ : Set Unit)) :=
          ⟨trivial, ⟨u₂, trivial, rfl⟩⟩
        refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [hopen.mem_nhds hmem] with ⟨a, b⟩ hab
        obtain ⟨_, -, rfl⟩ := hab.2
        cases a <;> rfl
      | inr z =>
        let U : Set (Slot k × Slot k) :=
          (Sum.inr '' (Set.univ : Set (Metric.closedBall (0 : E4) ((k + 1 : ℕ) : ℝ)))) ×ˢ
          (Sum.inr '' (Set.univ : Set (Metric.closedBall (0 : E4) ((k + 1 : ℕ) : ℝ))))
        have hopen : IsOpen U :=
          (isOpenMap_inr (X := Unit) _ isOpen_univ).prod (isOpenMap_inr (X := Unit) _ isOpen_univ)
        have hmem : ((Sum.inr y : Slot k), (Sum.inr z : Slot k)) ∈ U :=
          ⟨⟨y, trivial, rfl⟩, ⟨z, trivial, rfl⟩⟩
        let f1 : Slot k → E4 := Sum.elim (fun _ => 0) Subtype.val
        have hf1 : Continuous f1 := Continuous.sumElim continuous_const continuous_subtype_val
        have hcont_big : Continuous (fun s : Slot k × Slot k => h (f1 s.1, f1 s.2)) :=
          hh.comp ((hf1.comp continuous_fst).prodMk (hf1.comp continuous_snd))
        refine hcont_big.continuousAt.congr ?_
        filter_upwards [hopen.mem_nhds hmem] with ⟨a, b⟩ hab
        obtain ⟨y', -, rfl⟩ := hab.1
        obtain ⟨z', -, rfl⟩ := hab.2
        rfl
  let G2 : (Fin (M_bound k) → Slot k) → ℝ := fun q =>
    ∑ i : Fin (M_bound k), ∑ j : Fin (M_bound k), pairFn (q i, q j)
  have hG2_cont : Continuous G2 :=
    continuous_finset_sum' Finset.univ _ fun i _ =>
      continuous_finset_sum' Finset.univ _ fun j _ =>
        hpairFn_cont.comp ((continuous_apply i).prodMk (continuous_apply j))
  have hlim_G2 : Tendsto (fun X : K_tb =>
      ∑' p : E4, ∑' q : E4, (X.1.mult p : ℝ) * (X.1.mult q : ℝ) * h (p, q)) (𝒰 : Filter K_tb)
      (𝓝 (G2 p)) :=
    (hG2_cont.continuousAt.tendsto.comp hp).congr fun X : K_tb => sum_tupleOf_pair_eq X.2 k hsupp
  -- Identify G2 p with the pair sum of X₀.1!
  have hG2_eq : G2 p = ∑' x : E4, ∑' y : E4, (X₀.1.mult x : ℝ) * (X₀.1.mult y : ℝ) * h (x, y) := by
    have h1 : ∀ i : Fin (M_bound k),
        (∑ j : Fin (M_bound k), pairFn (p i, p j)) =
        Sum.elim (fun _ : Unit => (0 : ℝ))
          (fun y : Metric.closedBall (0 : E4) ((k + 1 : ℕ) : ℝ) =>
            CountingMeasure.testEval (fun q => h (y.1, q)) X₀.1) (p i) := fun i => by
      cases hpi : p i with
      | inl u => simp [pairFn]
      | inr y =>
        simp only [Sum.elim_inr]
        have hsub : (∑ j : Fin (M_bound k), pairFn (Sum.inr y, p j)) =
            ∑ j : Fin (M_bound k), Sum.elim (fun _ : Unit => (0 : ℝ))
              (fun z : Metric.closedBall (0 : E4) ((k + 1 : ℕ) : ℝ) => h (y.1, z.1)) (p j) :=
          Finset.sum_congr rfl fun j _ => by cases p j <;> rfl
        rw [hsub, sum_slot_eq_sum_mult k p (f := fun q => h (y.1, q))
          (fun q hq => hsupp y.1 q (Or.inr hq)),
          testEval_eq_sum_window X₀.1 (R := ((k + 1 : ℕ) : ℝ))
          (fun q hq => hsupp y.1 q (Or.inr hq))]
        have hsubW : X₀.1.window ((k + 1 : ℕ) : ℝ) ⊆ pts := fun q hq => by
          have ⟨hqlt, hqne⟩ := (X₀.1.finite_support _).mem_toFinset.mp hq
          have hmne : m q ≠ 0 := by rw [hm_eq q hqlt]; exact hqne
          obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hmne)
          have hpj := (Finset.mem_filter.mp hj).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩, hqlt⟩
          cases hq' : p j with
          | inl u => simp [hq'] at hpj
          | inr z => simp [hq'] at hpj ⊢; exact hpj
        change ∑ q ∈ pts, (m q : ℝ) * h (y.1, q) = _
        rw [← Finset.sum_subset hsubW]
        · refine Finset.sum_congr rfl fun q hq => by
            rw [hm_eq q ((X₀.1.finite_support _).mem_toFinset.mp hq).1]
        · intro q hq hnot
          have hqlt := (Finset.mem_filter.mp hq).2
          have hm0 : X₀.1.mult q = 0 := by
            by_contra hne; exact hnot ((X₀.1.finite_support _).mem_toFinset.mpr ⟨hqlt, hne⟩)
          rw [hm_eq q hqlt, hm0]; simp
    dsimp only [G2]
    simp_rw [h1]
    rw [sum_slot_eq_sum_mult k p
      (f := fun x => CountingMeasure.testEval (fun q => h (x, q)) X₀.1)
      (fun x hx => by unfold CountingMeasure.testEval; simp [hsupp x _ (Or.inl hx)])]
    have hsubW : X₀.1.window ((k + 1 : ℕ) : ℝ) ⊆ pts := fun x hx => by
      have ⟨hxlt, hxne⟩ := (X₀.1.finite_support _).mem_toFinset.mp hx
      have hmne : m x ≠ 0 := by rw [hm_eq x hxlt]; exact hxne
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hmne)
      have hpj := (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩, hxlt⟩
      cases hq' : p j with
      | inl u => simp [hq'] at hpj
      | inr z => simp [hq'] at hpj ⊢; exact hpj
    change ∑ x ∈ pts, (m x : ℝ) * CountingMeasure.testEval (fun q => h (x, q)) X₀.1 = _
    rw [← Finset.sum_subset hsubW]
    · have hfin : (∑ x ∈ X₀.1.window ((k + 1 : ℕ) : ℝ),
          (m x : ℝ) * CountingMeasure.testEval (fun q => h (x, q)) X₀.1) =
          CountingMeasure.testEval (fun x => CountingMeasure.testEval (fun q => h (x, q)) X₀.1) X₀.1 := by
        rw [testEval_eq_sum_window X₀.1 (R := ((k + 1 : ℕ) : ℝ))
          (fun x hx => by unfold CountingMeasure.testEval; simp [hsupp x _ (Or.inl hx)])]
        refine Finset.sum_congr rfl fun x hx => by
          rw [hm_eq x ((X₀.1.finite_support _).mem_toFinset.mp hx).1]
      rw [hfin]
      unfold CountingMeasure.testEval
      congr 1; ext x
      rw [← tsum_mul_left]; congr 1; ext y; ring
    · intro x hx hnot
      have hxlt := (Finset.mem_filter.mp hx).2
      have hm0 : X₀.1.mult x = 0 := by
        by_contra hne; exact hnot ((X₀.1.finite_support _).mem_toFinset.mpr ⟨hxlt, hne⟩)
      rw [hm_eq x hxlt, hm0]; simp
  rwa [hG2_eq] at hlim_G2

set_option maxHeartbeats 800000 in
/-- `K_tb` is second-countable (induced by a countable dense family of `C_c(E4, ℝ)` functions),
hence metrizable via Urysohn's metrization theorem! -/
private instance instSecondCountableKtb : SecondCountableTopology K_tb := by
  -- For each k : ℕ, C(closedBall 0 (k + 2), ℝ) is separable
  have hsep : ∀ k : ℕ, ∃ s : ℕ → C(Metric.closedBall (0 : E4) ((k + 2 : ℕ) : ℝ), ℝ),
      DenseRange s := fun k => by
    haveI : CompactSpace (Metric.closedBall (0 : E4) ((k + 2 : ℕ) : ℝ)) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall 0 _)
    haveI : TopologicalSpace.SeparableSpace C(Metric.closedBall (0 : E4) ((k + 2 : ℕ) : ℝ), ℝ) :=
      inferInstance
    exact TopologicalSpace.exists_dense_seq _
  choose seq hseq_dense using hsep
  -- Cutoff bump χ_k: 1 on closedBall 0 (k + 1), supported in closedBall 0 (k + 2)
  let χ (k : ℕ) : ContDiffBump (0 : E4) :=
    ⟨((k + 1 : ℕ) : ℝ), ((k + 2 : ℕ) : ℝ), by positivity, by push_cast; linarith⟩
  -- Extend seq k n to E4 by multiplying by χ k (0 outside closedBall 0 (k + 2))
  let φ (k n : ℕ) (x : E4) : ℝ :=
    if hx : ‖x‖ ≤ ((k + 2 : ℕ) : ℝ) then
      χ k x * seq k n ⟨x, by simpa [Metric.mem_closedBall, dist_zero_right] using hx⟩
    else 0
  have hφ_cont : ∀ k n : ℕ, Continuous (φ k n) := fun k n => by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hlt : ‖x‖ < ((k + 2 : ℕ) : ℝ)
    · have hcont_sub : Continuous (fun y : Metric.closedBall (0 : E4) ((k + 2 : ℕ) : ℝ) =>
          χ k y.1 * seq k n y) :=
        ((χ k).continuous.comp continuous_subtypeVal).mul (seq k n).continuous
      have hx_mem : x ∈ Metric.closedBall (0 : E4) ((k + 2 : ℕ) : ℝ) := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hlt.le
      have hsub_at : ContinuousAt (fun y : Metric.closedBall (0 : E4) ((k + 2 : ℕ) : ℝ) =>
          χ k y.1 * seq k n y) ⟨x, hx_mem⟩ :=
        hcont_sub.continuousAt
      rw [Metric.continuousAt_iff] at hsub_at ⊢
      intro ε hε
      obtain ⟨δ, hδ, hδ_spec⟩ := hsub_at ε hε
      refine ⟨min δ (((k + 2 : ℕ) : ℝ) - ‖x‖), lt_min hδ (by linarith), fun y hy => ?_⟩
      have hyle : ‖y‖ ≤ ((k + 2 : ℕ) : ℝ) := by
        have : ‖y‖ - ‖x‖ ≤ dist y x := by rw [dist_eq_norm]; exact norm_sub_norm_le y x
        linarith [(lt_min_iff.mp hy).2]
      have hxle : ‖x‖ ≤ ((k + 2 : ℕ) : ℝ) := hlt.le
      simp only [φ, hyle, hxle, ↓reduceDIte]
      have hy_mem : y ∈ Metric.closedBall (0 : E4) ((k + 2 : ℕ) : ℝ) := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hyle
      exact hδ_spec (x := ⟨y, hy_mem⟩) (show dist (⟨y, hy_mem⟩ : Metric.closedBall (0 : E4) ((k + 2 : ℕ) : ℝ)) ⟨x, hx_mem⟩ < δ from (lt_min_iff.mp hy).1)
    · push Not at hlt
      -- At ‖x‖ ≥ k + 2, χ k x = 0; since seq k n is bounded on compact closedBall, |φ k n y| ≤ M * χ k y → 0!
      haveI : CompactSpace (Metric.closedBall (0 : E4) ((k + 2 : ℕ) : ℝ)) :=
        isCompact_iff_compactSpace.mp (isCompact_closedBall 0 _)
      obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn (seq k n).continuous.continuousOn
      have hχx : χ k x = 0 := by
        by_contra h0
        have hmem : x ∈ Metric.closedBall (0 : E4) (χ k).rOut := by
          have := subset_tsupport _ h0; rwa [(χ k).tsupport_eq] at this
        have hlt_out : ‖x‖ < ((k + 2 : ℕ) : ℝ) := by
          -- Wait: rOut = k + 2, χ k vanishes on the boundary too!
          -- Actually ContDiffBump vanishes at dist = rOut because support ⊆ ball 0 rOut!
          have hs := (χ k).support_eq
          have hmem' : x ∈ Metric.ball (0 : E4) (χ k).rOut := by
            rw [← hs]; exact h0
          simpa [Metric.mem_ball, dist_zero_right, χ] using hmem'
        linarith
      have hφx : φ k n x = 0 := by
        dsimp only [φ]
        split_ifs with hx
        · simp [hχx]
        · rfl
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hχ_at := Metric.continuousAt_iff.mp ((χ k).continuous.continuousAt (x := x)) (ε / (max B 0 + 1)) (by positivity)
      obtain ⟨δ, hδ, hδ_spec⟩ := hχ_at
      refine ⟨δ, hδ, fun y hy => ?_⟩
      rw [hφx, Real.dist_eq, sub_zero]
      by_cases hyb : ‖y‖ ≤ ((k + 2 : ℕ) : ℝ)
      · simp only [φ, hyb, ↓reduceDIte, abs_mul]
        have h1 : |χ k y| < ε / (max B 0 + 1) := by
          have := hδ_spec hy; rwa [hχx, Real.dist_eq, sub_zero] at this
        have h2 : |seq k n ⟨y, by simpa [Metric.mem_closedBall, dist_zero_right] using hyb⟩| ≤ max B 0 :=
          (hB _ trivial).trans (le_max_left _ _)
        calc |χ k y| * |seq k n _| ≤ |χ k y| * max B 0 := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
          _ < (ε / (max B 0 + 1)) * (max B 0 + 1) := by
              have hlt1 : |χ k y| ≤ ε / (max B 0 + 1) := h1.le
              have hnn : 0 ≤ max B 0 := le_max_right _ _
              nlinarith [div_pos hε (by linarith : (0 : ℝ) < max B 0 + 1)]
          _ = ε := by field_simp [(by linarith [le_max_right B 0] : max B 0 + 1 ≠ 0)]
      · dsimp only [φ]; rw [dif_neg hyb, abs_zero]; exact hε
  have hφ_cs : ∀ k n : ℕ, HasCompactSupport (φ k n) := fun k n =>
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ((k + 2 : ℕ) : ℝ)) fun x hx => by
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt; push Not at hgt
      exact hx (by dsimp only [φ]; rw [dif_neg (not_le.mpr hgt)])
  -- The countable map Φ : K_tb → (ℕ × ℕ → ℝ) induces the exact topology of K_tb!
  let Φ : K_tb → (ℕ × ℕ → ℝ) := fun X p => CountingMeasure.testEval (φ p.1 p.2) X.1
  have hΦ_cont : Continuous Φ :=
    continuous_pi fun p => (continuous_testEval (hφ_cont p.1 p.2) (hφ_cs p.1 p.2)).comp continuous_subtype_val
  have hΦ_inj : Function.Injective Φ := by
    intro X Y hXY
    apply Subtype.ext; apply CountingMeasure.ext; ext x
    obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
    let F := X.1.window ((k + 2 : ℕ) : ℝ) ∪ Y.1.window ((k + 2 : ℕ) : ℝ)
    obtain ⟨b, hb_le, hb_zero⟩ := exists_isolating_bump x F
      (rMax := (((k + 1 : ℕ) : ℝ) - ‖x‖) / 2) (by push_cast; linarith)
    -- b is supported in closedBall 0 (k + 1), where χ k = 1!
    have hb_supp : ∀ y : E4, ((k + 1 : ℕ) : ℝ) ≤ ‖y‖ → b y = 0 := fun y hy => by
      by_contra h0
      have hmem : y ∈ Metric.closedBall x b.rOut := by
        have := subset_tsupport _ h0; rwa [b.tsupport_eq] at this
      rw [Metric.mem_closedBall, dist_eq_norm] at hmem
      have : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by have := norm_add_le (y - x) x; simpa using this
      push_cast at hb_le hy; linarith
    have hb_eq_X : CountingMeasure.testEval b X.1 = (X.1.mult x : ℝ) := by
      rw [testEval_eq_sum_window X.1 (R := ((k + 2 : ℕ) : ℝ))
        (fun y hy => hb_supp y (by push_cast at hy ⊢; linarith))]
      by_cases hm : X.1.mult x = 0
      · rw [hm, Nat.cast_zero]
        refine Finset.sum_eq_zero fun y hy => ?_
        by_cases hyx : y = x
        · subst hyx; simp [hm]
        · simp [hb_zero y (Finset.mem_union_left _ hy) hyx]
      · have hxW : x ∈ X.1.window ((k + 2 : ℕ) : ℝ) :=
          (X.1.finite_support _).mem_toFinset.mpr ⟨by push_cast; linarith, hm⟩
        rw [Finset.sum_eq_single x]
        · simp [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]
        · intro y hy hyx; simp [hb_zero y (Finset.mem_union_left _ hy) hyx]
        · intro h; exact (h hxW).elim
    have hb_eq_Y : CountingMeasure.testEval b Y.1 = (Y.1.mult x : ℝ) := by
      rw [testEval_eq_sum_window Y.1 (R := ((k + 2 : ℕ) : ℝ))
        (fun y hy => hb_supp y (by push_cast at hy ⊢; linarith))]
      by_cases hm : Y.1.mult x = 0
      · rw [hm, Nat.cast_zero]
        refine Finset.sum_eq_zero fun y hy => ?_
        by_cases hyx : y = x
        · subst hyx; simp [hm]
        · simp [hb_zero y (Finset.mem_union_right _ hy) hyx]
      · have hxW : x ∈ Y.1.window ((k + 2 : ℕ) : ℝ) :=
          (Y.1.finite_support _).mem_toFinset.mpr ⟨by push_cast; linarith, hm⟩
        rw [Finset.sum_eq_single x]
        · simp [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]
        · intro y hy hyx; simp [hb_zero y (Finset.mem_union_right _ hy) hyx]
        · intro h; exact (h hxW).elim
    -- Approximate b on closedBall 0 (k + 2) within ε = 1 / (4 * (M_bound k + 1)) by seq k n!
    let bC : C(Metric.closedBall (0 : E4) ((k + 2 : ℕ) : ℝ), ℝ) :=
      ⟨fun y => b y.1, b.continuous.comp continuous_subtype_val⟩
    let δ : ℝ := 1 / (4 * ((M_bound k : ℝ) + 1))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := Metric.mem_closure_iff.mp (hseq_dense k bC) δ hδ
    have hpt_close : ∀ y : E4, |b y - φ k n y| ≤ δ := fun y => by
      by_cases hyb : ‖y‖ ≤ ((k + 2 : ℕ) : ℝ)
      · have hdist_n : |b y - seq k n ⟨y, by simpa [Metric.mem_closedBall, dist_zero_right] using hyb⟩| ≤ δ := by
          have h1 := ContinuousMap.dist_apply_le_dist (f := bC) (g := seq k n)
            ⟨y, by simpa [Metric.mem_closedBall, dist_zero_right] using hyb⟩
          rw [Real.dist_eq] at h1
          exact h1.trans hn.le
        have hb_mul : b y = χ k y * b y := by
          by_cases h1 : ‖y‖ ≤ ((k + 1 : ℕ) : ℝ)
          · rw [(χ k).one_of_mem_closedBall (by simpa [Metric.mem_closedBall, dist_zero_right, χ] using h1), one_mul]
          · push Not at h1; simp [hb_supp y h1.le]
        simp only [φ, hyb, ↓reduceDIte]
        rw [hb_mul, ← mul_sub, abs_mul, abs_of_nonneg ((χ k).nonneg' y)]
        have hχ1 : χ k y ≤ 1 := (χ k).le_one
        calc χ k y * |b y - seq k n _| ≤ 1 * |b y - seq k n _| := mul_le_mul_of_nonneg_right hχ1 (abs_nonneg _)
          _ ≤ δ := by simpa using hdist_n
      · push Not at hyb
        simp only [φ, not_le.mpr hyb, ↓reduceDIte, hb_supp y (by push_cast at hyb ⊢; linarith), sub_self, abs_zero]
        exact hδ.le
    have hdiff_Z : ∀ Z : K_tb, |CountingMeasure.testEval b Z.1 - CountingMeasure.testEval (φ k n) Z.1| ≤ 1 / 4 := fun Z => by
      have hsupp_diff : ∀ y : E4, ((k + 2 : ℕ) : ℝ) ≤ ‖y‖ → b y - φ k n y = 0 := fun y hy => by
        have h1 : b y = 0 := hb_supp y (by push_cast at hy ⊢; linarith)
        have h2 : φ k n y = 0 := by
          dsimp only [φ]
          split_ifs with hle
          · have hχ0 : χ k y = 0 := by
              by_contra h0
              have hm : y ∈ Metric.ball (0 : E4) (χ k).rOut := by rw [← (χ k).support_eq]; exact h0
              simp [Metric.mem_ball, dist_zero_right, χ] at hm; push_cast at hy; linarith
            simp [hχ0]
          · rfl
        simp [h1, h2]
      rw [testEval_eq_sum_window Z.1 (R := ((k + 2 : ℕ) : ℝ))
            (fun y hy => hb_supp y (by push_cast at hy ⊢; linarith)),
          testEval_eq_sum_window Z.1 (R := ((k + 2 : ℕ) : ℝ))
            (fun y hy => by
              have h1 := hsupp_diff y hy; have h2 := hb_supp y (by push_cast at hy ⊢; linarith); linarith),
          ← Finset.sum_sub_distrib]
      calc |∑ y ∈ Z.1.window ((k + 2 : ℕ) : ℝ), ((Z.1.mult y : ℝ) * b y - (Z.1.mult y : ℝ) * φ k n y)|
          ≤ ∑ y ∈ Z.1.window ((k + 2 : ℕ) : ℝ), |(Z.1.mult y : ℝ) * (b y - φ k n y)| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
            refine Finset.sum_congr rfl fun y _ => by ring_nf
        _ ≤ ∑ y ∈ Z.1.window ((k + 2 : ℕ) : ℝ), (Z.1.mult y : ℝ) * δ := by
            refine Finset.sum_le_sum fun y _ => ?_
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            exact mul_le_mul_of_nonneg_left (hpt_close y) (Nat.cast_nonneg _)
        _ = (∑ y ∈ Z.1.window ((k + 2 : ℕ) : ℝ), (Z.1.mult y : ℝ)) * δ := (Finset.sum_mul _ _ _).symm
        _ ≤ (M_bound k : ℝ) * δ := by
            refine mul_le_mul_of_nonneg_right ?_ hδ.le
            have hbc : ∑ y ∈ Z.1.window ((k + 2 : ℕ) : ℝ), (Z.1.mult y : ℝ) = (Z.1.ballCount 0 ((k + 2 : ℕ) : ℝ) : ℝ) := by
              unfold CountingMeasure.ballCount
              simp only [norm_zero, zero_add, dist_zero_right, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
              refine Finset.sum_congr rfl fun y hy => ?_
              rw [if_pos ((Z.1.finite_support _).mem_toFinset.mp hy).1]
            rw [hbc]; exact_mod_cast ballCount_le_M_bound Z.2 k
        _ ≤ 1 / 4 := by
            dsimp only [δ]
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
            linarith
    have hΦeq : CountingMeasure.testEval (φ k n) X.1 = CountingMeasure.testEval (φ k n) Y.1 :=
      congrFun hXY (k, n)
    have hdiff_XY : |(X.1.mult x : ℝ) - (Y.1.mult x : ℝ)| ≤ 1 / 2 := by
      rw [← hb_eq_X, ← hb_eq_Y]
      calc |CountingMeasure.testEval b X.1 - CountingMeasure.testEval b Y.1|
          = |(CountingMeasure.testEval b X.1 - CountingMeasure.testEval (φ k n) X.1) -
             (CountingMeasure.testEval b Y.1 - CountingMeasure.testEval (φ k n) Y.1)| := by
            rw [hΦeq]; ring_nf
        _ ≤ |CountingMeasure.testEval b X.1 - CountingMeasure.testEval (φ k n) X.1| +
            |CountingMeasure.testEval b Y.1 - CountingMeasure.testEval (φ k n) Y.1| := abs_sub _ _
        _ ≤ 1 / 4 + 1 / 4 := add_le_add (hdiff_Z X) (hdiff_Z Y)
        _ = 1 / 2 := by norm_num
    have h1 := (abs_le.mp hdiff_XY).1
    have h2 := (abs_le.mp hdiff_XY).2
    have hle1 : X.1.mult x ≤ Y.1.mult x := by
      by_contra hgt; push Not at hgt
      have : (Y.1.mult x : ℝ) + 1 ≤ (X.1.mult x : ℝ) := by exact_mod_cast hgt
      linarith
    have hle2 : Y.1.mult x ≤ X.1.mult x := by
      by_contra hgt; push Not at hgt
      have : (X.1.mult x : ℝ) + 1 ≤ (Y.1.mult x : ℝ) := by exact_mod_cast hgt
      linarith
    omega
  -- Continuous bijection from compact K_tb to Hausdorff (ℕ × ℕ → ℝ) is a closed embedding!
  have hEmb : Topology.IsInducing Φ := (hΦ_cont.isClosedEmbedding hΦ_inj).isInducing
  exact hEmb.secondCountableTopology

/-! ### Section 3: Uniform Schwartz tail bound on `K_tb`, closedness of `K_gap` and `K_C` -/

/-- Uniform rapid-decay tail bound for any `X ∈ K_tb` and any function `g` satisfying
`(1 + ‖x‖)^6 * ‖g x‖ ≤ K`. -/
private lemma uniform_tail_K_tb {E : Type*} [NormedAddCommGroup E]
    {g : E4 → E} {K : ℝ} (hK : 0 ≤ K) (hdec : ∀ x : E4, (1 + ‖x‖) ^ 6 * ‖g x‖ ≤ K) :
    ∃ C_tail : ℝ, 0 ≤ C_tail ∧ ∀ (X : CountingMeasure), X ∈ K_tb →
      Summable (fun x : E4 => (X.mult x : ℝ) * ‖g x‖) ∧
      ∀ R : ℝ, 1 ≤ R →
        (∑' x : E4, if R ≤ ‖x‖ then (X.mult x : ℝ) * ‖g x‖ else 0) ≤ C_tail / R ^ 2 := by
  let C_tail : ℝ := 2 * ((C₀ : ℝ) * 15 ^ 4 * K)
  refine ⟨C_tail, by positivity, fun X hX => ?_⟩
  have hdyad : ∀ (R : ℝ), 1 ≤ R → ∀ k : ℕ,
      let Fk := (X.window ((2 : ℝ) ^ (k + 1) * R)).filter (fun x => (2 : ℝ) ^ k * R ≤ ‖x‖)
      ∑ x ∈ Fk, (X.mult x : ℝ) * ‖g x‖ ≤ ((C₀ : ℝ) * 15 ^ 4 * K / R ^ 2) * (1 / 4 : ℝ) ^ k := by
    intro R hR k Fk
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have h2k_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hR_pos : 0 < R := by linarith
    have h1 : ∑ x ∈ Fk, (X.mult x : ℝ) * ‖g x‖ ≤
        (∑ x ∈ Fk, (X.mult x : ℝ)) * (K / ((2 : ℝ) ^ k * R) ^ 6) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hge : (2 : ℝ) ^ k * R ≤ ‖x‖ := (Finset.mem_filter.mp hx).2
      have hpow : ((2 : ℝ) ^ k * R) ^ 6 ≤ (1 + ‖x‖) ^ 6 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 6
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans (hdec x)
    have hcnt : ∑ x ∈ Fk, (X.mult x : ℝ) ≤ (C₀ : ℝ) * (15 * ((2 : ℝ) ^ k * R)) ^ 4 := by
      have hbc : ∑ x ∈ Fk, (X.mult x : ℝ) ≤ (X.ballCount 0 ((2 : ℝ) ^ (k + 1) * R) : ℝ) := by
        unfold CountingMeasure.ballCount
        simp only [norm_zero, zero_add, dist_zero_right, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun x hx => ?_
        rw [if_pos ((X.finite_support _).mem_toFinset.mp hx).1]
        split_ifs
        · exact le_rfl
        · exact Nat.cast_nonneg _
      have hpoly := ballCount_le_poly hX (by positivity : 0 ≤ (2 : ℝ) ^ (k + 1) * R)
      have hlin : 4 * ((2 : ℝ) ^ (k + 1) * R) + 7 ≤ 15 * ((2 : ℝ) ^ k * R) := by
        rw [pow_succ]; nlinarith
      exact hbc.trans (hpoly.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hlin 4) (Nat.cast_nonneg _)))
    calc ∑ x ∈ Fk, (X.mult x : ℝ) * ‖g x‖
        ≤ (C₀ : ℝ) * (15 * ((2 : ℝ) ^ k * R)) ^ 4 * (K / ((2 : ℝ) ^ k * R) ^ 6) :=
          h1.trans (mul_le_mul_of_nonneg_right hcnt (by positivity))
      _ = ((C₀ : ℝ) * 15 ^ 4 * K / R ^ 2) * (1 / 4 : ℝ) ^ k := by
          rw [mul_pow, mul_pow, mul_pow]
          have h4k : (1 / 4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 4 / ((2 : ℝ) ^ k) ^ 6 := by
            have h4 : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
              rw [← pow_mul, mul_comm, pow_mul]; norm_num
            rw [one_div, inv_pow, h4]
            field_simp [h2k_pos.ne']
          rw [h4k]
          field_simp [hR_pos.ne', h2k_pos.ne']
  -- Summability of tail for any R ≥ 1 (and hence full sum via finite ball + tail at R = 1!)
  have htail_bd : ∀ R : ℝ, 1 ≤ R →
      Summable (fun x : E4 => if R ≤ ‖x‖ then (X.mult x : ℝ) * ‖g x‖ else 0) ∧
      (∑' x : E4, if R ≤ ‖x‖ then (X.mult x : ℝ) * ‖g x‖ else 0) ≤ C_tail / R ^ 2 := by
    intro R hR
    have hfin_le : ∀ G : Finset E4,
        (∑ x ∈ G, if R ≤ ‖x‖ then (X.mult x : ℝ) * ‖g x‖ else 0) ≤ C_tail / R ^ 2 := by
      intro G
      have hK_ex : ∃ N : ℕ, ∀ x ∈ G, ‖x‖ < (2 : ℝ) ^ N * R := by
        by_cases hG : G.Nonempty
        · obtain ⟨x₀, _, hx₀⟩ := G.exists_max_image (fun x => ‖x‖) hG
          obtain ⟨N, hN⟩ := exists_nat_gt (‖x₀‖ / R)
          refine ⟨N, fun x hx => ?_⟩
          have h1 : ‖x‖ ≤ ‖x₀‖ := hx₀ x hx
          have h2 : ‖x₀‖ < (N : ℝ) * R := (div_lt_iff₀ (by linarith)).mp hN
          have h3 : (N : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
          nlinarith
        · rw [Finset.not_nonempty_iff_eq_empty] at hG
          exact ⟨0, fun x hx => (Finset.notMem_empty x (hG ▸ hx)).elim⟩
      obtain ⟨N, hN⟩ := hK_ex
      let Fk : ℕ → Finset E4 := fun k =>
        (X.window ((2 : ℝ) ^ (k + 1) * R)).filter (fun x => (2 : ℝ) ^ k * R ≤ ‖x‖)
      have hGsub : G.filter (fun x => R ≤ ‖x‖ ∧ X.mult x ≠ 0) ⊆ (Finset.range N).biUnion Fk := by
        intro x hx
        have ⟨hxG, hxR, hxne⟩ := Finset.mem_filter.mp hx
        have hxltN := hN x hxG
        have hex : ∃ k : ℕ, ‖x‖ < (2 : ℝ) ^ (k + 1) * R := ⟨N, by
          have : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (N + 1) := by
            rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) N]
          nlinarith⟩
        let k := Nat.find hex
        have hk_lt : ‖x‖ < (2 : ℝ) ^ (k + 1) * R := Nat.find_spec hex
        have hk_ge : (2 : ℝ) ^ k * R ≤ ‖x‖ := by
          rcases hk_def : k with _ | k'
          · simpa using hxR
          · exact not_lt.mp (Nat.find_min hex (show k' < Nat.find hex by omega))
        have hk_ltN : k < N := by
          by_contra hge; push Not at hge
          have : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hge
          nlinarith
        exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_ltN,
          Finset.mem_filter.mpr ⟨(X.finite_support _).mem_toFinset.mpr ⟨hk_lt, hxne⟩, hk_ge⟩⟩
      let term : E4 → ℝ := fun x => (X.mult x : ℝ) * ‖g x‖
      have hnn : ∀ x : E4, 0 ≤ term x := fun _ => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
      have hG_eq : (∑ x ∈ G, if R ≤ ‖x‖ then term x else 0) =
          ∑ x ∈ G.filter (fun x => R ≤ ‖x‖ ∧ X.mult x ≠ 0), term x := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => by
          by_cases h1 : R ≤ ‖x‖ <;> by_cases h2 : X.mult x = 0 <;> simp [term, h1, h2]
      rw [hG_eq]
      have hbi_le : ∀ s : Finset ℕ, ∑ x ∈ s.biUnion Fk, term x ≤ ∑ k ∈ s, ∑ x ∈ Fk k, term x := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert ha]
          have hu : ∑ x ∈ Fk a ∪ s.biUnion Fk, term x ≤
              (∑ x ∈ Fk a, term x) + ∑ x ∈ s.biUnion Fk, term x := by
            have h := Finset.sum_union_inter (s₁ := Fk a) (s₂ := s.biUnion Fk) (f := term)
            have h0 : 0 ≤ ∑ x ∈ Fk a ∩ s.biUnion Fk, term x := Finset.sum_nonneg fun x _ => hnn x
            linarith
          exact hu.trans (add_le_add le_rfl ih)
      calc ∑ x ∈ G.filter (fun x => R ≤ ‖x‖ ∧ X.mult x ≠ 0), term x
          ≤ ∑ x ∈ (Finset.range N).biUnion Fk, term x :=
            Finset.sum_le_sum_of_subset_of_nonneg hGsub fun x _ _ => hnn x
        _ ≤ ∑ k ∈ Finset.range N, ∑ x ∈ Fk k, term x := hbi_le (Finset.range N)
        _ ≤ ∑ k ∈ Finset.range N, ((C₀ : ℝ) * 15 ^ 4 * K / R ^ 2) * (1 / 4 : ℝ) ^ k :=
            Finset.sum_le_sum fun k _ => hdyad R hR k
        _ = ((C₀ : ℝ) * 15 ^ 4 * K / R ^ 2) * ∑ k ∈ Finset.range N, (1 / 4 : ℝ) ^ k :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ ((C₀ : ℝ) * 15 ^ 4 * K / R ^ 2) * 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
            have hdiv : ((1 / 4 : ℝ) ^ N - 1) / (1 / 4 - 1) = (4 / 3) * (1 - (1 / 4 : ℝ) ^ N) := by ring
            have hnn4 : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ N := by positivity
            linarith
        _ = C_tail / R ^ 2 := by dsimp [C_tail]; ring
    have hs : Summable (fun x : E4 => if R ≤ ‖x‖ then (X.mult x : ℝ) * ‖g x‖ else 0) :=
      summable_of_sum_le (fun _ => by split_ifs <;> positivity) hfin_le
    exact ⟨hs, hs.tsum_le_of_sum_le hfin_le⟩
  refine ⟨?_, fun R hR => (htail_bd R hR).2⟩
  have h1 := (htail_bd 1 le_rfl).1
  have hfin : Summable (fun x : E4 => if ‖x‖ < 1 then (X.mult x : ℝ) * ‖g x‖ else 0) := by
    refine summable_of_ne_finset_zero (s := X.window 1) fun x hx => ?_
    by_cases hlt : ‖x‖ < 1
    · have hm : X.mult x = 0 := by
        by_contra hne; exact hx ((X.finite_support 1).mem_toFinset.mpr ⟨hlt, hne⟩)
      simp [hlt, hm]
    · simp [hlt]
  exact (hfin.add h1).congr fun x => by
    by_cases hlt : ‖x‖ < 1
    · simp [hlt, not_le.mpr hlt]
    · simp [hlt, le_of_not_gt hlt]

private def K_gap : Set CountingMeasure :=
  {X : CountingMeasure | X ∈ K_tb ∧ X.UnitGap}

private lemma isClosed_K_gap : IsClosed K_gap := by
  rw [← closure_subset_iff_isClosed]
  intro X₀ hX₀
  have hX₀_tb : X₀ ∈ K_tb := isClosed_K_tb.closure_subset (closure_mono (fun _ (h : _ ∈ K_gap) => h.1) hX₀)
  refine ⟨hX₀_tb, fun f hcs hball => ?_⟩
  -- Rapid decay of 𝓕 f
  obtain ⟨C0, hC0⟩ := (𝓕 f).decay' 0 0
  obtain ⟨C6, hC6⟩ := (𝓕 f).decay' 6 0
  let K : ℝ := 2 ^ 6 * (max C0 0 + max C6 0)
  have hdec : ∀ x : E4, (1 + ‖x‖) ^ 6 * ‖(𝓕 f) x‖ ≤ K := fun x => by
    have h0 : ‖(𝓕 f) x‖ ≤ max C0 0 := by
      have := hC0 x; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
      exact this.trans (le_max_left _ _)
    have h6 : ‖x‖ ^ 6 * ‖(𝓕 f) x‖ ≤ max C6 0 := by
      have := hC6 x; simp only [norm_iteratedFDeriv_zero] at this
      exact this.trans (le_max_left _ _)
    have hpow : (1 + ‖x‖) ^ 6 ≤ 2 ^ 6 * (1 + ‖x‖ ^ 6) := by
      have hmax : 1 + ‖x‖ ≤ 2 * max 1 ‖x‖ := by
        have := le_max_left (1 : ℝ) ‖x‖; have := le_max_right (1 : ℝ) ‖x‖; linarith
      calc (1 + ‖x‖) ^ 6 ≤ (2 * max 1 ‖x‖) ^ 6 := pow_le_pow_left₀ (by positivity) hmax 6
        _ = 2 ^ 6 * (max 1 ‖x‖) ^ 6 := mul_pow 2 _ 6
        _ ≤ 2 ^ 6 * (1 + ‖x‖ ^ 6) := by
            gcongr
            rcases le_total 1 ‖x‖ with h | h
            · rw [max_eq_right h]; linarith
            · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (norm_nonneg x) 6]
    calc (1 + ‖x‖) ^ 6 * ‖(𝓕 f) x‖
        ≤ 2 ^ 6 * (1 + ‖x‖ ^ 6) * ‖(𝓕 f) x‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ = 2 ^ 6 * (‖(𝓕 f) x‖ + ‖x‖ ^ 6 * ‖(𝓕 f) x‖) := by ring
      _ ≤ K := by dsimp [K]; gcongr
  obtain ⟨C_tail, hCt_nn, htail⟩ := uniform_tail_K_tb (by positivity : 0 ≤ K) hdec
  have hsum_X₀ : Summable (fun x : E4 => (X₀.mult x : ℂ) * (𝓕 f) x) := by
    refine Summable.of_norm ((htail X₀ hX₀_tb).1.congr fun x => ?_)
    rw [norm_mul, Complex.norm_natCast]
  suffices hts : (∑' x : E4, (X₀.mult x : ℂ) * (𝓕 f) x) = (1 / 2 : ℂ) * f 0 by
    rw [← hts]; exact hsum_X₀.hasSum
  apply eq_of_forall_dist_le
  intro ε hε
  obtain ⟨R, hR1, hR_tail⟩ : ∃ R : ℝ, 1 ≤ R ∧ C_tail / R ^ 2 < ε / 3 := by
    obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (3 * C_tail / ε))
    refine ⟨(N : ℝ), le_trans (le_max_left _ _) hN.le, ?_⟩
    have hN1 : 1 ≤ (N : ℝ) := le_trans (le_max_left _ _) hN.le
    have hN_gt : 3 * C_tail / ε < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
    have h1 : C_tail / (N : ℝ) ^ 2 ≤ C_tail / (N : ℝ) :=
      div_le_div_of_nonneg_left hCt_nn (by linarith) (by nlinarith)
    have h2 : C_tail / (N : ℝ) < ε / 3 := by
      rw [div_lt_iff₀ (by linarith)]
      have := (div_lt_iff₀ hε).mp hN_gt
      linarith
    linarith
  let χ : ContDiffBump (0 : E4) := ⟨R, R + 1, by linarith, by linarith⟩
  let gRe : E4 → ℝ := fun x => χ x * ((𝓕 f) x).re
  let gIm : E4 → ℝ := fun x => χ x * ((𝓕 f) x).im
  have hgRe_cont : Continuous gRe :=
    χ.continuous.mul (Complex.continuous_re.comp (𝓕 f).continuous)
  have hgIm_cont : Continuous gIm :=
    χ.continuous.mul (Complex.continuous_im.comp (𝓕 f).continuous)
  have hgRe_cs : HasCompactSupport gRe := χ.hasCompactSupport.mul_right
  have hgIm_cs : HasCompactSupport gIm := χ.hasCompactSupport.mul_right
  -- Open neighborhood of X₀ where testEval gRe and testEval gIm are within ε / 6
  let U : Set CountingMeasure :=
    (CountingMeasure.testEval gRe ⁻¹' Metric.ball (CountingMeasure.testEval gRe X₀) (ε / 6)) ∩
    (CountingMeasure.testEval gIm ⁻¹' Metric.ball (CountingMeasure.testEval gIm X₀) (ε / 6))
  have hU_open : IsOpen U :=
    (Metric.isOpen_ball.preimage (continuous_testEval hgRe_cont hgRe_cs)).inter
      (Metric.isOpen_ball.preimage (continuous_testEval hgIm_cont hgIm_cs))
  have hX₀_U : X₀ ∈ U := ⟨Metric.mem_ball_self (by linarith), Metric.mem_ball_self (by linarith)⟩
  obtain ⟨X, hX_U, hX_gap⟩ := mem_closure_iff.mp hX₀ U hU_open hX₀_U
  -- Compare tsum(X₀) with testEval(χ * 𝓕 f)(X₀), then with X, then with (1/2) * f 0!
  have htrunc_err : ∀ Z : CountingMeasure, Z ∈ K_tb →
      ‖(∑' x : E4, (Z.mult x : ℂ) * (𝓕 f) x) -
       (⟨CountingMeasure.testEval gRe Z, CountingMeasure.testEval gIm Z⟩ : ℂ)‖ ≤ C_tail / R ^ 2 := by
    intro Z hZ
    have hsumZ : Summable (fun x : E4 => (Z.mult x : ℂ) * (𝓕 f) x) :=
      Summable.of_norm ((htail Z hZ).1.congr fun x => by rw [norm_mul, Complex.norm_natCast])
    have hsumC : Summable (fun x : E4 => (Z.mult x : ℂ) * ((χ x : ℝ) : ℂ) * (𝓕 f) x) := by
      refine Summable.of_norm_bounded (htail Z hZ).1 fun x => ?_
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
        Real.norm_of_nonneg (χ.nonneg' x)]
      have h1 : χ x ≤ 1 := χ.le_one
      calc (Z.mult x : ℝ) * χ x * ‖(𝓕 f) x‖
          ≤ (Z.mult x : ℝ) * 1 * ‖(𝓕 f) x‖ := by gcongr
        _ = (Z.mult x : ℝ) * ‖(𝓕 f) x‖ := by ring
    have hpair : (⟨CountingMeasure.testEval gRe Z, CountingMeasure.testEval gIm Z⟩ : ℂ) =
        ∑' x : E4, (Z.mult x : ℂ) * ((χ x : ℝ) : ℂ) * (𝓕 f) x := by
      apply Complex.ext
      · rw [Complex.re_tsum hsumC]
        unfold CountingMeasure.testEval gRe
        exact tsum_congr fun x => by
          simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.natCast_re, Complex.natCast_im]
          ring
      · rw [Complex.im_tsum hsumC]
        unfold CountingMeasure.testEval gIm
        exact tsum_congr fun x => by
          simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.natCast_re, Complex.natCast_im]
          ring
    rw [hpair, ← hsumZ.tsum_sub hsumC]
    calc ‖∑' x : E4, ((Z.mult x : ℂ) * (𝓕 f) x - (Z.mult x : ℂ) * ((χ x : ℝ) : ℂ) * (𝓕 f) x)‖
        ≤ ∑' x : E4, ‖(Z.mult x : ℂ) * (𝓕 f) x - (Z.mult x : ℂ) * ((χ x : ℝ) : ℂ) * (𝓕 f) x‖ :=
          norm_tsum_le_tsum_norm (hsumZ.sub hsumC).norm
      _ ≤ ∑' x : E4, if R ≤ ‖x‖ then (Z.mult x : ℝ) * ‖(𝓕 f) x‖ else 0 := by
          refine Summable.tsum_le_tsum (fun x => ?_) (hsumZ.sub hsumC).norm ?_
          · have hfac : (Z.mult x : ℂ) * (𝓕 f) x - (Z.mult x : ℂ) * ((χ x : ℝ) : ℂ) * (𝓕 f) x =
                ((1 - χ x : ℝ) : ℂ) * ((Z.mult x : ℂ) * (𝓕 f) x) := by push_cast; ring
            rw [hfac, norm_mul, norm_mul, Complex.norm_real, Complex.norm_natCast]
            by_cases hlt : ‖x‖ < R
            · rw [if_neg (not_le.mpr hlt),
                χ.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, dist_zero_right, χ] using hlt.le)]
              simp
            · rw [if_pos (le_of_not_gt hlt), Real.norm_of_nonneg (by linarith [χ.le_one (x := x)])]
              have h1 : 1 - χ x ≤ 1 := by linarith [χ.nonneg' x]
              calc (1 - χ x) * ((Z.mult x : ℝ) * ‖(𝓕 f) x‖)
                  ≤ 1 * ((Z.mult x : ℝ) * ‖(𝓕 f) x‖) := by gcongr
                _ = (Z.mult x : ℝ) * ‖(𝓕 f) x‖ := one_mul _
          · exact (htail Z hZ).1.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
              (fun x => by split_ifs <;> [exact le_rfl; exact mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)])
      _ ≤ C_tail / R ^ 2 := (htail Z hZ).2 R hR1
  have hX_sum : (∑' x : E4, (X.mult x : ℂ) * (𝓕 f) x) = (1 / 2 : ℂ) * f 0 :=
    (hX_gap.2 f hcs hball).tsum_eq
  have hmid : ‖(⟨CountingMeasure.testEval gRe X₀, CountingMeasure.testEval gIm X₀⟩ : ℂ) -
      (⟨CountingMeasure.testEval gRe X, CountingMeasure.testEval gIm X⟩ : ℂ)‖ < ε / 3 := by
    have hre_d : |CountingMeasure.testEval gRe X₀ - CountingMeasure.testEval gRe X| < ε / 6 := by
      have := Metric.mem_ball.mp hX_U.1; rwa [dist_comm, Real.dist_eq] at this
    have him_d : |CountingMeasure.testEval gIm X₀ - CountingMeasure.testEval gIm X| < ε / 6 := by
      have := Metric.mem_ball.mp hX_U.2; rwa [dist_comm, Real.dist_eq] at this
    have hle := Complex.norm_le_abs_re_add_abs_im
      ((⟨CountingMeasure.testEval gRe X₀, CountingMeasure.testEval gIm X₀⟩ : ℂ) -
       (⟨CountingMeasure.testEval gRe X, CountingMeasure.testEval gIm X⟩ : ℂ))
    simp only [Complex.sub_re, Complex.sub_im] at hle
    linarith
  rw [dist_eq_norm, ← hX_sum]
  let A := ∑' x : E4, (X₀.mult x : ℂ) * (𝓕 f) x
  let B : ℂ := ⟨CountingMeasure.testEval gRe X₀, CountingMeasure.testEval gIm X₀⟩
  let C : ℂ := ⟨CountingMeasure.testEval gRe X, CountingMeasure.testEval gIm X⟩
  let D := ∑' x : E4, (X.mult x : ℂ) * (𝓕 f) x
  have h1 := htrunc_err X₀ hX₀_tb
  have h2 := htrunc_err X hX_gap.1
  have htri : ‖A - D‖ ≤ ‖A - B‖ + ‖B - C‖ + ‖C - D‖ := by
    calc ‖A - D‖ = ‖(A - B) + (B - C) + (C - D)‖ := by ring_nf
      _ ≤ ‖(A - B) + (B - C)‖ + ‖C - D‖ := norm_add_le _ _
      _ ≤ ‖A - B‖ + ‖B - C‖ + ‖C - D‖ := add_le_add (norm_add_le _ _) le_rfl
  rw [norm_sub_rev C D] at htri
  linarith

/-- The 24 roots of `D₄` as a concrete `Finset E4` of cardinality `24`. -/
private lemma d4Roots_card_ge_24 :
    ∃ R24 : Finset E4, R24.card = 24 ∧ ∀ r ∈ R24, r ∈ D4 ∧ ‖r‖ ^ 2 = 2 := by
  let box : Finset (Fin 4 → ℤ) :=
    Fintype.piFinset fun _ : Fin 4 => ({-1, 0, 1} : Finset ℤ)
  let Z24 : Finset (Fin 4 → ℤ) :=
    box.filter fun z => z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 = 2
  have hcard : Z24.card = 24 := by decide
  have hinj : Function.Injective intVec := by
    intro z₁ z₂ h; ext i
    have hi : (z₁ i : ℝ) = (z₂ i : ℝ) := congrArg (fun v : E4 => v i) h
    exact_mod_cast hi
  refine ⟨Z24.image intVec, by rw [Finset.card_image_of_injective _ hinj, hcard], fun r hr => ?_⟩
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hr
  have hsq : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 = 2 := (Finset.mem_filter.mp hz).2
  have heven : Even (∑ i : Fin 4, z i) := by
    have hmod : ∀ w ∈ Z24, (w 0 + w 1 + w 2 + w 3) % 2 = 0 := by decide
    rw [Fin.sum_univ_four]
    exact Int.even_iff.mpr (hmod z hz)
  refine ⟨⟨z, fun i => rfl, heven⟩, ?_⟩
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp only [intVec, Real.norm_eq_abs, sq_abs]
  exact_mod_cast hsq

private lemma d4_min_dist_sq {x y : E4} (hx : x ∈ D4) (hy : y ∈ D4) (hne : x ≠ y) :
    2 ≤ ‖x - y‖ ^ 2 := by
  obtain ⟨zx, hzx, hex⟩ := hx
  obtain ⟨zy, hzy, hey⟩ := hy
  let z : Fin 4 → ℤ := fun i => zx i - zy i
  have hze : Even (∑ i : Fin 4, z i) := by
    have hsub : (∑ i : Fin 4, z i) = (∑ i : Fin 4, zx i) - ∑ i : Fin 4, zy i := by
      simp [z, Finset.sum_sub_distrib]
    rw [hsub]; exact hex.sub hey
  have hnz : ∃ i : Fin 4, z i ≠ 0 := by
    by_contra hall; push Not at hall
    apply hne; ext i
    have : zx i = zy i := sub_eq_zero.mp (hall i)
    rw [hzx i, hzy i, this]
  have hsq_pos : 1 ≤ ∑ i : Fin 4, z i ^ 2 := by
    obtain ⟨i₀, hi₀⟩ := hnz
    have h1 : 1 ≤ z i₀ ^ 2 := by
      rcases lt_or_gt_of_ne hi₀ with h | h <;> nlinarith
    calc (1 : ℤ) ≤ z i₀ ^ 2 := h1
      _ ≤ ∑ i : Fin 4, z i ^ 2 :=
          Finset.single_le_sum (fun i _ => sq_nonneg (z i)) (Finset.mem_univ i₀)
  have hsq_even : Even (∑ i : Fin 4, z i ^ 2) := by
    obtain ⟨k, hk⟩ := hze
    have hpar : ∀ a : ℤ, Even (a ^ 2 - a) := fun a => by
      rcases Int.even_or_odd a with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨2 * m ^ 2 - m, by ring⟩
      · exact ⟨2 * m ^ 2 + m, by ring⟩
    have hdiff : Even ((∑ i : Fin 4, z i ^ 2) - ∑ i : Fin 4, z i) := by
      rw [Fin.sum_univ_four, Fin.sum_univ_four]
      obtain ⟨a0, h0⟩ := hpar (z 0); obtain ⟨a1, h1⟩ := hpar (z 1)
      obtain ⟨a2, h2⟩ := hpar (z 2); obtain ⟨a3, h3⟩ := hpar (z 3)
      exact ⟨a0 + a1 + a2 + a3, by linarith⟩
    obtain ⟨m, hm⟩ := hdiff
    exact ⟨m + k, by linarith⟩
  have hsq_ge2 : (2 : ℤ) ≤ ∑ i : Fin 4, z i ^ 2 := by
    obtain ⟨m, hm⟩ := hsq_even; omega
  have heq : ‖x - y‖ ^ 2 = ((∑ i : Fin 4, z i ^ 2 : ℤ) : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [PiLp.sub_apply, hzx, hzy, z, Real.norm_eq_abs, sq_abs]
    push_cast; ring
  rw [heq]; exact_mod_cast hsq_ge2

/-- **Closedness of the non-checkerboard unit-gap class `K_C`** via `RegularBall_OneBall`. -/
private def K_C : Set CountingMeasure :=
  {X : CountingMeasure | X ∈ K_gap ∧ ¬ X.IsRigidD4}

private lemma isClosed_K_C (hBall : RegularBall_OneBall) : IsClosed K_C := by
  obtain ⟨e, r, he, hr, hreg_rig⟩ := hBall
  -- Show K_Cᶜ ∩ K_gap = {X ∈ K_gap | X.IsRigidD4} is open relative to K_gap!
  rw [show K_C = K_gap ∩ {X : CountingMeasure | X.IsRigidD4}ᶜ from rfl]
  rw [← closure_subset_iff_isClosed]
  intro X₀ hX₀
  have hX₀_gap : X₀ ∈ K_gap := isClosed_K_gap.closure_subset (closure_mono (fun _ (h : _ ∈ K_gap ∩ _) => h.1) hX₀)
  refine ⟨hX₀_gap, ?_⟩
  intro hrig
  -- Construct an open vague neighborhood U of X₀ such that every X ∈ U ∩ K_gap satisfies RegularWindow X e r t!
  obtain ⟨O, t, hX₀_eq⟩ := hrig
  -- Choose δ > 0 small enough
  let e' : ℝ := min e (1 / 4)
  have he' : 0 < e' := lt_min he (by norm_num)
  have he'_le : e' ≤ e := min_le_left _ _
  let δ : ℝ := min (1 / 8) (e' / 12)
  have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ_le18 : δ ≤ 1 / 8 := min_le_left _ _
  have hδ_le : δ ≤ e' / 12 := min_le_right _ _
  have hsqrt2_gt : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq_lb : 2 - e ≤ (Real.sqrt 2 - δ) ^ 2 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [sq_nonneg δ]
  have hsq_ub : (Real.sqrt 2 + δ) ^ 2 ≤ 2 + e := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [sq_nonneg δ]
  let R_big : ℝ := ‖t‖ + r + Real.sqrt (max 0 (2 + e)) + 4
  have hR_big_pos : 0 < R_big := by positivity
  let F₀ : Finset E4 := X₀.window (R_big + 1)
  have hF₀_mult : ∀ p₀ ∈ F₀, X₀.mult p₀ = 1 := fun p₀ hp₀ => by
    have hne := ((X₀.finite_support _).mem_toFinset.mp hp₀).2
    rw [hX₀_eq] at hne ⊢
    simp only [CountingMeasure.translate, CountingMeasure.pushIso, CountingMeasure.d4] at hne ⊢
    split_ifs at hne ⊢ with h
    · rfl
    · exact (hne rfl).elim
  have hF₀_dist : ∀ p₀ ∈ F₀, ∀ q₀ ∈ F₀, p₀ ≠ q₀ → Real.sqrt 2 ≤ dist p₀ q₀ := by
    intro p₀ hp₀ q₀ hq₀ hne
    have hm1 := ((X₀.finite_support _).mem_toFinset.mp hp₀).2
    have hm2 := ((X₀.finite_support _).mem_toFinset.mp hq₀).2
    rw [hX₀_eq] at hm1 hm2
    simp only [CountingMeasure.translate, CountingMeasure.pushIso, CountingMeasure.d4] at hm1 hm2
    have hD1 : O.symm (p₀ - t) ∈ D4 := by by_contra h; exact hm1 (by rw [if_neg h])
    have hD2 : O.symm (q₀ - t) ∈ D4 := by by_contra h; exact hm2 (by rw [if_neg h])
    have hne' : O.symm (p₀ - t) ≠ O.symm (q₀ - t) := fun h =>
      hne (sub_left_injective (O.symm.injective h))
    have hsq := d4_min_dist_sq hD1 hD2 hne'
    have hnorm : ‖O.symm (p₀ - t) - O.symm (q₀ - t)‖ = dist p₀ q₀ := by
      rw [← map_sub, O.symm.norm_map, sub_sub_sub_cancel_right, dist_eq_norm]
    rw [hnorm] at hsq
    exact Real.sqrt_le_iff.mpr ⟨dist_nonneg, hsq⟩
  -- Compact set K_ann = closedBall 0 R_big \ ⋃ p₀ ∈ F₀, ball p₀ (δ / 2)
  let S_δ : Set E4 := ⋃ p₀ ∈ (F₀ : Set E4), Metric.ball p₀ (δ / 2)
  have hS_δ_open : IsOpen S_δ := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  let K_ann : Set E4 := Metric.closedBall (0 : E4) R_big \ S_δ
  have hK_ann_comp : IsCompact K_ann := (isCompact_closedBall 0 R_big).diff hS_δ_open
  -- Cover K_ann by finitely many balls of radius δ / 4 centered in K_ann
  obtain ⟨C_ann, hC_sub, hC_cov⟩ := hK_ann_comp.elim_nhds_subcover
    (fun c => Metric.ball c (δ / 4)) (fun c _ => Metric.ball_mem_nhds c (by linarith))
  -- Build bump ψ_c for each c ∈ C_ann (rIn = δ / 4, rOut = δ / 3)
  let ψ : E4 → ContDiffBump (0 : E4) := fun _ => ⟨δ / 4, δ / 3, by linarith, by linarith⟩
  let ψAt (c : E4) : ContDiffBump c := ⟨δ / 4, δ / 3, by linarith, by linarith⟩
  -- For every c ∈ C_ann, dist c q ≥ δ / 2 > δ / 3 for ALL q with X₀.mult q ≠ 0, so testEval (ψAt c) X₀ = 0!
  have hψ_zero : ∀ c ∈ C_ann, CountingMeasure.testEval (ψAt c) X₀ = 0 := by
    intro c hc
    have hcK : c ∈ K_ann := hC_sub c hc
    have hc_norm : ‖c‖ ≤ R_big := by simpa [Metric.mem_closedBall, dist_zero_right] using hcK.1
    unfold CountingMeasure.testEval
    have hfn0 : (fun q : E4 => (X₀.mult q : ℝ) * ψAt c q) = 0 := funext fun q => by
      by_cases hmq : X₀.mult q = 0
      · simp [hmq]
      · have hdist : δ / 3 < dist q c := by
          by_cases hqF : q ∈ F₀
          · have hnot : c ∉ Metric.ball q (δ / 2) := fun hm =>
              hcK.2 (Set.mem_biUnion hqF hm)
            rw [Metric.mem_ball, not_lt, dist_comm] at hnot
            linarith
          · have hq_ge : R_big + 1 ≤ ‖q‖ := by
              by_contra hlt; push Not at hlt
              exact hqF ((X₀.finite_support _).mem_toFinset.mpr ⟨hlt, hmq⟩)
            have htri : ‖q‖ ≤ ‖q - c‖ + ‖c‖ := by have := norm_add_le (q - c) c; simpa using this
            rw [dist_eq_norm]; linarith
        have hb0 : ψAt c q = 0 := by
          by_contra h0
          have hm : q ∈ Metric.closedBall c (ψAt c).rOut := by
            have := subset_tsupport _ h0; rwa [(ψAt c).tsupport_eq] at this
          rw [Metric.mem_closedBall] at hm
          change dist q c ≤ δ / 3 at hm; linarith
        simp [hb0]
    exact (tsum_congr fun q => congrFun hfn0 q).trans tsum_zero
  -- Build bump φAt p₀ for each p₀ ∈ F₀ (rIn = δ / 2, rOut = δ)
  let φAt (p₀ : E4) : ContDiffBump p₀ := ⟨δ / 2, δ, by linarith, by linarith⟩
  have hφ_one : ∀ p₀ ∈ F₀, ‖p₀‖ ≤ R_big - 1 → CountingMeasure.testEval (φAt p₀) X₀ = 1 := by
    intro p₀ hp₀ hp₀_norm
    have hsupp : ∀ q : E4, R_big + 1 ≤ ‖q‖ → φAt p₀ q = 0 := fun q hq => by
      by_contra h0
      have hm : q ∈ Metric.closedBall p₀ (φAt p₀).rOut := by
        have := subset_tsupport _ h0; rwa [(φAt p₀).tsupport_eq] at this
      rw [Metric.mem_closedBall, dist_eq_norm] at hm
      have : ‖q‖ ≤ ‖q - p₀‖ + ‖p₀‖ := by have := norm_add_le (q - p₀) p₀; simpa using this
      change ‖q - p₀‖ ≤ δ at hm; linarith
    rw [testEval_eq_sum_window X₀ hsupp]
    rw [Finset.sum_eq_single p₀]
    · rw [hF₀_mult p₀ hp₀, (φAt p₀).one_of_mem_closedBall (Metric.mem_closedBall_self (φAt p₀).rIn_pos.le)]
      norm_num
    · intro q hq hne
      have hd : Real.sqrt 2 ≤ dist q p₀ := by rw [dist_comm]; exact hF₀_dist p₀ hp₀ q hq hne.symm
      have hb0 : φAt p₀ q = 0 := by
        by_contra h0
        have hm : q ∈ Metric.closedBall p₀ (φAt p₀).rOut := by
          have := subset_tsupport _ h0; rwa [(φAt p₀).tsupport_eq] at this
        rw [Metric.mem_closedBall] at hm
        change dist q p₀ ≤ δ at hm; linarith
      simp [hb0]
    · intro h; exact (h hp₀).elim
  -- Define open neighborhood U of X₀
  let F₀_in := F₀.filter fun p₀ => ‖p₀‖ ≤ R_big - 1
  let U1 : Set CountingMeasure := ⋂ c ∈ C_ann,
    CountingMeasure.testEval (ψAt c) ⁻¹' Metric.ball 0 (1 / 2)
  let U2 : Set CountingMeasure := ⋂ p₀ ∈ F₀_in,
    CountingMeasure.testEval (φAt p₀) ⁻¹' Metric.ball 1 (1 / 2)
  have hU_open : IsOpen (U1 ∩ U2) :=
    (isOpen_biInter_finset fun c _ =>
      Metric.isOpen_ball.preimage (continuous_testEval (ψAt c).continuous (ψAt c).hasCompactSupport)).inter
    (isOpen_biInter_finset fun p₀ _ =>
      Metric.isOpen_ball.preimage (continuous_testEval (φAt p₀).continuous (φAt p₀).hasCompactSupport))
  have hX₀_U : X₀ ∈ U1 ∩ U2 := by
    refine ⟨Set.mem_iInter₂.mpr fun c hc => ?_, Set.mem_iInter₂.mpr fun p₀ hp₀ => ?_⟩
    · simp only [Set.mem_preimage, hψ_zero c hc, Metric.mem_ball, dist_self]; norm_num
    · simp only [Set.mem_preimage, hφ_one p₀ (Finset.mem_filter.mp hp₀).1 (Finset.mem_filter.mp hp₀).2,
        Metric.mem_ball, dist_self]; norm_num
  -- Since X₀ ∈ closure K_C, pick X ∈ (U1 ∩ U2) ∩ K_C!
  obtain ⟨X, ⟨hXU1, hXU2⟩, hXK_C⟩ := mem_closure_iff.mp hX₀ (U1 ∩ U2) hU_open hX₀_U
  -- Show X has ZERO points in K_ann!
  have hX_no_ann : ∀ q : E4, q ∈ K_ann → X.mult q = 0 := by
    intro q hq
    obtain ⟨c, hcC, hqc⟩ := Set.mem_iUnion₂.mp (hC_cov hq)
    have hlt : CountingMeasure.testEval (ψAt c) X < 1 / 2 := by
      have hm := Metric.mem_ball.mp (Set.mem_iInter₂.mp hXU1 c hcC)
      rw [Real.dist_eq, sub_zero] at hm
      exact (abs_lt.mp hm).2
    have hsum : Summable (fun y : E4 => (X.mult y : ℝ) * ψAt c y) := by
      refine summable_of_ne_finset_zero (s := X.window (‖c‖ + 1)) fun y hy => ?_
      by_cases hlt1 : ‖y‖ < ‖c‖ + 1
      · have hm : X.mult y = 0 := by
          by_contra hne; exact hy ((X.finite_support _).mem_toFinset.mpr ⟨hlt1, hne⟩)
        simp [hm]
      · push Not at hlt1
        have hb0 : ψAt c y = 0 := by
          by_contra h0
          have hm : y ∈ Metric.closedBall c (ψAt c).rOut := by
            have := subset_tsupport _ h0; rwa [(ψAt c).tsupport_eq] at this
          rw [Metric.mem_closedBall, dist_eq_norm] at hm
          have : ‖y‖ ≤ ‖y - c‖ + ‖c‖ := by have := norm_add_le (y - c) c; simpa using this
          change ‖y - c‖ ≤ δ / 3 at hm; linarith
        simp [hb0]
    have hge : (X.mult q : ℝ) ≤ CountingMeasure.testEval (ψAt c) X := by
      have h1 := hsum.le_tsum q (fun y _ => mul_nonneg (Nat.cast_nonneg _) ((ψAt c).nonneg' y))
      have hq1 : ψAt c q = 1 := (ψAt c).one_of_mem_closedBall (Metric.ball_subset_closedBall hqc)
      simpa [CountingMeasure.testEval, hq1] using h1
    have : X.mult q < 1 := by
      have : (X.mult q : ℝ) < 1 := by linarith
      exact_mod_cast this
    omega
  -- Hence every point of X in closedBall 0 R_big lies in ball p₀ (δ / 2) for a unique p₀ ∈ F₀!
  have hX_near : ∀ q : E4, X.mult q ≠ 0 → ‖q‖ ≤ R_big → ∃ p₀ ∈ F₀, dist q p₀ < δ / 2 := by
    intro q hmq hqR
    have hnot : q ∉ K_ann := fun hk => hmq (hX_no_ann q hk)
    have hmemS : q ∈ S_δ := by
      by_contra hn; exact hnot ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hqR, hn⟩
    obtain ⟨p₀, hp₀, hqp₀⟩ := Set.mem_iUnion₂.mp hmemS
    exact ⟨p₀, hp₀, Metric.mem_ball.mp hqp₀⟩
  -- For every p₀ ∈ F₀_in, X has total multiplicity EXACTLY 1 in ball p₀ (δ / 2)!
  have hX_unique_ball : ∀ p₀ ∈ F₀_in,
      ∃ q : E4, dist q p₀ < δ / 2 ∧ X.mult q = 1 ∧
        ∀ q' : E4, X.mult q' ≠ 0 → dist q' p₀ < δ / 2 → q' = q := by
    intro p₀ hp₀
    have hp₀F : p₀ ∈ F₀ := (Finset.mem_filter.mp hp₀).1
    have hp₀_norm : ‖p₀‖ ≤ R_big - 1 := (Finset.mem_filter.mp hp₀).2
    have hsupp : ∀ q : E4, R_big ≤ ‖q‖ → φAt p₀ q = 0 := fun q hq => by
      by_contra h0
      have hm : q ∈ Metric.closedBall p₀ (φAt p₀).rOut := by
        have := subset_tsupport _ h0; rwa [(φAt p₀).tsupport_eq] at this
      rw [Metric.mem_closedBall, dist_eq_norm] at hm
      have : ‖q‖ ≤ ‖q - p₀‖ + ‖p₀‖ := by have := norm_add_le (q - p₀) p₀; simpa using this
      change ‖q - p₀‖ ≤ δ at hm; linarith
    have hsum_eq : CountingMeasure.testEval (φAt p₀) X =
        ∑ q ∈ (X.window R_big).filter (fun q => dist q p₀ < δ / 2), (X.mult q : ℝ) := by
      rw [testEval_eq_sum_window X hsupp, Finset.sum_filter]
      refine Finset.sum_congr rfl fun q hq => ?_
      split_ifs with hlt
      · rw [(φAt p₀).one_of_mem_closedBall (Metric.mem_closedBall.mpr hlt.le), mul_one]
      · -- q ∈ X.window R_big has ‖q‖ < R_big and X.mult q ≠ 0, so q ∈ ball p₁ (δ/2) for some p₁ ∈ F₀
        have ⟨hqlt, hqne⟩ := (X.finite_support _).mem_toFinset.mp hq
        obtain ⟨p₁, hp₁, hqp₁⟩ := hX_near q hqne hqlt.le
        have hne1 : p₁ ≠ p₀ := fun h => hlt (h ▸ hqp₁)
        have hd1 : Real.sqrt 2 ≤ dist p₁ p₀ := hF₀_dist p₁ hp₁ p₀ hp₀F hne1
        have hqp₀ : δ < dist q p₀ := by
          have htri := dist_triangle p₁ q p₀
          rw [dist_comm p₁ q] at htri; linarith
        have hb0 : φAt p₀ q = 0 := by
          by_contra h0
          have hm : q ∈ Metric.closedBall p₀ (φAt p₀).rOut := by
            have := subset_tsupport _ h0; rwa [(φAt p₀).tsupport_eq] at this
          rw [Metric.mem_closedBall] at hm
          change dist q p₀ ≤ δ at hm; linarith
        simp [hb0]
    have hclose : |CountingMeasure.testEval (φAt p₀) X - 1| < 1 / 2 := by
      have hm := Metric.mem_ball.mp (Set.mem_iInter₂.mp hXU2 p₀ hp₀)
      rwa [Real.dist_eq] at hm
    rw [hsum_eq, ← Nat.cast_sum] at hclose
    have hcard1 : ∑ q ∈ (X.window R_big).filter (fun q => dist q p₀ < δ / 2), X.mult q = 1 := by
      have h1 := (abs_lt.mp hclose).1
      have h2 := (abs_lt.mp hclose).2
      have hlt2 : ∑ q ∈ (X.window R_big).filter (fun q => dist q p₀ < δ / 2), X.mult q < 2 := by
        have : ((∑ q ∈ (X.window R_big).filter (fun q => dist q p₀ < δ / 2), X.mult q : ℕ) : ℝ) < 2 := by linarith
        exact_mod_cast this
      have hgt0 : 0 < ∑ q ∈ (X.window R_big).filter (fun q => dist q p₀ < δ / 2), X.mult q := by
        have : (0 : ℝ) < ((∑ q ∈ (X.window R_big).filter (fun q => dist q p₀ < δ / 2), X.mult q : ℕ) : ℝ) := by linarith
        exact_mod_cast this
      omega
    have hne : ((X.window R_big).filter (fun q => dist q p₀ < δ / 2)).Nonempty := by
      by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he; simp [he] at hcard1
    obtain ⟨q, hq⟩ := hne
    have hq_mult_pos : 1 ≤ X.mult q :=
      Nat.pos_of_ne_zero ((X.finite_support _).mem_toFinset.mp (Finset.mem_filter.mp hq).1).2
    have hq_mult_le : X.mult q ≤ 1 := by
      rw [← hcard1]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hq
    refine ⟨q, (Finset.mem_filter.mp hq).2, by omega, fun q' hq'ne hq'd => ?_⟩
    by_contra hq'q
    have hq'R : ‖q'‖ < R_big := by
      have : ‖q'‖ ≤ ‖q' - p₀‖ + ‖p₀‖ := by have := norm_add_le (q' - p₀) p₀; simpa using this
      rw [dist_eq_norm] at hq'd; linarith
    have hq'mem : q' ∈ (X.window R_big).filter (fun q => dist q p₀ < δ / 2) :=
      Finset.mem_filter.mpr ⟨(X.finite_support _).mem_toFinset.mpr ⟨hq'R, hq'ne⟩, hq'd⟩
    have hpair_le : X.mult q + X.mult q' ≤
        ∑ y ∈ (X.window R_big).filter (fun y => dist y p₀ < δ / 2), X.mult y := by
      have hsub : ({q, q'} : Finset E4) ⊆ (X.window R_big).filter (fun y => dist y p₀ < δ / 2) := by
        intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> assumption
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := X.mult) hsub fun _ _ _ => Nat.zero_le _
      rwa [Finset.sum_pair (Ne.symm hq'q)] at h1
    have hq'pos : 1 ≤ X.mult q' := Nat.pos_of_ne_zero hq'ne
    omega
  -- Verify RegularWindow X e r t!
  have hreg : RegularWindow X e r t := by
    intro p hmp hpt
    have hp_norm : ‖p‖ < ‖t‖ + r := by
      have : ‖p‖ ≤ ‖p - t‖ + ‖t‖ := by have := norm_add_le (p - t) t; simpa using this
      rw [dist_eq_norm] at hpt; linarith
    obtain ⟨p₀, hp₀F, hpp₀⟩ := hX_near p hmp (by dsimp [R_big]; linarith [Real.sqrt_nonneg (max 0 (2 + e))])
    have hp₀_norm : ‖p₀‖ ≤ ‖t‖ + r + δ / 2 := by
      have : ‖p₀‖ ≤ ‖p₀ - p‖ + ‖p‖ := by have := norm_add_le (p₀ - p) p; simpa using this
      rw [dist_comm, dist_eq_norm] at hpp₀; linarith
    have hp₀_in : p₀ ∈ F₀_in := Finset.mem_filter.mpr ⟨hp₀F, by dsimp [R_big]; linarith [Real.sqrt_nonneg (max 0 (2 + e))]⟩
    obtain ⟨q_u, hqu_d, hqu_m, hqu_uniq⟩ := hX_unique_ball p₀ hp₀_in
    have hp_eq_qu : p = q_u := hqu_uniq p hmp hpp₀
    refine ⟨hp_eq_qu ▸ hqu_m, ?_, ?_⟩
    · -- Every other site q ≠ p has dist p q ^ 2 ≥ 2 - e
      intro q hmq hqp
      by_cases hqR : ‖q‖ ≤ R_big
      · obtain ⟨q₀, hq₀F, hqq₀⟩ := hX_near q hmq hqR
        have hq₀p₀ : q₀ ≠ p₀ := fun h => hqp (hp_eq_qu.symm ▸ hqu_uniq q hmq (h ▸ hqq₀))
        have hd0 : Real.sqrt 2 ≤ dist p₀ q₀ := hF₀_dist p₀ hp₀F q₀ hq₀F hq₀p₀.symm
        have hd : Real.sqrt 2 - δ ≤ dist p q := by
          have h1 := dist_triangle p₀ p q
          have h2 := dist_triangle p₀ q q₀
          rw [dist_comm p₀ p] at h1
          linarith
        exact hsq_lb.trans (pow_le_pow_left₀ (by linarith) hd 2)
      · push Not at hqR
        have hd : Real.sqrt 2 ≤ dist p q := by
          have : ‖q‖ ≤ ‖q - p‖ + ‖p‖ := by have := norm_add_le (q - p) p; simpa using this
          rw [dist_comm, dist_eq_norm]; dsimp [R_big] at hqR; linarith [Real.sqrt_nonneg (max 0 (2 + e))]
        have hsq : 2 ≤ dist p q ^ 2 := by
          calc (2 : ℝ) = Real.sqrt 2 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
            _ ≤ dist p q ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hd 2
        linarith
    · -- At least 24 neighbors in dist p q ^ 2 ≤ 2 + e
      obtain ⟨R24, hR24_card, hR24_spec⟩ := d4Roots_card_ge_24
      -- Map each root v ∈ R24 to the unique point q(p₀ + O v) of X in ball (p₀ + O v) (δ / 2)!
      have hp₀_D4 : O.symm (p₀ - t) ∈ D4 := by
        have hm := ((X₀.finite_support _).mem_toFinset.mp hp₀F).2
        rw [hX₀_eq] at hm
        simp only [CountingMeasure.translate, CountingMeasure.pushIso, CountingMeasure.d4] at hm
        by_contra h; exact hm (by rw [if_neg h])
      have hroot_in : ∀ v ∈ R24, p₀ + O v ∈ F₀_in := fun v hv => by
        have ⟨hvD, hv2⟩ := hR24_spec v hv
        have hv_norm : ‖v‖ = Real.sqrt 2 := by
          rw [← Real.sqrt_sq (norm_nonneg v), hv2]
        have hnorm : ‖p₀ + O v‖ ≤ R_big - 1 := by
          calc ‖p₀ + O v‖ ≤ ‖p₀‖ + ‖O v‖ := norm_add_le _ _
            _ = ‖p₀‖ + Real.sqrt 2 := by rw [O.norm_map, hv_norm]
            _ ≤ R_big - 1 := by dsimp [R_big]; linarith [Real.sqrt_nonneg (max 0 (2 + e))]
        have hDsum : O.symm ((p₀ + O v) - t) ∈ D4 := by
          have heq : O.symm ((p₀ + O v) - t) = O.symm (p₀ - t) + v := by
            rw [add_sub_right_comm, map_add, O.symm_apply_apply]
          rw [heq]
          obtain ⟨z1, hz1, he1⟩ := hp₀_D4
          obtain ⟨z2, hz2, he2⟩ := hvD
          refine ⟨fun i => z1 i + z2 i, fun i => ?_, ?_⟩
          · change (O.symm (p₀ - t)) i + v i = ((z1 i + z2 i : ℤ) : ℝ)
            rw [hz1 i, hz2 i]; push_cast; rfl
          · rw [Finset.sum_add_distrib]; exact he1.add he2
        have hmult : X₀.mult (p₀ + O v) ≠ 0 := by
          rw [hX₀_eq]
          simp only [CountingMeasure.translate, CountingMeasure.pushIso, CountingMeasure.d4, hDsum, ↓reduceIte]
          exact one_ne_zero
        exact Finset.mem_filter.mpr
          ⟨(X₀.finite_support _).mem_toFinset.mpr ⟨by linarith, hmult⟩, hnorm⟩
      let pickQ : E4 → E4 := fun v =>
        if hv : v ∈ R24 then Classical.choose (hX_unique_ball (p₀ + O v) (hroot_in v hv)) else 0
      have hpick_spec : ∀ v ∈ R24,
          dist (pickQ v) (p₀ + O v) < δ / 2 ∧ X.mult (pickQ v) = 1 := fun v hv => by
        simp only [pickQ, hv, ↓reduceDIte]
        exact ⟨(Classical.choose_spec (hX_unique_ball (p₀ + O v) (hroot_in v hv))).1,
               (Classical.choose_spec (hX_unique_ball (p₀ + O v) (hroot_in v hv))).2.1⟩
      have hpick_inj : Set.InjOn pickQ (R24 : Set E4) := by
        intro v₁ hv₁ v₂ hv₂ heq
        by_contra hne
        have h1 := (hpick_spec v₁ hv₁).1
        have h2 := (hpick_spec v₂ hv₂).1
        rw [heq] at h1
        have hd : Real.sqrt 2 ≤ dist (p₀ + O v₁) (p₀ + O v₂) :=
          hF₀_dist _ (Finset.mem_filter.mp (hroot_in v₁ hv₁)).1
            _ (Finset.mem_filter.mp (hroot_in v₂ hv₂)).1 (fun h => hne (O.injective (add_left_cancel h)))
        have htri := dist_triangle (p₀ + O v₁) (pickQ v₂) (p₀ + O v₂)
        rw [dist_comm (p₀ + O v₁) (pickQ v₂)] at htri
        linarith
      let Q24 : Finset E4 := R24.image pickQ
      have hQ24_card : Q24.card = 24 := by
        rw [Finset.card_image_of_injOn hpick_inj, hR24_card]
      have hQ24_sub : Q24 ⊆ X.window (‖p‖ + Real.sqrt (max 0 (2 + e)) + 1) := by
        intro q hq
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
        have ⟨hqd, hqm⟩ := hpick_spec v hv
        have hv_norm : ‖v‖ = Real.sqrt 2 := by
          rw [← Real.sqrt_sq (norm_nonneg v), (hR24_spec v hv).2]
        have hdpq : dist p (pickQ v) ≤ Real.sqrt 2 + δ := by
          have hd_p0 : dist p₀ (p₀ + O v) = ‖O v‖ := by
            rw [dist_eq_norm, show p₀ - (p₀ + O v) = -O v by abel, norm_neg]
          calc dist p (pickQ v) ≤ dist p p₀ + dist p₀ (p₀ + O v) + dist (p₀ + O v) (pickQ v) :=
                (dist_triangle p (p₀ + O v) (pickQ v)).trans
                  (add_le_add (dist_triangle p p₀ (p₀ + O v)) le_rfl)
            _ = dist p p₀ + ‖O v‖ + dist (pickQ v) (p₀ + O v) := by
                rw [dist_comm (p₀ + O v), hd_p0]
            _ ≤ δ / 2 + Real.sqrt 2 + δ / 2 := by rw [O.norm_map, hv_norm]; linarith
            _ = Real.sqrt 2 + δ := by ring
        have hdpq_le : dist p (pickQ v) ≤ Real.sqrt (max 0 (2 + e)) := by
          rw [Real.le_sqrt (dist_nonneg) (le_max_left _ _)]
          exact (pow_le_pow_left₀ dist_nonneg hdpq 2).trans (hsq_ub.trans (le_max_right _ _))
        refine (X.finite_support _).mem_toFinset.mpr ⟨?_, by omega⟩
        have : ‖pickQ v‖ ≤ ‖pickQ v - p‖ + ‖p‖ := by have := norm_add_le (pickQ v - p) p; simpa using this
        rw [dist_comm, dist_eq_norm] at hdpq_le; linarith
      calc 24 = ∑ _q ∈ Q24, 1 := by simp [hQ24_card]
        _ ≤ ∑ q ∈ Q24, if q ≠ p ∧ dist p q ^ 2 ≤ 2 + e then X.mult q else 0 := by
            refine Finset.sum_le_sum fun q hq => ?_
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
            have ⟨hqd, hqm⟩ := hpick_spec v hv
            have hv_norm : ‖v‖ = Real.sqrt 2 := by
              rw [← Real.sqrt_sq (norm_nonneg v), (hR24_spec v hv).2]
            have hdpq : dist p (pickQ v) ≤ Real.sqrt 2 + δ := by
              have hd_p0 : dist p₀ (p₀ + O v) = ‖O v‖ := by
                rw [dist_eq_norm, show p₀ - (p₀ + O v) = -O v by abel, norm_neg]
              calc dist p (pickQ v) ≤ dist p p₀ + dist p₀ (p₀ + O v) + dist (p₀ + O v) (pickQ v) :=
                    (dist_triangle p (p₀ + O v) (pickQ v)).trans
                      (add_le_add (dist_triangle p p₀ (p₀ + O v)) le_rfl)
                _ = dist p p₀ + ‖O v‖ + dist (pickQ v) (p₀ + O v) := by
                    rw [dist_comm (p₀ + O v), hd_p0]
                _ ≤ δ / 2 + Real.sqrt 2 + δ / 2 := by rw [O.norm_map, hv_norm]; linarith
                _ = Real.sqrt 2 + δ := by ring
            have hne_p : pickQ v ≠ p := by
              intro heq
              rw [heq] at hqd
              have htri := dist_triangle p₀ p (p₀ + O v)
              rw [dist_comm p₀ p, dist_eq_norm, show p₀ - (p₀ + O v) = -O v by abel, norm_neg,
                O.norm_map, hv_norm] at htri
              linarith
            have hsq_le : dist p (pickQ v) ^ 2 ≤ 2 + e :=
              (pow_le_pow_left₀ dist_nonneg hdpq 2).trans hsq_ub
            simp [hne_p, hsq_le, hqm]
        _ ≤ ∑ q ∈ X.window (‖p‖ + Real.sqrt (max 0 (2 + e)) + 1),
              if q ≠ p ∧ dist p q ^ 2 ≤ 2 + e then X.mult q else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg hQ24_sub fun _ _ _ => Nat.zero_le _
  have hX_rig : X.IsRigidD4 :=
    hreg_rig X ⟨C₀, hXK_C.1.1⟩ hXK_C.1.2 ⟨t, hreg⟩
  exact hXK_C.2 hX_rig

/-! ### Section 4: Continuity of normalized autocorrelation functional on `K_tb` -/

/-- Normalized spatial weight `φ_std(p) = stdBump(p) / ∫ stdBump` (compactly supported in `B(0, 1)`). -/
private def φStd (p : E4) : ℝ :=
  (∫ u : E4, stdBump u ∂volume)⁻¹ * stdBump p

private lemma φStd_integral_one : ∫ p : E4, φStd p ∂volume = 1 := by
  have hint : Integrable (stdBump : E4 → ℝ) volume :=
    stdBump.continuous.integrable_of_hasCompactSupport stdBump.hasCompactSupport
  have hpos : 0 < ∫ u : E4, stdBump u ∂volume := by
    have hge : ∫ u in Metric.ball (0 : E4) stdBump.rIn, (1 : ℝ) ∂volume ≤ ∫ u : E4, stdBump u ∂volume := by
      calc ∫ u in Metric.ball (0 : E4) stdBump.rIn, (1 : ℝ) ∂volume
          = ∫ u in Metric.ball (0 : E4) stdBump.rIn, stdBump u ∂volume := by
              refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun u hu => ?_
              exact (stdBump.one_of_mem_closedBall (Metric.ball_subset_closedBall hu)).symm
        _ ≤ ∫ u : E4, stdBump u ∂volume :=
              setIntegral_le_integral hint (Eventually.of_forall stdBump.nonneg')
    rw [setIntegral_const, smul_eq_mul, mul_one] at hge
    have hbp : 0 < volume.real (Metric.ball (0 : E4) stdBump.rIn) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 stdBump.rIn_pos).ne' measure_ball_lt_top.ne
    linarith
  unfold φStd
  rw [integral_const_mul, inv_mul_cancel₀ hpos.ne']

private lemma φStd_nonneg (p : E4) : 0 ≤ φStd p := by
  have hnn : 0 ≤ ∫ u : E4, stdBump u ∂volume := integral_nonneg fun u => stdBump.nonneg' u
  exact mul_nonneg (inv_nonneg.mpr hnn) (stdBump.nonneg' p)

private lemma φStd_continuous : Continuous φStd :=
  continuous_const.mul stdBump.continuous

private lemma φStd_hasCompactSupport : HasCompactSupport φStd :=
  stdBump.hasCompactSupport.mul_left

private lemma φStd_zero_of_norm_ge_one {p : E4} (hp : 1 ≤ ‖p‖) : φStd p = 0 := by
  have h0 : stdBump p = 0 := by
    by_contra hne
    have hm : p ∈ Metric.closedBall (0 : E4) stdBump.rOut := by
      have := subset_tsupport _ hne; rwa [stdBump.tsupport_eq] at this
    rw [Metric.mem_closedBall, dist_zero_right] at hm
    change ‖p‖ ≤ 1 / 8 at hm; linarith
  simp [φStd, h0]

/-- For any real continuous rapid-decay function `g : E4 → ℝ` (`(1 + ‖x‖)^6 |g x| ≤ K`),
the Campbell pair-sum functional `X ↦ ∑' p, ∑' q, mult p * mult q * φStd p * g (p - q)` is
continuous on the compact space `K_tb`. -/
private lemma continuous_campbellFunctional_K_tb {g : E4 → ℝ} (hg : Continuous g)
    {K : ℝ} (hK : 0 ≤ K) (hdec : ∀ x : E4, (1 + ‖x‖) ^ 6 * |g x| ≤ K) :
    Continuous (fun X : K_tb =>
      ∑' p : E4, ∑' q : E4, (X.1.mult p : ℝ) * (X.1.mult q : ℝ) * φStd p * g (p - q)) := by
  -- Use uniform convergence of compactly supported truncations χ_N(q) * φStd(p) * g(p - q)!
  let Cφ : ℝ := (∫ u : E4, stdBump u ∂volume)⁻¹
  have hCφ_nn : 0 ≤ Cφ := inv_nonneg.mpr (integral_nonneg fun u => stdBump.nonneg' u)
  have hφ_le : ∀ p : E4, φStd p ≤ Cφ := fun p => by
    unfold φStd; have := stdBump.le_one (x := p); nlinarith [stdBump.nonneg' p]
  -- Decay bound on g(p - q) for ‖p‖ ≤ 1: 1 + ‖q‖ ≤ 2 * (1 + ‖p - q‖), so (1 + ‖q‖)^6 * |g(p - q)| ≤ 64 * K!
  have hdec_q : ∀ p q : E4, ‖p‖ ≤ 1 → (1 + ‖q‖) ^ 6 * |g (p - q)| ≤ 64 * K := fun p q hp => by
    have htri : ‖q‖ ≤ ‖p - q‖ + ‖p‖ := by
      have := norm_add_le (q - p) p; rw [sub_add_cancel, norm_sub_rev] at this; exact this
    have h1 : 1 + ‖q‖ ≤ 2 * (1 + ‖p - q‖) := by linarith [norm_nonneg (p - q)]
    calc (1 + ‖q‖) ^ 6 * |g (p - q)|
        ≤ (2 * (1 + ‖p - q‖)) ^ 6 * |g (p - q)| :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h1 6) (abs_nonneg _)
      _ = 64 * ((1 + ‖p - q‖) ^ 6 * |g (p - q)|) := by ring
      _ ≤ 64 * K := mul_le_mul_of_nonneg_left (hdec (p - q)) (by norm_num)
  -- Uniform tail lemma with constant function q ↦ 64 * K / (1 + ‖q‖)^6
  have hdec_maj : ∀ q : E4, (1 + ‖q‖) ^ 6 * ‖(64 * K / (1 + ‖q‖) ^ 6 : ℝ)‖ ≤ 64 * K := fun q => by
    rw [Real.norm_of_nonneg (by positivity), mul_div_cancel₀ _ (by positivity)]
  obtain ⟨C_tail, hCt_nn, htail⟩ := uniform_tail_K_tb (by positivity : 0 ≤ 64 * K) hdec_maj
  -- Define continuous finite-range approximants F_N on K_tb
  let χ (N : ℕ) : ContDiffBump (0 : E4) :=
    ⟨((N + 1 : ℕ) : ℝ), ((N + 2 : ℕ) : ℝ), by positivity, by push_cast; linarith⟩
  let hN (N : ℕ) : E4 × E4 → ℝ := fun pq => φStd pq.1 * χ N pq.2 * g (pq.1 - pq.2)
  let FN (N : ℕ) (X : K_tb) : ℝ :=
    ∑' p : E4, ∑' q : E4, (X.1.mult p : ℝ) * (X.1.mult q : ℝ) * hN N (p, q)
  have hFN_cont : ∀ N : ℕ, Continuous (FN N) := fun N => by
    have hh : Continuous (hN N) :=
      ((φStd_continuous.comp continuous_fst).mul ((χ N).continuous.comp continuous_snd)).mul
        (hg.comp (continuous_fst.sub continuous_snd))
    have hsupp : ∀ p q : E4, (((N + 2 : ℕ) : ℝ) ≤ ‖p‖ ∨ ((N + 2 : ℕ) : ℝ) ≤ ‖q‖) → hN N (p, q) = 0 := by
      rintro p q (hp | hq)
      · have hp1 : 1 ≤ ‖p‖ := by push_cast at hp; linarith
        simp [hN, φStd_zero_of_norm_ge_one hp1]
      · have hχ0 : χ N q = 0 := by
          by_contra h0
          have hm : q ∈ Metric.ball (0 : E4) (χ N).rOut := by rw [← (χ N).support_eq]; exact h0
          simp [Metric.mem_ball, dist_zero_right, χ] at hm
          push_cast at hq; linarith
        simp [hN, hχ0]
    exact continuous_pairSum_K_tb (N + 1) hh hsupp
  -- Uniform convergence FN N → F on K_tb!
  let F (X : K_tb) : ℝ :=
    ∑' p : E4, ∑' q : E4, (X.1.mult p : ℝ) * (X.1.mult q : ℝ) * φStd p * g (p - q)
  have hunif : TendstoUniformly FN F atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((C₀ : ℝ) * Cφ * C_tail / ε + 1)
    filter_upwards [eventually_ge_atTop N₀] with N hN_ge X
    rw [Real.dist_eq]
    have hR1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hdiff_p : ∀ p : E4,
        |(∑' q : E4, (X.1.mult p : ℝ) * (X.1.mult q : ℝ) * φStd p * g (p - q)) -
         (∑' q : E4, (X.1.mult p : ℝ) * (X.1.mult q : ℝ) * hN N (p, q))| ≤
        (if ‖p‖ < 1 then (X.1.mult p : ℝ) * Cφ * (C_tail / ((N + 1 : ℕ) : ℝ) ^ 2) else 0) := by
      intro p
      by_cases hp1 : ‖p‖ < 1
      · rw [if_pos hp1]
        have hdom_q : ∀ q : E4, |(X.1.mult q : ℝ) * g (p - q)| ≤
            (X.1.mult q : ℝ) * ‖(64 * K / (1 + ‖q‖) ^ 6 : ℝ)‖ := fun q => by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          rw [le_div_iff₀ (by positivity), mul_comm]
          exact hdec_q p q hp1.le
        have hsum1 : Summable (fun q : E4 => (X.1.mult p : ℝ) * (X.1.mult q : ℝ) * φStd p * g (p - q)) := by
          refine Summable.of_norm_bounded (((htail X.1 X.2).1).mul_left ((X.1.mult p : ℝ) * φStd p)) fun q => ?_
          rw [Real.norm_eq_abs, show (X.1.mult p : ℝ) * (X.1.mult q : ℝ) * φStd p * g (p - q) =
              ((X.1.mult p : ℝ) * φStd p) * ((X.1.mult q : ℝ) * g (p - q)) by ring,
            abs_mul, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (φStd_nonneg p))]
          exact mul_le_mul_of_nonneg_left (hdom_q q) (mul_nonneg (Nat.cast_nonneg _) (φStd_nonneg p))
        have hsum2 : Summable (fun q : E4 => (X.1.mult p : ℝ) * (X.1.mult q : ℝ) * hN N (p, q)) := by
          refine Summable.of_norm_bounded (((htail X.1 X.2).1).mul_left ((X.1.mult p : ℝ) * φStd p)) fun q => ?_
          rw [Real.norm_eq_abs, show (X.1.mult p : ℝ) * (X.1.mult q : ℝ) * hN N (p, q) =
              (X.1.mult p : ℝ) * φStd p * (χ N q * ((X.1.mult q : ℝ) * g (p - q))) by dsimp [hN]; ring,
            abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (φStd_nonneg p),
            abs_of_nonneg ((χ N).nonneg' q)]
          have h1 : χ N q * |(X.1.mult q : ℝ) * g (p - q)| ≤ 1 * ((X.1.mult q : ℝ) * ‖(64 * K / (1 + ‖q‖) ^ 6 : ℝ)‖) :=
            mul_le_mul ((χ N).le_one) (hdom_q q) (abs_nonneg _) zero_le_one
          rw [one_mul] at h1
          exact mul_le_mul_of_nonneg_left h1 (mul_nonneg (Nat.cast_nonneg _) (φStd_nonneg p))
        rw [← hsum1.tsum_sub hsum2]
        calc |∑' q : E4, ((X.1.mult p : ℝ) * (X.1.mult q : ℝ) * φStd p * g (p - q) -
                (X.1.mult p : ℝ) * (X.1.mult q : ℝ) * hN N (p, q))|
            ≤ ∑' q : E4, |(X.1.mult p : ℝ) * (X.1.mult q : ℝ) * φStd p * g (p - q) -
                (X.1.mult p : ℝ) * (X.1.mult q : ℝ) * hN N (p, q)| := by
              simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (hsum1.sub hsum2).norm
          _ ≤ ∑' q : E4, ((X.1.mult p : ℝ) * Cφ) *
                (if ((N + 1 : ℕ) : ℝ) ≤ ‖q‖ then (X.1.mult q : ℝ) * ‖(64 * K / (1 + ‖q‖) ^ 6 : ℝ)‖ else 0) := by
              refine Summable.tsum_le_tsum (fun q => ?_) (hsum1.sub hsum2).norm ?_
              · have hfac : (X.1.mult p : ℝ) * (X.1.mult q : ℝ) * φStd p * g (p - q) -
                    (X.1.mult p : ℝ) * (X.1.mult q : ℝ) * hN N (p, q) =
                    ((X.1.mult p : ℝ) * φStd p) * (1 - χ N q) * ((X.1.mult q : ℝ) * g (p - q)) := by
                  dsimp [hN]; ring
                rw [hfac, abs_mul, abs_mul,
                  abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (φStd_nonneg p)),
                  abs_of_nonneg (by linarith [(χ N).le_one (x := q)])]
                by_cases hqlt : ‖q‖ < ((N + 1 : ℕ) : ℝ)
                · rw [if_neg (not_le.mpr hqlt),
                    (χ N).one_of_mem_closedBall (by simpa [Metric.mem_closedBall, dist_zero_right, χ] using hqlt.le)]
                  simp
                · rw [if_pos (le_of_not_gt hqlt)]
                  have h1 : 1 - χ N q ≤ 1 := by linarith [(χ N).nonneg' q]
                  have h2 : (X.1.mult p : ℝ) * φStd p ≤ (X.1.mult p : ℝ) * Cφ :=
                    mul_le_mul_of_nonneg_left (hφ_le p) (Nat.cast_nonneg _)
                  have h3 := hdom_q q
                  have hnn1 : 0 ≤ (X.1.mult p : ℝ) * φStd p := mul_nonneg (Nat.cast_nonneg _) (φStd_nonneg p)
                  have hnn2 : 0 ≤ 1 - χ N q := by linarith [(χ N).le_one (x := q)]
                  calc (X.1.mult p : ℝ) * φStd p * (1 - χ N q) * |(X.1.mult q : ℝ) * g (p - q)|
                      ≤ (X.1.mult p : ℝ) * Cφ * 1 * ((X.1.mult q : ℝ) * ‖(64 * K / (1 + ‖q‖) ^ 6 : ℝ)‖) := by
                        exact mul_le_mul (mul_le_mul h2 h1 hnn2 (by positivity)) h3 (abs_nonneg _) (by positivity)
                    _ = (X.1.mult p : ℝ) * Cφ * ((X.1.mult q : ℝ) * ‖(64 * K / (1 + ‖q‖) ^ 6 : ℝ)‖) := by ring
              · exact (((htail X.1 X.2).1).of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
                  (fun q => by split_ifs <;> [exact le_rfl; exact mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)])).mul_left _
          _ = ((X.1.mult p : ℝ) * Cφ) *
                (∑' q : E4, if ((N + 1 : ℕ) : ℝ) ≤ ‖q‖ then (X.1.mult q : ℝ) * ‖(64 * K / (1 + ‖q‖) ^ 6 : ℝ)‖ else 0) :=
              tsum_mul_left
          _ ≤ ((X.1.mult p : ℝ) * Cφ) * (C_tail / ((N + 1 : ℕ) : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left ((htail X.1 X.2).2 _ hR1) (by positivity)
      · rw [if_neg hp1]
        have h0 : φStd p = 0 := φStd_zero_of_norm_ge_one (le_of_not_gt hp1)
        simp [hN, h0]
    -- Both outer tsums are finite sums over X.1.window 1!
    have hF_win : F X = ∑ p ∈ X.1.window 1,
        ∑' q : E4, (X.1.mult p : ℝ) * (X.1.mult q : ℝ) * φStd p * g (p - q) := by
      dsimp only [F]
      rw [tsum_eq_sum]
      intro p hp
      by_cases hp1 : ‖p‖ < 1
      · have hm : X.1.mult p = 0 := by
          by_contra hne; exact hp ((X.1.finite_support 1).mem_toFinset.mpr ⟨hp1, hne⟩)
        simp [hm]
      · simp [φStd_zero_of_norm_ge_one (le_of_not_gt hp1)]
    have hFN_win : FN N X = ∑ p ∈ X.1.window 1,
        ∑' q : E4, (X.1.mult p : ℝ) * (X.1.mult q : ℝ) * hN N (p, q) := by
      dsimp only [FN]
      rw [tsum_eq_sum]
      intro p hp
      by_cases hp1 : ‖p‖ < 1
      · have hm : X.1.mult p = 0 := by
          by_contra hne; exact hp ((X.1.finite_support 1).mem_toFinset.mpr ⟨hp1, hne⟩)
        simp [hm]
      · simp [hN, φStd_zero_of_norm_ge_one (le_of_not_gt hp1)]
    rw [hF_win, hFN_win, ← Finset.sum_sub_distrib]
    calc |∑ p ∈ X.1.window 1,
            ((∑' q : E4, (X.1.mult p : ℝ) * (X.1.mult q : ℝ) * φStd p * g (p - q)) -
             (∑' q : E4, (X.1.mult p : ℝ) * (X.1.mult q : ℝ) * hN N (p, q)))|
        ≤ ∑ p ∈ X.1.window 1,
            |(∑' q : E4, (X.1.mult p : ℝ) * (X.1.mult q : ℝ) * φStd p * g (p - q)) -
             (∑' q : E4, (X.1.mult p : ℝ) * (X.1.mult q : ℝ) * hN N (p, q))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ X.1.window 1, (X.1.mult p : ℝ) * Cφ * (C_tail / ((N + 1 : ℕ) : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp1 : ‖p‖ < 1 := ((X.1.finite_support 1).mem_toFinset.mp hp).1
          simpa [hp1] using hdiff_p p
      _ = (∑ p ∈ X.1.window 1, (X.1.mult p : ℝ)) * (Cφ * (C_tail / ((N + 1 : ℕ) : ℝ) ^ 2)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ (C₀ : ℝ) * (Cφ * (C_tail / ((N + 1 : ℕ) : ℝ) ^ 2)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hbc : ∑ p ∈ X.1.window 1, (X.1.mult p : ℝ) = (X.1.ballCount 0 1 : ℝ) := by
            unfold CountingMeasure.ballCount
            simp only [norm_zero, zero_add, dist_zero_right, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [if_pos ((X.1.finite_support 1).mem_toFinset.mp hp).1]
          rw [hbc]; exact_mod_cast X.2 0
      _ < ε := by
          have hN_gt : (C₀ : ℝ) * Cφ * C_tail / ε < ((N + 1 : ℕ) : ℝ) := by
            have : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge
            push_cast; linarith
          have hsq : ((N + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
          have h1 : (C₀ : ℝ) * Cφ * C_tail / ((N + 1 : ℕ) : ℝ) ^ 2 ≤
              (C₀ : ℝ) * Cφ * C_tail / ((N + 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
          have h2 : (C₀ : ℝ) * Cφ * C_tail / ((N + 1 : ℕ) : ℝ) < ε := by
            rw [div_lt_iff₀ (by positivity)]
            have := (div_lt_iff₀ hε).mp hN_gt
            linarith
          have heq : (C₀ : ℝ) * (Cφ * (C_tail / ((N + 1 : ℕ) : ℝ) ^ 2)) =
              (C₀ : ℝ) * Cφ * C_tail / ((N + 1 : ℕ) : ℝ) ^ 2 := by ring
          linarith
  exact hunif.continuous (Eventually.of_forall hFN_cont).frequently

/-! ### Section 5: Smooth bump indicator for `antipodalBallUnion` -/

private def antipodalBumpReal (v : Fin 18 → Metric.sphere (0 : E4) 1) {r : ℝ} (hr : 0 < r) (ξ : E4) : ℝ :=
  1 - ∏ j : Fin 18,
    (1 - (⟨r / 2, r, by linarith, by linarith⟩ : ContDiffBump (v j : E4)) ξ) *
    (1 - (⟨r / 2, r, by linarith, by linarith⟩ : ContDiffBump (-(v j : E4))) ξ)

/-- Smooth real-valued Schwartz function `ψ` satisfying `0 ≤ ψ ≤ 1`, `ψ = 1` on
`antipodalBallUnion T (r / 2)`, and `ψ = 0` outside `antipodalBallUnion T r`. -/
private def antipodalBump (v : Fin 18 → Metric.sphere (0 : E4) 1) {r : ℝ} (hr : 0 < r) : 𝓢(E4, ℂ) :=
  let bPos (j : Fin 18) : ContDiffBump (v j : E4) := ⟨r / 2, r, by linarith, by linarith⟩
  let bNeg (j : Fin 18) : ContDiffBump (-(v j : E4)) := ⟨r / 2, r, by linarith, by linarith⟩
  have hcont : ContDiff ℝ (⊤ : ℕ∞) (antipodalBumpReal v hr) :=
    contDiff_const.sub (contDiff_finset_prod' Finset.univ _ fun j _ =>
      (contDiff_const.sub (bPos j).contDiff).mul (contDiff_const.sub (bNeg j).contDiff))
  have hcs : HasCompactSupport (antipodalBumpReal v hr) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E4) (1 + r)) ?_
    intro ξ hξ
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt; push Not at hgt
    apply hξ
    have hprod1 : (∏ j : Fin 18, (1 - bPos j ξ) * (1 - bNeg j ξ)) = 1 := by
      refine Finset.prod_eq_one fun j _ => ?_
      have hv1 : ‖(v j : E4)‖ = 1 := by simp [Metric.mem_sphere, dist_zero_right]
      have hb1 : bPos j ξ = 0 := by
        by_contra h0
        have hm : ξ ∈ Metric.closedBall (v j : E4) r := by
          have := subset_tsupport _ h0; rwa [(bPos j).tsupport_eq] at this
        rw [Metric.mem_closedBall, dist_eq_norm] at hm
        have : ‖ξ‖ ≤ ‖ξ - (v j : E4)‖ + ‖(v j : E4)‖ := by
          have := norm_add_le (ξ - (v j : E4)) (v j : E4); simpa using this
        linarith
      have hb2 : bNeg j ξ = 0 := by
        by_contra h0
        have hm : ξ ∈ Metric.closedBall (-(v j : E4)) r := by
          have := subset_tsupport _ h0; rwa [(bNeg j).tsupport_eq] at this
        rw [Metric.mem_closedBall, dist_eq_norm] at hm
        have : ‖ξ‖ ≤ ‖ξ - (-(v j : E4))‖ + ‖-(v j : E4)‖ := by
          have := norm_add_le (ξ - (-(v j : E4))) (-(v j : E4)); simpa using this
        rw [norm_neg] at this
        linarith
      simp [hb1, hb2]
    change 1 - ∏ j : Fin 18, (1 - bPos j ξ) * (1 - bNeg j ξ) = 0
    rw [hprod1, sub_self]
  (hcs.comp_left (g := Complex.ofReal) Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hcont)

private lemma antipodalBump_re_eq (v : Fin 18 → Metric.sphere (0 : E4) 1) {r : ℝ} (hr : 0 < r) (ξ : E4) :
    (antipodalBump v hr ξ).re = antipodalBumpReal v hr ξ := by
  unfold antipodalBump
  exact Complex.ofReal_re (antipodalBumpReal v hr ξ)

private lemma antipodalBump_re_nonneg (v : Fin 18 → Metric.sphere (0 : E4) 1) {r : ℝ} (hr : 0 < r) (ξ : E4) :
    0 ≤ (antipodalBump v hr ξ).re := by
  rw [antipodalBump_re_eq]; unfold antipodalBumpReal
  have hprod_le : ∀ (s : Finset (Fin 18)),
      (∏ j ∈ s,
        (1 - (⟨r / 2, r, by linarith, by linarith⟩ : ContDiffBump (v j : E4)) ξ) *
        (1 - (⟨r / 2, r, by linarith, by linarith⟩ : ContDiffBump (-(v j : E4))) ξ)) ≤ 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      let b₁ : ContDiffBump (v a : E4) := ⟨r / 2, r, by linarith, by linarith⟩
      let b₂ : ContDiffBump (-(v a : E4)) := ⟨r / 2, r, by linarith, by linarith⟩
      have h1 : (1 - b₁ ξ) * (1 - b₂ ξ) ≤ 1 :=
        mul_le_one₀ (by linarith [b₁.nonneg' ξ]) (by linarith [b₂.le_one (x := ξ)])
          (by linarith [b₂.nonneg' ξ])
      have h2 : 0 ≤ ∏ j ∈ s,
          (1 - (⟨r / 2, r, by linarith, by linarith⟩ : ContDiffBump (v j : E4)) ξ) *
          (1 - (⟨r / 2, r, by linarith, by linarith⟩ : ContDiffBump (-(v j : E4))) ξ) :=
        Finset.prod_nonneg fun j _ => by
          let c₁ : ContDiffBump (v j : E4) := ⟨r / 2, r, by linarith, by linarith⟩
          let c₂ : ContDiffBump (-(v j : E4)) := ⟨r / 2, r, by linarith, by linarith⟩
          exact mul_nonneg (by linarith [c₁.le_one (x := ξ)]) (by linarith [c₂.le_one (x := ξ)])
      exact mul_le_one₀ h1 h2 ih
  linarith [hprod_le Finset.univ]

private lemma antipodalBump_re_le_one (v : Fin 18 → Metric.sphere (0 : E4) 1) {r : ℝ} (hr : 0 < r) (ξ : E4) :
    (antipodalBump v hr ξ).re ≤ 1 := by
  rw [antipodalBump_re_eq]; unfold antipodalBumpReal
  have hnn : 0 ≤ ∏ j : Fin 18,
      (1 - (⟨r / 2, r, by linarith, by linarith⟩ : ContDiffBump (v j : E4)) ξ) *
      (1 - (⟨r / 2, r, by linarith, by linarith⟩ : ContDiffBump (-(v j : E4))) ξ) :=
    Finset.prod_nonneg fun j _ => by
      let b₁ : ContDiffBump (v j : E4) := ⟨r / 2, r, by linarith, by linarith⟩
      let b₂ : ContDiffBump (-(v j : E4)) := ⟨r / 2, r, by linarith, by linarith⟩
      exact mul_nonneg (by linarith [b₁.le_one (x := ξ)]) (by linarith [b₂.le_one (x := ξ)])
  linarith

private lemma antipodalBump_re_eq_one (v : Fin 18 → Metric.sphere (0 : E4) 1) {r : ℝ} (hr : 0 < r)
    {ξ : E4} (hξ : ξ ∈ antipodalBallUnion (Finset.univ.image fun j => (v j : E4)) (r / 2)) :
    (antipodalBump v hr ξ).re = 1 := by
  rw [antipodalBump_re_eq]; unfold antipodalBumpReal
  obtain ⟨u, hu, hξu⟩ := Set.mem_iUnion₂.mp hξ
  obtain ⟨j₀, -, rfl⟩ := Finset.mem_image.mp hu
  have hprod0 : (∏ j : Fin 18,
      (1 - (⟨r / 2, r, by linarith, by linarith⟩ : ContDiffBump (v j : E4)) ξ) *
      (1 - (⟨r / 2, r, by linarith, by linarith⟩ : ContDiffBump (-(v j : E4))) ξ)) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    let b₁ : ContDiffBump (v j₀ : E4) := ⟨r / 2, r, by linarith, by linarith⟩
    let b₂ : ContDiffBump (-(v j₀ : E4)) := ⟨r / 2, r, by linarith, by linarith⟩
    rcases hξu with h1 | h2
    · rw [b₁.one_of_mem_closedBall h1]; ring
    · rw [b₂.one_of_mem_closedBall h2]; ring
  rw [hprod0, sub_zero]

private lemma antipodalBump_re_eq_zero (v : Fin 18 → Metric.sphere (0 : E4) 1) {r : ℝ} (hr : 0 < r)
    {ξ : E4} (hξ : ξ ∉ antipodalBallUnion (Finset.univ.image fun j => (v j : E4)) r) :
    (antipodalBump v hr ξ).re = 0 := by
  rw [antipodalBump_re_eq]; unfold antipodalBumpReal
  have hprod1 : (∏ j : Fin 18,
      (1 - (⟨r / 2, r, by linarith, by linarith⟩ : ContDiffBump (v j : E4)) ξ) *
      (1 - (⟨r / 2, r, by linarith, by linarith⟩ : ContDiffBump (-(v j : E4))) ξ)) = 1 := by
    refine Finset.prod_eq_one fun j _ => ?_
    have hnot : ξ ∉ Metric.closedBall (v j : E4) r ∪ Metric.closedBall (-(v j : E4)) r := fun h =>
      hξ (Set.mem_iUnion₂.mpr ⟨(v j : E4), Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, h⟩)
    have h1 : (⟨r / 2, r, by linarith, by linarith⟩ : ContDiffBump (v j : E4)) ξ = 0 := by
      by_contra h0
      have hm : ξ ∈ Metric.closedBall (v j : E4) r := by
        have := subset_tsupport _ h0; rwa [ContDiffBump.tsupport_eq] at this
      exact hnot (Or.inl hm)
    have h2 : (⟨r / 2, r, by linarith, by linarith⟩ : ContDiffBump (-(v j : E4))) ξ = 0 := by
      by_contra h0
      have hm : ξ ∈ Metric.closedBall (-(v j : E4)) r := by
        have := subset_tsupport _ h0; rwa [ContDiffBump.tsupport_eq] at this
      exact hnot (Or.inr hm)
    simp [h1, h2]
  rw [hprod1, sub_self]

/-- Real Campbell pair-difference identity for `φStd` and rapid-decay continuous `g : E4 → ℝ`
under any stationary unit-gap law supported on `K_tb`. -/
private lemma campbell_pairDiff_real_K_tb
    (Q : Measure CountingMeasure) (hQ : StationaryUnitGapLaw Q)
    (hQ_Ktb : ∀ᵐ X ∂Q, X ∈ K_tb)
    {g : E4 → ℝ} (hg_cont : Continuous g) (hg_int : Integrable g (autocorr Q))
    {K : ℝ} (hK : 0 ≤ K) (hdec : ∀ x : E4, (1 + ‖x‖) ^ 6 * |g x| ≤ K) :
    ∫ u : E4, g u ∂(autocorr Q) =
      ∫ X : CountingMeasure,
        (∑' p : E4, ∑' q : E4, (X.mult p : ℝ) * (X.mult q : ℝ) * φStd p * g (p - q)) ∂Q := by
  haveI : IsProbabilityMeasure Q := hQ.1
  haveI : SigmaFinite (autocorr Q) := FirstShell.CampbellDiffraction.autocorr_sigmaFinite Q hQ
  have hval_emb : MeasurableEmbedding (Subtype.val : K_tb → CountingMeasure) :=
    MeasurableEmbedding.subtypeVal isClosed_K_tb.measurableSet
  -- Nonnegative rapid-decay case via meanPairMeasure_eq_prod
  have hnn_case : ∀ (h : E4 → ℝ), Continuous h → (∀ x, 0 ≤ h x) → Integrable h (autocorr Q) →
      (∀ x : E4, (1 + ‖x‖) ^ 6 * h x ≤ K) →
      Integrable (fun X : CountingMeasure =>
        ∑' p : E4, ∑' q : E4, (X.mult p : ℝ) * (X.mult q : ℝ) * φStd p * h (p - q)) Q ∧
      ∫ u : E4, h u ∂(autocorr Q) =
        ∫ X : CountingMeasure,
          (∑' p : E4, ∑' q : E4, (X.mult p : ℝ) * (X.mult q : ℝ) * φStd p * h (p - q)) ∂Q := by
    intro h hh_cont hh_nn hh_int hh_dec
    have hh_dec_abs : ∀ x : E4, (1 + ‖x‖) ^ 6 * |h x| ≤ K := fun x => by
      rw [abs_of_nonneg (hh_nn x)]; exact hh_dec x
    let H : CountingMeasure → ℝ := fun X =>
      ∑' p : E4, ∑' q : E4, (X.mult p : ℝ) * (X.mult q : ℝ) * φStd p * h (p - q)
    have hH_cont : Continuous (fun X : K_tb => H X.1) :=
      continuous_campbellFunctional_K_tb hh_cont hK hh_dec_abs
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hH_cont.continuousOn
    let H_ext : CountingMeasure → ℝ := Function.extend Subtype.val (fun X : K_tb => H X.1) (fun _ => 0)
    have hH_ext_meas : Measurable H_ext :=
      hval_emb.measurable_extend hH_cont.measurable measurable_const
    have hH_ae_eq : H =ᵐ[Q] H_ext :=
      hQ_Ktb.mono fun X hX => (Subtype.val_injective.extend_apply (fun Y : K_tb => H Y.1) (fun _ => 0) ⟨X, hX⟩).symm
    have hH_int : Integrable H Q := by
      refine Integrable.of_bound (hH_ext_meas.aestronglyMeasurable.congr hH_ae_eq.symm) (max B 0) ?_
      exact hQ_Ktb.mono fun X hX => (hB ⟨X, hX⟩ trivial).trans (le_max_left _ _)
    refine ⟨hH_int, ?_⟩
    -- Compute ∫⁻ px, ofReal (φStd px.1 * h px.2) ∂(meanPairMeasure Q) two ways!
    let F : E4 × E4 → ℝ≥0∞ := fun px => ENNReal.ofReal (φStd px.1 * h px.2)
    have hF_meas : Measurable F :=
      (ENNReal.continuous_ofReal.comp ((φStd_continuous.comp continuous_fst).mul (hh_cont.comp continuous_snd))).measurable
    have hrhs : ∫⁻ px : E4 × E4, F px ∂(FirstShell.CampbellDiffraction.meanPairMeasure Q) =
        ENNReal.ofReal (∫ u : E4, h u ∂(autocorr Q)) := by
      rw [FirstShell.CampbellDiffraction.meanPairMeasure_eq_prod Q hQ,
        lintegral_prod F hF_meas.aemeasurable]
      have hsplit : ∀ p : E4,
          (∫⁻ u : E4, F (p, u) ∂(autocorr Q)) =
            ENNReal.ofReal (φStd p) * ∫⁻ u : E4, ENNReal.ofReal (h u) ∂(autocorr Q) := fun p => by
        simp_rw [F, ENNReal.ofReal_mul (φStd_nonneg p)]
        exact lintegral_const_mul _ (ENNReal.continuous_ofReal.comp hh_cont).measurable
      simp_rw [hsplit]
      rw [lintegral_mul_const (f := fun x => ENNReal.ofReal (φStd x)) _
          (ENNReal.continuous_ofReal.comp φStd_continuous).measurable,
        ← ofReal_integral_eq_lintegral_ofReal (φStd_continuous.integrable_of_hasCompactSupport φStd_hasCompactSupport)
          (Eventually.of_forall φStd_nonneg),
        φStd_integral_one, ENNReal.ofReal_one, one_mul,
        ← ofReal_integral_eq_lintegral_ofReal hh_int (Eventually.of_forall hh_nn)]
    have hX_eq : ∀ X : CountingMeasure, X ∈ K_tb →
        (∫⁻ px : E4 × E4, F px ∂(FirstShell.CampbellDiffraction.pairMeasureOf X)) =
          ENNReal.ofReal (H X) := fun X hX => by
      unfold FirstShell.CampbellDiffraction.pairMeasureOf
      rw [lintegral_sum_measure]
      have hinner : ∀ p : {x : E4 // X.mult x ≠ 0},
          (∫⁻ px : E4 × E4, F px ∂((X.mult p.1 : ℝ≥0∞) • Measure.sum fun q : {y : E4 // X.mult y ≠ 0} =>
            (X.mult q.1 : ℝ≥0∞) • Measure.dirac (p.1, p.1 - q.1))) =
          ENNReal.ofReal (∑' q : E4, (X.mult p.1 : ℝ) * (X.mult q : ℝ) * φStd p.1 * h (p.1 - q)) := fun p => by
        rw [lintegral_smul_measure, lintegral_sum_measure]
        simp_rw [lintegral_smul_measure, lintegral_dirac' _ hF_meas]
        -- Show inner real sum is summable for X ∈ K_tb
        have hdec_q : ∀ q : E4, (1 + ‖q‖) ^ 6 * ‖h (p.1 - q)‖ ≤ (1 + ‖p.1‖) ^ 6 * K := fun q => by
          rw [Real.norm_of_nonneg (hh_nn _)]
          have htri : 1 + ‖q‖ ≤ (1 + ‖p.1‖) * (1 + ‖p.1 - q‖) := by
            have : ‖q‖ ≤ ‖p.1‖ + ‖p.1 - q‖ := by have := norm_sub_le p.1 (p.1 - q); simpa using this
            nlinarith [norm_nonneg p.1, norm_nonneg (p.1 - q)]
          calc (1 + ‖q‖) ^ 6 * h (p.1 - q)
              ≤ ((1 + ‖p.1‖) * (1 + ‖p.1 - q‖)) ^ 6 * h (p.1 - q) :=
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) htri 6) (hh_nn _)
            _ = (1 + ‖p.1‖) ^ 6 * ((1 + ‖p.1 - q‖) ^ 6 * h (p.1 - q)) := by ring
            _ ≤ (1 + ‖p.1‖) ^ 6 * K := mul_le_mul_of_nonneg_left (hh_dec _) (by positivity)
        obtain ⟨_, _, htail_q⟩ := uniform_tail_K_tb (by positivity : 0 ≤ (1 + ‖p.1‖) ^ 6 * K) hdec_q
        have hsum_q : Summable (fun q : E4 => (X.mult p.1 : ℝ) * (X.mult q : ℝ) * φStd p.1 * h (p.1 - q)) := by
          have hs := (htail_q X hX).1.mul_left ((X.mult p.1 : ℝ) * φStd p.1)
          refine hs.congr fun q => ?_
          rw [Real.norm_of_nonneg (hh_nn _)]; ring
        rw [ENNReal.ofReal_tsum_of_nonneg
          (f := fun q : E4 => (X.mult p.1 : ℝ) * (X.mult q : ℝ) * φStd p.1 * h (p.1 - q))
          (fun q => by positivity [φStd_nonneg p.1, hh_nn (p.1 - q)]) hsum_q]
        simp only [smul_eq_mul]
        rw [← ENNReal.tsum_mul_left]
        let tq : E4 → ℝ≥0∞ := fun q => ENNReal.ofReal ((X.mult p.1 : ℝ) * (X.mult q : ℝ) * φStd p.1 * h (p.1 - q))
        have hterm : ∀ q : {y : E4 // X.mult y ≠ 0},
            (X.mult p.1 : ℝ≥0∞) * ((X.mult q.1 : ℝ≥0∞) * F (p.1, p.1 - q.1)) = tq q.1 := fun q => by
          dsimp only [tq, F]
          rw [show (X.mult p.1 : ℝ) * (X.mult q.1 : ℝ) * φStd p.1 * h (p.1 - q.1) =
            (X.mult p.1 : ℝ) * ((X.mult q.1 : ℝ) * (φStd p.1 * h (p.1 - q.1))) by ring]
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
        simp_rw [hterm]
        change ∑' q : ({y : E4 | X.mult y ≠ 0} : Set E4), tq q.1 = ∑' q : E4, tq q
        exact tsum_subtype_eq_of_support_subset (s := {y : E4 | X.mult y ≠ 0}) fun q hq => by
          by_contra hm0
          apply hq; simp [tq, show X.mult q = 0 from not_not.mp hm0]
      simp_rw [hinner]
      have hsum_p : Summable (fun p : E4 =>
          ∑' q : E4, (X.mult p : ℝ) * (X.mult q : ℝ) * φStd p * h (p - q)) := by
        refine summable_of_ne_finset_zero (s := X.window 1) fun p hp => ?_
        by_cases hlt : ‖p‖ < 1
        · have hm0 : X.mult p = 0 := by
            by_contra hne; exact hp ((X.finite_support 1).mem_toFinset.mpr ⟨hlt, hne⟩)
          simp [hm0]
        · push Not at hlt; simp [φStd_zero_of_norm_ge_one hlt]
      rw [ENNReal.ofReal_tsum_of_nonneg
        (f := fun p : E4 => ∑' q : E4, (X.mult p : ℝ) * (X.mult q : ℝ) * φStd p * h (p - q))
        (fun p => tsum_nonneg fun q => by positivity [φStd_nonneg p, hh_nn (p - q)]) hsum_p]
      let tp : E4 → ℝ≥0∞ := fun p => ENNReal.ofReal (∑' q : E4, (X.mult p : ℝ) * (X.mult q : ℝ) * φStd p * h (p - q))
      change ∑' p : ({x : E4 | X.mult x ≠ 0} : Set E4), tp p.1 = ∑' p : E4, tp p
      exact tsum_subtype_eq_of_support_subset (s := {x : E4 | X.mult x ≠ 0}) fun p hp => by
        by_contra hm0
        apply hp; simp [tp, show X.mult p = 0 from not_not.mp hm0]
    have hlhs : ∫⁻ px : E4 × E4, F px ∂(FirstShell.CampbellDiffraction.meanPairMeasure Q) =
        ENNReal.ofReal (∫ X : CountingMeasure, H X ∂Q) := by
      unfold FirstShell.CampbellDiffraction.meanPairMeasure
      rw [Measure.lintegral_bind FirstShell.CampbellDiffraction.measurable_pairMeasureOf.aemeasurable hF_meas.aemeasurable]
      rw [lintegral_congr_ae (hQ_Ktb.mono fun X hX => hX_eq X hX)]
      exact (ofReal_integral_eq_lintegral_ofReal hH_int
        (Eventually.of_forall fun X => tsum_nonneg fun p => tsum_nonneg fun q =>
          by positivity [φStd_nonneg p, hh_nn (p - q)])).symm
    have heq_ofReal : ENNReal.ofReal (∫ u : E4, h u ∂(autocorr Q)) =
        ENNReal.ofReal (∫ X : CountingMeasure, H X ∂Q) := hrhs.symm.trans hlhs
    have hnn1 : 0 ≤ ∫ u : E4, h u ∂(autocorr Q) := integral_nonneg hh_nn
    have hnn2 : 0 ≤ ∫ X : CountingMeasure, H X ∂Q :=
      integral_nonneg fun X => tsum_nonneg fun p => tsum_nonneg fun q =>
        by positivity [φStd_nonneg p, hh_nn (p - q)]
    exact (ENNReal.ofReal_eq_ofReal_iff hnn1 hnn2).mp heq_ofReal
  -- Split g = g⁺ - g⁻!
  let gp : E4 → ℝ := fun x => max (g x) 0
  let gm : E4 → ℝ := fun x => max (-g x) 0
  have hgp_cont : Continuous gp := hg_cont.max continuous_const
  have hgm_cont : Continuous gm := hg_cont.neg.max continuous_const
  have hgp_nn : ∀ x, 0 ≤ gp x := fun _ => le_max_right _ _
  have hgm_nn : ∀ x, 0 ≤ gm x := fun _ => le_max_right _ _
  have hgp_le : ∀ x, gp x ≤ |g x| := fun x => max_le (le_abs_self _) (abs_nonneg _)
  have hgm_le : ∀ x, gm x ≤ |g x| := fun x => max_le (neg_le_abs _) (abs_nonneg _)
  have hgp_int : Integrable gp (autocorr Q) :=
    hg_int.norm.mono' hgp_cont.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hgp_nn x)]; exact hgp_le x)
  have hgm_int : Integrable gm (autocorr Q) :=
    hg_int.norm.mono' hgm_cont.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hgm_nn x)]; exact hgm_le x)
  have hgp_dec : ∀ x, (1 + ‖x‖) ^ 6 * gp x ≤ K := fun x =>
    (mul_le_mul_of_nonneg_left (hgp_le x) (by positivity)).trans (hdec x)
  have hgm_dec : ∀ x, (1 + ‖x‖) ^ 6 * gm x ≤ K := fun x =>
    (mul_le_mul_of_nonneg_left (hgm_le x) (by positivity)).trans (hdec x)
  obtain ⟨hHp_int, hgp_eq⟩ := hnn_case gp hgp_cont hgp_nn hgp_int hgp_dec
  obtain ⟨hHm_int, hgm_eq⟩ := hnn_case gm hgm_cont hgm_nn hgm_int hgm_dec
  have hg_split : g = fun x => gp x - gm x := funext fun x => by
    dsimp [gp, gm]; rcases le_total 0 (g x) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hH_ae_split : (fun X : CountingMeasure =>
      ∑' p : E4, ∑' q : E4, (X.mult p : ℝ) * (X.mult q : ℝ) * φStd p * g (p - q)) =ᵐ[Q]
      fun X : CountingMeasure =>
        (∑' p : E4, ∑' q : E4, (X.mult p : ℝ) * (X.mult q : ℝ) * φStd p * gp (p - q)) -
        (∑' p : E4, ∑' q : E4, (X.mult p : ℝ) * (X.mult q : ℝ) * φStd p * gm (p - q)) := by
    filter_upwards [hQ_Ktb] with X hX
    have hs_inner : ∀ (h : E4 → ℝ), (∀ x, 0 ≤ h x) → (∀ x, (1 + ‖x‖) ^ 6 * h x ≤ K) → ∀ p : E4,
        Summable (fun q : E4 => (X.mult p : ℝ) * (X.mult q : ℝ) * φStd p * h (p - q)) := fun h hnn hd p => by
      have hdq : ∀ q : E4, (1 + ‖q‖) ^ 6 * ‖h (p - q)‖ ≤ (1 + ‖p‖) ^ 6 * K := fun q => by
        rw [Real.norm_of_nonneg (hnn _)]
        have htri : 1 + ‖q‖ ≤ (1 + ‖p‖) * (1 + ‖p - q‖) := by
          have : ‖q‖ ≤ ‖p‖ + ‖p - q‖ := by have := norm_sub_le p (p - q); simpa using this
          nlinarith [norm_nonneg p, norm_nonneg (p - q)]
        calc (1 + ‖q‖) ^ 6 * h (p - q)
            ≤ ((1 + ‖p‖) * (1 + ‖p - q‖)) ^ 6 * h (p - q) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) htri 6) (hnn _)
          _ = (1 + ‖p‖) ^ 6 * ((1 + ‖p - q‖) ^ 6 * h (p - q)) := by ring
          _ ≤ (1 + ‖p‖) ^ 6 * K := mul_le_mul_of_nonneg_left (hd _) (by positivity)
      obtain ⟨_, _, htq⟩ := uniform_tail_K_tb (by positivity : 0 ≤ (1 + ‖p‖) ^ 6 * K) hdq
      refine ((htq X hX).1.mul_left ((X.mult p : ℝ) * φStd p)).congr fun q => ?_
      rw [Real.norm_of_nonneg (hnn _)]; ring
    have hs_outer : ∀ (h : E4 → ℝ),
        Summable (fun p : E4 => ∑' q : E4, (X.mult p : ℝ) * (X.mult q : ℝ) * φStd p * h (p - q)) := fun h => by
      refine summable_of_ne_finset_zero (s := X.window 1) fun p hp => ?_
      by_cases hlt : ‖p‖ < 1
      · have hm0 : X.mult p = 0 := by
          by_contra hne; exact hp ((X.finite_support 1).mem_toFinset.mpr ⟨hlt, hne⟩)
        simp [hm0]
      · push Not at hlt; simp [φStd_zero_of_norm_ge_one hlt]
    rw [← (hs_outer gp).tsum_sub (hs_outer gm)]
    refine tsum_congr fun p => ?_
    rw [← (hs_inner gp hgp_nn hgp_dec p).tsum_sub (hs_inner gm hgm_nn hgm_dec p)]
    refine tsum_congr fun q => ?_
    rw [congrFun hg_split (p - q)]; ring
  rw [integral_congr_ae hH_ae_split, integral_sub hHp_int hHm_int, ← hgp_eq, ← hgm_eq,
    ← integral_sub hgp_int hgm_int]
  exact integral_congr_ae (Eventually.of_forall fun u => congrFun hg_split u)

/-- Compactness input for the field argument, deduced from one-ball rigidity. -/
theorem base_from_ball (hBall : RegularBall_OneBall) : ShellRigidity.BaseCompact := by
  have h : ShellRigidity.base = K_C := by
    ext X
    exact ⟨fun h => ⟨⟨unitGap_le_C₀ h.1 h.2.1, h.2.1⟩, h.2.2⟩,
      fun h => ⟨⟨C₀,h.1.1⟩,h.1.2,h.2⟩⟩
  unfold ShellRigidity.BaseCompact
  rw [h]
  exact isCompact_K_tb.of_isClosed_subset (isClosed_K_C hBall) fun _ h => h.1.1

set_option autoImplicit false in
set_option maxHeartbeats 800000 in
theorem compact_schwartz (hBall : FirstShell.RegularBall_OneBall)
    (P : ℕ → Measure CountingMeasure) (η : ℕ → Measure E4)
    (hp : ∀ n, ShellRigidity.allowedLaw (P n) (η n)) :
    ∃ (Q : Measure CountingMeasure) (ν : Measure E4) (φ : ℕ → ℕ),
      ShellRigidity.allowedLaw Q ν ∧ StrictMono φ ∧
      ∀ f : 𝓢(E4, ℂ), Tendsto (fun n => (∫ ξ, f ξ ∂η (φ n)).re)
        atTop (𝓝 (∫ ξ, f ξ ∂ν).re) := by
  haveI : T2Space K_tb := inferInstance
  haveI : T3Space K_tb := inferInstance
  haveI : TopologicalSpace.MetrizableSpace K_tb :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable K_tb
  letI : MetricSpace K_tb := TopologicalSpace.metrizableSpaceMetric K_tb
  haveI : BorelSpace K_tb := Subtype.borelSpace (· ∈ K_tb)
  have hclosed : IsClosed K_C := isClosed_K_C hBall
  have hP_C (n : ℕ) : ∀ᵐ X ∂P n, X ∈ K_C := by
    have hnr : ∀ᵐ X ∂P n, ¬ X.IsRigidD4 := (hp n).2.1
    filter_upwards [(hp n).1.2.1, hnr] with X hX hn
    exact ⟨⟨unitGap_le_C₀ hX.1 hX.2, hX.2⟩, hn⟩
  have hval : MeasurableEmbedding (Subtype.val : K_tb → CountingMeasure) :=
    MeasurableEmbedding.subtypeVal isClosed_K_tb.measurableSet
  have hlift (n : ℕ) :
      ∃ m : ProbabilityMeasure K_tb, (m : Measure K_tb).map Subtype.val = P n := by
    let m : Measure K_tb := (P n).comap Subtype.val
    have hm : m.map Subtype.val = P n := by
      dsimp only [m]
      rw [hval.map_comap, Subtype.range_coe]
      exact Measure.restrict_eq_self_of_ae_mem ((hP_C n).mono fun X hX => hX.1.1)
    have hm_prob : IsProbabilityMeasure m := by
      apply (Measure.isProbabilityMeasure_map_iff hval.measurable.aemeasurable).mp
      rw [hm]
      exact (hp n).1.1
    exact ⟨⟨m, hm_prob⟩, hm⟩
  choose μn hmap using hlift
  have htight : IsTightMeasureSet
      {((m : ProbabilityMeasure K_tb) : Measure K_tb) | m ∈ Set.range μn} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε _
    refine ⟨Set.univ, isCompact_univ, ?_⟩
    simp
  have hcompact : IsCompact (closure (Set.range μn)) :=
    isCompact_closure_of_isTightMeasureSet htight
  have hmem (n : ℕ) : μn n ∈ closure (Set.range μn) :=
    subset_closure ⟨n, rfl⟩
  obtain ⟨μ, -, φ, hφ, hsub⟩ := hcompact.tendsto_subseq hmem
  let ρ : ℕ → ProbabilityMeasure K_tb := fun n => μn (φ n)
  have hlim : Tendsto ρ atTop (𝓝 μ) := hsub
  have hρ (n : ℕ) : (ρ n : Measure K_tb).map Subtype.val = P (φ n) :=
    hmap (φ n)
  let Q : Measure CountingMeasure := (μ : Measure K_tb).map Subtype.val
  haveI : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff hval.measurable.aemeasurable).mpr inferInstance
  have hQ_C : ∀ᵐ X ∂Q, X ∈ K_C := by
    let S : Set K_tb := Subtype.val ⁻¹' K_C
    have hS : IsClosed S := hclosed.preimage continuous_subtypeVal
    have hlimsup := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim hS
    have hρ_one (n : ℕ) : (ρ n : Measure K_tb) S = 1 := by
      haveI : IsProbabilityMeasure (P (φ n)) := (hp (φ n)).1.1
      change (ρ n : Measure K_tb) (Subtype.val ⁻¹' K_C) = 1
      rw [← Measure.map_apply hval.measurable hclosed.measurableSet, hρ n]
      exact (prob_compl_eq_zero_iff hclosed.measurableSet).mp (ae_iff.mp (hP_C (φ n)))
    simp_rw [hρ_one] at hlimsup
    rw [limsup_const] at hlimsup
    have hQ_eq : Q K_C = (μ : Measure K_tb) S :=
      Measure.map_apply hval.measurable hclosed.measurableSet
    have hQ_one : Q K_C = 1 := hQ_eq.trans (le_antisymm prob_le_one hlimsup)
    exact ae_iff.mpr ((prob_compl_eq_zero_iff hclosed.measurableSet).mpr hQ_one)
  have hstat : ∀ t : E4, Q.map (CountingMeasure.translate t) = Q := by
    intro t
    let T : K_tb → K_tb := fun X =>
      ⟨X.1.translate t, fun c => by
        rw [ballCount_translate]
        exact X.2 (c - t)⟩
    have hT : Continuous T :=
      ((continuous_translate t).comp continuous_subtypeVal).subtype_mk _
    have hcomm (m : Measure K_tb) :
        (m.map T).map Subtype.val =
          (m.map Subtype.val).map (CountingMeasure.translate t) := by
      calc
        (m.map T).map Subtype.val = m.map (Subtype.val ∘ T) :=
          Measure.map_map hval.measurable hT.measurable
        _ = m.map (CountingMeasure.translate t ∘ Subtype.val) := rfl
        _ = (m.map Subtype.val).map (CountingMeasure.translate t) :=
          (Measure.map_map (continuous_translate t).measurable hval.measurable).symm
    have hinv (n : ℕ) : (ρ n).map T = ρ n := by
      apply Subtype.ext
      change (ρ n : Measure K_tb).map T = (ρ n : Measure K_tb)
      have hmap_val : ((ρ n : Measure K_tb).map T).map Subtype.val =
          (ρ n : Measure K_tb).map Subtype.val := by
        rw [hcomm, hρ n, (hp (φ n)).1.2.2 t]
      ext s hs
      have h1 := Measure.map_apply hval.measurable (hval.measurableSet_image' hs)
        (μ := (ρ n : Measure K_tb).map T)
      have h2 := Measure.map_apply hval.measurable (hval.measurableSet_image' hs)
        (μ := (ρ n : Measure K_tb))
      rw [Set.preimage_image_eq _ Subtype.val_injective] at h1 h2
      rw [← h1, ← h2, hmap_val]
    have hlim_T : Tendsto (fun n => (ρ n).map T) atTop (𝓝 (μ.map T)) :=
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous ρ μ hlim hT
    simp_rw [hinv] at hlim_T
    have hμ_inv : μ.map T = μ := tendsto_nhds_unique hlim_T hlim
    have hmeas_inv : (μ : Measure K_tb).map T = (μ : Measure K_tb) :=
      congrArg (fun m : ProbabilityMeasure K_tb => (m : Measure K_tb)) hμ_inv
    change ((μ : Measure K_tb).map Subtype.val).map (CountingMeasure.translate t) =
      (μ : Measure K_tb).map Subtype.val
    rw [← hcomm, hmeas_inv]
  have hQ : StationaryUnitGapLaw Q := by
    refine ⟨inferInstance, ?_, hstat⟩
    exact hQ_C.mono fun X hX => ⟨⟨C₀, hX.1.1⟩, hX.1.2⟩
  obtain ⟨ν, hν, -⟩ :=
    (FirstShell.CampbellDiffraction.autocorr_and_diffraction_props Q hQ).2.1
  have hallowed : ShellRigidity.allowedLaw Q ν := by
    refine ⟨hQ, ?_, hν⟩
    exact hQ_C.mono fun X hX => hX.2
  refine ⟨Q, ν, φ, hallowed, hφ, ?_⟩
  intro f
  let g : E4 → ℝ := fun x => ((𝓕 f) x).re
  have hg : Continuous g := Complex.continuous_re.comp (𝓕 f).continuous
  have hbound := SchwartzMap.one_add_le_sup_seminorm_apply
    (𝕜 := ℝ) (m := (6, 0)) le_rfl le_rfl (𝓕 f)
  set K : ℝ := 2 ^ 6 *
    ((Finset.Iic (6, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2)) (𝓕 f)
  have hK : 0 ≤ K := by positivity
  have hdec (x : E4) : (1 + ‖x‖) ^ 6 * |g x| ≤ K := by
    have hx := hbound x
    simp only [norm_iteratedFDeriv_zero] at hx
    calc
      (1 + ‖x‖) ^ 6 * |g x| ≤ (1 + ‖x‖) ^ 6 * ‖(𝓕 f) x‖ :=
        mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)
      _ ≤ K := by linarith only [hx]
  let F : CountingMeasure → ℝ := fun X =>
    ∑' p : E4, ∑' q : E4, (X.mult p : ℝ) * (X.mult q : ℝ) * φStd p * g (p - q)
  have hF : Continuous (fun X : K_tb => F X.1) :=
    continuous_campbellFunctional_K_tb hg hK hdec
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  let G : BoundedContinuousFunction K_tb ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨fun X => F X.1, hF⟩ (B + B) fun X Y => by
      rw [dist_eq_norm]
      exact (norm_sub_le (F X.1) (F Y.1)).trans
        (add_le_add (hB X trivial) (hB Y trivial))
  let H : CountingMeasure → ℝ := Function.extend Subtype.val G (fun _ => 0)
  have hH : Measurable H :=
    hval.measurable_extend G.continuous.measurable measurable_const
  have hres (X : K_tb) : H X.1 = G X :=
    Subtype.val_injective.extend_apply G (fun _ => 0) X
  have hident (m : ProbabilityMeasure K_tb) (R : Measure CountingMeasure)
      (σ : Measure E4) (hm : (m : Measure K_tb).map Subtype.val = R)
      (hR : ShellRigidity.allowedLaw R σ) :
      (∫ ξ : E4, f ξ ∂σ).re = 4 * ∫ X : K_tb, G X ∂(m : Measure K_tb) := by
    obtain ⟨-, hf, heq⟩ := hR.2.2 f
    have hre := congrArg Complex.re heq
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      integral_re_complex hf] at hre
    have hR_tb : ∀ᵐ X ∂R, X ∈ K_tb :=
      hR.1.2.1.mono fun X hX => unitGap_le_C₀ hX.1 hX.2
    have hgi : Integrable g (autocorr R) := hf.re
    have hcamp : (∫ x, g x ∂autocorr R) = ∫ X, F X ∂R :=
      campbell_pairDiff_real_K_tb R hR.1 hR_tb hg hgi hK hdec
    have hFH : F =ᵐ[R] H :=
      hR_tb.mono fun X hX => (hres ⟨X, hX⟩).symm
    change (∫ ξ : E4, f ξ ∂σ).re = 4 * ∫ x, g x ∂autocorr R at hre
    rw [hre, hcamp, integral_congr_ae hFH, ← hm,
      integral_map hval.measurable.aemeasurable hH.aestronglyMeasurable]
    congr 1
    exact integral_congr_ae (Eventually.of_forall hres)
  have hlim_G : Tendsto (fun n => ∫ X : K_tb, G X ∂(ρ n : Measure K_tb))
      atTop (𝓝 (∫ X : K_tb, G X ∂(μ : Measure K_tb))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim G
  have heq (n : ℕ) : (∫ ξ, f ξ ∂η (φ n)).re =
      4 * ∫ X : K_tb, G X ∂(ρ n : Measure K_tb) :=
    hident (ρ n) (P (φ n)) (η (φ n)) (hρ n) (hp (φ n))
  simp_rw [heq, hident μ Q ν rfl hallowed]
  exact hlim_G.const_mul 4

end FirstShell.UniformDispersion
