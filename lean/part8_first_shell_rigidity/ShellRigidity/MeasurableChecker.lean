-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import FirstShell.Defs
public import ShellRigidity.CheckerTests

@[expose] public section
noncomputable section

namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

private lemma continuous_checker_testEval {f : E4 → ℝ}
    (hf : Continuous f) (hcs : HasCompactSupport f) :
    Continuous (CountingMeasure.testEval f) := by
  have hc : Continuous (fun X : CountingMeasure =>
      fun g : {g : E4 → ℝ // Continuous g ∧ HasCompactSupport g} =>
        CountingMeasure.testEval g.1 X) :=
    continuous_induced_dom
  exact (continuous_apply ⟨f, hf, hcs⟩).comp hc

private instance instT2SpaceCountingMeasure : T2Space CountingMeasure := by
  rw [t2Space_iff_disjoint_nhds]
  intro X Y hne
  have hex : ∃ x : E4, X.mult x ≠ Y.mult x := by
    by_contra hall
    push Not at hall
    exact hne (CountingMeasure.ext (funext hall))
  obtain ⟨x, hx⟩ := hex
  let F := X.window (‖x‖ + 1) ∪ Y.window (‖x‖ + 1)
  let U : Set E4 := Metric.ball x 1 ∩ (↑(F.erase x) : Set E4)ᶜ
  have hU : IsOpen U :=
    Metric.isOpen_ball.inter (F.erase x).finite_toSet.isClosed.isOpen_compl
  have hxU : x ∈ U := ⟨Metric.mem_ball_self (by norm_num), by simp⟩
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU x hxU
  let b : ContDiffBump x := ⟨r / 4, r / 2, by linarith, by linarith⟩
  have hval (Z : CountingMeasure) (hZ : Z.window (‖x‖ + 1) ⊆ F) :
      CountingMeasure.testEval b Z = (Z.mult x : ℝ) := by
    unfold CountingMeasure.testEval
    rw [tsum_eq_sum (s := {x})]
    · simp [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]
    · intro y hy
      by_cases hm : Z.mult y = 0
      · simp [hm]
      suffices hz : b y = 0 by rw [hz, mul_zero]
      by_contra hb
      have hd : dist y x ≤ r / 2 := by
        have hmem := subset_tsupport b hb
        rw [b.tsupport_eq, Metric.mem_closedBall] at hmem
        exact hmem
      have hyU : y ∈ U :=
        hsub (Metric.mem_ball.mpr (lt_of_le_of_lt hd (half_lt_self hr)))
      have hyF : y ∈ F := by
        refine hZ ((Z.finite_support (‖x‖ + 1)).mem_toFinset.mpr ⟨?_, hm⟩)
        have hdist := Metric.mem_ball.mp hyU.1
        rw [dist_eq_norm] at hdist
        have htri := norm_add_le (y - x) x
        rw [sub_add_cancel] at htri
        linarith only [hdist, htri]
      exact hyU.2 (Finset.mem_erase.mpr ⟨by simpa using hy, hyF⟩)
  have hneR : CountingMeasure.testEval b X ≠ CountingMeasure.testEval b Y := by
    rw [hval X Finset.subset_union_left, hval Y Finset.subset_union_right]
    exact (Nat.cast_injective (R := ℝ)).ne hx
  obtain ⟨V, W, hV, hW, hVX, hWY, hVW⟩ := t2_separation hneR
  have hcont := continuous_checker_testEval b.continuous b.hasCompactSupport
  exact Filter.disjoint_iff.mpr
    ⟨_, (hV.preimage hcont).mem_nhds hVX, _, (hW.preimage hcont).mem_nhds hWY,
      hVW.preimage (CountingMeasure.testEval b)⟩

-- The pointwise topology realizes the orthogonal maps as a closed subset
-- of a product of compact spheres.
private def orthogonalMaps : Set (E4 → E4) :=
  {A | (∀ x y : E4, A (x + y) = A x + A y) ∧
    (∀ (c : ℝ) (x : E4), A (c • x) = c • A x) ∧
    ∀ x : E4, ‖A x‖ = ‖x‖}

private lemma isCompact_orthogonalMaps : IsCompact orthogonalMaps := by
  have ev (x : E4) : Continuous (fun A : E4 → E4 => A x) :=
    continuous_apply x
  have hadd : IsClosed {A : E4 → E4 | ∀ x y : E4, A (x + y) = A x + A y} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (ev (x + y)) ((ev x).add (ev y))
  have hsmul : IsClosed {A : E4 → E4 |
      ∀ (c : ℝ) (x : E4), A (c • x) = c • A x} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun c => isClosed_iInter fun x =>
      isClosed_eq (ev (c • x)) ((ev x).const_smul c)
  have hnorm : IsClosed {A : E4 → E4 | ∀ x : E4, ‖A x‖ = ‖x‖} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_eq (ev x).norm continuous_const
  have hclosed : IsClosed orthogonalMaps :=
    hadd.inter (hsmul.inter hnorm)
  have hcompact : IsCompact
      (Set.pi Set.univ (fun x : E4 => Metric.sphere (0 : E4) ‖x‖)) :=
    isCompact_univ_pi fun x => isCompact_sphere (0 : E4) ‖x‖
  refine hcompact.of_isClosed_subset hclosed ?_
  intro A hA x _
  rw [Metric.mem_sphere, dist_zero_right]
  exact hA.2.2 x

private def checkerOrientation (A : orthogonalMaps) : E4 ≃ₗᵢ[ℝ] E4 := by
  let L : E4 →ₗ[ℝ] E4 :=
    { toFun := A.1
      map_add' := A.2.1
      map_smul' := A.2.2.1 }
  have hn (x : E4) : ‖L x‖ = ‖x‖ := A.2.2.2 x
  have hi : Function.Injective L := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    rw [← hn, map_sub, hxy, sub_self, norm_zero]
  have hs : Function.Surjective L := by
    rw [← LinearMap.injective_iff_surjective]
    exact hi
  exact LinearIsometryEquiv.mk (LinearEquiv.ofBijective L ⟨hi, hs⟩) hn

private lemma checkerOrientation_apply (A : orthogonalMaps) (x : E4) :
    checkerOrientation A x = A.1 x := rfl

private lemma checkerOrientation_surjective :
    Function.Surjective checkerOrientation := by
  intro O
  let A : orthogonalMaps :=
    ⟨fun x => O x, fun x y => map_add O x y,
      fun c x => map_smul O c x, fun x => O.norm_map x⟩
  refine ⟨A, ?_⟩
  apply LinearIsometryEquiv.ext
  intro x
  exact checkerOrientation_apply A x

-- A uniform bound on the translation gives a single finite window
-- for each compactly supported test function.
lemma testEval_moved_window (X : CountingMeasure)
    (O : E4 ≃ₗᵢ[ℝ] E4) (t : E4) {R S : ℝ} (ht : ‖t‖ ≤ S)
    {f : E4 → ℝ} (hf : tsupport f ⊆ Metric.ball (0 : E4) R) :
    CountingMeasure.testEval f
        (CountingMeasure.translate t (CountingMeasure.pushIso O X)) =
      ∑ v ∈ X.window (R + S), (X.mult v : ℝ) * f (O v + t) := by
  let e : E4 ≃ E4 := O.toLinearEquiv.toEquiv.trans (Equiv.addRight t)
  change (∑' y : E4, (X.mult (O.symm (y - t)) : ℝ) * f y) = _
  rw [← e.tsum_eq (fun y : E4 => (X.mult (O.symm (y - t)) : ℝ) * f y)]
  change (∑' v : E4, (X.mult (O.symm (O v + t - t)) : ℝ) * f (O v + t)) = _
  simp only [add_sub_cancel_right, O.symm_apply_apply]
  rw [tsum_eq_sum]
  intro v hv
  by_cases hm : X.mult v = 0
  · simp [hm]
  suffices hz : f (O v + t) = 0 by rw [hz, mul_zero]
  by_contra hne
  have hmem := hf (subset_tsupport f hne)
  rw [Metric.mem_ball, dist_zero_right] at hmem
  have htri := norm_sub_le (O v + t) t
  rw [add_sub_cancel_right, O.norm_map] at htri
  exact hv ((X.finite_support (R + S)).mem_toFinset.mpr
    ⟨by linarith only [hmem, htri, ht], hm⟩)

private abbrev CheckerParameters (n : ℕ) :=
  Metric.closedBall (0 : E4) (n : ℝ) × orthogonalMaps

private def checkerAt (n : ℕ) (p : CheckerParameters n) : CountingMeasure :=
  CountingMeasure.translate p.1.1
    (CountingMeasure.pushIso (checkerOrientation p.2) CountingMeasure.d4)

private lemma continuous_checkerAt (n : ℕ) : Continuous (checkerAt n) := by
  rw [continuous_induced_rng, continuous_pi_iff]
  rintro ⟨f, hf, hcs⟩
  change Continuous (fun p : CheckerParameters n =>
    CountingMeasure.testEval f (checkerAt n p))
  obtain ⟨R, hR⟩ := hcs.isBounded.subset_ball (0 : E4)
  have heq : (fun p : CheckerParameters n =>
      CountingMeasure.testEval f (checkerAt n p)) =
      fun p : CheckerParameters n =>
        ∑ v ∈ CountingMeasure.d4.window (R + (n : ℝ)),
          (CountingMeasure.d4.mult v : ℝ) * f (p.2.1 v + p.1.1) := by
    funext p
    have ht : ‖p.1.1‖ ≤ (n : ℝ) := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using p.1.2
    simpa only [checkerAt, checkerOrientation_apply] using
      testEval_moved_window CountingMeasure.d4 (checkerOrientation p.2) p.1.1 ht hR
  rw [heq]
  have ht : Continuous (fun p : CheckerParameters n => p.1.1) :=
    continuous_subtypeVal.comp continuous_fst
  have hA : Continuous (fun p : CheckerParameters n => p.2.1) :=
    continuous_subtypeVal.comp continuous_snd
  have hterm (v : E4) : Continuous (fun p : CheckerParameters n =>
      (CountingMeasure.d4.mult v : ℝ) * f (p.2.1 v + p.1.1)) := by
    have hv : Continuous (fun p : CheckerParameters n => p.2.1 v) :=
      (continuous_apply v).comp hA
    exact continuous_const.mul (hf.comp (hv.add ht))
  have hsum (s : Finset E4) : Continuous (fun p : CheckerParameters n =>
      ∑ v ∈ s, (CountingMeasure.d4.mult v : ℝ) * f (p.2.1 v + p.1.1)) := by
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert v s hv ih =>
      simp_rw [Finset.sum_insert hv]
      exact (hterm v).add ih
  exact hsum _

private lemma isCompact_checkerAt_range (n : ℕ) :
    IsCompact (Set.range (checkerAt n)) := by
  letI : CompactSpace (Metric.closedBall (0 : E4) (n : ℝ)) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E4) (n : ℝ))
  letI : CompactSpace orthogonalMaps :=
    isCompact_iff_compactSpace.mp isCompact_orthogonalMaps
  exact isCompact_range (continuous_checkerAt n)

theorem checker_measurable :
    MeasurableSet {X : CountingMeasure | X.IsRigidD4} := by
  have heq : {X : CountingMeasure | X.IsRigidD4} =
      ⋃ n : ℕ, Set.range (checkerAt n) := by
    ext X
    rw [Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨O, t, rfl⟩
      obtain ⟨n, hn⟩ := exists_nat_gt ‖t‖
      have ht : t ∈ Metric.closedBall (0 : E4) (n : ℝ) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hn.le
      obtain ⟨A, rfl⟩ := checkerOrientation_surjective O
      exact ⟨n, (⟨t, ht⟩, A), rfl⟩
    · rintro ⟨n, p, rfl⟩
      exact ⟨checkerOrientation p.2, p.1.1, rfl⟩
  rw [heq]
  exact MeasurableSet.iUnion fun n =>
    (isCompact_checkerAt_range n).isClosed.measurableSet

end ShellRigidity
