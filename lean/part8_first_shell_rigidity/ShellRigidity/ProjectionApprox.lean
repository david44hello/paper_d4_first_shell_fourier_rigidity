-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import FirstShell.Defs
public import ShellRigidity.Filters

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FirstShell.UnitGapBasics FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

private theorem smooth_selection_cutoff {A U : Set E4}
    (hA : IsCompact A) (hU : IsOpen U) (hAU : A ⊆ U) :
    ∃ f : E4 → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧
      (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ A, f x = 1) ∧ ∀ x ∉ U, f x = 0 := by
  have hloc (x : E4) :
      ∃ b : ContDiffBump x, x ∈ A → Metric.closedBall x b.rOut ⊆ U := by
    by_cases hx : x ∈ A
    · obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU x (hAU hx)
      refine ⟨⟨r / 4, r / 2, by linarith, by linarith⟩, fun _ => ?_⟩
      exact (Metric.closedBall_subset_ball (half_lt_self hr)).trans hrU
    · exact ⟨⟨1, 2, one_pos, one_lt_two⟩, fun h => (hx h).elim⟩
  choose b hb using hloc
  obtain ⟨s, hs, hcov⟩ := hA.elim_nhds_subcover
    (fun x => Metric.ball x (b x).rIn)
    (fun x _ => Metric.ball_mem_nhds x (b x).rIn_pos)
  have hprod (t : Finset E4) :
      ContDiff ℝ (⊤ : ℕ∞) (fun x => ∏ y ∈ t, (1 - b y x)) ∧
      ∀ x, (∏ y ∈ t, (1 - b y x)) ∈ Set.Icc (0 : ℝ) 1 := by
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact ⟨contDiff_const, fun _ => ⟨zero_le_one, le_rfl⟩⟩
    | @insert y t hy ih =>
      simp_rw [Finset.prod_insert hy]
      refine ⟨(contDiff_const.sub (b y).contDiff).mul ih.1, fun x => ?_⟩
      have hl : 0 ≤ 1 - b y x := sub_nonneg.mpr (b y).le_one
      have hu : 1 - b y x ≤ 1 := sub_le_self 1 ((b y).nonneg' x)
      exact ⟨mul_nonneg hl (ih.2 x).1, mul_le_one₀ hu (ih.2 x).1 (ih.2 x).2⟩
  refine ⟨fun x => 1 - ∏ y ∈ s, (1 - b y x),
    contDiff_const.sub (hprod s).1, ?_, ?_, ?_⟩
  · intro x
    exact ⟨sub_nonneg.mpr ((hprod s).2 x).2, sub_le_self 1 ((hprod s).2 x).1⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hcov hx)
    have hz : (∏ z ∈ s, (1 - b z x)) = 0 := by
      refine Finset.prod_eq_zero hy ?_
      rw [(b y).one_of_mem_closedBall (Metric.ball_subset_closedBall hxy), sub_self]
    simpa only [hz, sub_zero]
  · intro x hx
    have hone : (∏ y ∈ s, (1 - b y x)) = 1 := by
      refine Finset.prod_eq_one fun y hy => ?_
      have hz : b y x = 0 := by
        by_contra hne
        have hm := subset_tsupport (b y) hne
        rw [(b y).tsupport_eq] at hm
        exact hx (hb y (hs y hy) hm)
      rw [hz, sub_zero]
    simp only [hone, sub_self]

private theorem selection_cutoff_approx {η : Measure E4}
    [IsFiniteMeasureOnCompacts η] {S : Set E4} (hs : selection S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : E4 → ℝ) (D : Set E4),
      ContDiff ℝ (⊤ : ℕ∞) f ∧
      (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧
      Function.support f ⊆ Metric.closedBall (0 : E4) 2 ∧
      MeasurableSet D ∧ η D ≤ ENNReal.ofReal ε ∧
      ∀ x ∉ D, f x = if x ∈ S then 1 else 0 := by
  let B := Metric.closedBall (0 : E4) 2
  have hB : IsCompact B := isCompact_closedBall (0 : E4) 2
  have hSb : S ⊆ Metric.ball (0 : E4) 2 := by
    intro x hx
    rw [Metric.mem_ball, Metric.mem_sphere.mp (hs.2.1 hx)]
    exact one_lt_two
  have hinner (T : Set E4) (hT : MeasurableSet T) (hTB : T ⊆ B) :
      ∃ K ⊆ T, IsCompact K ∧ η (T \ K) < ENNReal.ofReal (ε / 2) := by
    have hfin : η T < ⊤ :=
      lt_of_le_of_lt (measure_mono hTB) hB.measure_lt_top
    have hpos : 0 < ENNReal.ofReal (ε / 2) :=
      ENNReal.ofReal_pos.mpr (half_pos hε)
    apply hT.exists_isCompact_diff_lt <;>
      first | exact hfin.ne | exact hpos.ne' | exact hfin | exact hpos
  obtain ⟨A, hAS, hA, hAμ⟩ :=
    hinner S hs.1 (hSb.trans Metric.ball_subset_closedBall)
  obtain ⟨C, hCB, hC, hCμ⟩ :=
    hinner (B \ S) (hB.measurableSet.diff hs.1) (fun _ h => h.1)
  let U := Metric.ball (0 : E4) 2 ∩ Cᶜ
  have hU : IsOpen U := Metric.isOpen_ball.inter hC.isClosed.isOpen_compl
  have hAU : A ⊆ U := by
    intro x hx
    exact ⟨hSb (hAS hx), fun h => (hCB h).2 (hAS hx)⟩
  obtain ⟨f, hfd, hfr, hfA, hfU⟩ := smooth_selection_cutoff hA hU hAU
  let D := (S \ A) ∪ ((B \ S) \ C)
  have hD : MeasurableSet D :=
    (hs.1.diff hA.measurableSet).union
      ((hB.measurableSet.diff hs.1).diff hC.measurableSet)
  have hfs : Function.support f ⊆ B := by
    intro x hx
    by_contra h
    exact hx (hfU x (fun hu => h (Metric.ball_subset_closedBall hu.1)))
  refine ⟨f, D, hfd, hfr, hfs, hD, ?_, ?_⟩
  · calc
      η D ≤ η (S \ A) + η ((B \ S) \ C) := measure_union_le _ _
      _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
        add_le_add hAμ.le hCμ.le
      _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
  · intro x hx
    by_cases h : x ∈ S
    · rw [if_pos h]
      apply hfA x
      by_contra hxA
      exact hx (Or.inl ⟨h, hxA⟩)
    · rw [if_neg h]
      apply hfU x
      intro hu
      exact hx (Or.inr ⟨⟨Metric.ball_subset_closedBall hu.1, h⟩, hu.2⟩)

private theorem selection_probe_approx {η : Measure E4}
    [IsFiniteMeasureOnCompacts η]
    (hneg : ∀ s : Set E4, MeasurableSet s → η (Neg.neg ⁻¹' s) = η s)
    {S : Set E4} (hs : selection S) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : 𝓢(E4, ℂ),
      tsupport g ⊆ Metric.closedBall (0 : E4) 2 ∧ probe g ∧
      Integrable (fun ξ => ‖g ξ - S.indicator (fun _ => (1 : ℂ)) ξ‖ ^ 2) η ∧
      (∫ ξ, ‖g ξ - S.indicator (fun _ => (1 : ℂ)) ξ‖ ^ 2 ∂η) ≤ ε := by
  obtain ⟨f, D, hfd, hfr, hfs, hD, hDμ, hfD⟩ :=
    selection_cutoff_approx (η := η) hs (half_pos hε)
  let E := D ∪ Neg.neg ⁻¹' D
  have hE : MeasurableSet E := hD.union (hD.preimage measurable_neg)
  have hEμ : η E ≤ ENNReal.ofReal ε := by
    calc
      η E ≤ η D + η (Neg.neg ⁻¹' D) := measure_union_le _ _
      _ = η D + η D := by rw [hneg D hD]
      _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
        add_le_add hDμ hDμ
      _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
  let F : E4 → ℝ := fun x => f x * f (-x)
  have hFd : ContDiff ℝ (⊤ : ℕ∞) F :=
    hfd.mul (hfd.comp contDiff_neg)
  have hFr (x : E4) : F x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (hfr x).1 (hfr (-x)).1,
      mul_le_one₀ (hfr x).2 (hfr (-x)).1 (hfr (-x)).2⟩
  have hsupp : Function.support (fun x => (F x : ℂ)) ⊆
      Metric.closedBall (0 : E4) 2 := by
    intro x hx
    apply hfs
    change f x ≠ 0
    intro hz
    exact hx (by simp [F, hz])
  have hcs : HasCompactSupport (fun x => (F x : ℂ)) :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : E4) 2) hsupp
  let g : 𝓢(E4, ℂ) :=
    hcs.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hFd)
  have hg (x : E4) : g x = (F x : ℂ) := rfl
  have hgs : tsupport g ⊆ Metric.closedBall (0 : E4) 2 :=
    closure_minimal hsupp Metric.isClosed_closedBall
  have hgp : probe g := by
    refine ⟨hcs, fun x => ⟨?_, ?_⟩⟩
    · rw [hg, hg]
      simp only [F, neg_neg, mul_comm]
    · rw [hg, Complex.ofReal_im]
  let χ : E4 → ℂ := S.indicator (fun _ => (1 : ℂ))
  have hmatch (x : E4) (hx : x ∉ E) : g x = χ x := by
    have hxD : x ∉ D := fun h => hx (Or.inl h)
    have hnxD : -x ∉ D := fun h => hx (Or.inr h)
    rw [hg]
    dsimp only [F, χ]
    rw [hfD x hxD, hfD (-x) hnxD]
    by_cases h : x ∈ S
    · rw [Set.indicator_of_mem h, if_pos h, if_pos ((hs.2.2 x).mp h),
        one_mul, Complex.ofReal_one]
    · rw [Set.indicator_of_notMem h, if_neg h, zero_mul, Complex.ofReal_zero]
  let err : E4 → ℝ := fun x => ‖g x - χ x‖ ^ 2
  have herr : Measurable err := by
    have hχ : Measurable χ := measurable_const.indicator hs.1
    have hn : Continuous (fun z : ℂ => ‖z‖ ^ 2) := continuous_id.norm.pow 2
    exact hn.measurable.comp (g.continuous.measurable.sub hχ)
  have hdom (x : E4) :
      err x ≤ E.indicator (fun _ => (1 : ℝ)) x := by
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx]
      have hl : 0 ≤ F x := (hFr x).1
      have hu : F x ≤ 1 := (hFr x).2
      have hn : ‖g x - χ x‖ ≤ 1 := by
        rw [hg]
        dsimp only [χ]
        by_cases h : x ∈ S
        · rw [Set.indicator_of_mem h, ← Complex.ofReal_one, ← Complex.ofReal_sub,
            Complex.norm_real, Real.norm_eq_abs]
          exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hu]⟩
        · rw [Set.indicator_of_notMem h, sub_zero, Complex.norm_real,
            Real.norm_of_nonneg hl]
          exact hu
      simpa only [err, one_pow] using pow_le_pow_left₀ (norm_nonneg _) hn 2
    · rw [Set.indicator_of_notMem hx]
      simp [err, hmatch x hx]
  have hfin : η E ≠ ⊤ := (lt_of_le_of_lt hEμ ENNReal.ofReal_lt_top).ne
  have hmajor : Integrable (E.indicator (fun _ => (1 : ℝ))) η :=
    (integrableOn_const hfin).integrable_indicator hE
  have hint : Integrable err η := by
    refine hmajor.mono' herr.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ err x from sq_nonneg _)]
    exact hdom x
  refine ⟨g, hgs, hgp, hint, ?_⟩
  calc
    (∫ x, err x ∂η) ≤ ∫ x, E.indicator (fun _ => (1 : ℝ)) x ∂η :=
      integral_mono hint hmajor hdom
    _ = η.real E := by
      rw [integral_indicator hE, setIntegral_const, smul_eq_mul, mul_one]
    _ ≤ ε := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hEμ
      rw [ENNReal.toReal_ofReal hε.le] at h
      exact h

theorem select_approx {η : Measure E4} [IsFiniteMeasureOnCompacts η]
    (hneg : ∀ s : Set E4, MeasurableSet s → η (Neg.neg ⁻¹' s) = η s)
    {S : Set E4} (hs : selection S) :
    ∃ (g : ℕ → 𝓢(E4, ℂ)) (K : Set E4), IsCompact K ∧
      (∀ n, tsupport (g n) ⊆ K ∧ probe (g n)) ∧
      (∀ n, Integrable
        (fun ξ => ‖g n ξ - S.indicator (fun _ => (1 : ℂ)) ξ‖ ^ 2) η) ∧
      Tendsto (fun n => ∫ ξ,
        ‖g n ξ - S.indicator (fun _ => (1 : ℂ)) ξ‖ ^ 2 ∂η) atTop (𝓝 0) := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by
    dsimp only [ε]
    positivity
  have hlim : Tendsto ε atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hstep (n : ℕ) := selection_probe_approx hneg hs (hε n)
  choose g hK hp hint hbound using hstep
  refine ⟨g, Metric.closedBall (0 : E4) 2, isCompact_closedBall _ _,
    fun n => ⟨hK n, hp n⟩, hint, ?_⟩
  exact squeeze_zero (fun n => integral_nonneg fun ξ => sq_nonneg _) hbound hlim

end ShellRigidity
