-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Transport
public import ShellRigidity.Tags

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

private theorem counting_null_iff (X : CountingMeasure) {s : Set E4}
    (hs : MeasurableSet s) :
    countingMeasureOf X s = 0 ↔ ∀ x, X.mult x ≠ 0 → x ∉ s := by
  constructor
  · intro h x hx hxs
    have hle : (X.mult x : ℝ≥0∞) ≤ countingMeasureOf X s := by
      rw [countingMeasureOf_apply X hs]
      refine le_trans ?_ (ENNReal.le_tsum
        (⟨x, hx⟩ : {y : E4 // X.mult y ≠ 0}))
      simp [hxs]
    rw [h] at hle
    have hx' : (X.mult x : ℝ≥0∞) ≠ 0 := by exact_mod_cast hx
    exact hx' (le_antisymm hle bot_le)
  · intro h
    rw [countingMeasureOf_apply X hs]
    have hz (y : {x : E4 // X.mult x ≠ 0}) :
        (if y.1 ∈ s then (X.mult y.1 : ℝ≥0∞) else 0) = 0 :=
      if_neg (h y.1 y.2)
    exact (tsum_congr hz).trans tsum_zero

private theorem sites_null_iff {J : Measure Sample} {s : Set Marked}
    (hs : MeasurableSet s) :
    sites J s = 0 ↔
      ∀ᵐ ω ∂J, ∀ x, ω.1.mult x ≠ 0 → (ω, x) ∉ s := by
  have htag (ω : Sample) :
      tagged ω s = 0 ↔ ∀ x, ω.1.mult x ≠ 0 → (ω, x) ∉ s := by
    have hmk : Measurable (Prod.mk ω : E4 → Marked) :=
      measurable_const.prodMk measurable_id
    have htwo : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    rw [tagged, Measure.map_apply hmk hs, Measure.smul_apply, smul_eq_mul]
    simp only [mul_eq_zero, htwo, false_or]
    exact counting_null_iff ω.1 (hs.preimage hmk)
  have hm : Measurable (fun ω : Sample => tagged ω s) :=
    (Measure.measurable_coe hs).comp measurable_tagged
  rw [sites, Measure.bind_apply hs measurable_tagged.aemeasurable,
    lintegral_eq_zero_iff hm]
  change (∀ᵐ ω ∂J, tagged ω s = 0) ↔ _
  constructor
  · intro h
    exact h.mono fun ω hω => (htag ω).mp hω
  · intro h
    exact h.mono fun ω hω => (htag ω).mpr hω

theorem lift_ae {J : Measure Sample} {p : Sample → Prop}
    (h : ∀ᵐ ω ∂J, p ω) : ∀ᵐ a ∂sites J, p a.1 := by
  obtain ⟨s, hsub, hs, hs0⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp h)
  have havoid : ∀ᵐ ω ∂J, ω ∉ s := by
    rw [ae_iff]
    exact measure_mono_null (fun _ hn => not_not.mp hn) hs0
  have hpre : sites J (Prod.fst ⁻¹' s) = 0 := by
    apply (sites_null_iff (J := J) (hs.preimage measurable_fst)).mpr
    exact havoid.mono fun ω hω _ _ => hω
  rw [ae_iff]
  exact measure_mono_null (fun a ha => hsub ha) hpre

/-- A point of zero multiplicity lies in a ball of zero counting measure.
A countable dense family of centers and rational radii suffices. -/
theorem measurableSet_actual : MeasurableSet {a : Marked | actual a} := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq E4
  let B (i : ℕ × ℚ) : Set E4 := Metric.ball (d i.1) (i.2 : ℝ)
  have hB (i : ℕ × ℚ) : MeasurableSet (B i) :=
    Metric.isOpen_ball.measurableSet
  let W (i : ℕ × ℚ) : Set Marked :=
    {a | a.2 ∈ B i ∧ countingMeasureOf a.1.1 (B i) = 0}
  have hW (i : ℕ × ℚ) : MeasurableSet (W i) := by
    have hX : Measurable (fun a : Marked => a.1.1) :=
      measurable_fst.comp measurable_fst
    have hm : Measurable (fun a : Marked => countingMeasureOf a.1.1 (B i)) :=
      ((Measure.measurable_coe (hB i)).comp measurable_countingMeasureOf).comp hX
    exact ((hB i).preimage measurable_snd).inter
      ((measurableSet_singleton 0).preimage hm)
  have heq : {a : Marked | actual a}ᶜ = ⋃ i : ℕ × ℚ, W i := by
    ext a
    change (¬ actual a) ↔ a ∈ ⋃ i : ℕ × ℚ, W i
    rw [Set.mem_iUnion]
    constructor
    · intro ha
      let R : ℝ := ‖a.2‖ + 1
      let F : Set E4 := {y | ‖y‖ < R ∧ a.1.1.mult y ≠ 0}
      have hF : F.Finite := a.1.1.finite_support R
      let V := Metric.ball (0 : E4) R ∩ Fᶜ
      have hV : IsOpen V :=
        Metric.isOpen_ball.inter hF.isClosed.isOpen_compl
      have hxV : a.2 ∈ V := by
        refine ⟨?_, fun hx => ha hx.2⟩
        rw [Metric.mem_ball, dist_zero_right]
        exact lt_add_of_pos_right _ one_pos
      obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hV a.2 hxV
      obtain ⟨q, hq, hqε⟩ := exists_rat_btwn (half_pos hε)
      obtain ⟨_, ⟨n, rfl⟩, hn⟩ :=
        Metric.mem_closure_iff.mp (hd a.2) (q : ℝ) hq
      refine ⟨(n, q), Metric.mem_ball.mpr hn, ?_⟩
      apply (counting_null_iff a.1.1 (hB (n, q))).mpr
      intro y hy hyB
      have hyd : dist y (d n) < (q : ℝ) := Metric.mem_ball.mp hyB
      have hyε : dist y a.2 < ε := by
        have htri := dist_triangle y (d n) a.2
        rw [dist_comm (d n) a.2] at htri
        linarith only [htri, hyd, hn, hqε]
      have hyV := hsub (Metric.mem_ball.mpr hyε)
      have hyr : ‖y‖ < R := by
        simpa only [Metric.mem_ball, dist_zero_right] using hyV.1
      exact hyV.2 ⟨hyr, hy⟩
    · rintro ⟨i, hi⟩ ha
      exact (counting_null_iff a.1.1 (hB i)).mp hi.2 a.2 ha hi.1
  have hneg : MeasurableSet {a : Marked | actual a}ᶜ := by
    rw [heq]
    exact MeasurableSet.iUnion hW
  simpa only [compl_compl] using hneg.compl

theorem actual_ae {J : Measure Sample} : ∀ᵐ a ∂sites J, actual a := by
  rw [ae_iff]
  apply (sites_null_iff (J := J) measurableSet_actual.compl).mpr
  exact Eventually.of_forall fun ω x hx hbad => hbad hx

theorem all_sites {J : Measure Sample} {p : Marked → Prop}
    (h : ∀ᵐ a ∂sites J, p a) :
    ∀ᵐ ω ∂J, ∀ x, ω.1.mult x ≠ 0 → p (ω, x) := by
  obtain ⟨s, hsub, hs, hs0⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp h)
  have havoid := (sites_null_iff (J := J) hs).mp hs0
  filter_upwards [havoid] with ω hω x hx
  by_contra hbad
  exact hω x hx (hsub hbad)

end ShellRigidity
