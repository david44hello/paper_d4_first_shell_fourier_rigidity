-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Transport

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem measurable_tagged : Measurable tagged := by
  refine Measure.measurable_of_measurable_coe tagged fun s hs => ?_
  have hrect {a : Set Sample} {b : Set E4} (ha : MeasurableSet a)
      (hb : MeasurableSet b) (ω : Sample) :
      tagged ω (a ×ˢ b) =
        a.indicator (fun ν : Sample => (2 : ℝ≥0∞) * countingMeasureOf ν.1 b) ω := by
    have hm : Measurable (Prod.mk ω : E4 → Marked) :=
      measurable_const.prodMk measurable_id
    have hpre : Prod.mk ω ⁻¹' (a ×ˢ b) = if ω ∈ a then b else ∅ := by
      ext p
      by_cases hω : ω ∈ a <;> simp [Set.mem_prod, hω]
    rw [tagged, Measure.map_apply hm (ha.prod hb), Measure.smul_apply,
      smul_eq_mul, hpre]
    by_cases hω : ω ∈ a <;> simp [Set.indicator, hω]
  have hrect_meas {a : Set Sample} {b : Set E4} (ha : MeasurableSet a)
      (hb : MeasurableSet b) :
      Measurable (fun ω : Sample => tagged ω (a ×ˢ b)) := by
    rw [funext (hrect ha hb)]
    have hm : Measurable (fun ω : Sample => countingMeasureOf ω.1 b) :=
      (Measure.measurable_coe hb).comp (measurable_countingMeasureOf.comp measurable_fst)
    exact (measurable_const.mul hm).indicator ha
  let B (n : ℕ) := Metric.ball (0 : E4) (n : ℝ)
  let W (n : ℕ) : Set Marked := Set.univ ×ˢ B n
  have hball (n : ℕ) (t : Set Marked) (ht : MeasurableSet t) :
      Measurable (fun ω : Sample => tagged ω (t ∩ W n)) := by
    have hB : MeasurableSet (B n) := Metric.isOpen_ball.measurableSet
    have hW : MeasurableSet (W n) := MeasurableSet.univ.prod hB
    have hW_meas : Measurable (fun ω : Sample => tagged ω (W n)) :=
      hrect_meas MeasurableSet.univ hB
    have hW_fin (ω : Sample) : tagged ω (W n) < ⊤ := by
      change tagged ω ((Set.univ : Set Sample) ×ˢ B n) < ⊤
      rw [hrect MeasurableSet.univ hB ω, Set.indicator_of_mem (Set.mem_univ ω)]
      exact ENNReal.mul_lt_top (by norm_num) (countingMeasureOf_ball_lt_top ω.1 n)
    refine MeasurableSpace.induction_on_inter
      (C := fun u _ => Measurable (fun ω : Sample => tagged ω (u ∩ W n)))
      (s := Set.image2 (· ×ˢ ·) {a : Set Sample | MeasurableSet a}
        {b : Set E4 | MeasurableSet b})
      generateFrom_prod.symm
      (by
        rintro _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ _ ⟨a₂, ha₂, b₂, hb₂, rfl⟩ _
        exact ⟨a₁ ∩ a₂, Set.mem_setOf_eq.mpr
          (MeasurableSet.inter (Set.mem_setOf_eq.mp ha₁) (Set.mem_setOf_eq.mp ha₂)),
          b₁ ∩ b₂, Set.mem_setOf_eq.mpr
          (MeasurableSet.inter (Set.mem_setOf_eq.mp hb₁) (Set.mem_setOf_eq.mp hb₂)),
          Set.prod_inter_prod.symm⟩)
      ?_ ?_ ?_ ?_ t ht
    · simp
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      simp only [W, Set.prod_inter_prod, Set.inter_univ]
      exact hrect_meas ha (MeasurableSet.inter hb hB)
    · intro u hu ih
      have hsub : (fun ω : Sample => tagged ω (uᶜ ∩ W n)) =
          fun ω => tagged ω (W n) - tagged ω (u ∩ W n) := by
        funext ω
        have hdiff : uᶜ ∩ W n = W n \ (u ∩ W n) := by
          ext x
          simp [and_comm]
        rw [hdiff, measure_diff Set.inter_subset_right (hu.inter hW).nullMeasurableSet
          (lt_of_le_of_lt (measure_mono Set.inter_subset_right) (hW_fin ω)).ne]
      rw [hsub]
      exact hW_meas.sub ih
    · intro f hdisj hf ih
      have hunion : (fun ω : Sample => tagged ω ((⋃ i, f i) ∩ W n)) =
          fun ω => ⨆ N : ℕ, ∑ i ∈ Finset.range N, tagged ω (f i ∩ W n) := by
        funext ω
        rw [Set.iUnion_inter, measure_iUnion]
        · exact ENNReal.tsum_eq_iSup_nat
        · exact fun i j hij =>
            (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left
        · exact fun i => (hf i).inter hW
      rw [hunion]
      exact Measurable.iSup fun N => Finset.measurable_sum _ fun i _ => ih i
  have hsup : (fun ω : Sample => tagged ω s) =
      fun ω => ⨆ n : ℕ, tagged ω (s ∩ W n) := by
    funext ω
    have hunion : s = ⋃ n : ℕ, s ∩ W n := by
      ext a
      constructor
      · intro ha
        obtain ⟨n, hn⟩ := exists_nat_gt ‖a.2‖
        have hp : a.2 ∈ B n := by
          simpa only [B, Metric.mem_ball, dist_zero_right] using hn
        exact Set.mem_iUnion.mpr ⟨n, ha, Set.mem_univ a.1, hp⟩
      · intro ha
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ha
        exact hn.1
    have hmono : Monotone (fun n : ℕ => s ∩ W n) := by
      intro i j hij
      have hBij : B i ⊆ B j := Metric.ball_subset_ball (by exact_mod_cast hij)
      exact Set.inter_subset_inter_right s
        (Set.prod_mono (Set.Subset.refl _) hBij)
    conv_lhs => rw [hunion]
    exact hmono.measure_iUnion
  rw [hsup]
  exact Measurable.iSup fun n => hball n s hs

theorem tagged_lintegral (ω : Sample) {f : Marked → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ a, f a ∂tagged ω) = 2 * ∫⁻ p, f (ω, p) ∂countingMeasureOf ω.1 := by
  have hm : Measurable (Prod.mk ω : E4 → Marked) :=
    measurable_const.prodMk measurable_id
  rw [tagged, lintegral_map hf hm, lintegral_smul_measure, smul_eq_mul]

end ShellRigidity
