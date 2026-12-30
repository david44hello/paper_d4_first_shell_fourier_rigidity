-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.ProjectionSetup
public import ShellRigidity.Tags

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FirstShell.UnitGapBasics FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

private lemma measurable_tsum_of_homogeneous_tests {α ι : Type}
    [MeasurableSpace α] (u : α → ι → ℝ)
    (h : ∀ F : ℝ → ℝ, Measurable F →
      (∀ c t : ℝ, 0 ≤ c → F (c * t) = c * F t) →
      Measurable (fun z => ∑' i, ENNReal.ofReal (F (u z i)))) :
    Measurable (fun z => ∑' i, u z i) := by
  have hid : Measurable (fun t : ℝ => t) := measurable_id
  have hnorm : Measurable (fun z => ∑' i, ENNReal.ofReal ‖u z i‖) := by
    refine h (fun t => ‖t‖) hid.norm ?_
    intro c t hc
    rw [norm_mul, Real.norm_of_nonneg hc]
  have hdiff : Measurable (fun z =>
      ∑' i, ENNReal.ofReal (‖u z i‖ - u z i)) := by
    refine h (fun t => ‖t‖ - t) (hid.norm.sub hid) ?_
    intro c t hc
    rw [norm_mul, Real.norm_of_nonneg hc, mul_sub]
  let s : Set α := {z | (∑' i, ENNReal.ofReal ‖u z i‖) < ⊤}
  have hs : MeasurableSet s := by
    have ho : IsOpen (Set.Iio (⊤ : ℝ≥0∞)) := isOpen_Iio
    exact ho.measurableSet.preimage hnorm
  have hreal (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (hsum : Summable v) :
      (∑' i, ENNReal.ofReal (v i)).toReal = ∑' i, v i := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hv hsum,
      ENNReal.toReal_ofReal (tsum_nonneg hv)]
  have he : (fun z => ∑' i, u z i) =
      s.indicator (fun z =>
        (∑' i, ENNReal.ofReal ‖u z i‖).toReal -
        (∑' i, ENNReal.ofReal (‖u z i‖ - u z i)).toReal) := by
    funext z
    by_cases hz : z ∈ s
    · rw [Set.indicator_of_mem hz]
      change (∑' i, ENNReal.ofReal ‖u z i‖) < ⊤ at hz
      have hn : Summable (fun i => ‖u z i‖) :=
        (ENNReal.summable_toReal hz.ne).congr fun i =>
          ENNReal.toReal_ofReal (norm_nonneg (u z i))
      have hu : Summable (u z) := Summable.of_norm hn
      have hd (i : ι) : 0 ≤ ‖u z i‖ - u z i := by
        rw [Real.norm_eq_abs]
        exact sub_nonneg.mpr (le_abs_self _)
      rw [hreal (fun i => ‖u z i‖) (fun i => norm_nonneg _) hn,
        hreal (fun i => ‖u z i‖ - u z i) hd (hn.sub hu),
        hn.tsum_sub hu, sub_sub_cancel]
    · rw [Set.indicator_of_notMem hz]
      apply tsum_eq_zero_of_not_summable
      intro hu
      apply hz
      change (∑' i, ENNReal.ofReal ‖u z i‖) < ⊤
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun i : ι => norm_nonneg (u z i)) hu.norm]
      exact ENNReal.ofReal_lt_top
  rw [he]
  exact ((ENNReal.measurable_toReal.comp hnorm).sub
    (ENNReal.measurable_toReal.comp hdiff)).indicator hs

theorem measurable_filtered (g : Test) :
    Measurable (Function.uncurry (filtered g)) := by
  let K : C(E4 × E4, ℝ) :=
    ⟨fun z => ((𝓕⁻ g) (z.1 - z.2)).re,
      Complex.continuous_re.comp
        ((𝓕⁻ g).continuous.comp (continuous_fst.sub continuous_snd))⟩
  let m (z : CountingMeasure × E4) : Sample := (z.1, K.curry z.2)
  have hm : Measurable m :=
    measurable_fst.prodMk (K.curry.continuous.measurable.comp measurable_snd)
  have hv : Measurable siteValue := by
    have heval : Continuous (fun q : C(E4, ℝ) × E4 => q.1 q.2) := by
      fun_prop
    have hpair : Measurable (fun a : Marked => (a.1.2, a.2)) :=
      (measurable_snd.comp measurable_fst).prodMk measurable_snd
    exact heval.measurable.comp hpair
  let u (z : CountingMeasure × E4) (p : E4) : ℝ :=
    2 * (z.1.mult p : ℝ) * K (z.2, p)
  change Measurable (fun z => ∑' p : E4, u z p)
  refine measurable_tsum_of_homogeneous_tests u ?_
  intro F hF hscale
  have ht : Measurable (fun a : Marked => ENNReal.ofReal (F (siteValue a))) :=
    ENNReal.measurable_ofReal.comp (hF.comp hv)
  have he : (fun z => ∑' p, ENNReal.ofReal (F (u z p))) =
      fun z => ∫⁻ a, ENNReal.ofReal (F (siteValue a)) ∂tagged (m z) := by
    funext z
    have hterm (p : E4) :
        ENNReal.ofReal (F (u z p)) =
          2 * ((z.1.mult p : ℝ≥0∞) * ENNReal.ofReal (F (K (z.2, p)))) := by
      have hc : 0 ≤ 2 * (z.1.mult p : ℝ) := by positivity
      dsimp only [u]
      rw [hscale _ _ hc, ENNReal.ofReal_mul hc,
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast, mul_assoc]
    have hs : Function.support (fun p => ENNReal.ofReal (F (u z p))) ⊆
        {p : E4 | z.1.mult p ≠ 0} := by
      intro p hp
      change z.1.mult p ≠ 0
      intro hz
      exact hp (by simp [hterm p, hz])
    rw [tagged_lintegral (m z) ht]
    change (∑' p, ENNReal.ofReal (F (u z p))) =
      2 * ∫⁻ p, ENNReal.ofReal (F (K (z.2, p))) ∂countingMeasureOf z.1
    rw [← tsum_subtype_eq_of_support_subset hs, countingMeasureOf,
      lintegral_sum_measure, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun p => ?_
    rw [hterm, lintegral_smul_measure, smul_eq_mul, lintegral_dirac]
  rw [he]
  exact (Measure.measurable_lintegral ht).comp (measurable_tagged.comp hm)

theorem measurable_raw (g : ℕ → Test) :
    Measurable (Function.uncurry (raw g)) := by
  let d (z : CountingMeasure × E4) (n : ℕ) : ℝ :=
    filtered (g (n + 1)) z.1 z.2 - filtered (g n) z.1 z.2
  have hd (n : ℕ) : Measurable (fun z => d z n) :=
    (measurable_filtered (g (n + 1))).sub (measurable_filtered (g n))
  have hs : Measurable (fun z => ∑' n, d z n) := by
    refine measurable_tsum_of_homogeneous_tests d ?_
    intro F hF _
    have he : (fun z => ∑' n, ENNReal.ofReal (F (d z n))) =
        fun z => ⨆ N : ℕ, ∑ n ∈ Finset.range N, ENNReal.ofReal (F (d z n)) :=
      funext fun z => ENNReal.tsum_eq_iSup_nat
    rw [he]
    exact Measurable.iSup fun N => Finset.measurable_sum _ fun n _ =>
      ENNReal.measurable_ofReal.comp (hF.comp (hd n))
  exact (measurable_filtered (g 0)).add hs

end ShellRigidity
