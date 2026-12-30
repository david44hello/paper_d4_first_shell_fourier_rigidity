-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.ProjectionSetup
public import ShellRigidity.Multiplication
public import ShellRigidity.ConvolutionIdentity
public import ShellRigidity.FilterSum

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FirstShell.UnitGapBasics FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem smear_filtered {X : CountingMeasure} (ht : X.TranslationBounded) (hx : X.UnitGap)
    {B g : Test} (hb : probe B) (hg : probe g) :
    Integrable (fun y => physical B (-y) * filtered g X y) volume ∧
      smear (physical B) (filtered g X) 0 = filtered (multiplyTest B g) X 0 := by
  let S : Set E4 := {p | X.mult p ≠ 0}
  have hS : S.Countable := by
    refine (Set.countable_iUnion fun n : ℕ =>
      (X.finite_support (n : ℝ)).countable).mono ?_
    intro p hp
    obtain ⟨n, hn⟩ := exists_nat_gt ‖p‖
    exact Set.mem_iUnion.mpr ⟨n, hn, hp⟩
  haveI : Countable S := hS.to_subtype
  let w (p : E4) : ℝ := 2 * (X.mult p : ℝ)
  have hw (p : E4) : 0 ≤ w p := by
    dsimp only [w]
    positivity
  have hrestrict (u : E4 → ℝ) :
      (∑' p : S, w p.1 * u p.1) = ∑' p : E4, w p * u p := by
    refine tsum_subtype_eq_of_support_subset
      (s := S) (f := fun p : E4 => w p * u p) ?_
    intro p hp
    change X.mult p ≠ 0
    intro hz
    exact hp (by simp [w, hz])
  let f (p : S) (y : E4) : ℝ :=
    physical B (-y) * (w p.1 * physical g (y - p.1))
  have hc (u : Test) : Continuous (physical u) :=
    Complex.continuous_re.comp (𝓕⁻ u).continuous
  have hf (p : S) : Continuous (f p) :=
    ((hc B).comp continuous_neg).mul
      (continuous_const.mul ((hc g).comp (continuous_id.sub continuous_const)))
  have hsum (y : E4) :
      (∑' p : S, f p y) = physical B (-y) * filtered g X y := by
    change (∑' p : S, physical B (-y) * (w p.1 * physical g (y - p.1))) =
      physical B (-y) * ∑' p : E4, w p * physical g (y - p)
    rw [tsum_mul_left, hrestrict (fun p => physical g (y - p))]
  obtain ⟨C, hC, hbound⟩ := filter_sum g
  let D (y : E4) : ℝ := |physical B (-y)| * C
  have hD : Integrable D volume :=
    (physical_neg_integrable B).abs.mul_const C
  have hnorm (y : E4) :
      Summable (fun p : S => ‖f p y‖) ∧ (∑' p : S, ‖f p y‖) ≤ D y := by
    obtain ⟨hs, hle⟩ := hbound X ht hx y
    have he (p : S) : ‖f p y‖ =
        |physical B (-y)| * (w p.1 * |physical g (y - p.1)|) := by
      dsimp only [f]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hw p.1)]
    simp_rw [he]
    constructor
    · have hs' : Summable (fun p : S => w p.1 * |physical g (y - p.1)|) :=
        hs.subtype (fun p => p ∈ S)
      exact hs'.mul_left _
    · rw [tsum_mul_left, hrestrict (fun p => |physical g (y - p)|)]
      exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
  have hfin : (∑' p : S, ∫⁻ y, ‖f p y‖ₑ ∂volume) ≠ ⊤ := by
    rw [← lintegral_tsum (μ := volume)
      (f := fun (p : S) (y : E4) => ‖f p y‖ₑ)
      (fun p => (hf p).measurable.enorm.aemeasurable)]
    have hi : (∫⁻ y, ‖D y‖ₑ ∂volume) < ⊤ := hD.hasFiniteIntegral
    refine ne_of_lt (lt_of_le_of_lt ?_ hi)
    refine lintegral_mono fun y => ?_
    have henorm (a : ℝ) : ‖a‖ₑ = ENNReal.ofReal ‖a‖ := by
      rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
    have hDy : 0 ≤ D y := mul_nonneg (abs_nonneg _) hC
    simp_rw [henorm]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun p : S => norm_nonneg (f p y)) (hnorm y).1,
      Real.norm_of_nonneg hDy]
    exact ENNReal.ofReal_le_ofReal (hnorm y).2
  constructor
  · have hnn (u : S → E4 → ℝ) (hu : ∀ p, Continuous (u p))
        (hu₀ : ∀ p y, 0 ≤ u p y) (hus : ∀ y, Summable fun p => u p y) :
        Measurable (fun y => ∑' p, u p y) := by
      have hm : Measurable (fun y => ∑' p, ENNReal.ofReal (u p y)) := by
        simp_rw [ENNReal.tsum_eq_iSup_sum]
        exact Measurable.iSup fun s => Finset.measurable_fun_sum s fun p _ =>
          ENNReal.measurable_ofReal.comp (hu p).measurable
      have he : (fun y => ∑' p, u p y) =
          fun y => (∑' p, ENNReal.ofReal (u p y)).toReal := by
        funext y
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun p => hu₀ p y) (hus y),
          ENNReal.toReal_ofReal (tsum_nonneg fun p => hu₀ p y)]
      rw [he]
      exact ENNReal.measurable_toReal.comp hm
    have hn (y : E4) : Summable (fun p : S => ‖f p y‖) := (hnorm y).1
    have hs (y : E4) : Summable (fun p : S => f p y) :=
      Summable.of_norm (hn y)
    have hm : Measurable (fun y => ∑' p : S, f p y) := by
      have he : (fun y => ∑' p : S, f p y) =
          fun y => (∑' p : S, ‖f p y‖) - ∑' p : S, (‖f p y‖ - f p y) := by
        funext y
        rw [(hn y).tsum_sub (hs y), sub_sub_cancel]
      rw [he]
      refine (hnn (fun p y => ‖f p y‖) (fun p => (hf p).norm)
        (fun _ _ => norm_nonneg _) hn).sub ?_
      refine hnn (fun p y => ‖f p y‖ - f p y)
        (fun p => (hf p).norm.sub (hf p)) ?_ (fun y => (hn y).sub (hs y))
      intro p y
      rw [Real.norm_eq_abs]
      exact sub_nonneg.mpr (le_abs_self _)
    rw [← funext hsum]
    refine hD.mono' hm.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    exact (norm_tsum_le_tsum_norm (hn y)).trans (hnorm y).2
  · have hfm (p : S) : AEStronglyMeasurable (f p) volume :=
      (hf p).aestronglyMeasurable
    calc
      smear (physical B) (filtered g X) 0 =
          ∫ y, ∑' p : S, f p y ∂volume := by
        simp only [smear, zero_sub, hsum]
      _ = ∑' p : S, ∫ y, f p y ∂volume :=
        MeasureTheory.integral_tsum hfm hfin
      _ = ∑' p : S, w p.1 * physical (multiplyTest B g) (-p.1) := by
        refine tsum_congr fun p => ?_
        have he (y : E4) :
            f p y = w p.1 * (physical B (-y) * physical g (y - p.1)) :=
          mul_left_comm _ _ _
        rw [funext he, integral_const_mul, physical_product hb hg p.1]
      _ = filtered (multiplyTest B g) X 0 := by
        simpa only [filtered, zero_sub, w, physical] using
          hrestrict (fun p => physical (multiplyTest B g) (-p))

end ShellRigidity
