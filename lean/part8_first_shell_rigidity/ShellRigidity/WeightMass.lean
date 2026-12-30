-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Topology.Metrizable.ContinuousMap
public import FirstShell.Defs
public import ShellRigidity.Energy

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.UnitGapBasics FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap
open scoped InnerProductSpace

set_option autoImplicit false

private lemma decayWeight_pos (x : E4) : 0 < decayWeight x := by
  unfold decayWeight
  positivity

private lemma measurable_decayWeight : Measurable decayWeight := by
  unfold decayWeight
  simp_rw [zpow_neg]
  change Measurable (fun x : E4 => ((1 + ‖x‖) ^ (6 : ℕ))⁻¹)
  fun_prop

private lemma measurable_weightedSquare (f : Field) :
    Measurable (fun x : E4 => decayWeight x * f x ^ 2) := by
  have hc : Continuous (fun x : E4 => f x ^ 2) := by fun_prop
  exact measurable_decayWeight.mul hc.measurable

theorem weight_integrable : Integrable decayWeight volume := by
  have h := integrable_one_add_norm (μ := volume) (E := E4) (r := (6 : ℝ)) (by
    rw [finrank_euclideanSpace_fin]
    norm_num)
  refine h.congr (Eventually.of_forall fun x => ?_)
  dsimp only [decayWeight]
  rw [show (-(6 : ℝ)) = ((-(6 : ℤ) : ℤ) : ℝ) by norm_num,
    Real.rpow_intCast]

theorem weightMass_bounds : 0 < weightMass ∧ weightMass < ⊤ := by
  constructor
  · refine lt_of_le_of_ne bot_le ?_
    intro hz
    have hm : Measurable (fun x : E4 => ENNReal.ofReal (decayWeight x)) :=
      ENNReal.measurable_ofReal.comp measurable_decayWeight
    have hae : ∀ᵐ x : E4 ∂volume, ENNReal.ofReal (decayWeight x) = 0 :=
      (lintegral_eq_zero_iff hm).mp hz.symm
    obtain ⟨x, hx⟩ := hae.exists
    exact (ENNReal.ofReal_pos.mpr (decayWeight_pos x)).ne' hx
  · unfold weightMass
    rw [← ofReal_integral_eq_lintegral_ofReal weight_integrable
      (Eventually.of_forall fun x => (decayWeight_pos x).le)]
    exact ENNReal.ofReal_lt_top

theorem weightedMass_finite (f : Field) :
    weightedMass f < ⊤ ↔ temperate f := by
  have he (x : E4) :
      ENNReal.ofReal (decayWeight x * f x ^ 2) =
        ‖decayWeight x * f x ^ 2‖ₑ := by
    have hn : 0 ≤ decayWeight x * f x ^ 2 :=
      mul_nonneg (decayWeight_pos x).le (sq_nonneg _)
    rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
      Real.norm_of_nonneg hn]
  unfold weightedMass
  simp_rw [he]
  change HasFiniteIntegral (fun x : E4 => decayWeight x * f x ^ 2) volume ↔
    Integrable (fun x : E4 => decayWeight x * f x ^ 2) volume
  exact ⟨fun h => ⟨(measurable_weightedSquare f).aestronglyMeasurable, h⟩,
    fun h => h.hasFiniteIntegral⟩

private lemma field_lintegral_lsc {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (F : Field → α → ℝ≥0∞)
    (hm : ∀ f, Measurable (F f))
    (hc : ∀ x, Continuous (fun f : Field => F f x)) :
    LowerSemicontinuous (fun f : Field => ∫⁻ x, F f x ∂μ) := by
  intro f a ha
  let s : Set Field := {g | (∫⁻ x, F g x ∂μ) ≤ a}
  have hcl : f ∉ closure s := by
    intro hf
    obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp hf
    have hub (n : ℕ) : (∫⁻ x, F (u n) x ∂μ) ≤ a := hu n
    apply ha.not_ge
    calc
      (∫⁻ x, F f x ∂μ) ≤
          ∫⁻ x, liminf (fun n => F (u n) x) atTop ∂μ := by
        refine lintegral_mono fun x => ?_
        have hx : Tendsto (fun n => F (u n) x) atTop (𝓝 (F f x)) :=
          ((hc x).tendsto f).comp ht
        exact hx.liminf_eq.ge
      _ ≤ liminf (fun n => ∫⁻ x, F (u n) x ∂μ) atTop :=
        lintegral_liminf_le (fun n => hm (u n))
      _ ≤ a :=
        liminf_le_of_frequently_le' (Eventually.of_forall hub).frequently
  have hn : (closure s)ᶜ ∈ 𝓝 f :=
    isClosed_closure.isOpen_compl.mem_nhds hcl
  filter_upwards [hn] with g hg
  exact lt_of_not_ge fun hle => hg (subset_closure (show g ∈ s from hle))

theorem weightedMass_lsc : LowerSemicontinuous weightedMass := by
  refine field_lintegral_lsc (volume : Measure E4)
    (fun f x => ENNReal.ofReal (decayWeight x * f x ^ 2)) ?_ ?_
  · intro f
    exact ENNReal.measurable_ofReal.comp (measurable_weightedSquare f)
  · intro x
    have hc : Continuous (fun f : Field => decayWeight x * f x ^ 2) := by
      fun_prop
    exact ENNReal.continuous_ofReal.comp hc

theorem energy_lsc : LowerSemicontinuous averagedEnergy := by
  let F : Field → E4 × E4 → ℝ≥0∞ := fun f z =>
    ENNReal.ofReal (stdKernel z.2 * decayWeight z.1 * f (z.2 + z.1) ^ 2)
  have hm (f : Field) : Measurable (F f) := by
    have hk : Measurable (fun z : E4 × E4 =>
        stdKernel z.2 * decayWeight z.1) :=
      (stdKernel_continuous.measurable.comp measurable_snd).mul
        (measurable_decayWeight.comp measurable_fst)
    have hs : Continuous (fun z : E4 × E4 => f (z.2 + z.1) ^ 2) := by
      fun_prop
    exact ENNReal.measurable_ofReal.comp (hk.mul hs.measurable)
  have he : averagedEnergy =
      (fun f : Field => ∫⁻ z, F f z ∂(volume.prod volume)) := by
    funext f
    symm
    exact lintegral_prod (F f) (hm f).aemeasurable
  rw [he]
  refine field_lintegral_lsc (volume.prod volume) F hm ?_
  intro z
  have hc : Continuous (fun f : Field =>
      stdKernel z.2 * decayWeight z.1 * f (z.2 + z.1) ^ 2) := by
    fun_prop
  exact ENNReal.continuous_ofReal.comp hc

end ShellRigidity
