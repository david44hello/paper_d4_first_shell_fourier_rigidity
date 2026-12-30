-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.ProjectionSetup
public import ShellRigidity.Multiplication
public import ShellRigidity.FilterShift
public import ShellRigidity.FilterMeasurable
public import ShellRigidity.SmearSchwartz
public import ShellRigidity.SmearControl
public import ShellRigidity.SmearDeriv
public import ShellRigidity.RegHelm

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FirstShell.UnitGapBasics FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem projected_smooth {g : ℕ → Test} {X : CountingMeasure}
    (hu : weightOK (raw g X)) (B : Test) :
    ContDiff ℝ (⊤ : ℕ∞) (projected g B X) := by
  have hp : Measurable (fun y : E4 => (X, y)) :=
    measurable_const.prodMk measurable_id
  have hm : Measurable (raw g X) := (measurable_raw g).comp hp
  obtain ⟨k, hk⟩ := physical_test B
  change ContDiff ℝ (⊤ : ℕ∞) (smear (physical B) (raw g X))
  rw [← funext hk]
  exact smear_smooth hm hu k

theorem projected_mono {P : Measure CountingMeasure} {g : ℕ → Test}
    (hu : ∀ᵐ X ∂P, weightOK (raw g X))
    (hz : ∀ B, zeroBand B → ∀ᵐ X ∂P, ∀ x, projected g B X x = 0)
    {B : Test} (hb : probe B) :
    ∀ᵐ X ∂P, mono (smoothing g B X) := by
  obtain ⟨D, _, hD, hzD⟩ := physical_laplace B
  obtain ⟨k, hk⟩ := physical_test B
  have hk' : (k : E4 → ℝ) = physical B := funext hk
  let ev (e : E4) : (E4 →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ e
  have hhelm (f : E4 → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (z : E4) :
      helm f z =
        (∑ i : Fin 4, direct (axis i) (direct (axis i) f) z) +
          4 * Real.pi ^ 2 * f z := by
    have hDf : ContDiff ℝ 1 (fderiv ℝ f) :=
      hf.fderiv_right (by simp)
    have hsecond (e : E4) :
        direct e (direct e f) z =
          iteratedFDeriv ℝ 2 f z (fun _ => e) := by
      have he : fderiv ℝ (direct e f) z =
          (ev e).comp (fderiv ℝ (fderiv ℝ f) z) :=
        ((ev e).hasFDerivAt.comp z
          (hDf.differentiable one_ne_zero z).hasFDerivAt).fderiv
      change fderiv ℝ (direct e f) z e =
        iteratedFDeriv ℝ (0 + 1 + 1) f z (fun _ => e)
      rw [he, iteratedFDeriv_succ_apply_right,
        iteratedFDeriv_succ_apply_right, iteratedFDeriv_zero_apply] <;> rfl
    unfold helm
    simp_rw [hsecond]
  let df : 𝓢(E4, ℝ) →L[ℝ] 𝓢(E4, E4 →L[ℝ] ℝ) := by
    apply SchwartzMap.fderivCLM
  let d (e : E4) : 𝓢(E4, ℝ) →L[ℝ] 𝓢(E4, ℝ) :=
    (SchwartzMap.postcompCLM (ev e)).comp df
  let q (i : Fin 4) : 𝓢(E4, ℝ) := d (axis i) (d (axis i) k)
  have hq (z : E4) :
      (∑ i : Fin 4, q i z) + 4 * Real.pi ^ 2 * k z = physical D z := by
    change (∑ i : Fin 4, direct (axis i) (direct (axis i) k) z) +
      4 * Real.pi ^ 2 * k z = physical D z
    rw [← hhelm k k.smooth' z, hk']
    exact hD z
  filter_upwards [hu, hz D (hzD hb)] with X hX hzero
  have hs := projected_smooth hX B
  rw [smoothing, dif_pos hs.continuous]
  refine ⟨hs, ?_⟩
  change ∀ x, helm (projected g B X) x = 0
  intro x
  refine Eq.trans ?_ (hzero x)
  let u : E4 → ℝ := raw g X
  have hp : Measurable (fun y : E4 => (X, y)) :=
    measurable_const.prodMk measurable_id
  have hm : Measurable u := (measurable_raw g).comp hp
  have hi : weightOK u := hX
  change helm (smear (physical B) u) x = smear (physical D) u x
  rw [← hk']
  have hint (l : 𝓢(E4, ℝ)) :
      Integrable (fun y : E4 => l (x - y) * u y) volume := by
    obtain ⟨C, _, hC⟩ := smear_local_bound l x
    have hsub : Measurable (fun y : E4 => x - y) :=
      measurable_const.sub measurable_id
    have hmeas : Measurable (fun y : E4 => l (x - y) * u y) :=
      (l.continuous.measurable.comp hsub).mul hm
    have hw : Integrable (fun y => |u y| * decayWeight y) volume := hi
    refine (hw.const_mul C).mono' hmeas.aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    change ‖l (x - y) * u y‖ ≤ C * (|u y| * decayWeight y)
    rw [norm_mul, ← Real.norm_eq_abs, mul_comm ‖u y‖, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (hC x (Metric.mem_ball_self zero_lt_one) y) (norm_nonneg _)
  have hcomm (i : Fin 4) :
      direct (axis i) (direct (axis i) (smear k u)) x =
        smear (q i) u x := by
    have hfirst : direct (axis i) (smear k u) =
        smear (d (axis i) k) u :=
      funext (smear_derivative hm hi k (axis i))
    rw [hfirst]
    exact smear_derivative hm hi (d (axis i) k) (axis i) x
  have hsum :
      (∫ y : E4, ∑ i : Fin 4, q i (x - y) * u y ∂volume) =
        ∑ i : Fin 4, smear (q i) u x := by
    unfold smear
    apply integral_finsetSum
    intro i _
    exact hint (q i)
  rw [hhelm _ (smear_smooth hm hi k) x]
  simp_rw [hcomm]
  rw [← hsum, ← eq_sub_iff_add_eq]
  unfold smear
  rw [← integral_const_mul,
    ← integral_sub (smear_integrable hm hi D x) ((hint k).const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [← Finset.sum_mul, ← hq (x - y), add_mul,
    mul_assoc (4 * Real.pi ^ 2), add_sub_cancel_right]

end ShellRigidity

end

end
