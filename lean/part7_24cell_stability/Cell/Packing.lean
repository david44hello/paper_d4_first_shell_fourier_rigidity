-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Rotation

@[expose] public section
noncomputable section
namespace Cell
open MeasureTheory Metric Filter Set FourierTransform
open scoped ENNReal Topology RealInnerProductSpace Classical

namespace Packing

variable {μ γ : Measure X} {m R : ℝ} {O : Orientation}

def test (m : ℝ) (O : Orientation) (z : X) : ℝ :=
  max 0 (min 1 (2*m+1 - ‖z‖)) * (infDist (O.symm z) L)^2

theorem continuous_test (m : ℝ) (O : Orientation) : Continuous (test m O) :=
  (continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm))).mul
    (((continuous_infDist_pt L).comp O.symm.continuous).pow 2)

theorem test_nonneg (m : ℝ) (O : Orientation) (x : X) : 0 ≤ test m O x :=
  mul_nonneg (le_max_left _ _) (sq_nonneg _)

theorem test_zero (m : ℝ) (O : Orientation) (x : X) (hx : x ∉ closedBall (0 : X) (2*m+1)) :
    test m O x = 0 := by
  rw [mem_closedBall, dist_zero_right, not_le] at hx
  rw [test, max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr hx.le)), zero_mul]

theorem compact_test (m : ℝ) (O : Orientation) : HasCompactSupport (test m O) :=
  HasCompactSupport.intro (isCompact_closedBall _ _) (test_zero m O)

theorem test_le_dev (m : ℝ) (O : Orientation) (γ : Measure X) [IsFiniteMeasureOnCompacts γ] :
    (∫ x, test m O x ∂γ) ≤ dev (2*m+1) L (γ.map O.symm) := by
  let B := closedBall (0 : X) (2*m+1)
  have hs : B.indicator (test m O) = test m O := by
    funext x
    by_cases hx : x ∈ B
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, test_zero m O x hx]
  rw [dev, (orientation_embedding O.symm).setIntegral_map, O.symm.preimage_closedBall,
    map_zero, ← hs, integral_indicator measurableSet_closedBall]
  have hi := (continuous_test m O).integrable_of_hasCompactSupport (μ := γ) (compact_test m O)
  refine integral_mono hi.integrableOn
    ((((continuous_infDist_pt L).comp O.symm.continuous).pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)) ?_
  intro x
  exact mul_le_of_le_one_left (sq_nonneg _) (max_le zero_le_one (min_le_left _ _))

theorem unit_atom (hμ : Counting μ) {x : X} (hx : 0 < μ {x}) : 1 ≤ μ {x} := by
  obtain ⟨_, I, _, p, rfl⟩ := hμ
  rw [Measure.sum_apply _ (measurableSet_singleton _)] at hx ⊢
  by_cases h : ∃ i, p i = x
  · obtain ⟨i, rfl⟩ := h
    simpa using (le_tsum (fun j => Measure.dirac (p j) {p i}) i)
  · push Not at h
    simp [h] at hx

/-- Each ordered pair of occupied locations in the window carries at least one unit of
pair mass, including coincident locations. -/
theorem unit_pair (hμ : Counting μ) {a x y : X} (hx : x ∈ closedBall a R)
    (hy : y ∈ closedBall a R) (hx' : 0 < μ {x}) (hy' : 0 < μ {y}) :
    let ν := μ.restrict (closedBall a R)
    1 ≤ ν.prod ν {(x,y)} := by
  let := hμ.1.locallyFinite
  let ν := μ.restrict (closedBall a R)
  have : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  change 1 ≤ ν.prod ν {(x,y)}
  rw [← singleton_prod_singleton, Measure.prod_prod]
  unfold ν
  rw [Measure.restrict_apply (measurableSet_singleton _),
    Measure.restrict_apply (measurableSet_singleton _),
    inter_eq_left.mpr (singleton_subset_iff.mpr hx), inter_eq_left.mpr (singleton_subset_iff.mpr hy)]
  exact one_le_mul_of_one_le_of_one_le (unit_atom hμ hx') (unit_atom hμ hy')

def kernel (m : ℝ) (O : Orientation) (c : X) (p : X × X) : ℝ≥0∞ :=
  (closedBall p.1 m).indicator (fun _ => ENNReal.ofReal (test m O (p.1 - p.2))) c

theorem measurable_kernel (m : ℝ) (O : Orientation) :
    Measurable (Function.uncurry (kernel m O)) := by
  let S : Set (X × X × X) := {p | dist p.1 p.2.1 ≤ m}
  have hs : MeasurableSet S := isClosed_le
    (continuous_fst.dist (continuous_fst.comp continuous_snd)) continuous_const |>.measurableSet
  have hh : Function.uncurry (kernel m O) =
      S.indicator (fun p => ENNReal.ofReal (test m O (p.2.1 - p.2.2))) := by
    ext p
    simp [Function.uncurry, kernel, S, Set.indicator, mem_closedBall]
  rw [hh]
  apply Measurable.indicator _ hs
  exact ((continuous_test m O).measurable.comp (measurable_fst.comp measurable_snd |>.sub
    (measurable_snd.comp measurable_snd))).ennreal_ofReal

theorem lower_at_center (hμ : Counting μ) (hm : 0 < m) (hR : 2*m ≤ R)
    (hbad : ¬ GoodPatch μ O m) {a c : X} (hc : c ∈ closedBall a (R/2)) :
    let ν := μ.restrict (closedBall a R)
    ENNReal.ofReal (m⁻¹ ^ 2) ≤ ∫⁻ p, kernel m O c p ∂ν.prod ν := by
  unfold GoodPatch at hbad
  push Not at hbad
  obtain ⟨x, hx, hx', y, hy, hy', hxy⟩ := hbad c
  have hin : closedBall c m ⊆ closedBall a R := by
    rw [mem_closedBall] at hc
    exact closedBall_subset_closedBall' (by linarith)
  have hxy' := unit_pair hμ (hin hx) (hin hy) hx' hy'
  have hxcy : ‖x-y‖ ≤ 2*m := by
    rw [mem_closedBall] at hx hy
    rw [← dist_eq_norm]
    linarith [dist_triangle_right x y c]
  have ht : m⁻¹ ^ 2 ≤ test m O (x-y) := by
    rw [test, min_eq_left (by linarith), max_eq_right zero_le_one, one_mul]
    exact pow_le_pow_left₀ (by positivity) hxy 2
  let ν := μ.restrict (closedBall a R)
  refine le_trans ?_ (setLIntegral_le_lintegral ({(x,y)} : Set (X × X)) (kernel m O c)
    (μ := ν.prod ν))
  rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  refine le_trans (ENNReal.ofReal_le_ofReal ht) ?_
  have hcx : c ∈ closedBall x m := by rwa [mem_closedBall, dist_comm]
  rw [kernel, indicator_of_mem hcx]
  exact le_mul_of_one_le_left bot_le hxy'


/-- Count all bad pairs by integrating over centers. A given pair is charged
on a subset of the radius-m ball around its first site. -/
theorem charge (hμ : Counting μ) (hm : 0 < m) (hR : 2*m ≤ R)
    (hbad : ¬ GoodPatch μ O m) (a : X) :
    let ν := μ.restrict (closedBall a R)
    ENNReal.ofReal (m⁻¹ ^ 2) * volume (closedBall a (R/2)) ≤
      (∫⁻ p : X × X, ENNReal.ofReal (test m O (p.1 - p.2)) ∂ν.prod ν) *
        volume (closedBall (0 : X) m) := by
  let := hμ.1.locallyFinite
  let ν := μ.restrict (closedBall a R)
  let B := closedBall a (R/2)
  have : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  have hf : Measurable (fun p : X × X => ENNReal.ofReal (test m O (p.1 - p.2))) :=
    ((continuous_test m O).measurable.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal
  calc
    _ = ∫⁻ _ in B, ENNReal.ofReal (m⁻¹ ^ 2) ∂volume := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ c in B, ∫⁻ p, kernel m O c p ∂ν.prod ν ∂volume := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (s := B) measurableSet_closedBall] with c hc
      exact lower_at_center hμ hm hR hbad hc
    _ = ∫⁻ p, ∫⁻ c in B, kernel m O c p ∂volume ∂ν.prod ν :=
      lintegral_lintegral_swap (measurable_kernel m O).aemeasurable
    _ ≤ _ := by
      rw [← lintegral_mul_const _ hf]
      refine lintegral_mono fun p => (setLIntegral_le_lintegral _ _).trans ?_
      unfold kernel
      rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const,
        Measure.addHaar_closedBall_center]

theorem vol_pos (hm : 0 < m) : 0 < vol m :=
  ENNReal.toReal_pos (measure_closedBall_pos volume (0 : X) hm).ne' measure_closedBall_lt_top.ne

theorem vol_half (a : X) (hr : 0 ≤ R) : volume.real (closedBall a (R/2)) = vol R / 16 := by
  rw [measureReal_def, vol, measureReal_def, Measure.addHaar_closedBall _ _ (by positivity : 0 ≤ R/2),
    Measure.addHaar_closedBall _ _ hr, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
    finrank_euclideanSpace_fin]
  ring

theorem charge_real (hμ : Counting μ) (hm : 0 < m) (hR : 2*m ≤ R)
    (hbad : ¬ GoodPatch μ O m) (a : X) :
    let ν := μ.restrict (closedBall a R)
    (m⁻¹ ^ 2) * (vol R / 16) ≤
      (∫ p : X × X, test m O (p.1 - p.2) ∂ν.prod ν) * vol m := by
  let := hμ.1.locallyFinite
  let ν := μ.restrict (closedBall a R)
  have : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  let d := fun p : X × X => p.1 - p.2
  have hd : Measurable d := measurable_fst.sub measurable_snd
  have hi : Integrable (test m O) ((ν.prod ν).map d) :=
    (continuous_test m O).integrable_of_hasCompactSupport (compact_test m O)
  have he : ENNReal.ofReal (∫ p, test m O (d p) ∂ν.prod ν) =
      ∫⁻ p, ENNReal.ofReal (test m O (d p)) ∂ν.prod ν := by
    rw [← integral_map hd.aemeasurable hi.aestronglyMeasurable,
      ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (test_nonneg m O)),
      lintegral_map (continuous_test m O).measurable.ennreal_ofReal hd]
  have h := charge hμ hm hR hbad a
  dsimp only at h
  rw [← he] at h
  have hb := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    measure_closedBall_lt_top.ne) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => test_nonneg _ _ _),
    ← measureReal_def, vol_half a (by linarith)] at hb
  exact hb

theorem autocorr_lower (hμ : Counting μ) (hm : 0 < m) (hR : 2*m ≤ R)
    (hbad : ¬ GoodPatch μ O m) (a : X) :
    m⁻¹ ^ 2 / (16 * rho * vol m) ≤ ∫ z, test m O z ∂autocorr μ a R := by
  let := hμ.1.locallyFinite
  have hρ : 0 < rho := by norm_num [rho]
  have hv := vol_pos (show 0 < R by linarith)
  have hv' := vol_pos hm
  let ν := μ.restrict (closedBall a R)
  have : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  unfold autocorr
  dsimp only
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (by positivity),
    integral_map (show Measurable (fun p : X × X => p.1 - p.2) from measurable_fst.sub measurable_snd).aemeasurable
      (continuous_test m O).aestronglyMeasurable]
  have h := charge_real hμ hm hR hbad a
  dsimp only at h
  field_simp at h ⊢
  linarith only [h]

end Packing

/-- A positive fraction of the available center volume must be charged, so
no limiting process can remove all the error of configurations without a good patch. -/
theorem patchDetection : PatchDetection := by
  intro m hm
  have hm' : 0 < m := by linarith
  have hv := Packing.vol_pos hm'
  have hρ : 0 < rho := by norm_num [rho]
  refine ⟨m⁻¹ ^ 2 / (16 * rho * vol m), by positivity, ?_⟩
  rintro μ γ ν O hμ ⟨⟨a, R, hR, _, hfin, hl⟩, _⟩ hbad
  apply le_trans _ (Packing.test_le_dev m O γ)
  refine ge_of_tendsto (hl _ (Packing.continuous_test m O) (Packing.compact_test m O)) ?_
  filter_upwards [hR.eventually (eventually_ge_atTop (2*m))] with j hj
  exact Packing.autocorr_lower hμ hm' hj hbad (a j)

end Cell
