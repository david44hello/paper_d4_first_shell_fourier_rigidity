-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Convex.Measure
public import Cell.Basic

@[expose] public section

/-! # Geometry of the 24-cell and its normalized overlap -/

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology Pointwise
noncomputable section

namespace Cell

/-! ## The closed cell -/

theorem isClosed_V : IsClosed V := by
  simp only [V, ofPred_and, ofPred_forall]
  exact (isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const).inter
    (isClosed_le (by fun_prop) continuous_const)

theorem measurableSet_V : MeasurableSet V := isClosed_V.measurableSet

theorem convex_V : Convex ℝ V := by
  intro x hx y hy a b ha hb hab
  have hcoord (i : Fin 4) : |(a • x + b • y) i| ≤ a * |x i| + b * |y i| := by
    change |a * x i + b * y i| ≤ _
    simpa only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
      abs_add_le (a * x i) (b * y i)
  constructor
  · intro i
    apply (hcoord i).trans
    exact (add_le_add (mul_le_mul_of_nonneg_left (hx.1 i) ha)
      (mul_le_mul_of_nonneg_left (hy.1 i) hb)).trans (by rw [← add_mul, hab, one_mul])
  · apply (Finset.sum_le_sum fun i _ => hcoord i).trans
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
      (mul_le_mul_of_nonneg_left hy.2 hb)).trans (by simp [hab])

theorem norm_sq_le_of_mem_V {x : X} (hx : x ∈ V) : ‖x‖ ^ 2 ≤ 1 / 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ i, (1 / 2 : ℝ) * |x i| := by
      apply Finset.sum_le_sum
      intro i _
      rw [Real.norm_eq_abs, sq]
      exact mul_le_mul_of_nonneg_right (hx.1 i) (abs_nonneg _)
    _ ≤ 1 / 2 := by
      rw [← Finset.mul_sum]
      linarith [hx.2]

theorem isCompact_V : IsCompact V := by
  apply (isCompact_closedBall (0 : X) 1).of_isClosed_subset isClosed_V
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  nlinarith [norm_sq_le_of_mem_V hx]

theorem volume_frontier_V : volume (frontier V) = 0 :=
  convex_V.addHaar_frontier volume

/-! ## Continuity of the overlap -/

theorem h_nonneg (ξ : X) : 0 ≤ h ξ :=
  div_nonneg measureReal_nonneg (by norm_num [rho])

theorem h_eq_integral (ξ : X) :
    h ξ = (∫ x in V, V.indicator (1 : X → ℝ) (x - ξ)) / rho := by
  let S := (fun x : X => x - ξ) ⁻¹' V
  have hS : MeasurableSet S := measurableSet_V.preimage (by fun_prop)
  have heq : (fun x : X => V.indicator (1 : X → ℝ) (x - ξ)) = S.indicator 1 := rfl
  rw [heq, integral_indicator_one hS, measureReal_def, Measure.restrict_apply hS,
    inter_comm]
  rfl

/-- Almost every point avoids the boundary of a fixed translate. On these points
the translated indicator is locally constant as a function of the shift. -/
theorem continuous_h : Continuous h := by
  rw [funext h_eq_integral]
  apply Continuous.div_const
  rw [continuous_iff_continuousAt]
  intro ξ
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun η x : X => V.indicator (1 : X → ℝ) (x - η))
    (f := fun x : X => V.indicator (1 : X → ℝ) (x - ξ))
    (fun _ => 1) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun η =>
      ((measurable_const.indicator measurableSet_V).comp
        (measurable_id.sub measurable_const)).aestronglyMeasurable
  · refine Eventually.of_forall fun η => Eventually.of_forall fun x => ?_
    simpa using (norm_indicator_le_norm_self (s := V) (1 : X → ℝ) (x - η))
  · exact integrableOn_const isCompact_V.measure_lt_top.ne
  · have hnull : ∀ᵐ y : X ∂volume, y ∉ frontier V := by
      simpa [ae_iff] using volume_frontier_V
    have havoid := (measurePreserving_sub_right volume ξ).quasiMeasurePreserving.ae hnull
    filter_upwards [ae_restrict_of_ae havoid] with x hx
    have ht : Tendsto (fun η => x - η) (𝓝 ξ) (𝓝 (x - ξ)) :=
      tendsto_const_nhds.sub tendsto_id
    apply tendsto_const_nhds.congr'
    by_cases hmem : x - ξ ∈ V
    · have hi : x - ξ ∈ interior V := by
        by_contra hn
        exact hx ⟨subset_closure hmem, hn⟩
      filter_upwards [ht (mem_interior_iff_mem_nhds.mp hi)] with η hη
      rw [indicator_of_mem hmem, indicator_of_mem (show x - η ∈ V from hη)]
      rfl
    · filter_upwards [ht (isClosed_V.isOpen_compl.mem_nhds hmem)] with η hη
      exact (indicator_of_notMem hmem _).trans (indicator_of_notMem hη _).symm

theorem h_neg (ξ : X) : h (-ξ) = h ξ := by
  unfold h Measure.real
  rw [← measure_preimage_add_right volume ξ {x | x ∈ V ∧ x - ξ ∈ V}]
  simp only [preimage_ofPred_eq, add_sub_cancel_right, sub_neg_eq_add, and_comm]

/-! ## The strict inequalities and the double cell -/

/-- At an interior point a small radial expansion stays in the cell. -/
theorem mem_interior_V_iff {x : X} :
    x ∈ interior V ↔ (∀ i, |x i| < 1 / 2) ∧ ∑ i, |x i| < 1 := by
  constructor
  · intro hx
    have ht : Tendsto (fun a : ℝ => a • x) (𝓝[>] 1) (𝓝 x) := by
      have hc : Continuous (fun a : ℝ => a • x) := by fun_prop
      simpa only [ContinuousWithinAt, one_smul] using
        hc.continuousWithinAt (x := 1) (s := Ioi 1)
    have hu : ∀ᶠ a : ℝ in 𝓝[>] 1, 1 < a := self_mem_nhdsWithin
    obtain ⟨a, ha, hax⟩ := (hu.and (ht (mem_interior_iff_mem_nhds.mp hx))).exists
    change a • x ∈ V at hax
    have ha₀ : 0 < a := by linarith
    constructor
    · intro i
      have hi := hax.1 i
      rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ha₀] at hi
      nlinarith
    · have hs := hax.2
      simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ha₀,
        ← Finset.mul_sum] at hs
      nlinarith
  · let S := {y : X | (∀ i, |y i| < 1 / 2) ∧ ∑ i, |y i| < 1}
    have hsub : S ⊆ V := fun _ hy => ⟨fun i => (hy.1 i).le, hy.2.le⟩
    have hopen : IsOpen S := by
      simp only [S, ofPred_and, ofPred_forall]
      exact (isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const).inter
        (isOpen_lt (by fun_prop) continuous_const)
    exact fun hx => interior_maximal hsub hopen hx

theorem mem_two_smul_V_iff {ξ : X} :
    ξ ∈ (2 : ℝ) • V ↔ (∀ i, |ξ i| ≤ 1) ∧ ∑ i, |ξ i| ≤ 2 := by
  rw [mem_smul_set_iff_inv_smul_mem₀ (by norm_num : (2 : ℝ) ≠ 0)]
  simp only [V, mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_inv,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), ← Finset.mul_sum]
  exact and_congr (forall_congr' fun i => by constructor <;> intro <;> linarith)
    (by constructor <;> intro <;> linarith)

theorem mem_interior_two_smul_V_iff {ξ : X} :
    ξ ∈ interior ((2 : ℝ) • V) ↔ (∀ i, |ξ i| < 1) ∧ ∑ i, |ξ i| < 2 := by
  have htwo : (2 : ℝ) ≠ 0 := by norm_num
  rw [interior_smul₀ htwo, mem_smul_set_iff_inv_smul_mem₀ htwo, mem_interior_V_iff]
  simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_inv,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), ← Finset.mul_sum]
  exact and_congr (forall_congr' fun i => by constructor <;> intro <;> linarith)
    (by constructor <;> intro <;> linarith)

/-- A point in the overlap expresses half the displacement as a midpoint in the cell. -/
theorem support_h_subset : Function.support h ⊆ (2 : ℝ) • V := by
  intro ξ hξ
  have hne : {x | x ∈ V ∧ x - ξ ∈ V}.Nonempty := by
    by_contra hn
    rw [Function.mem_support] at hξ
    exact hξ (by simp [h, not_nonempty_iff_eq_empty.mp hn])
  obtain ⟨x, hx, hxξ⟩ := hne
  have hneg : -(x - ξ) ∈ V := by
    simpa only [V, mem_ofPred_eq, PiLp.neg_apply, abs_neg] using hxξ
  refine mem_smul_set.mpr ⟨_, convex_V hx hneg (a := 1 / 2) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num), ?_⟩
  module

theorem hasCompactSupport_h : HasCompactSupport h :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_V.smul (2 : ℝ)) support_h_subset

/-- Strict positivity follows from an open neighborhood of the midpoint in the
overlap. The reverse inclusion follows from continuity, including at the boundary. -/
theorem support_h : Function.support h = interior ((2 : ℝ) • V) := by
  apply Subset.antisymm (interior_maximal support_h_subset continuous_h.isOpen_support)
  intro ξ hξ
  rw [interior_smul₀ (by norm_num : (2 : ℝ) ≠ 0), mem_smul_set] at hξ
  obtain ⟨x, hx, rfl⟩ := hξ
  have hx' : x - (2 : ℝ) • x ∈ interior V := by
    rw [two_smul, sub_add_cancel_left]
    simpa [mem_interior_V_iff] using hx
  have hn : {y | y ∈ V ∧ y - (2 : ℝ) • x ∈ V} ∈ 𝓝 x :=
    inter_mem (mem_interior_iff_mem_nhds.mp hx)
      ((continuous_id.sub continuous_const).continuousAt (mem_interior_iff_mem_nhds.mp hx'))
  have hvol := volume.measure_pos_of_mem_nhds hn
  have hfin := measure_lt_top_mono (μ := (volume : Measure X))
    (show {y | y ∈ V ∧ y - (2 : ℝ) • x ∈ V} ⊆ V from fun _ hy => hy.1)
    isCompact_V.measure_lt_top
  exact (div_pos (ENNReal.toReal_pos hvol.ne' hfin.ne) (by norm_num [rho] : 0 < rho)).ne'

theorem h_pos_iff_mem_interior {ξ : X} :
    0 < h ξ ↔ ξ ∈ interior ((2 : ℝ) • V) := by
  rw [← support_h, Function.mem_support, (h_nonneg ξ).lt_iff_ne', ne_comm]

theorem h_pos_iff {ξ : X} :
    0 < h ξ ↔ (∀ i, |ξ i| < 1) ∧ ∑ i, |ξ i| < 2 :=
  h_pos_iff_mem_interior.trans mem_interior_two_smul_V_iff

theorem h_eq_zero_iff {ξ : X} :
    h ξ = 0 ↔ (∃ i, 1 ≤ |ξ i|) ∨ 2 ≤ ∑ i, |ξ i| := by
  rw [← not_ne_iff, ← Function.mem_support, support_h, mem_interior_two_smul_V_iff,
    not_and_or]
  simp

theorem zero_mem_interior_two_smul_V : (0 : X) ∈ interior ((2 : ℝ) • V) := by
  simp [mem_interior_two_smul_V_iff]

theorem h_zero_pos : 0 < h 0 :=
  h_pos_iff_mem_interior.mpr zero_mem_interior_two_smul_V

theorem h_le_h_zero (ξ : X) : h ξ ≤ h 0 := by
  have h0 : h 0 = volume.real V / rho := by simp [h]
  rw [h0]
  exact div_le_div_of_nonneg_right (measureReal_mono (fun _ hx => hx.1)
    isCompact_V.measure_lt_top.ne) (by norm_num [rho] : 0 ≤ rho)

theorem tsupport_h : tsupport h = (2 : ℝ) • V := by
  rw [tsupport, support_h,
    (convex_V.smul (2 : ℝ)).closure_interior_eq_closure_of_nonempty_interior
      ⟨0, zero_mem_interior_two_smul_V⟩,
    (isCompact_V.smul (2 : ℝ)).isClosed.closure_eq]

theorem h_eq_zero_of_notMem_interior {ξ : X} (hξ : ξ ∉ interior ((2 : ℝ) • V)) :
    h ξ = 0 := by
  rwa [← support_h, Function.mem_support, not_ne_iff] at hξ

theorem h_eq_zero_of_mem_frontier {ξ : X} (hξ : ξ ∈ frontier ((2 : ℝ) • V)) :
    h ξ = 0 :=
  h_eq_zero_of_notMem_interior hξ.2

/-! ## Excess and the dual comb -/

theorem E_nonneg (ν : Measure X) : 0 ≤ E ν :=
  integral_nonneg h_nonneg

theorem E_eq_zero_of_measure_interior_eq_zero {ν : Measure X}
    (hν : (ν - Measure.dirac (0 : X)) (interior ((2 : ℝ) • V)) = 0) : E ν = 0 := by
  apply integral_eq_zero_of_ae
  rw [Filter.EventuallyEq, ae_iff]
  rw [← support_h] at hν
  exact hν

theorem E_eq_zero_iff {ν : Measure X} [IsFiniteMeasureOnCompacts ν] :
    E ν = 0 ↔ (ν - Measure.dirac (0 : X)) (interior ((2 : ℝ) • V)) = 0 := by
  have hi : Integrable h ν := continuous_h.integrable_of_hasCompactSupport hasCompactSupport_h
  rw [E, integral_eq_zero_iff_of_nonneg h_nonneg (hi.mono_measure Measure.sub_le),
    Filter.EventuallyEq, ae_iff, ← support_h]
  rfl

/-- Removing the origin from the dual comb leaves no mass where the overlap is positive. -/
theorem E_comb_dual : E (comb dual) = 0 := by
  have h0 : (0 : X) ∈ dual := Or.inl fun i => ⟨0, by simp⟩
  have hsub : ({0} : Set X) ⊆ dual := singleton_subset_iff.mpr h0
  have hd : Measure.dirac 0 ≤ comb dual := by
    simpa [Measure.restrict_singleton, comb] using
      Measure.restrict_mono_set Measure.count hsub
  have hi := zero_mem_interior_two_smul_V
  have heq : interior ((2 : ℝ) • V) ∩ dual = {0} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨hi, h0⟩)
    rintro ξ ⟨hξ, hdξ⟩
    obtain ⟨hcoord, hsum⟩ := mem_interior_two_smul_V_iff.mp hξ
    rcases hdξ with hint | hhalf
    · change ξ = 0
      ext i
      obtain ⟨n, hn⟩ := hint i
      have hi' := abs_lt.mp (hcoord i)
      rw [hn] at hi'
      have hb : (-1 : ℤ) < n ∧ n < 1 := by exact_mod_cast hi'
      have hz : n = 0 := by omega
      simp [hn, hz]
    · have hlower (i : Fin 4) : 1 / 2 ≤ |ξ i| := by
        obtain ⟨n, hn⟩ := hhalf i
        rw [hn]
        rcases le_or_gt 0 n with hn' | hn'
        · have hn₀ : (0 : ℝ) ≤ n := by exact_mod_cast hn'
          exact le_trans (by linarith) (le_abs_self _)
        · have hn₁ : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
          exact le_trans (by linarith) (neg_le_abs _)
      have hbound := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hlower i)
      norm_num at hbound
      linarith
  apply E_eq_zero_of_measure_interior_eq_zero
  rw [Measure.sub_apply isOpen_interior.measurableSet hd, comb,
    Measure.restrict_apply isOpen_interior.measurableSet, heq, Measure.count_singleton,
    Measure.dirac_apply_of_mem hi, tsub_self]

private theorem locallyFinite_of_TB {ν : Measure X} (hν : TB ν) : IsLocallyFiniteMeasure ν := by
  obtain ⟨M, hM, htb⟩ := hν
  exact ⟨fun a => ⟨closedBall a 1, closedBall_mem_nhds a one_pos,
    (htb a).trans_lt hM.lt_top⟩⟩

/-- For a pair with zero excess the reciprocal measure on the open double cell
is precisely the unit atom at the origin. -/
theorem Pair.restrict_interior_of_E_eq_zero {γ ν : Measure X} (H : Pair γ ν)
    (hE : E ν = 0) : ν.restrict (interior ((2 : ℝ) • V)) = Measure.dirac 0 := by
  have : IsLocallyFiniteMeasure ν := locallyFinite_of_TB H.tbν
  have hz := Measure.restrict_eq_zero.mpr (E_eq_zero_iff.mp hE)
  rw [← Measure.sub_add_cancel_of_le H.originν, Measure.restrict_add, hz, zero_add]
  exact Measure.restrict_eq_self_of_ae_mem (by simp [zero_mem_interior_two_smul_V])

/-- On any compact subset of the open double cell, the mass of ν after removing one
unit atom at zero is bounded by a constant times the excess. The constant is uniform in
the measure. -/
theorem compact_mass_le_mul_E {K : Set X} (hK : IsCompact K)
    (hsub : K ⊆ interior ((2 : ℝ) • V)) :
    ∃ C : ℝ, 0 < C ∧ ∀ ν : Measure X, TB ν →
      (ν - Measure.dirac (0 : X)).real K ≤ C * E ν := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun ν _ => by simpa using E_nonneg ν⟩
  obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne continuous_h.continuousOn
  have hxpos := h_pos_iff_mem_interior.mpr (hsub hx)
  refine ⟨(h x)⁻¹, inv_pos.mpr hxpos, ?_⟩
  intro ν hν
  have : IsLocallyFiniteMeasure ν := locallyFinite_of_TB hν
  let μ := ν - Measure.dirac (0 : X)
  have hi : Integrable h ν :=
    continuous_h.integrable_of_hasCompactSupport hasCompactSupport_h
  have hi' : Integrable h μ := hi.mono_measure Measure.sub_le
  have hfin : μ K < ∞ := (Measure.sub_le (μ := ν) (ν := Measure.dirac (0 : X)) K).trans_lt
    hK.measure_lt_top
  rw [le_inv_mul_iff₀ hxpos, mul_comm]
  calc
    _ = ∫ _ in K, h x ∂μ := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ y in K, h y ∂μ :=
      setIntegral_mono_on (integrableOn_const hfin.ne) hi'.integrableOn hK.measurableSet
        (fun y hy => hmin hy)
    _ ≤ E ν := setIntegral_le_integral hi' (Eventually.of_forall h_nonneg)

end Cell
