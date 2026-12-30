-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Filters
public import ShellRigidity.Isometry
public import ShellRigidity.ProbeConstant
public import ShellRigidity.Normalize

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FirstShell.UnitGapBasics FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem spectral_integral_limit {η : Measure E4} [IsFiniteMeasureOnCompacts η]
    {S K : Set E4} (hs : selection S) (hk : IsCompact K)
    (g : ℕ → 𝓢(E4, ℂ)) (hK : ∀ n, tsupport (g n) ⊆ K)
    (hi : ∀ n, Integrable (fun ξ => ‖g n ξ - S.indicator (fun _ => (1 : ℂ)) ξ‖ ^ 2) η)
    (ht : Tendsto (fun n => ∫ ξ, ‖g n ξ - S.indicator (fun _ => (1 : ℂ)) ξ‖ ^ 2 ∂η)
      atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ξ, (g n ξ).re ∂η) atTop (𝓝 (η.real S)) := by
  let L := K ∪ Metric.sphere (0 : E4) 1
  have hL : IsCompact L := hk.union (isCompact_sphere (0 : E4) 1)
  have hLm : MeasurableSet L := hL.isClosed.measurableSet
  have hSL : S ⊆ L := fun _ hξ => Or.inr (hs.2.1 hξ)
  have hfin : η L < ⊤ := hL.measure_lt_top
  have hSfin : η S < ⊤ := lt_of_le_of_lt (measure_mono hSL) hfin
  let f : E4 → ℂ := S.indicator (fun _ => (1 : ℂ))
  have hf : Integrable f η :=
    (integrableOn_const hSfin.ne).integrable_indicator hs.1
  have hfr : Integrable (fun ξ => (f ξ).re) η := hf.re
  have hmass : η.real S = ∫ ξ, (f ξ).re ∂η := by
    have heq : (fun ξ => (f ξ).re) = S.indicator (fun _ => (1 : ℝ)) := by
      funext ξ
      by_cases hξ : ξ ∈ S <;> simp [f, hξ]
    rw [heq, integral_indicator hs.1, setIntegral_const, smul_eq_mul, mul_one]
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have hM : 0 < η.real L + 1 :=
    add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg one_pos
  let δ := ε / (η.real L + 1)
  have hδ : 0 < δ := div_pos hε hM
  have hbound (r : ℝ) : r ≤ δ + r ^ 2 / δ := by
    rw [add_comm, ← sub_le_iff_le_add, le_div_iff₀ hδ]
    nlinarith only [sq_nonneg (r - δ), sq_nonneg r, sq_nonneg δ]
  have hI : Integrable (L.indicator (fun _ => δ)) η :=
    (integrableOn_const hfin.ne).integrable_indicator hLm
  filter_upwards [ht.eventually (Iio_mem_nhds (sq_pos_of_pos hδ))] with n hn
  have hsmall : (∫ ξ, ‖g n ξ - f ξ‖ ^ 2 ∂η) / δ < δ := by
    rw [div_lt_iff₀ hδ, ← sq]
    exact hn
  have hg : Integrable (g n) η :=
    (g n).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hk
        ((subset_tsupport (g n)).trans (hK n)))
  have hgr : Integrable (fun ξ => (g n ξ).re) η := hg.re
  have hi' : Integrable (fun ξ => ‖g n ξ - f ξ‖ ^ 2) η := hi n
  have hpoint (ξ : E4) :
      |(g n ξ).re - (f ξ).re| ≤
        L.indicator (fun _ => δ) ξ + ‖g n ξ - f ξ‖ ^ 2 / δ := by
    by_cases hξ : ξ ∈ L
    · rw [Set.indicator_of_mem hξ, ← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans (hbound _)
    · have hz : g n ξ = 0 := by
        by_contra hne
        exact hξ (Or.inl (hK n (subset_tsupport (g n) hne)))
      have hξS : ξ ∉ S := fun h => hξ (hSL h)
      simp [f, Set.indicator_of_notMem hξS, Set.indicator_of_notMem hξ, hz]
  change dist (∫ ξ, (g n ξ).re ∂η) (η.real S) < ε
  rw [Real.dist_eq, hmass, ← integral_sub hgr hfr]
  calc
    |∫ ξ, ((g n ξ).re - (f ξ).re) ∂η| ≤
        ∫ ξ, |(g n ξ).re - (f ξ).re| ∂η :=
      abs_integral_le_integral_abs
    _ ≤ ∫ ξ, (L.indicator (fun _ => δ) ξ + ‖g n ξ - f ξ‖ ^ 2 / δ) ∂η :=
      integral_mono (hgr.sub hfr).abs (hI.add (hi'.div_const δ)) hpoint
    _ = η.real L * δ + (∫ ξ, ‖g n ξ - f ξ‖ ^ 2 ∂η) / δ := by
      rw [integral_add hI (hi'.div_const δ), integral_indicator hLm,
        setIntegral_const, smul_eq_mul, integral_div]
    _ < η.real L * δ + δ := add_lt_add_of_le_of_lt le_rfl hsmall
    _ = δ * (η.real L + 1) := by ring
    _ = ε := div_mul_cancel₀ _ hM.ne'

end ShellRigidity
