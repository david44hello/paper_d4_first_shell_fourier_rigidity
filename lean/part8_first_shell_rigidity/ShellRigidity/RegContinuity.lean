-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Topology.Metrizable.ContinuousMap
public import FirstShell.Defs
public import ShellRigidity.Levels
public import ShellRigidity.WeightMass

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem continuous_reg {k : E4 → ℝ} (hc : Continuous k) (hk : HasCompactSupport k) :
    Continuous (fun z : Field × E4 => regularize k z.1 z.2) := by
  let K : Set E4 := tsupport k
  have hK : IsCompact K := hk
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hfin : volume K < ⊤ := hK.measure_lt_top
  let F (z : Field × E4) (y : E4) : ℝ := k y * z.1 (z.2 - y)
  have heq : (fun z : Field × E4 => regularize k z.1 z.2) =
      (fun z : Field × E4 => ∫ y in K, F z y ∂volume) := by
    funext z
    calc
      regularize k z.1 z.2 = ∫ y : E4, F z y ∂volume := by
        simpa only [regularize, F, sub_sub_cancel] using
          (MeasureTheory.integral_sub_left_eq_self (F z) volume z.2)
      _ = ∫ y in K, F z y ∂volume := by
        rw [← integral_indicator hKm]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        change F z y = K.indicator (F z) y
        by_cases hy : y ∈ K
        · rw [Set.indicator_of_mem hy]
        · have hz : k y = 0 := by
            by_contra hne
            exact hy (subset_tsupport k hne)
          rw [Set.indicator_of_notMem hy]
          simp only [F, hz, zero_mul]
  have hF (z : Field × E4) : Continuous (F z) := by
    unfold F
    fun_prop
  have hFy (y : E4) : Continuous (fun z : Field × E4 => F z y) := by
    unfold F
    fun_prop
  letI : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  let G : C((Field × E4) × ↥K, ℝ) :=
    ⟨fun p => F p.1 p.2.1, by
      unfold F
      fun_prop⟩
  rw [heq, continuous_iff_continuousAt]
  intro z
  let M : ℝ := ‖G.curry z‖ + 1
  have hM : ∀ᶠ w in 𝓝 z, ‖G.curry w‖ < M :=
    (G.curry.continuous.norm.tendsto z).eventually
      (Iio_mem_nhds (show ‖G.curry z‖ < M from
        lt_add_of_pos_right _ zero_lt_one))
  have hbound : ∀ᶠ w in 𝓝 z, ∀ᵐ y ∂volume.restrict K, ‖F w y‖ ≤ M := by
    filter_upwards [hM] with w hw
    filter_upwards [ae_restrict_mem hKm] with y hy
    exact ((G.curry w).norm_coe_le_norm (⟨y, hy⟩ : ↥K)).trans hw.le
  have hint : Integrable (fun _ : E4 => M) (volume.restrict K) :=
    integrableOn_const (C := M) hfin.ne
  exact tendsto_integral_filter_of_dominated_convergence
    (fun _ : E4 => M) (F := F) (f := F z) (l := 𝓝 z) (μ := volume.restrict K)
    (Eventually.of_forall fun w => (hF w).aestronglyMeasurable)
    hbound hint (Eventually.of_forall fun y => (hFy y).tendsto z)

end ShellRigidity

end

end
