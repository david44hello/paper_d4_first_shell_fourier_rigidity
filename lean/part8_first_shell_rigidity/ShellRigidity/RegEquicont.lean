-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Levels
public import ShellRigidity.WeightMass
public import ShellRigidity.RegBound

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem level_bound (hi : InteriorKernel) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ level m, ∀ x : E4,
      |f x| ≤ C * (1 + ‖x‖) ^ 6 := by
  obtain ⟨k, ⟨hc, hk⟩, hr⟩ := hi
  obtain ⟨C, hC, hb⟩ := reg_bound hc.continuous hk m
  refine ⟨C, hC, ?_⟩
  intro f hf x
  have hm : (m : ℝ≥0∞) < ⊤ :=
    lt_top_iff_ne_top.mpr (ENNReal.natCast_ne_top m)
  have ht : temperate f :=
    (weightedMass_finite f).mp (lt_of_le_of_lt hf.2 hm)
  rw [← hr f hf.1 ht x]
  exact hb f hf x

theorem level_equicont (hi : InteriorKernel) (m : ℕ) :
    Equicontinuous (fun f : ↥(level m) => (f.val : E4 → ℝ)) := by
  obtain ⟨C, hC, hb⟩ := level_bound hi m
  obtain ⟨k, ⟨hc, hk⟩, hr⟩ := hi
  have hm : (m : ℝ≥0∞) < ⊤ :=
    lt_top_iff_ne_top.mpr (ENNReal.natCast_ne_top m)
  intro x
  let B := Metric.closedBall x 1
  have hB : IsCompact B := isCompact_closedBall x 1
  have hx : x ∈ B := Metric.mem_closedBall_self zero_le_one
  let D : E4 × E4 → E4 := fun p => p.1 - p.2
  have hD : Continuous D := continuous_fst.sub continuous_snd
  -- One compact integration region works for every center in B.
  let K := D '' (B ×ˢ tsupport k)
  have hK : IsCompact K := (hB.prod hk).image hD
  have hrepr (f : ↥(level m)) (a : E4) (ha : a ∈ B) :
      f.val a = ∫ y in K, k (a - y) * f.val y ∂volume := by
    have ht : temperate f.val :=
      (weightedMass_finite f.val).mp (lt_of_le_of_lt f.property.2 hm)
    rw [← hr f.val f.property.1 ht a, regularize,
      ← integral_indicator hK.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ K
    · rw [Set.indicator_of_mem hy]
    · have hz : k (a - y) = 0 := by
        by_contra hne
        exact hy ⟨(a, a - y), ⟨ha, subset_tsupport k hne⟩,
          sub_sub_cancel a y⟩
      simp only [Set.indicator_of_notMem hy, hz, zero_mul]
  have hint (f : Field) (a : E4) :
      Integrable (fun y : E4 => k (a - y) * f y) (volume.restrict K) := by
    have hcont : Continuous (fun y : E4 => k (a - y) * f y) :=
      (hc.continuous.comp (continuous_const.sub continuous_id)).mul f.continuous
    change IntegrableOn (fun y : E4 => k (a - y) * f y) K volume
    exact hcont.continuousOn.integrableOn_compact hK
  let W : E4 → ℝ := fun y => C * (1 + ‖y‖) ^ 6
  have hW : Integrable W (volume.restrict K) := by
    have hcont : Continuous W := by
      unfold W
      fun_prop
    change IntegrableOn W K volume
    exact hcont.continuousOn.integrableOn_compact hK
  let M : ℝ := ∫ y in K, W y ∂volume
  have hM : 0 ≤ M := by
    unfold M
    refine integral_nonneg fun y => ?_
    unfold W
    positivity
  -- The kernel is uniformly continuous on all relevant differences.
  let A := D '' (B ×ˢ K)
  have hA : IsCompact A := (hB.prod hK).image hD
  have hu : UniformContinuousOn k A :=
    hA.uniformContinuousOn_of_continuous hc.continuous.continuousOn
  have hmod (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ z in 𝓝 x, ∀ f : ↥(level m), dist (f.val x) (f.val z) < ε := by
    let η := ε / (M + 1)
    have hM1 : 0 < M + 1 := add_pos_of_nonneg_of_pos hM one_pos
    have hη : 0 < η := div_pos hε hM1
    obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp hu η hη
    filter_upwards [Metric.ball_mem_nhds x zero_lt_one,
      Metric.ball_mem_nhds x hδ] with z hz1 hzδ
    have hz : z ∈ B := Metric.ball_subset_closedBall hz1
    have hdiff (y : E4) (hy : y ∈ K) :
        |k (x - y) - k (z - y)| ≤ η := by
      rw [← Real.dist_eq]
      apply le_of_lt
      apply hclose
      · exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩
      · exact ⟨(z, y), ⟨hz, hy⟩, rfl⟩
      · rw [dist_eq_norm, show x - y - (z - y) = x - z by abel,
          ← dist_eq_norm, dist_comm x z]
        exact hzδ
    intro f
    rw [dist_eq_norm, hrepr f x hx, hrepr f z hz,
      ← integral_sub (hint f.val x) (hint f.val z)]
    calc
      _ ≤ ∫ y in K, η * W y ∂volume := by
        refine norm_integral_le_of_norm_le (hW.const_mul η) ?_
        filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
        change ‖k (x - y) * f.val y - k (z - y) * f.val y‖ ≤ η * W y
        rw [← sub_mul, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hdiff y hy) (hb f.val f.property y)
          (abs_nonneg _) hη.le
      _ = η * M := by rw [integral_const_mul]
      _ < η * (M + 1) :=
        mul_lt_mul_of_pos_left (lt_add_of_pos_right M one_pos) hη
      _ = ε := div_mul_cancel₀ ε hM1.ne'
  intro U hU
  obtain ⟨ε, hε, hsub⟩ := Metric.uniformity_basis_dist.mem_iff.mp hU
  filter_upwards [hmod ε hε] with z hz
  intro f
  refine hsub ?_
  first
  | exact hz f
  | exact lt_of_eq_of_lt (dist_comm (f.val z) (f.val x)) (hz f)

end ShellRigidity

end

end
