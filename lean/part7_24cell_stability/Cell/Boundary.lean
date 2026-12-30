-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Statements
public import Cell.Geometry
public import Cell.Lattices

/-! # Removing the inner boundary layer of the double cell -/

@[expose] public section
namespace Cell

open MeasureTheory Metric Set Filter
open scoped ENNReal Pointwise RealInnerProductSpace

private theorem inner_symm_orientation (O : Orientation) (ξ u : X) :
    ⟪O.symm ξ, u⟫ = ⟪ξ, O u⟫ := by
  rw [← O.inner_map_map (O.symm ξ) u, O.apply_symm_apply]

private theorem norm_le_sqrt_two_of_mem_double {x : X} (hx : x ∈ (2 : ℝ) • V) :
    ‖x‖ ≤ Real.sqrt 2 := by
  obtain ⟨y, hy, rfl⟩ := mem_smul_set.mp hx
  rw [← Real.sqrt_sq (norm_nonneg _)]
  apply Real.sqrt_le_sqrt
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith [norm_sq_le_of_mem_V hy]

theorem isClosed_region (O : Orientation) (η : ℝ) : IsClosed (region O η) := by
  simp only [region, ofPred_and, ofPred_forall]
  exact (isClosed_le continuous_const continuous_norm).inter
    (isClosed_iInter fun u => isClosed_iInter fun _ =>
      isClosed_le (continuous_id.inner continuous_const) continuous_const)

theorem region_subset_closedBall (O : Orientation) {η : ℝ} (hη : 0 ≤ η) :
    region O η ⊆ closedBall (0 : X) (Real.sqrt 2) := by
  intro ξ hξ
  rw [mem_closedBall, dist_zero_right, ← O.symm.norm_map ξ]
  apply norm_le_sqrt_two_of_mem_double
  refine mem_two_smul_V_iff_inner_le.mpr fun u hu => ?_
  rw [inner_symm_orientation]
  exact (hξ.2 u hu).trans (sub_le_self _ hη)

/-- The same inward margin works for every orientation. Maximize the pairing
on a positive superlevel of the overlap times the set of unit normals. -/
theorem exists_uniform_facet_margin {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ O : Orientation, ∀ ξ : X, ε ≤ h (O.symm ξ) →
      ∀ u ∈ U, ⟪ξ, O u⟫ ≤ 1 - δ := by
  let K := {x : X | ε ≤ h x}
  have hK : IsCompact K :=
    (isCompact_V.smul (2 : ℝ)).of_isClosed_subset (isClosed_le continuous_const continuous_h)
      (fun _ hx => support_h_subset (hε.trans_le hx).ne')
  rcases (K ×ˢ U).eq_empty_or_nonempty with hempty | hne
  · refine ⟨1, one_pos, fun O ξ hξ u hu => ?_⟩
    have hmem : (O.symm ξ, u) ∈ K ×ˢ U := ⟨hξ, hu⟩
    rw [hempty] at hmem
    exact hmem.elim
  have hc : Continuous (fun p : X × X => ⟪p.1, p.2⟫) :=
    continuous_fst.inner continuous_snd
  obtain ⟨p, hp, hmax⟩ := (hK.prod finite_U.isCompact).exists_isMaxOn hne hc.continuousOn
  have hp' := h_pos_iff_mem_interior.mp (hε.trans_le hp.1)
  have hlt := mem_interior_two_smul_V_iff_inner_lt.mp hp' p.2 hp.2
  refine ⟨1 - ⟪p.1, p.2⟫, sub_pos.mpr hlt, fun O ξ hξ u hu => ?_⟩
  rw [sub_sub_cancel, ← inner_symm_orientation]
  exact hmax (show (O.symm ξ, u) ∈ K ×ˢ U from ⟨hξ, hu⟩)

/-- Off the contracted region, the unit gap leaves at most the overlap
threshold times the mass of the fixed ball of radius `√2`. The width is
chosen before the measure and orientation. -/
theorem exists_boundary_layer_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ η : ℝ, η ≤ δ → ∀ ν : Measure X,
      ν (closedBall (0 : X) (Real.sqrt 2)) ≠ ∞ →
      (ν - Measure.dirac (0 : X)) (ball 0 1) = 0 → ∀ O : Orientation,
      (∫ ξ in (region O η)ᶜ, h (O.symm ξ) ∂(ν - Measure.dirac 0)) ≤
        ν.real (closedBall (0 : X) (Real.sqrt 2)) * ε := by
  obtain ⟨δ, hδ, hmargin⟩ := exists_uniform_facet_margin hε
  refine ⟨δ, hδ, ?_⟩
  intro η hη ν hfin hgap O
  let σ := ν - Measure.dirac (0 : X)
  let B := closedBall (0 : X) (Real.sqrt 2)
  let g := B.indicator (fun _ => ε)
  have hg : Integrable g ν :=
    (integrable_indicator_iff measurableSet_closedBall).mpr (integrableOn_const hfin)
  have hle : σ.restrict (region O η)ᶜ ≤ ν := Measure.restrict_le_self.trans Measure.sub_le
  have hout : ∀ᵐ ξ ∂σ, ξ ∉ ball (0 : X) 1 := by
    simpa only [ae_iff, not_not, ofPred_mem_eq] using hgap
  calc
    _ ≤ ∫ ξ in (region O η)ᶜ, g ξ ∂σ := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => h_nonneg _)
        (hg.mono_measure hle) ?_
      filter_upwards [ae_restrict_mem (isClosed_region O η).measurableSet.compl,
        ae_restrict_of_ae hout] with ξ hξ hrad
      change h (O.symm ξ) ≤ B.indicator (fun _ => ε) ξ
      by_cases hB : ξ ∈ B
      · rw [indicator_of_mem hB]
        apply le_of_not_gt
        intro ht
        apply hξ
        rw [mem_ball, dist_zero_right, not_lt] at hrad
        exact ⟨hrad, fun u hu => (hmargin O ξ ht.le u hu).trans (sub_le_sub_left hη _)⟩
      · rw [indicator_of_notMem hB]
        exact le_of_not_gt fun ht => hB (by
          rw [mem_closedBall, dist_zero_right, ← O.symm.norm_map ξ]
          exact norm_le_sqrt_two_of_mem_double (support_h_subset ht.ne'))
    _ ≤ ∫ ξ, g ξ ∂ν :=
      integral_mono_measure hle (Eventually.of_forall (indicator_nonneg fun _ _ => hε.le)) hg
    _ = _ := by
      unfold g
      rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul]

/-- Suppose the residual measure ν − δ₀ vanishes on the open unit ball. With a common
mass bound on the closed ball of radius √2, a positive excess threshold gives a uniform
range of contractions retaining at least half that threshold.
-/
theorem exists_uniform_region_mass {M : ℝ≥0∞} (hM : M ≠ ∞) {c : ℝ} (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ η : ℝ, 0 ≤ η → η ≤ δ → ∀ ν : Measure X,
      ν (closedBall (0 : X) (Real.sqrt 2)) ≤ M →
      (ν - Measure.dirac (0 : X)) (ball 0 1) = 0 → ∀ O : Orientation,
      c ≤ (∫ ξ, h (O.symm ξ) ∂(ν - Measure.dirac 0)) →
      ENNReal.ofReal (c / 2 / h 0) ≤ ν (region O η) := by
  let ε := c / 2 / (M.toReal + 1)
  have hε : 0 < ε := by unfold ε; positivity
  have hsmall : M.toReal * ε ≤ c / 2 := by
    calc
      _ ≤ (M.toReal + 1) * ε :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε.le
      _ = _ := by
        unfold ε
        rw [mul_comm, div_mul_cancel₀ _ (by positivity)]
  obtain ⟨δ, hδ, hlayer⟩ := exists_boundary_layer_bound hε
  refine ⟨δ, hδ, ?_⟩
  intro η hη hηδ ν hmass hgap O hex
  have hB := (hmass.trans_lt hM.lt_top).ne
  have hout := (hlayer η hηδ ν hB hgap O).trans
    ((mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hM hmass) hε.le).trans hsmall)
  have hR := (measure_lt_top_mono (μ := ν) (region_subset_closedBall O hη) hB.lt_top).ne
  let σ := ν - Measure.dirac (0 : X)
  have hσ : σ ≤ ν := Measure.sub_le
  have hin : (∫ ξ in region O η, h (O.symm ξ) ∂σ) ≤ ν.real (region O η) * h 0 := by
    calc
      _ ≤ ∫ _ in region O η, h 0 ∂σ :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => h_nonneg _)
          (integrableOn_const ((hσ _).trans_lt hR.lt_top).ne)
          (Eventually.of_forall fun _ => h_le_h_zero _)
      _ = σ.real (region O η) * h 0 := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hR (hσ _)) h_zero_pos.le
  have hi : Integrable (fun ξ => h (O.symm ξ)) σ := by
    by_contra hn
    rw [integral_undef hn] at hex
    exact hc.not_ge hex
  rw [← integral_add_compl (isClosed_region O η).measurableSet hi] at hex
  apply (ENNReal.ofReal_le_iff_le_toReal hR).mpr
  rw [div_le_iff₀ h_zero_pos]
  change c / 2 ≤ ν.real (region O η) * h 0
  linarith only [hex.trans (add_le_add hin hout)]

/-- Part V, estimate (2). Both bounds are uniform in the configuration and
diffraction limit, and `c` works in every orientation. The same `η` gives
the inward facet displacement and the lower bound on diffraction mass. -/
theorem massTest_of_uniform_oriented_excess {M : ℝ≥0∞} (hM : M ≠ ∞) {c : ℝ} (hc : 0 < c)
    (hmass : ∀ μ γ ν : Measure X, Counting μ → Gap μ → ¬ IsCheckerboard μ →
      Diffraction μ γ ν → ν (closedBall (0 : X) (Real.sqrt 2)) ≤ M)
    (hgap : ∀ μ γ ν : Measure X, Counting μ → Gap μ → ¬ IsCheckerboard μ →
      Diffraction μ γ ν → (ν - Measure.dirac (0 : X)) (ball 0 1) = 0)
    (hexcess : ∀ μ γ ν : Measure X, Counting μ → Gap μ → ¬ IsCheckerboard μ →
      Diffraction μ γ ν → ∀ O : Orientation,
      c ≤ (∫ ξ, h (O.symm ξ) ∂(ν - Measure.dirac 0))) :
    ∃ η : ℝ, 0 < η ∧ MassTest η := by
  obtain ⟨δ, hδ, hregion⟩ := exists_uniform_region_mass hM hc
  let η := min δ (c / 2 / h 0)
  have hη : 0 < η := lt_min hδ (div_pos (half_pos hc) h_zero_pos)
  refine ⟨η, hη, ?_⟩
  intro μ γ ν hμ hunit hne hdiff O
  exact (ENNReal.ofReal_le_ofReal (min_le_right δ _)).trans
    (hregion η hη.le (min_le_left _ _) ν (hmass μ γ ν hμ hunit hne hdiff)
      (hgap μ γ ν hμ hunit hne hdiff) O (hexcess μ γ ν hμ hunit hne hdiff O))

end Cell
