-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Statements
public import Cell.Fourier
public import Cell.Geometry
public import Cell.Lattices

@[expose] public section
namespace Cell
open MeasureTheory Metric Set Filter
open scoped Pointwise RealInnerProductSpace ContDiff
noncomputable section

/-!
# Reciprocal localization

A single smooth test suffices for both estimates at the end of Part I. Multiply
the squared norm by a cutoff equal to one on the closed cell and supported
inside the open double cell. Its translates by dual lattice points dominate
the squared distance, and the test vanishes at the origin. On a nonempty compact set
disjoint from the dual lattice the squared distance has a positive
minimum.
-/

/-- For a nonnegative smooth test, the opposite translate in the second
difference can be discarded. The test need not be even. -/
theorem translated_test_le_total {f : X → ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) (hn : ∀ x, 0 ≤ f x) {p : X} (hp : p ∈ dual)
    {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {γ ν : Measure X}, Pair γ ν → ∀ {W : X → ℝ}, Integrable W γ →
      (∀ z, c * phaseWeight z ≤ W z) →
      (∫ ξ, f (ξ - p) ∂ν) ≤ 2 * (∫ ξ, f ξ ∂ν) + C * totalPhaseCost γ W := by
  let g : SchwartzMap X ℂ :=
    (hs.comp_left (g := Complex.ofReal) (by simp)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hf)
  have hneg : -p ∈ dual := by simpa using sub_mem_dual zero_mem_dual hp
  obtain ⟨C, hC, hb⟩ := secondDifference_le_total g hp hneg hc
  refine ⟨C, hC, ?_⟩
  intro γ ν H W hW hlow
  have hI (q : X) : shiftIntegral ν g q = Complex.ofReal (∫ ξ, f (ξ - q) ∂ν) := by
    change (∫ ξ, (f (ξ - q) : ℂ) ∂ν) = _
    rw [integral_complex_ofReal]
  have hd := hb H hW hlow
  rw [add_neg_cancel, hI, hI, hI, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
    ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs] at hd
  simp only [sub_zero] at hd
  have hother : 0 ≤ ∫ ξ, f (ξ - -p) ∂ν := integral_nonneg fun _ => hn _
  linarith only [(abs_le.mp hd).1, hother]

private theorem test_at_zero_le {f : X → ℝ} (hf : Continuous f) (h₀ : f 0 = 0)
    {K : Set X} (hK : IsCompact K) (hs : Function.support f ⊆ K)
    (hi : K ⊆ interior ((2 : ℝ) • V)) :
    ∃ A : ℝ, 0 < A ∧ ∀ {γ ν : Measure X}, Pair γ ν → (∫ x, f x ∂ν) ≤ A * E ν := by
  have hcomp := HasCompactSupport.of_support_subset_isCompact hK hs
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuous hf
  obtain ⟨B, hB, hb⟩ := compact_mass_le_mul_E hK hi
  have hm : 0 < max 1 M := one_pos.trans_le (le_max_left _ _)
  refine ⟨max 1 M * B, by positivity, ?_⟩
  intro γ ν H
  let := H.tbν.locallyFinite
  let μ := ν - Measure.dirac (0 : X)
  have hfin : μ K ≠ ⊤ := ne_top_of_le_ne_top hK.measure_lt_top.ne
    ((show μ ≤ ν from Measure.sub_le) K)
  have hint : Integrable f ν := hf.integrable_of_hasCompactSupport hcomp
  have heq : (∫ x, f x ∂ν) = ∫ x, f x ∂μ := by
    conv_lhs => rw [← Measure.sub_add_cancel_of_le H.originν]
    rw [integral_add_measure (hint.mono_measure Measure.sub_le) (integrable_dirac (by simp)),
      integral_dirac, h₀, add_zero]
  have hsupp : ∀ x ∉ K, f x = 0 := fun _ hx => not_ne_iff.mp fun h => hx (hs h)
  rw [heq, ← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
  calc
    _ ≤ ∫ _ in K, max 1 M ∂μ := by
      refine setIntegral_mono_on (hint.mono_measure Measure.sub_le).integrableOn
        (integrableOn_const hfin) hK.measurableSet fun x _ => ?_
      exact (le_abs_self _).trans ((hM x).trans (le_max_right _ _))
    _ = max 1 M * μ.real K := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hb ν H.tbν) hm.le

private theorem phase_nonneg_of_lower {γ : Measure X} {W : X → ℝ} {c : ℝ}
    (hc : 0 < c) (hlow : ∀ z, c * phaseWeight z ≤ W z) : 0 ≤ totalPhaseCost γ W :=
  totalPhaseCost_nonneg fun z => (mul_pos hc (phaseWeight_pos z)).le.trans (hlow z)

/-- A nonnegative smooth test supported on a compact subset of the open
double cell and vanishing at zero has small integral at every fixed dual
translate. Both the measures and the Fourier weight can vary. -/
theorem reciprocal_test_le_total {f : X → ℝ} (hf : ContDiff ℝ ∞ f)
    (hn : ∀ x, 0 ≤ f x) (h₀ : f 0 = 0) {K : Set X} (hK : IsCompact K)
    (hs : Function.support f ⊆ K) (hi : K ⊆ interior ((2 : ℝ) • V))
    {p : X} (hp : p ∈ dual) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {γ ν : Measure X}, Pair γ ν → ∀ {W : X → ℝ}, Integrable W γ →
      (∀ z, c * phaseWeight z ≤ W z) →
      (∫ ξ, f (ξ - p) ∂ν) ≤ C * (E ν + totalPhaseCost γ W) := by
  have hcomp := HasCompactSupport.of_support_subset_isCompact hK hs
  obtain ⟨A, hA, ha⟩ := test_at_zero_le hf.continuous h₀ hK hs hi
  obtain ⟨B, hB, hb⟩ := translated_test_le_total hf hcomp hn hp hc
  refine ⟨2 * A + B, by positivity, ?_⟩
  intro γ ν H W hW hlow
  have ht : 0 ≤ totalPhaseCost γ W := phase_nonneg_of_lower hc hlow
  linarith only [ha H, hb H hW hlow, mul_nonneg hA.le ht, mul_nonneg hB.le (E_nonneg ν)]

/-- The inner radius exceeds the circumradius of the cell, while the outer
radius is strictly below the inradius of the double cell. -/
private def cellCutoff : ContDiffBump (0 : X) :=
  ⟨3 / 4, 7 / 8, by norm_num, by norm_num⟩

private def cellQuadratic (x : X) := cellCutoff x * ‖x‖ ^ 2

private theorem cellQuadratic_smooth : ContDiff ℝ ∞ cellQuadratic :=
  cellCutoff.contDiff.mul (contDiff_id.norm_sq ℝ)

private theorem cellQuadratic_nonneg (x : X) : 0 ≤ cellQuadratic x :=
  mul_nonneg cellCutoff.nonneg (sq_nonneg _)

private theorem cellQuadratic_support :
    Function.support cellQuadratic ⊆ closedBall 0 (7 / 8) := by
  intro x hx
  rw [mem_closedBall]
  by_contra! h
  exact hx (by rw [cellQuadratic, cellCutoff.zero_of_le_dist h.le, zero_mul])

private theorem cellQuadratic_eq {x : X} (hx : x ∈ V) : cellQuadratic x = ‖x‖ ^ 2 := by
  have hmem : x ∈ closedBall 0 cellCutoff.rIn := by
    rw [mem_closedBall, dist_zero_right]
    change ‖x‖ ≤ 3 / 4
    nlinarith [norm_sq_le_of_mem_V hx]
  rw [cellQuadratic, cellCutoff.one_of_mem_closedBall hmem, one_mul]

private theorem cutoff_ball_subset :
    closedBall (0 : X) (7 / 8) ⊆ interior ((2 : ℝ) • V) := by
  intro x hx
  rw [mem_closedBall, dist_zero_right] at hx
  refine mem_interior_two_smul_V_iff_inner_lt.mpr fun u hu => ?_
  apply ((le_abs_self _).trans (abs_real_inner_le_norm x u)).trans_lt
  rw [hu.2, mul_one]
  linarith

/-- Only finitely many translates of the closed cell meet a compact set. -/
private theorem finite_cell_cover {K : Set X} (hK : IsCompact K) :
    ∃ P : Set X, P.Finite ∧ P ⊆ dual ∧ ∀ ξ ∈ K, ∃ p ∈ P, ξ - p ∈ V := by
  let S := (fun t : X × X => t.1 - t.2) '' (K ×ˢ V)
  have hs : IsCompact S := (hK.prod isCompact_V).image (continuous_fst.sub continuous_snd)
  refine ⟨S ∩ dual, (hs.inter_right isClosed_dual).finite
    (isDiscrete_dual.mono inter_subset_right), inter_subset_right, ?_⟩
  intro ξ hξ
  obtain ⟨p, hp, hx⟩ := exists_dual_sub_mem_V ξ
  exact ⟨p, ⟨⟨(ξ, ξ - p), ⟨hξ, hx⟩, sub_sub_cancel ξ p⟩, hp⟩, hx⟩

/-- The reciprocal second moment on a compact set is controlled by the
excess and phase cost, uniformly over pairs and admissible weights. -/
theorem reciprocal_compact_dev_le_total {K : Set X} (hK : IsCompact K) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {γ ν : Measure X}, Pair γ ν → ∀ {W : X → ℝ}, Integrable W γ →
      (∀ z, c * phaseWeight z ≤ W z) →
      (∫ ξ in K, infDist ξ dual ^ 2 ∂ν) ≤ C * (E ν + totalPhaseCost γ W) := by
  obtain ⟨P, hfin, hsub, hcover⟩ := finite_cell_cover hK
  let := hfin.fintype
  let F (p : P) (ξ : X) := cellQuadratic (ξ - p.val)
  have hdom (ξ : X) (hξ : ξ ∈ K) : infDist ξ dual ^ 2 ≤ ∑ p : P, F p ξ := by
    obtain ⟨p, hp, hx⟩ := hcover ξ hξ
    calc
      _ ≤ dist ξ p ^ 2 := pow_le_pow_left₀ infDist_nonneg
        (infDist_le_dist_of_mem (hsub hp)) 2
      _ = F ⟨p, hp⟩ ξ := by rw [dist_eq_norm, ← cellQuadratic_eq hx]
      _ ≤ _ := Finset.single_le_sum (f := fun q : P => F q ξ)
        (fun _ _ => cellQuadratic_nonneg _) (Finset.mem_univ _)
  choose C hC hb using fun p : P => reciprocal_test_le_total cellQuadratic_smooth
    cellQuadratic_nonneg (by simp [cellQuadratic]) (isCompact_closedBall _ _)
    cellQuadratic_support cutoff_ball_subset (hsub p.property) hc
  have hsum : 0 ≤ ∑ p : P, C p := Finset.sum_nonneg fun p _ => (hC p).le
  refine ⟨1 + ∑ p : P, C p, by positivity, ?_⟩
  intro γ ν H W hW hlow
  let := H.tbν.locallyFinite
  have hs := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
    cellQuadratic_support
  have hi (p : P) (_ : p ∈ Finset.univ) : Integrable (F p) ν := by
    let τ := Homeomorph.subRight p.val
    have hF := cellQuadratic_smooth.continuous.comp τ.continuous
    exact hF.integrable_of_hasCompactSupport (hs.comp_homeomorph τ)
  have ht : 0 ≤ E ν + totalPhaseCost γ W :=
    add_nonneg (E_nonneg ν) (phase_nonneg_of_lower hc hlow)
  have hint := integrable_finsetSum Finset.univ hi
  calc
    _ ≤ ∫ ξ in K, ∑ p : P, F p ξ ∂ν := setIntegral_mono_on
      (((continuous_infDist_pt dual).pow 2).continuousOn.integrableOn_compact hK)
      hint.integrableOn hK.measurableSet hdom
    _ ≤ ∫ ξ, ∑ p : P, F p ξ ∂ν := setIntegral_le_integral hint
      (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => cellQuadratic_nonneg _)
    _ = ∑ p : P, ∫ ξ, F p ξ ∂ν := integral_finsetSum _ hi
    _ ≤ ∑ p : P, C p * (E ν + totalPhaseCost γ W) :=
      Finset.sum_le_sum fun p _ => hb p H hW hlow
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) ht

/-- Part I, reciprocal term in (1). The constant depends only on the
observation radius and the prescribed lower comparison constant. -/
theorem reciprocal_dev_le_total (D : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {γ ν : Measure X}, Pair γ ν → ∀ {W : X → ℝ}, Integrable W γ →
      (∀ z, c * phaseWeight z ≤ W z) →
      dev D dual ν ≤ C * (E ν + totalPhaseCost γ W) :=
  reciprocal_compact_dev_le_total (isCompact_closedBall 0 D) hc

/-- Reciprocal localization for a fixed Fourier weight satisfying the lower
decay bound and integrable against every translation-bounded measure. -/
theorem reciprocal_localization_of_lower_bound {W : X → ℝ} {c : ℝ} (hc : 0 < c)
    (hlow : ∀ z, c * phaseWeight z ≤ W z)
    (hint : ∀ {γ : Measure X}, TB γ → Integrable W γ) :
    ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 ≤ C ∧ ∀ γ ν, Pair γ ν →
      dev D dual ν ≤ C * (E ν + totalPhaseCost γ W) := by
  intro D _
  obtain ⟨C, hC, hb⟩ := reciprocal_dev_le_total D hc
  exact ⟨C, hC.le, fun _ _ H => hb H (hint H.tbγ) hlow⟩

/-- For the reference weight the integrability follows from translation boundedness. -/
theorem reciprocal_localization (D : ℝ) (hD : 0 < D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ γ ν, Pair γ ν →
      dev D dual ν ≤ C * (E ν + totalPhaseCost γ phaseWeight) :=
  reciprocal_localization_of_lower_bound one_pos (by simp)
    (fun hγ => hγ.integrable_phaseWeight) D hD

/-- Mass off the dual lattice, with one constant for the whole compact set.
In particular this applies to the compact remainder in the decomposition
by local cutoffs. -/
theorem compact_mass_le_E_add_total {K : Set X} (hK : IsCompact K)
    (hd : Disjoint K dual) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {γ ν : Measure X}, Pair γ ν → ∀ {W : X → ℝ}, Integrable W γ →
      (∀ z, c * phaseWeight z ≤ W z) →
      ν.real K ≤ C * (E ν + totalPhaseCost γ W) := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · refine ⟨1, one_pos, ?_⟩
    intro γ ν H W hW hlow
    simpa using add_nonneg (E_nonneg ν) (phase_nonneg_of_lower (γ := γ) hc hlow)
  have hcont := (continuous_infDist_pt dual).pow 2
  obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne hcont.continuousOn
  have hpos : 0 < infDist x dual ^ 2 := by
    refine sq_pos_of_ne_zero fun he => Set.disjoint_left.mp hd hx ?_
    exact (isClosed_dual.mem_iff_infDist_zero ⟨0, zero_mem_dual⟩).mpr he
  obtain ⟨A, hA, ha⟩ := reciprocal_compact_dev_le_total hK hc
  refine ⟨(infDist x dual ^ 2)⁻¹ * A, by positivity, ?_⟩
  intro γ ν H W hW hlow
  let := H.tbν.locallyFinite
  rw [mul_assoc, le_inv_mul_iff₀ hpos, mul_comm]
  calc
    _ = ∫ _ in K, infDist x dual ^ 2 ∂ν := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ ξ in K, infDist ξ dual ^ 2 ∂ν := setIntegral_mono_on
      (integrableOn_const hK.measure_lt_top.ne) (hcont.continuousOn.integrableOn_compact hK)
      hK.measurableSet (fun _ hy => hmin hy)
    _ ≤ _ := ha H hW hlow

end
end Cell
