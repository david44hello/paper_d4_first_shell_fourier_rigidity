-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.GapCount
public import Cell.Patch

@[expose] public section
noncomputable section
namespace Cell
open MeasureTheory Metric Filter Set FourierTransform
open scoped ENNReal Topology RealInnerProductSpace Classical

namespace Recognition

/-- A cardinal interpolator with spectrum in the unit ball. -/
def CardinalTest (f : SchwartzMap X ℂ) : Prop := TestsIn (ball 0 1) f ∧ f 0 = 2 ∧
  𝓕 f 0 = 1 ∧ ∀ z ∈ L, z ≠ 0 → 𝓕 f z = 0

variable {μ : Measure X} {M : ℝ≥0∞} {f : SchwartzMap X ℂ}
  {δ R ε m r : ℝ} {a p v : X} {O : Orientation}

theorem atom_ae (hμ : Counting μ) : ∀ᵐ x ∂μ, 0 < μ {x} := by
  obtain ⟨_, I, _, g, rfl⟩ := hμ
  rw [Measure.ae_sum_iff]
  intro i
  rw [ae_dirac_eq, eventually_pure, Measure.sum_apply _ (measurableSet_singleton _)]
  exact lt_of_lt_of_le (by simp) (le_tsum (fun j => Measure.dirac (g j) {g i}) i)

theorem integer_mass (hμ : Counting μ) {s : Set X} (hs : MeasurableSet s)
    (hfin : μ s ≠ ∞) : ∃ n : ℕ, μ s = n := by
  obtain ⟨_, I, _, g, rfl⟩ := hμ
  let : MeasurableSpace I := ⊤
  let : MeasurableSingletonClass I := ⟨fun _ => trivial⟩
  have he : (Measure.sum fun i => Measure.dirac (g i)) s =
      (Measure.count (g ⁻¹' s)) := by
    rw [Measure.sum_apply _ hs, Measure.count, Measure.sum_apply _ (Set.Countable.measurableSet
      (Set.to_countable _))]
    apply tsum_congr
    intro i
    simp only [Measure.dirac_apply, Set.indicator, Set.mem_preimage, Pi.one_apply]
  rw [he] at hfin ⊢
  have hf : (g ⁻¹' s).Finite := by
    by_contra h
    exact hfin (Measure.count_apply_infinite h)
  exact ⟨_, Measure.count_apply_finite _ hf⟩

theorem nearby_integer (hμ : Counting μ) {s : Set X} (hs : MeasurableSet s)
    (hfin : μ s ≠ ∞) (h : ‖(μ.real s : ℂ) - 1‖ ≤ 1/2) : μ s = 1 := by
  obtain ⟨n, hn⟩ := integer_mass hμ hs hfin
  rw [measureReal_def, hn, ENNReal.toReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, abs_le] at h
  have h₁ : 0 < n := by exact_mod_cast (show 0 < (n : ℝ) by linarith)
  have h₂ : n < 2 := by exact_mod_cast (show (n : ℝ) < 2 by linarith)
  rw [hn, show n = 1 by omega, Nat.cast_one]

theorem compact_bound (hM : M ≠ ∞) (R : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ μ : Measure X, (∀ x : X, μ (closedBall x 1) ≤ M) →
      μ.real (closedBall 0 R) ≤ B := by
  obtain ⟨s, -, hs, hcover⟩ := (isCompact_closedBall (0 : X) R).finite_cover_balls one_pos
  let B := ∑ _ ∈ hs.toFinset, M
  have hB : B ≠ ∞ := ENNReal.sum_ne_top.mpr fun _ _ => hM
  refine ⟨B.toReal + 1, by positivity, fun μ h => le_trans ?_ (le_add_of_nonneg_right zero_le_one)⟩
  apply ENNReal.toReal_mono hB
  calc
    μ (closedBall 0 R) ≤ μ (⋃ b ∈ hs.toFinset, ball b 1) := measure_mono (by simpa using hcover)
    _ ≤ ∑ b ∈ hs.toFinset, μ (ball b 1) := measure_biUnion_finset_le _ _
    _ ≤ B := Finset.sum_le_sum fun b _ => (measure_mono ball_subset_closedBall).trans (h b)

/-- Uniform approximation to a ball indicator near the lattice. -/
theorem indicator_approx (hf : CardinalTest f) (hδ : 0 < δ) (hδ' : δ < 1/4)
    (hε : 0 < ε) (R : ℝ) : ∃ t : ℝ, 0 < t ∧
    ∀ x ∈ closedBall (0 : X) R, infDist x L < t →
      ‖(closedBall (0 : X) δ).indicator (fun _ => (1 : ℂ)) x - 𝓕 f x‖ ≤ ε := by
  have huc := (isCompact_closedBall (0 : X) (R + 1)).uniformContinuousOn_of_continuous
    (𝓕 f).continuous.continuousOn
  obtain ⟨d, hd, hu⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  refine ⟨min δ d, lt_min hδ hd, ?_⟩
  intro x hx hnear
  obtain ⟨z, hz, hdist⟩ := (infDist_lt_iff ⟨0, zero_mem_L⟩).mp hnear
  rw [lt_min_iff] at hdist
  have hzR : z ∈ closedBall (0 : X) (R+1) := by
    rw [mem_closedBall] at hx ⊢
    linarith [dist_triangle z x 0, dist_comm z x]
  have hu' := hu z hzR x (closedBall_subset_closedBall (by linarith : R ≤ R + 1) hx)
    ((dist_comm z x).trans_lt hdist.2)
  have hid : (closedBall (0 : X) δ).indicator (fun _ => (1 : ℂ)) x = 𝓕 f z := by
    by_cases he : z = 0
    · subst z
      rw [indicator_of_mem (mem_closedBall.mpr hdist.1.le), hf.2.2.1]
    · rw [hf.2.2.2 z hz he, indicator_of_notMem]
      intro hxδ
      rw [mem_closedBall] at hxδ
      linarith [pairwise_L hz zero_mem_L he, dist_triangle z x 0, dist_comm z x]
  rw [hid, ← dist_eq_norm]
  exact hu'.le

def frame (O : Orientation) (q : X) (x : X) : X := O.symm (q - x)

theorem frame_measurable (O : Orientation) (q : X) : Measurable (frame O q) :=
  O.symm.continuous.measurable.comp (measurable_const.sub measurable_id)

theorem frame_ball (O : Orientation) (q b : X) (R : ℝ) :
    frame O q ⁻¹' closedBall b R = closedBall (q - O b) R := by
  ext x
  rw [mem_preimage, mem_closedBall, frame, ← O.dist_map, O.apply_symm_apply,
    mem_closedBall, dist_comm x, dist_eq_norm, dist_eq_norm]
  rw [show q - x - O b = q - O b - x by abel]

theorem frame_identity (hf : CardinalTest f) (hgap : Gap μ) (O : Orientation) (q : X) :
    (∫ y, 𝓕 f y ∂μ.map (frame O q)) = 1 := by
  let g := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ O.symm.toContinuousLinearEquiv f
  have hg : TestsIn (ball 0 1) g := by
    have hts : tsupport g ⊆ O.symm ⁻¹' tsupport f := by
      apply closure_minimal _ ((isClosed_tsupport _).preimage O.symm.continuous)
      exact fun _ hx => subset_tsupport f hx
    have hh : HasCompactSupport g := hf.1.1.comp_homeomorph O.symm.toHomeomorph
    refine ⟨hh, fun x hx => ?_⟩
    have h := hf.1.2 (hts hx)
    simpa [mem_ball] using h
  rw [integral_map (frame_measurable O q).aemeasurable (𝓕 f).continuous.aestronglyMeasurable]
  have he := hgap.convolution hg q
  unfold g at he
  simp only [fourier_orientation, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    Function.comp_apply, map_zero, hf.2.1] at he
  exact he.trans (by norm_num [rho])


theorem integral_near (hf : CardinalTest f) (hδ : 0 < δ) (hδ' : δ < 1/4)
    (hM : M ≠ ∞) :
    ∃ R t : ℝ, 1 ≤ R ∧ 0 < t ∧ ∀ τ : Measure X, (∀ x : X, τ (closedBall x 1) ≤ M) →
      (∀ᵐ x ∂τ, x ∈ closedBall 0 R → infDist x L < t) →
      ‖(τ.real (closedBall 0 δ) : ℂ) - ∫ x, 𝓕 f x ∂τ‖ ≤ 1/2 := by
  obtain ⟨C, hC, hc⟩ := uniform_schwartz_tail (𝓕 f)
  let R := 1 + 4 * C * M.toReal
  have hR : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  obtain ⟨B, hB, hb⟩ := compact_bound hM R
  let ε := 1 / 4 / B
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨t, ht, ht'⟩ := indicator_approx hf hδ hδ' he R
  refine ⟨R, t, hR, ht, ?_⟩
  intro τ hτ hnear
  have hbτ : TB τ := ⟨M, hM, hτ⟩
  let := hbτ.locallyFinite
  let D := closedBall (0 : X) δ
  let S := closedBall (0 : X) R
  have : IsFiniteMeasure (τ.restrict S) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  have hdS : D ⊆ S := closedBall_subset_closedBall (by linarith)
  have hs : MeasurableSet S := measurableSet_closedBall
  have hd : MeasurableSet D := measurableSet_closedBall
  have hi := hbτ.integrable_schwartz (𝓕 f)
  have htail : ‖∫ x in Sᶜ, 𝓕 f x ∂τ‖ ≤ 1/4 := by
    refine le_trans (norm_integral_le_integral_norm _) ?_
    have hu := hc hM hτ R Sᶜ hs.compl (fun x hx =>
      (not_le.mp (by simpa only [S, mem_compl_iff, mem_closedBall, dist_zero_right] using hx)).le)
    apply le_of_mul_le_mul_left _ (by linarith : 0 < 1 + R)
    exact hu.trans (by unfold R; linarith)
  have hinside : ‖(τ.real D : ℂ) - ∫ x in S, 𝓕 f x ∂τ‖ ≤ 1/4 := by
    have hi' : Integrable (D.indicator fun _ => (1 : ℂ)) (τ.restrict S) :=
      (integrable_const _).indicator hd
    have htau : (τ.real D : ℂ) = ∫ x in S, D.indicator (fun _ => (1 : ℂ)) x ∂τ := by
      rw [integral_indicator hd, Measure.restrict_restrict hd, inter_eq_left.mpr hdS,
        setIntegral_const, Complex.real_smul, mul_one]
    rw [htau, ← integral_sub hi' hi.integrableOn]
    calc
      _ ≤ ∫ _ in S, ε ∂τ := by
        apply norm_integral_le_of_norm_le (integrable_const ε)
        filter_upwards [ae_restrict_mem hs, ae_restrict_of_ae hnear] with x hx hx'
        exact ht' x hx (hx' hx)
      _ = τ.real S * ε := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ B * ε := mul_le_mul_of_nonneg_right (hb τ hτ) he.le
      _ = 1/4 := by unfold ε; field_simp
  rw [← integral_add_compl hs hi, ← sub_sub]
  exact le_trans (norm_sub_le _ _) (by linarith)

theorem frame_bound (h : ∀ x : X, μ (closedBall x 1) ≤ M) (O : Orientation) (q : X) :
    ∀ b : X, μ.map (frame O q) (closedBall b 1) ≤ M := by
  intro b
  rw [Measure.map_apply (frame_measurable O q) measurableSet_closedBall, frame_ball]
  exact h _

theorem near_frame (hμ : Counting μ) (hm : R + r + 2 ≤ m)
    (hgood : ∀ x ∈ closedBall a m, 0 < μ {x} →
      ∀ y ∈ closedBall a m, 0 < μ {y} → infDist (O.symm (x - y)) L < m⁻¹)
    (hp : p ∈ closedBall a r) (hp' : 0 < μ {p}) (hv : v ∈ L) (hv' : ‖v‖ ≤ 2) (hR : 1 ≤ R) :
    ∀ᵐ x ∂μ.map (frame O (p + O v)), x ∈ closedBall 0 R → infDist x L < m⁻¹ := by
  let q := p + O v
  have hf : MeasurableEmbedding (frame O q) :=
    (orientation_embedding O.symm).comp (Homeomorph.subLeft q).measurableEmbedding
  rw [hf.ae_map_iff]
  filter_upwards [atom_ae hμ] with y hy
  intro h
  have hq : y ∈ closedBall q R := by
    have hh : y ∈ frame O q ⁻¹' closedBall 0 R := h
    rwa [frame_ball, map_zero, sub_zero] at hh
  have hqp : dist q p ≤ 2 := by simpa [q, dist_eq_norm] using hv'
  rw [mem_closedBall] at hp hq
  have hya : y ∈ closedBall a m := by
    rw [mem_closedBall]
    linarith [dist_triangle y q p, dist_triangle y p a]
  obtain ⟨z, hz, hdist⟩ := (infDist_lt_iff ⟨0, zero_mem_L⟩).mp
    (hgood p (mem_closedBall.mpr (by linarith)) hp' y hya hy)
  apply (infDist_lt_iff ⟨0, zero_mem_L⟩).mpr
  refine ⟨z + v, add_mem_L hz hv, ?_⟩
  rw [frame, show p + O v - y = p - y + O v by abel,
    map_add, O.symm_apply_apply, dist_add_right]
  exact hdist

theorem patch_of_cardinal (hf : CardinalTest f) : PatchMass := by
  intro δ hδ hδ' r hr
  obtain ⟨M, hM, hb⟩ := uniform_mass_of_gap
  obtain ⟨R, t, hR, ht, h⟩ := integral_near hf hδ hδ' hM
  let m := R + r + 3 + δ⁻¹ + t⁻¹
  have hm : R+r+2 ≤ m := by unfold m; linarith [inv_pos.mpr hδ, inv_pos.mpr ht]
  have hm' : 0 < m := by linarith
  have hmt : m⁻¹ < t := (inv_lt_comm₀ hm' ht).mpr (by unfold m; linarith [inv_pos.mpr hδ])
  have hmd : m⁻¹ < δ := (inv_lt_comm₀ hm' hδ).mpr (by unfold m; linarith [inv_pos.mpr ht])
  refine ⟨m, by linarith, hmd, ?_⟩
  intro μ O a hμ hg hgood p hp hp' v hv hv'
  let := hμ.1.locallyFinite
  apply nearby_integer hμ measurableSet_closedBall measure_closedBall_lt_top.ne
  have hnear := near_frame hμ hm hgood hp hp' hv hv' hR
  have hval := h _ (frame_bound (hb μ hg) O (p + O v))
    (hnear.mono fun _ hx hy => (hx hy).trans hmt)
  rw [frame_identity hf hg, measureReal_def,
    Measure.map_apply (frame_measurable O _) measurableSet_closedBall, frame_ball,
    map_zero, sub_zero] at hval
  exact hval

end Recognition
end Cell
