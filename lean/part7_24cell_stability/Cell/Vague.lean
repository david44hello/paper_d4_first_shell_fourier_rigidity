-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Cell.Statements

@[expose] public section
namespace Cell
noncomputable section

open MeasureTheory Metric Filter Set
open scoped ENNReal Topology Classical

/-!
# Vague compactness and normalized autocorrelations

The mass on each compact ball bounds the corresponding integration functional.
Banach–Alaoglu and separability give a single subsequence converging on all the
balls of integer radius centered at zero. The resulting positive functional on
compactly supported continuous functions determines the limiting measure by
Riesz representation.

For normalized autocorrelations, the density condition controls unit-ball masses
and yields translation boundedness of every vague limit. For counting measures,
the diagonal gives at least one unit atom at the origin.
-/

/-! ## Mass estimates before passage to the limit -/

/-- A bound on closed unit balls implies local finiteness. -/
private theorem locallyFinite_of_ball_bound {μ : Measure X} {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (h : ∀ b : X, μ (closedBall b 1) ≤ M) : IsLocallyFiniteMeasure μ := by
  exact ⟨fun x => ⟨closedBall x 1, closedBall_mem_nhds x one_pos, (h x).trans_lt hM.lt_top⟩⟩

/-- Fixing the second point in a difference leaves the first in a translated unit ball. -/
theorem autocorr_closedBall_le {μ : Measure X} {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (h : ∀ b : X, μ (closedBall b 1) ≤ M) (a : X) (r : ℝ) (b : X) :
    autocorr μ a r (closedBall b 1) ≤
      ENNReal.ofReal (rho * vol r)⁻¹ * (M * μ (closedBall a r)) := by
  have := locallyFinite_of_ball_bound hM h
  let m := μ.restrict (closedBall a r)
  have : IsFiniteMeasure m :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  have hd : Measurable (fun p : X × X => p.1 - p.2) :=
    measurable_fst.sub measurable_snd
  unfold autocorr
  rw [smul_apply, smul_eq_mul, Measure.map_apply hd measurableSet_closedBall,
    Measure.prod_apply_symm (hd measurableSet_closedBall)]
  refine mul_le_mul_right ?_ _
  calc
    _ ≤ ∫⁻ _ : X, M ∂m := by
      apply lintegral_mono
      intro y
      refine le_trans (Measure.restrict_le_self _) (le_trans (measure_mono ?_) (h (b + y)))
      intro x hx
      change dist (x - y) b ≤ 1 at hx
      change dist x (b + y) ≤ 1
      rw [dist_eq_norm, show x - (b + y) = x - y - b by abel]
      rwa [dist_eq_norm] at hx
    _ = M * μ (closedBall a r) := by
      rw [lintegral_const, show m univ = μ (closedBall a r) from Measure.restrict_apply_univ _]

private theorem normalized_mass_eq (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (a : X) (r : ℝ) :
    ENNReal.ofReal (rho * vol r)⁻¹ * μ (closedBall a r) =
      ENNReal.ofReal (μ.real (closedBall a r) / vol r / rho) := by
  have hr : 0 < rho := by norm_num [rho]
  have hv : 0 ≤ vol r := measureReal_nonneg
  have hfin : μ (closedBall a r) ≠ ⊤ := measure_closedBall_lt_top.ne
  conv_lhs => rhs; rw [← ENNReal.ofReal_toReal hfin]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [measureReal_def, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

/-- The mass of a closed unit ball is bounded by the original unit-ball
bound times the density in the averaging ball relative to `rho`. -/
theorem autocorr_closedBall_le_density {μ : Measure X} {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (h : ∀ b : X, μ (closedBall b 1) ≤ M) (a : X) (r : ℝ) (b : X) :
    autocorr μ a r (closedBall b 1) ≤
      M * ENNReal.ofReal (μ.real (closedBall a r) / vol r / rho) := by
  have := locallyFinite_of_ball_bound hM h
  apply (autocorr_closedBall_le hM h _ _ _).trans
  rw [mul_left_comm, normalized_mass_eq]

/-- The density limit gives a uniform bound, including the initial radii. -/
theorem Density.uniform_autocorr {μ : Measure X} {a : ℕ → X} {R : ℕ → ℝ}
    (hd : Density μ a R) (hμ : TB μ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ j (b : X), autocorr μ (a j) (R j) (closedBall b 1) ≤ C := by
  obtain ⟨M, hM, h⟩ := hμ
  obtain ⟨B, hB⟩ := Tendsto.bddAbove_range hd
  refine ⟨M * ENNReal.ofReal (B / rho), ENNReal.mul_ne_top hM ENNReal.ofReal_ne_top, ?_⟩
  intro j b
  apply (autocorr_closedBall_le_density hM h _ _ _).trans
  have hr : 0 < rho := by norm_num [rho]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (hB (mem_range_self j)) hr.le)) _

/-- The relative mass of the averaging ball tends to one. -/
theorem Density.tendsto_relative_mass {μ : Measure X} {a : ℕ → X} {R : ℕ → ℝ}
    (hd : Density μ a R) :
    Tendsto (fun j => ENNReal.ofReal (μ.real (closedBall (a j) (R j)) / vol (R j) / rho))
      atTop (𝓝 1) := by
  have hr : rho ≠ 0 := by norm_num [rho]
  unfold Density at hd
  simpa only [div_self hr, ENNReal.ofReal_one] using ENNReal.tendsto_ofReal (hd.div_const rho)

private theorem autocorr_locallyFinite {μ : Measure X} {a : ℕ → X} {R : ℕ → ℝ}
    (hd : Density μ a R) (hμ : TB μ) (j : ℕ) :
    IsLocallyFiniteMeasure (autocorr μ (a j) (R j)) := by
  obtain ⟨M, hM, h⟩ := hd.uniform_autocorr hμ
  exact locallyFinite_of_ball_bound hM (h j)

/-- Counting multiplicities can only increase the contribution of the diagonal. -/
theorem Counting.autocorr_zero_ge {μ : Measure X} (hμ : Counting μ) (a : X) (r : ℝ) :
    ENNReal.ofReal (μ.real (closedBall a r) / vol r / rho) ≤ autocorr μ a r {0} := by
  obtain ⟨⟨M, hM, h⟩, I, hI, p, hp⟩ := hμ
  have := locallyFinite_of_ball_bound hM h
  have hatom : ∀ᵐ x ∂μ, 1 ≤ μ {x} := by
    rw [hp, Measure.ae_sum_iff]
    intro i
    rw [ae_dirac_eq, eventually_pure, Measure.sum_apply _ (measurableSet_singleton _)]
    exact le_trans (by simp) (le_tsum (fun j => Measure.dirac (p j) {p i}) i)
  let m := μ.restrict (closedBall a r)
  have : IsFiniteMeasure m :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  have hd : Measurable (fun p : X × X => p.1 - p.2) :=
    measurable_fst.sub measurable_snd
  unfold autocorr
  rw [← normalized_mass_eq, smul_apply, smul_eq_mul,
    Measure.map_apply hd (measurableSet_singleton _),
    Measure.prod_apply_symm (hd (measurableSet_singleton _))]
  refine mul_le_mul_right ?_ _
  calc
    μ (closedBall a r) = ∫⁻ _ : X, 1 ∂m := by
      rw [lintegral_const, one_mul, Measure.restrict_apply_univ]
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_closedBall, ae_restrict_of_ae hatom]
        with y hy hay
      rw [Measure.restrict_apply' measurableSet_closedBall]
      refine hay.trans (measure_mono (singleton_subset_iff.mpr ⟨?_, hy⟩))
      exact sub_self y

/-! ## Vague subsequential compactness -/

/-- A common unit-ball bound gives a common mass bound on each compact set. -/
theorem uniform_mass_on_compact {μ : ℕ → Measure X} {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (h : ∀ j (b : X), μ j (closedBall b 1) ≤ M) {K : Set X} (hK : IsCompact K) :
    ∃ B : ℝ, ∀ j, (μ j).real K ≤ B := by
  obtain ⟨s, -, hs, hcover⟩ := hK.finite_cover_balls one_pos
  let B := ∑ _ ∈ hs.toFinset, M
  have hB : B ≠ ⊤ := ENNReal.sum_ne_top.mpr fun _ _ => hM
  refine ⟨B.toReal, fun j => ENNReal.toReal_mono hB ?_⟩
  calc
    μ j K ≤ μ j (⋃ b ∈ hs.toFinset, ball b 1) := measure_mono (by simpa using hcover)
    _ ≤ ∑ b ∈ hs.toFinset, μ j (ball b 1) := measure_biUnion_finset_le _ _
    _ ≤ B := Finset.sum_le_sum fun b _ => (measure_mono ball_subset_closedBall).trans (h j b)

/-- Banach–Alaoglu on countably many separable spaces, with the same subsequence
for all coordinates. -/
private theorem diagonal_weakDual (F : ℕ → Type) [∀ n, NormedAddCommGroup (F n)]
    [∀ n, NormedSpace ℝ (F n)] [∀ n, TopologicalSpace.SeparableSpace (F n)]
    (T : ℕ → ∀ n, StrongDual ℝ (F n)) (C : ℕ → ℝ) (h : ∀ j n, ‖T j n‖ ≤ C n) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ n (f : F n), ∃ c : ℝ,
      Tendsto (fun j => T (σ j) n f) atTop (𝓝 c) := by
  let K (n : ℕ) : Set (WeakDual ℝ (F n)) :=
    WeakDual.toStrongDual ⁻¹' closedBall 0 (C n)
  have hc (n : ℕ) : IsCompact (K n) := WeakDual.isCompact_closedBall _ _
  have (n : ℕ) : CompactSpace (K n) := isCompact_iff_compactSpace.mp (hc n)
  have (n : ℕ) : TopologicalSpace.MetrizableSpace (K n) :=
    WeakDual.metrizable_of_isCompact ℝ (F n) _ (hc n)
  let t (j : ℕ) (n : ℕ) : K n :=
    ⟨StrongDual.toWeakDual (T j n), by
      change T j n ∈ closedBall 0 (C n)
      simpa only [mem_closedBall, dist_zero_right] using h j n⟩
  obtain ⟨l, σ, hσ, ht⟩ := CompactSpace.tendsto_subseq t
  refine ⟨σ, hσ, ?_⟩
  intro n f
  have hn : Tendsto (fun j => (t (σ j) n).val) atTop (𝓝 (l n).val) :=
    (continuous_subtypeVal.tendsto (l n)).comp (tendsto_pi_nhds.mp ht n)
  exact ⟨(l n).val f, WeakDual.tendsto_iff_forall_eval_tendsto.mp hn f⟩

/-- Integration on a compact set as a bounded functional, with its mass bound. -/
private theorem integral_on_compact (K : Set X) [CompactSpace K] (μ : Measure X)
    [IsFiniteMeasureOnCompacts μ] :
    ∃ T : StrongDual ℝ C(↥K, ℝ), ‖T‖ ≤ μ.real K ∧
      ∀ f : C(X, ℝ), T (f.restrict K) = ∫ x in K, f x ∂μ := by
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  let m := μ.comap (Subtype.val : K → X)
  have hm : m univ = μ K := by
    rw [show m univ = _ from (MeasurableEmbedding.subtypeVal hK.measurableSet).comap_apply μ univ]
    simp
  have : IsFiniteMeasure m := ⟨hm ▸ hK.measure_lt_top⟩
  have hi (f : C(↥K, ℝ)) : Integrable f m :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  let L : C(↥K, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ x, f x ∂m
      map_add' := fun f g => integral_add (hi f) (hi g)
      map_smul' := fun c f => integral_smul c f }
  have hb (f : C(↥K, ℝ)) : ‖L f‖ ≤ μ.real K * ‖f‖ := by
    rw [mul_comm, measureReal_def, ← hm]
    exact norm_integral_le_of_norm_le_const (Eventually.of_forall f.norm_coe_le_norm)
  exact ⟨L.mkContinuous _ hb, L.mkContinuous_norm_le measureReal_nonneg hb,
    fun f => integral_subtype_comap hK.measurableSet f⟩

/-- Pointwise convergence of the integrals on compactly supported continuous tests
gives a measure representing their limit. -/
private theorem represent_limit (μ : ℕ → Measure X) [∀ j, IsFiniteMeasureOnCompacts (μ j)]
    (h : ∀ f : CompactlySupportedContinuousMap X ℝ,
      ∃ c, Tendsto (fun j => ∫ x, f x ∂μ j) atTop (𝓝 c)) :
    ∃ γ : Measure X, IsFiniteMeasureOnCompacts γ ∧ ∀ f : X → ℝ,
      Continuous f → HasCompactSupport f →
        Tendsto (fun j => ∫ x, f x ∂μ j) atTop (𝓝 (∫ x, f x ∂γ)) := by
  choose l hl using h
  let I (j : ℕ) := CompactlySupportedContinuousMap.integralPositiveLinearMap (μ j)
  have hi (f : CompactlySupportedContinuousMap X ℝ) :
      Tendsto (fun j => I j f) atTop (𝓝 (l f)) := hl f
  let Λ : CompactlySupportedContinuousMap X ℝ →ₚ[ℝ] ℝ :=
    { toFun := l
      map_add' := fun f g => tendsto_nhds_unique (hi (f + g)) (by
        simp only [map_add]
        exact (hi f).add (hi g))
      map_smul' := fun c f => tendsto_nhds_unique (hi (c • f)) (by
        simp only [map_smul]
        exact (hi f).const_smul c)
      monotone' := fun {_ _} hfg =>
        le_of_tendsto_of_tendsto (hi _) (hi _) (Eventually.of_forall fun j => (I j).monotone hfg) }
  refine ⟨RealRMK.rieszMeasure Λ, inferInstance, ?_⟩
  intro f hf hc
  let g : CompactlySupportedContinuousMap X ℝ := ⟨⟨f, hf⟩, hc⟩
  change Tendsto _ _ (𝓝 (∫ x, g x ∂RealRMK.rieszMeasure Λ))
  rw [RealRMK.integral_rieszMeasure]
  exact hl g

/-- A sequence of measures with a uniform bound on all closed unit balls has
a vaguely convergent subsequence. -/
theorem exists_vague_subseq (μ : ℕ → Measure X) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (h : ∀ j (b : X), μ j (closedBall b 1) ≤ M) :
    ∃ (σ : ℕ → ℕ) (γ : Measure X), StrictMono σ ∧ IsFiniteMeasureOnCompacts γ ∧
      ∀ f : X → ℝ, Continuous f → HasCompactSupport f →
        Tendsto (fun j => ∫ x, f x ∂μ (σ j)) atTop (𝓝 (∫ x, f x ∂γ)) := by
  have hμ (j : ℕ) : IsLocallyFiniteMeasure (μ j) := locallyFinite_of_ball_bound hM (h j)
  let K (n : ℕ) := closedBall (0 : X) (n : ℝ)
  have hc (n : ℕ) : IsCompact (K n) := isCompact_closedBall _ _
  have (n : ℕ) : CompactSpace (K n) := isCompact_iff_compactSpace.mp (hc n)
  choose B hB using fun n => uniform_mass_on_compact hM h (hc n)
  choose T hT heq using fun j n => integral_on_compact (K n) (μ j)
  obtain ⟨σ, hσ, ht⟩ := diagonal_weakDual (fun n => C(↥(K n), ℝ)) T B
    (fun j n => (hT j n).trans (hB n j))
  have hm (j : ℕ) : IsFiniteMeasureOnCompacts (μ (σ j)) := inferInstance
  suffices hlim : ∀ f : CompactlySupportedContinuousMap X ℝ,
      ∃ c, Tendsto (fun j => ∫ x, f x ∂μ (σ j)) atTop (𝓝 c) by
    obtain ⟨γ, hγ, hconv⟩ := represent_limit (fun j => μ (σ j)) hlim
    exact ⟨σ, γ, hσ, hγ, hconv⟩
  intro f
  obtain ⟨r, hr⟩ := f.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  obtain ⟨n, hn⟩ := exists_nat_gt r
  have hs : tsupport f ⊆ K n := hr.trans (closedBall_subset_closedBall hn.le)
  obtain ⟨c, hc⟩ := ht n (f.toContinuousMap.restrict (K n))
  refine ⟨c, hc.congr' (Eventually.of_forall fun j => ?_)⟩
  rw [heq]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => image_eq_zero_of_notMem_tsupport (mt (@hs x) hx))

/-- The autocorrelations of a translation-bounded measure have vague cluster
points along any sequence of balls satisfying the density condition. -/
theorem Density.exists_limit {μ : Measure X} {a : ℕ → X} {R : ℕ → ℝ}
    (hd : Density μ a R) (hμ : TB μ) :
    ∃ (σ : ℕ → ℕ) (γ : Measure X), StrictMono σ ∧ Limit μ (a ∘ σ) (R ∘ σ) γ := by
  obtain ⟨M, hM, h⟩ := hd.uniform_autocorr hμ
  exact exists_vague_subseq (fun j => autocorr μ (a j) (R j)) hM h

/-- Existence of the autocorrelation subsequence in Theorem 2. -/
theorem clusterExistence : ClusterExistence := by
  intro μ hμ a R _ hd
  exact hd.exists_limit hμ.1

/-! ## Mass estimates under vague convergence -/

/-- One continuous cutoff bounds the two masses for every locally finite measure. -/
private theorem exists_mass_cutoff {K s : Set X} (hK : IsCompact K) (hs : IsOpen s)
    (hKs : K ⊆ s) :
    ∃ f : C(X, ℝ), HasCompactSupport f ∧ ∀ ν : Measure X, IsFiniteMeasureOnCompacts ν →
      ν K ≤ ENNReal.ofReal (∫ x, f x ∂ν) ∧ ENNReal.ofReal (∫ x, f x ∂ν) ≤ ν s := by
  obtain ⟨f, hfK, hfs, hfc, hf⟩ := exists_continuous_one_zero_of_isCompact hK
    hs.isClosed_compl (disjoint_compl_right.mono_left hKs)
  refine ⟨f, hfc, ?_⟩
  intro ν hν
  have hi : Integrable f ν := f.continuous.integrable_of_hasCompactSupport hfc
  constructor
  · conv_lhs => rw [← ENNReal.ofReal_toReal hK.measure_lt_top.ne]
    apply ENNReal.ofReal_le_ofReal
    rw [← measureReal_def, ← integral_indicator_one hK.measurableSet]
    refine integral_mono ((integrable_indicator_iff hK.measurableSet).mpr
      (integrableOn_const hK.measure_lt_top.ne)) hi ?_
    intro x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, hfK hx]
    · rw [indicator_of_notMem hx]
      exact (hf x).1
  · by_cases hj : ν s = ⊤
    · rw [hj]
      exact le_top
    conv_rhs => rw [← ENNReal.ofReal_toReal hj]
    apply ENNReal.ofReal_le_ofReal
    rw [← measureReal_def, ← integral_indicator_one hs.measurableSet]
    refine integral_mono hi ((integrable_indicator_iff hs.measurableSet).mpr
      (integrableOn_const hj)) ?_
    intro x
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx]
      exact (hf x).2
    · rw [indicator_of_notMem hx, hfs hx]
      exact le_rfl

/-- Upper bounds on the masses of an open set pass to a vague limit
when the bounds themselves converge. -/
theorem measure_open_le_of_vague {μ : ℕ → Measure X} [∀ j, IsFiniteMeasureOnCompacts (μ j)]
    {γ : Measure X} [IsFiniteMeasureOnCompacts γ]
    (hv : ∀ f : X → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun j => ∫ x, f x ∂μ j) atTop (𝓝 (∫ x, f x ∂γ)))
    {s : Set X} (hs : IsOpen s) {C : ℕ → ℝ≥0∞} {c : ℝ≥0∞}
    (hc : Tendsto C atTop (𝓝 c)) (h : ∀ j, μ j s ≤ C j) : γ s ≤ c := by
  rw [hs.measure_eq_iSup_isCompact]
  refine iSup_le fun K => iSup_le fun hKs => iSup_le fun hK => ?_
  obtain ⟨f, hfc, hf⟩ := exists_mass_cutoff hK hs hKs
  exact (hf γ inferInstance).1.trans
    (le_of_tendsto_of_tendsto (ENNReal.tendsto_ofReal (hv f f.continuous hfc)) hc
      (Eventually.of_forall fun j => (hf (μ j) inferInstance).2.trans (h j)))

/-- Lower bounds on the masses of a compact set pass to a vague limit
when the bounds themselves converge. -/
theorem le_measure_compact_of_vague {μ : ℕ → Measure X} [∀ j, IsFiniteMeasureOnCompacts (μ j)]
    {γ : Measure X} [IsFiniteMeasureOnCompacts γ]
    (hv : ∀ f : X → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun j => ∫ x, f x ∂μ j) atTop (𝓝 (∫ x, f x ∂γ)))
    {K : Set X} (hK : IsCompact K) {C : ℕ → ℝ≥0∞} {c : ℝ≥0∞}
    (hc : Tendsto C atTop (𝓝 c)) (h : ∀ j, C j ≤ μ j K) : c ≤ γ K := by
  rw [K.measure_eq_iInf_isOpen]
  refine le_iInf fun s => le_iInf fun hKs => le_iInf fun hs => ?_
  obtain ⟨f, hfc, hf⟩ := exists_mass_cutoff hK hs hKs
  exact le_trans (le_of_tendsto_of_tendsto hc (ENNReal.tendsto_ofReal (hv f f.continuous hfc))
    (Eventually.of_forall fun j => (h j).trans (hf (μ j) inferInstance).1))
    (hf γ inferInstance).2

/-- A uniform open unit-ball bound suffices for translation boundedness. -/
theorem tb_of_open_ball_bound {γ : Measure X} {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (h : ∀ b : X, γ (ball b 1) ≤ M) : TB γ := by
  obtain ⟨s, -, hs, hcover⟩ := (isCompact_closedBall (0 : X) 1).finite_cover_balls one_pos
  refine ⟨∑ _ ∈ hs.toFinset, M, ENNReal.sum_ne_top.mpr fun _ _ => hM, fun a => ?_⟩
  calc
    γ (closedBall a 1) ≤ γ (⋃ b ∈ hs.toFinset, ball (b + a) 1) := by
      apply measure_mono
      intro x hx
      have hx' : x - a ∈ closedBall (0 : X) 1 := by
        simpa only [mem_closedBall, dist_eq_norm, sub_zero] using hx
      obtain ⟨b, hb, hb'⟩ := mem_iUnion₂.mp (hcover hx')
      refine mem_iUnion₂.mpr ⟨b, hs.mem_toFinset.mpr hb, ?_⟩
      rw [mem_ball, dist_eq_norm, show x - (b + a) = x - a - b by abel]
      rwa [mem_ball, dist_eq_norm] at hb'
    _ ≤ ∑ b ∈ hs.toFinset, γ (ball (b + a) 1) := measure_biUnion_finset_le _ _
    _ ≤ _ := Finset.sum_le_sum fun b _ => h (b + a)

/-- Any vague limit of measures with a common unit-ball bound is translation bounded. -/
theorem tb_of_vague_limit {μ : ℕ → Measure X} {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (h : ∀ j (b : X), μ j (closedBall b 1) ≤ M) {γ : Measure X}
    [IsFiniteMeasureOnCompacts γ]
    (hv : ∀ f : X → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun j => ∫ x, f x ∂μ j) atTop (𝓝 (∫ x, f x ∂γ))) : TB γ := by
  have hμ (j : ℕ) : IsLocallyFiniteMeasure (μ j) := locallyFinite_of_ball_bound hM (h j)
  apply tb_of_open_ball_bound hM
  intro b
  exact measure_open_le_of_vague hv isOpen_ball tendsto_const_nhds
    (fun j => (measure_mono ball_subset_closedBall).trans (h j b))

/-- The original local mass bound holds on *open* unit balls of every
autocorrelation limit, since the relative densities tend to one. -/
theorem Limit.ball_le {μ γ : Measure X} {a : ℕ → X} {R : ℕ → ℝ}
    (hl : Limit μ a R γ) (hd : Density μ a R) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (h : ∀ b : X, μ (closedBall b 1) ≤ M) (b : X) : γ (ball b 1) ≤ M := by
  have := hl.1
  have hi := autocorr_locallyFinite hd ⟨M, hM, h⟩
  have hc := ENNReal.Tendsto.const_mul hd.tendsto_relative_mass (Or.inr hM)
  rw [mul_one] at hc
  exact measure_open_le_of_vague (μ := fun j => autocorr μ (a j) (R j))
    hl.2 isOpen_ball hc (fun j => (measure_mono ball_subset_closedBall).trans
      (autocorr_closedBall_le_density hM h (a j) (R j) b))

/-- Translation boundedness of every vague autocorrelation limit. -/
theorem Limit.translationBounded {μ γ : Measure X} {a : ℕ → X} {R : ℕ → ℝ}
    (hl : Limit μ a R γ) (hd : Density μ a R) (hμ : TB μ) : TB γ := by
  obtain ⟨M, hM, h⟩ := hμ
  exact tb_of_open_ball_bound hM (hl.ball_le hd hM h)

/-- The diagonal contributes at least one unit atom at the origin of every
vague limit of normalized counting autocorrelations. -/
theorem Limit.dirac_le {μ γ : Measure X} {a : ℕ → X} {R : ℕ → ℝ}
    (hl : Limit μ a R γ) (hd : Density μ a R) (hμ : Counting μ) :
    Measure.dirac 0 ≤ γ := by
  have := hl.1
  have hi := autocorr_locallyFinite hd hμ.1
  have ho : 1 ≤ γ {0} := le_measure_compact_of_vague
    (μ := fun j => autocorr μ (a j) (R j)) hl.2 isCompact_singleton hd.tendsto_relative_mass
    (fun j => hμ.autocorr_zero_ge (a j) (R j))
  intro s
  rw [Measure.dirac_apply]
  by_cases hs : (0 : X) ∈ s
  · rw [indicator_of_mem hs]
    exact ho.trans (measure_mono (singleton_subset_iff.mpr hs))
  · rw [indicator_of_notMem hs]
    exact zero_le

end
end Cell
