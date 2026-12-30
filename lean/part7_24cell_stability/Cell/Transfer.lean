-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Statements
public import Cell.Diffraction
public import Cell.FiniteDiffraction

@[expose] public section
namespace Cell
noncomputable section
open MeasureTheory Metric Filter Set FourierTransform
open scoped ENNReal Topology RealInnerProductSpace

variable {μ γ ν : Measure X} {a : ℕ → X} {R : ℕ → ℝ}

/-!
# Transfer of Fourier tests to an autocorrelation limit

Averaging over unit balls controls the cost of changing the window near
its boundary. In the difference `x - y` we remove the restriction on `x`.
This makes translation of the physical test correspond to modulation
without reflection of its frequency support.
-/

/-! ## Boundary layers -/

/-- Bound the mass of a measurable set by the volume of any set containing
all the closed unit balls centered at its points. -/
theorem measure_mul_unitBall_le {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (h : ∀ b : X, μ (closedBall b 1) ≤ M) {s t : Set X} (hs : MeasurableSet s)
    (hst : ∀ x ∈ s, closedBall x 1 ⊆ t) :
    volume (closedBall (0 : X) 1) * μ s ≤ M * volume t := by
  have hμ : TB μ := ⟨M, hM, h⟩
  let := hμ.locallyFinite
  let K (x y : X) : ℝ≥0∞ := (closedBall x 1).indicator 1 y
  have hm : Measurable (Function.uncurry K) := by
    have hset : MeasurableSet {p : X × X | dist p.2 p.1 ≤ 1} :=
      measurableSet_le (by fun_prop) measurable_const
    exact measurable_one.indicator hset
  calc
    _ = ∫⁻ _ in s, volume (closedBall (0 : X) 1) ∂μ := (setLIntegral_const _ _).symm
    _ = ∫⁻ x in s, ∫⁻ y in t, K x y ∂volume ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hs] with x hx
      change _ = ∫⁻ y in t, (closedBall x 1).indicator 1 y ∂volume
      rw [lintegral_indicator_one measurableSet_closedBall,
        Measure.restrict_apply measurableSet_closedBall, inter_eq_self_of_subset_left (hst x hx),
        Measure.addHaar_closedBall_center volume x]
    _ = ∫⁻ y in t, ∫⁻ x in s, K x y ∂μ ∂volume := lintegral_lintegral_swap hm.aemeasurable
    _ ≤ ∫⁻ _ in t, M ∂volume := by
      refine lintegral_mono fun y => (setLIntegral_le_lintegral _ _).trans ?_
      have he : (fun x => K x y) = (closedBall y 1).indicator 1 := by
        ext x
        simp only [K, Set.indicator, mem_closedBall, dist_comm y x, Pi.one_apply]
      rw [he, lintegral_indicator_one measurableSet_closedBall]
      exact h y
    _ = _ := setLIntegral_const _ _

/-- The mass of a boundary layer of width `d` is controlled by the
volume of the layer thickened by one on each side, uniformly in the center. -/
theorem shell_mass_le {M : ℝ≥0∞} (hM : M ≠ ⊤) (h : ∀ b : X, μ (closedBall b 1) ≤ M)
    (b : X) (r : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    vol 1 * μ.real (closedBall b r \ closedBall b (r - d)) ≤
      M.toReal * (vol (r + 1) - vol (r - d - 1)) := by
  let t := closedBall b (r + 1) \ closedBall b (r - d - 1)
  have ht : volume t ≠ ⊤ :=
    (measure_lt_top_mono sdiff_subset measure_closedBall_lt_top).ne
  have hb := measure_mul_unitBall_le hM h
    (s := closedBall b r \ closedBall b (r - d)) (t := t)
    (measurableSet_closedBall.diff measurableSet_closedBall) (by
      intro x hx y hy
      simp only [t, Set.mem_sdiff, mem_closedBall, not_le] at hx hy ⊢
      constructor
      · linarith [dist_triangle y x b]
      · linarith [dist_triangle x y b, dist_comm y x])
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top hM ht) hb
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← measureReal_def (μ := volume) (s := t)] at hh
  unfold t at hh
  rw [measureReal_sdiff (closedBall_subset_closedBall (by linarith)) measurableSet_closedBall
    measure_closedBall_lt_top.ne, Measure.addHaar_real_closedBall_center,
    Measure.addHaar_real_closedBall_center volume b] at hh
  exact hh

/-- Adding any fixed offset to a growing radius preserves the asymptotic volume. -/
theorem tendsto_vol_add_div (hR : Tendsto R atTop atTop) (c : ℝ) :
    Tendsto (fun j => vol (R j + c) / vol (R j)) atTop (𝓝 1) := by
  have hq : Tendsto (fun j => c / R j) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hR
  have hpow : Tendsto (fun j => (1 + c / R j) ^ 4) atTop (𝓝 1) := by
    simpa using (hq.const_add 1).pow 4
  refine hpow.congr' ?_
  filter_upwards [hR.eventually (eventually_gt_atTop 0),
    hR.eventually (eventually_ge_atTop (-c))] with j hj hc
  have hv : 0 < volume.real (ball (0 : X) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : X) one_pos).ne' measure_ball_lt_top.ne
  rw [vol, vol, Measure.addHaar_real_closedBall _ _ (show 0 ≤ R j + c by linarith),
    Measure.addHaar_real_closedBall _ _ hj.le, finrank_euclideanSpace_fin,
    mul_div_mul_right _ _ hv.ne', ← div_pow, add_div, div_self hj.ne']

/-- The mass of every fixed-width boundary layer divided by the ball
volume tends to zero, for arbitrary moving centers. -/
theorem TB.tendsto_shell_div (hμ : TB μ) (a : ℕ → X) (hR : Tendsto R atTop atTop)
    {d : ℝ} (hd : 0 ≤ d) :
    Tendsto (fun j => μ.real (closedBall (a j) (R j) \ closedBall (a j) (R j - d)) /
      vol (R j)) atTop (𝓝 0) := by
  obtain ⟨M, hM, h⟩ := hμ
  have hv := Packing.vol_pos one_pos
  have ht := ((tendsto_vol_add_div hR 1).sub (tendsto_vol_add_div hR (-d - 1))).const_mul
    (M.toReal / vol 1)
  rw [sub_self, mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun j => div_nonneg measureReal_nonneg measureReal_nonneg) ?_
  filter_upwards with j
  rw [← sub_div, ← mul_div_assoc, show R j + (-d - 1) = R j - d - 1 by ring]
  apply div_le_div_of_nonneg_right _ (show 0 ≤ vol (R j) from measureReal_nonneg)
  rw [div_mul_eq_mul_div, le_div_iff₀ hv, mul_comm]
  exact shell_mass_le hM h _ _ hd

/-! ## Schwartz tests in a ball window -/

/-- Uniform decay of integrals over sets at distance at least `d` from
a moving point. The case `d = 0` bounds the entire integral. -/
theorem TB.schwartz_tail_shift (hμ : TB μ) (f : SchwartzMap X ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : X) (s : Set X), MeasurableSet s →
      ∀ d : ℝ, 0 ≤ d → (∀ x ∈ s, d ≤ dist x y) →
      (∫ x in s, ‖f (x - y)‖ ∂μ) ≤ C / (1 + d) := by
  obtain ⟨M, hM, h⟩ := hμ
  obtain ⟨A, hA, ha⟩ := uniform_schwartz_tail f
  refine ⟨A * M.toReal, by positivity, ?_⟩
  intro y s hs d hd hdist
  let T (x : X) := x - y
  have hT : Measurable T := measurable_id.sub measurable_const
  have hb (b : X) : μ.map T (closedBall b 1) ≤ M := by
    rw [Measure.map_apply hT measurableSet_closedBall]
    refine (measure_mono ?_).trans (h (b + y))
    intro x hx
    change dist (x - y) b ≤ 1 at hx
    rw [mem_closedBall, dist_eq_norm, show x - (b + y) = x - y - b by abel]
    rwa [dist_eq_norm] at hx
  let t := (fun z : X => z + y) ⁻¹' s
  have ht : MeasurableSet t := (measurable_id.add measurable_const) hs
  have he : T ⁻¹' t = s := by ext x; simp [t, T]
  have hd' (z : X) (hz : z ∈ t) : d ≤ ‖z‖ := by
    simpa only [dist_eq_norm, add_sub_cancel_right] using hdist (z + y) hz
  have hu := ha hM hb d t ht hd'
  rw [setIntegral_map ht f.continuous.norm.aestronglyMeasurable hT.aemeasurable, he] at hu
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact hu

/-- Absolute integrability of the difference kernel with just one finite factor. -/
theorem TB.integrable_schwartz_sub (hμ : TB μ) (f : SchwartzMap X ℂ)
    (m : Measure X) [IsFiniteMeasure m] :
    Integrable (fun p : X × X => f (p.1 - p.2)) (μ.prod m) := by
  let := hμ.locallyFinite
  have hc : Continuous (fun p : X × X => f (p.1 - p.2)) :=
    f.continuous.comp (continuous_fst.sub continuous_snd)
  refine (integrable_prod_iff' hc.aestronglyMeasurable).mpr
    ⟨Eventually.of_forall (hμ.integrable_shift f), ?_⟩
  have hm : StronglyMeasurable (fun y => ∫ x, ‖f (x - y)‖ ∂μ) :=
    StronglyMeasurable.integral_prod_left (f := fun x y => ‖f (x - y)‖)
      hc.norm.stronglyMeasurable
  obtain ⟨C, -, h⟩ := hμ.schwartz_tail_shift f
  refine (integrable_const C).mono' hm.aestronglyMeasurable ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simpa using h y univ MeasurableSet.univ 0 le_rfl (fun _ _ => dist_nonneg)

/-- Removing one window changes a normalized pairing by at most a Schwartz
tail times the relative count, plus a constant times the relative shell mass. -/
theorem TB.autocorr_window_error (hμ : TB μ) (f : SchwartzMap X ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : X) (r d : ℝ), 0 ≤ d →
      dist (∫ z, f z ∂autocorr μ b r)
        ((rho * vol r)⁻¹ • ∫ y in closedBall b r, ∫ x, f (x - y) ∂μ ∂μ) ≤
      μ.real (closedBall b r) / vol r / rho * (C / (1 + d)) +
      μ.real (closedBall b r \ closedBall b (r - d)) / vol r / rho * C := by
  let := hμ.locallyFinite
  obtain ⟨C, hC, htail⟩ := hμ.schwartz_tail_shift f
  refine ⟨C, hC, ?_⟩
  intro b r d hd
  let B := closedBall b r
  let S := B \ closedBall b (r - d)
  let m := μ.restrict B
  have hB : MeasurableSet B := measurableSet_closedBall
  have hS : MeasurableSet S := hB.diff measurableSet_closedBall
  have : IsFiniteMeasure m := ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  have hi := hμ.integrable_schwartz_sub f m
  have hiB : Integrable (fun p : X × X => f (p.1 - p.2)) (m.prod m) :=
    hi.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hg : Integrable (S.indicator (fun _ => C)) m := (integrable_const C).indicator hS
  have hρ : 0 < rho := by norm_num [rho]
  have hv : 0 ≤ vol r := measureReal_nonneg
  have ht : 0 ≤ (rho * vol r)⁻¹ := by positivity
  have hsub : Measurable (fun p : X × X => p.1 - p.2) := measurable_fst.sub measurable_snd
  unfold autocorr
  dsimp only
  rw [integral_smul_measure, ENNReal.toReal_ofReal ht,
    integral_map hsub.aemeasurable f.continuous.aestronglyMeasurable,
    integral_prod_symm _ hiB, dist_comm, dist_eq_norm, ← smul_sub, norm_smul,
    Real.norm_of_nonneg ht, ← integral_sub hi.integral_prod_right hiB.integral_prod_right]
  calc
    _ ≤ (rho * vol r)⁻¹ * ∫ y, C / (1 + d) + S.indicator (fun _ => C) y ∂m := by
      apply mul_le_mul_of_nonneg_left _ ht
      refine norm_integral_le_of_norm_le ((integrable_const _).add hg) ?_
      filter_upwards [ae_restrict_mem hB] with y hy
      change ‖(∫ x, f (x - y) ∂μ) - (∫ x in B, f (x - y) ∂μ)‖ ≤ _
      rw [← integral_add_compl hB (hμ.integrable_shift f y), add_sub_cancel_left]
      refine (norm_integral_le_integral_norm _).trans ?_
      by_cases hs : y ∈ S
      · rw [indicator_of_mem hs]
        have h0 := htail y Bᶜ hB.compl 0 le_rfl (fun _ _ => dist_nonneg)
        rw [add_zero, div_one] at h0
        exact h0.trans (le_add_of_nonneg_left (by positivity))
      · rw [indicator_of_notMem hs, add_zero]
        have hy' : dist y b ≤ r - d := mem_closedBall.mp (by
          by_contra hn
          exact hs ⟨hy, hn⟩)
        apply htail y Bᶜ hB.compl d hd
        intro x hx
        have hx' : r < dist x b := lt_of_not_ge (fun he => hx (mem_closedBall.mpr he))
        linarith [dist_triangle x y b]
    _ = _ := by
      rw [integral_add (integrable_const _) hg, integral_indicator hS]
      unfold m
      rw [Measure.restrict_restrict_of_subset (show S ⊆ B from sdiff_subset),
        setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
      simp only [S, B, div_eq_mul_inv, mul_inv]
      ring

/-- The normalized count in the window tends to one. -/
theorem Density.tendsto_relative_count (hd : Density μ a R) :
    Tendsto (fun j => μ.real (closedBall (a j) (R j)) / vol (R j) / rho) atTop (𝓝 1) := by
  unfold Density at hd
  simpa only [div_self (show rho ≠ 0 by norm_num [rho])] using hd.div_const rho

/-- The discrepancy vanishes even before choosing a vague limit. -/
theorem Density.tendsto_autocorr_window_error (hd : Density μ a R)
    (hμ : TB μ) (hR : Tendsto R atTop atTop) (f : SchwartzMap X ℂ) :
    Tendsto (fun j => dist (∫ z, f z ∂autocorr μ (a j) (R j))
      ((rho * vol (R j))⁻¹ • ∫ y in closedBall (a j) (R j), ∫ x, f (x - y) ∂μ ∂μ))
      atTop (𝓝 0) := by
  obtain ⟨C, hC, herr⟩ := hμ.autocorr_window_error f
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let d := C / ε
  have hd' : 0 ≤ d := div_nonneg hC hε.le
  have hsmall : C / (1 + d) < ε := by
    rw [div_lt_iff₀ (by positivity), mul_add, mul_one, mul_div_cancel₀ _ hε.ne']
    exact lt_add_of_pos_left _ hε
  have ht := (hd.tendsto_relative_count.mul_const (C / (1 + d))).add
    (((hμ.tendsto_shell_div a hR hd').div_const rho).mul_const C)
  rw [one_mul, zero_div, zero_mul, add_zero] at ht
  filter_upwards [ht.eventually_lt_const hsmall] with j hj
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  exact (herr (a j) (R j) d hd').trans_lt hj

/-- Pairing with the limit is equivalent to averaging full translates
against the points of the window. Only the outer variable is restricted. -/
theorem Limit.schwartz_transfer (hl : Limit μ a R γ) (hd : Density μ a R)
    (hμ : TB μ) (hR : Tendsto R atTop atTop) (f : SchwartzMap X ℂ) :
    Tendsto (fun j => (rho * vol (R j))⁻¹ •
      ∫ y in closedBall (a j) (R j), ∫ x, f (x - y) ∂μ ∂μ)
      atTop (𝓝 (∫ z, f z ∂γ)) :=
  (hl.schwartz hd hμ f).congr_dist (hd.tendsto_autocorr_window_error hμ hR f)

/-- If all translates integrate to the same constant, the normalized
autocorrelation limit has exactly this pairing. -/
theorem Limit.integral_eq_of_shift (hl : Limit μ a R γ) (hd : Density μ a R)
    (hμ : TB μ) (hR : Tendsto R atTop atTop) (f : SchwartzMap X ℂ) {c : ℂ}
    (hc : ∀ y : X, (∫ x, f (x - y) ∂μ) = c) :
    (∫ z, f z ∂γ) = c := by
  apply tendsto_nhds_unique (hl.schwartz_transfer hd hμ hR f)
  have ht := hd.tendsto_relative_count.smul (tendsto_const_nhds (x := c))
  rw [one_smul] at ht
  refine ht.congr' (Eventually.of_forall fun j => ?_)
  simp only [hc, setIntegral_const, smul_smul]
  congr 1
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

/-! ## Local Fourier identities -/

/-- Modulate a frequency test by translating its transform. Inversion
shows that the multiplier at `ξ` is the character with positive exponent. -/
theorem fourierInv_shift_fourier (f : SchwartzMap X ℂ) (y ξ : X) :
    𝓕⁻ (shiftTest (𝓕 f) y) ξ = phase y (-ξ) * f ξ := by
  have hinv (g : SchwartzMap X ℂ) : 𝓕⁻ g ξ = 𝓕 g (-ξ) := by
    rw [SchwartzMap.fourierInv_apply_eq]
    rfl
  rw [hinv, fourier_shiftTest, ← hinv, fourierInv_fourier_eq]

/-- A translated Fourier transform can still be tested in the same
frequency set, with the value at zero unchanged. -/
theorem TestsIn.shift_fourier {s : Set X} {f : SchwartzMap X ℂ} (hf : TestsIn s f)
    (y : X) : ∃ g : SchwartzMap X ℂ, TestsIn s g ∧ g 0 = f 0 ∧ 𝓕 g = shiftTest (𝓕 f) y := by
  let g := 𝓕⁻ (shiftTest (𝓕 f) y)
  have hs : Function.support g ⊆ Function.support f := by
    intro ξ hξ
    change f ξ ≠ 0
    intro he
    exact hξ (by rw [show g ξ = _ from fourierInv_shift_fourier f y ξ, he, mul_zero])
  refine ⟨g, ⟨hf.1.mono hs, (closure_mono hs).trans hf.2⟩, ?_, fourier_fourierInv_eq _⟩
  simp [g, fourierInv_shift_fourier, phase]

/-- For translation-bounded measures, local Fourier identities of this form pass to
autocorrelations along growing balls with limiting density one half.
-/
theorem Limit.fourier_test_transfer (hl : Limit μ a R γ) (hd : Density μ a R)
    (hμ : TB μ) (hR : Tendsto R atTop atTop) {s : Set X} {F : ℂ → ℂ}
    (he : ∀ f : SchwartzMap X ℂ, TestsIn s f → (∫ x, 𝓕 f x ∂μ) = F (f 0))
    (f : SchwartzMap X ℂ) (hf : TestsIn s f) :
    (∫ z, 𝓕 f z ∂γ) = F (f 0) := by
  apply hl.integral_eq_of_shift hd hμ hR (𝓕 f)
  intro y
  obtain ⟨g, hg, hg0, hg'⟩ := hf.shift_fourier y
  simpa only [hg', shiftTest_apply, hg0] using he g hg

/-- For translation-bounded measures, both tests pass to autocorrelation limits along
growing balls of limiting density one half. -/
theorem Limit.transfer (hl : Limit μ a R γ) (hd : Density μ a R)
    (hμ : TB μ) (hR : Tendsto R atTop atTop) :
    (∀ s : Set X, Silent μ s → Silent γ s) ∧ (Gap μ → Gap γ) :=
  ⟨fun _ hs => hl.fourier_test_transfer hd hμ hR (F := fun _ => 0) hs,
    fun hg => hl.fourier_test_transfer hd hμ hR (F := fun z => (rho : ℂ) * z) hg⟩

/-- The two test transfers of Theorem 2. -/
theorem testTransfer : TestTransfer := by
  rintro μ γ ν hμ ⟨⟨a, R, hR, hd, hl⟩, -, -⟩
  obtain ⟨hs, hg⟩ := hl.transfer hd hμ.1 hR
  exact ⟨fun s _ => hs s, hg⟩

/-- Diffraction is supported on the distributional Fourier support of
the original measure, independently of any unit gap. -/
theorem Diffraction.supportConclusion (h : Diffraction μ γ ν) (hμ : TB μ) :
    SupportConclusion μ ν := by
  obtain ⟨⟨a, R, hR, hd, hl⟩, hν, hp⟩ := h
  exact support_of_silent_tests hp (fun s _ => (hl.transfer hd hμ hR).1 s)

/-- Under the unit gap the diffraction inside the open unit ball is
exactly the unit atom at the origin. -/
theorem Diffraction.restrict_unit_ball (h : Diffraction μ γ ν) (hμ : TB μ)
    (hg : Gap μ) : ν.restrict (ball (0 : X) 1) = Measure.dirac 0 := by
  obtain ⟨⟨a, R, hR, hd, hl⟩, hν, hp⟩ := h
  have hγ := (hl.transfer hd hμ hR).2 hg
  refine Measure.OuterRegular.ext_isOpen fun s hs => ?_
  let t := s ∩ ball (0 : X) 1
  have ht : IsOpen t := hs.inter isOpen_ball
  have he (f : SchwartzMap X ℂ) (hf : TestsIn t f) :
      (∫ x, f x ∂ν) = ∫ x, f x ∂Measure.dirac (0 : X) := by
    rw [integral_dirac]
    exact mul_left_cancel₀ (show (rho : ℂ) ≠ 0 by norm_num [rho])
      ((hp f).symm.trans (hγ f ⟨hf.1, hf.2.trans inter_subset_right⟩))
  rw [Measure.restrict_apply hs.measurableSet,
    show ν t = Measure.dirac (0 : X) t from le_antisymm
      (mass_le_of_tests ht he) (mass_le_of_tests ht fun f hf => (he f hf).symm)]
  simp only [Measure.dirac_apply', ht.measurableSet, hs.measurableSet]
  by_cases h0 : (0 : X) ∈ s
  · have ht0 : (0 : X) ∈ t := ⟨h0, mem_ball_self one_pos⟩
    rw [indicator_of_mem ht0, indicator_of_mem h0]
  · have ht0 : (0 : X) ∉ t := fun hx => h0 hx.1
    rw [indicator_of_notMem ht0, indicator_of_notMem h0]

end
end Cell
