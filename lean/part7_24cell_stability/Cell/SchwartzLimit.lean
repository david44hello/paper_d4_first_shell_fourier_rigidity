-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Statements
public import Cell.Vague
public import Cell.Fourier

@[expose] public section
namespace Cell
noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology FourierTransform

/-!
# From vague convergence to convergence on Schwartz tests

Averaging the weight `phaseWeight` on unit balls makes the dependence on the
ball bound explicit. One more power of decay gives uniform control of the
tails, so continuous compactly supported cutoffs suffice for the limit.

Open unit balls suffice for averaging. This permits direct use of
`Limit.ball_le` to bound diffraction masses in terms of the original
measure, uniformly over the averaging sequence.
-/

variable {μ γ ν : Measure X} {M : ℝ≥0∞}

/-! ## A quantitative averaging estimate -/

/-- The unit-ball averaging estimate for the reference weight, with the
mass bound factored out. -/
theorem integral_phaseWeight_le (hM : M ≠ ⊤) (h : ∀ b : X, μ (ball b 1) ≤ M) :
    (∫ x, phaseWeight x ∂μ) ≤
      (2 ^ 10 * (∫ x, phaseWeight x) / volume.real (ball (0 : X) 1)) * M.toReal := by
  have ht : TB μ := tb_of_open_ball_bound hM h
  let := ht.locallyFinite
  have hw : Integrable phaseWeight := by
    have hi : Integrable (fun x : X => (1 + ‖x‖) ^ (-(↑(10 : ℕ) : ℝ))) :=
      integrable_one_add_norm (by norm_num [X])
    refine hi.congr (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, phaseWeight]
  have hμw : Integrable phaseWeight μ := ht.integrable_weight 10 hw
  let v := volume.real (ball (0 : X) 1)
  have hv : 0 < v := ENNReal.toReal_pos
    (measure_ball_pos volume (0 : X) one_pos).ne' measure_ball_lt_top.ne
  let g : X × X → ℝ := fun t => (ball t.1 1).indicator (fun _ => phaseWeight t.1) t.2
  have hgm : Measurable g := by
    have hm : MeasurableSet {t : X × X | dist t.2 t.1 < 1} :=
      measurableSet_lt (by fun_prop) measurable_const
    exact (show Measurable (fun t : X × X => phaseWeight t.1) by
      unfold phaseWeight; fun_prop).indicator hm
  have hg (x : X) : (∫ y, g (x, y)) = v * phaseWeight x := by
    simp only [g, integral_indicator measurableSet_ball, setIntegral_const,
      Measure.addHaar_real_ball_center, smul_eq_mul, v]
  have hi : Integrable g (μ.prod volume) := by
    refine (integrable_prod_iff hgm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards with x
      exact (integrable_indicator_iff measurableSet_ball).mpr
        (integrableOn_const (C := phaseWeight x) measure_ball_lt_top.ne)
    · refine (hμw.const_mul v).congr ?_
      filter_upwards with x
      rw [← hg]
      apply integral_congr_ae
      filter_upwards with y
      exact (Real.norm_of_nonneg (indicator_nonneg (fun _ _ => (phaseWeight_pos x).le) y)).symm
  rw [div_mul_eq_mul_div, le_div_iff₀ hv, mul_comm _ v, ← integral_const_mul]
  calc
    _ = ∫ x, ∫ y, g (x, y) ∂volume ∂μ :=
      integral_congr_ae (Eventually.of_forall fun x => (hg x).symm)
    _ = ∫ y, ∫ x, g (x, y) ∂μ ∂volume := by
      rw [← integral_prod g hi, integral_prod_symm g hi]
    _ ≤ ∫ y, M.toReal * (2 ^ 10 * phaseWeight y) := by
      refine integral_mono hi.integral_prod_right ((hw.const_mul _).const_mul _) fun y => ?_
      have he : (fun x => g (x, y)) = (ball y 1).indicator phaseWeight := by
        ext x
        simp only [g, Set.indicator, mem_ball, dist_comm y x]
      rw [he, integral_indicator measurableSet_ball]
      calc
        _ ≤ ∫ _ in ball y 1, 2 ^ 10 * phaseWeight y ∂μ := by
          refine setIntegral_mono_on hμw.integrableOn
            (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball ?_
          intro x hx
          have hxy := norm_add_le (y - x) x
          rw [sub_add_cancel, ← dist_eq_norm, dist_comm] at hxy
          rw [phaseWeight, phaseWeight, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
            inv_mul_eq_div, div_le_iff₀ (by positivity), ← mul_pow]
          exact pow_le_pow_left₀ (by positivity) (by linarith [mem_ball.mp hx, norm_nonneg x]) _
        _ ≤ _ := by
          rw [setIntegral_const, smul_eq_mul]
          exact mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hM (h y))
            (mul_nonneg (by norm_num) (phaseWeight_pos y).le)
    _ = _ := by rw [integral_const_mul, integral_const_mul, mul_comm]

private theorem schwartz_decay (f : SchwartzMap X ℂ) :
    ∃ A : ℝ, 0 < A ∧ ∀ x, (1 + ‖x‖) * ‖f x‖ ≤ A * phaseWeight x := by
  let S := (Finset.Iic ((11, 0) : ℕ × ℕ)).sup
    (fun m => SchwartzMap.seminorm ℝ (E := X) (F := ℂ) m.1 m.2)
  refine ⟨max 1 (2 ^ 11 * S f), one_pos.trans_le (le_max_left _ _), fun x => ?_⟩
  have hs := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (11, 0))
    (k := 11) (n := 0) le_rfl le_rfl f x
  rw [norm_iteratedFDeriv_zero] at hs
  rw [phaseWeight, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm _ (_ ^ 10),
    ← mul_assoc, ← pow_succ]
  exact hs.trans (le_max_right _ _)

/-- One constant controls all masses and all radii, including radius zero.
The estimate applies to any measurable subset outside the open ball. -/
theorem uniform_schwartz_tail_of_ball (f : SchwartzMap X ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : ℝ≥0∞}, M ≠ ⊤ → ∀ {μ : Measure X},
      (∀ b : X, μ (ball b 1) ≤ M) → ∀ (R : ℝ) (s : Set X), MeasurableSet s →
      (∀ x ∈ s, R ≤ ‖x‖) → (1 + R) * (∫ x in s, ‖f x‖ ∂μ) ≤ C * M.toReal := by
  obtain ⟨A, hA, ha⟩ := schwartz_decay f
  let B := 2 ^ 10 * (∫ x, phaseWeight x) / volume.real (ball (0 : X) 1)
  refine ⟨A * max 1 B, mul_pos hA (one_pos.trans_le (le_max_left _ _)), ?_⟩
  intro M hM μ h R s hs hR
  have ht : TB μ := tb_of_open_ball_bound hM h
  rw [← integral_const_mul, mul_assoc]
  calc
    _ ≤ ∫ x in s, A * phaseWeight x ∂μ := by
      refine setIntegral_mono_on (((ht.integrable_schwartz f).norm.const_mul _).integrableOn)
        ((ht.integrable_phaseWeight.const_mul _).integrableOn) hs fun x hx => ?_
      exact (mul_le_mul_of_nonneg_right (add_le_add_right (hR x hx) _) (norm_nonneg _)).trans (ha x)
    _ ≤ ∫ x, A * phaseWeight x ∂μ := setIntegral_le_integral
      (ht.integrable_phaseWeight.const_mul _) (Eventually.of_forall fun x =>
        mul_nonneg hA.le (phaseWeight_pos x).le)
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left ((integral_phaseWeight_le hM h).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) ENNReal.toReal_nonneg)) hA.le

/-- The tail estimate in terms of the closed unit balls in `TB`. -/
theorem uniform_schwartz_tail (f : SchwartzMap X ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : ℝ≥0∞}, M ≠ ⊤ → ∀ {μ : Measure X},
      (∀ b : X, μ (closedBall b 1) ≤ M) → ∀ (R : ℝ) (s : Set X), MeasurableSet s →
      (∀ x ∈ s, R ≤ ‖x‖) → (1 + R) * (∫ x in s, ‖f x‖ ∂μ) ≤ C * M.toReal := by
  obtain ⟨C, hC, hc⟩ := uniform_schwartz_tail_of_ball f
  refine ⟨C, hC, fun {_} hM {_} h => hc hM ?_⟩
  exact fun b => (measure_mono ball_subset_closedBall).trans (h b)

/-- The absolute integral of a fixed Schwartz test is bounded linearly in
the common bound on the masses of open unit balls. -/
theorem uniform_integral_norm_schwartz_of_ball (f : SchwartzMap X ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : ℝ≥0∞}, M ≠ ⊤ → ∀ {μ : Measure X},
      (∀ b : X, μ (ball b 1) ≤ M) → (∫ x, ‖f x‖ ∂μ) ≤ C * M.toReal := by
  obtain ⟨C, hC, hc⟩ := uniform_schwartz_tail_of_ball f
  refine ⟨C, hC, fun {_} hM {_} h => ?_⟩
  simpa using hc hM h 0 univ MeasurableSet.univ (fun x _ => norm_nonneg x)

/-- The absolute integral of a fixed Schwartz test is bounded linearly in
the common bound on the masses of closed unit balls. -/
theorem uniform_integral_norm_schwartz (f : SchwartzMap X ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : ℝ≥0∞}, M ≠ ⊤ → ∀ {μ : Measure X},
      (∀ b : X, μ (closedBall b 1) ≤ M) → (∫ x, ‖f x‖ ∂μ) ≤ C * M.toReal := by
  obtain ⟨C, hC, hc⟩ := uniform_schwartz_tail f
  refine ⟨C, hC, fun {_} hM {_} h => ?_⟩
  simpa using hc hM h 0 univ MeasurableSet.univ (fun x _ => norm_nonneg x)

/-- Translating the test costs no change in the uniform bound. -/
theorem uniform_integral_norm_shift (f : SchwartzMap X ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : ℝ≥0∞}, M ≠ ⊤ → ∀ {μ : Measure X},
      (∀ b : X, μ (closedBall b 1) ≤ M) → ∀ p : X,
      (∫ x, ‖f (x - p)‖ ∂μ) ≤ C * M.toReal := by
  obtain ⟨C, hC, hc⟩ := uniform_integral_norm_schwartz f
  refine ⟨C, hC, ?_⟩
  intro M hM μ h p
  have hm : Measurable (fun x : X => x - p) := by fun_prop
  rw [← integral_map hm.aemeasurable f.continuous.norm.aestronglyMeasurable]
  apply hc hM
  intro b
  rw [Measure.map_apply hm measurableSet_closedBall]
  refine (measure_mono ?_).trans (h (b + p))
  intro x hx
  change dist (x - p) b ≤ 1 at hx
  rw [mem_closedBall, dist_eq_norm, show x - (b + p) = x - p - b by abel]
  rwa [dist_eq_norm] at hx

/-! ## A smooth majorant of the unit ball -/

private def unitCutoff : ContDiffBump (0 : X) := ⟨1, 2, one_pos, by norm_num⟩

private def unitTest : SchwartzMap X ℂ :=
  (unitCutoff.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp unitCutoff.contDiff)

private theorem unitCutoff_continuous (p : X) : Continuous (fun x => unitCutoff (x - p)) :=
  unitCutoff.continuous.comp (continuous_id.sub continuous_const)

private theorem unitCutoff_compact (p : X) : HasCompactSupport (fun x => unitCutoff (x - p)) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall p 2) ?_
  intro x hx
  rw [mem_closedBall, dist_eq_norm]
  by_contra! hn
  exact hx (unitCutoff.zero_of_le_dist (by rw [dist_zero_right]; exact hn.le))

private theorem unitCutoff_majorant [IsFiniteMeasureOnCompacts μ] (p : X) :
    μ (closedBall p 1) ≤ ENNReal.ofReal (∫ x, unitCutoff (x - p) ∂μ) := by
  conv_lhs => rw [← ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]
  apply ENNReal.ofReal_le_ofReal
  rw [← measureReal_def, ← integral_indicator_one measurableSet_closedBall]
  refine integral_mono ((integrable_indicator_iff measurableSet_closedBall).mpr
    (integrableOn_const measure_closedBall_lt_top.ne))
    ((unitCutoff_continuous p).integrable_of_hasCompactSupport (unitCutoff_compact p)) ?_
  intro x
  by_cases hx : x ∈ closedBall p 1
  · rw [indicator_of_mem hx]
    change 1 ≤ unitCutoff (x - p)
    rw [unitCutoff.one_of_mem_closedBall (show x - p ∈ closedBall 0 unitCutoff.rIn from by
      rw [mem_closedBall, dist_zero_right, ← dist_eq_norm]; exact hx)]
  · rw [indicator_of_notMem hx]
    exact unitCutoff.nonneg

/-! ## Vague limits -/

variable {ι : Type*} {l : Filter ι} {m : ι → Measure X}

private theorem tb_of_vague [l.NeBot] [IsFiniteMeasureOnCompacts γ] (hM : M ≠ ⊤)
    (h : ∀ i b, m i (closedBall b 1) ≤ M)
    (hv : ∀ f : X → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun i => ∫ x, f x ∂m i) l (𝓝 (∫ x, f x ∂γ))) : TB γ := by
  obtain ⟨C, -, hc⟩ := uniform_integral_norm_shift unitTest
  refine ⟨ENNReal.ofReal (C * M.toReal), ENNReal.ofReal_ne_top, fun p =>
    (unitCutoff_majorant p).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  refine le_of_tendsto (hv _ (unitCutoff_continuous p) (unitCutoff_compact p)) ?_
  filter_upwards with i
  refine le_trans ?_ (hc hM (h i) p)
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards with x
  change unitCutoff (x - p) = ‖(unitCutoff (x - p) : ℂ)‖
  rw [Complex.norm_real, Real.norm_of_nonneg unitCutoff.nonneg]

private theorem vague_complex [∀ i, IsFiniteMeasureOnCompacts (m i)]
    [IsFiniteMeasureOnCompacts γ]
    (hv : ∀ f : X → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun i => ∫ x, f x ∂m i) l (𝓝 (∫ x, f x ∂γ)))
    (f : X → ℂ) (hf : Continuous f) (hs : HasCompactSupport f) :
    Tendsto (fun i => ∫ x, f x ∂m i) l (𝓝 (∫ x, f x ∂γ)) := by
  have hr := hv (Complex.re ∘ f) (Complex.continuous_re.comp hf)
    (hs.comp_left (by simp))
  have hi := hv (Complex.im ∘ f) (Complex.continuous_im.comp hf)
    (hs.comp_left (by simp))
  have he (ν : Measure X) [IsFiniteMeasureOnCompacts ν] :
      (∫ x, (f x).re ∂ν : ℝ) + (∫ x, (f x).im ∂ν : ℝ) * Complex.I =
        ∫ x, f x ∂ν := by
    have hint : Integrable f ν := hf.integrable_of_hasCompactSupport hs
    change (↑(∫ x, RCLike.re (f x) ∂ν) : ℂ) + ↑(∫ x, RCLike.im (f x) ∂ν) * Complex.I = _
    rw [integral_re hint, integral_im hint]
    exact Complex.re_add_im _
  have ht := (Complex.continuous_ofReal.continuousAt.tendsto.comp hr).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp hi).mul_const Complex.I)
  simpa only [Function.comp_apply, he] using ht

private theorem exists_compact_approx (f : SchwartzMap X ℂ) (hM : M ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : X → ℂ, Continuous g ∧ HasCompactSupport g ∧ ∀ {μ : Measure X},
      (∀ b : X, μ (closedBall b 1) ≤ M) → dist (∫ x, f x ∂μ) (∫ x, g x ∂μ) < ε := by
  obtain ⟨C, hC, hc⟩ := uniform_schwartz_tail f
  let R := C * M.toReal / ε + 1
  have hR : 0 < R := by unfold R; positivity
  have hsmall : C * M.toReal < (1 + R) * ε := (div_lt_iff₀ hε).mp (by unfold R; linarith)
  let b : ContDiffBump (0 : X) := ⟨R, R + 1, hR, by linarith⟩
  let g (x : X) := b x • f x
  have hg : Continuous g := b.continuous.smul f.continuous
  have hs : HasCompactSupport g := b.hasCompactSupport.smul_right (f' := ⇑f)
  refine ⟨g, hg, hs, ?_⟩
  intro μ h
  have ht : TB μ := ⟨M, hM, h⟩
  let := ht.locallyFinite
  have hf := ht.integrable_schwartz f
  let s := (closedBall (0 : X) R)ᶜ
  have hms : MeasurableSet s := measurableSet_closedBall.compl
  rw [dist_eq_norm, ← integral_sub hf (hg.integrable_of_hasCompactSupport hs)]
  calc
    _ ≤ ∫ x, s.indicator (fun y => ‖f y‖) x ∂μ := by
      refine norm_integral_le_of_norm_le (hf.norm.indicator hms) ?_
      filter_upwards with x
      by_cases hx : x ∈ s
      · rw [indicator_of_mem hx, show f x - g x = (1 - b x) • f x by
          rw [sub_smul, one_smul], norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr b.le_one)]
        exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ b.nonneg)
      · have hx' : x ∈ closedBall 0 b.rIn := not_not.mp hx
        simp only [indicator_of_notMem hx, g, b.one_of_mem_closedBall hx', one_smul,
          sub_self, norm_zero, le_refl]
    _ = ∫ x in s, ‖f x‖ ∂μ := integral_indicator hms
    _ < ε := by
      have hdist (x : X) (hx : x ∈ s) : R ≤ ‖x‖ := by
        simp only [s, mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hx
        exact hx.le
      exact lt_of_mul_lt_mul_left ((hc hM h R s hms hdist).trans_lt hsmall) (by positivity)

/-- Vague convergence on real continuous compactly supported tests under
a common unit-ball bound implies convergence on every complex Schwartz
test. Only local finiteness is assumed for the limit. -/
theorem tendsto_schwartz_of_vague [l.NeBot] [IsFiniteMeasureOnCompacts γ] (hM : M ≠ ⊤)
    (h : ∀ i b, m i (closedBall b 1) ≤ M)
    (hv : ∀ f : X → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun i => ∫ x, f x ∂m i) l (𝓝 (∫ x, f x ∂γ)))
    (f : SchwartzMap X ℂ) :
    Tendsto (fun i => ∫ x, f x ∂m i) l (𝓝 (∫ x, f x ∂γ)) := by
  have hm (i : ι) : IsLocallyFiniteMeasure (m i) := TB.locallyFinite ⟨M, hM, h i⟩
  obtain ⟨N, hN, hn⟩ := tb_of_vague hM h hv
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hε' : 0 < ε / 3 := by positivity
  obtain ⟨g, hg, hs, he⟩ := exists_compact_approx f (ENNReal.add_ne_top.mpr ⟨hM, hN⟩) hε'
  have hγ := he (μ := γ) (fun b => (hn b).trans le_add_self)
  filter_upwards [Metric.tendsto_nhds.mp (vague_complex hv g hg hs) _ hε'] with i hi
  have hi' := he (μ := m i) (fun b => (h i b).trans le_self_add)
  rw [dist_comm] at hγ
  refine (dist_triangle4 _ (∫ x, g x ∂m i) (∫ x, g x ∂γ) _).trans_lt ?_
  linarith only [hi, hi', hγ]

/-- A common local mass bound preserves the Fourier gap under vague convergence. -/
theorem gap_of_vague [l.NeBot] [IsFiniteMeasureOnCompacts γ] (hM : M ≠ ⊤)
    (h : ∀ i b, m i (closedBall b 1) ≤ M)
    (hv : ∀ f : X → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun i => ∫ x, f x ∂m i) l (𝓝 (∫ x, f x ∂γ)))
    (hg : ∀ i, Gap (m i)) : Gap γ := by
  intro f hf
  exact tendsto_nhds_unique (tendsto_schwartz_of_vague hM h hv (𝓕 f))
    (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (hg i f hf).symm))

/-! ## Autocorrelation and diffraction -/

variable {a : ℕ → X} {R : ℕ → ℝ}

/-- A vague autocorrelation limit along balls satisfying the density
condition is also a limit on complex Schwartz tests. -/
theorem Limit.schwartz (hl : Limit μ a R γ) (hd : Density μ a R) (hμ : TB μ)
    (f : SchwartzMap X ℂ) :
    Tendsto (fun j => ∫ x, f x ∂autocorr μ (a j) (R j)) atTop (𝓝 (∫ x, f x ∂γ)) := by
  have := hl.1
  obtain ⟨M, hM, h⟩ := hd.uniform_autocorr hμ
  exact tendsto_schwartz_of_vague (m := fun j => autocorr μ (a j) (R j)) hM h hl.2 f

/-- Fourier testing of the finite autocorrelations recovers the integral
against the diffraction measure, with the density factor. -/
theorem Limit.fourier (hl : Limit μ a R γ) (hd : Density μ a R) (hμ : TB μ)
    (H : Pair γ ν) (ψ : SchwartzMap X ℂ) :
    Tendsto (fun j => ∫ x, 𝓕 ψ x ∂autocorr μ (a j) (R j)) atTop
      (𝓝 ((rho : ℂ) * ∫ ξ, ψ ξ ∂ν)) := by
  rw [← H.fourier ψ]
  exact hl.schwartz hd hμ (𝓕 ψ)

/-- Translating a smooth majorant on the frequency side changes the
physical test by a factor of modulus one. -/
private theorem fourier_mass_le [IsFiniteMeasureOnCompacts ν] (H : FourierPair γ ν) (p : X) :
    ν (closedBall p 1) ≤ ENNReal.ofReal (2 * ‖∫ x, 𝓕 (shiftTest unitTest p) x ∂γ‖) := by
  refine (unitCutoff_majorant p).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [H]
  change _ ≤ 2 * ‖(rho : ℂ) * (∫ x, (unitCutoff (x - p) : ℂ) ∂ν)‖
  have hn : 0 ≤ ∫ x, unitCutoff (x - p) ∂ν := integral_nonneg fun _ => unitCutoff.nonneg
  rw [integral_complex_ofReal, ← Complex.ofReal_mul, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (by norm_num [rho]) hn), rho]
  linarith

/-- For a locally finite Fourier partner, the unit-ball masses are bounded
by an absolute constant times the mass bound on open physical unit balls.
Neither origin mass hypothesis is needed. -/
theorem uniform_fourier_closedBall :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : ℝ≥0∞}, M ≠ ⊤ → ∀ {γ ν : Measure X},
      (∀ b : X, γ (ball b 1) ≤ M) → IsFiniteMeasureOnCompacts ν →
      FourierPair γ ν → ∀ p : X, ν (closedBall p 1) ≤ ENNReal.ofReal (C * M.toReal) := by
  obtain ⟨C, hC, hc⟩ := uniform_integral_norm_schwartz_of_ball (𝓕 unitTest)
  refine ⟨2 * C, by positivity, ?_⟩
  intro M hM γ ν h hν H p
  refine (fourier_mass_le H p).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans ?_) (by norm_num)
  simp only [fourier_shiftTest, norm_mul, norm_phase, one_mul]
  exact hc hM h

/-- Translation boundedness transfers to any locally finite Fourier partner. -/
theorem FourierPair.translationBounded [IsFiniteMeasureOnCompacts ν] (H : FourierPair γ ν)
    (hγ : TB γ) : TB ν := by
  obtain ⟨M, hM, h⟩ := hγ
  obtain ⟨C, -, hc⟩ := uniform_fourier_closedBall
  exact ⟨ENNReal.ofReal (C * M.toReal), ENNReal.ofReal_ne_top,
    hc hM (fun b => (measure_mono ball_subset_closedBall).trans (h b)) inferInstance H⟩

/-- In particular, one bound for the original measure controls the
diffraction masses uniformly over all averaging sequences and limits. -/
theorem uniform_diffraction_closedBall :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : ℝ≥0∞}, M ≠ ⊤ → ∀ {μ γ ν : Measure X},
      (∀ b : X, μ (closedBall b 1) ≤ M) → Diffraction μ γ ν →
      ∀ p : X, ν (closedBall p 1) ≤ ENNReal.ofReal (C * M.toReal) := by
  obtain ⟨C, hC, hc⟩ := uniform_fourier_closedBall
  refine ⟨C, hC, ?_⟩
  rintro M hM μ γ ν h ⟨⟨a, R, -, hd, hl⟩, hν, H⟩
  exact hc hM (hl.ball_le hd hM h) hν H

end
end Cell
