-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Basic
public import Cell.Density
public import Cell.GapCount
public import Cell.Transfer

@[expose] public section
namespace Cell
noncomputable section
open MeasureTheory Metric Set Filter
open scoped ENNReal FourierTransform

/-! # Uniform cubic error in the count on a closed ball

The mass lost on moving a ball lies in an inner shell of the original ball.
Estimating each direction separately gives linear growth in the displacement,
so averaging only costs the first absolute moment of the smoothing kernel.
-/

variable {μ : Measure X}

private theorem vol_eq_pow_four_mul {r : ℝ} (hr : 0 ≤ r) :
    vol r = r ^ 4 * vol 1 := by
  rw [vol, vol, Measure.addHaar_real_closedBall _ _ hr,
    Measure.addHaar_real_closedBall _ _ zero_le_one, finrank_euclideanSpace_fin, one_pow, one_mul]

/-- A tangent line to the fourth power gives a lower bound even at
negative radii, where the ball is empty. -/
private theorem vol_sub_le {r : ℝ} (hr : 0 ≤ r) (s : ℝ) :
    vol r - vol s ≤ 4 * r ^ 3 * (r - s) * vol 1 := by
  have hv := (Packing.vol_pos one_pos).le
  rw [vol_eq_pow_four_mul hr]
  rcases le_total 0 s with hs | hs
  · rw [vol_eq_pow_four_mul hs, ← sub_mul]
    apply mul_le_mul_of_nonneg_right _ hv
    linarith only [mul_nonneg (sq_nonneg (r - s))
      (show 0 ≤ 3 * r ^ 2 + 2 * r * s + s ^ 2 by positivity)]
  · refine (sub_le_self _ (show 0 ≤ vol s from measureReal_nonneg)).trans ?_
    apply mul_le_mul_of_nonneg_right _ hv
    linarith only [mul_nonneg (pow_nonneg hr 3) (show 0 ≤ 3 * r - 4 * s by linarith)]

private theorem closedBall_mass_sub_le {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hm : ∀ x : X, μ (closedBall x 1) ≤ M) (a b : X) {R : ℝ} (hR : 0 ≤ R) :
    μ.real (closedBall a R) - μ.real (closedBall b R) ≤
      16 * M.toReal * (1 + R ^ 3) * (2 + dist a b) := by
  let := (show TB μ from ⟨M, hM, hm⟩).locallyFinite
  have hs : closedBall a (R - dist a b) ⊆ closedBall b R := by
    intro x hx
    rw [mem_closedBall] at hx ⊢
    linarith [dist_triangle x a b]
  have hc : (R + 1) ^ 3 ≤ 4 * (1 + R ^ 3) := by
    linarith only [mul_nonneg (sq_nonneg (R - 1)) (show 0 ≤ R + 1 by positivity)]
  refine (sub_le_sub_left (measureReal_mono hs measure_closedBall_lt_top.ne) _).trans ?_
  rw [← measureReal_sdiff (closedBall_subset_closedBall (sub_le_self R dist_nonneg))
    measurableSet_closedBall measure_closedBall_lt_top.ne]
  apply le_of_mul_le_mul_left _ (Packing.vol_pos one_pos)
  refine (shell_mass_le hM hm a R dist_nonneg).trans ?_
  calc
    _ ≤ M.toReal * (4 * (R + 1) ^ 3 * (R + 1 - (R - dist a b - 1)) * vol 1) :=
      mul_le_mul_of_nonneg_left (vol_sub_le (by positivity) _) ENNReal.toReal_nonneg
    _ = vol 1 * (4 * M.toReal * (R + 1) ^ 3 * (2 + dist a b)) := by ring
    _ ≤ vol 1 * (4 * M.toReal * (4 * (1 + R ^ 3)) * (2 + dist a b)) := by
      have hv := Packing.vol_pos one_pos
      gcongr
    _ = _ := by ring

/-- A common unit ball bound gives a common translation estimate for all
closed balls. The dependence on the separation of centers is at most linear. -/
theorem abs_sub_closedBall_mass_le {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hm : ∀ x : X, μ (closedBall x 1) ≤ M) (a b : X) {R : ℝ} (hR : 0 ≤ R) :
    |μ.real (closedBall a R) - μ.real (closedBall b R)| ≤
      16 * M.toReal * (1 + R ^ 3) * (2 + dist a b) := by
  rw [abs_sub_le_iff]
  exact ⟨closedBall_mass_sub_le hM hm a b hR, by
    rw [dist_comm]
    exact closedBall_mass_sub_le hM hm b a hR⟩

/-- Integrating a constant convolution over a ball amounts to averaging
the masses of its translates. The change of variables is `z = x - y`. -/
theorem TB.integral_shifted_closedBall (hμ : TB μ) (f : SchwartzMap X ℂ)
    (hc : ∀ x, (∫ y, ‖f (x - y)‖ ∂μ) = rho) (a : X) (R : ℝ) :
    Integrable (fun z => μ.real (closedBall (a - z) R) * ‖f z‖) ∧
    (∫ z, μ.real (closedBall (a - z) R) * ‖f z‖) = rho * vol R := by
  let := hμ.locallyFinite
  let B := closedBall a R
  let F (x y : X) := ‖f (x - y)‖
  have hi : Integrable (Function.uncurry F) ((volume.restrict B).prod μ) := by
    have hF : Continuous (Function.uncurry F) :=
      f.continuous.norm.comp (continuous_fst.sub continuous_snd)
    refine (integrable_prod_iff hF.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards with x
      by_contra hn
      exact (by norm_num [rho] : rho ≠ 0) ((hc x).symm.trans (integral_undef hn))
    · simp only [Function.uncurry, F, norm_norm, hc]
      exact integrableOn_const measure_closedBall_lt_top.ne
  let G (z y : X) := (closedBall (a - z) R).indicator (fun _ => ‖f z‖) y
  have hm : Measurable (Function.uncurry G) := by
    have hs : MeasurableSet {p : X × X | dist p.2 (a - p.1) ≤ R} :=
      measurableSet_le (by fun_prop) measurable_const
    exact (f.continuous.norm.comp continuous_fst).measurable.indicator hs
  have hx (y : X) : (∫ z, G z y) = ∫ x in B, F x y := by
    rw [← integral_sub_right_eq_self _ y, ← integral_indicator measurableSet_closedBall]
    apply integral_congr_ae
    filter_upwards with x
    simp only [G, F, Set.indicator, mem_closedBall, dist_eq_norm,
      show y - (a - (x - y)) = x - a by abel]
  have hg : Integrable (Function.uncurry G) (volume.prod μ) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards with y
      have he : (fun z => G z y) = (closedBall (a - y) R).indicator (fun z => ‖f z‖) := by
        funext z
        simp only [G, Set.indicator, mem_closedBall, dist_eq_norm,
          show y - (a - z) = z - (a - y) by abel]
      change Integrable (fun z => G z y)
      rw [he]
      exact f.integrable.norm.indicator measurableSet_closedBall
    · have hn (z y : X) : ‖G z y‖ = G z y := by
        simp only [G, norm_indicator_eq_indicator_norm, norm_norm]
      simp only [Function.uncurry, hn, hx]
      exact hi.integral_prod_right
  have hy (z : X) : (∫ y, G z y ∂μ) = μ.real (closedBall (a - z) R) * ‖f z‖ := by
    unfold G
    rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul]
  simp only [← hy]
  refine ⟨hg.integral_prod_left, ?_⟩
  rw [integral_integral_swap hg]
  simp only [hx]
  rw [← integral_integral_swap hi]
  simp only [F, hc, B, setIntegral_const, smul_eq_mul,
    Measure.addHaar_real_closedBall_center, vol, mul_comm]

/-- The error is controlled by the unit ball bound and the first absolute
moment of a normalized kernel with constant convolution. -/
theorem closedBall_error_of_convolution {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hm : ∀ x : X, μ (closedBall x 1) ≤ M) (f : SchwartzMap X ℂ)
    (hf : (∫ z, ‖f z‖) = 1) (hc : ∀ x, (∫ y, ‖f (x - y)‖ ∂μ) = rho)
    (a : X) {R : ℝ} (hR : 0 ≤ R) :
    |μ.real (closedBall a R) - rho * vol R| ≤
      16 * M.toReal * (∫ z, (2 + ‖z‖) * ‖f z‖) * (1 + R ^ 3) := by
  have hμ : TB μ := ⟨M, hM, hm⟩
  obtain ⟨hi, he⟩ := hμ.integral_shifted_closedBall f hc a R
  have hw : Integrable (fun z => (2 + ‖z‖) * ‖f z‖) := by
    simp only [add_mul]
    refine (f.integrable.norm.const_mul 2).add ?_
    simpa only [pow_one] using f.integrable_pow_mul volume 1
  let A := 16 * M.toReal * (1 + R ^ 3)
  calc
    _ = ‖∫ z, μ.real (closedBall a R) * ‖f z‖ -
        μ.real (closedBall (a - z) R) * ‖f z‖‖ := by
      rw [integral_sub (f.integrable.norm.const_mul _) hi, integral_const_mul,
        hf, mul_one, he, Real.norm_eq_abs]
    _ ≤ ∫ z, A * ((2 + ‖z‖) * ‖f z‖) := by
      refine norm_integral_le_of_norm_le (hw.const_mul A) ?_
      filter_upwards with z
      rw [← sub_mul, norm_mul, norm_norm, Real.norm_eq_abs, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simpa only [dist_eq_norm, sub_sub_cancel] using
        abs_sub_closedBall_mass_le hM hm a (a - z) hR
    _ = _ := by
      rw [integral_const_mul]
      unfold A
      ring

/-- One constant works for every measure with the open unit gap, for all
centers and all nonnegative radii. -/
theorem uniform_closedBall_error_of_gap :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure X, Gap μ → ∀ (a : X) (R : ℝ), 0 ≤ R →
      |μ.real (closedBall a R) - rho * vol R| ≤ C * (1 + R ^ 3) := by
  obtain ⟨M, hM, hm⟩ := uniform_mass_of_gap
  let b := PhaseBump.ofAutocorrelation
  let C := 16 * M.toReal * (∫ z, (2 + ‖z‖) * ‖𝓕 b.test z‖)
  have hC : 0 ≤ C := mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)
  refine ⟨C + 1, by positivity, ?_⟩
  intro μ hg a R hR
  refine (closedBall_error_of_convolution hM (hm μ hg) (𝓕 b.test)
    b.integral_norm_fourier (hg.integral_fourier_norm b) a hR).trans ?_
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

/-- Uniform cubic count error for closed balls under the open unit gap. -/
theorem uniform_count_error_of_gap :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure X, Counting μ → Gap μ → ∀ (a : X) (R : ℝ), 0 < R →
      |μ.real (closedBall a R) - rho * vol R| ≤ C * (1 + R ^ 3) := by
  obtain ⟨C, hC, h⟩ := uniform_closedBall_error_of_gap
  exact ⟨C, hC, fun μ _ hg a R hR => h μ hg a R hR.le⟩

end
end Cell
