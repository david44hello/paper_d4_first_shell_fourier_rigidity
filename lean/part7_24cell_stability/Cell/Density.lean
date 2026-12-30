-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Statements
public import Cell.SchwartzLimit
public import Cell.Diffraction
public import Cell.PhaseKernel

@[expose] public section
namespace Cell
noncomputable section
open MeasureTheory Metric Set Filter
open scoped ENNReal Topology FourierTransform

/-! # Uniform density from a constant convolution -/

/-- Inversion at zero gives the total mass of the nonnegative kernel. -/
theorem PhaseBump.integral_norm_fourier (b : PhaseBump) :
    (∫ z, ‖𝓕 b.test z‖) = 1 := by
  apply Complex.ofReal_injective
  have hi : 𝓕⁻ (𝓕 b.test : SchwartzMap X ℂ) (0 : X) = 1 := by
    rw [FourierTransform.fourierInv_fourier_eq, b.normalized]
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq] at hi
  rw [← integral_complex_ofReal, Complex.ofReal_one]
  simpa only [inner_zero_right, AddChar.map_zero_eq_one, one_smul, ← b.fourier_nonneg] using hi

variable {μ ν : Measure X}

/-- A ball containing the radius-`t` neighborhood of the kernel center
captures the whole integral up to a uniform error of order `1/t`. -/
private theorem truncate_kernel (hν : TB ν) (f : SchwartzMap X ℂ) :
    ∃ C : ℝ, ∀ (g : X ≃ᵢ X) (a : X) (r t : ℝ), 0 < t →
      g ⁻¹' closedBall 0 t ⊆ closedBall a r →
      (∫ y, ‖f (g y)‖ ∂ν) - C / t ≤ ∫ y in closedBall a r, ‖f (g y)‖ ∂ν := by
  let := hν.locallyFinite
  obtain ⟨M, hM, hm⟩ := hν
  obtain ⟨A, -, ha⟩ := uniform_schwartz_tail f
  refine ⟨A * M.toReal, ?_⟩
  intro g a r t ht hs
  have hb (b : X) : ν.map g (closedBall b 1) ≤ M := by
    rw [Measure.map_apply g.continuous.measurable measurableSet_closedBall]
    refine (measure_mono ?_).trans (hm (g.symm b))
    intro y hy
    rwa [mem_closedBall, ← g.dist_eq y, g.apply_symm_apply]
  have hmap : TB (ν.map g) := ⟨M, hM, hb⟩
  have hi := (hmap.integrable_schwartz f).norm
  have htail := ha hM hb t (closedBall 0 t)ᶜ measurableSet_closedBall.compl (by
    intro x hx
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hx
    exact hx.le)
  have he : (∫ z in (closedBall 0 t)ᶜ, ‖f z‖ ∂ν.map g) ≤ A * M.toReal / t := by
    rw [le_div_iff₀ ht, mul_comm]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      (integral_nonneg fun _ => norm_nonneg _)).trans htail
  rw [← integral_map g.continuous.measurable.aemeasurable
    f.continuous.norm.aestronglyMeasurable,
    ← integral_add_compl (s := closedBall 0 t) measurableSet_closedBall hi]
  refine le_trans (sub_le_iff_le_add.mpr (add_le_add le_rfl he)) ?_
  rw [setIntegral_map measurableSet_closedBall f.continuous.norm.aestronglyMeasurable
    g.continuous.measurable.aemeasurable]
  exact setIntegral_mono_set ((f.continuous.norm.comp g.continuous).continuousOn.integrableOn_compact
    (isCompact_closedBall a r)) (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun _ hy => hs hy)

/-- Integrate on a pair of concentric balls. Truncation in the larger
ball loses at most the tail beyond the difference of the radii. -/
private theorem compare_balls (hμ : TB μ) (hν : TB ν) (f : SchwartzMap X ℂ)
    (g : X → X ≃ᵢ X) (hg : Continuous (fun p : X × X => g p.1 p.2))
    (hz : ∀ x, g x x = 0) {c d : ℝ} (hd : d ≠ 0)
    (hc₁ : ∀ x, (∫ y, ‖f (g x y)‖ ∂ν) = c)
    (hc₂ : ∀ y, (∫ x, ‖f (g x y)‖ ∂μ) = d) :
    ∃ C : ℝ, ∀ (a : X) (r t : ℝ), 0 < t →
      μ.real (closedBall a r) * (c - C / t) ≤ ν.real (closedBall a (r + t)) * d := by
  let := hμ.locallyFinite
  let := hν.locallyFinite
  obtain ⟨C, hC⟩ := truncate_kernel hν f
  refine ⟨C, ?_⟩
  intro a r t ht
  let K := fun x y => ‖f (g x y)‖
  have hi : Integrable (Function.uncurry K)
      ((μ.restrict (closedBall a r)).prod (ν.restrict (closedBall a (r + t)))) := by
    rw [Measure.prod_restrict]
    exact (f.continuous.norm.comp hg).continuousOn.integrableOn_compact
      ((isCompact_closedBall a r).prod (isCompact_closedBall a (r + t)))
  calc
    _ = ∫ _ in closedBall a r, c - C / t ∂μ := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ x in closedBall a r, ∫ y in closedBall a (r + t), K x y ∂ν ∂μ := by
      refine setIntegral_mono_on (integrableOn_const measure_closedBall_lt_top.ne)
        hi.integral_prod_left measurableSet_closedBall ?_
      intro x hx
      rw [← hc₁ x]
      refine hC (g x) a (r + t) t ht ?_
      intro y hy
      change dist (g x y) 0 ≤ t at hy
      rw [← hz x, (g x).dist_eq] at hy
      rw [mem_closedBall, add_comm]
      exact (dist_triangle y x a).trans (add_le_add hy (mem_closedBall.mp hx))
    _ = ∫ y in closedBall a (r + t), ∫ x in closedBall a r, K x y ∂μ ∂ν :=
      integral_integral_swap hi
    _ ≤ ∫ _ in closedBall a (r + t), d ∂ν := by
      refine integral_mono hi.integral_prod_right
        (integrableOn_const measure_closedBall_lt_top.ne) fun y => ?_
      have hiy : Integrable (fun x => K x y) μ := by
        by_contra hn
        exact hd ((hc₂ y).symm.trans (integral_undef hn))
      exact (setIntegral_le_integral hiy (Eventually.of_forall fun _ => norm_nonneg _)).trans_eq
        (hc₂ y)
    _ = _ := by rw [setIntegral_const, smul_eq_mul]

/-- Two-sided estimates, uniform in the center and valid at every positive
margin `t`. Neither estimate uses any count of points in a boundary layer. -/
theorem TB.ball_bounds_of_convolution (hμ : TB μ) (f : SchwartzMap X ℂ)
    (hm : (∫ z, ‖f z‖) = 1) (hc : ∀ x, (∫ y, ‖f (x - y)‖ ∂μ) = rho) :
    ∃ A B : ℝ, ∀ (a : X) (r t : ℝ), 0 < t →
      vol (r - t) * (rho - A / t) ≤ μ.real (closedBall a r) ∧
      μ.real (closedBall a r) * (1 - B / t) ≤ vol (r + t) * rho := by
  have hv : TB (volume : Measure X) :=
    ⟨volume (closedBall (0 : X) 1), measure_closedBall_lt_top.ne,
      fun a => (Measure.addHaar_closedBall_center volume a 1).le⟩
  have hi (y : X) : (∫ x, ‖f (x - y)‖) = 1 :=
    (integral_sub_right_eq_self (fun z => ‖f z‖) y).trans hm
  obtain ⟨A, hA⟩ := compare_balls hv hμ f IsometryEquiv.subLeft
    (continuous_fst.sub continuous_snd) (fun _ => sub_self _) one_ne_zero hc hi
  obtain ⟨B, hB⟩ := compare_balls hμ hv f IsometryEquiv.subRight
    (continuous_snd.sub continuous_fst) (fun _ => sub_self _) (by norm_num [rho] : rho ≠ 0) hi hc
  refine ⟨A, B, fun a r t ht => ⟨?_, ?_⟩⟩
  · simpa only [Measure.addHaar_real_closedBall_center volume a, sub_add_cancel, mul_one, vol]
      using hA a (r - t) t ht
  · simpa only [Measure.addHaar_real_closedBall_center volume a, vol] using hB a r t ht

private theorem tendsto_vol_ratio {S R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hs : ∀ᶠ j in atTop, 0 ≤ S j)
    (hr : Tendsto (fun j => S j / R j) atTop (𝓝 1)) :
    Tendsto (fun j => vol (S j) / vol (R j)) atTop (𝓝 1) := by
  have hv : 0 < volume.real (ball (0 : X) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : X) one_pos).ne' measure_ball_lt_top.ne
  have hp := hr.pow (Module.finrank ℝ X)
  rw [one_pow] at hp
  refine hp.congr' ?_
  filter_upwards [hs, hR.eventually (eventually_ge_atTop 0)] with j hsj hrj
  rw [vol, vol, Measure.addHaar_real_closedBall _ _ hsj, Measure.addHaar_real_closedBall _ _ hrj,
    mul_div_mul_right _ _ hv.ne', div_pow]

/-- For a translation-bounded measure, a Schwartz modulus of integral one whose
convolution is identically one half gives density one half along all growing balls. The
margin `√R` tends to
infinity while its ratio to the radius tends to zero. -/
theorem TB.density_of_convolution (hμ : TB μ) (f : SchwartzMap X ℂ)
    (hm : (∫ z, ‖f z‖) = 1) (hc : ∀ x, (∫ y, ‖f (x - y)‖ ∂μ) = rho)
    (a : ℕ → X) (R : ℕ → ℝ) (hR : Tendsto R atTop atTop) : Density μ a R := by
  obtain ⟨A, B, h⟩ := hμ.ball_bounds_of_convolution f hm hc
  let t := fun j => Real.sqrt (R j)
  have ht : Tendsto t atTop atTop := Real.tendsto_sqrt_atTop.comp hR
  have hr : ∀ᶠ j in atTop, 0 < R j := hR.eventually (eventually_gt_atTop 0)
  have ht' : ∀ᶠ j in atTop, 0 < t j := ht.eventually (eventually_gt_atTop 0)
  have hrel : Tendsto (fun j => t j / R j) atTop (𝓝 0) := by
    simp only [t, Real.sqrt_div_self]
    exact ht.inv_tendsto_atTop
  have hself : Tendsto (fun j => R j / R j) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (hr.mono fun _ hj => (div_self hj.ne').symm)
  have hinner : Tendsto (fun j => vol (R j - t j) / vol (R j)) atTop (𝓝 1) := by
    refine tendsto_vol_ratio hR ?_ ?_
    · filter_upwards [hR.eventually (eventually_ge_atTop 1)] with j hj
      exact sub_nonneg.mpr (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩)
    · simpa only [sub_div, sub_zero] using hself.sub hrel
  have houter : Tendsto (fun j => vol (R j + t j) / vol (R j)) atTop (𝓝 1) := by
    refine tendsto_vol_ratio hR ?_ ?_
    · filter_upwards [hr, ht'] with j hj hj'
      exact (add_pos hj hj').le
    · simpa only [add_div, add_zero] using hself.add hrel
  have hl : Tendsto (fun j => rho - A / t j) atTop (𝓝 rho) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := rho)).sub
      ((tendsto_const_nhds (x := A)).div_atTop ht)
  have hu : Tendsto (fun j => 1 - B / t j) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := B)).div_atTop ht)
  have hlo := hinner.mul hl
  have hup := (houter.mul_const rho).div hu one_ne_zero
  rw [one_mul] at hlo
  rw [one_mul, div_one] at hup
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup
  · filter_upwards [hr, ht'] with j hj hj'
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (h (a j) (R j) (t j) hj').1 (Packing.vol_pos hj).le
  · filter_upwards [hr, ht', hu.eventually (lt_mem_nhds one_pos)] with j hj hj' hpos
    rw [Pi.div_apply, le_div_iff₀ hpos, div_mul_eq_mul_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (h (a j) (R j) (t j) hj').2 (Packing.vol_pos hj).le

/-- Density in the unit gap setting, with the convolution consequence of
the gap given explicitly. The kernel may depend on the measure. -/
theorem density_of_gap : ∀ μ : Measure X, Counting μ → Gap μ →
    (∃ f : SchwartzMap X ℂ, (∫ z, ‖f z‖) = 1 ∧
      ∀ x, (∫ y, ‖f (x - y)‖ ∂μ) = rho) →
    ∀ (a : ℕ → X) (R : ℕ → ℝ), Tendsto R atTop atTop → Density μ a R := by
  rintro μ hμ _ ⟨f, hm, hc⟩
  exact hμ.1.density_of_convolution f hm hc

/-- Apply the gap identity to the transform of a normalized autocorrelation. -/
theorem uniformDensity_of_integral_fourier_norm
    (h : ∀ {μ : Measure X}, Gap μ → ∀ (b : PhaseBump) (x : X),
      (∫ y, ‖𝓕 b.test (x - y)‖ ∂μ) = rho) : UniformDensity := by
  intro μ hμ hg
  let b := PhaseBump.ofAutocorrelation
  exact density_of_gap μ hμ hg ⟨𝓕 b.test, b.integral_norm_fourier, h hg b⟩

end
end Cell
