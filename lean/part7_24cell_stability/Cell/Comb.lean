-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Poisson

@[expose] public section
noncomputable section
namespace Cell
open MeasureTheory Metric Filter Set FourierTransform
open scoped ENNReal Topology RealInnerProductSpace Classical

open D4GaussianOptimality

theorem L_eq_D4 : L = D4 := by
  ext x
  constructor
  · rintro ⟨hx, n, hn⟩
    choose z hz using hx
    refine ⟨z, hz, n, ?_⟩
    have h' : ((∑ i, z i : ℤ) : ℝ) = (n : ℝ) + n := by
      rw [Int.cast_sum]
      simp_rw [hz] at hn
      linarith
    exact_mod_cast h'
  · rintro ⟨z, hz, n, hn⟩
    refine ⟨fun i => ⟨z i, hz i⟩, n, ?_⟩
    simp_rw [hz]
    rw [← Int.cast_sum, hn, Int.cast_add, two_mul]

theorem comb_map (S : Set X) : comb S = Measure.count.map (Subtype.val : S → X) := by
  ext t ht
  rw [comb, Measure.restrict_apply ht, Measure.map_apply measurable_subtypeVal ht,
    ← Measure.count_injective_image (Subtype.val_injective : Function.Injective
      (Subtype.val : S → X)) ((Subtype.val : S → X) ⁻¹' t)]
  congr 1
  ext x
  simp [and_comm]

theorem comb_diracs (S : Set X) :
    comb S = Measure.sum fun p : S => (1 : ℝ≥0∞) • Measure.dirac (p : X) := by
  rw [comb_map, Measure.count, Measure.map_sum measurable_subtypeVal.aemeasurable]
  simp [Measure.map_dirac' measurable_subtypeVal]

theorem comb_integral (S : Set X) [Countable S] (f : X → ℂ) :
    (∫ z, f z ∂comb S) = ∑' p : S, f p := by
  rw [comb_diracs, integral_sum_dirac (fun _ => ENNReal.one_ne_top)]
  simp

theorem comb_origin {S : Set X} (hS : (0 : X) ∈ S) : Measure.dirac 0 ≤ comb S := by
  apply Measure.le_intro
  intro s hs _
  rw [comb, Measure.restrict_apply hs, Measure.dirac_apply' _ hs]
  rw [Set.indicator]
  split_ifs with h
  · change 1 ≤ _
    rw [← Measure.count_singleton (0 : X)]
    exact measure_mono (singleton_subset_iff.mpr ⟨h, hS⟩)
  · exact bot_le

theorem comb_TB {S : Set X} (hc : IsClosed S) (hd : IsDiscrete S)
    (hsub : ∀ {x y : X}, x ∈ S → y ∈ S → x - y ∈ S) :
    TB (comb S) := by
  let F := closedBall (0 : X) 2 ∩ S
  have hF : F.Finite :=
    ((isCompact_closedBall (0 : X) 2).inter_right hc).finite (hd.mono inter_subset_right)
  refine ⟨Measure.count F, ?_, fun a => ?_⟩
  · rw [Measure.count_apply_finite _ hF]
    simp
  rw [comb, Measure.restrict_apply measurableSet_closedBall]
  by_cases hne : (closedBall a 1 ∩ S).Nonempty
  · obtain ⟨p, hp, hpS⟩ := hne
    rw [← Measure.count_injective_image (f := fun x : X => x - p)
      (fun x y h => sub_left_inj.mp h) (closedBall a 1 ∩ S)]
    apply measure_mono
    rintro _ ⟨x, ⟨hx, hxS⟩, rfl⟩
    refine ⟨?_, hsub hxS hpS⟩
    rw [mem_closedBall, dist_zero_right, ← dist_eq_norm]
    rw [mem_closedBall] at hx hp
    linarith [dist_triangle_right x p a]
  · rw [not_nonempty_iff_eq_empty.mp hne, measure_empty]
    exact bot_le

private def reciprocal (v : D4) : X :=
  -((1 / Real.sqrt 2 : ℝ) • Q0Mat.toEuclideanLin (v : X))

private theorem reciprocal_injective : Function.Injective reciprocal := by
  intro x y h
  unfold reciprocal at h
  have hxy := congrArg (fun z : X => Real.sqrt 2 • z) (neg_injective h)
  have hn : Real.sqrt 2 ≠ 0 := by positivity
  simp only [smul_smul, mul_one_div_cancel hn, one_smul] at hxy
  have hh := Q0Mat_norm_sq_q ((x : X) - y)
  rw [map_sub, hxy, sub_self, norm_zero, zero_pow (by decide)] at hh
  exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hh.symm)))

private theorem reciprocal_range : range reciprocal = dual := by
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    obtain ⟨s, rfl⟩ := d4EquivSumQ.surjective v
    rcases s with a | a
    · rw [reciprocal, dual_d4EquivSumQ_inl]
      exact Or.inl fun i => ⟨-a i, by simp [intVec]⟩
    · rw [reciprocal, dual_d4EquivSumQ_inr]
      exact Or.inr fun i => ⟨-a i - 1, by simp [halfVecQ]; ring⟩
  · rintro (hx | hx)
    · choose a ha using hx
      refine ⟨d4EquivSumQ (.inl (-a)), ?_⟩
      rw [reciprocal, dual_d4EquivSumQ_inl]
      ext i
      simp [intVec, ha]
    · choose a ha using hx
      refine ⟨d4EquivSumQ (.inr (fun i => -a i - 1)), ?_⟩
      rw [reciprocal, dual_d4EquivSumQ_inr]
      ext i
      simp [halfVecQ, ha]
      ring

/-- The exact Fourier identity, with the covolume factor and the negative exponent. -/
theorem comb_fourier : FourierPair (comb L) (comb dual) := by
  rw [L_eq_D4, ← reciprocal_range]
  let : Countable D4 := countable_D4
  let : Countable (range reciprocal) := (Set.countable_range reciprocal).to_subtype
  intro f
  rw [comb_integral, comb_integral, poisson_D4_schwartz (𝓕 f),
    ← (Equiv.ofInjective reciprocal reciprocal_injective).tsum_eq]
  have hff (x : X) : 𝓕 (𝓕 f) x = f (-x) := by
    have hi : 𝓕⁻ (𝓕 f) = f := FourierTransform.fourierInv_fourier_eq f
    have he := congrArg (fun g : SchwartzMap X ℂ => g (-x))
      hi
    change 𝓕 (𝓕 f) (- -x) = _ at he
    rwa [neg_neg] at he
  simp_rw [hff]
  rw [rho, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  rfl

end Cell
