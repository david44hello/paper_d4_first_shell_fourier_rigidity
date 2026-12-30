-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.SchwartzCount
public import ShellRigidity.PairAverage
public import ShellRigidity.ProfileProduct

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell MeasureTheory Filter FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

theorem profile_bound (g : 𝓢(E4, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : CountingMeasure, X.TranslationBounded → X.UnitGap →
      Summable (fun p : E4 => (X.mult p : ℝ) * |profile g p|) ∧
      aggregate (fun p => |profile g p|) X ≤ C := by
  obtain ⟨C, hC, h⟩ := schwartz_mass (𝓕 g)
  refine ⟨2*C, by positivity, ?_⟩
  intro X ht hx
  obtain ⟨hs, hb⟩ := h X ht hx
  have hdom (p : E4) : (X.mult p : ℝ) * |profile g p| ≤
      2 * ((X.mult p : ℝ) * ‖(𝓕 g) p‖) := by
    rw [profile, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Complex.abs_re_le_norm _) (Nat.cast_nonneg _)) (by norm_num)
  have hm := hs.mul_left 2
  have hsum := Summable.of_nonneg_of_le (fun _ => by positivity) hdom hm
  refine ⟨hsum, (hsum.tsum_le_tsum hdom hm).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hb (by norm_num)

/-- Second moment in (1) for real even smooth probes of compact support. -/
theorem spectral_isometry : SpectralIsometry := by
  intro P η g hp hη hg
  obtain ⟨C, _, hb⟩ := profile_bound g
  have hc : Continuous (profile g) :=
    continuous_const.mul (Complex.continuous_re.comp (𝓕 g).continuous)
  obtain ⟨hi,he⟩ := pair_average hp hc
    ⟨C, hp.2.1.mono (fun X h => hb X h.1 h.2)⟩
  simp_rw [filtered_profile hg]
  refine ⟨hi, he.trans ?_⟩
  obtain ⟨f,hf,hpair⟩ := profile_product hg
  simp_rw [hpair]
  have ha := (hη f).2.1
  have h := congrArg Complex.re (hη f).2.2
  have hpull : (∫ x, ((𝓕 f) x).re ∂autocorr P) =
      (∫ x, (𝓕 f) x ∂autocorr P).re := Complex.reCLM.integral_comp_comm ha
  have hpull' : (∫ ξ, (f ξ).re ∂η) = (∫ ξ, f ξ ∂η).re :=
    Complex.reCLM.integral_comp_comm (hη f).1
  rw [integral_const_mul, hpull]
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at h
  rw [← h, ← hpull']
  simp only [hf, Complex.ofReal_re]

end ShellRigidity
