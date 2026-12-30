-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Levels
public import ShellRigidity.WeightMass
public import ShellRigidity.TransportProof
public import ShellRigidity.SiteLift
public import ShellRigidity.Pointwise
public import ShellRigidity.SpatialAverage
public import ShellRigidity.ScaleField

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem extension_independent (hd : WaveDensity) : ExtensionIndependent := by
  intro h B C P J _ha hb hc hp hj hi
  have hr : Continuous (fun x : ℝ => x ^ 2) := by fun_prop
  have hfields : ∀ᵐ ω ∂J, mono ω.2 ∧ temperate ω.2 :=
    hj.2.2.2.and (temperate_ae hj hi)
  have hs : ∀ᵐ a ∂cubeSites J, mono a.1.2 ∧ temperate a.1.2 := by
    unfold cubeSites
    exact ae_restrict_of_ae (lift_ae hfields)
  have heq : localSquare B =ᵐ[cubeSites J] localSquare C := by
    filter_upwards [hs] with a ha
    simpa only [localSquare, localSignal, quadratic, Complex.norm_real,
      Real.norm_eq_abs, sq_abs] using
        local_extension hd hb hc ha.1 ha.2 a.2
  calc
    correlation B J = ∫ a, localSquare B a ∂cubeSites J :=
      (transport B (fun x => x ^ 2) hp hj hr hi).2.2.symm
    _ = ∫ a, localSquare C a ∂cubeSites J := integral_congr_ae heq
    _ = correlation C J :=
      (transport C (fun x => x ^ 2) hp hj hr hi).2.2

theorem scaled_near (hd : WaveDensity) {h : ℝ → ℝ} (ha : admissible h)
    {B : 𝓢(E4, ℂ)} (hb : multiplier h B) {ε : ℝ} (he : 0 < ε)
    (hfail : ¬ FieldBound B ε) :
    ∃ J, normalized J ∧ correlation B J < 24 * (24 + ε) ∧
      24 - ε ≤ meanSite J := by
  clear hd ha hb
  unfold FieldBound at hfail
  push Not at hfail
  obtain ⟨P, J, hp, hn, hj, hm, hs, hc⟩ := hfail
  obtain ⟨a, ha₂, hsign⟩ :
      ∃ a : ℝ, a ^ 2 = 24 ∧ 0 ≤ a * meanSite J := by
    have hsq : (Real.sqrt 24) ^ 2 = 24 := Real.sq_sqrt (by norm_num)
    rcases le_total 0 (meanSite J) with hpos | hneg
    · exact ⟨Real.sqrt 24, hsq, mul_nonneg (Real.sqrt_nonneg _) hpos⟩
    · refine ⟨-Real.sqrt 24, ?_, ?_⟩
      · rw [neg_sq, hsq]
      · exact mul_nonneg_of_nonpos_of_nonpos
          (neg_nonpos.mpr (Real.sqrt_nonneg _)) hneg
  obtain ⟨K, hk, hmk, hsk, hck⟩ := scale_field hj a B
  refine ⟨K, ⟨P, hp, hn, hk, ?_⟩, ?_, ?_⟩
  · rw [hmk, ha₂, hm, mul_one]
  · rw [hck, ha₂]
    exact mul_lt_mul_of_pos_left hc (by norm_num)
  · rw [hsk]
    rcases le_total (24 - ε) 0 with hle | hge
    · exact hle.trans hsign
    apply (sq_le_sq₀ hge hsign).mp
    rw [mul_pow, ha₂, sq (24 - ε)]
    exact mul_le_mul (sub_le_self _ he.le) hs hge (by norm_num)

end ShellRigidity

end

end
