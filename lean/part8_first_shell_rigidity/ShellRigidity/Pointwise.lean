-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.WaveOdd
public import ShellRigidity.WavePower
public import ShellRigidity.WaveQuad
public import ShellRigidity.WaveLimit
public import ShellRigidity.WaveExpansion
public import ShellRigidity.ChebEvaluation

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell MeasureTheory Filter FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

/-! # Reflection by testing each odd Chebyshev degree separately -/

private theorem value_tends {f : Field} {w : ℕ → Waves} {C : ℝ}
    (ha : waveApprox f w C) (p : E4) :
    Tendsto (fun n => ‖(w n).value p‖^2) atTop (𝓝 (f p ^ 2)) := by
  simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using (ha.2.2 p).norm.pow 2

theorem point_rule (hdens : WaveDensity) {h : ℝ → ℝ} {B : 𝓢(E4, ℂ)}
    (ha : admissible h) (hb : multiplier h B) : PointRule B := by
  intro f hm ht p
  obtain ⟨w,C,hw⟩ := hdens f hm ht
  obtain ⟨a,hs,he⟩ := ha.2.2
  have hform (j : ℕ) (hj : 0 < j) (n : ℕ) :
      ‖(w n).value p‖ ^ 2 + a j * waveForm (cheb j) (w n).u ((w n).amplitude p)
          ≤ quadratic B (w n).value p := by
    rw [wave_quad hb]
    exact wave_expansion hs he _ _ (w n).unit j hj
  have hq := wave_limit hw B p
  have hv := value_tends hw p
  constructor
  · refine le_of_tendsto_of_tendsto hv hq (Eventually.of_forall fun n => ?_)
    exact (le_add_of_nonneg_right (mul_nonneg (hs.2.1 1)
      (cheb_positive 1 _ _ (w n).unit))).trans (hform 1 one_pos n)
  intro heq x
  by_cases hx : x = 0
  · simp [hx]
  let d := ‖x‖⁻¹ • x
  have hn := norm_ne_zero_iff.mpr hx
  have hd : ‖d‖ = 1 := norm_smul_inv_norm hx
  have hz (j : ℕ) (hj : Odd j) :
      Tendsto (fun n => (w n).zonal d j p) atTop (𝓝 0) := by
    have hpos := hs.2.2.2.2 j hj
    have hjp : 0 < j := Nat.pos_of_ne_zero (by intro he'; simp [he'] at hj)
    have hdiff := hq.sub hv
    rw [heq, sub_self] at hdiff
    have hlim := (hdiff.div_const (a j)).const_mul ((j:ℝ)+1)
    rw [zero_div, mul_zero] at hlim
    have hsquare : Tendsto (fun n => ‖(w n).zonal d j p‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => sq_nonneg _) (fun n => ?_) hlim
      refine (cheb_evaluation j _ ((w n).amplitude p) (w n).unit d hd).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (le_div_iff₀ hpos).mpr
      rw [mul_comm]
      exact le_sub_iff_add_le'.mpr (hform j hjp n)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsquare.sqrt
  have hh := wave_odd_limit hw d p hz (wave_power_bound hw d p) ‖x‖
  rwa [show ‖x‖ • d = x by exact smul_inv_smul₀ hn _] at hh

theorem local_extension (hd : WaveDensity) {h : ℝ → ℝ} {B D : 𝓢(E4, ℂ)}
    (hb : multiplier h B) (hc : multiplier h D) {f : Field} (hm : mono f)
    (ht : temperate f) (p : E4) :
    quadratic B (fun x => f x) p = quadratic D (fun x => f x) p := by
  obtain ⟨w,C,hw⟩ := hd f hm ht
  apply tendsto_nhds_unique (wave_limit hw B p)
  apply (wave_limit hw D p).congr'
  exact Eventually.of_forall fun n => (wave_quad hc (w n) p).trans (wave_quad hb (w n) p).symm

end ShellRigidity
