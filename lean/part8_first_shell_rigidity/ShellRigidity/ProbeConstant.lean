-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Filters
public import ShellRigidity.ProfileBasic

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FirstShell.UnitGapBasics FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem gap_filter {g : 𝓢(E4, ℂ)} (hg : probe g)
    (hs : tsupport g ⊆ Metric.ball (0 : E4) 1)
    {X : CountingMeasure} (hx : X.UnitGap) :
    filtered g X 0 = (g 0).re := by
  have hsum := (hx g hg.1 hs).mul_left (2 : ℂ)
  rw [show (2 : ℂ) * (1 / 2 * g 0) = g 0 by ring] at hsum
  unfold filtered
  refine Eq.trans (tsum_congr ?_) (Complex.reCLM.hasSum hsum).tsum_eq
  intro p
  change 2 * (X.mult p : ℝ) * ((𝓕⁻ g) (0 - p)).re =
    ((2 : ℂ) * ((X.mult p : ℂ) * (𝓕 g) p)).re
  rw [zero_sub, (probe_fourier hg (-p)).1, (probe_fourier hg p).2.1]
  simp [Complex.mul_re, mul_assoc]

theorem gap_probe :
    ∃ g : 𝓢(E4, ℂ), probe g ∧ tsupport g ⊆ Metric.ball (0 : E4) 1 ∧ g 0 = 1 := by
  let b : ContDiffBump (0 : E4) :=
    ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hc := b.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  let g : 𝓢(E4, ℂ) :=
    hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff)
  refine ⟨g, ⟨hc, ?_⟩, ?_, ?_⟩
  · intro ξ
    exact ⟨congrArg Complex.ofReal (bump_even b ξ), Complex.ofReal_im (b ξ)⟩
  · refine (tsupport_comp_subset Complex.ofReal_zero b).trans ?_
    rw [b.tsupport_eq]
    exact Metric.closedBall_subset_ball (show b.rOut < 1 by norm_num [b])
  · change (b 0 : ℂ) = 1
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le),
      Complex.ofReal_one]

theorem multiplier_probe {h : ℝ → ℝ} {B : 𝓢(E4, ℂ)}
    (hb : multiplier h B) : probe B := by
  exact ⟨hb.1, fun ξ => ⟨hb.2.2.1 (-ξ) ξ (norm_neg ξ), hb.2.1 ξ⟩⟩

end ShellRigidity
