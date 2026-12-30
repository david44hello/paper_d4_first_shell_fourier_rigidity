-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.CheckerTests
public import ShellRigidity.SiteCauchy
public import ShellRigidity.NoHoles
public import ShellRigidity.DualRoot
public import FirstShell.Proofs.UnitGapBasics

@[expose] public section
noncomputable section

namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap
open scoped InnerProductSpace
open FirstShell.CampbellDiffraction FourierTransform
open FirstShell.UnitGapBasics

set_option autoImplicit false

theorem checker_of_sites
    (hg : ∀ (O : E4 ≃ₗᵢ[ℝ] E4) (t : E4),
      (CountingMeasure.translate t (CountingMeasure.pushIso O CountingMeasure.d4)).UnitGap)
    {X : CountingMeasure} (htb : X.TranslationBounded) (hx : X.UnitGap)
    (V : Finset E4) (hcard : V.card = 24) (O : E4 ≃ₗᵢ[ℝ] E4)
    (hV : (V : Set E4) = (fun r => O ((1 / Real.sqrt 2 : ℝ) • r)) '' D4Roots)
    (c : E4 → ℂ) (he : ∑ v ∈ V, ‖c v‖ ^ 2 ≤ 24)
    (hsite : ∀ p, X.mult p ≠ 0 →
      ∑ v ∈ V, c v * Complex.exp ((2 * Real.pi * ⟪v, p⟫_ℝ : ℝ) * Complex.I) = 24) :
    X.IsRigidD4 := by
  obtain ⟨p, hp⟩ : ∃ p : E4, X.mult p ≠ 0 := by
    by_contra! hz
    have hs := (unitGap_stdKernel_hasSum hx le_rfl (0 : E4)).tsum_eq
    simp only [hz, Nat.cast_zero, zero_mul, tsum_zero] at hs
    norm_num at hs
  have hp' := site_cauchy V hcard c he p (hsite p hp)
  obtain ⟨R, hR⟩ := dual_of_roots
  let U : E4 ≃ₗᵢ[ℝ] E4 := R.symm.trans O
  refine ⟨U, p, no_holes hx (hg U p) ?_⟩
  intro q
  by_cases hq : X.mult q = 0
  · rw [hq]
    exact Nat.zero_le _
  have hq' := site_cauchy V hcard c he q (hsite q hq)
  have hD : U.symm (q - p) ∈ D4 := by
    refine hR (O.symm (q - p)) ?_
    intro r hr
    let u : E4 := (1 / Real.sqrt 2 : ℝ) • r
    have hv : O u ∈ V := by
      change O u ∈ (V : Set E4)
      rw [hV]
      exact ⟨r, hr, rfl⟩
    obtain ⟨k, hk⟩ := site_differences (hq' (O u) hv) (hp' (O u) hv)
    refine ⟨k, ?_⟩
    rw [← O.inner_map_map, O.apply_symm_apply]
    exact hk
  change X.mult q ≤ (if U.symm (q - p) ∈ D4 then 1 else 0)
  rw [if_pos hD]
  exact unitGap_simple htb hx q

end ShellRigidity
