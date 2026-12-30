-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.BigProbe
public import ShellRigidity.Fields
public import ShellRigidity.ProjectionInt
public import ShellRigidity.PairLimit
public import ShellRigidity.SiteMeanLimit
public import ShellRigidity.ProbePairing

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell MeasureTheory Filter FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

/-! # Moment and site mean of a spectral selection -/

theorem projection_values : ProjectionValues := by
  intro P η S J hp hη hs hj
  haveI : IsFiniteMeasureOnCompacts η := local_finiteness P η hp hη
  refine ⟨projection_moment hp hη hs hj, ?_⟩
  have hi := projection_moment_int hp hη hj
  obtain ⟨hj, g, K, hk, hg, hηi, hηt, hfi, hft⟩ := hj
  obtain ⟨B, hb, hK, h1⟩ := big_probe hk
  have hprobe (n : ℕ) : probe (g n) :=
    ⟨HasCompactSupport.of_support_subset_isCompact hk
      ((subset_tsupport (g n)).trans (hg n).1), (hg n).2⟩
  rw [projected_site_pair hp hj hi hb (big_reproduce wave_density hb h1)]
  exact tendsto_nhds_unique
    (pair_limit hp hη hj hi hb g hprobe (fun n ξ h => hK ξ ((hg n).1 h)) hfi hft)
    (spectral_integral_limit hs hk g (fun n => (hg n).1) hηi hηt)

/-- For a projection of the doubled measure, the centered expectation is
unchanged by the choice of extension, including at zero selected mass. -/
theorem projection_centered_independent {P : Measure CountingMeasure} {η : Measure E4}
    {S : Set E4} {J : Measure Sample} {h : ℝ → ℝ} {B C : 𝓢(E4, ℂ)}
    (hp : StationaryUnitGapLaw P) (hη : IsDiffraction P η) (hj : projection P η S J)
    (ha : admissible h) (hb : multiplier h B) (hc : multiplier h C) :
    centered B J = centered C J := by
  have hi := projection_moment_int hp hη hj
  have hcalc (g : 𝓢(E4, ℂ)) : centered g J = correlation g J - 24 * moment J := by
    have hi' := (transport g (fun x => x ^ 2) hp hj.1 (by fun_prop) hi).2.1
    unfold centered correlation moment
    simp_rw [sub_mul]
    rw [integral_sub hi' (hi.const_mul 24), integral_const_mul]
  rw [hcalc B, hcalc C, correlation_independent h B C P J ha hb hc hp hj.1 hi]

end ShellRigidity
