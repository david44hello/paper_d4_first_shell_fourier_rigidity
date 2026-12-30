-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.StepFourier
public import ShellRigidity.StepEstimate
public import ShellRigidity.StepCombine
public import ShellRigidity.DensityAssembly
public import ShellRigidity.WeakPDE
public import ShellRigidity.SphereEquation
public import ShellRigidity.InteriorRepro
public import ShellRigidity.RegCompact
public import ShellRigidity.EnergyIntersect
public import ShellRigidity.WindowClosed
public import ShellRigidity.EnergyExact
public import ShellRigidity.Extension
public import ShellRigidity.PointLoss
public import ShellRigidity.EntireKernel

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell MeasureTheory Filter FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

/-! # Uniform correlation excess for arbitrary stationary fields -/

theorem wave_density : WaveDensity := by
  intro f hm ht
  obtain ⟨χ,hχ⟩ := annular_exists
  have hb := combine_coordinates (fun i => coordinate_decay i (fourier_step i)) hχ
  exact wave_approx_of_bound hχ hb ht (sphere_of_weak (weak_of_mono hm ht))

theorem correlation_independent : ExtensionIndependent := extension_independent wave_density

/-- Select one realization at each tolerance. The expected weighted energy
controls a fixed compact set, while small site errors control a growing window. -/
private theorem field_gap (hk : DLMK_Kissing4) (hb : BaseCompact)
    {h : ℝ → ℝ} (ha : admissible h) {B : Test} (hB : multiplier h B) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ FieldBound B ε := by
  have hp := point_rule wave_density ha hB
  by_contra hbad
  have hnear : NearFailure B := by
    intro δ hδ
    let ε : ℝ := min (δ / 100) (1/2)
    have he : 0 < ε := by unfold ε; positivity
    have he' : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hf : ¬FieldBound B ε := fun hu => hbad ⟨ε, he, he', hu⟩
    obtain ⟨J,hn,hcorr,hl⟩ := scaled_near wave_density ha hB he hf
    obtain ⟨hi,hpos,heq⟩ := loss_integral hn hp
    refine ⟨J,hn,hi,hpos,?_⟩
    have hsmall : ε ≤ δ/100 := min_le_left _ _
    linarith
  have hi := interior_kernel wave_density
  obtain ⟨ω, hx, hm, ht, hl, he⟩ :=
    energy_intersect hb (level_compact hi) (good_closed hi) hnear
  have hs : flatSites ω.1 ω.2 := fun p h =>
    (loss_rule hp (ω,p) hm ht).2 (hl p h)
  exact flat_impossible hk hx hm hs he

theorem uniform_fields (hk : DLMK_Kissing4) (hb : BaseCompact) : UniformFields := by
  intro h ha
  obtain ⟨B,hB⟩ := extension_exists ha
  obtain ⟨ε,hε,hε',hf⟩ := field_gap hk hb ha hB
  refine ⟨ε,hε,hε',?_⟩
  intro D hD P J hp hn hj he hs
  have hi : Integrable (fun ω => ω.2 0 ^ 2) J := by
    by_contra hni
    exact one_ne_zero (he.symm.trans (integral_undef hni))
  rw [← correlation_independent h B D P J ha hB hD hp hj hi]
  exact hf P J hp hn hj he hs

end ShellRigidity
