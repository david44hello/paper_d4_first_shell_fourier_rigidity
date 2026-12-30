-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Levels
public import ShellRigidity.WeightMass
public import ShellRigidity.RegContinuity
public import ShellRigidity.RegHelm

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem level_closed (hi : InteriorKernel) (m : ℕ) : IsClosed (level m) := by
  obtain ⟨k, hk, hrep⟩ := hi
  have hmass : IsClosed {f : Field | weightedMass f ≤ (m : ℝ≥0∞)} := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro f hf
    have hlt : (m : ℝ≥0∞) < weightedMass f := lt_of_not_ge hf
    filter_upwards [weightedMass_lsc f (m : ℝ≥0∞) hlt] with g hg
    exact hg.not_ge
  have hreg (l : E4 → ℝ) (hl : smoothKernel l) (x : E4) :
      Continuous (fun f : Field => regularize l f x) := by
    have hp : Continuous (fun f : Field => (f, x)) :=
      continuous_id.prodMk continuous_const
    exact (continuous_reg hl.1.continuous hl.2).comp hp
  have hev (x : E4) : Continuous (fun f : Field => f x) := by
    fun_prop
  have hrepro : IsClosed {f : Field | reproduces k f} := by
    simp only [reproduces, Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_eq (hreg k hk x) (hev x)
  have hhelm : IsClosed {f : Field | ∀ x : E4, regularize (helm k) f x = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x =>
      isClosed_eq (hreg (helm k) (helm_smooth hk) x) continuous_const
  have heq : level m =
      {f : Field | weightedMass f ≤ (m : ℝ≥0∞)} ∩
        ({f : Field | reproduces k f} ∩
          {f : Field | ∀ x : E4, regularize (helm k) f x = 0}) := by
    ext f
    simp only [level, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hf, hm⟩
      have ht : temperate f :=
        (weightedMass_finite f).mp (lt_of_le_of_lt hm (by simp))
      have hr : reproduces k f := hrep f hf ht
      exact ⟨hm, hr, (mono_of_regularize hk hr).mp hf⟩
    · rintro ⟨hm, hr, hz⟩
      exact ⟨(mono_of_regularize hk hr).mpr hz, hm⟩
  rw [heq]
  exact hmass.inter (hrepro.inter hhelm)

end ShellRigidity
