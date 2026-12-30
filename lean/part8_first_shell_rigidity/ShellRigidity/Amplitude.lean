-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section
noncomputable section
namespace ShellRigidity
open scoped Classical RealInnerProductSpace BigOperators
open Finset

theorem recover_amplitudes {ι : Type} [Fintype ι] (c z : ι → ℂ)
    (hz : ∑ i, ‖z i‖ ^ 2 ≤ 24)
    (hav : ∑ i, (c i * star (z i)).re = 24) :
    24 ≤ ∑ i, ‖c i‖ ^ 2 ∧ ((∑ i, ‖c i‖ ^ 2) ≤ 24 → c = z) := by
  have hpoint : ∀ i, ‖c i - z i‖ ^ 2 = ‖c i‖ ^ 2 + ‖z i‖ ^ 2 - 2 * (c i * star (z i)).re := by
    intro i
    simp only [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  have hsum : ∑ i, ‖c i - z i‖ ^ 2 = (∑ i, ‖c i‖ ^ 2) + (∑ i, ‖z i‖ ^ 2) - 48 := by
    calc
      ∑ i, ‖c i - z i‖ ^ 2
          = ∑ i, (‖c i‖ ^ 2 + ‖z i‖ ^ 2 - 2 * (c i * star (z i)).re) := by
            refine Finset.sum_congr rfl ?_
            intro i _
            exact hpoint i
      _ = (∑ i, (‖c i‖ ^ 2 + ‖z i‖ ^ 2)) - (∑ i, (2 * (c i * star (z i)).re)) := by
            rw [Finset.sum_sub_distrib]
      _ = (∑ i, ‖c i‖ ^ 2) + (∑ i, ‖z i‖ ^ 2) - 2 * (∑ i, (c i * star (z i)).re) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (∑ i, ‖c i‖ ^ 2) + (∑ i, ‖z i‖ ^ 2) - 48 := by
            rw [hav]
            ring
  have hnonneg : 0 ≤ ∑ i, ‖c i - z i‖ ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg ‖c i - z i‖)
  refine ⟨by linarith, fun hc => ?_⟩
  have hzero : ∑ i, ‖c i - z i‖ ^ 2 = 0 := by linarith
  have hzero' : ∀ i ∈ (Finset.univ : Finset ι), ‖c i - z i‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ Finset.univ) => sq_nonneg ‖c i - z i‖)).mp hzero
  funext i
  have hi : ‖c i - z i‖ ^ 2 = 0 := hzero' i (Finset.mem_univ i)
  have hnorm : ‖c i - z i‖ = 0 := sq_eq_zero_iff.mp hi
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

end ShellRigidity
