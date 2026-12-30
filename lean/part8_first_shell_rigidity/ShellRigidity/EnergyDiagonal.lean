-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Energy
public import ShellRigidity.StdFourier

@[expose] public section
noncomputable section

namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.UnitGapBasics FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap
open scoped InnerProductSpace ComplexConjugate

set_option autoImplicit false

theorem energy_diagonal {V : Finset E4} {c : E4 → ℂ} {f : Field}
    (hb : band V c f)
    (hsep : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → 1/2 ≤ ‖u-v‖) (y : E4) :
    Integrable (fun x => stdKernel x * f (x+y) ^ 2) volume ∧
      (∫ x, stdKernel x * f (x+y) ^ 2 ∂volume) = ∑ v ∈ V, ‖c v‖ ^ 2 := by
  have hnorm (v x : E4) : ‖phase v x‖ = 1 := by
    unfold phase
    rw [Complex.norm_exp_ofReal_mul_I]
  have hzero (x : E4) : phase 0 x = 1 := by
    simp [phase]
  have hadd (v x : E4) : phase v (x+y) = phase v x * phase v y := by
    unfold phase
    rw [inner_add_right, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
  have hsub (u v x : E4) :
      phase u x * conj (phase v x) = phase (u-v) x := by
    have h : phase (u-v) x * phase v x = phase u x := by
      unfold phase
      rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, ← mul_add,
        inner_sub_left, sub_add_cancel]
    rw [← h, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      hnorm, one_pow, Complex.ofReal_one, mul_one]
  let K (u v x : E4) : ℂ :=
    (c u * conj (c v) * phase (u-v) y) *
      ((stdKernel x : ℂ) * phase (u-v) x)
  have hexpand (x : E4) :
      ((stdKernel x * f (x+y) ^ 2 : ℝ) : ℂ) =
        ∑ u ∈ V, ∑ v ∈ V, K u v x := by
    have hr (a : ℝ) : ((a ^ 2 : ℝ) : ℂ) = (a : ℂ) * conj (a : ℂ) := by
      rw [Complex.conj_ofReal, sq, Complex.ofReal_mul]
    rw [Complex.ofReal_mul, hr, hb.2.2, map_sum, Finset.sum_mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only [K]
    rw [map_mul, hadd u x, hadd v x, map_mul, ← hsub u v x, ← hsub u v y]
    ring
  have hint (w : E4) :
      Integrable (fun x : E4 => (stdKernel x : ℂ) * phase w x) volume := by
    have hk : Continuous (fun x : E4 => (stdKernel x : ℂ)) :=
      Complex.ofRealCLM.continuous.comp stdKernel_continuous
    have hc : Continuous (fun x : E4 => phase w x) := by
      unfold phase
      fun_prop
    refine stdKernel_integrable.norm.mono' (hk.mul hc).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    simp only [norm_mul, hnorm, mul_one, Complex.norm_real, le_refl]
  have hsum (s : Finset E4) (g : E4 → E4 → ℂ) (a : E4 → ℂ)
      (hg : ∀ u ∈ s, Integrable (g u) volume ∧
        (∫ x, g u x ∂volume) = a u) :
      Integrable (fun x => ∑ u ∈ s, g u x) volume ∧
        (∫ x, (∑ u ∈ s, g u x) ∂volume) = ∑ u ∈ s, a u := by
    induction s using Finset.induction_on with
    | empty => simp [integrable_zero]
    | @insert u s hu ih =>
      have h₁ := hg u (Finset.mem_insert_self u s)
      have h₂ := ih (fun v hv => hg v (Finset.mem_insert_of_mem hv))
      simp_rw [Finset.sum_insert hu]
      refine ⟨h₁.1.add h₂.1, ?_⟩
      rw [integral_add h₁.1 h₂.1, h₁.2, h₂.2]
  have hrow (u : E4) (hu : u ∈ V) :
      Integrable (fun x => ∑ v ∈ V, K u v x) volume ∧
        (∫ x, (∑ v ∈ V, K u v x) ∂volume) = ((‖c u‖ ^ 2 : ℝ) : ℂ) := by
    have hpair (v : E4) (hv : v ∈ V) :
        Integrable (K u v) volume ∧
          (∫ x, K u v x ∂volume) =
            if v = u then ((‖c u‖ ^ 2 : ℝ) : ℂ) else 0 := by
      refine ⟨(hint (u-v)).const_mul (c u * conj (c v) * phase (u-v) y), ?_⟩
      dsimp only [K]
      rw [integral_const_mul]
      by_cases he : v = u
      · rw [if_pos he]
        subst v
        simp only [sub_self, hzero, mul_one, std_mass, Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
      · rw [if_neg he, std_phase (hsep u hu v hv (Ne.symm he)), mul_zero]
    have h := hsum V (K u)
      (fun v => if v = u then ((‖c u‖ ^ 2 : ℝ) : ℂ) else 0) hpair
    simpa [hu] using h
  have htotal := hsum V (fun u x => ∑ v ∈ V, K u v x)
    (fun u => ((‖c u‖ ^ 2 : ℝ) : ℂ)) hrow
  simp_rw [← hexpand] at htotal
  constructor
  · exact htotal.1.re
  · apply Complex.ofReal_injective
    rw [← integral_complex_ofReal, Complex.ofReal_sum]
    exact htotal.2

end ShellRigidity

end

end
