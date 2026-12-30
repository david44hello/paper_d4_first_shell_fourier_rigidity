-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Levels
public import ShellRigidity.WeightMass
public import ShellRigidity.InteriorBump

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

set_option maxHeartbeats 600000 in
theorem interior_kernel (hd : WaveDensity) : InteriorKernel := by
  obtain ⟨ψ, hp, hunit⟩ := reproduction_bump
  let k : E4 → ℝ := fun y => (ψ y).re
  have hk : smoothKernel k := by
    refine ⟨Complex.reCLM.contDiff.comp ψ.smooth', ?_⟩
    exact hp.1.comp_left (g := Complex.re) (by rfl)
  have hreal (y : E4) : (k y : ℂ) = ψ y := by
    apply Complex.ext
    · rfl
    · exact (hp.2 y).2.symm
  have hfourier (u : E4) (hu : ‖u‖ = 1) :
      (∫ y : E4, ψ y * phase u (-y) ∂volume) = 1 := by
    have hF : (𝓕 ψ) u =
        ∫ y : E4, Real.fourierChar (-(inner ℝ y u)) • ψ y ∂volume :=
      congrFun (SchwartzMap.fourier_coe ψ) u
    refine Eq.trans ?_ (hF.symm.trans (hunit u hu))
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have hc : (Real.fourierChar (-(inner ℝ y u)) : ℂ) = phase u (-y) := by
      unfold phase
      rw [inner_neg_right, real_inner_comm u y, Real.fourierChar_apply]
    change ψ y * phase u (-y) = Real.fourierChar (-(inner ℝ y u)) • ψ y
    rw [Circle.smul_def, smul_eq_mul, hc, mul_comm]
  have hint (u : E4) :
      Integrable (fun y : E4 => ψ y * phase u (-y)) volume := by
    have hc : Continuous (fun y : E4 => phase u (-y)) := by
      unfold phase
      fun_prop
    exact (ψ.continuous.mul hc).integrable_of_hasCompactSupport hp.1.mul_right
  refine ⟨k, hk, ?_⟩
  intro f hm ht x
  obtain ⟨w, C, ha⟩ := hd f hm ht
  have hphase (u y : E4) :
      phase u (x - y) = phase u x * phase u (-y) := by
    unfold phase
    rw [sub_eq_add_neg, inner_add_right, mul_add, Complex.ofReal_add,
      add_mul, Complex.exp_add]
  -- Each unit-frequency summand is fixed by convolution.
  have hfinite (v : Waves) :
      Integrable (fun y : E4 => ψ y * v.value (x - y)) volume ∧
      (∫ y : E4, ψ y * v.value (x - y) ∂volume) = v.value x := by
    let T (i : Fin v.n) (y : E4) : ℂ :=
      v.amplitude x i * (ψ y * phase (v.u i) (-y))
    have hexpand (y : E4) :
        ψ y * v.value (x - y) = ∑ i, T i y := by
      unfold Waves.value
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [T, Waves.amplitude]
      rw [hphase]
      ring
    have hsum (s : Finset (Fin v.n)) :
        Integrable (fun y : E4 => ∑ i ∈ s, T i y) volume ∧
        (∫ y : E4, (∑ i ∈ s, T i y) ∂volume) =
          ∑ i ∈ s, v.amplitude x i := by
      induction s using Finset.induction_on with
      | empty => simp [integrable_zero]
      | @insert i s hi ih =>
        have hiT : Integrable (T i) volume :=
          (hint (v.u i)).const_mul (v.amplitude x i)
        have hval : (∫ y : E4, T i y ∂volume) = v.amplitude x i := by
          dsimp only [T]
          rw [integral_const_mul, hfourier (v.u i) (v.unit i), mul_one]
        simp_rw [Finset.sum_insert hi]
        refine ⟨hiT.add ih.1, ?_⟩
        rw [integral_add hiT ih.1, hval, ih.2]
    simp_rw [hexpand]
    exact hsum Finset.univ
  -- Compact support makes the common polynomial growth bound integrable.
  let M : E4 → ℝ := fun y => ‖ψ y‖ * (C * (1 + ‖x - y‖) ^ 6)
  have hM : Integrable M volume := by
    have hc : Continuous (fun y : E4 => C * (1 + ‖x - y‖) ^ 6) := by
      fun_prop
    exact (ψ.continuous.norm.mul hc).integrable_of_hasCompactSupport
      hp.1.norm.mul_right
  have hlim :
      Tendsto (fun n => ∫ y : E4, ψ y * (w n).value (x - y) ∂volume)
        atTop (𝓝 (∫ y : E4, ψ y * (f (x - y) : ℂ) ∂volume)) := by
    refine tendsto_integral_of_dominated_convergence M ?_ hM ?_ ?_
    · intro n
      exact (hfinite (w n)).1.aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun y => ?_
      change ‖ψ y * (w n).value (x - y)‖ ≤
        ‖ψ y‖ * (C * (1 + ‖x - y‖) ^ 6)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (ha.2.1 n (x - y)) (norm_nonneg _)
    · refine Eventually.of_forall fun y => ?_
      exact (ha.2.2 (x - y)).const_mul (ψ y)
  have hlim' :
      Tendsto (fun n => (w n).value x) atTop
        (𝓝 (∫ y : E4, ψ y * (f (x - y) : ℂ) ∂volume)) :=
    hlim.congr' (Eventually.of_forall fun n => (hfinite (w n)).2)
  have hconv :
      (∫ y : E4, ψ y * (f (x - y) : ℂ) ∂volume) = (f x : ℂ) :=
    tendsto_nhds_unique hlim' (ha.2.2 x)
  have hchange :
      (∫ y : E4, k y * f (x - y) ∂volume) = regularize k f x := by
    simpa only [regularize, sub_sub_cancel] using
      (MeasureTheory.integral_sub_left_eq_self
        (fun z : E4 => k (x - z) * f z) volume x)
  apply Complex.ofReal_injective
  rw [← hchange, ← integral_complex_ofReal]
  simp_rw [Complex.ofReal_mul, hreal]
  exact hconv

end ShellRigidity

end

end
