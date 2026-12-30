-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import FirstShell.Defs
public import ShellRigidity.Torus

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap
open scoped InnerProductSpace

set_option autoImplicit false

variable {ι : Type} [Fintype ι]

theorem coeff_deriv (b : Module.Basis ι ℝ E4) (m : ι → ℤ) (g : E4 → ℝ)
    (e : E4) (t : ℝ) (hg : ContDiff ℝ 1 g) :
    HasDerivAt (fun s : ℝ => coeffAt b m g (s • e))
      (coeffAt b m (direct e g) (t • e)) t := by
  let μ : Measure (ι → ℝ) := volume.restrict (torusBox ι)
  let U (s : ℝ) (z : ι → ℝ) : ℂ :=
    mode m z * (g (b.equivFun.symm z + s • e) : ℂ)
  let V (s : ℝ) (z : ι → ℝ) : ℂ :=
    mode m z * (direct e g (b.equivFun.symm z + s • e) : ℂ)
  have hcircle : Continuous (fun r : ℝ => (r : UnitAddCircle)) :=
    QuotientAddGroup.continuous_mk
  have htorus : Continuous (torusMap (ι := ι)) :=
    continuous_pi fun i => hcircle.comp (continuous_apply i)
  have hmode : Continuous (mode m) :=
    (UnitAddTorus.mFourier (-m)).continuous.comp htorus
  have hB : Continuous b.equivFun.symm :=
    b.equivFun.symm.toLinearMap.continuous_of_finiteDimensional
  have hD : Continuous (direct e g) := by
    have hdf : ContDiff ℝ 0 (fderiv ℝ g) :=
      hg.fderiv_right (by simp)
    have he : ContDiff ℝ 0 (fun _ : E4 => e) := contDiff_const
    exact (hdf.clm_apply he).continuous
  have hU (s : ℝ) : Continuous (U s) := by
    have hl : Continuous (fun z : ι → ℝ => b.equivFun.symm z + s • e) :=
      hB.add continuous_const
    exact hmode.mul (Complex.continuous_ofReal.comp (hg.continuous.comp hl))
  have hV : Continuous (fun p : ℝ × (ι → ℝ) => V p.1 p.2) := by
    have hl : Continuous (fun p : ℝ × (ι → ℝ) =>
        b.equivFun.symm p.2 + p.1 • e) :=
      (hB.comp continuous_snd).add (continuous_fst.smul continuous_const)
    exact (hmode.comp continuous_snd).mul
      (Complex.continuous_ofReal.comp (hD.comp hl))
  have hVt : Continuous (V t) := by
    have hi : Continuous (fun z : ι → ℝ => (t, z)) := by fun_prop
    exact hV.comp hi
  have hderiv (z : ι → ℝ) (s : ℝ) :
      HasDerivAt (fun r : ℝ => U r z) (V s z) s := by
    have hline : HasDerivAt (fun r : ℝ => b.equivFun.symm z + r • e) e s := by
      simpa only [id_eq, one_smul] using
        ((hasDerivAt_id s).smul_const e).const_add (b.equivFun.symm z)
    have hreal : HasDerivAt
        (fun r : ℝ => g (b.equivFun.symm z + r • e))
        (direct e g (b.equivFun.symm z + s • e)) s :=
      (hg.differentiable one_ne_zero
        (b.equivFun.symm z + s • e)).hasFDerivAt.comp_hasDerivAt s hline
    have hcast := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hreal
    exact hcast.const_mul (mode m z)
  let K : Set (ι → ℝ) := Set.Icc 0 1
  have hK : IsCompact K := isCompact_Icc
  have hsub : torusBox ι ⊆ K := by
    intro z hz
    have hz' (i : ι) : z i ∈ Set.Ioc (0 : ℝ) 1 :=
      hz i (Set.mem_univ i)
    exact ⟨fun i => (hz' i).1.le, fun i => (hz' i).2⟩
  have hbox : MeasurableSet (torusBox ι) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have hfin : volume (torusBox ι) < ∞ :=
    (measure_mono hsub).trans_lt hK.measure_lt_top
  have hae : ∀ᵐ z ∂μ, z ∈ K := by
    filter_upwards [ae_restrict_mem hbox] with z hz
    exact hsub hz
  have hconst (C : ℝ) : Integrable (fun _ : ι → ℝ => C) μ :=
    integrableOn_const (C := C) hfin.ne
  have hint : Integrable (U t) μ := by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hU t).continuousOn
    exact (hconst C).mono' (hU t).aestronglyMeasurable
      (hae.mono fun z hz => hC z hz)
  let J : Set ℝ := Set.Icc (t - 1) (t + 1)
  have ht : J ∈ 𝓝 t :=
    Icc_mem_nhds (sub_lt_self t zero_lt_one) (lt_add_of_pos_right t zero_lt_one)
  have hJ : IsCompact J := isCompact_Icc
  obtain ⟨M, hM⟩ :=
    (hJ.prod hK).exists_bound_of_continuousOn hV.continuousOn
  have hbound : ∀ᵐ z ∂μ, ∀ s ∈ J, ‖V s z‖ ≤ M :=
    hae.mono fun z hz s hs => hM (s, z) ⟨hs, hz⟩
  have hmeas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (U s) μ :=
    Eventually.of_forall fun s => (hU s).aestronglyMeasurable
  have hdiff : ∀ᵐ z ∂μ, ∀ s ∈ J,
      HasDerivAt (fun r : ℝ => U r z) (V s z) s :=
    Eventually.of_forall fun z s _ => hderiv z s
  change HasDerivAt (fun s : ℝ => ∫ z, U s z ∂μ) (∫ z, V t z ∂μ) t
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := U) (F' := V) (bound := fun _ => M)
    ht hmeas hint hVt.aestronglyMeasurable hbound (hconst M) hdiff).2

end ShellRigidity

end

end
