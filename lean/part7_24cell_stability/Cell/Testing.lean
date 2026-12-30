-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Cell.Fourier
public import Cell.Vague

@[expose] public section
noncomputable section
namespace Cell
open MeasureTheory Metric Filter Set FourierTransform
open scoped ENNReal Topology RealInnerProductSpace Classical

open scoped ContDiff
variable {μ γ ν τ : Measure X}

/-- An inner-regularity cutoff that can be tested directly in a Fourier identity. -/
theorem mass_probe {K s : Set X} (hK : IsCompact K) (hs : IsOpen s) (hKs : K ⊆ s) :
    ∃ f : SchwartzMap X ℂ, TestsIn s f ∧
      ∀ ν : Measure X, IsFiniteMeasureOnCompacts ν →
        ν K ≤ ENNReal.ofReal (∫ x, f x ∂ν).re ∧ ENNReal.ofReal (∫ x, f x ∂ν).re ≤ ν s := by
  obtain ⟨V, hV, hKV, hVs, hVc⟩ := exists_open_between_and_isCompact_closure hK hs hKs
  obtain ⟨g, hg, hgr, hgs, hgK⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hV hK.isClosed hKV
  have hgc : HasCompactSupport g := by
    unfold HasCompactSupport tsupport
    rwa [hgs]
  have hgc' := hgc.comp_left (g := Complex.ofReal) (by simp)
  let f : SchwartzMap X ℂ := hgc'.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg)
  have hf (x : X) : f x = (g x : ℂ) := rfl
  refine ⟨f, ⟨hgc', ?_⟩, ?_⟩
  · have he : Function.support f = Function.support g := by
      ext x
      simp [Function.mem_support, hf]
    simpa only [tsupport, he, hgs] using hVs
  intro ν hν
  have hi : Integrable g ν := hg.continuous.integrable_of_hasCompactSupport hgc
  have he : (∫ x, f x ∂ν).re = ∫ x, g x ∂ν := by
    simp only [hf, integral_complex_ofReal, Complex.ofReal_re]
  rw [he]
  have hr (x : X) : g x ∈ Icc (0 : ℝ) 1 := hgr (mem_range_self x)
  constructor
  · conv_lhs => rw [← ENNReal.ofReal_toReal hK.measure_lt_top.ne]
    apply ENNReal.ofReal_le_ofReal
    rw [← measureReal_def, ← integral_indicator_one hK.measurableSet]
    refine integral_mono ((integrable_indicator_iff hK.measurableSet).mpr
      (integrableOn_const hK.measure_lt_top.ne)) hi ?_
    intro x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, (hgK x).mp hx]
      exact le_rfl
    · rw [indicator_of_notMem hx]
      exact (hr x).1
  · by_cases hj : ν s = ⊤
    · exact hj.symm ▸ le_top
    conv_rhs => rw [← ENNReal.ofReal_toReal hj]
    apply ENNReal.ofReal_le_ofReal
    rw [← measureReal_def, ← integral_indicator_one hs.measurableSet]
    refine integral_mono hi ((integrable_indicator_iff hs.measurableSet).mpr
      (integrableOn_const hj)) ?_
    intro x
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx]
      exact (hr x).2
    · rw [indicator_of_notMem hx]
      exact le_of_eq (not_ne_iff.mp fun h => hx (hVs (subset_closure (hgs ▸ h))))

theorem mass_le_of_tests [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
    {s : Set X} (hs : IsOpen s)
    (he : ∀ f : SchwartzMap X ℂ, TestsIn s f → (∫ x, f x ∂μ) = ∫ x, f x ∂ν) :
    μ s ≤ ν s := by
  rw [hs.measure_eq_iSup_isCompact]
  refine iSup_le fun K => iSup_le fun hKs => iSup_le fun hK => ?_
  obtain ⟨f, hf, h⟩ := mass_probe hK hs hKs
  exact (h μ inferInstance).1.trans ((congrArg (fun z : ℂ => ENNReal.ofReal z.re)
    (he f hf)).trans_le (h ν inferInstance).2)

theorem FourierPair.unique [IsFiniteMeasureOnCompacts ν] [IsFiniteMeasureOnCompacts τ]
    (hn : FourierPair γ ν) (ht : FourierPair γ τ) : ν = τ := by
  have he (f : SchwartzMap X ℂ) : (∫ x, f x ∂ν) = ∫ x, f x ∂τ :=
    mul_left_cancel₀ (show (rho : ℂ) ≠ 0 by norm_num [rho]) ((hn f).symm.trans (ht f))
  refine Measure.OuterRegular.ext_isOpen fun s hs => ?_
  exact le_antisymm (mass_le_of_tests hs fun f _ => he f)
    (mass_le_of_tests hs fun f _ => (he f).symm)

theorem support_of_silent_tests [IsFiniteMeasureOnCompacts ν]
    (hf : FourierPair γ ν) (hs : ∀ s : Set X, IsOpen s → Silent μ s →
      ∀ f : SchwartzMap X ℂ, TestsIn s f → (∫ x, 𝓕 f x ∂γ) = 0) :
    SupportConclusion μ ν := by
  intro s ho hz
  apply le_antisymm _ bot_le
  suffices ν s ≤ (0 : Measure X) s by simpa using this
  apply mass_le_of_tests ho
  intro f hfs
  rw [integral_zero_measure]
  exact (mul_eq_zero.mp ((hf f).symm.trans (hs s ho hz f hfs))).resolve_left
    (by norm_num [rho])

theorem no_low_mass_of_tests [IsFiniteMeasureOnCompacts ν] (hf : FourierPair γ ν)
    (hν : Measure.dirac 0 ≤ ν) (hg : Gap γ) :
    (ν - Measure.dirac (0 : X)) (ball 0 1) = 0 := by
  have hle : ν (ball 0 1) ≤ Measure.dirac (0 : X) (ball 0 1) := by
    apply mass_le_of_tests isOpen_ball
    intro f hfs
    rw [integral_dirac]
    exact mul_left_cancel₀ (show (rho : ℂ) ≠ 0 by norm_num [rho])
      ((hf f).symm.trans (hg f hfs))
  rw [Measure.sub_apply measurableSet_ball hν, tsub_eq_zero_of_le hle]

theorem Diffraction.pair (hd : Diffraction μ γ ν) (hμ : Counting μ)
    (hex : DiffractionExistence) : Pair γ ν := by
  obtain ⟨⟨a,R,hR,hD,hL⟩, hfin, hf⟩ := hd
  obtain ⟨τ, hτ⟩ := hex μ hμ a R hR hD γ hL
  let := hτ.tbν.locallyFinite
  rwa [hf.unique hτ.fourier]

end Cell
