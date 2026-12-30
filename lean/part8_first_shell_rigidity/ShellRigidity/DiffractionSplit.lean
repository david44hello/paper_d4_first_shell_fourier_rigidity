-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Claims
public import FirstShell.Proofs.CampbellDiffraction

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem diffraction_split {P Q R : Measure CountingMeasure} {t : ℝ}
    (ht : 0 < t) (ht1 : t < 1)
    (hp : StationaryUnitGapLaw P) (hq : StationaryUnitGapLaw Q)
    (hr : StationaryUnitGapLaw R)
    (he : P = ENNReal.ofReal t • Q + ENNReal.ofReal (1 - t) • R)
    {η : Measure E4} (hη : IsDiffraction P η) :
    ∃ μ ν : Measure E4, IsDiffraction Q μ ∧ IsDiffraction R ν ∧
      η = ENNReal.ofReal t • μ + ENNReal.ofReal (1 - t) • ν := by
  obtain ⟨μ, hμ, _⟩ :=
    (CampbellDiffraction.autocorr_and_diffraction_props Q hq).2.1
  obtain ⟨ν, hν, _⟩ :=
    (CampbellDiffraction.autocorr_and_diffraction_props R hr).2.1
  have hγ : autocorr P =
      ENNReal.ofReal t • autocorr Q + ENNReal.ofReal (1 - t) • autocorr R := by
    rw [he]
    apply Measure.ext
    intro s hs
    have hbind (M : Measure CountingMeasure) :
        autocorr M s = ∫⁻ X, pairDiffMeasure X s ∂M := by
      unfold autocorr
      rw [Measure.bind_apply hs CampbellDiffraction.measurable_pairDiffMeasure.aemeasurable]
    simp only [hbind, Measure.add_apply, Measure.smul_apply,
      lintegral_add_measure, lintegral_smul_measure]
  have hlin {m n : Measure E4} {g : E4 → ℂ}
      (hm : Integrable g m) (hn : Integrable g n) :
      Integrable g (ENNReal.ofReal t • m + ENNReal.ofReal (1 - t) • n) ∧
      (∫ x, g x ∂(ENNReal.ofReal t • m + ENNReal.ofReal (1 - t) • n)) =
        (t : ℂ) * (∫ x, g x ∂m) +
          ((1 - t : ℝ) : ℂ) * (∫ x, g x ∂n) := by
    have hm' : Integrable g (ENNReal.ofReal t • m) :=
      hm.smul_measure ENNReal.ofReal_ne_top
    have hn' : Integrable g (ENNReal.ofReal (1 - t) • n) :=
      hn.smul_measure ENNReal.ofReal_ne_top
    refine ⟨integrable_add_measure.mpr ⟨hm', hn'⟩, ?_⟩
    rw [integral_add_measure hm' hn']
    simp only [integral_smul_measure, ENNReal.toReal_ofReal ht.le,
      ENNReal.toReal_ofReal (sub_nonneg.mpr ht1.le), Complex.real_smul]
  refine ⟨μ, ν, hμ, hν, CampbellDiffraction.diffraction_unique P hp hη ?_⟩
  intro f
  obtain ⟨hfμ, hgQ, eQ⟩ := hμ f
  obtain ⟨hfν, hgR, eR⟩ := hν f
  obtain ⟨hf, ef⟩ := hlin hfμ hfν
  obtain ⟨hg, eg⟩ := hlin hgQ hgR
  rw [hγ]
  refine ⟨hf, hg, ?_⟩
  rw [ef, eg, eQ, eR]
  ring

end ShellRigidity
