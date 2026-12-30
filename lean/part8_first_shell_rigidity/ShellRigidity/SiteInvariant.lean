-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Transport
public import ShellRigidity.Tags

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem measurable_shift (t : E4) : Measurable (shift t) := by
  let F : C(C(E4, ℝ) × E4, ℝ) :=
    ⟨fun p => p.1 (p.2 - t), by fun_prop⟩
  change Measurable (fun ω : Sample =>
    (CountingMeasure.translate t ω.1, F.curry ω.2))
  exact ((measurable_translate t).comp measurable_fst).prodMk
    (F.curry.continuous.measurable.comp measurable_snd)

theorem measurable_move (t : E4) : Measurable (move t) := by
  unfold move
  exact ((measurable_shift t).comp measurable_fst).prodMk
    (measurable_snd.add measurable_const)

theorem move_preserving {P : Measure CountingMeasure} {J : Measure Sample}
    (hj : joint P J) (t : E4) :
    MeasurePreserving (move t) (sites J) (sites J) := by
  refine ⟨measurable_move t, ?_⟩
  apply Measure.ext
  intro s hs
  have hpre : MeasurableSet (move t ⁻¹' s) :=
    hs.preimage (measurable_move t)
  have hmk (ω : Sample) : Measurable (Prod.mk ω : E4 → Marked) :=
    measurable_const.prodMk measurable_id
  have htag (ω : Sample) :
      tagged ω (move t ⁻¹' s) = tagged (shift t ω) s := by
    have heq : Prod.mk ω ⁻¹' (move t ⁻¹' s) =
        (t + ·) ⁻¹' (Prod.mk (shift t ω) ⁻¹' s) := by
      ext p
      change (shift t ω, p + t) ∈ s ↔ (shift t ω, t + p) ∈ s
      rw [add_comm p t]
    have hshift : (shift t ω).1 = CountingMeasure.translate t ω.1 := rfl
    unfold tagged
    rw [Measure.map_apply (hmk ω) hpre,
      Measure.map_apply (hmk (shift t ω)) hs,
      Measure.smul_apply, Measure.smul_apply, hshift,
      countingMeasureOf_translate t ω.1 (hs.preimage (hmk (shift t ω))), heq]
  have hm : Measurable (fun ω : Sample => tagged ω s) :=
    (Measure.measurable_coe hs).comp measurable_tagged
  rw [Measure.map_apply (measurable_move t) hs]
  unfold sites
  rw [Measure.bind_apply hpre measurable_tagged.aemeasurable,
    Measure.bind_apply hs measurable_tagged.aemeasurable]
  simp_rw [htag]
  rw [← lintegral_map hm (measurable_shift t), hj.2.2.1 t]

end ShellRigidity
