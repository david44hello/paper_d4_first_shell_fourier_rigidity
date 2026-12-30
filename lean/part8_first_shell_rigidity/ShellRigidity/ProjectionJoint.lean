-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.ProjectionSetup
public import ShellRigidity.FilterShift
public import ShellRigidity.FilterMeasurable
public import ShellRigidity.Multiplication
public import ShellRigidity.SiteInvariant

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FirstShell.UnitGapBasics FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem coupling_joint {P : Measure CountingMeasure} (hp : StationaryUnitGapLaw P)
    {g : ℕ → Test} {B : Test}
    (hm : AEMeasurable (coupled g B) P)
    (he : ∀ᵐ X ∂P, mono (smoothing g B X)) :
    joint P (P.map (coupled g B)) := by
  have hs : AEMeasurable (smoothing g B) P := by
    change AEMeasurable ((Prod.snd : Sample → Field) ∘ coupled g B) P
    exact measurable_snd.comp_aemeasurable hm
  let f : CountingMeasure → Field := hs.mk (smoothing g B)
  have hf : Measurable f := hs.measurable_mk
  have hsf : smoothing g B =ᵐ[P] f := hs.ae_eq_mk
  let c : CountingMeasure → Sample := fun X => (X, f X)
  have hc : Measurable c := measurable_id.prodMk hf
  have hmod : coupled g B =ᵐ[P] c := by
    filter_upwards [hsf] with X hX
    exact Prod.ext rfl hX
  rw [Measure.map_congr hmod]
  have hfst : (P.map c).map Prod.fst = P := by
    rw [Measure.map_map measurable_fst hc]
    change P.map (id : CountingMeasure → CountingMeasure) = P
    simp
  refine ⟨(Measure.isProbabilityMeasure_map_iff hc.aemeasurable).mpr hp.1,
    hfst, ?_, ?_⟩
  · intro t
    have htr : ∀ᵐ X ∂P,
        coupled g B (CountingMeasure.translate t X) =
          c (CountingMeasure.translate t X) := by
      have hmap : ∀ᵐ X ∂(P.map (CountingMeasure.translate t)),
          coupled g B X = c X := by
        rw [hp.2.2 t]
        exact hmod
      exact ae_of_ae_map (measurable_translate t).aemeasurable hmap
    have hcomm : shift t ∘ c =ᵐ[P] c ∘ CountingMeasure.translate t := by
      filter_upwards [hmod, htr] with X hX hXt
      change shift t (c X) = c (CountingMeasure.translate t X)
      rw [← hX, ← hXt]
      exact congrFun (coupled_shift g B t).symm X
    rw [Measure.map_map (measurable_shift t) hc, Measure.map_congr hcomm,
      ← Measure.map_map hc (measurable_translate t), hp.2.2 t]
  · -- Equality on a countable dense set determines the continuous field.
    have hgraph : ∀ᵐ ω ∂(P.map c), ω.2 = f ω.1 := by
      obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq E4
      have heval (n : ℕ) : ∀ᵐ ω ∂(P.map c),
          ω.2 (d n) = f ω.1 (d n) := by
        have hev : Continuous (fun u : Field => u (d n)) := by
          fun_prop
        have hpair : Measurable (fun ω : Sample =>
            (ω.2 (d n), f ω.1 (d n))) :=
          (hev.measurable.comp measurable_snd).prodMk
            (hev.measurable.comp (hf.comp measurable_fst))
        have hdiag : IsClosed {z : ℝ × ℝ | z.1 = z.2} :=
          isClosed_eq continuous_fst continuous_snd
        have hset : MeasurableSet {ω : Sample | ω.2 (d n) = f ω.1 (d n)} :=
          hdiag.measurableSet.preimage hpair
        rw [ae_map_iff hc.aemeasurable hset]
        exact Eventually.of_forall fun _ => rfl
      filter_upwards [ae_all_iff.mpr heval] with ω hω
      refine ContinuousMap.ext fun x => ?_
      have hsub : Set.range d ⊆ {y : E4 | ω.2 y = f ω.1 y} := by
        rintro _ ⟨n, rfl⟩
        exact hω n
      have hclosed : IsClosed {y : E4 | ω.2 y = f ω.1 y} :=
        isClosed_eq ω.2.continuous (f ω.1).continuous
      exact closure_minimal hsub hclosed (hd x)
    -- Pull the field property back along the first marginal.
    have hmono : ∀ᵐ X ∂((P.map c).map Prod.fst), mono (f X) := by
      rw [hfst]
      filter_upwards [hsf, he] with X hX heX
      rw [← hX]
      exact heX
    have hpull : ∀ᵐ ω ∂(P.map c), mono (f ω.1) :=
      ae_of_ae_map measurable_fst.aemeasurable hmono
    filter_upwards [hgraph, hpull] with ω hω hmonoω
    rw [hω]
    exact hmonoω

end ShellRigidity
