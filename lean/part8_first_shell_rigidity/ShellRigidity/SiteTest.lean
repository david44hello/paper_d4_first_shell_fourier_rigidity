-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Transport

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FirstShell.CampbellDiffraction FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem site_test (B : 𝓢(E4, ℂ)) (r : ℝ → ℝ) (hr : Continuous r) :
    Measurable (Function.uncurry (transportTest B r)) ∧
    Measurable (Function.uncurry (originTest B r)) := by
  have hp : Measurable (fun p : Marked × E4 => p.1.2) :=
    measurable_snd.comp measurable_fst
  have hf : Measurable (fun p : Marked × E4 => p.1.1.2) :=
    measurable_snd.comp (measurable_fst.comp measurable_fst)
  have hk : Measurable (fun x : E4 => ((𝓕⁻ B) x).re) :=
    (Complex.continuous_re.comp (𝓕⁻ B).continuous).measurable
  have heval (t : Marked × E4 → E4) (ht : Measurable t) :
      Measurable (fun p : Marked × E4 => r (p.1.1.2 (t p))) := by
    have hc : Continuous (fun q : C(E4, ℝ) × E4 => q.1 q.2) := by
      fun_prop
    exact hr.measurable.comp (hc.measurable.comp (hf.prodMk ht))
  constructor
  · have hs : MeasurableSet {p : Marked × E4 | p.1.2 ∈ unitCube} :=
      unitCube_measurableSet.preimage hp
    exact ((hk.comp (measurable_snd.sub hp)).mul
      (heval Prod.snd measurable_snd)).ite hs measurable_const
  · have hs : MeasurableSet {p : Marked × E4 | p.1.2 + p.2 ∈ unitCube} :=
      unitCube_measurableSet.preimage (hp.add measurable_snd)
    exact ((hk.comp hp.neg).mul
      (heval (fun _ => 0) measurable_const)).ite hs measurable_const

theorem site_move_identity (B : 𝓢(E4, ℂ)) (r : ℝ → ℝ) (a : Marked) (z : E4) :
    transportTest B r (move z a) z = originTest B r a z := by
  have hz : z - (a.2 + z) = -a.2 := by abel
  unfold originTest
  change (if a.2 + z ∈ unitCube then
    ((𝓕⁻ B) (z - (a.2 + z))).re * r (a.1.2 (z - z)) else 0) = _
  rw [hz, sub_self]

theorem origin_volume (B : 𝓢(E4, ℂ)) (r : ℝ → ℝ) (a : Marked) :
    Integrable (originTest B r a) volume ∧
    (∫ z, originTest B r a z ∂volume) = ((𝓕⁻ B) (-a.2)).re * r (a.1.2 0) ∧
    (∫ z, ‖originTest B r a z‖ ∂volume) = |((𝓕⁻ B) (-a.2)).re * r (a.1.2 0)| := by
  let s : Set E4 := (fun z : E4 => a.2 + z) ⁻¹' unitCube
  let c : ℝ := ((𝓕⁻ B) (-a.2)).re * r (a.1.2 0)
  have hs : MeasurableSet s :=
    unitCube_measurableSet.preimage (measurable_const.add measurable_id)
  have hvol : volume s = 1 :=
    ((measurePreserving_add_left volume a.2).measure_preimage
      unitCube_measurableSet.nullMeasurableSet).trans volume_unitCube
  have hfin : volume s ≠ ⊤ := by simp [hvol]
  have heq : originTest B r a = s.indicator (fun _ => c) := by
    funext z
    simp [originTest, s, c, Set.indicator]
  have hint (b : ℝ) : (∫ z, s.indicator (fun _ => b) z ∂volume) = b := by
    rw [integral_indicator hs, setIntegral_const, Measure.real, hvol,
      ENNReal.toReal_one, one_smul]
  have hnorm : (fun z => ‖s.indicator (fun _ => c) z‖) =
      s.indicator (fun _ => |c|) := by
    funext z
    by_cases hz : z ∈ s <;> simp [Set.indicator, hz, Real.norm_eq_abs]
  rw [heq]
  refine ⟨(integrableOn_const hfin).integrable_indicator hs, hint c, ?_⟩
  rw [hnorm]
  exact hint |c|

end ShellRigidity
