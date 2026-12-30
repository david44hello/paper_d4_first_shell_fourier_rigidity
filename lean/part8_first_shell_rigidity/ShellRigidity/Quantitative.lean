-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.LocalFinite
public import ShellRigidity.UpperMass
public import ShellRigidity.MaskLimit
public import ShellRigidity.RadiusCompact

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell MeasureTheory Filter FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

/-! # Uniform excess for all choices of the squared radii -/

/-- The only pointwise input needed for the uniform estimate. -/
def StrictBound : Prop :=
  ∀ (P : Measure CountingMeasure) (η : Measure E4) (A : Set ℝ),
    allowedLaw P η → prescribed A → restrictedRadii η A → shellMass η < 24

theorem strict_of_sharp (hs : SharpBound) : StrictBound := by
  intro P η A hp ha hr
  obtain ⟨hub, heq⟩ := hs P η A hp.1 hp.2.2 ha hr
  refine lt_of_le_of_ne hub fun he => ?_
  haveI := hp.1.1
  obtain ⟨X, hx, hn⟩ := ((heq.mp he).and hp.2.1).exists
  exact hn hx

private theorem allowance_mono {n m : ℕ} (hn : n ≤ m) :
    1 / ((m:ℝ) + 1) ≤ 1 / ((n:ℝ) + 1) :=
  one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)

/-- Part V.3. Compactness is used for the laws and then for the radius parameters.
The second subsequence preserves the vanishing rate of the errors. -/
theorem quantitative_of_strict (hc : CompactDiffractions) (hs : StrictBound) :
    Quantitative := by
  by_contra h
  unfold Quantitative at h
  push Not at h
  have bad (n : ℕ) := h (1 / ((n:ℝ) + 1)) (by positivity)
  choose P η hp hn hd hm A ha he using bad
  have hl (n : ℕ) : allowedLaw (P n) (η n) := ⟨hp n, hn n, hd n⟩
  obtain ⟨Q, ν, φ, hq, hφ, hv⟩ := hc P η hl
  letI : IsFiniteMeasureOnCompacts ν := local_finiteness Q ν hq.1 hq.2.2
  letI : ∀ n, IsFiniteMeasureOnCompacts (η n) :=
    fun n => local_finiteness (P n) (η n) (hp n) (hd n)
  have hub : 24 ≤ shellMass ν := by
    letI : ∀ n, IsFiniteMeasureOnCompacts ((η ∘ φ) n) := fun n => inferInstanceAs
      (IsFiniteMeasureOnCompacts (η (φ n)))
    apply upper_mass hv
    exact Eventually.of_forall fun n =>
      (sub_le_sub_left (allowance_mono (hφ.id_le n)) _).trans (hm (φ n))
  obtain ⟨B, ψ, r, hb, hψ, hr, hr0, hnear⟩ :=
    parameter_compact (A ∘ φ) (fun n => ha (φ n))
  have hv' : vague (η ∘ (φ ∘ ψ)) ν := fun f hf hsupp =>
    (hv f hf hsupp).comp hψ.tendsto_atTop
  letI : ∀ n, IsFiniteMeasureOnCompacts ((η ∘ (φ ∘ ψ)) n) :=
    fun n => inferInstanceAs (IsFiniteMeasureOnCompacts (η (φ (ψ n))))
  have ht (n : ℕ) : excess (η (φ (ψ n))) (A (φ (ψ n))) ≤ 1 / ((n:ℝ) + 1) :=
    (he (φ (ψ n))).le.trans (allowance_mono ((hφ.comp hψ).id_le n))
  have hradius := mask_limit hv' (A := A ∘ (φ ∘ ψ)) (fun n => ha _) hb hr hr0 hnear ht
  exact (hs Q ν B hq hb hradius).not_ge hub

theorem quantitative_of_sharp (hc : CompactDiffractions) (hs : SharpBound) :
    Quantitative := quantitative_of_strict hc (strict_of_sharp hs)

end ShellRigidity
