-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.SignSetup
public import ShellRigidity.SignReal

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap
open scoped InnerProductSpace

set_option autoImplicit false

theorem collect_signs {X : CountingMeasure} (hx : X.UnitGap) {o : E4}
    (ho : X.mult o ≠ 0) {T : ℝ} (ht : 1 ≤ T) {H : Type}
    [AddCommGroup H] [Fintype H] (L : BinaryLabels X o H)
    (hg : ∀ v : phaseGroup X, (v : E4) ≠ 0 → ‖(v : E4)‖ < 1 →
      HasSum (fun p => weight X T p * signAt o p v) 0) :
    HasSigns X := by
  let S := {p : E4 // X.mult p ≠ 0}
  let r : H → phaseGroup X := fun a => Classical.choose (L.surj a)
  have hr (a : H) : L.label (r a) = a :=
    Classical.choose_spec (L.surj a)
  let bits : S → H → Bool := fun p a =>
    if signAt o p.1 (r a) = 1 then true else false
  let κ := {b : H → Bool // b ∈ Set.range bits}
  letI : Fintype κ := Fintype.ofFinite κ
  let idx : S → κ := fun p => ⟨bits p, ⟨p, rfl⟩⟩
  have hidx (k : κ) : ∃ p : S, idx p = k := by
    obtain ⟨p, hp⟩ := k.property
    exact ⟨p, Subtype.ext hp⟩
  choose rep hrep using hidx
  let sgn : H → κ → ℝ := fun a k =>
    if k.1 a = true then 1 else -1
  have hsite (p : S) (v : phaseGroup X) :
      sgn (L.label v) (idx p) = signAt o p.1 v := by
    have hv := L.constant (r (L.label v)) v (hr _) p.1 p.2
    rcases (sign_real ho p.2 v).1 with h | h <;>
      norm_num [sgn, idx, bits, hv, h]
  have hsign (v : phaseGroup X) (k : κ) :
      sgn (L.label v) k = signAt o (rep k).1 v := by
    rw [← hsite (rep k) v, hrep k]
  let prob : κ → ℝ := fun k =>
    ∑' p : {p : S // idx p = k}, weight X T p.1.1
  have regroup (f : E4 → ℝ) {z : ℝ} (hf : HasSum f z)
      (hz : ∀ p, X.mult p = 0 → f p = 0) :
      (∑ k : κ, ∑' p : {p : S // idx p = k}, f p.1.1) = z := by
    let j : S → E4 := fun p => p.1
    have hj : Function.Injective j := fun _ _ h => Subtype.ext h
    have hoff : ∀ p ∉ Set.range j, f p = 0 := by
      intro p hp
      apply hz
      by_contra h
      exact hp ⟨⟨p, h⟩, rfl⟩
    have hs : HasSum (f ∘ j) z := (hj.hasSum_iff hoff).mpr hf
    let e : (Σ k : κ, {p : S // idx p = k}) ≃ S :=
      Equiv.sigmaFiberEquiv idx
    have he : HasSum ((f ∘ j) ∘ e) z := (e.hasSum_iff).mpr hs
    have hsub (k : κ) :
        Summable (fun p : {p : S // idx p = k} => f p.1.1) :=
      hs.summable.subtype (fun p => idx p = k)
    have h := he.tsum_eq
    rw [he.summable.tsum_sigma' hsub, tsum_fintype] at h
    exact h
  refine ⟨H, κ, inferInstance, inferInstance, inferInstance, ⟨{
    label := L.label
    point := fun k => (rep k).1
    start := o
    prob := prob
    sign := sgn
    size := L.size
    twice := L.twice
    support := fun k => (rep k).2
    nonneg := ?_
    total := ?_
    binary := ?_
    mult := ?_
    realization := ?_
    gap := ?_
  }⟩⟩
  · intro k
    unfold prob
    exact tsum_nonneg fun p => weight_nonneg X T p.1.1
  · exact regroup (weight X T) (weight_sum hx ht)
      (fun p hp => by simp [weight, hp])
  · intro a k
    obtain ⟨v, rfl⟩ := L.surj a
    rw [hsign]
    exact (sign_real ho (rep k).2 v).1
  · intro a b k
    obtain ⟨v, rfl⟩ := L.surj a
    obtain ⟨w, rfl⟩ := L.surj b
    rw [← map_add, hsign, hsign, hsign]
    exact sign_add ho (rep k).2 v w
  · intro v k
    rw [hsign]
    exact (sign_real ho (rep k).2 v).2
  · intro v hv hlt
    have h := regroup (fun p => weight X T p * signAt o p v)
      (hg v hv hlt) (fun p hp => by simp [weight, hp])
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold prob
    rw [← tsum_mul_right]
    refine tsum_congr fun p => ?_
    rw [← hsite p.1 v, p.2]

end ShellRigidity

end

end
