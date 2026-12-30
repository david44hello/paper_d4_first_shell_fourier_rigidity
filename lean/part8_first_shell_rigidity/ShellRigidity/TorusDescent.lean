-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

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

theorem descend_field (b : Module.Basis ι ℝ E4) {f : Field}
    (hp : ∀ i, Function.Periodic (fun x => f x) (b i)) :
    ∃ F, torusDesc b f F := by
  let G : (ι → ℝ) → ℂ := fun z => (f (b.equivFun.symm z) : ℂ)
  have hB : Continuous b.equivFun.symm :=
    b.equivFun.symm.toLinearMap.continuous_of_finiteDimensional
  have hG : Continuous G :=
    Complex.continuous_ofReal.comp (f.continuous.comp hB)
  have hexp (k : ι → ℤ) :
      b.equivFun.symm (fun i => (k i : ℝ)) = ∑ i, k i • b i := by
    let u : ι → ℝ := fun i => (k i : ℝ)
    calc
      b.equivFun.symm u =
          ∑ i, b.equivFun (b.equivFun.symm u) i • b i :=
        (b.sum_repr (b.equivFun.symm u)).symm
      _ = ∑ i, k i • b i := by
        rw [b.equivFun.apply_symm_apply]
        simp only [u, Int.cast_smul_eq_zsmul]
  have hsum (k : ι → ℤ) (s : Finset ι) :
      ∀ x : E4, f (x + ∑ i ∈ s, k i • b i) = f x := by
    induction s using Finset.induction_on with
    | empty =>
      intro x
      simp
    | @insert i s hi ih =>
      intro x
      rw [Finset.sum_insert hi, ← add_assoc]
      exact (ih _).trans ((hp i).zsmul (k i) x)
  have hper (z : ι → ℝ) (k : ι → ℤ) :
      G (fun i => z i + (k i : ℝ)) = G z := by
    change (f (b.equivFun.symm (z + (fun i => (k i : ℝ)))) : ℂ) =
      (f (b.equivFun.symm z) : ℂ)
    rw [map_add, hexp k, hsum k Finset.univ]
  have hwell : ∀ x y : ι → ℝ, torusMap x = torusMap y → G x = G y := by
    intro x y hxy
    have hk : ∀ i : ι, ∃ k : ℤ, x i = y i + (k : ℝ) := by
      intro i
      have hi : (x i : UnitAddCircle) = (y i : UnitAddCircle) :=
        congrFun hxy i
      rw [QuotientAddGroup.eq_iff_sub_mem] at hi
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hi
      refine ⟨k, ?_⟩
      simp only [zsmul_eq_mul, mul_one] at hk
      linarith
    choose k hk using hk
    have hx : x = fun i => y i + (k i : ℝ) := funext hk
    rw [hx, hper]
  have hsurj : Function.Surjective (torusMap (ι := ι)) := fun t =>
    ⟨fun i => Quotient.out (t i), funext fun i => Quotient.out_eq (t i)⟩
  let H : UnitAddTorus ι → ℂ := fun t => G (Function.surjInv hsurj t)
  have hH : ∀ z : ι → ℝ, H (torusMap z) = G z := fun z =>
    hwell _ _ (Function.surjInv_eq hsurj (torusMap z))
  have hopen : IsOpenMap (torusMap (ι := ι)) := by
    intro U hU
    rw [isOpen_iff_forall_mem_open]
    rintro _ ⟨x, hxU, rfl⟩
    rw [isOpen_pi_iff] at hU
    obtain ⟨I, V, hV_open, hV_sub⟩ := hU x hxU
    let W : Set (UnitAddTorus ι) :=
      Set.univ.pi (fun i : ι =>
        (fun r : ℝ => (r : UnitAddCircle)) ''
          (if i ∈ I then V i else Set.univ))
    refine ⟨W, ?_, ?_, ?_⟩
    · intro t ht
      have hch : ∀ i : ι, ∃ r : ℝ,
          r ∈ (if i ∈ I then V i else Set.univ) ∧
            (r : UnitAddCircle) = t i :=
        fun i => ht i (Set.mem_univ i)
      choose r hr_mem hr_eq using hch
      refine ⟨r, hV_sub fun i hi => ?_, funext hr_eq⟩
      have h := hr_mem i
      simp only [Finset.mem_coe.mp hi, ↓reduceIte] at h
      exact h
    · refine isOpen_set_pi Set.finite_univ fun i _ => ?_
      apply QuotientAddGroup.isOpenMap_coe
      split_ifs with hi
      · exact (hV_open i hi).1
      · exact isOpen_univ
    · intro i _
      refine ⟨x i, ?_, rfl⟩
      split_ifs with hi
      · exact (hV_open i hi).2
      · trivial
  have hc : Continuous (torusMap (ι := ι)) := continuous_pi fun i =>
    QuotientAddGroup.continuous_mk.comp (continuous_apply i)
  have hq : Topology.IsQuotientMap (torusMap (ι := ι)) :=
    hopen.isQuotientMap hc hsurj
  have hcont : Continuous H := by
    have hcomp : H ∘ torusMap = G := funext hH
    rw [hq.continuous_iff, hcomp]
    exact hG
  exact ⟨⟨H, hcont⟩, hH⟩

end ShellRigidity

end

end
