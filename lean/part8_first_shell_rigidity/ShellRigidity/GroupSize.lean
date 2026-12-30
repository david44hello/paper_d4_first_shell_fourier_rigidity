-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.SignSetup

@[expose] public section
noncomputable section

namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap
open scoped InnerProductSpace

set_option autoImplicit false

-- A discrete subgroup contains no nonzero real line.
private theorem phase_orthogonal_zero {X : CountingMeasure}
    [DiscreteTopology (phaseGroup X)] (v : E4)
    (hv : ∀ p q, X.mult p ≠ 0 → X.mult q ≠ 0 →
      ⟪v, (2 : ℝ) • (p - q)⟫_ℝ = 0) :
    v = 0 := by
  have hmem (t : ℝ) : t • v ∈ phaseGroup X := by
    intro p q hp hq
    refine ⟨0, ?_⟩
    rw [real_inner_smul_left, hv p q hp hq, mul_zero, Int.cast_zero]
  let g : ℝ → phaseGroup X := fun t => ⟨t • v, hmem t⟩
  have hc : Continuous (fun t : ℝ => t • v) := by fun_prop
  have hg : Continuous g := hc.subtype_mk hmem
  have hopen : IsOpen (g ⁻¹' {g 0}) :=
    (isOpen_discrete _).preimage hg
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hopen 0 (by simp)
  have hsmall : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
      abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  have he : g (δ / 2) = g 0 := hsub hsmall
  have hz : (δ / 2) • v = (0 : ℝ) • v :=
    congrArg (fun a : phaseGroup X => (a : E4)) he
  rw [zero_smul] at hz
  exact (smul_eq_zero.mp hz).resolve_left (half_pos hδ).ne'

-- A submodule of a finite free integer module is free of no larger rank.
private theorem integer_coordinates_of_embedding {A ι : Type}
    [AddCommGroup A] [Fintype ι] (f : A →+ (ι → ℤ))
    (hf : Function.Injective f) :
    ∃ n : ℕ, n ≤ Fintype.card ι ∧ Nonempty (A ≃+ (Fin n → ℤ)) := by
  let F : A →ₗ[ℤ] (ι → ℤ) :=
    { toFun := f
      map_add' := map_add f
      map_smul' := fun _ _ => map_zsmul f _ _ }
  let L := LinearMap.range F
  let e : A ≃ₗ[ℤ] L := LinearEquiv.ofInjective F hf
  let b := Module.finBasis ℤ L
  refine ⟨Module.finrank ℤ L, ?_, ⟨(e.trans b.equivFun).toAddEquiv⟩⟩
  calc
    Module.finrank ℤ L ≤ Module.finrank ℤ (ι → ℤ) :=
      Submodule.finrank_le L
    _ = Fintype.card ι := by simp [Module.finrank_pi]

-- Pairing with a basis of doubled site differences embeds the phase group
-- in the integer coordinate lattice of the dual of their real span.
private theorem phase_integer_coordinates {X : CountingMeasure}
    [DiscreteTopology (phaseGroup X)] :
    ∃ n : ℕ, n ≤ 4 ∧ Nonempty (phaseGroup X ≃+ (Fin n → ℤ)) := by
  let D : Set E4 := {d | ∃ p q : E4, X.mult p ≠ 0 ∧ X.mult q ≠ 0 ∧
    d = (2 : ℝ) • (p - q)}
  obtain ⟨S, hsub, hspan, hlin⟩ := exists_linearIndependent ℝ D
  haveI : Finite S := hlin.finite
  letI : Fintype S := Fintype.ofFinite S
  have hcard : Fintype.card S ≤ 4 := by
    have hli : LinearIndependent ℝ (fun i : S => (i : E4)) := hlin
    calc
      Fintype.card S =
          Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : S => (i : E4))) :=
        (finrank_span_eq_card hli).symm
      _ ≤ Module.finrank ℝ E4 := Submodule.finrank_le _
      _ = 4 := by simp [finrank_euclideanSpace]
  have hint (v : phaseGroup X) (i : S) :
      ∃ k : ℤ, ⟪(v : E4), (i : E4)⟫_ℝ = (k : ℝ) := by
    obtain ⟨p, q, hp, hq, hi⟩ := hsub i.property
    rw [hi]
    exact v.property p q hp hq
  choose z hz using hint
  let f : phaseGroup X →+ (S → ℤ) :=
    { toFun := z
      map_zero' := by
        funext i
        change z 0 i = 0
        have h : (z 0 i : ℝ) = 0 := by
          rw [← hz 0 i]
          change ⟪(0 : E4), (i : E4)⟫_ℝ = 0
          rw [inner_zero_left]
        exact_mod_cast h
      map_add' := by
        intro v w
        funext i
        change z (v + w) i = z v i + z w i
        have h : (z (v + w) i : ℝ) = (z v i : ℝ) + (z w i : ℝ) := by
          rw [← hz (v + w) i, ← hz v i, ← hz w i]
          change ⟪(v : E4) + (w : E4), (i : E4)⟫_ℝ = _
          rw [inner_add_left]
        exact_mod_cast h }
  have hf : Function.Injective f := by
    intro v w h
    have horth (d : E4) (hd : d ∈ S) :
        ⟪(v : E4) - (w : E4), d⟫_ℝ = 0 := by
      let i : S := ⟨d, hd⟩
      have hi : z v i = z w i := congrFun h i
      change ⟪(v : E4) - (w : E4), (i : E4)⟫_ℝ = 0
      rw [inner_sub_left, hz v i, hz w i, hi, sub_self]
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply phase_orthogonal_zero (X := X)
    intro p q hp hq
    have hd : (2 : ℝ) • (p - q) ∈ Submodule.span ℝ S := by
      rw [hspan]
      exact Submodule.subset_span
        (show (2 : ℝ) • (p - q) ∈ D from ⟨p, q, hp, hq, rfl⟩)
    exact Submodule.span_induction
      (p := fun d _ => ⟪(v : E4) - (w : E4), d⟫_ℝ = 0)
      horth
      (inner_zero_right _)
      (fun x y _ _ hx hy => by rw [inner_add_right, hx, hy, add_zero])
      (fun c x _ hx => by rw [real_inner_smul_right, hx, mul_zero])
      hd
  obtain ⟨n, hn, he⟩ := integer_coordinates_of_embedding f hf
  exact ⟨n, hn.trans hcard, he⟩

private theorem signAt_of_double {X : CountingMeasure} {o p : E4}
    (ho : X.mult o ≠ 0) (hp : X.mult p ≠ 0)
    (v w u : phaseGroup X) (h : v - w = u + u) :
    signAt o p v = signAt o p w := by
  have hsub : (v : E4) - (w : E4) = (u : E4) + (u : E4) :=
    congrArg (fun a : phaseGroup X => (a : E4)) h
  obtain ⟨k, hk⟩ := u.property p o hp ho
  rw [two_smul, inner_add_right] at hk
  have hphase : phase ((v : E4) - (w : E4)) (p - o) = 1 := by
    rw [hsub, phase, inner_add_left, hk, Complex.exp_eq_one_iff]
    refine ⟨k, ?_⟩
    push_cast
    ring
  have hadd (a b : E4) :
      phase (a + b) (p - o) = phase a (p - o) * phase b (p - o) := by
    unfold phase
    rw [inner_add_left, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
  unfold signAt
  rw [← sub_add_cancel (v : E4) (w : E4), hadd, hphase, one_mul]

theorem phase_labels {X : CountingMeasure} [DiscreteTopology (phaseGroup X)]
    {o : E4} (ho : X.mult o ≠ 0) :
    ∃ (H : Type) (G : AddCommGroup H) (fh : Fintype H),
      Nonempty (@BinaryLabels X o H G fh) := by
  obtain ⟨n, hn, ⟨e⟩⟩ := phase_integer_coordinates (X := X)
  let L : phaseGroup X →+ (Fin n → ZMod 2) :=
    { toFun := fun v i => (e v i : ZMod 2)
      map_zero' := by
        funext i
        simp
      map_add' := by
        intro v w
        funext i
        simp }
  refine ⟨Fin n → ZMod 2, inferInstance, inferInstance, ⟨{
    label := L
    size := ?_
    twice := ?_
    surj := ?_
    constant := ?_
  }⟩⟩
  · rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    calc
      (2 : ℕ) ^ n ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) hn
      _ = 16 := by norm_num
  · intro a
    funext i
    change a i + a i = 0
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  · intro a
    let z : Fin n → ℤ := fun i => ((a i).val : ℤ)
    refine ⟨e.symm z, ?_⟩
    funext i
    change (e (e.symm z) i : ZMod 2) = a i
    rw [e.apply_symm_apply]
    change (((a i).val : ℤ) : ZMod 2) = a i
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  · intro v w h p hp
    have hzero : L (v - w) = 0 := by
      rw [map_sub, h, sub_self]
    have hdiv (i : Fin n) : ∃ k : ℤ, e (v - w) i = 2 * k := by
      have hi : (e (v - w) i : ZMod 2) = 0 := congrFun hzero i
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hi
      change (2 : ℤ) ∣ e (v - w) i
      simpa using hi
    choose z hz using hdiv
    have hu : v - w = e.symm z + e.symm z := by
      apply e.injective
      rw [map_add, e.apply_symm_apply]
      funext i
      exact (hz i).trans (two_mul (z i))
    exact signAt_of_double ho hp v w (e.symm z) hu

end ShellRigidity

end

end
