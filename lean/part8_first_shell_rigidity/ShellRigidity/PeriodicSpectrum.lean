-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.TorusCoord
public import ShellRigidity.TorusDescent
public import ShellRigidity.TorusTranslate
public import ShellRigidity.CoeffSecond
public import ShellRigidity.TorusPDE
public import ShellRigidity.TorusReconstruct

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell MeasureTheory Filter FourierTransform
open scoped Classical InnerProductSpace Topology ENNReal SchwartzMap

variable {ι : Type} [Fintype ι]

private theorem coeff_sphere (b : Module.Basis ι ℝ E4) (m : ι → ℤ)
    {f : Field} (hm : mono f) (v : E4) (a : ℂ)
    (h : ∀ y, coeffAt b m f y = phase v y * a) (ha : a ≠ 0) : ‖v‖ = 1 := by
  have he := integrated_pde b m hm
  have h0 : coeffAt b m f 0 = a := by simp [h, phase]
  have hs : ∑ i : Fin 4, ⟪v,axis i⟫_ℝ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [axis, EuclideanSpace.inner_single_right, Real.norm_eq_abs, sq_abs]
  have hc : ∑ i : Fin 4, (⟪v,axis i⟫_ℝ : ℂ) ^ 2 = (‖v‖:ℂ)^2 := by
    exact_mod_cast hs
  simp_rw [coeff_second b m hm v a h, h0] at he
  rw [← Finset.sum_mul, ← Finset.mul_sum, hc] at he
  have hh : 4 * (Real.pi:ℂ)^2 * (1-(‖v‖:ℂ)^2) * a = 0 := by
    linear_combination he
  have hp : 4 * (Real.pi:ℂ)^2 ≠ 0 := by
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hz := (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right ha)).resolve_left hp
  have hv : ‖v‖^2 = 1 := by exact_mod_cast (sub_eq_zero.mp hz).symm
  nlinarith [norm_nonneg v]

theorem finiteSpectrum_of_period_basis (b : Module.Basis ι ℝ E4) {f : Field} (hm : mono f)
    (hp : ∀ i, Function.Periodic (fun x => f x) (b i)) : finiteSpectrum f := by
  obtain ⟨ν, hν⟩ := dual_exists b
  obtain ⟨F, hF⟩ := descend_field b hp
  exact reconstruct hF (dual_pair hν) (dual_char hν)
    (fun m => coeff_sphere b m hm (ν m) _ (coeff_translate hν hF m))

theorem finiteSpectrum_of_flatSites {X : CountingMeasure} {f : Field}
    (hm : mono f) (hs : flatSites X f) (hx : SiteSpan X) : finiteSpectrum f := by
  let P : Set E4 := {d | ∃ p q : E4, X.mult p ≠ 0 ∧ X.mult q ≠ 0 ∧
    d = (2:ℝ) • (p-q)}
  have htop : Submodule.span ℝ P = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff]
    apply eq_bot_iff.mpr
    intro v hv
    change v = 0
    apply hx v
    intro p q hp hq
    have h := Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (show (2:ℝ) • (p-q) ∈ P from ⟨p,q,hp,hq,rfl⟩)) hv
    rw [real_inner_comm, real_inner_smul_right] at h
    exact (mul_eq_zero.mp h).resolve_left two_ne_zero
  obtain ⟨S,hsub,hspan,hlin⟩ := exists_linearIndependent ℝ P
  haveI : Finite S := hlin.finite
  letI : Fintype S := Fintype.ofFinite S
  have hgen : Submodule.span ℝ S = ⊤ := hspan.trans htop
  let b : Module.Basis S ℝ E4 := Module.Basis.mk hlin (by simpa using hgen.ge)
  apply finiteSpectrum_of_period_basis b hm
  intro i
  have hi : b i ∈ P := by simpa [b] using hsub i.property
  obtain ⟨p,q,h₁,h₂,he⟩ := hi
  rw [he]
  exact period_of_reflections (F := fun x => f x) (X := X)
    (fun s h => (hs s h).2) p q h₁ h₂

end ShellRigidity
