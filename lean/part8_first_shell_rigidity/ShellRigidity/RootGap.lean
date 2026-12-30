-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.RoundD4
public import ShellRigidity.DoubleRoot
public import ShellRigidity.RootSpan

@[expose] public section

noncomputable section

namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem root_gap (G : AddSubgroup E4)
    (hmin : ∀ v ∈ G, v ≠ 0 → 1 ≤ ‖v‖)
    (O : E4 ≃ₗᵢ[ℝ] E4)
    (hroot : ∀ v ∈ D4Roots, O ((1 / Real.sqrt 2 : ℝ) • v) ∈ G)
    {u : E4} (hu : ‖u‖ = 1) (h2 : (2 : ℝ) • u ∈ G) :
    ∃ v ∈ D4Roots, O ((1 / Real.sqrt 2 : ℝ) • v) = u := by
  have hs : 0 < Real.sqrt 2 := by positivity
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc : 0 < (1 / Real.sqrt 2 : ℝ) := by positivity
  let f : E4 →ₗ[ℝ] E4 :=
    O.toLinearEquiv.toLinearMap.comp
      ((1 / Real.sqrt 2 : ℝ) • (LinearMap.id : E4 →ₗ[ℝ] E4))
  have hf (v : E4) : f v = O ((1 / Real.sqrt 2 : ℝ) • v) := rfl
  have hD := D4_of_roots (G.comap f.toAddMonoidHom) (by
    intro v hv
    change f v ∈ G
    rw [hf]
    exact hroot v hv)
  let x : E4 := Real.sqrt 2 • O.symm u
  have hx : f x = u := by
    rw [hf]
    dsimp only [x]
    rw [smul_smul, div_mul_cancel₀ _ hs.ne', one_smul, O.apply_symm_apply]
  have hnorm : ‖x‖ ^ 2 = 2 := by
    dsimp only [x]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, O.symm.norm_map, hu,
      mul_one, hs2]
  obtain ⟨z, hz, hdist⟩ := cover_D4 ((2 : ℝ) • x)
  have hzG : f z ∈ G := hD hz
  have hmem : f ((2 : ℝ) • x - z) ∈ G := by
    rw [map_sub, map_smul, hx]
    exact G.sub_mem h2 hzG
  have heq : (2 : ℝ) • x = z := by
    by_contra hne
    have hne' : f ((2 : ℝ) • x - z) ≠ 0 := by
      rw [hf]
      intro hzero
      have hzero' := O.injective (hzero.trans (map_zero O).symm)
      exact smul_ne_zero hc.ne' (sub_ne_zero.mpr hne) hzero'
    have hle := hmin _ hmem hne'
    rw [hf, O.norm_map, norm_smul, Real.norm_eq_abs, abs_of_pos hc,
      div_mul_eq_mul_div, one_mul, le_div_iff₀ hs, one_mul] at hle
    have hsq := mul_self_le_mul_self hs.le hle
    nlinarith only [hsq, hdist, hs2]
  have h2x : (2 : ℝ) • x ∈ D4 := by
    rw [heq]
    exact hz
  exact ⟨x, half_of_eight h2x hnorm, (hf x).symm.trans hx⟩

end ShellRigidity
