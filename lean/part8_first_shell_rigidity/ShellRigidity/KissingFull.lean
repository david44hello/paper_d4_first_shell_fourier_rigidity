-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Binary
public import ShellRigidity.RootGap

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

variable {H : Type} [AddCommGroup H] [Fintype H]
variable {ι : Type} [Fintype ι]
variable {x : H → ℝ} {l : ι → H}

theorem geometry_full (hk : DLMK_Kissing4) (h : MeanData x)
    {Γ : AddSubgroup E4} (V : Finset E4)
    (hv : ∀ v ∈ V, ‖v‖ = 1) (hΓ : ∀ v ∈ V, v ∈ Γ)
    (L : Γ →+ H)
    (hg : ∀ u : Γ, (u : E4) ≠ 0 → ‖(u : E4)‖ < 1 → x (L u) = 0)
    (hf : fullGroup x (fun v : ↥V => L ⟨v.1, hΓ _ v.2⟩)) :
    V.card = 24 ∧ ∃ O : E4 ≃ₗᵢ[ℝ] E4,
      (V : Set E4) = (fun r => O ((1 / Real.sqrt 2 : ℝ) • r)) '' D4Roots := by
  obtain ⟨K, hK, hcard⟩ := hf
  let G : AddSubgroup E4 := (K.comap L).map Γ.subtype
  have hmem (w : Γ) (hw : L w ∈ K) : (w : E4) ∈ G :=
    ⟨w, hw, rfl⟩
  have hmin : ∀ v ∈ G, v ≠ 0 → 1 ≤ ‖v‖ := by
    intro v hvG hne
    obtain ⟨w, hw, rfl⟩ := hvG
    apply le_of_not_gt
    intro hlt
    exact (hK (L w) hw).ne' (hg w hne hlt)
  let T : Finset ↥V :=
    Finset.univ.filter (fun v : ↥V => L ⟨v.1, hΓ _ v.2⟩ ∈ K)
  let S : Finset E4 := T.image Subtype.val
  have hScard : S.card = 24 := by
    calc
      S.card = T.card := Finset.card_image_of_injective _ Subtype.val_injective
      _ = 24 := hcard
  have hS : ∀ u ∈ S, u ∈ V ∧ u ∈ G := by
    intro u hu
    obtain ⟨v, hvT, rfl⟩ := Finset.mem_image.mp hu
    exact ⟨v.2, hmem ⟨v.1, hΓ _ v.2⟩ (Finset.mem_filter.mp hvT).2⟩
  have hunit : ∀ u ∈ S, ‖u‖ = 1 := by
    intro u hu
    exact hv u (hS u hu).1
  have hsep : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → 1 ≤ ‖u - v‖ := by
    intro u hu v hvS hne
    exact hmin _ (G.sub_mem (hS u hu).2 (hS v hvS).2) (sub_ne_zero.mpr hne)
  obtain ⟨O, hO⟩ := hk.2 S hScard hunit hsep
  have hroot : ∀ r ∈ D4Roots, O ((1 / Real.sqrt 2 : ℝ) • r) ∈ G := by
    intro r hr
    have hrS : O ((1 / Real.sqrt 2 : ℝ) • r) ∈ (S : Set E4) := by
      rw [hO]
      exact ⟨r, hr, rfl⟩
    exact (hS _ hrS).2
  have hVS : V = S := by
    apply Finset.ext
    intro u
    constructor
    · intro hu
      let w : Γ := ⟨u, hΓ u hu⟩
      have h2 : (2 : ℝ) • u ∈ G := by
        rw [two_smul]
        apply hmem (w + w)
        rw [map_add, h.twice]
        exact K.zero_mem
      change u ∈ (S : Set E4)
      rw [hO]
      exact root_gap G hmin O hroot (hv u hu) h2
    · intro hu
      exact (hS u hu).1
  rw [hVS]
  exact ⟨hScard, O, hO⟩

end ShellRigidity
