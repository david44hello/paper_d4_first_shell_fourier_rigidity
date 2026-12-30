-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Binary
public import ShellRigidity.PhaseSigns
public import ShellRigidity.Bessel

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

variable {H : Type} [AddCommGroup H] [Fintype H]
  {ι : Type} [Fintype ι] {x : H → ℝ} {l : ι → H}

theorem meanData_signs {κ : Type} [Fintype κ] (p : κ → ℝ) (s : H → κ → ℝ)
    (hsz : Fintype.card H ≤ 16) (h2 : ∀ a : H, a + a = 0)
    (hp : ∀ k, 0 ≤ p k) (h1 : ∑ k, p k = 1)
    (hs : ∀ a k, s a k = -1 ∨ s a k = 1)
    (hadd : ∀ a b k, s (a + b) k = s a k * s b k) :
    MeanData (fun a => |∑ k, p k * s a k|) := by
  let m : H → ℝ := fun a => ∑ k, p k * s a k
  have hm0 : m 0 = 1 := by
    have hs0 (k : κ) : s 0 k = 1 := by
      calc
        s 0 k = s 0 k * s 0 k := by
          simpa only [zero_add] using hadd 0 0 k
        _ = 1 := by
          rcases hs 0 k with h | h <;> simp [h]
    simpa only [m, hs0, mul_one] using h1
  have hprod (a b : H) : (∑ k, p k * s a k * s b k) = m (a + b) := by
    simp only [m, hadd, mul_assoc]
  change MeanData (fun a => |m a|)
  refine ⟨hsz, h2, ?_, ?_, ?_, ?_, ?_⟩
  · change |m 0| = 1
    rw [hm0, abs_one]
  · intro a
    refine ⟨abs_nonneg _, ?_⟩
    calc
      |m a| ≤ ∑ k, |p k * s a k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k, p k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [abs_mul, abs_of_nonneg (hp k)]
        rcases hs a k with h | h <;> simp [h]
      _ = 1 := h1
  · intro a b hab
    exact binary_phase_ineq p (s a) (s b) hp h1 (hs a) (hs b)
      ((hprod a b).trans (abs_eq_zero.mp hab))
  · intro a b ha
    change |m (a + b)| = |m b|
    rw [← hprod a b]
    exact binary_phase_sat p (s a) (s b) hp h1 (hs a) (hs b) ha
  · intro hfree
    let N := Finset.univ.filter (fun a : H => a ≠ 0)
    let S := N.filter (fun a => 0 < |m a|)
    have hmem (i : S) : i.val ≠ 0 ∧ 0 < |m i.val| := by
      have hi : i.val ∈ S := i.property
      simpa only [S, N, Finset.mem_filter, Finset.mem_univ, true_and] using hi
    calc
      independentMass (fun a => |m a|) = ∑ a ∈ N, m a ^ 2 := by
        simp only [independentMass, N, sq_abs]
      _ = ∑ a ∈ S, m a ^ 2 := by
        symm
        refine Finset.sum_subset (Finset.filter_subset (fun a => 0 < |m a|) N)
          fun a ha hnot => ?_
        have hz : m a = 0 := by
          by_contra hn
          exact hnot (Finset.mem_filter.mpr ⟨ha, abs_pos.mpr hn⟩)
        simp [hz]
      _ = ∑ i : S, m i.val ^ 2 := by
        rw [← Finset.sum_coe_sort S]
      _ ≤ 1 := by
        refine binary_bessel p (fun i : S => s i.val) (fun i : S => m i.val)
          hp h1 (fun _ => rfl) ?_
        intro i j
        refine (hprod i.val j.val).trans ?_
        by_cases hij : i = j
        · rw [if_pos hij, hij, h2, hm0]
        · rw [if_neg hij]
          exact abs_eq_zero.mp (hfree i.val j.val (hmem i).1 (hmem j).1
            (fun h => hij (Subtype.ext h)) (hmem i).2 (hmem j).2)

end ShellRigidity

end

end
