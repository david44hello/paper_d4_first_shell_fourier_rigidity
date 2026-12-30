-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Kernels
public import ShellRigidity.ChebIdentities

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

theorem tune_exp {x E R : ℝ} (hx : x^2 < 1) (he : 0 < E) (hr : E < R) :
    ∃ c : ℝ, 0 < c ∧ E = R * Real.exp (c*(x^2-1)) := by
  have hR : 0 < R := he.trans hr
  have hratio : 0 < E / R := div_pos he hR
  have hlt : E / R < 1 := (div_lt_one hR).mpr hr
  have hlog : Real.log (E / R) < 0 := Real.log_neg hratio hlt
  have hden : x^2 - 1 < 0 := sub_neg.mpr hx
  refine ⟨Real.log (E / R) / (x^2 - 1), div_pos_of_neg_of_neg hlog hden, ?_⟩
  rw [div_mul_cancel₀ _ hden.ne, Real.exp_log hratio, mul_comm R,
    div_mul_cancel₀ _ hR.ne']

theorem candidate_neg_zero_of_balance {e u v w z c t : ℝ}
    (h : evenPart e t = oddPart u v w z t * Real.exp (c * (t^2 - 1))) :
    candidate e u v w z c (-t) = 0 := by
  have hs : (-t)^2 = t^2 := by ring
  have heven : evenPart e (-t) = evenPart e t := by
    rw [even_id e (-t), even_id e t, hs]
  rw [candidate, heven, odd_neg, hs, neg_mul, ← h, add_neg_cancel]

theorem interpolation_zero {a d u v w z : ℝ} (ha : 0 ≤ a) (hd : 1 ≤ d)
    (hd' : d ≤ 4) (h : interpolationData a d u v w z) :
    vanishing (radii a d) := by
  have hzero (c t : ℝ) (ht : 4*t^2 = 0 ∨ 4*t^2 = 1 ∨ 4*t^2 = a) :
      candidate (eParam a) u v w z c t = 0 := by
    obtain ⟨he, ho⟩ := h.2.1 t ht
    rw [candidate, he, ho, zero_mul, add_zero]
  have hfour (c : ℝ) :
      candidate (eParam a) u v w z c (1 - 4/2) = 0 := by
    rw [show (1 : ℝ) - 4/2 = -1 by norm_num]
    apply candidate_neg_zero_of_balance
    obtain ⟨_, _, _, _, _, _, hnorm⟩ := h.1
    have he : evenPart (eParam a) 1 = 12 := by
      rw [even_id]
      unfold qPoly
      ring
    rw [he, odd_one, hnorm, one_pow, sub_self, mul_zero, Real.exp_zero, mul_one]
  have hlast : ∃ c : ℝ, 0 < c ∧
      candidate (eParam a) u v w z c (1 - (2 + Real.sqrt d)/2) = 0 := by
    rcases eq_or_lt_of_le hd with h1 | h1
    · refine ⟨1, zero_lt_one, ?_⟩
      rw [← h1, Real.sqrt_one]
      apply hzero
      exact Or.inr (Or.inl (by norm_num))
    rcases eq_or_lt_of_le hd' with h4 | h4
    · have hsqrt : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2^2 by norm_num]
        exact Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)
      refine ⟨1, zero_lt_one, ?_⟩
      rw [h4, hsqrt, show (2 : ℝ) + 2 = 4 by norm_num]
      exact hfour 1
    · have hd0 : 0 ≤ d := zero_le_one.trans hd
      have hx : (Real.sqrt d / 2)^2 < 1 := by
        rw [div_pow, Real.sq_sqrt hd0, show (2 : ℝ)^2 = 4 by norm_num]
        exact (div_lt_one (by norm_num : (0 : ℝ) < 4)).mpr h4
      obtain ⟨he, hr⟩ := h.2.2 h1 h4
      obtain ⟨c, hc, hbalance⟩ := tune_exp hx he hr
      refine ⟨c, hc, ?_⟩
      rw [show 1 - (2 + Real.sqrt d)/2 = -(Real.sqrt d/2) by ring]
      exact candidate_neg_zero_of_balance hbalance
  obtain ⟨c, hc, hlastzero⟩ := hlast
  refine ⟨eParam a, u, v, w, z, c, h.1, hc, ?_⟩
  intro s hs
  simp only [radii, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply hzero
    exact Or.inr (Or.inl (by norm_num))
  · apply hzero
    exact Or.inl (by norm_num)
  · apply hzero
    exact Or.inr (Or.inl (by norm_num))
  · exact hfour c
  · apply hzero
    refine Or.inr (Or.inr ?_)
    calc
      4 * (1 - (2 - Real.sqrt a)/2)^2 = (Real.sqrt a)^2 := by ring
      _ = a := Real.sq_sqrt ha
  · apply hzero
    refine Or.inr (Or.inr ?_)
    calc
      4 * (1 - (2 + Real.sqrt a)/2)^2 = (Real.sqrt a)^2 := by ring
      _ = a := Real.sq_sqrt ha
  · exact hlastzero

end ShellRigidity
