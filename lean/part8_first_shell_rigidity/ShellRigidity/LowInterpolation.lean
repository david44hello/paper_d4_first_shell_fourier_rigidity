-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Kernels
public import ShellRigidity.ChebIdentities
public import ShellRigidity.LowRatio

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

private def lowD (a x : ℝ) : ℝ :=
  x^2 + (a-8)*x + a^2 - 8*a + 20

private def lowQ (a x : ℝ) : ℝ :=
  lowD a x + x + a - 6

private theorem low_q_diff (a x : ℝ) :
    qPoly x - qPoly a = (x-a) * lowD a x := by
  unfold qPoly lowD
  ring

private theorem low_p_diff (a x : ℝ) :
    pPoly x - pPoly a = (x-a) * lowQ a x := by
  unfold pPoly lowQ lowD
  ring

private theorem low_poly_neg {a : ℝ} (ha' : a ≤ 1/2) :
    qPoly a < 0 ∧ pPoly a < 0 := by
  have hquad : 0 ≤ a^2 - 13/2*a + 43/4 := by
    linarith only [ha', sq_nonneg a]
  have hp : pPoly a < 0 := by
    calc
      pPoly a = -(5/8) - (1/2-a) * (a^2 - 13/2*a + 43/4) := by
        unfold pPoly
        ring
      _ ≤ -(5/8) := sub_le_self _ (mul_nonneg (sub_nonneg.mpr ha') hquad)
      _ < 0 := by norm_num
  have hq : qPoly a < 0 := by
    have hid : qPoly a = pPoly a - (a-3)^2 := by
      unfold qPoly pPoly
      ring
    rw [hid]
    exact lt_of_le_of_lt (sub_le_self _ (sq_nonneg _)) hp
  exact ⟨hq, hp⟩

private theorem low_coefficients {a : ℝ} (ha' : a ≤ 1/2) :
    valid (eParam a) ((1-pPoly a)*lowScale a) (-pPoly a*lowScale a)
      0 (lowScale a) ∧
    0 < eParam a ∧
    eParam a * (1-qPoly a) = 1 ∧
    lowScale a * (1-a) = 2 * (2-a) * eParam a := by
  obtain ⟨hq, hp⟩ := low_poly_neg ha'
  have hqpos : 0 < 1 - qPoly a := by linarith only [hq]
  have hppos : 0 < 2 - pPoly a := by linarith only [hp]
  have hqne : 1 - qPoly a ≠ 0 := hqpos.ne'
  have hpne : 2 - pPoly a ≠ 0 := hppos.ne'
  have hepos : 0 < eParam a := by
    unfold eParam
    exact div_pos one_pos hqpos
  have hspos : 0 < lowScale a := by
    unfold lowScale
    exact div_pos (by norm_num) hppos
  have he : eParam a * (1-qPoly a) = 1 := by
    unfold eParam
    exact div_mul_cancel₀ _ hqne
  have hs : lowScale a * (2-pPoly a) = 2 := by
    unfold lowScale
    exact div_mul_cancel₀ _ hpne
  refine ⟨?_, hepos, he, ?_⟩
  · have he1 : eParam a < 1 := by
      unfold eParam
      rw [div_lt_iff₀ hqpos]
      linarith only [hq]
    have hu : 0 < 1 - pPoly a := by linarith only [hp]
    refine ⟨hepos.le, he1, mul_pos hu hspos,
      mul_nonneg (neg_nonneg.mpr hp.le) hspos.le, le_rfl, hspos.le, ?_⟩
    calc
      _ = 6 * (lowScale a * (2-pPoly a)) := by ring
      _ = 12 := by rw [hs]; norm_num
  · calc
      lowScale a * (1-a) =
          lowScale a * (1-a) * (eParam a * (1-qPoly a)) := by
            rw [he, mul_one]
      _ = lowScale a * (2-pPoly a) * (2-a) * eParam a := by
            unfold pPoly qPoly
            ring
      _ = 2 * (2-a) * eParam a := by rw [hs]

private theorem low_even_factor {a : ℝ}
    (he : eParam a * (1-qPoly a) = 1) (t : ℝ) :
    evenPart (eParam a) t =
      eParam a * (4*t^2) * (4*t^2-1) * (4*t^2-a) * lowD a (4*t^2) := by
  have h (x : ℝ) :
      1 - eParam a + eParam a * qPoly x =
        eParam a * ((x-a) * lowD a x) := by
    calc
      _ = 1 - eParam a * (1-qPoly a) +
          eParam a * (qPoly x - qPoly a) := by ring
      _ = _ := by rw [he, sub_self, zero_add, low_q_diff]
  rw [even_id, h]
  ring

private theorem low_odd_factor (a t : ℝ) :
    lowOdd a t =
      lowScale a * (2*t) * (4*t^2-1) * (4*t^2-a) * lowQ a (4*t^2) := by
  rw [low_id, low_p_diff]
  ring

private theorem low_common_zeros {a : ℝ}
    (he : eParam a * (1-qPoly a) = 1) (t : ℝ)
    (ht : 4*t^2 = 0 ∨ 4*t^2 = 1 ∨ 4*t^2 = a) :
    evenPart (eParam a) t = 0 ∧ lowOdd a t = 0 := by
  rw [low_even_factor he, low_odd_factor]
  rcases ht with h | h | h
  · have hsq : t^2 = 0 := by linarith only [h]
    have ht0 : t = 0 := sq_eq_zero_iff.mp hsq
    simp [ht0]
  · simp [h]
  · simp [h]

private theorem low_comparison {a d : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1/2) (hd : 1 < d) (hd' : d ≤ 9/4)
    (hepos : 0 < eParam a)
    (he : eParam a * (1-qPoly a) = 1)
    (hscale : lowScale a * (1-a) = 2 * (2-a) * eParam a) :
    0 < evenPart (eParam a) (Real.sqrt d/2) ∧
      evenPart (eParam a) (Real.sqrt d/2) < lowOdd a (Real.sqrt d/2) := by
  let t : ℝ := Real.sqrt d / 2
  change 0 < evenPart (eParam a) t ∧ evenPart (eParam a) t < lowOdd a t
  have hd0 : 0 < d := zero_lt_one.trans hd
  have hsqrt : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have hsq : (Real.sqrt d)^2 = d := Real.sq_sqrt hd0.le
  have ht : 4*t^2 = d := by
    unfold t
    calc
      _ = (Real.sqrt d)^2 := by ring
      _ = d := hsq
  have h2t : 2*t = Real.sqrt d := by
    unfold t
    ring
  have hrect : 0 < lowD a d ∧
      Real.sqrt d * (1-a) * lowD a d < 2*(2-a)*lowQ a d :=
    first_rectangle ha ha' hd.le hd'
  obtain ⟨hD, hDQ⟩ := hrect
  have h1a : 0 < 1-a := by linarith only [ha']
  have hda : 0 < d-a := by linarith only [ha', hd]
  have hd1 : 0 < d-1 := sub_pos.mpr hd
  have hE : evenPart (eParam a) t =
      eParam a * d * (d-1) * (d-a) * lowD a d := by
    rw [low_even_factor he, ht]
  have hR : lowOdd a t =
      lowScale a * Real.sqrt d * (d-1) * (d-a) * lowQ a d := by
    rw [low_odd_factor, ht, h2t]
  have hEpos : 0 < evenPart (eParam a) t := by
    rw [hE]
    exact mul_pos (mul_pos (mul_pos (mul_pos hepos hd0) hd1) hda) hD
  have hden : 0 < Real.sqrt d * (1-a) * lowD a d :=
    mul_pos (mul_pos hsqrt h1a) hD
  have hEne : evenPart (eParam a) t ≠ 0 := hEpos.ne'
  have hdenne : Real.sqrt d * (1-a) * lowD a d ≠ 0 := hden.ne'
  have hratio :
      lowOdd a t / evenPart (eParam a) t =
        2*(2-a)*lowQ a d / (Real.sqrt d * (1-a) * lowD a d) := by
    apply mul_right_cancel₀ hEne
    rw [div_mul_cancel₀ _ hEne]
    apply mul_right_cancel₀ hdenne
    rw [mul_right_comm _ (evenPart (eParam a) t),
      div_mul_cancel₀ _ hdenne, hR, hE]
    calc
      _ = lowScale a * (1-a) * (Real.sqrt d)^2 * (d-1) * (d-a) *
          lowD a d * lowQ a d := by ring
      _ = _ := by
        rw [hscale, hsq]
        ring
  have hgt : 1 < lowOdd a t / evenPart (eParam a) t := by
    rw [hratio, lt_div_iff₀ hden, one_mul]
    exact hDQ
  rw [lt_div_iff₀ hEpos, one_mul] at hgt
  exact ⟨hEpos, hgt⟩

theorem low_interpolation {a d : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (hd : 1 ≤ d) (hd' : d ≤ 9/4) :
    interpolationData a d ((1-pPoly a)*lowScale a) (-pPoly a*lowScale a)
      0 (lowScale a) := by
  obtain ⟨hv, hepos, he, hscale⟩ := low_coefficients ha'
  refine ⟨hv, ?_, ?_⟩
  · intro t ht
    exact low_common_zeros he t ht
  · intro hd1 _
    exact low_comparison ha ha' hd1 hd' hepos he hscale

end ShellRigidity
