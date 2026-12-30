-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Kernels
public import ShellRigidity.ChebIdentities
public import ShellRigidity.HighRatio

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

set_option autoImplicit false

private def highD (a x : ℝ) : ℝ :=
  x^2 + (a-8)*x + a^2 - 8*a + 20

private theorem high_q_sub (a x : ℝ) :
    qPoly x - qPoly a = (x-a) * highD a x := by
  unfold qPoly highD
  ring

private theorem high_q_denom (a : ℝ) :
    1 - qPoly a = (4-a) * (2-a)^2 := by
  unfold qPoly
  ring

private theorem high_denom_gt_one {a : ℝ} (ha : a ≤ 1) :
    1 < 1 - qPoly a := by
  rw [high_q_denom]
  have hs : 1 ≤ (2-a)^2 := by
    linarith only [ha, sq_nonneg (1-a)]
  calc
    (1 : ℝ) < 4-a := by linarith
    _ = (4-a) * 1 := (mul_one _).symm
    _ ≤ (4-a) * (2-a)^2 :=
      mul_le_mul_of_nonneg_left hs (by linarith)

private theorem high_param_pos {a : ℝ} (ha : a ≤ 1) :
    0 < eParam a := by
  unfold eParam
  exact div_pos zero_lt_one (lt_trans zero_lt_one (high_denom_gt_one ha))

private theorem high_param_mul {a : ℝ} (ha : a ≤ 1) :
    eParam a * (1 - qPoly a) = 1 := by
  have h : 0 < 1 - qPoly a :=
    lt_trans zero_lt_one (high_denom_gt_one ha)
  unfold eParam
  exact div_mul_cancel₀ _ h.ne'

private theorem high_scale_mul {a : ℝ} (ha : a ≤ 1) :
    highScale a * (4-a) = 2 := by
  have h : 0 < 4-a := by linarith
  unfold highScale
  exact div_mul_cancel₀ _ h.ne'

private theorem high_scale_eq {a : ℝ} (ha : a ≤ 1) :
    highScale a = eParam a * (2 * (2-a)^2) := by
  have he := high_param_mul ha
  rw [high_q_denom] at he
  calc
    highScale a = highScale a * (eParam a * ((4-a) * (2-a)^2)) := by
      rw [he, mul_one]
    _ = eParam a * ((highScale a * (4-a)) * (2-a)^2) := by ring
    _ = eParam a * (2 * (2-a)^2) := by rw [high_scale_mul ha]

private theorem high_valid {a : ℝ} (ha : a ≤ 1) :
    valid (eParam a) ((3-a)*highScale a) ((3-a)*highScale a)
      (highScale a) 0 := by
  have hq := high_denom_gt_one ha
  have hq0 : 0 < 1 - qPoly a := lt_trans zero_lt_one hq
  have he : eParam a < 1 := by
    unfold eParam
    rw [div_lt_iff₀ hq0, one_mul]
    exact hq
  have hs : 0 < highScale a := by
    unfold highScale
    exact div_pos (by norm_num) (by linarith)
  have hu : 0 < (3-a) * highScale a :=
    mul_pos (by linarith) hs
  refine ⟨(high_param_pos ha).le, he, hu, hu.le, hs.le, le_rfl, ?_⟩
  calc
    _ = 6 * (highScale a * (4-a)) := by ring
    _ = 12 := by
      rw [high_scale_mul ha]
      norm_num

private def highCommon (a t : ℝ) : ℝ :=
  eParam a * (2*t) * (4*t^2-1) * (4*t^2-a)

private theorem high_even_factor {a : ℝ} (ha : a ≤ 1) (t : ℝ) :
    evenPart (eParam a) t =
      highCommon a t * ((2*t) * highD a (4*t^2)) := by
  have h (x : ℝ) :
      1 - eParam a + eParam a * qPoly x =
        eParam a * ((x-a) * highD a x) := by
    calc
      _ = eParam a * (1 - qPoly a) - eParam a + eParam a * qPoly x := by
        rw [high_param_mul ha]
      _ = eParam a * (qPoly x - qPoly a) := by ring
      _ = eParam a * ((x-a) * highD a x) := by rw [high_q_sub]
  rw [even_id, h (4*t^2)]
  unfold highCommon
  ring

private theorem high_odd_factor {a : ℝ} (ha : a ≤ 1) (t : ℝ) :
    highOdd a t = highCommon a t * (2 * (2-a)^2) := by
  rw [high_id, high_scale_eq ha]
  unfold highCommon
  ring

private theorem high_zeros {a : ℝ} (ha : a ≤ 1) (t : ℝ)
    (ht : 4*t^2 = 0 ∨ 4*t^2 = 1 ∨ 4*t^2 = a) :
    evenPart (eParam a) t = 0 ∧ highOdd a t = 0 := by
  have hc : highCommon a t = 0 := by
    unfold highCommon
    rcases ht with h | h | h
    · have ht0 : t = 0 := sq_eq_zero_iff.mp (by linarith only [h])
      simp [ht0]
    · simp [h]
    · simp [h]
  constructor
  · rw [high_even_factor ha, hc, zero_mul]
  · rw [high_odd_factor ha, hc, zero_mul]

private theorem high_comparison {a d : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hd : 7/2 ≤ d) (hd1 : 1 < d) (hd4 : d < 4) :
    0 < evenPart (eParam a) (Real.sqrt d/2) ∧
      evenPart (eParam a) (Real.sqrt d/2) < highOdd a (Real.sqrt d/2) := by
  have hd0 : 0 < d := lt_trans zero_lt_one hd1
  have hr : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have hx : 4 * (Real.sqrt d/2)^2 = d := by
    rw [div_pow, Real.sq_sqrt hd0.le]
    ring
  have ht : 2 * (Real.sqrt d/2) = Real.sqrt d := by ring
  have hc : 0 < highCommon a (Real.sqrt d/2) := by
    unfold highCommon
    rw [hx, ht]
    exact mul_pos
      (mul_pos (mul_pos (high_param_pos ha') hr) (sub_pos.mpr hd1))
      (sub_pos.mpr (lt_of_le_of_lt ha' hd1))
  have hD : 0 < highD a d ∧ Real.sqrt d * highD a d < 2 * (2-a)^2 :=
    second_rectangle ha ha' hd hd4
  rw [high_even_factor ha', high_odd_factor ha', hx, ht]
  exact ⟨mul_pos hc (mul_pos hr hD.1), mul_lt_mul_of_pos_left hD.2 hc⟩

theorem high_interpolation {a d : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hd : 7/2 ≤ d) (hd' : d ≤ 4) :
    interpolationData a d ((3-a)*highScale a) ((3-a)*highScale a)
      (highScale a) 0 := by
  clear hd'
  exact ⟨high_valid ha', high_zeros ha', high_comparison ha ha' hd⟩

end ShellRigidity
