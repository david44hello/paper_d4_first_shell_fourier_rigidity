-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.SignSetup
public import ShellRigidity.MeanSigns
public import ShellRigidity.Amplitude
public import ShellRigidity.KissingSubset
public import ShellRigidity.KissingFull
public import ShellRigidity.DualSites
public import ShellRigidity.D4Gap

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap
open scoped InnerProductSpace

set_option autoImplicit false

theorem energy_or_rigid (hk : DLMK_Kissing4)
    (hbinary : ∀ {H ι : Type} [AddCommGroup H] [Fintype H] [Fintype ι]
      {x : H → ℝ} {l : ι → H}, MeanData x → goodCount x l → binaryConclusion x l)
    {X : CountingMeasure} (htb : X.TranslationBounded) (hx : X.UnitGap)
    (hmodel : HasSigns X) {V : Finset E4} {c : E4 → ℂ} {f : Field}
    (hb : band V c f) (hs : flatSites X f) :
    24 ≤ ∑ v ∈ V, ‖c v‖ ^ 2 ∧
      ((∑ v ∈ V, ‖c v‖ ^ 2) ≤ 24 → X.IsRigidD4) := by
  obtain ⟨H, κ, G, fH, fκ, ⟨M⟩⟩ := hmodel
  letI : AddCommGroup H := G
  letI : Fintype H := fH
  letI : Fintype κ := fκ
  have hΓ := mem_phaseGroup hs hb
  let u : ↥V → phaseGroup X := fun v => ⟨v.1, hΓ _ v.2⟩
  let l : ↥V → H := fun v => M.label (u v)
  let m : H → ℝ := fun b => ∑ k, M.prob k * M.sign b k
  let x : H → ℝ := fun b => |m b|
  have hm : MeanData x :=
    meanData_signs M.prob M.sign M.size M.twice M.nonneg M.total M.binary M.mult
  have hg : ∀ w : phaseGroup X, (w : E4) ≠ 0 → ‖(w : E4)‖ < 1 →
      x (M.label w) = 0 := by
    intro w hw hlt
    exact abs_eq_zero.mpr (M.gap w hw hlt)
  have hgood : goodCount x l := good_of_gap hk hm V hb.1 hΓ M.label hg
  have hbin : binaryConclusion x l := hbinary hm hgood
  let a : ↥V → ℂ := fun v => c v.1 * phase v.1 M.start
  let z : ↥V → ℂ := fun v => (m (l v) : ℂ)
  have hz : (∑ v, ‖z v‖ ^ 2) = ∑ v, x (l v) ^ 2 := by
    simp only [z, x, Complex.norm_real, Real.norm_eq_abs]
  have ha : (∑ v, ‖a v‖ ^ 2) = ∑ v ∈ V, ‖c v‖ ^ 2 := by
    rw [← Finset.sum_coe_sort V]
    simp only [a, phase, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hsite (p : E4) (hp : X.mult p ≠ 0) :
      ∑ v ∈ V, c v * phase v p = 24 := by
    rw [← hb.2.2 p, (hs p hp).1] <;> norm_num
  have hre (b : ℂ) (t : ℝ) : (b * (t : ℂ)).re = b.re * t := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hsample (k : κ) :
      (∑ v : ↥V, (a v).re * M.sign (l v) k) = 24 := by
    calc
      ∑ v : ↥V, (a v).re * M.sign (l v) k
          = (∑ v ∈ V, c v * phase v (M.point k)).re := by
            rw [Complex.re_sum, ← Finset.sum_coe_sort V]
            refine Finset.sum_congr rfl fun v _ => ?_
            have hp : phase v.1 (M.point k) =
                phase v.1 M.start * (M.sign (l v) k : ℂ) :=
              M.realization (u v) k
            rw [hp, ← mul_assoc]
            exact (hre (a v) (M.sign (l v) k)).symm
      _ = 24 := by
        rw [hsite (M.point k) (M.support k),
          show (24 : ℂ) = ((24 : ℝ) : ℂ) by norm_num, Complex.ofReal_re]
  have hav : (∑ v, (a v * star (z v)).re) = 24 := by
    calc
      ∑ v, (a v * star (z v)).re
          = ∑ v, (a v).re * (∑ k, M.prob k * M.sign (l v) k) := by
            simp only [z, Complex.star_def, Complex.conj_ofReal, hre, m]
      _ = ∑ k, M.prob k * (∑ v, (a v).re * M.sign (l v) k) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun v _ => ?_
        exact mul_left_comm _ _ _
      _ = 24 := by
        simp only [hsample, ← Finset.sum_mul, M.total, one_mul]
  obtain ⟨hlo, heq⟩ := recover_amplitudes a z (hz.le.trans hbin.1) hav
  refine ⟨hlo.trans ha.le, fun he => ?_⟩
  have haz : a = z := heq (ha.le.trans he)
  have hfull : fullGroup x l := by
    apply hbin.2
    rw [← hz, ← haz]
    exact hlo
  obtain ⟨hcard, O, hV⟩ := geometry_full hk hm V hb.1 hΓ M.label hg hfull
  exact checker_of_sites checkerboard_gap htb hx V hcard O hV c he hsite

end ShellRigidity

end

end
