-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Weak
public import ShellRigidity.ApproxDefs
public import ShellRigidity.AnnularChoice
public import ShellRigidity.TestPairing
public import ShellRigidity.DivideOff
public import ShellRigidity.DivideExtended
public import ShellRigidity.DilateKernel
public import ShellRigidity.ApproxLimit
public import ShellRigidity.SpecEquality
public import ShellRigidity.TruncWaves
public import ShellRigidity.TailLimit
public import ShellRigidity.FiniteNet

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap
open scoped InnerProductSpace

set_option autoImplicit false

theorem wave_approx_of_bound {χ : Test} (hχ : annular χ) (hb : annularBound χ)
    {f : Field} (ht : temperate f) (hs : sphereEq f) :
    ∃ w C, waveApprox f w C := by
  obtain ⟨⟨C, hC, htail⟩, hlim⟩ := trunc_limit hχ hb ht
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by
    dsimp only [ε]
    positivity
  have hstep (n : ℕ) : ∃ w : Waves, ∀ x : E4,
      ‖w.value x - spectralTail n f (lifted χ x)‖ ≤ ε n * ‖x‖ := by
    obtain ⟨b, hi, hzero, heq⟩ := trunc_waves hχ n f
    obtain ⟨w, hw⟩ := wave_net hi hzero (hε n)
    refine ⟨w, fun x => ?_⟩
    rw [heq x]
    exact hw x
  choose w hw using hstep
  refine ⟨w, C + 1, by positivity, ?_, ?_⟩
  · intro n x
    have hε₁ : ε n ≤ 1 := by
      dsimp only [ε]
      rw [div_le_one (by positivity)]
      exact le_add_of_nonneg_left (Nat.cast_nonneg n)
    have herr : ε n * ‖x‖ ≤ (1 + ‖x‖) ^ 6 := by
      calc
        ε n * ‖x‖ ≤ ‖x‖ := mul_le_of_le_one_left (norm_nonneg x) hε₁
        _ ≤ 1 + ‖x‖ := le_add_of_nonneg_left zero_le_one
        _ ≤ (1 + ‖x‖) ^ 6 :=
          le_self_pow₀ (le_add_of_nonneg_right (norm_nonneg x)) (by norm_num)
    let z := spectralTail n f (lifted χ x)
    calc
      ‖(w n).value x‖ ≤ ‖(w n).value x - z‖ + ‖z‖ := by
        simpa only [sub_add_cancel] using norm_add_le ((w n).value x - z) z
      _ ≤ (1 + ‖x‖) ^ 6 + C * (1 + ‖x‖) ^ 6 :=
        add_le_add ((hw n x).trans herr) (htail n x)
      _ = (C + 1) * (1 + ‖x‖) ^ 6 := by
        rw [add_mul, one_mul]
        exact add_comm _ _
  · intro x
    have hεlim : Tendsto ε atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hsmall : Tendsto (fun n => ε n * ‖x‖) atTop (𝓝 0) := by
      simpa only [zero_mul] using hεlim.mul_const ‖x‖
    have herr : Tendsto
        (fun n => (w n).value x - spectralTail n f (lifted χ x))
        atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      exact squeeze_zero (fun n => norm_nonneg _) (fun n => hw n x) hsmall
    have hsum := herr.add (hlim x)
    rw [zero_add, spec_lifted ht hs hχ x] at hsum
    exact hsum.congr' (Eventually.of_forall fun n => sub_add_cancel _ _)

end ShellRigidity

end

end
