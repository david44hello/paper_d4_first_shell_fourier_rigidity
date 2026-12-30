-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Weak

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell Real MeasureTheory Filter
open FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap
open scoped InnerProductSpace

set_option autoImplicit false

theorem off_divide {k : Test} (hc : HasCompactSupport k)
    (hz : ∀ᶠ u in 𝓝ˢ (Metric.sphere (0 : E4) 1), k u = 0) :
    ∃ g : Test, ∀ u, k u = (1 - (‖u‖ : ℂ) ^ 2) * g u := by
  let d : E4 → ℂ := fun u => 1 - (‖u‖ : ℂ) ^ 2
  let q : E4 → ℂ := fun u => k u / d u
  have hd : ContDiff ℝ (⊤ : ℕ∞) d := by
    simp only [d, ← Complex.ofReal_pow]
    exact contDiff_const.sub
      (Complex.ofRealCLM.contDiff.comp (Function.hasTemperateGrowth_norm_sq E4).1)
  have hzero (u : E4) (hu : d u = 0) : ∀ᶠ v in 𝓝 u, k v = 0 := by
    have hs : u ∈ Metric.sphere (0 : E4) 1 := by
      rw [Metric.mem_sphere, dist_zero_right]
      apply (sq_eq_sq₀ (norm_nonneg u) zero_le_one).mp
      apply Complex.ofReal_injective
      rw [one_pow, Complex.ofReal_pow, Complex.ofReal_one]
      exact (sub_eq_zero.mp hu).symm
    exact mem_nhdsSet_iff_forall.mp hz u hs
  have hqc : HasCompactSupport q := by
    simp only [q, div_eq_mul_inv]
    exact hc.mul_right
  have hqd : ContDiff ℝ (⊤ : ℕ∞) q := by
    refine contDiff_iff_contDiffAt.mpr fun u => ?_
    by_cases hu : d u = 0
    · have he : q =ᶠ[𝓝 u] (fun _ => (0 : ℂ)) := by
        filter_upwards [hzero u hu] with v hv
        simp only [q, hv, zero_div]
      exact contDiffAt_const.congr_of_eventuallyEq he
    · simp only [q, div_eq_mul_inv]
      exact k.smooth'.contDiffAt.mul (hd.contDiffAt.inv hu)
  refine ⟨hqc.toSchwartzMap hqd, ?_⟩
  intro u
  change k u = d u * (k u / d u)
  by_cases hu : d u = 0
  · rw [(hzero u hu).self_of_nhds, zero_div, mul_zero]
  · rw [mul_comm, div_mul_cancel₀ _ hu]

theorem translated_fourier {g : Test} (x y : E4) :
    (𝓕 (translated g x)) y = (𝓕 g) (y - x) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  have hp : -2 * Real.pi * ⟪u, y - x⟫_ℝ =
      -2 * Real.pi * ⟪u, y⟫_ℝ + 2 * Real.pi * ⟪u, x⟫_ℝ := by
    rw [inner_sub_right]
    ring
  simp only [translated, phase, smul_eq_mul, hp, Complex.ofReal_add,
    add_mul, Complex.exp_add]
  ring

end ShellRigidity
