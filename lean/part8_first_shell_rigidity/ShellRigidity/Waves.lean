-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Spatial
public import ShellRigidity.Transport

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell MeasureTheory Filter FourierTransform
open scoped Classical InnerProductSpace Topology ENNReal SchwartzMap

/-! # Finite plane waves and the kernel quadratic form -/

structure Waves where
  n : ℕ
  u : Fin n → E4
  c : Fin n → ℂ
  unit : ∀ i, ‖u i‖ = 1

def Waves.amplitude (w : Waves) (p : E4) (i : Fin w.n) := w.c i * phase (w.u i) p
def Waves.value (w : Waves) (p : E4) := ∑ i, w.amplitude p i

def Waves.power (w : Waves) (d : E4) (m : ℕ) (p : E4) : ℂ :=
  ∑ i, w.amplitude p i * (⟪w.u i,d⟫_ℝ : ℂ) ^ m

def Waves.zonal (w : Waves) (d : E4) (j : ℕ) (p : E4) : ℂ :=
  ∑ i, w.amplitude p i * (cheb j ⟪w.u i,d⟫_ℝ : ℂ)

def waveForm {ι : Type} [Fintype ι] (h : ℝ → ℝ) (u : ι → E4) (c : ι → ℂ) : ℝ :=
  (∑ i, ∑ k, star (c i) * c k * (h ⟪u i,u k⟫_ℝ : ℂ)).re

def quadratic (B : 𝓢(E4, ℂ)) (F : E4 → ℂ) (p : E4) : ℝ :=
  ∫ z : E4, ((𝓕⁻ B) (z-p)).re * ‖F z‖ ^ 2 ∂volume

def waveApprox (f : Field) (w : ℕ → Waves) (C : ℝ) : Prop :=
  0 ≤ C ∧ (∀ n x, ‖(w n).value x‖ ≤ C * (1 + ‖x‖)^6) ∧
  (∀ x, Tendsto (fun n => (w n).value x) atTop (𝓝 (f x : ℂ)))

def WaveDensity : Prop :=
  ∀ (f : Field), mono f → temperate f → ∃ w C, waveApprox f w C

def PointRule (B : 𝓢(E4, ℂ)) : Prop :=
  ∀ (f : Field), mono f → temperate f → ∀ p : E4,
    f p ^ 2 ≤ quadratic B (fun x => f x) p ∧
      (quadratic B (fun x => f x) p = f p ^ 2 → ∀ x : E4, f (p+x) = f (p-x))

end ShellRigidity
