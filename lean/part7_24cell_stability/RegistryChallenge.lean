-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Tactic

/-! # The regular 24-cell, Fourier pairs, and diffraction limits
Version 1.00. Definitions and comparison statements for the two theorems.
-/

@[expose] public section
open MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace FourierTransform ENNReal Topology
noncomputable section
namespace Cell

abbrev X := EuclideanSpace ℝ (Fin 4)
def rho : ℝ := 1 / 2
def L : Set X := {x | (∀ i, ∃ n : ℤ, x i = n) ∧ ∃ m : ℤ, ∑ i, x i = 2 * (m : ℝ)}
def dual : Set X := {x | (∀ i, ∃ n : ℤ, x i = n) ∨ (∀ i, ∃ n : ℤ, x i = (n : ℝ) + 1/2)}
def U : Set X := {x | x ∈ dual ∧ ‖x‖ = 1}
def V : Set X := {x | (∀ i, |x i| ≤ 1/2) ∧ ∑ i, |x i| ≤ 1}
def h (ξ : X) : ℝ := volume.real {x | x ∈ V ∧ x - ξ ∈ V} / rho
def E (ν : Measure X) : ℝ := ∫ ξ, h ξ ∂(ν - Measure.dirac 0)
def dev (D : ℝ) (S : Set X) (μ : Measure X) : ℝ :=
  ∫ z in closedBall (0 : X) D, (infDist z S)^2 ∂μ
def loss (D : ℝ) (γ ν : Measure X) : ℝ :=
  γ.real {0} + ν.real {0} - 2 + dev D L γ + dev D dual ν
def comb (S : Set X) : Measure X := Measure.count.restrict S
def TB (μ : Measure X) : Prop :=
  ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ a : X, μ (closedBall a 1) ≤ M
def FourierPair (γ ν : Measure X) : Prop :=
  ∀ f : SchwartzMap X ℂ, (∫ x, 𝓕 f x ∂γ) = (rho : ℂ) * ∫ x, f x ∂ν
structure Pair (γ ν : Measure X) : Prop where
  tbγ : TB γ
  tbν : TB ν
  fourier : FourierPair γ ν
  originγ : Measure.dirac 0 ≤ γ
  originν : Measure.dirac 0 ≤ ν
def Stability : Prop := ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧
  ∀ γ ν : Measure X, Pair γ ν → loss D γ ν ≤ C * E ν

open MeasureTheory Metric Filter Set FourierTransform
open scoped ENNReal Topology RealInnerProductSpace Classical

/-- For positive translation-bounded Fourier pairs with scale one half and both origin
masses at least one, zero excess characterizes the unweighted checkerboard pair. -/
def EqualityCase : Prop := ∀ γ ν : Measure X, Pair γ ν →
  (E ν = 0 ↔ γ = comb L ∧ ν = comb dual)

/-- Sharpness is tested at arbitrarily small, strictly positive excess. -/
def SharpAt (D : ℝ) : Prop := ∃ c : ℝ, 0 < c ∧ ∀ b : ℝ, 0 < b →
  ∃ γ ν : Measure X, Pair γ ν ∧ 0 < E ν ∧ E ν < b ∧ c * E ν ≤ loss D γ ν

def TheoremOne : Prop :=
  Stability ∧ EqualityCase ∧ ∀ D : ℝ, Real.sqrt 2 ≤ D → SharpAt D

/-- A bounded count per unit ball handles coincident occurrences. -/
def Counting (μ : Measure X) : Prop :=
  TB μ ∧ ∃ (I : Type) (_ : Countable I) (p : I → X), μ = Measure.sum (fun i => Measure.dirac (p i))

def IsCheckerboard (μ : Measure X) : Prop :=
  ∃ F : X ≃ᵢ X, μ = (comb L).map F

def TestsIn (s : Set X) (f : SchwartzMap X ℂ) : Prop :=
  HasCompactSupport f ∧ tsupport f ⊆ s

def Gap (μ : Measure X) : Prop :=
  ∀ f : SchwartzMap X ℂ, TestsIn (ball 0 1) f →
    (∫ x, 𝓕 f x ∂μ) = (rho : ℂ) * f 0

def Silent (μ : Measure X) (s : Set X) : Prop :=
  ∀ f : SchwartzMap X ℂ, TestsIn s f → (∫ x, 𝓕 f x ∂μ) = 0

/-- All open frequency sets on which the distribution vanishes are null. -/
def SupportConclusion (μ ν : Measure X) : Prop :=
  ∀ s : Set X, IsOpen s → Silent μ s → ν s = 0

def vol (r : ℝ) : ℝ := volume.real (closedBall (0 : X) r)
def Density (μ : Measure X) (a : ℕ → X) (R : ℕ → ℝ) : Prop :=
  Tendsto (fun j => μ.real (closedBall (a j) (R j)) / vol (R j)) atTop (𝓝 rho)

/-- Normalized difference measure in a ball of positive radius.
For nonpositive radii the scalar factor is zero by convention. -/
def autocorr (μ : Measure X) (a : X) (r : ℝ) : Measure X :=
  let m := μ.restrict (closedBall a r)
  ENNReal.ofReal (rho * vol r)⁻¹ • (m.prod m).map (fun p => p.1 - p.2)

def Limit (μ : Measure X) (a : ℕ → X) (R : ℕ → ℝ) (γ : Measure X) : Prop :=
  IsFiniteMeasureOnCompacts γ ∧ ∀ f : X → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun j => ∫ x, f x ∂autocorr μ (a j) (R j)) atTop (𝓝 (∫ x, f x ∂γ))

def Diffraction (μ γ ν : Measure X) : Prop :=
  (∃ (a : ℕ → X) (R : ℕ → ℝ), Tendsto R atTop atTop ∧ Density μ a R ∧ Limit μ a R γ) ∧
  IsFiniteMeasureOnCompacts ν ∧ FourierPair γ ν

def ClusterExistence : Prop := ∀ (μ : Measure X), Counting μ →
  ∀ (a : ℕ → X) (R : ℕ → ℝ), Tendsto R atTop atTop → Density μ a R →
    ∃ (σ : ℕ → ℕ) (γ : Measure X), StrictMono σ ∧ Limit μ (a ∘ σ) (R ∘ σ) γ

def DiffractionExistence : Prop := ∀ (μ : Measure X), Counting μ →
  ∀ (a : ℕ → X) (R : ℕ → ℝ), Tendsto R atTop atTop → Density μ a R →
  ∀ γ : Measure X, Limit μ a R γ → ∃ ν : Measure X, Pair γ ν

def PairAndSupport : Prop := ∀ μ γ ν : Measure X, Counting μ → Diffraction μ γ ν →
  Pair γ ν ∧ SupportConclusion μ ν

def UniformDensity : Prop := ∀ (μ : Measure X), Counting μ → Gap μ →
  ∀ (a : ℕ → X) (R : ℕ → ℝ), Tendsto R atTop atTop → Density μ a R

abbrev Orientation := X ≃ₗᵢ[ℝ] X
def region (O : Orientation) (η : ℝ) : Set X :=
  {ξ | 1 ≤ ‖ξ‖ ∧ ∀ u ∈ U, ⟪ξ, O u⟫ ≤ 1 - η}

/-- At a site with 0 < e ≤ 1, both counts include the tagged
occurrence.
The lower bound excludes other points strictly closer, and the upper one requires
at least twenty-four other occurrences within the closed outer radius. -/
def Regular (μ : Measure X) (p : X) (e : ℝ) : Prop :=
  μ {x | dist x p ^ 2 < 2 - e} ≤ 1 ∧ 25 ≤ μ {x | dist x p ^ 2 ≤ 2 + e}

def RegularBall (μ : Measure X) (e r : ℝ) : Prop :=
  ∃ a : X, ∀ p ∈ closedBall a r, 0 < μ {p} → Regular μ p e

/-- Theorem 2 of Part II of *One regular ball forces global rigidity at a
Fourier gap in four dimensions*, version 3.00. The tolerance may be decreased. -/
def OneBall : Prop :=
  ∃ e r : ℝ, 0 < e ∧ e ≤ 1 ∧ 0 < r ∧
    ∀ μ : Measure X, Counting μ → Gap μ → RegularBall μ e r → IsCheckerboard μ

def MassTest (η : ℝ) : Prop := ∀ μ γ ν : Measure X, Counting μ → Gap μ →
  ¬ IsCheckerboard μ → Diffraction μ γ ν →
  ∀ O : Orientation, ENNReal.ofReal η ≤ ν (region O η)

def RigidityTest (η : ℝ) : Prop := ∀ μ : Measure X, Counting μ → Gap μ →
  ∀ O : Orientation, ∀ s : Set X, IsOpen s → region O η ⊆ s → Silent μ s → IsCheckerboard μ

def TheoremTwo : Prop :=
  ClusterExistence ∧ DiffractionExistence ∧ PairAndSupport ∧ UniformDensity ∧
  ∃ η : ℝ, 0 < η ∧ MassTest η ∧ RigidityTest η

def planeRotationCoords (θ : ℝ) (x : X) : X :=
  WithLp.toLp 2 ![Real.cos θ * x 0 - Real.sin θ * x 1,
    Real.sin θ * x 0 + Real.cos θ * x 1, x 2, x 3]

/-- Stability on every fixed positive radius for translation-bounded positive Fourier
pairs with both origin masses at least one, equality at zero excess, and sharpness. -/
theorem theorem_one : TheoremOne := by sorry

/-- Diffraction and rigidity for translation-bounded counting measures, given
the cited one-ball theorem. The mass test and rigidity use the open unit gap. -/
theorem theorem_two (regular : OneBall) : TheoremTwo := by sorry

/-- For translation-bounded counting measures, the limit assertions at density one
half and the support conclusion require no rigidity input. The gap implies density. -/
theorem diffraction_limits :
    ClusterExistence ∧ DiffractionExistence ∧ PairAndSupport ∧ UniformDensity := by sorry

/-- For all small positive angles up to 1/4 and all radii at least √2, the
rotated combs form a pair with positive excess and a quadratic deviation lower bound. -/
theorem rotated_sharpness {D θ : ℝ} (hD : Real.sqrt 2 ≤ D) (hθ : 0 < θ) (hsmall : θ ≤ 1/4) :
    let γ := (comb L).map (planeRotationCoords θ)
    let ν := (comb dual).map (planeRotationCoords θ)
    Pair γ ν ∧ 0 < E ν ∧ E ν ≤ 3072 * θ^2 ∧ θ^2 ≤ dev D L γ := by sorry

/-- The checkerboard and its dual meet every hypothesis of Theorem 1. -/
theorem lattice_pair : Pair (comb L) (comb dual) := by sorry

end Cell
