-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Order.LiminfLimsup
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Tactic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # Point laws, spherical multipliers and the three assertions -/

@[expose] public section
noncomputable section

namespace FirstShell

open Real MeasureTheory Filter FourierTransform
open scoped InnerProductSpace Matrix SchwartzMap Topology ENNReal Classical

/-! ## Euclidean 4-space and the checkerboard lattice D₄ -/

/-- Four-dimensional Euclidean space `ℝ⁴`. -/
abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- Embed an integer 4-vector into `ℝ⁴`. -/
def intVec (z : Fin 4 → ℤ) : E4 := WithLp.toLp 2 (fun i => (z i : ℝ))

/-- The four-dimensional checkerboard lattice `L = D₄ = {x ∈ ℤ⁴ : ∑ i, x_i ∈ 2ℤ}`, of density `1/2`. -/
def D4 : Set E4 :=
  {x | ∃ z : Fin 4 → ℤ, (∀ i, x i = (z i : ℝ)) ∧ Even (∑ i : Fin 4, z i)}

/-- The nonzero vectors of `D₄`. -/
def D4Nonzero : Set E4 := {v | v ∈ D4 ∧ v ≠ 0}

/-- The 24 roots of `D₄`: vectors `v ∈ D₄` with `‖v‖² = 2`. -/
def D4Roots : Set E4 := {v | v ∈ D4 ∧ ‖v‖ ^ 2 = 2}

/-- The dual lattice `L* = ℤ⁴ ∪ (ℤ + 1/2)⁴`, isometric to `D₄ / √2`. -/
def D4Dual : Set E4 :=
  {ξ | (∀ i : Fin 4, ∃ z : ℤ, ξ i = (z : ℝ)) ∨
       (∀ i : Fin 4, ∃ z : ℤ, ξ i = (z : ℝ) + 1 / 2)}

/-- The ordered Gaussian energy per site of `D₄`, `E_L(a) = ∑_{v ∈ D₄ \ {0}} e^{-a |v|²}`
for `a > 0`. -/
def energyD4 (a : ℝ) : ℝ :=
  ∑' v : D4Nonzero, Real.exp (-a * ‖(v : E4)‖ ^ 2)

/-! ## Locally finite counting measures on ℝ⁴ -/

/-- A locally finite counting measure on `ℝ⁴`, allowing integer multiplicities, represented by
its pointwise multiplicity function `mult : E4 → ℕ`. -/
@[ext]
structure CountingMeasure where
  mult : E4 → ℕ
  finite_support : ∀ r : ℝ, {x : E4 | ‖x‖ < r ∧ mult x ≠ 0}.Finite

namespace CountingMeasure

/-- The finite set of support points in the open ball `B(0, r)`. -/
def window (X : CountingMeasure) (r : ℝ) : Finset E4 :=
  (X.finite_support r).toFinset

/-- Total multiplicity of `X` in the open ball `B(c, r)`. -/
def ballCount (X : CountingMeasure) (c : E4) (r : ℝ) : ℕ :=
  ∑ x ∈ X.window (‖c‖ + r), if dist x c < r then X.mult x else 0

/-- Translate a counting measure `X` by `t ∈ ℝ⁴`, sending each site `p` to `p + t`. -/
def translate (t : E4) (X : CountingMeasure) : CountingMeasure where
  mult x := X.mult (x - t)
  finite_support r := by
    refine ((X.finite_support (r + ‖t‖)).image (fun y : E4 => y + t)).subset ?_
    intro x hx
    refine ⟨x - t, ⟨?_, hx.2⟩, sub_add_cancel x t⟩
    calc
      ‖x - t‖ ≤ ‖x‖ + ‖t‖ := norm_sub_le x t
      _ < r + ‖t‖ := by linarith [hx.1]

/-- Push a counting measure `X` forward by an orthogonal linear isometry `O : E4 ≃ₗᵢ[ℝ] E4`. -/
def pushIso (O : E4 ≃ₗᵢ[ℝ] E4) (X : CountingMeasure) : CountingMeasure where
  mult x := X.mult (O.symm x)
  finite_support r := by
    refine ((X.finite_support r).image O).subset ?_
    intro x hx
    refine ⟨O.symm x, ⟨?_, hx.2⟩, O.apply_symm_apply x⟩
    simpa [LinearIsometryEquiv.norm_map] using hx.1

/-- The checkerboard lattice `D₄` as a simple counting measure. -/
def d4 : CountingMeasure where
  mult x := if x ∈ D4 then 1 else 0
  finite_support r := by
    obtain ⟨N, hN⟩ := exists_nat_gt r
    let B : Finset (Fin 4 → ℤ) :=
      Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(N : ℤ)) (N : ℤ)
    refine (B.finite_toSet.image intVec).subset ?_
    intro x hx
    have hxD : x ∈ D4 := by
      by_contra h
      exact hx.2 (by simp [h])
    obtain ⟨z, hz, _⟩ := hxD
    refine ⟨z, ?_, ?_⟩
    · change z ∈ B
      refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
      have hi : |(z i : ℝ)| ≤ (N : ℝ) := by
        rw [← hz i, ← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le x i).trans (lt_trans hx.1 hN).le
      constructor
      · exact (Int.cast_le (R := ℝ)).mp (by simpa using (abs_le.mp hi).1)
      · exact (Int.cast_le (R := ℝ)).mp (by simpa using (abs_le.mp hi).2)
    · ext i
      exact (hz i).symm

/-- `X` is a translate of the oriented checkerboard `O(D₄)`. -/
def IsOrientedD4 (O : E4 ≃ₗᵢ[ℝ] E4) (X : CountingMeasure) : Prop :=
  ∃ t : E4, X = translate t (pushIso O d4)

/-- `X` is a rigid copy (isometric image) of `D₄`. -/
def IsRigidD4 (X : CountingMeasure) : Prop :=
  ∃ O : E4 ≃ₗᵢ[ℝ] E4, IsOrientedD4 O X

/-- `X` is simple if every point has multiplicity at most `1`. -/
def Simple (X : CountingMeasure) : Prop :=
  ∀ x : E4, X.mult x ≤ 1

/-- Translation boundedness: a uniform upper bound on the mass of all unit balls. -/
def TranslationBounded (X : CountingMeasure) : Prop :=
  ∃ C : ℕ, ∀ t : E4, X.ballCount t 1 ≤ C

/-- The open unit Fourier gap at density `1/2`: `X̂ = (1/2) δ₀` on the open unit ball `B(0, 1)`
under the cycle Fourier convention `𝓕 f(x) = ∫ e^{-2π i x·ξ} f(ξ) dξ`. -/
def UnitGap (X : CountingMeasure) : Prop :=
  ∀ f : 𝓢(E4, ℂ), HasCompactSupport f → tsupport f ⊆ Metric.ball (0 : E4) 1 →
    HasSum (fun x : E4 => (X.mult x : ℂ) * (𝓕 f) x) ((1 / 2 : ℂ) * f 0)

/-- Asymptotic centered density `1/2` in centered Euclidean balls `B_R`. -/
def HalfDensity (X : CountingMeasure) : Prop :=
  Tendsto (fun r : ℝ => (X.ballCount 0 r : ℝ) / volume.real (Metric.ball (0 : E4) r))
    atTop (𝓝 (1 / 2))

/-- Finite-window ordered-pair Gaussian sum per occurrence in `B_r`, allowing multiplicities
(distinct occurrences at `x` contribute `m(x)(m(x) - 1) · e^0`). Empty windows give zero. -/
def finiteGaussianEnergy (X : CountingMeasure) (a r : ℝ) : ℝ :=
  ((X.ballCount 0 r : ℝ)⁻¹) *
    ∑ x ∈ X.window r,
      ((X.mult x : ℝ) * ((X.mult x : ℝ) - 1) +
        ∑ y ∈ (X.window r).erase x,
          (X.mult x : ℝ) * (X.mult y : ℝ) * Real.exp (-a * ‖x - y‖ ^ 2))

/-- Lower limiting ordered-pair Gaussian energy per occurrence in centered balls `B_R` as `R → ∞`. -/
def gaussianEnergy (X : CountingMeasure) (a : ℝ) : ℝ≥0∞ :=
  liminf (fun r : ℝ => ENNReal.ofReal (X.finiteGaussianEnergy a r)) atTop

/-- Pairing of `X` against `f` when summable, in particular for compactly supported tests. -/
def testEval (f : E4 → ℝ) (X : CountingMeasure) : ℝ :=
  ∑' x : E4, (X.mult x : ℝ) * f x

/-- The vague topology on `CountingMeasure`, induced by evaluation on all continuous compactly
supported functions `f : E4 → ℝ`. -/
instance instTopologicalSpace : TopologicalSpace CountingMeasure :=
  TopologicalSpace.induced
    (fun X (f : {f : E4 → ℝ // Continuous f ∧ HasCompactSupport f}) => testEval f.1 X)
    Pi.topologicalSpace

/-- The Borel σ-algebra generated by the vague topology on `CountingMeasure`. -/
instance instMeasurableSpace : MeasurableSpace CountingMeasure :=
  borel CountingMeasure

instance instBorelSpace : BorelSpace CountingMeasure := ⟨rfl⟩

end CountingMeasure

/-! ## Stationary unit-gap laws, mean autocorrelation γ, and normalized diffraction η -/

/-- The half-open unit cube `[0, 1)⁴` in `ℝ⁴`. -/
def unitCube : Set E4 :=
  {x : E4 | ∀ i : Fin 4, 0 ≤ x i ∧ x i < 1}

/-- The pair-difference counting measure of `X` with first endpoint restricted to `[0, 1)⁴`,
including self-differences `p - p = 0`. -/
def pairDiffMeasure (X : CountingMeasure) : Measure E4 :=
  Measure.sum fun p : {x : E4 // x ∈ unitCube ∧ X.mult x ≠ 0} =>
    (X.mult p.1 : ℝ≥0∞) •
      Measure.sum fun q : {y : E4 // X.mult y ≠ 0} =>
        (X.mult q.1 : ℝ≥0∞) • Measure.dirac (p.1 - q.1)

/-- The mean autocorrelation measure `γ` of a law `P` on `CountingMeasure`, defined by
`γ(A) = E ∑_{p ∈ X ∩ [0,1)⁴} ∑_{q ∈ X} 1_A(p - q)` (including self-terms). -/
def autocorr (P : Measure CountingMeasure) : Measure E4 :=
  P.bind pairDiffMeasure

/-- A stationary unit-gap law: a Borel probability measure `P` on `CountingMeasure`,
invariant under all physical translations `translate t`, and concentrated on translation-bounded
counting measures with the open unit Fourier gap at density `1/2`. -/
def StationaryUnitGapLaw (P : Measure CountingMeasure) : Prop :=
  IsProbabilityMeasure P ∧
    (∀ᵐ X ∂P, X.TranslationBounded ∧ X.UnitGap) ∧
    (∀ t : E4, P.map (CountingMeasure.translate t) = P)

/-- `η` is the normalized diffraction measure `η = γ̂ / ρ² = 4 γ̂` of `P`, characterized as a
positive tempered Borel measure by `∫ f dη = 4 ∫ (𝓕 f) dγ` for all Schwartz tests `f`. -/
def IsDiffraction (P : Measure CountingMeasure) (η : Measure E4) : Prop :=
  ∀ f : 𝓢(E4, ℂ),
    Integrable f η ∧
    Integrable (fun x : E4 => (𝓕 f) x) (autocorr P) ∧
    ∫ ξ : E4, f ξ ∂η = 4 * ∫ x : E4, (𝓕 f) x ∂(autocorr P)

/-- **Geometric input (de Laat, Leijenhorst & de Muinck Keizer, Optimality and uniqueness of the D4 root system, Theorem 5.3, 2024, arXiv:2404.18794v2):**
Uniqueness of the 24-point kissing configuration in `ℝ⁴` up to `O(4)`. Every set of 24 unit
vectors in `ℝ⁴` with mutual distance at least `1` is orthogonally equivalent to the normalized
`D₄` root system `(1 / √2) R`. -/
def DLMK_Kissing24 : Prop :=
  ∀ S : Finset E4, S.card = 24 →
    (∀ u ∈ S, ‖u‖ = 1) →
    (∀ u ∈ S, ∀ v ∈ S, u ≠ v → 1 ≤ ‖u - v‖) →
    ∃ O : E4 ≃ₗᵢ[ℝ] E4,
      (S : Set E4) = (fun r => O ((1 / Real.sqrt 2 : ℝ) • r)) '' D4Roots

end FirstShell

namespace ShellRigidity

open FirstShell MeasureTheory Filter FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

/-! # Squared radii, laws and spectral multipliers -/

def rectangle (a d : ℝ) : Prop :=
  (0 ≤ a ∧ a ≤ 1/2 ∧ 1 ≤ d ∧ d ≤ 9/4) ∨ (0 ≤ a ∧ a ≤ 1 ∧ 7/2 ≤ d ∧ d ≤ 4)

def radii (a d : ℝ) : Set ℝ :=
  {1, 2, 3, 4, 2 - Real.sqrt a, 2 + Real.sqrt a, 2 + Real.sqrt d}

def prescribed (A : Set ℝ) : Prop :=
  A = {1, 3/2, 2, 5/2, 3, 7/2, 4} ∨
  (∃ b : ℝ, b ∈ Set.Icc (1:ℝ) 4 ∧ A = {1, 2, 3, 4, b}) ∨
  (∃ a d : ℝ, rectangle a d ∧ A = radii a d)

def restrictedRadii (η : Measure E4) (A : Set ℝ) : Prop :=
  ∀ᵐ ξ ∂η, ‖ξ‖ ^ 2 ∈ Set.Icc (1:ℝ) 4 → ‖ξ‖ ^ 2 ∈ A

def shellMass (η : Measure E4) : ℝ := η.real (Metric.sphere (0 : E4) 1)

def defect (A : Set ℝ) (ξ : E4) : ℝ :=
  if ‖ξ‖ ^ 2 ∈ Set.Icc (1:ℝ) 4 then (Metric.infDist (‖ξ‖ ^ 2) A) ^ 2 else 0

def excess (η : Measure E4) (A : Set ℝ) : ℝ := ∫ ξ, defect A ξ ∂η

def checkerboards (P : Measure CountingMeasure) : Prop := ∀ᵐ X ∂P, X.IsRigidD4

def nonChecker (P : Measure CountingMeasure) : Prop := ∀ᵐ X ∂P, ¬ X.IsRigidD4

def cheb (j : ℕ) (t : ℝ) : ℝ := (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval t

def coeffSigns (a : ℕ → ℝ) : Prop :=
  a 0 = 1 ∧ (∀ j, 0 ≤ a j) ∧ 0 < a 2 ∧ 0 < a 4 ∧ ∀ j, Odd j → 0 < a j

def expansion (a : ℕ → ℝ) (h : ℝ → ℝ) : Prop :=
  ∀ k : ℕ, TendstoUniformlyOn
    (fun n : ℕ => iteratedDeriv k (fun t : ℝ => ∑ j ∈ Finset.range n, a j * cheb j t))
    (iteratedDeriv k h) atTop (Set.Icc (-1:ℝ) 1)

def admissible (h : ℝ → ℝ) : Prop :=
  (∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ t : ℝ, g t = (h t : ℂ)) ∧ h 1 = 24 ∧
    ∃ a : ℕ → ℝ, coeffSigns a ∧ expansion a h

def multiplier (h : ℝ → ℝ) (B : 𝓢(E4, ℂ)) : Prop :=
  HasCompactSupport B ∧ (∀ ξ, (B ξ).im = 0) ∧
  (∀ ξ ζ, ‖ξ‖ = ‖ζ‖ → B ξ = B ζ) ∧
  ∀ᶠ ξ in 𝓝ˢ (Metric.closedBall (0:E4) 2), B ξ = (h (1 - ‖ξ‖ ^ 2 / 2) : ℂ)

/-- Sample the real part of the inverse transform against the doubled counting measure. -/
def filtered (B : 𝓢(E4, ℂ)) (X : CountingMeasure) (x : E4) : ℝ :=
  ∑' p : E4, 2 * (X.mult p : ℝ) * ((𝓕⁻ B) (x-p)).re

abbrev Field := C(E4, ℝ)
abbrev Sample := CountingMeasure × Field

def mono (f : Field) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) f ∧ ∀ x : E4,
    (∑ i : Fin 4, iteratedFDeriv ℝ 2 f x (fun _ => EuclideanSpace.single i (1:ℝ))) +
      4 * Real.pi ^ 2 * f x = 0

def shift (t : E4) (ω : Sample) : Sample :=
  (CountingMeasure.translate t ω.1, ⟨fun x => ω.2 (x-t), by fun_prop⟩)

def joint (P : Measure CountingMeasure) (J : Measure Sample) : Prop :=
  IsProbabilityMeasure J ∧ J.map Prod.fst = P ∧
    (∀ t, J.map (shift t) = J) ∧ ∀ᵐ ω ∂J, mono ω.2

def site (ω : Sample) : ℝ :=
  ∑' p : E4, if p ∈ unitCube then 2 * (ω.1.mult p : ℝ) * ω.2 p else 0

def meanSite (J : Measure Sample) : ℝ := ∫ ω, site ω ∂J

def moment (J : Measure Sample) : ℝ := ∫ ω, ω.2 0 ^ 2 ∂J

def correlation (B : 𝓢(E4, ℂ)) (J : Measure Sample) : ℝ :=
  ∫ ω, filtered B ω.1 0 * ω.2 0 ^ 2 ∂J

def centered (B : 𝓢(E4, ℂ)) (J : Measure Sample) : ℝ :=
  ∫ ω, (filtered B ω.1 0 - 24) * ω.2 0 ^ 2 ∂J

def selection (S : Set E4) : Prop :=
  MeasurableSet S ∧ S ⊆ Metric.sphere (0 : E4) 1 ∧ ∀ x, x ∈ S ↔ -x ∈ S

/-- Among jointly stationary laws with given configuration marginal and almost surely
monochromatic field, a spectral projection satisfies the two mean-square
limits of Part VI. Include square integrability so the integrals record genuine norms. -/
def projection (P : Measure CountingMeasure) (η : Measure E4) (S : Set E4)
    (J : Measure Sample) : Prop :=
  joint P J ∧ ∃ (g : ℕ → 𝓢(E4, ℂ)) (K : Set E4), IsCompact K ∧
    (∀ n, tsupport (g n) ⊆ K ∧ ∀ ξ, g n (-ξ) = g n ξ ∧ (g n ξ).im = 0) ∧
    (∀ n, Integrable (fun ξ => ‖g n ξ - S.indicator (fun _ => (1:ℂ)) ξ‖ ^ 2) η) ∧
    Tendsto (fun n => ∫ ξ, ‖g n ξ - S.indicator (fun _ => (1:ℂ)) ξ‖ ^ 2 ∂η) atTop (𝓝 0) ∧
    (∀ n, Integrable (fun ω : Sample => (filtered (g n) ω.1 0 - ω.2 0) ^ 2) J) ∧
    Tendsto (fun n => ∫ ω, (filtered (g n) ω.1 0 - ω.2 0) ^ 2 ∂J) atTop (𝓝 0)

/-- Part I, Theorem 1, including mixtures of orientations. -/
def SharpBound : Prop :=
  ∀ (P : Measure CountingMeasure) (η : Measure E4) (A : Set ℝ),
    StationaryUnitGapLaw P → IsDiffraction P η → prescribed A → restrictedRadii η A →
    shellMass η ≤ 24 ∧ (shellMass η = 24 ↔ checkerboards P)

/-- Part I, Theorem 2. The same constant works for all three families. -/
def Quantitative : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ (P : Measure CountingMeasure) (η : Measure E4),
    StationaryUnitGapLaw P → nonChecker P → IsDiffraction P η → 24 - ε ≤ shellMass η →
    ∀ A : Set ℝ, prescribed A → ε ≤ excess η A

def FieldBound (B : 𝓢(E4, ℂ)) (ε : ℝ) : Prop :=
  ∀ (P : Measure CountingMeasure) (J : Measure Sample), StationaryUnitGapLaw P →
    nonChecker P → joint P J → moment J = 1 →
    24 - ε ≤ meanSite J ^ 2 → 24 + ε ≤ correlation B J

def ProjectionBound (B : 𝓢(E4, ℂ)) (ε : ℝ) : Prop :=
  ∀ (P : Measure CountingMeasure) (η : Measure E4) (S : Set E4),
    StationaryUnitGapLaw P → nonChecker P → IsDiffraction P η →
    selection S → 24 - ε ≤ η.real S →
    (∃ J, projection P η S J) ∧
    ∀ J, projection P η S J → ε * η.real S ≤ centered B J

/-- Both conclusions of Theorem 3, with a common constant. -/
def UniformCorrelation : Prop :=
  ∀ h : ℝ → ℝ, admissible h → ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
    ∀ B : 𝓢(E4, ℂ), multiplier h B → FieldBound B ε ∧ ProjectionBound B ε

/-- Theorem 1. Assume uniqueness of the 24-point kissing configuration in four dimensions. For a stationary unit-gap law whose normalized diffraction in the closed annulus of squared radii [1,4] is concentrated on one of the three prescribed sets or families of squared radii in Theorem 1, the first-shell mass is at most 24. Equality holds exactly for laws supported on checkerboards. -/
theorem theorem_one (hk : FirstShell.DLMK_Kissing24) : SharpBound := by sorry

/-- Theorem 2. Assume uniqueness of the 24-point kissing configuration in four dimensions. There exists ε > 0 such that every stationary unit-gap law giving zero probability to checkerboards and having first-shell mass at least 24 − ε satisfies the following for every set A in the three families in Theorem 1. The diffraction integral over 1 ≤ ‖ξ‖² ≤ 4 of dist(‖ξ‖²,A)² is at least ε. -/
theorem theorem_two (hk : FirstShell.DLMK_Kissing24) : Quantitative := by sorry

/-- Theorem 3. Assume uniqueness of the 24-point kissing configuration in four dimensions. For every h admissible in Part I there is a common ε in (0,1) for all real radial smooth compactly supported multipliers agreeing with h(1 − ‖ξ‖²/2) near the closed ball of radius two and all stationary unit-gap laws giving zero probability to checkerboards. For a jointly stationary smooth real field satisfying ΔF + 4π²F = 0 with second moment one at the origin, suppose the expected field integral over doubled sites in the unit cube has square at least 24 − ε. Then the correlation is at least 24 + ε. For every symmetric Borel subset S of the unit sphere with m = η(S) ≥ 24 − ε, the mean-square projection of Y = 2X onto S has a joint law and every such law has centered correlation at least εm. No radius restriction is required. -/
theorem theorem_three (hk : FirstShell.DLMK_Kissing24) : UniformCorrelation := by sorry

/-- Part I after Theorem 2. Assume uniqueness of the 24-point kissing configuration in four dimensions. For a stationary unit-gap law giving zero probability to checkerboards and satisfying the radius condition of Theorem 1, for each sufficiently small positive Gaussian parameter there exists a simple centered-half-density competitor whose lower limiting ordered-pair energy per site is strictly below the checkerboard energy. -/
theorem gaussian_consequence (hk : FirstShell.DLMK_Kissing24)
    {P : Measure CountingMeasure} {η : Measure E4} {A : Set ℝ}
    (hp : StationaryUnitGapLaw P) (hn : nonChecker P) (hη : IsDiffraction P η)
    (ha : prescribed A) (hr : restrictedRadii η A) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a < a₀ →
      ∃ Y : CountingMeasure, Y.Simple ∧ Y.HalfDensity ∧
        Y.gaussianEnergy a < ENNReal.ofReal (energyD4 a) := by sorry

/-- Theorem 1, attainment. A stationary unit-gap law supported on checkerboards has normalized diffraction of mass 24 on the unit sphere and satisfies every restriction in Theorem 1. This constructs such a law. -/
theorem checker_attainment :
    ∃ (P : Measure CountingMeasure) (η : Measure E4),
      StationaryUnitGapLaw P ∧ IsDiffraction P η ∧ checkerboards P ∧
      shellMass η = 24 ∧ ∀ A, prescribed A → restrictedRadii η A := by sorry

end ShellRigidity
