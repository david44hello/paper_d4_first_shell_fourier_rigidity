-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FirstShell.Defs
public import ShellRigidity.Synthesis
public import ShellRigidity.BallBridge
public import ShellRigidity.Gaussian
public import ShellRigidity.Attainment

@[expose] public section
noncomputable section
namespace ShellRigidity

open FirstShell MeasureTheory Filter FourierTransform
open scoped Classical RealInnerProductSpace Topology ENNReal SchwartzMap

/-- Theorem 1. Assume uniqueness of the 24-point kissing configuration in four dimensions. For a stationary unit-gap law whose normalized diffraction in the closed annulus of squared radii [1,4] is concentrated on one of the three prescribed sets or families of squared radii in Theorem 1, the first-shell mass is at most 24. Equality holds exactly for laws supported on checkerboards. -/
theorem theorem_one (hk : FirstShell.DLMK_Kissing24) : SharpBound :=
  first_shell (kissing24 hk) (regular_ball hk)

/-- Theorem 2. Assume uniqueness of the 24-point kissing configuration in four dimensions. There exists ε > 0 such that every stationary unit-gap law giving zero probability to checkerboards and having first-shell mass at least 24 − ε satisfies the following for every set A in the three families in Theorem 1. The diffraction integral over 1 ≤ ‖ξ‖² ≤ 4 of dist(‖ξ‖²,A)² is at least ε. -/
theorem theorem_two (hk : FirstShell.DLMK_Kissing24) : Quantitative :=
  distance_excess (kissing24 hk) (regular_ball hk)

/-- Theorem 3. Assume uniqueness of the 24-point kissing configuration in four dimensions. For every h admissible in Part I there is a common ε in (0,1) for all real radial smooth compactly supported multipliers agreeing with h(1 − ‖ξ‖²/2) near the closed ball of radius two and all stationary unit-gap laws giving zero probability to checkerboards. For a jointly stationary smooth real field satisfying ΔF + 4π²F = 0 with second moment one at the origin, suppose the expected field integral over doubled sites in the unit cube has square at least 24 − ε. Then the correlation is at least 24 + ε. For every symmetric Borel subset S of the unit sphere with m = η(S) ≥ 24 − ε, the mean-square projection of Y = 2X onto S has a joint law and every such law has centered correlation at least εm. No radius restriction is required. -/
theorem theorem_three (hk : FirstShell.DLMK_Kissing24) : UniformCorrelation :=
  correlation_bound (kissing24 hk) (regular_ball hk)

/-- Part I after Theorem 2. Assume uniqueness of the 24-point kissing configuration in four dimensions. For a stationary unit-gap law giving zero probability to checkerboards and satisfying the radius condition of Theorem 1, for each sufficiently small positive Gaussian parameter there exists a simple centered-half-density competitor whose lower limiting ordered-pair energy per site is strictly below the checkerboard energy. -/
theorem gaussian_consequence (hk : FirstShell.DLMK_Kissing24)
    {P : Measure CountingMeasure} {η : Measure E4} {A : Set ℝ}
    (hp : StationaryUnitGapLaw P) (hn : nonChecker P) (hη : IsDiffraction P η)
    (ha : prescribed A) (hr : restrictedRadii η A) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a < a₀ →
      ∃ Y : CountingMeasure, Y.Simple ∧ Y.HalfDensity ∧
        Y.gaussianEnergy a < ENNReal.ofReal (energyD4 a) :=
  gaussian_of_sharp (theorem_one hk) hp hn hη ha hr

/-- Theorem 1, attainment. A stationary unit-gap law supported on checkerboards has normalized diffraction of mass 24 on the unit sphere and satisfies every restriction in Theorem 1. This constructs such a law. -/
theorem checker_attainment :
    ∃ (P : Measure CountingMeasure) (η : Measure E4),
      StationaryUnitGapLaw P ∧ IsDiffraction P η ∧ checkerboards P ∧
      shellMass η = 24 ∧ ∀ A, prescribed A → restrictedRadii η A := checker_example

end ShellRigidity
