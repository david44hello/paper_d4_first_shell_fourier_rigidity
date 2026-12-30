# Reading the proof of sharp linear stability and the diffraction test
Version 1.00. Theorem numbers follow the December 28, 2026 manuscript, version 1.10.

Dave Goel

Theorem 1 is unconditional. Theorem 2 uses a single explicitly typed result from another paper, explained below. The library proves the two numbered statements. Several intermediate arguments differ from those in the manuscript.

## What is being compared

[RegistryChallenge.lean](RegistryChallenge.lean) states the five comparison targets using only Mathlib. The five open comparison bodies belong only to the specification. The proof library imports none of them. [Cell/Basic.lean](Cell/Basic.lean) gives the common definitions. Read the [claim map](CLAIM_MAP.tsv) for individual results.

1. `Cell.theorem_one` gives the uniform estimate, the characterization of zero excess and optimal order. `Cell.lattice_pair` checks the hypotheses on the two actual counting measures. `Cell.rotated_sharpness` supplies the small rotations in the first plane.
2. For translation-bounded counting measures, `Cell.diffraction_limits` starts with any sequence of growing balls on which the density tends to one half. It proves that an autocorrelation exists on a subsequence and gives the pair and support assertions for all such limits. It also gives density in arbitrary growing balls under the exact unit gap.
3. `Cell.theorem_two` adds the uniform mass and rigidity tests. Its single hypothesis `OneBall` is Part II, Theorem 2 of Dave Goel, *One regular ball forces global rigidity at a Fourier gap in four dimensions*, version 3.00, December 27, 2026. This separate preprint uses Theorem 5.3 of de Laat, Leijenhorst and de Muinck Keizer. The latter theorem is not an additional input here.

The comments above the compared theorems summarize the main hypotheses. See the definitions of the predicates for the exact quantifiers and conditions. Other library comments are short descriptions and may omit conditions. What is proved is the Lean statement below the comment.

## The Fourier pair

All measures are positive Borel measures on Euclidean four-space. Both origin masses are at least one. Translation boundedness means a common finite upper bound on the mass of every translated closed unit ball for each measure. The Fourier transform of the physical measure equals one half of the reciprocal measure. No density is imposed on either member of the pair. The Fourier identity uses complex Schwartz functions and the negative exponent in cycles. Integrability follows from the polynomial growth estimates in [Fourier.lean](Cell/Fourier.lean). Closed balls are compact. The errors are integrals of squared distances, with no division by the mass inside the ball. Both lattices are closed, discrete, and contain zero. Thus both squared distances are continuous and integrable on every observation ball. The excess is the integral of a continuous compactly supported function against the positive measure left after removing one unit atom.

[Lattices.lean](Cell/Lattices.lean), [Geometry.lean](Cell/Geometry.lean) and [Volume.lean](Cell/Volume.lean) identify the facets, prove the Voronoi tiling and compute the volume. [Poisson.lean](Cell/Poisson.lean) and [Comb.lean](Cell/Comb.lean) prove the Fourier identity for the two combs. [Energy.lean](Cell/Energy.lean) proves the energy identity, smooth comparison and coordinate monotonicity. [PhaseKernel.lean](Cell/PhaseKernel.lean) constructs the kernel of Part I and derives its integral identities. The lower bound on its transform and direct integrability suffice.

## Closing the stability estimate

The integral over the physical ball is controlled by rounding the first three coordinates and the half-sum in [Physical.lean](Cell/Physical.lean). On the reciprocal side one smooth majorant and its translates suffice in [Reciprocal.lean](Cell/Reciprocal.lean). [Ridge.lean](Cell/Ridge.lean) proves the adjacent-facet comparisons, [Translate.lean](Cell/Translate.lean) the uniform Fourier translation estimate, and [Symmetry.lean](Cell/Symmetry.lean) recovery at all 24 unit vectors of the dual lattice.

For the actual overlap expansion, [Slicing.lean](Cell/Slicing.lean) reduces the calculation to octahedral sections. [Octahedron.lean](Cell/Octahedron.lean) sums orthant simplices. [Sections.lean](Cell/Sections.lean) and [Strip.lean](Cell/Strip.lean) bound their error near the edges. [Curvature.lean](Cell/Curvature.lean) and [SmoothExpansion.lean](Cell/SmoothExpansion.lean) give the two directional losses. [VertexGeometry.lean](Cell/VertexGeometry.lean) obtains the local cubic Lipschitz bound by contraction. [VertexTaylor.lean](Cell/VertexTaylor.lean) supplies the Taylor estimate after smoothing.

[Assembly.lean](Cell/Assembly.lean) connects the estimates to [Absorption.lean](Cell/Absorption.lean). The proof fixes the smoothing scale before invoking mass recovery with a radius-dependent constant. The nonnegative localized integrals can overlap in the upper bound. [Complete.lean](Cell/Complete.lean) closes both statements. Zero excess also has a direct proof by recovery at every radius in [Rigidity.lean](Cell/Rigidity.lean). Scaling the combs tests the two atoms at the origin. The distinct rotation test in [Cell.lean](Cell.lean) already works with the physical deviation alone.

## Passing to limits and recognizing a regular ball

[Vague.lean](Cell/Vague.lean) uses compactness and positive functionals. [FiniteDiffraction.lean](Cell/FiniteDiffraction.lean) identifies a positive finite-window spectrum. [SchwartzLimit.lean](Cell/SchwartzLimit.lean) transfers convergence to Schwartz tests, and [CentralPeak.lean](Cell/CentralPeak.lean) proves the lower bound at frequency zero. [Transfer.lean](Cell/Transfer.lean) controls the discarded boundary layer. [Density.lean](Cell/Density.lean) obtains the density for arbitrary centers. For a ball of positive radius the ordered differences, including the diagonal, are divided by half its volume. The vague limit is γ and the diffraction measure is ν = 2γ̂. At nonpositive radii its value is zero by convention. The radii tend to infinity, so any such initial values do not affect a limit.

[Packing.lean](Cell/Packing.lean) integrates over possible centers to count local errors. [Interpolation.lean](Cell/Interpolation.lean) constructs a smooth frequency test supported inside the unit ball whose transform takes value one on the origin and zero on the remaining checkerboard. [Recognition.lean](Cell/Recognition.lean) uses the uniform tail bound and integrality of local counts to recover one occurrence near each relevant site. This replaces a second compactness argument in the paper. [Regular.lean](Cell/Regular.lean) counts neighbors, including multiplicities. At a site, the inner ball contains the center and no other occurrence strictly below the lower squared-distance threshold. The closed outer ball contains at least 25 occurrences including the center. The test is performed at sites of one ball, with neighbors taken from the whole configuration.

[Recovery.lean](Cell/Recovery.lean) now applies the one-ball implication. [Boundary.lean](Cell/Boundary.lean) removes the thin boundary layer uniformly over orientations. A single η > 0 works for every orientation O. The mass of frequencies with norm at least one and ξ·Ou ≤ 1−η for all 24 dual unit vectors u must be at least η in the noncheckerboard case. On the open unit ball, the Fourier transform of the counting measure must equal the point mass at zero of weight one half. The supplementary gap requires this transform to vanish on an open neighborhood of the region in one orientation. The classification under the unit gap alone remains open.

## Quantitative details

[KernelUpper.lean](Cell/KernelUpper.lean) proves the matching upper decay estimate by telescoping the dyadic series. [CubeError.lean](Cell/CubeError.lean) bounds the part removed by the cube constraints by six small three-dimensional balls. [ExtraRadius.lean](Cell/ExtraRadius.lean) proves (8) throughout the interval from zero to one tenth, excluding both endpoints, and gives a uniform covering radius under the exact gap.

[CountRate.lean](Cell/CountRate.lean) bounds the absolute error in the count in any closed ball of positive radius R by C(1 + R³). The constant is uniform over centers and translation-bounded counting measures whose Fourier transform on the open unit ball equals half a unit atom at zero. [Example.lean](Cell/Example.lean) checks that the checkerboard satisfies the gap and regular-ball hypotheses, for every allowed tolerance and radius.

## Verification

The default build checks the proofs in Lean. The declaration audit lists the kernel axioms for the selected results. Comparator matches the five library declarations with the independent specifications, including the definitions on which their types depend. NanoDa checks the exported solution in a separate kernel. A native replay checks the compiled library modules. The two NanoDa runs use different versions of the same implementation.
