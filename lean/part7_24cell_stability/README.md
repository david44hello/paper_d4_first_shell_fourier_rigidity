<!-- LIVE-LINKS-START -->
**Lean 4 and nanoda checked five proofs. Comparator matched them to their independent Lean statements.**

Four results have no external theorem hypothesis. These cover Theorem 1, its rotation examples, the reference pair, and the limit, support and density assertions of Theorem 2. The full Theorem 2 takes one explicit input, the one-regular-ball theorem of Goel (2026). It is used for both the mass bound and rigidity.

| Check | Scope | Result |
| --- | --- | --- |
| Lean 4 | Proofs and kernel dependencies | Passed |
| nanoda | Separate kernel check of the exported solution | Passed |
| Comparator | Five proved statements against the Lean specifications | Passed |
<!-- LIVE-LINKS-END -->

# Sharp linear stability for the regular 24-cell and a diffraction test for the checkerboard

Version 1.00. Scope and verification of the two principal theorems.

Theorem numbers as in version 1.10 of the paper.

Dave Goel

For positive translation-bounded Fourier pairs with γ̂ = ν/2 and both origin masses at least one, Theorem 1 gives a uniform bound on every closed ball of radius D > 0 centered at zero. The sum of the two excess masses at zero and both squared-distance integrals is at most C(D) times the overlap excess E. Here h is the volume of intersection of the reciprocal Voronoi cell with its translate divided by the volume of that cell. The excess is E = ∫h dν − 1. Zero excess characterizes the two checkerboard combs throughout that class. For radii at least √2, small first-plane rotations already show optimal linear order. It has no external theorem hypothesis.

For a translation-bounded counting measure whose Fourier transform on the open unit ball is a point mass of weight one half at zero, Theorem 2 forces a common positive lower bound on diffraction mass in every oriented test region unless the configuration is isometric to the checkerboard. For one common η > 0, the test takes frequencies of norm at least one with ξ·Ou ≤ 1−η for every dual unit vector u. Its required mass is at least η for every orientation O. The measure tested is ν = 2γ̂, where γ is the limit of ordered differences divided by half the observation ball volume. A further gap on a neighborhood of one such region forces rigidity. Both the mass bound and rigidity use Part II, Theorem 2 of *One regular ball forces global rigidity at a Fourier gap in four dimensions*, version 3.00, December 27, 2026. This earlier result appears as the explicit hypothesis `OneBall` and is not proved here. The separate result `Cell.diffraction_limits` needs no one-ball hypothesis. It proves the limit and support assertions at density one half without a gap and gives density in growing balls with arbitrary centers under the open unit gap.

See [the guide](WHAT_TO_READ.md), [statements](RegistryChallenge.lean), and [claim map](CLAIM_MAP.tsv). The solution uses only Lean's three standard axioms. The five open bodies in the separate challenge file mark the comparison targets. None occurs in the proof library.

## Reproduce the checks

From the directory containing this file, use Lean 4.37.1 with the pinned Mathlib dependencies. Run the following commands with Lake and Python 3 available.

```sh
bash scripts/check.sh
lake --no-cache comparator
```

Copyright (C) Dave Goel 2026–now. All rights reserved.
