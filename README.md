# One 24-Cell Overlap Linearly Stabilizes 4D Checkerboard Fourier Pairs, While Sub-Unit Gaps Allow Aperiodicity

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/RBZNB.MBGWH  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25771960  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25771959

## Abstract

Building on the Fourier-gap reduction and one-ball rigidity established for the four-dimensional checkerboard root lattice D₄ in our companion work, we develop a unified quantitative theory of first-shell diffraction, regular 24-cell stability, local Fourier determination, and phase-embedding deformations at the unit Fourier gap μ̂ = (1/2)δ₀ on {|ξ| < 1}. First, for stationary unit-gap laws, we bound the normalized first-shell diffraction mass by 26.434, establish rigidity from at most eighteen antipodal pairs of mass at least 24, from short-annulus frequency clusters, and from finite physical sample counts and close-pair bounds at every Gaussian rate, and prove the sharp upper bound 24 with exact checkerboard rigidity under prescribed sets of squared diffraction radii |ξ|² ∈ [1, 4] (forcing site reflection symmetry of the associated monochromatic field at equality). Without restricting diffraction radii, we establish a uniform positive third-correlation excess for every jointly stationary real Helmholtz field (Δ + 4π²)F = 0 with E[F(0)²] = 1 and squared site mean at least 24 − ε_h (and for symmetric Borel first-shell selections of mass at least 24 − ε_h) in laws giving probability zero to checkerboards, together with thin-shell, doubled-frequency, positive-kernel, and local heat-scale comparison tests. Second, for general positive translation-bounded Fourier pairs (γ, ν) in ℝ⁴ with γ̂ = (1/2)ν and both origin masses at least one (γ, ν ≥ δ₀), without any initial gap or discreteness hypothesis, we prove sharp linear stability of the regular 24-cell: a single normalized overlap integral controls the excess origin masses and the integrals of squared distances from both lattices on bounded sets (with optimal order on balls of radius D ≥ √2 even for rotations), yielding a uniform positive oriented diffraction test for unit-gap noncheckerboards. Third, among unit-gap measures, we characterize isometric copies of D₄ by commutation of sampling projections on a single sub-half-radius ball, prove that for stationary unit-gap laws local Fourier data on a radius-1.89 ball (or translated annulus) control global diffraction outside any countable subgroup, establish deterministic hole-filling recovery from annular gaps and for finite unions of unit-gap configurations, and derive toral trigonometric equations, slice dichotomies, moving-window generation, spectral heights, axial periodicity, and exponential-polynomial slice descriptions. Fourth, for finite Fourier observations in phase tori, we analyze local and global deformations of phase embeddings, volume densities, covolume-1/6 first-shell tests, rank-one changes and site-surface shears, a homeomorphism criterion for surjective real analytic maps with connected fibers inducing F₂-homology isomorphisms, period-cell bounds near shears, singular projections, and algebraic closure on forests of sites, and we construct explicit aperiodic density-1/2 configurations with locally finite spectrum and positive Fourier gap strictly below 1 (without asserting existence at every prescribed sub-unit radius) realizing, for every finite simple graph with distinct assigned sites via a balanced partition, almost-everywhere phase differential rank min(c, r_d) and almost-sure graph-distance transcendence degree r_d over any fixed countable real field containing the squared offsets (where r_d is the generic rigidity rank in ℝ^d) for all c ≥ 1 and 1 ≤ d ≤ min(c, 4). The unrestricted unit-gap classification and unrestricted high-density Gaussian conjecture remain open.

## Lean 4 verification

**Partial formalization of version 1 of the paper.**

- **Lean 4 source:** https://github.com/david44hello/paper_d4_first_shell_fourier_rigidity/tree/main/lean
- **Scope:** Assembles two independently verified standalone Lean 4 (`v4.37.1`) subprojects (`part7_24cell_stability/` and `part8_first_shell_rigidity/`) covering **Part 7** and **Part 8** of version 1 of the paper (10 compared declarations in total: 5 unconditional and 5 conditional on explicit typed hypotheses), checked by Lean 4, `nanoda`, and `lake comparator` with no custom axioms and no external computer checks.
- **Not formalized in this folder:** **Parts 1–6 and Parts 9–40 of version 1 of the paper (38 of the 40 parts) are not formalized in this folder.** Within Parts 7 and 8, two cited external theorems are passed as explicit typed hypotheses (one-regular-ball global rigidity at a unit Fourier gap, Goel 2026; 4D 24-point kissing uniqueness, de Laat, Leijenhorst, and de Muinck Keizer 2024, Theorem 5.3). See [`lean/README.md`](lean/README.md) for the statement map and verification commands.

## Contents

- `paper/d4_first_shell_fourier_rigidity_v1.pdf`: the paper (v1, 291 pages).
- `paper/d4_first_shell_fourier_rigidity_v1.tex`: its LaTeX source.
- `lean/`: partial Lean 4 formalization covering Part 7 (`part7_24cell_stability/`) and Part 8 (`part8_first_shell_rigidity/`).
- `LICENSE`, `NOTICE`: copyright, licensing, and third-party attribution notices.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`), new Lean work (`lean/`), and documentation: Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE).
- The modified extract in `lean/part8_first_shell_rigidity/ShellRigidity/Solid.lean` retains its Apache-2.0 license (see `lean/part8_first_shell_rigidity/third_party/calderon/LICENSE` and `NOTICE`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_d4_first_shell_fourier_rigidity/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_d4_first_shell_fourier_rigidity/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 01:58:07 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982242** (`2026-12-30 02:46:13 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_d4_first_shell_fourier_rigidity/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_d4_first_shell_fourier_rigidity/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (636 files: `lean/`) | RFC 3161 (DigiCert): `2026-12-30 02:14:57 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-30 02:14 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
