# One 24-Cell Overlap Linearly Stabilizes 4D Checkerboard Fourier Pairs, While Sub-Unit Gaps Allow Aperiodicity

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/RBZNB.MBGWH  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25780929  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25771959

## Abstract

Building on our companion Fourier-gap reduction and one-ball rigidity for D₄ in ℝ⁴, we study first-shell diffraction, 24-cell stability, local Fourier determination, phase embeddings, and metric restrictions at the unit gap μ̂ = (1/2)δ₀ on {|ξ| < 1}. First, for stationary unit-gap laws, we bound first-shell mass by 26.434, prove rigidity from at most 18 antipodal pairs of mass at least 24, short-annulus clusters, finite-sample and close-pair bounds at all rates, and the sharp bound 24 with rigidity for prescribed |ξ|² ∈ [1, 4]. Without radius restrictions, laws giving probability zero to checkerboards have uniform positive third-correlation excess for every jointly stationary real Helmholtz field (Δ + 4π²)F = 0 with E[F(0)²] = 1 and squared site mean at least 24 − ε_h (and symmetric Borel shell selections of mass at least 24 − ε_h), plus thin-shell, doubled-frequency, positive-kernel, and heat-scale tests. Second, for positive translation-bounded Fourier pairs (γ, ν) with γ̂ = (1/2)ν and γ, ν ≥ δ₀ (no gap or discreteness assumed), one 24-cell overlap integral linearly controls excess origin masses and squared-distance integrals from both lattices on bounded sets (optimal on B_D, D ≥ √2, under rotations), giving a uniform oriented diffraction test for unit-gap noncheckerboards. Third, for unit-gap measures, sampling-projection commutation on a sub-half-radius ball characterizes isometric copies of D₄; data on B_{1.89} (or translated annuli) control diffraction outside any countable subgroup; deterministic hole-filling holds for annular gaps and finite unions; and we derive toral equations, slice dichotomies, moving-window generation, heights, axial periodicity, and exponential-polynomial slices. Fourth, in phase tori, we analyze deformations, volume densities, covolume-1/6 tests, shears, a real-analytic F₂-homology homeomorphism criterion, period cells, singular projections, and forest algebraic closure, and build aperiodic density-1/2 sets with locally finite spectrum and gap in (0, 1) (not every sub-unit radius) realizing phase differential rank min(c, r_d) and almost-sure graph-distance transcendence degree r_d (1 ≤ d ≤ min(c, 4)) on every finite simple graph. Fifth, under broad Gaussian comparison (D₄ minimizes lower limiting energy for all small a > 0), the gap-preserving determinant-one reciprocal metrics of any unit-gap configuration or stationary law are finite in bounded sets, span affine dimension at most 3 in a uniform relative neighborhood of any preserving center, and have uniformly bounded cardinality there if normalized members commute pairwise or every normalized difference has third largest singular value at most τ times its Frobenius norm for an absolute τ > 0 (including common-normal shears); violations give strict rate-dependent competitors for all small a > 0 (a fixed witness for finiteness and dimension). Under the same hypothesis, for stationary unit-gap laws with diffraction η and unit-sphere restriction ω, the cone of trace-free symmetric forms nonnegative on supp(ω) spans dimension at most 2, and the cone intersected with the diagonal forms in any fixed frame spans dimension at most 1; every rank-j orthogonal projection P (j = 1, 2, 3) has |Pv|² − j/4 taking both signs on supp(ω), and any trace-free unit-Frobenius form q(v) = v^T B v ≥ 0 on supp(ω) forces ω-mass M ≥ 24 on {q = 0} ⊂ S³ and divergence of the integral of exp(k q² / (|v|² − 1)) dη over {1 < |v|² < 1 + s, q < 0} for all k > 2 log(M/24) and s > 0 (no periodicity or isolated shell assumed; no violating example established). The unrestricted and high-density Gaussian conjectures remain open.

## Lean 4 Verification

**Partial formalization of version 2 of the paper (Parts 7 and 8, unchanged from version 1).**

- **Lean 4 source:** https://github.com/david44hello/paper_d4_first_shell_fourier_rigidity/tree/main/lean
- **Scope:** Assembles two independently verified standalone Lean 4 (`v4.37.1`) subprojects (`part7_24cell_stability/` and `part8_first_shell_rigidity/`) covering **Part 7** and **Part 8** of versions 1 and 2 of the paper (10 compared declarations in total: 5 unconditional and 5 conditional on explicit typed hypotheses), checked by Lean 4, `nanoda`, and `lake comparator` with no custom axioms and no external computer checks.
- **Not formalized in this folder:** **Parts 1–6 and Parts 9–42 of version 2 of the paper (40 of the 42 parts) are not formalized in this folder.** Within Parts 7 and 8, two cited external theorems are passed as explicit typed hypotheses (one-regular-ball global rigidity at a unit Fourier gap, Goel 2026; 4D 24-point kissing uniqueness, de Laat, Leijenhorst, and de Muinck Keizer 2024, Theorem 5.3). See [`lean/README.md`](lean/README.md) for the statement map and verification commands.

Theorem numbers as in version 2 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_d4_first_shell_fourier_rigidity/

## Contents

- `paper/d4_first_shell_fourier_rigidity_v2.pdf`: the paper (v2, 304 pages).
- `paper/d4_first_shell_fourier_rigidity_v2.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`), new Lean work (`lean/`), and documentation: Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE).
- The modified extract in `lean/part8_first_shell_rigidity/ShellRigidity/Solid.lean` retains its Apache-2.0 license (see `lean/part8_first_shell_rigidity/third_party/calderon/LICENSE` and `NOTICE`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_d4_first_shell_fourier_rigidity/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_d4_first_shell_fourier_rigidity/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 01:58:07 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982242** (`2026-12-30 02:46:13 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_d4_first_shell_fourier_rigidity/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_d4_first_shell_fourier_rigidity/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 09:25:34 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982286** (`2026-12-30 09:33:41 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_d4_first_shell_fourier_rigidity/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_d4_first_shell_fourier_rigidity/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (636 files: `lean/`) | RFC 3161 (DigiCert): `2026-12-30 02:14:57 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-30 02:14 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
