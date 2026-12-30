<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

**Partial formalization of version 1 of the paper.** This folder assembles two independently verified Lean 4 subprojects (`part7_24cell_stability/` and `part8_first_shell_rigidity/`) covering **Part 7** and **Part 8** of version 1 of the paper (10 compared declarations in total: 5 unconditional and 5 conditional on explicit typed hypotheses), with no custom axioms and no external computer checks. **Missing results:** **Parts 1–6 and Parts 9–40 of version 1 of the paper (38 of the 40 parts) are not formalized in this folder.** Within Parts 7 and 8, no proof step of those two parts is assumed, while two cited external theorems are passed as explicit typed hypotheses and are not proved here: one-regular-ball global rigidity at a unit Fourier gap (Goel 2026, used in Part 7 Theorem 2) and uniqueness of the 4D 24-point kissing configuration (de Laat, Leijenhorst, and de Muinck Keizer 2024, Theorem 5.3, used in Part 8 Theorems 1–3 and the Gaussian consequence). The unrestricted unit-gap classification and unrestricted high-density Gaussian conjecture remain open mathematically.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean's kernel checked both subprojects' proofs (v4.37.1). | Passed (both subprojects) |
| nanoda | An independent proof checker verified the exported proofs of both subprojects. | Passed (both subprojects) |
| Comparator | The proved theorems in each subproject match its independent `RegistryChallenge.lean` statements (10 declarations total). | Passed (both subprojects) |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_d4_first_shell_fourier_rigidity/
<!-- LIVE-LINKS-END -->

# One 24-Cell Overlap Linearly Stabilizes 4D Checkerboard Fourier Pairs, While Sub-Unit Gaps Allow Aperiodicity

Theorem numbers as in version 1 of the paper.

Copyright (C) Dave Goel 2026--now. All rights reserved.

`part8_first_shell_rigidity/ShellRigidity/Solid.lean` retains its own license. See [LICENSE](../LICENSE) and [NOTICE](../NOTICE) for the author, source, and changes.

The paper's link and release details are on the [front page of this repository](../README.md).

## What Is Formalized and What Is Not

Version 1 of the paper consists of forty self-contained parts (Parts 1–40), each using local theorem and equation numbering. This folder provides verified Lean 4 proofs for **Part 7** and **Part 8** via two standalone subprojects, totaling 10 compared declarations (5 unconditional, 5 conditional, no custom axioms, no computer checks):

- **Formalized — Part 7 (`part7_24cell_stability/`, 5 compared declarations: 4 unconditional, 1 conditional):** Sharp linear stability for the regular 24-cell and a diffraction test for the checkerboard. Covers Part 7 Theorem 1 (`Cell.theorem_one`, unconditional), the rotated sharpness example (`Cell.rotated_sharpness`, unconditional), the checkerboard lattice pair witness (`Cell.lattice_pair`, unconditional), the diffraction limit, support, and density assertions (`Cell.diffraction_limits`, unconditional), and Part 7 Theorem 2 (`Cell.theorem_two`, conditional on the explicit typed hypothesis `OneBall` for one-regular-ball global rigidity at a unit Fourier gap, Goel 2026).
- **Formalized — Part 8 (`part8_first_shell_rigidity/`, 5 compared declarations: 1 unconditional, 4 conditional):** First-shell rigidity in four dimensions and a uniform correlation bound for monochromatic fields. Covers stationary attainment of mass 24 (`ShellRigidity.checker_attainment`, unconditional), plus Part 8 Theorems 1–3 (`ShellRigidity.theorem_one`, `ShellRigidity.theorem_two`, `ShellRigidity.theorem_three`) and the small-parameter Gaussian consequence (`ShellRigidity.gaussian_consequence`), all four conditional on the explicit typed hypothesis for uniqueness of the 4D 24-point kissing configuration (de Laat, Leijenhorst, and de Muinck Keizer 2024, Theorem 5.3).
- **Not formalized in this folder — Parts 1–6 and Parts 9–40:** First-shell mass bounds and short-annulus clusters (Parts 1–2), finite samples, close pairs, local circumradii, and simultaneous Gaussian bounds (Parts 3–6), thin-shell differences, doubled frequencies, positive kernels, local diffraction and heat-scale tests (Parts 9–12, 14–15), sampling projections, local-to-global Fourier determination, hole-filling, spectral slices, and unions (Parts 13, 16–29, 39), and phase-embedding deformations, singular projections, algebraic closure, and sub-unit-gap aperiodic constructions (Parts 30–38, 40) are **not formalized in this folder**.

## Statement Map (Version 1 Local Part Numbering)

| Version 1 part & result | Subdirectory | Lean declaration | Scope |
| --- | --- | --- | --- |
| Part 7, Theorem 1 (24-cell linear stability) | [`part7_24cell_stability/`](part7_24cell_stability/README.md) | `Cell.theorem_one` | Unconditional (Mathlib only). |
| Part 7, rotated sharpness (`D >= sqrt(2)`) | [`part7_24cell_stability/`](part7_24cell_stability/README.md) | `Cell.rotated_sharpness` | Unconditional (Mathlib only). |
| Part 7, checkerboard reference pair | [`part7_24cell_stability/`](part7_24cell_stability/README.md) | `Cell.lattice_pair` | Unconditional (Mathlib only). |
| Part 7, Theorem 2 limits, support, and density | [`part7_24cell_stability/`](part7_24cell_stability/README.md) | `Cell.diffraction_limits` | Unconditional (Mathlib only). |
| Part 7, Theorem 2 (oriented diffraction test & rigidity) | [`part7_24cell_stability/`](part7_24cell_stability/README.md) | `Cell.theorem_two` | Conditional on `OneBall` (Goel 2026 one-regular-ball rigidity). |
| Part 8, stationary attainment of mass 24 | [`part8_first_shell_rigidity/`](part8_first_shell_rigidity/README.md) | `ShellRigidity.checker_attainment` | Unconditional (Mathlib only). |
| Part 8, Theorem 1 (prescribed radii rigidity & bound 24) | [`part8_first_shell_rigidity/`](part8_first_shell_rigidity/README.md) | `ShellRigidity.theorem_one` | Conditional on 4D kissing uniqueness (de Laat, Leijenhorst, and de Muinck Keizer 2024, Theorem 5.3). |
| Part 8, Theorem 2 (uniform first-shell selection correlation) | [`part8_first_shell_rigidity/`](part8_first_shell_rigidity/README.md) | `ShellRigidity.theorem_two` | Conditional on 4D kissing uniqueness (de Laat, Leijenhorst, and de Muinck Keizer 2024, Theorem 5.3). |
| Part 8, Theorem 3 (jointly stationary Helmholtz fields) | [`part8_first_shell_rigidity/`](part8_first_shell_rigidity/README.md) | `ShellRigidity.theorem_three` | Conditional on 4D kissing uniqueness (de Laat, Leijenhorst, and de Muinck Keizer 2024, Theorem 5.3). |
| Part 8, small-parameter Gaussian consequence | [`part8_first_shell_rigidity/`](part8_first_shell_rigidity/README.md) | `ShellRigidity.gaussian_consequence` | Conditional on 4D kissing uniqueness (de Laat, Leijenhorst, and de Muinck Keizer 2024, Theorem 5.3). |

Note on inner subproject guides: each subdirectory preserves its verified `README.md`, `WHAT_TO_READ.md`, `CLAIM_MAP.tsv`, `AUDIT.md`, `comparator.json`, `PrintAxioms.lean`, `RegistryChallenge.lean`, and `RegistrySolution.lean`. Any version string inside an inner `README.md` refers to the standalone draft of that part prior to merging into version 1 of the combined paper; local theorem and equation numbering inside Parts 7 and 8 is unchanged in version 1.

## How to Verify Each Subproject

Install Lean with [elan](https://github.com/leanprover/elan), Python 3, and Bash. Both subprojects pin Lean `v4.37.1` and Mathlib via their own `lean-toolchain` and `lake-manifest.json`. From inside either `part7_24cell_stability/` or `part8_first_shell_rigidity/`:

```sh
bash scripts/check.sh
lake --no-cache comparator
```

Each subproject's `RegistryChallenge.lean` contains intentional proof placeholders (`sorry`) for the comparison targets only; the library and `RegistrySolution.lean` contain none and declare no custom axioms.
