# Kernel axiom audit

Lean reported dependencies for 25 distinct declarations in 25 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `ShellRigidity.checker_attainment` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShellRigidity.checker_mass` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShellRigidity.checker_radii` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShellRigidity.compact_law` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShellRigidity.correlation_independent` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShellRigidity.example_admissible` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShellRigidity.extension_exists` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShellRigidity.finiteSpectrum_of_flatSites` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShellRigidity.gaussian_consequence` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShellRigidity.kernel_exists` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShellRigidity.phase_estimate` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShellRigidity.point_rule` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShellRigidity.projection_centered_independent` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShellRigidity.projection_exists` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShellRigidity.projection_unique` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShellRigidity.projection_values` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShellRigidity.rigid_energy` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShellRigidity.spectral_isometry` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShellRigidity.spectral_mean` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShellRigidity.theorem_one` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShellRigidity.theorem_three` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShellRigidity.theorem_two` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShellRigidity.transport` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShellRigidity.uniform_fields` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShellRigidity.wave_density` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
