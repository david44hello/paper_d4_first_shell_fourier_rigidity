# Kernel axiom audit

Lean reported dependencies for 42 distinct declarations in 42 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `Cell.Absorption.first_moments_of_symmetry` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cell.Diffraction.restrict_unit_ball` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cell.Diffraction.supportConclusion` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cell.Estimates.mass_estimate` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cell.IsPhaseKernel.phase_bound_all_radii` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cell.Pair.energy_identity` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cell.Pair.smooth_energy_lower` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cell.PhaseBump.weight_upper` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cell.Slice.axial_tangential` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cell.Slice.cube_error` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cell.Slice.expansion` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cell.Symmetry.transitive` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cell.all_directions` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cell.central_peak` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cell.checkerboard_regular` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cell.clusterExistence` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cell.diffraction_limits` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cell.equality_case` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cell.exists_phaseKernel` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cell.lattice_pair` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cell.mem_V_iff_forall_dist_le` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cell.ncard_U` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cell.patchDetection` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cell.patch_recognition` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cell.planeRotation_dev_ge_sq` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cell.positive_diffraction` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cell.rotated_excess_eq_sum` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cell.rotated_sharpness` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cell.secondDifference_le_total` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cell.sharp` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cell.stability` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cell.stability_iff_symmetric` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cell.testTransfer` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cell.theorem_one` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cell.theorem_two` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cell.tsum_h_sub_dual` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cell.uniform_count_error_of_gap` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cell.uniform_covering` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cell.uniform_density` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cell.vertex_h` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cell.vertex_smoothing` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cell.volume_V` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
