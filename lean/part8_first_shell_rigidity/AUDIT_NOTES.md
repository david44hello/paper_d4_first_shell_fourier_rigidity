# Audit notes
Version 1.00. Distinguishing kernel assumptions, mathematical hypotheses and comparison targets.

Copyright (C) Dave Goel 2026–now. All rights reserved.

The three main theorems and the Gaussian consequence are proved given the single kissing-configuration input in the proof guide. The file [CLAIM_MAP.tsv](CLAIM_MAP.tsv) also records intermediate deductions. In particular, the one-ball principle is proved by `regular_ball` and the compactness hypotheses are discharged by `base_from_ball` and `compact_law`. The finite-wave approximation used in `point_rule` is proved by `wave_density`.

The construction of a stationary law attaining 24, the checkerboard converse, kernel constructions, extension independence and projection results are audited separately. They have no external mathematical input. The kernel audit checks all mapped declarations. A three-axiom report checks formal dependencies. It does not prove a statement supplied as an explicit hypothesis.

The comparison module has one intentionally open body for each target. The library and solution contain the proofs. [Solid.lean](ShellRigidity/Solid.lean) retains its upstream license and is described in the root notice.
