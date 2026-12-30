# Reading the dependency report
Version 1.00. Scope of the axiom audit for the 24-cell proof.

The five declarations compared in [comparator.json](comparator.json) include both main theorems, the unconditional diffraction limits, the rotated examples and a reference pair. [PrintAxioms.lean](PrintAxioms.lean) also checks intermediate results.

The audit checks kernel dependencies. A hypothesis is part of a theorem's type and does not appear as a kernel axiom. The only outside theorem passed to a comparison target is `Cell.OneBall` in `Cell.theorem_two`. See [the guide](WHAT_TO_READ.md) for its scope and source.

The open goals in RegistryChallenge.lean are independent specifications for comparison. The proof library and RegistrySolution do not import them.

Copyright (C) Dave Goel 2026–now. All rights reserved.
