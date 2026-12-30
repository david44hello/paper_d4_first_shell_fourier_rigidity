<!-- LIVE-LINKS-START -->
**Lean 4 and nanoda checked all five proofs. Comparator matched them to the independent Lean statements.**

All three main theorems and the Gaussian consequence are proved given one cited result, the uniqueness of the 24-point kissing configuration in four dimensions. The proof of attainment is unconditional. No proof step of this paper is assumed.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean’s kernel checked the proofs. | Passed |
| nanoda | A separate kernel checked the exported proofs. | Passed |
| Comparator | The proved theorems match the independent Lean statements. | Passed |
<!-- LIVE-LINKS-END -->

# First-shell rigidity in four dimensions and a uniform correlation bound for monochromatic fields
Version 1.00. Formal results, scope and reproduction instructions.

Dave Goel  
Copyright (C) Dave Goel 2026–now. All rights reserved.

[Solid.lean](ShellRigidity/Solid.lean) retains its own license. See [NOTICE](../NOTICE) for the author, source and changes.

Theorem numbers as in version 1.30 of the paper.

See the [front page of this repository](../README.md) for the mathematical conventions.

[Theorem 1, Theorem 2 and Theorem 3](ShellRigidity/Paper/Statements.lean) use one explicit external hypothesis, the uniqueness of the 24-point kissing configuration in four dimensions (de Laat, Leijenhorst and de Muinck Keizer, Theorem 5.3). The cited result is not proved here. Lean proves the implications from that hypothesis. The fourth comparison target is the small-parameter Gaussian consequence under the same kissing hypothesis. A fifth target, [attainment](ShellRigidity/Attainment.lean), constructs a stationary law reaching 24 under every prescribed restriction without any external mathematical hypothesis. The audit also covers supporting results, including existence and uniqueness of the joint laws of spectral projections.

* [Independent statements](RegistryChallenge.lean)
* [Proof guide](WHAT_TO_READ.md)
* [Claim map](CLAIM_MAP.tsv)

## Reproduce the checks

Install [elan](https://github.com/leanprover/elan) and Python 3. The project pins Lean and Mathlib v4.37.1. From this folder run

```sh
./scripts/check.sh
lake --no-cache comparator
```

The successful commands end with `PASS Build, source scan and mapped declaration audit.` and `Your solution is okay!` respectively.

The first command checks the recorded source hashes, builds the solution, scans for forbidden constructs and audits the dependencies of the mapped declarations. The second compares the solutions with the independent statements. The comparison challenge deliberately leaves the five proof bodies open. The solution does not import that file.

Only Lean’s three standard axioms are permitted. The additional mathematical hypothesis is an argument of the conditional theorems and is visible in the statements.
