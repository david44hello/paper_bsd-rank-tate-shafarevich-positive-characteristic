# Lean 4 Formalization: BSD Rank and Tate–Shafarevich Finiteness in Positive Characteristic

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_bsd-rank-tate-shafarevich-positive-characteristic).

This Lean 4 package verifies abstract conditional versions of Theorem 1.1(i)–(iii), Theorem 1.2, Theorem 1.3, Lemma 2.1, Example 2.2, Lemma 3.1, and Proposition 4.1 from explicit theorem inputs in `BSDCharP/Defs/Geometry.lean` representing cited results, standard facts, and intermediate arguments of this paper (without constructing the geometric instances), together with unconditional pure-Mathlib proofs of the paper's Hensel rescaling and completion-approximation engine, `d/dT` norm-derivation obstruction on `h(T)^sep`, Artin–Schreier norm identity (including characteristic 2), and group/module/linear-algebra engines. All declarations depend solely on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

For a detailed guide to every theorem, explicit theorem input, and verification run, see [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

Install `elan` (which automatically fetches the pinned Lean toolchain in `lean-toolchain`) and run from the `lean/` directory:

```bash
./scripts/check.sh
```

Expected final lines:

```text
Audited 14 distinct declarations across 14 mapped rows (0 unmapped).
PASS AUDIT.md matches the permitted axiom reports.
PASS Build, source scan and mapped declaration audit.
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
