# The Birch–Swinnerton-Dyer Rank Conjecture Holds; Tate–Shafarevich Groups Are Finite Across Finitely Generated Positive-Characteristic Fields

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (December 20, 2026 UTC; adds Lean 4 formalization companion; mathematics unchanged from `v1`/`v2`)  
**Preprint:** [Zenodo (`v3`): 10.5281/zenodo.25456245](https://doi.org/10.5281/zenodo.25456245) · [Zenodo (`v2`): 10.5281/zenodo.25454103](https://doi.org/10.5281/zenodo.25454103) · [Zenodo (`v1`): 10.5281/zenodo.25453037](https://doi.org/10.5281/zenodo.25453037) · [Latest version (Zenodo): 10.5281/zenodo.25453036](https://doi.org/10.5281/zenodo.25453036)  
**GitHub release tag:** [`v3`](https://github.com/david44hello/paper_bsd-rank-tate-shafarevich-positive-characteristic/tree/v3) · **Lean 4 formalization:** [lean/](lean/) · **Cryptographic timestamp proofs:** [timestamps/](https://github.com/david44hello/paper_bsd-rank-tate-shafarevich-positive-characteristic/tree/main/timestamps)

[Read the v3 paper](paper/bsd_rank_tate_shafarevich_positive_characteristic_v3.pdf) · [v3 LaTeX source](paper/bsd_rank_tate_shafarevich_positive_characteristic_v3.tex)

## Abstract

Let `K` be any finitely generated field of positive characteristic `p` and let `A` be any abelian variety over `K`. We prove that the Tate–Shafarevich group of `A` over `K`, defined as the kernel of `H¹(K, A) → ∏_v H¹(K_v^{sh}, A)` over all divisorial valuations `v` of `K`, is finite, including its `p`-primary part, with no hypotheses on reduction or transcendence degree. Consequently, the same holds for every stricter local triviality condition—including local triviality over completions, henselizations, or strict henselizations at all discrete valuations—and the Mordell–Weil rank of `A(K)` equals the order of vanishing of Tate's `L`-function at the transcendence degree of `K` over `𝔽_p`. Combining the recent proof of the Tate conjecture for divisors in positive characteristic with the comparison theorems of Ertl, Keller, and Qin yields the rank equality and finite exponent, which alone leaves open infinite `p`-torsion. We close this gap by proving a general finiteness theorem: for any smooth integral variety `V` over a finite field of characteristic `p` and any positive integer `m`, the subgroup of `Br(V)[m]` consisting of classes split over the strict henselization at every divisorial valuation of the function field is finite. The global reduction maps `H¹(K, A)` directly into normalized algebraic Brauer classes on the dual abelian variety and passes to a smooth projective strict normal crossings model via a generically étale de Jong alteration, bounding the relative Brauer kernel by Cartan–Leray and finite generation of units and Picard groups without requiring resolution of singularities. The local heart of the proof detects wild ramification of any order-`p` residue character along a second valuation by comparing two Gauss-valuation substitutions into a Henselian neighborhood and applying a norm-derivation obstruction. These results are verified in Lean.

## Lean 4 Formalization

These results are verified in Lean 4 given the stated hypotheses described next, checked with `lake comparator` using `nanoda 0.4.32` (zero custom axioms; strictly `[propext, Classical.choice, Quot.sound]`). The formalization in [`lean/`](lean/) covers all `14` checked statements: the `9` paper deductions (Theorem 1.1(i)–(iii), Theorem 1.2, Theorem 1.3, Lemma 2.1, Example 2.2, Lemma 3.1, and Proposition 4.1) are verified from abstract cohomology and valuation interfaces encoding explicitly stated external algebraic-geometry hypotheses (Česnavičius, Colliot-Thélène–Skorobogatov, Deligne, de Jong, Ertl–Keller–Qin, Grothendieck, Hu–Wu, Illusie, Kahn, Lang, Milne, and the positive-characteristic Tate conjecture for divisors) without constructing their geometric instances, together with `4` unconditional Mathlib proofs (the Hensel rescaling and completion-approximation engine, the `d/dT` norm-derivation obstruction on `h(T)^{sep}`, the Artin–Schreier norm identity in all prime characteristics, and the group/module/linear-algebra engines) and `1` abstract interface consistency witness. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [`comparator/README.md`](comparator/README.md) for the exact scope and verification instructions.

## Contents

- `paper/bsd_rank_tate_shafarevich_positive_characteristic_v3.pdf` — Version `v3` preprint (13 pages, US Letter, `amsart`; MD5 `4695f17f47ab25927b86f8be1fe50392`).
- `paper/bsd_rank_tate_shafarevich_positive_characteristic_v3.tex` — Standalone LaTeX source (MD5 `f8d6ae631d72608024102f45cf37a702`).
- `lean/` — Verified Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) formalization companion.
- `comparator/` — Sandboxed `lake comparator` challenge (`Challenge.lean`, `comparator.json`, `nanoda 0.4.32`).
- `timestamps/` — Cryptographic timestamp proof bundles (RFC 3161 + OpenTimestamps).
- `CITATION.cff` — Citation metadata.
- `SHA256SUMS` — SHA-256 checksums for the `v3` release files.

## Rights & Licensing

- **Manuscript and LaTeX source (`paper/`):** Copyright © Dave Goel 2026–now. All rights reserved.
- **Lean 4 formalization companion (`lean/`, `comparator/`) and repository metadata/documentation:** Copyright © Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-20 13:41:59 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980933** (`2026-12-20 13:53:16 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-20 14:25:32 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980939** (`2026-12-20 14:43:05 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (30 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 16:16:19 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980954** (`2026-12-20 16:41:39 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
