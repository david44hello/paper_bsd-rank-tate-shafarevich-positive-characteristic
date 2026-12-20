# The Birch–Swinnerton-Dyer Rank Conjecture Holds; Tate–Shafarevich Groups Are Finite Across Finitely Generated Positive-Characteristic Fields

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (December 20, 2026 UTC; exact UTC chronology added, mathematics unchanged from `v1`)  
**Preprint:** [Zenodo (`v2`): 10.5281/zenodo.25454103](https://doi.org/10.5281/zenodo.25454103) · [Zenodo (`v1`): 10.5281/zenodo.25453037](https://doi.org/10.5281/zenodo.25453037) · [Latest version (Zenodo): 10.5281/zenodo.25453036](https://doi.org/10.5281/zenodo.25453036)  
**GitHub release tag:** [`v2`](https://github.com/david44hello/paper_bsd-rank-tate-shafarevich-positive-characteristic/tree/v2) · **Cryptographic timestamp proofs:** [timestamps/](https://github.com/david44hello/paper_bsd-rank-tate-shafarevich-positive-characteristic/tree/main/timestamps)

[Read the v2 paper](paper/bsd_rank_tate_shafarevich_positive_characteristic_v2.pdf) · [v2 LaTeX source](paper/bsd_rank_tate_shafarevich_positive_characteristic_v2.tex)

## Abstract

Let `K` be any finitely generated field of positive characteristic `p` and let `A` be any abelian variety over `K`. We prove that the Tate–Shafarevich group of `A` over `K`, defined as the kernel of `H¹(K, A) → ∏_v H¹(K_v^{sh}, A)` over all divisorial valuations `v` of `K`, is finite, including its `p`-primary part, with no hypotheses on reduction or transcendence degree. Consequently, the same holds for every stricter local triviality condition—including local triviality over completions, henselizations, or strict henselizations at all discrete valuations—and the Mordell–Weil rank of `A(K)` equals the order of vanishing of Tate's `L`-function at the transcendence degree of `K` over `𝔽_p`. Combining the recent proof of the Tate conjecture for divisors in positive characteristic with the comparison theorems of Ertl, Keller, and Qin yields the rank equality and finite exponent, which alone leaves open infinite `p`-torsion. We close this gap by proving a general finiteness theorem: for any smooth integral variety `V` over a finite field of characteristic `p` and any positive integer `m`, the subgroup of `Br(V)[m]` consisting of classes split over the strict henselization at every divisorial valuation of the function field is finite. The global reduction maps `H¹(K, A)` directly into normalized algebraic Brauer classes on the dual abelian variety and passes to a smooth projective strict normal crossings model via a generically étale de Jong alteration, bounding the relative Brauer kernel by Cartan–Leray and finite generation of units and Picard groups without requiring resolution of singularities. The local heart of the proof detects wild ramification of any order-`p` residue character along a second valuation by comparing two Gauss-valuation substitutions into a Henselian neighborhood and applying a norm-derivation obstruction.

## Contents

- `paper/bsd_rank_tate_shafarevich_positive_characteristic_v2.pdf` — Version `v2` preprint (13 pages, US Letter, `amsart`; MD5 `cf08cf4499192bf38db1152f9f15745a`).
- `paper/bsd_rank_tate_shafarevich_positive_characteristic_v2.tex` — Standalone LaTeX source (MD5 `d5249f7c74c6fd797a619f3611aeafa1`).
- `timestamps/` — Cryptographic timestamp proof bundles (RFC 3161 + OpenTimestamps).
- `CITATION.cff` — Citation metadata.
- `SHA256SUMS` — SHA-256 checksums for the `v2` release files.

## Rights

Copyright © 2026 Dave Goel. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-20 13:41:59 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980933** (`2026-12-20 13:53:16 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-20 14:25:32 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980939** (`2026-12-20 14:43:05 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
