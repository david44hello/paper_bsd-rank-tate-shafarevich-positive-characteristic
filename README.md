# The Birch–Swinnerton-Dyer Rank Conjecture Holds; Tate–Shafarevich Groups Are Finite Across Finitely Generated Positive-Characteristic Fields

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v5` (December 22, 2026 UTC; Footnote 2 and Lean guide clarification; mathematics and Lean code unchanged)  
**Preprint:** [Zenodo (`v5`): 10.5281/zenodo.25522451](https://doi.org/10.5281/zenodo.25522451) · [Zenodo (`v4`): 10.5281/zenodo.25504400](https://doi.org/10.5281/zenodo.25504400) · [Zenodo (`v3`): 10.5281/zenodo.25456245](https://doi.org/10.5281/zenodo.25456245) · [Zenodo (`v2`): 10.5281/zenodo.25454103](https://doi.org/10.5281/zenodo.25454103) · [Zenodo (`v1`): 10.5281/zenodo.25453037](https://doi.org/10.5281/zenodo.25453037) · [Latest version (Zenodo): 10.5281/zenodo.25453036](https://doi.org/10.5281/zenodo.25453036) · [Hexagon: 2612.05102](https://hexagonmath.org/2612.05102)  
**GitHub release tag:** [`v5`](https://github.com/david44hello/paper_bsd-rank-tate-shafarevich-positive-characteristic/tree/v5) · **MathPreprints:** https://mathpreprints.org/OPNDF.FNEAW · **Lean 4 formalization:** [lean/](lean/) · **Cryptographic timestamp proofs:** [timestamps/](https://github.com/david44hello/paper_bsd-rank-tate-shafarevich-positive-characteristic/tree/main/timestamps)

[Read the v5 paper](paper/bsd_rank_tate_shafarevich_positive_characteristic_v5.pdf) · [v5 LaTeX source](paper/bsd_rank_tate_shafarevich_positive_characteristic_v5.tex)

## Abstract

Let K be a finitely generated field of characteristic p > 0, and let A be an abelian variety over K. For every reduction type and transcendence degree, we prove that the divisorial Tate–Shafarevich group of A over K is finite, including its p-primary part. It follows that finiteness holds under every stricter local triviality condition over discrete valuations, and that the Mordell–Weil rank of A(K) matches the order of vanishing of Tate's L-function at the transcendence degree of K over F_p. Earlier work on the Tate conjecture for divisors and Ertl, Keller, and Qin gave us the rank equality and a finite exponent, whereas infinite p-torsion remained open. We map torsors to the dual abelian variety and prove that for any smooth integral variety V over a finite field of characteristic p and any integer m >= 1, the m-torsion in the Brauer group of V that splits over every divisorial strict henselization is finite via a de Jong alteration and two Gauss-valuation substitutions.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_bsd-rank-tate-shafarevich-positive-characteristic/tree/v5/lean (checked with `lake comparator` using `nanoda` 0.4.32). 5 of 14 checked statements are proved unconditionally (four supporting cores covering Hensel rescaling and polynomial approximation, the norm-derivation obstruction, the Artin–Schreier norm identity, and algebra, group, and linear-algebra arguments, plus an abstract interface inhabitation witness at p = 2), and 9 prove abstract conditional versions of Theorem 1.1(i)–(iii), Theorems 1.2 and 1.3, Lemma 2.1, Example 2.2, Lemma 3.1, and Proposition 4.1, from cited results (Česnavičius, Colliot-Thélène–Skorobogatov, Deligne, de Jong, Ertl–Keller–Qin, Grothendieck, Hu–Wu, Illusie, Kahn, Lang, and the positive-characteristic Tate conjecture for divisors), standard facts, and intermediate arguments of this paper (including ramification and norm analysis, cohomological finiteness for closed differential forms, and extension of torsors and Brauer classes) passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). The geometric instances of the main theorems are not formalized in Lean.

## Contents

- `paper/bsd_rank_tate_shafarevich_positive_characteristic_v4.pdf` — Version `v4` preprint (17 pages, US Letter, `amsart`; MD5 `ca7cf994130b0b1421e26896d8e6306e`).
- `paper/bsd_rank_tate_shafarevich_positive_characteristic_v4.tex` — Standalone LaTeX source (MD5 `afc74a3b12f2c9f0b39e7c1613cc82a0`), together with figure PDFs `paper/fig1_bsd_sha_landscape.pdf` and `paper/fig2_gauss_ramification.pdf`.
- `lean/` — Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) formalization companion (unchanged from `v3`; see [`lean/README.md`](lean/README.md) for the statement-by-statement map and guide).
- `comparator/` — Sandboxed `lake comparator` challenge (`nanoda 0.4.32`; unchanged from `v3`; see [`comparator/README.md`](comparator/README.md) for replay instructions).
- `timestamps/` — Cryptographic timestamp proof bundles (RFC 3161 and OpenTimestamps; [timestamps/](https://github.com/david44hello/paper_bsd-rank-tate-shafarevich-positive-characteristic/tree/main/timestamps)).
- `CITATION.cff` — Citation metadata.
- `SHA256SUMS` — SHA-256 checksums for the `v4` release files.

## Rights & Licensing

- **Manuscript and LaTeX source (`paper/`):** Copyright © Dave Goel 2026–now. All rights reserved.
- **Lean 4 formalization companion (`lean/`, `comparator/`) and repository metadata/documentation:** Copyright © Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_bsd-rank-tate-shafarevich-positive-characteristic/tree/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_bsd-rank-tate-shafarevich-positive-characteristic/tree/main/timestamps/v1/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-20 13:41:59 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980933** (`2026-12-20 13:53:16 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_bsd-rank-tate-shafarevich-positive-characteristic/tree/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_bsd-rank-tate-shafarevich-positive-characteristic/tree/main/timestamps/v2/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-20 14:25:32 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980939** (`2026-12-20 14:43:05 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_bsd-rank-tate-shafarevich-positive-characteristic/tree/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_bsd-rank-tate-shafarevich-positive-characteristic/tree/main/timestamps/v3/SHA256SUMS.txt) (30 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 16:16:19 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980954** (`2026-12-20 16:41:39 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_bsd-rank-tate-shafarevich-positive-characteristic/tree/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_bsd-rank-tate-shafarevich-positive-characteristic/tree/main/timestamps/v4/SHA256SUMS.txt) (29 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-21 22:13:27 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981112** (`2026-12-21 23:57:20 UTC`)
- **`v5`** — [`timestamps/v5/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_bsd-rank-tate-shafarevich-positive-characteristic/tree/main/timestamps/v5/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5/SHA256SUMS.txt`](https://github.com/david44hello/paper_bsd-rank-tate-shafarevich-positive-characteristic/tree/main/timestamps/v5/SHA256SUMS.txt) (26 files: PDF, TeX source, source archive, supplemental files) | RFC 3161 (DigiCert): `2026-12-22 10:29:49 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981161** (`2026-12-22 10:46:52 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
