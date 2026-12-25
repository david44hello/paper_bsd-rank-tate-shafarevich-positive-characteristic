# Partial Lean 4 Formalization: BSD Rank and Tate–Shafarevich Finiteness in Positive Characteristic

**Status: Partial formalization.**

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_bsd-rank-tate-shafarevich-positive-characteristic).

This folder provides a **partial** Lean 4 formalization of *The Birch–Swinnerton-Dyer Rank Conjecture Holds; Tate–Shafarevich Groups Are Finite Across Finitely Generated Positive-Characteristic Fields*. The comparison covers **14 declarations**:
- **5 unconditional statements** proved in Lean 4 / Mathlib (four supporting algebraic cores — Hensel rescaling and completion approximation, the `d/dT` norm-derivation obstruction on `h(T)^sep`, the Artin–Schreier norm identity including characteristic 2, and group/module/linear-algebra engines — plus one abstract interface inhabitation witness at `p = 2`);
- **9 abstract conditional statements** covering Theorem 1.1(i)–(iii), Theorem 1.2, Theorem 1.3, Lemma 2.1, Example 2.2, Lemma 3.1, and Proposition 4.1, stated over abstract structures in `BSDCharP/Defs/Geometry.lean` without constructing the geometric instances.

All 14 declarations depend solely on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) with no custom Lean axioms. However, the 9 conditional statements assume **steps proved in this paper itself** alongside separate cited external results (Česnavičius, Colliot-Thélène–Skorobogatov, Deligne, de Jong, Ertl–Keller–Qin, Grothendieck, Hu–Wu, Illusie, Kahn, Lang, and the positive-characteristic Tate conjecture for divisors) and standard textbook facts.

## Steps of This Paper Assumed by the Partial Formalization

The following deductions of this paper are currently assumed as explicit fields of structures in `BSDCharP/Defs/Geometry.lean` rather than proved in Lean (affecting Theorems 1.1(i)–(iii), 1.2, and 1.3, Lemma 2.1, Example 2.2, Lemma 3.1, and Proposition 4.1):

1. **Ramification and norm analysis (`ResidueTestData`, Lemma 2.1):** finiteness and residue surjection of the henselized valuation ring (`instFinRh`, `Et_h_surj_mod_m`), algebraicity and mapping property of the standard étale chart (`A_alg_over_Et`, `chartMap`), imperfect-residue tame Brauer exactness and splitting (`hu_wu_section`, `hu_wu_exact`), colimit descent of the splitting to the chart (`descend_split_equality`), Gauss-valuation pullback and compatibility (`pullback_valuation_and_split`), and ramified cyclic norm reduction (`ramified_norm_data`).
2. **Sharpness example deductions (`SharpnessModelData`, Example 2.2):** tameness away from `x = 0` (`alpha_mem_tameP`, `tame_away_from_x0`), residue computation at `y = ∞` (`residue_of_valYInf`), pole valuation and ramification bounds (`e0_x0_bounds`, `pole_val_x0`, `chi_ramified_of_deg_gt_one`), cyclic norm splitting at `x = 0` (`tame_at_x0_of_base_norm`), and Gauss-valuation norm reduction (`gauss_tame_norm_data`).
3. **Separable-kernel cohomology filtration (`SeparableKernelData`, Lemma 3.1):** finite generation and order-annihilation of positive-degree group cohomology (`H2_fg`, `H1_fg`, `H2_annihilated`, `H1_annihilated`) and the two-step Cartan–Leray filtration on the Brauer kernel (`q1Surj_surjective`, `q2Surj_surjective`, `kerEdgeEmbed_injective`).
4. **Fixed-open Brauer finiteness and closed differential forms (`FixedOpenData`, Theorem 1.2):** Galois-cohomology / Hochschild–Serre finiteness and Kummer surjection for `ℓ ≠ p` (`instH1GalFin`, `instH0GalFin`, `hs_exact`, `kummerSurj_surjective`), divisorial valuation restriction through de Jong's alteration (`resVal`, `embSh`, `pullback_loc_comm`, `sepKernelEmbed_injective`, `sepKernel_ker_le`), boundary Artin–Schreier finiteness and exactness (`instH0BoundaryFin`, `instH1CohBoundaryFin`, `as_exact`), boundary residue-test instantiation and codimension-1 matching (`residueTest`, `residueTest_matches_char`), Zariski–Nagata purity consequence (`zariski_nagata_purity`), supported-cohomology excision and henselian local extension (`excision_injective`, `excision_comm`, `obstR_zero_implies_local`, `hu_wu_henselian_extend`), and `p`-torsion Cartier/coherent-pushforward finiteness of `H^0(Y, Ω^1)` and `H^1(Y, Z^1_Y)` (`kummerQSurj_surjective`, `cartier_exact`, `instH0OmegaFin`, `instH1Z1Fin`).
5. **Extension of torsors and Brauer classes (`DualAbelianData`, Proposition 4.1 & Theorem 1.3):** torsion of `H^1(K, A)` (`H1KA_torsion`), Leray spectral-sequence collapse (`edge_fStar`, `qLeray_surjective`, `qLeray_ker`), Néron–Severi connecting image (`connectingMap_range`), horizontal restriction and vertical valuation assignment (`inBrLocal_of_dominates`, `vertical_divVal`), vertical stalk torsor lifting (`vertical_stalk_lifts`), relative normalized Brauer extension (`inBrLocal_of_vertical_lift`), proper-model tameness (`tame_of_trivial_on_K`), and base-change functoriality at restricted divisorial valuations (`tame_of_divisorial_restriction`).
6. **BSD rank equality and completion-chart transfer (`BSDMainData`, `StricterFamilyData`, Theorem 1.1(i)–(iii)):** zero finite-field rank and L-order (`mwRank_zero_of_d_zero`, `ord_zero_of_det_ne_zero`), polarization/spreading isogeny maps on fiber cohomology (`isogDeg_pos`, `eta_comp_phi`, `phi_comp_eta`, `phi_equivariant`), biduality rank match (`biduality_rank`), local-factor Euler-product order comparison (`ord_eq_of_local_factors`), and smooth-torsor standard étale chart over the completion (`completion_chart`).

For the detailed statement map and verification record, see [WHAT_TO_READ.md](WHAT_TO_READ.md) (note: `WHAT_TO_READ.md` preserves the earlier file and has not yet been rewritten to separate own-paper steps from external inputs; this `README.md` supersedes its scope summary).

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

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see `../LICENSE`.
