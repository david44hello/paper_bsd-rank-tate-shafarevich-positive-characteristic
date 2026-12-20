# Kernel axiom audit

Lean reported dependencies for 14 distinct declarations in 14 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `BSDCharP.core_algebra_group_and_linear_engines` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDCharP.core_artin_schreier_norm_identity` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDCharP.core_hensel_rescaling_and_transcendence` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDCharP.core_norm_derivation_obstruction` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDCharP.ex_2_2_sharpness` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDCharP.lem_2_1_residue_unramified` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDCharP.lem_3_1_separable_kernel` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDCharP.nonvacuity_interface_models` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDCharP.prop_4_1_dual_hom` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDCharP.thm_1_1_i_sha_div_finite` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDCharP.thm_1_1_ii_stricter_sha_finite` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDCharP.thm_1_1_iii_bsd_rank` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDCharP.thm_1_2_fixed_open_brauer_finite` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `BSDCharP.thm_1_3_dual_torsion_finite` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
