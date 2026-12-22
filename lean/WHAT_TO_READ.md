# Guide to the Lean 4 Formalization

This guide summarizes the formalized theorems, the unconditional pure-Mathlib cores, the explicit theorem inputs (cited results, standard facts, and intermediate arguments of this paper), and the verification record.

## Scope

All 14 declarations in `BSDCharP/Paper/Statements.lean` (matched 1-to-1 in `CLAIM_MAP.tsv` and `comparator/Challenge.lean`) depend solely on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and use zero custom axioms.

### Unconditional pure-Mathlib cores (`PROVED`)
1. `BSDCharP.core_hensel_rescaling_and_transcendence`: Non-monic Hensel lifting (`f(Z) ≡ Z mod m`) deduced directly from Mathlib's monic `HenselianLocalRing`, single-parameter Taylor-rescaled Hensel lifting for local polynomials in `E[t]_(t)[Y]`, transcendence of `π^N T` and `π^N T^2` over `E` in all characteristics (including `p = 2`), multi-variable completion-to-henselization Hensel approximation on actual `Polynomial (MvPolynomial (Fin g) K)` étale charts, and injectivity of any `E`-algebra ring homomorphism from an integral domain algebraic over `E[t]` sending `t` to a transcendental element.
2. `BSDCharP.core_norm_derivation_obstruction`: Explicit construction of the `h`-derivation `d/dT` on `h(T)^sep` (`SepClosureRatFunc h`) via `Algebra.FormallyEtale` and `KaehlerDifferential`, proving `T ∉ coeffPthPowerSubring h p` (ruling out both Case (a) `(h(T)^sep)^p` and Case (b) `h_M^p · (h(T)^sep)^p ⊂ h · (h(T)^sep)^p` of Lemma 2.1 Step 3), `1 + T ∉ (h(T)^sep)^p` (Example 2.2), and the prime ramification dichotomy `e * f = p`.
3. `BSDCharP.core_artin_schreier_norm_identity`: Exact Artin–Schreier norm identity in all prime characteristics `p` (including `p = 2`): given `x ≠ 0` and `z^p - z = 1/x`, `∏_{j ∈ ℤ/p} (1 + x b (z + j)) = 1 + x^(p-1) b^(p-1) (b - 1)`, which equals `1 + x^p y` whenever `b^(p-1) (b - 1) = x y`, together with `P(1) = -xy` and `P'(1) = 1` for the Hensel equation `P(B) = B^p - B^(p-1) - xy = 0`.
4. `BSDCharP.core_algebra_group_and_linear_engines`: Nakayama submodule equality, finiteness of finitely generated `n`-torsion abelian groups and torsion quotients of subgroups of finitely generated abelian groups, prime-factor induction for `m`-torsion finiteness, exact-sequence finiteness, split-section normalization `b ↦ b - f*(e* b)`, Abhyankar transcendence-degree squeeze, characteristic-0 isogeny invariance of `det(1 - t σ)`, Weil RH nonvanishing at `s = 0`, and exponent-product assembly.
5. `BSDCharP.nonvacuity_interface_models`: Abstract interface inhabitation witness at `p = 2` (and `d = 0, 1`) inhabiting every interface structure in `BSDCharP/Defs/Geometry.lean` (abstract inhabitation check only; does not construct a geometric realization or exercise every branch antecedent).

### Abstract conditional main results (`PROVED GIVEN` explicit theorem inputs; geometric instances not constructed in Lean)
- `BSDCharP.lem_2_1_residue_unramified` (Lemma 2.1)
- `BSDCharP.ex_2_2_sharpness` (Example 2.2)
- `BSDCharP.lem_3_1_separable_kernel` (Lemma 3.1)
- `BSDCharP.thm_1_2_fixed_open_brauer_finite` (Theorem 1.2)
- `BSDCharP.prop_4_1_dual_hom` (Proposition 4.1)
- `BSDCharP.thm_1_3_dual_torsion_finite` (Theorem 1.3)
- `BSDCharP.thm_1_1_iii_bsd_rank` (Theorem 1.1(iii))
- `BSDCharP.thm_1_1_i_sha_div_finite` (Theorem 1.1(i))
- `BSDCharP.thm_1_1_ii_stricter_sha_finite` (Theorem 1.1(ii))

## Explicit Theorem Inputs and Domain Notes

The structure fields in `BSDCharP/Defs/Geometry.lean` (never custom axioms) combine cited results, standard facts, and intermediate arguments of this paper—including ramification and norm analysis, cohomological finiteness for closed differential forms, and extension of torsors and Brauer classes (without constructing the geometric instances). The cited literature sources referenced by the paper are:

- **Česnavičius (2019, Thm. 1.2):** Brauer purity `Br(X) = ⋂_{x ∈ X^(1)} Br(O_{X, x})` on regular integral Noetherian schemes (including the `p`-primary part).
- **Colliot-Thélène–Skorobogatov (*The Brauer–Grothendieck Group*):** Prop. 2.5.2 & Rem. 2.5.3 (relative Picard sheafification), Thm. 3.4.2(i)–(ii) (Azumaya reduction and `Br(O^sh) = 0`), Lem. 3.5.2 & Thm. 3.5.4 (torsion and generic-fiber injection), Thm. 4.1.1(i),(iii) (finitely generated `NS(B_{K^sep})`), Prop. 4.3.2 & Rem. 4.3.3 (Leray edge exact sequence and retraction).
- **Deligne (SGA 4½, Thm. 1.1):** Constructibility and finiteness of geometric étale cohomology with finite `μ_ℓ` coefficients (`ℓ ≠ p`).
- **de Jong (1996, Thm. 4.1 & Rem. 4.2):** Generically étale alteration into a smooth projective variety with strict normal crossings boundary.
- **Ertl–Keller–Qin (2025, arXiv:2012.01337v4):** Prop. 1.2 (model independence of `ord_{s=d} Φ_1`), Thm. A (finite exponent of all-discrete `Sha(A/K)` from BSD rank), Prop. 3.32(ii) (finite exponent of `S_div(A/K) / Sha(A/K)`), Cor. 4.12(iii) (`rk Pic^0_{B/K}(K) = ord_{s=d} Φ_1(ℬ/U, s)` from the Tate conjecture for divisors).
- **Grothendieck (*Le groupe de Brauer II*):** Prop. 1.4 & Cor. 1.8.
- **Hu–Wu (2020, *Annals of K-Theory* 5, no. 4, pp. 677–707, DOI 10.2140/akt.2020.5.677, §5 (5.2)–(5.4), pp. 700–701):** Split exact sequence `0 → Br(E)[p] → Br(F_v^h)_tame[p] → H^1(E, ℤ/p)` on the henselian tame `p`-torsion group of an excellent henselian DVR of residue characteristic `p` (no perfectness hypothesis), and the residue formula `∂_v(χ, f) = v(f) • χ` for unramified `χ`.
- **Illusie (1979, Ch. 0, Cor. 2.1.18, (2.1.19), p. 517):** Cartier exact sequence on smooth proper varieties over `𝔽_p`.
- **Kahn (2006, Thm. 1(a) & Cor. 1, p. 396):** Finite generation of global units and Picard groups of normal arithmetic schemes.
- **Lang (1956, Thm. 2, p. 557):** Vanishing of `H^1(k, A)` for connected algebraic groups over finite fields.
- **Additional intermediate steps of this paper & standard facts (note: historical comments in `BSDCharP/Defs/Geometry.lean` also reference Milne's *Class Field Theory* and *Lectures on Étale Cohomology* for finite-group cohomology, cyclic norms, and supported-cohomology excision, which are not cited in the paper's bibliography):** ramification/norm reduction (`ResidueTestData`, `SharpnessModelData`), coherent finiteness of closed differentials `H^1_et(Y, Z^1_Y)`, and lifting/base-change extension of torsors and Brauer classes (`DualAbelianData`).
- **Positive-characteristic Tate conjecture for divisors (December 2026, Main Theorem):** Tate conjecture for divisors over finite fields of characteristic `p`.
- **Standard textbook facts:** Stacks Project Tags 04GE (Hensel), 0EXQ (DVR degree formula `e · f = p`), 031U (formal étaleness), 0BMB (Zariski–Nagata purity), Bourbaki linear disjointness, Artin–Schreier exact sequence + Serre proper coherent finiteness, Abhyankar's inequality, and Weil Riemann hypothesis for abelian varieties over finite fields.

### Key interface interpretations
- **`ResidueTestData.BrF`:** Interpreted as the subgroup of `Br(F)[p]` tame at the fixed divisorial valuation `v` (or the cyclic subgroup generated by `α`, which may be zero), so that `resFFh` lands in the henselian tame `p`-torsion group `BrFhTameP`. By Hu–Wu's exact sequence on `BrFhTameP`, the henselian decomposition `(β, χ)` is unique for the fixed class `α`, explaining why one sufficiently refined chart `P = Frac(A)` suffices; in Lean, the proof derives a decomposition `(β, χ)` using the exactness and section inputs and applies the supplied single-equality descent implication (`descend_split_equality`).
- **`SharpnessModelData` (Example 2.2):** The valuation and residue hypotheses specialize to the explicit symbol `α = (χ, 1 + x^p y)` on `k(x, y)` (with `χ` the Artin–Schreier character of `z^p - z = 1/x`). Lean constructs the Hensel lift `b ∈ O_{F_{x=0}^h}` directly from `HenselianLocalRing`, proves the exact Artin–Schreier norm identity for all primes `p` including `p = 2`, computes `v_{y=∞}(1 + x^p y) = -1` and total ramification `e = d = p` at both `x = 0` and the Gauss valuation from `p * v(z) = -e`, and proves `1 + T ∉ (k(T)^sep)^p` via `d/dT`.

## Verification Record

The frozen source tree is checked by:
- `./scripts/check.sh` (full clean build, forbidden-construct scan, `FROZEN_STATEMENTS_SHA256SUMS` check, and `AUDIT.md` axiom verification across all 14 mapped declarations) and `PrintAxioms.lean`.
- Two separate native compiled-module replay runs: `leanchecker` and `leanchecker-paranoid` (with full split-file `.olean` / `.olean.server` / `.olean.private` safe constant inventory; `unsafe`/`partial` compiler helpers are excluded by both replay and export, and no safe declaration depends on them).
- All seven checker runs on the same all-module declaration export: `leanchecker --from-export`, `leanchecker-paranoid --from-export`, `lean4lean --import`, bundled `nanoda_bin`, `con-leche` (default verified mode), `con-ron` (default verified mode), and standalone `nanoda_bin` 0.4.32 (note that bundled `nanoda_bin` and standalone `nanoda_bin` 0.4.32 are two runs of one implementation).
- `lake comparator` in three modes: standard, `--paranoid`, and standalone NanoDa 0.4.32 (see `comparator/README.md`), plus a changed-definition negative control.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
