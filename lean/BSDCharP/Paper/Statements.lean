-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDCharP.Defs.Core
public import BSDCharP.Defs.Geometry
import BSDCharP.Proofs.AlgebraEngines
import BSDCharP.Proofs.ArtinSchreier
import BSDCharP.Proofs.HenselRescale
import BSDCharP.Proofs.MainChain
import BSDCharP.Proofs.NonVacuity
import BSDCharP.Proofs.NormDerivation

/-!
# Formal statements of the main results

This module contains the locked theorem signatures for all main results, supporting lemmas,
the sharpness example, the pure-Mathlib algebraic/valuation/derivation engines, and the
interface non-vacuity witness, wired to their verified proofs in `BSDCharP.Proofs.*`.
-/

public section

namespace BSDCharP

open Polynomial

/-! ### Pure-Mathlib Engine 1: Rescaled Hensel lifting, transcendence, injectivity, and completion approximation -/

/-- Pure-Mathlib engine for Lemma 2.1 Step 2 and Theorem 1.1(ii):
(1) Non-monic Hensel lifting for any polynomial `f ∈ R[Z]` reducing to `Z` modulo the maximal
    ideal of a `HenselianLocalRing R`, deduced directly from Mathlib's monic `HenselianLocalRing`.
(2) Single-parameter Taylor-rescaled Hensel lifting over a discrete valued Henselian field
    `(L, vL)` for local polynomials `g(t, a + Y) = ∑ c_j(t) Y^j`, `h(t, a + Y) = ∑ d_j(t) Y^j`
    with `c_0(0) = 0`, `c_1(0) ≠ 0`, `d_0(0) ≠ 0`.
(3) Transcendence of `π^N T` and `π^N T^2` over `E` (valid in all characteristics, including `p = 2`).
(4) Multi-variable completion-to-henselization Hensel approximation: for every
    `C : CompletionChartData`, there exists `(c, y) ∈ (K_v^h)^g × K_v^h` with `f(c, y) = 0`
    and `h(c, y) ≠ 0`.
(5) Injectivity of any `E`-algebra ring homomorphism `φ : A →+* L` from an integral domain `A`
    algebraic over `E[tA]` sending `tA` to an element `φ tA` transcendental over `E`. -/
theorem core_hensel_rescaling_and_transcendence :
    (∀ (R : Type) [CommRing R] [HenselianLocalRing R] (f : Polynomial R),
      f.coeff 0 ∈ IsLocalRing.maximalIdeal R →
      f.coeff 1 - 1 ∈ IsLocalRing.maximalIdeal R →
      (∀ j : ℕ, 2 ≤ j → f.coeff j ∈ IsLocalRing.maximalIdeal R) →
      ∃ z : R, f.IsRoot z ∧ z ∈ IsLocalRing.maximalIdeal R) ∧
    (∀ (E L : Type) [Field E] [Field L] (ι : E →+* L) (vL : HenselianDVRField L)
      (m r : ℕ) (hm : 1 ≤ m)
      (gC : Fin (m + 1) → LocalPoly E) (hC : Fin (r + 1) → LocalPoly E),
      (gC ⟨0, Nat.zero_lt_succ m⟩).evalZero = 0 →
      (gC ⟨1, Nat.succ_lt_succ hm⟩).evalZero ≠ 0 →
      (hC ⟨0, Nat.zero_lt_succ r⟩).evalZero ≠ 0 →
      ∃ N0 : ℕ, 1 ≤ N0 ∧
        ∀ τ : L, (N0 : WithTop ℤ) ≤ vL.val τ →
          (∀ j, (gC j).den.eval₂ ι τ ≠ 0) ∧
          (∀ j, (hC j).den.eval₂ ι τ ≠ 0) ∧
          ∃ y : L,
            (∑ j : Fin (m + 1), (gC j).evalAt ι τ * y ^ (j : ℕ)) = 0 ∧
            (∑ j : Fin (r + 1), (hC j).evalAt ι τ * y ^ (j : ℕ)) ≠ 0) ∧
    (∀ (E L : Type) [Field E] [Field L] (ι : E →+* L) (π : E) (T : L) (N : ℕ),
      π ≠ 0 →
      (∀ q : Polynomial E, q ≠ 0 → q.eval₂ ι T ≠ 0) →
      (∀ q : Polynomial E, q ≠ 0 → q.eval₂ ι (ι π ^ N * T) ≠ 0) ∧
      (∀ q : Polynomial E, q ≠ 0 → q.eval₂ ι (ι π ^ N * T ^ 2) ≠ 0)) ∧
    (∀ (C : CompletionChartData),
      ∃ (c : Fin C.g → C.Kh) (y : C.Kh),
        evalMvPoly C.ιK C.f c y = 0 ∧ evalMvPoly C.ιK C.h c y ≠ 0) ∧
    (∀ (E A L : Type) [Field E] [CommRing A] [IsDomain A] [Algebra E A] [Field L]
      (ι : E →+* L) (φ : A →+* L) (tA : A),
      (∀ c : E, φ (algebraMap E A c) = ι c) →
      (∀ a : A, a ≠ 0 →
        ∃ (n : ℕ) (c : Fin (n + 1) → Polynomial E),
          c ⟨0, Nat.zero_lt_succ n⟩ ≠ 0 ∧
          (∑ k : Fin (n + 1), aeval tA (c k) * a ^ (k : ℕ)) = 0) →
      (∀ q : Polynomial E, q ≠ 0 → q.eval₂ ι (φ tA) ≠ 0) →
      Function.Injective φ) :=
  BSDCharP.Proofs.core_hensel_rescaling_and_transcendence_proof

/-! ### Pure-Mathlib Engine 2: Derivation `d/dT` on `h(T)^sep` and norm-derivation obstruction -/

/-- Pure-Mathlib engine for Lemma 2.1 Step 3 and Example 2.2:
Over any field `h` of prime characteristic `p`:
(1) There exists an `h`-derivation `D : Derivation h (SepClosureRatFunc h) (SepClosureRatFunc h)`
    satisfying `D (ratFuncT h) = 1`.
(2) `ratFuncT h ∉ coeffPthPowerSubring h p` (ruling out BOTH Case (a) `(h(T)^sep)^p` and
    Case (b) `h_M^p · (h(T)^sep)^p ⊂ h · (h(T)^sep)^p`).
(3) `∀ u : SepClosureRatFunc h, 1 + ratFuncT h ≠ u ^ p` (Example 2.2 Gauss obstruction).
(4) Prime ramification dichotomy: if `e * f = p` with `p.Prime`, then `(e = p ∧ f = 1) ∨ (e = 1 ∧ f = p)`. -/
theorem core_norm_derivation_obstruction (p : ℕ) [Fact p.Prime] (h : Type) [Field h] [CharP h p] :
    (∃ D : Derivation h (SepClosureRatFunc h) (SepClosureRatFunc h), D (ratFuncT h) = 1) ∧
    (ratFuncT h ∉ coeffPthPowerSubring h p) ∧
    (∀ u : SepClosureRatFunc h, 1 + ratFuncT h ≠ u ^ p) ∧
    (∀ e f : ℕ, e * f = p → (e = p ∧ f = 1) ∨ (e = 1 ∧ f = p)) :=
  BSDCharP.Proofs.core_norm_derivation_obstruction_proof p h

/-! ### Pure-Mathlib Engine 3: Artin–Schreier norm identity (Example 2.2, all prime `p` including `p = 2`) -/

/-- Pure-Mathlib algebraic engine for Example 2.2:
Over any field `L` of prime characteristic `p` (including `p = 2`):
(1) If `x ≠ 0` and `z^p - z = x⁻¹`, then
    `∏_{j : ZMod p} (1 + x * b * (z + j)) = 1 + x^(p - 1) * b^(p - 1) * (b - 1)`.
(2) If in addition `b^(p - 1) * (b - 1) = x * y`, then the norm equals `1 + x^p * y`.
(3) The Hensel equation `P(B) = B^p - B^(p - 1) - C (x * y)` satisfies `P.eval 1 = -(x * y)`
    and `P.derivative.eval 1 = 1 ≠ 0` in characteristic `p`. -/
theorem core_artin_schreier_norm_identity (p : ℕ) [Fact p.Prime]
    (L : Type) [Field L] [CharP L p] (x b y z : L) (hx : x ≠ 0) (hz : z ^ p - z = x⁻¹) :
    (∏ j : ZMod p, (1 + x * b * (z + (j.val : L)))) =
      1 + x ^ (p - 1) * b ^ (p - 1) * (b - 1) ∧
    (b ^ (p - 1) * (b - 1) = x * y →
      (∏ j : ZMod p, (1 + x * b * (z + (j.val : L)))) = 1 + x ^ p * y) ∧
    ((X ^ p - X ^ (p - 1) - C (x * y) : Polynomial L).eval 1 = -(x * y) ∧
      (X ^ p - X ^ (p - 1) - C (x * y) : Polynomial L).derivative.eval 1 = 1) :=
  prove_core_artin_schreier_norm_identity p L x b y z hx hz

/-! ### Pure-Mathlib Engine 4: Group, module, exact-sequence, and linear-algebra engines -/

/-- Pure-Mathlib algebraic engines used across Sections 2–5. -/
theorem core_algebra_group_and_linear_engines :
    (∀ (R M : Type) [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
      [Module.Finite R M] (N : Submodule R M),
      N ⊔ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R M)) = ⊤ → N = ⊤) ∧
    (∀ (G : Type) [AddCommGroup G] [Module.Finite ℤ G] (n : ℕ),
      0 < n → (∀ x : G, n • x = 0) → Finite G) ∧
    (∀ (M H : Type) [AddCommGroup M] [Module.Finite ℤ M] [AddCommGroup H]
      (S : AddSubgroup M) (φ : S →+ H),
      IsAddTorsion H → Finite φ.range) ∧
    (∀ (G : Type) [AddCommGroup G],
      (∀ ℓ : ℕ, ℓ.Prime → Finite (nTorsion (G := G) ℓ)) →
      ∀ m : ℕ, 0 < m → Finite (nTorsion (G := G) m)) ∧
    (∀ (A B C : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
      [Finite A] [Finite C] (f : A →+ B) (g : B →+ C),
      (∀ b : B, g b = 0 → ∃ a : A, f a = b) → Finite B) ∧
    (∀ (S X : Type) [AddCommGroup S] [AddCommGroup X] (fStar : S →+ X) (eStar : X →+ S),
      (∀ s : S, eStar (fStar s) = s) →
      (∀ b : X, b = fStar (eStar b) + (b - fStar (eStar b)) ∧ eStar (b - fStar (eStar b)) = 0) ∧
      (∀ b : X, b ∈ fStar.range → b ∈ eStar.ker → b = 0)) ∧
    (∀ tk tw tv dimB : ℕ,
      1 ≤ tk → tw + 1 = tk + dimB → tw ≤ tv + dimB → tv + 1 ≤ tk → tv + 1 = tk) ∧
    (∀ (Q V W : Type) [Field Q] [CharZero Q]
      [AddCommGroup V] [Module Q V] [Module.Finite Q V]
      [AddCommGroup W] [Module Q W] [Module.Finite Q W]
      (σV : V →ₗ[Q] V) (σW : W →ₗ[Q] W)
      (φ : V →ₗ[Q] W) (η : W →ₗ[Q] V) (n : ℕ),
      0 < n →
      (∀ v : V, η (φ v) = (n : Q) • v) →
      (∀ w : W, φ (η w) = (n : Q) • w) →
      (∀ v : V, φ (σV v) = σW (φ v)) →
      ∀ t : Q, (LinearMap.id - t • σV).det = (LinearMap.id - t • σW).det) ∧
    (∀ (n q : ℕ) (eigs : Fin n → ℂ),
      2 ≤ q → (∀ i : Fin n, ‖eigs i‖ = Real.sqrt (q : ℝ)) →
      (∏ i : Fin n, (1 - eigs i)) ≠ 0) ∧
    (∀ (G : Type) [AddCommGroup G] (H : AddSubgroup G) (e1 e2 : ℕ),
      0 < e1 → 0 < e2 →
      (∀ x ∈ H, e1 • x = 0) →
      (∀ x : G, e2 • x ∈ H) →
      0 < e1 * e2 ∧ ∀ x : G, (e1 * e2) • x = 0) :=
  prove_core_algebra_group_and_linear_engines

/-! ### Paper Headline Results (Lemma 2.1, Example 2.2, Lemma 3.1, Theorem 1.2, Proposition 4.1, Theorem 1.3, Theorem 1.1) -/

/-- **Lemma 2.1** (Local wild-ramification detection):
Let `F/k` be finitely generated over a perfect field `k` of characteristic `p > 0` and let
`α ∈ Br(F)[p]` be tame at every divisorial valuation of `F/k`. Then for every divisorial
valuation `v` of `F/k`, the residue character `∂_v α ∈ H^1(κ(v), ℤ/p)` is unramified at every
divisorial valuation `u` of `κ(v)/k`. -/
theorem lem_2_1_residue_unramified (p : ℕ) [Fact p.Prime] (D : ResidueTestData p) :
    ¬ D.isRamifiedAtU :=
  prove_lem_2_1_residue_unramified core_hensel_rescaling_and_transcendence
    (fun q _ h _ _ => core_norm_derivation_obstruction q h) p D

/-- **Example 2.2** (Sharpness on `ℙ¹_k × ℙ¹_k`):
The explicit Brauer class `α = (χ, 1 + x^p y)` on `k(x, y)` (where `χ` is the Artin–Schreier
character of `z^p - z = 1/x`) has exact order `p` (`p • α = 0` and `α ≠ 0`), is tame at every
prime divisor of `ℙ¹_k × ℙ¹_k` (proved at `x = 0` via Hensel lifting `b ∈ O_{F_{x=0}^h}` and
the Artin–Schreier norm identity), has residue `-χ` along `y = ∞` wildly ramified at `x = 0`,
and is NOT tame at the `x`-adic Gauss valuation centered at `(0, ∞)` in `(x, T = x^p y)`. -/
theorem ex_2_2_sharpness (p : ℕ) [Fact p.Prime] (D : SharpnessModelData p) :
    (p • D.alpha = 0 ∧ D.alpha ≠ 0) ∧
    (∀ P : D.PrimeDivisor, D.isTameAt D.alpha P) ∧
    D.residueAtYInf ⟨D.alpha, D.alpha_mem_tameP⟩ = -D.chi ∧
    D.resChiX0 (D.residueAtYInf ⟨D.alpha, D.alpha_mem_tameP⟩) ≠ 0 ∧
    ¬ D.isTameAtGauss D.alpha :=
  prove_ex_2_2_sharpness (fun q _ h _ _ => core_norm_derivation_obstruction q h) p D

/-- **Lemma 3.1** (Finite separable Brauer kernel):
For every smooth integral variety `V` over a finite field `k` with function field `F` and every
finite separable extension `E/F` (with no prime-to-`p` degree restriction), `ker(Br(V) → Br(E))`
is finite. -/
theorem lem_3_1_separable_kernel (D : SeparableKernelData) :
    Finite D.resVE.ker :=
  prove_lem_3_1_separable_kernel D

/-- **Theorem 1.2** (Finiteness of bounded-order divisorially tame Brauer groups):
For every smooth integral variety `V` over a finite field `k` of characteristic `p > 0` and
every integer `m ≥ 1`, the `m`-torsion subgroup `T(V)[m] ⊂ Br(V)[m]` of divisorially tame
Brauer classes is finite. -/
theorem thm_1_2_fixed_open_brauer_finite (p : ℕ) [Fact p.Prime] (D : FixedOpenData p)
    (m : ℕ) (hm : 0 < m) :
    Finite (nTorsion (G := D.TV) m) :=
  prove_thm_1_2_fixed_open_brauer_finite core_hensel_rescaling_and_transcendence
    (fun q _ h _ _ => core_norm_derivation_obstruction q h) p D m hm

/-- **Proposition 4.1** (Homomorphism to the divisorially tame Brauer group of the dual model):
For every abelian variety `A/K` over a finitely generated field `K` of characteristic `p > 0`
with dual abelian scheme `ℬ → U`, there is a homomorphism `S_div(A/K) → T(ℬ)` (independent of `m`)
with finite kernel, and consequently `S_div(A/K)[m]` is finite for every `m ≥ 1`. -/
theorem prop_4_1_dual_hom (p : ℕ) [Fact p.Prime] (D : DualAbelianData p) :
    (∃ φ : D.Sdiv →+ D.fixedOpenB.TV, Finite φ.ker) ∧
    (∀ m : ℕ, 0 < m → Finite (nTorsion (G := D.Sdiv) m)) :=
  prove_prop_4_1_dual_hom core_hensel_rescaling_and_transcendence
    (fun q _ h _ _ => core_norm_derivation_obstruction q h) p D

/-- **Theorem 1.3** (Unconditional bounded-torsion finiteness of `S_div(A/K)`):
Independent of the Tate conjecture and resolution of singularities, `S_div(A/K)[m]` is finite
for every positive integer `m` and every abelian variety `A/K` over a finitely generated field
`K` of characteristic `p > 0`. -/
theorem thm_1_3_dual_torsion_finite (p : ℕ) [Fact p.Prime] (D : DualAbelianData p)
    (m : ℕ) (hm : 0 < m) :
    Finite (nTorsion (G := D.Sdiv) m) :=
  prove_thm_1_3_dual_torsion_finite core_hensel_rescaling_and_transcendence
    (fun q _ h _ _ => core_norm_derivation_obstruction q h) p D m hm

/-- **Theorem 1.1(iii)** (Birch–Swinnerton-Dyer rank conjecture in positive characteristic):
For every finitely generated field `K` of characteristic `p > 0` of transcendence degree `d`
and every abelian variety `A/K`, `rk A(K) = ord_{s = d} Φ_1(A/K, s)`. -/
theorem thm_1_1_iii_bsd_rank (p : ℕ) [Fact p.Prime] (D : BSDMainData p) :
    D.mwRankA = D.ordPhiA :=
  prove_thm_1_1_iii_bsd_rank p D

/-- **Theorem 1.1(i)** (Unconditional finiteness of `S_div(A/K)`, including the `p`-primary part):
For every finitely generated field `K` of characteristic `p > 0` and every abelian variety `A/K`,
the divisorial Tate–Shafarevich group `S_div(A/K)` is finite. -/
theorem thm_1_1_i_sha_div_finite (p : ℕ) [Fact p.Prime] (D : BSDMainData p) :
    Finite D.dual.Sdiv :=
  prove_thm_1_1_i_sha_div_finite core_hensel_rescaling_and_transcendence
    (fun q _ h _ _ => core_norm_derivation_obstruction q h) p D

/-- **Theorem 1.1(ii)** (Finiteness under every stricter local triviality condition):
For every set `Σ ⊃ divVal(K)` of valuations of `K` where at each `v ∈ divVal(K)` the overfield
`L_v/K` either satisfies `K ⊂ L_v ⊂ K_v^sh` or equals the completion `K̂_v`, the subgroup
`ker(H^1(K, A) → ∏_{w ∈ Σ} H^1(L_w, A))` is finite (and embeds into `S_div(A/K)`). -/
theorem thm_1_1_ii_stricter_sha_finite (p : ℕ) [Fact p.Prime] (D : BSDMainData p)
    (S : StricterFamilyData D.dual) :
    S.ShaSigma ≤ D.dual.Sdiv ∧ Finite S.ShaSigma :=
  prove_thm_1_1_ii_stricter_sha_finite core_hensel_rescaling_and_transcendence
    (fun q _ h _ _ => core_norm_derivation_obstruction q h) p D S

/-! ### Auxiliary: Abstract interface inhabitation witness -/

/-- Abstract interface inhabitation witness at `p = 2` (and `d = 0, 1`): exhibits concrete
inhabitants of every interface structure in `BSDCharP.Defs.Geometry` (abstract consistency
witness only; does not construct a geometric realization or exercise every branch antecedent). -/
theorem nonvacuity_interface_models :
    Nonempty (ResidueTestData 2) ∧
    Nonempty (SharpnessModelData 2) ∧
    Nonempty SeparableKernelData ∧
    Nonempty (FixedOpenData 2) ∧
    Nonempty (DualAbelianData 2) ∧
    Nonempty CompletionChartData ∧
    (∃ D0 : BSDMainData 2, D0.d = 0) ∧
    (∃ D1 : BSDMainData 2, D1.d = 1 ∧ Nonempty (StricterFamilyData D1.dual)) :=
  prove_nonvacuity_interface_models

end BSDCharP
