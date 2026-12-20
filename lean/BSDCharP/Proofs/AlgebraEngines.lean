-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDCharP.Defs.Core
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.Ring

/-!
# Proof of the pure-Mathlib algebraic, group-theoretic, and linear-algebra engines
-/

public section

namespace BSDCharP

/-- (1) Nakayama equality for finite modules over a local ring. -/
theorem prove_nakayama_local {R M : Type} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] (N : Submodule R M)
    (h : N ⊔ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R M)) = ⊤) : N = ⊤ := by
  have hjac : IsLocalRing.maximalIdeal R ≤ Ideal.jacobson ⊥ := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
  have hle : (⊤ : Submodule R M) ≤ N :=
    Submodule.le_of_le_smul_of_le_jacobson_bot
      (Module.Finite.fg_top (R := R) (M := M)) hjac (by rw [h])
  exact top_le_iff.mp hle

/-- (2a) Every finitely generated `n`-torsion (`n > 0`) abelian group is `Finite`. -/
theorem prove_finite_of_fg_of_nsmul_eq_zero {G : Type} [AddCommGroup G] [Module.Finite ℤ G]
    (n : ℕ) (hn : 0 < n) (hkill : ∀ x : G, n • x = 0) : Finite G := by
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := ℤ) (M := G)
  have hsurj : Function.Surjective (fun f : S → Fin n => ∑ s : S, (f s : ℕ) • (s : G)) := by
    intro x
    have hx : x ∈ Submodule.span ℤ (S : Set G) := by rw [hS]; trivial
    rw [Submodule.mem_span_finset] at hx
    obtain ⟨c, _, hc⟩ := hx
    refine ⟨fun s => ⟨(c s.1 % (n : ℤ)).toNat, ?_⟩, ?_⟩
    · have hnn : 0 ≤ c s.1 % (n : ℤ) := Int.emod_nonneg _ (by omega)
      have hlt : c s.1 % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos _ (by omega)
      omega
    · rw [← hc, ← Finset.sum_attach S]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      have hdiv : c s.1 = (n : ℤ) * (c s.1 / (n : ℤ)) + c s.1 % (n : ℤ) :=
        (Int.mul_ediv_add_emod (c s.1) (n : ℤ)).symm
      have hnn : 0 ≤ c s.1 % (n : ℤ) := Int.emod_nonneg _ (by omega)
      have htoNat : (((c s.1 % (n : ℤ)).toNat : ℕ) : ℤ) = c s.1 % (n : ℤ) :=
        Int.toNat_of_nonneg hnn
      change ((c s.1 % (n : ℤ)).toNat : ℕ) • (s : G) = c s.1 • (s : G)
      conv_rhs => rw [hdiv]
      rw [add_smul, mul_smul]
      have hkillZ : (n : ℤ) • ((c s.1 / (n : ℤ)) • (s : G)) = 0 := by
        rw [natCast_zsmul]
        exact hkill _
      rw [hkillZ, zero_add, ← natCast_zsmul, htoNat]
  exact Finite.of_surjective _ hsurj

/-- (2b) Every torsion homomorphic image of a subgroup of a finitely generated abelian group is `Finite`. -/
theorem prove_finite_range_of_fg_torsion {M H : Type} [AddCommGroup M] [Module.Finite ℤ M]
    [AddCommGroup H] (S : AddSubgroup M) (φ : S →+ H) (htor : IsAddTorsion H) :
    Finite φ.range := by
  have : IsNoetherian ℤ M := isNoetherian_of_isNoetherianRing_of_finite ℤ M
  let Smod : Submodule ℤ M := S.toIntSubmodule
  have hSfg : Module.Finite ℤ Smod := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian Smod)
  let ψ : Smod →ₗ[ℤ] H :=
    { toFun := fun x => φ ⟨x.1, x.2⟩
      map_add' := fun a b => φ.map_add ⟨a.1, a.2⟩ ⟨b.1, b.2⟩
      map_smul' := fun r a => by
        change φ (r • (⟨a.1, a.2⟩ : S)) = r • φ ⟨a.1, a.2⟩
        exact map_zsmul φ r ⟨a.1, a.2⟩ }
  have hRfg : Module.Finite ℤ (LinearMap.range ψ) := Module.Finite.range ψ
  obtain ⟨T, hT⟩ := Module.Finite.fg_top (R := ℤ) (M := LinearMap.range ψ)
  have hex : ∀ t : T, ∃ k : ℕ, 0 < k ∧ k • (t : LinearMap.range ψ) = 0 := by
    intro t
    obtain ⟨k, hkpos, hk⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (htor t.1.1)
    refine ⟨k, hkpos, ?_⟩
    apply Subtype.ext
    simpa using hk
  choose k hkpos hk using hex
  set N : ℕ := ∏ t : T, k t
  have hNpos : 0 < N := Finset.prod_pos (fun t _ => hkpos t)
  have hNkill : ∀ y : LinearMap.range ψ, N • y = 0 := by
    intro y
    have hy : y ∈ Submodule.span ℤ (T : Set (LinearMap.range ψ)) := by rw [hT]; trivial
    rw [Submodule.mem_span_finset] at hy
    obtain ⟨c, _, hcy⟩ := hy
    rw [← hcy, Finset.smul_sum]
    refine Finset.sum_eq_zero (fun t ht => ?_)
    have hdvd : k ⟨t, ht⟩ ∣ N := Finset.dvd_prod_of_mem k (Finset.mem_univ (⟨t, ht⟩ : T))
    obtain ⟨q, hq⟩ := hdvd
    have htk : k ⟨t, ht⟩ • t = 0 := hk ⟨t, ht⟩
    rw [hq, mul_smul, smul_comm (k ⟨t, ht⟩) q, smul_comm (k ⟨t, ht⟩) (c t), htk, smul_zero, smul_zero]
  have hfinR : Finite (LinearMap.range ψ) := prove_finite_of_fg_of_nsmul_eq_zero N hNpos hNkill
  let emb : φ.range → LinearMap.range ψ := fun y =>
    ⟨y.1, by
      obtain ⟨x, hx⟩ := y.2
      exact ⟨⟨x.1, x.2⟩, hx⟩⟩
  have hemb : Function.Injective emb := fun a b hab => Subtype.ext (congr_arg Subtype.val hab)
  exact Finite.of_injective emb hemb

/-- (4) Exact-sequence finiteness: `A → B → C` exact at `B` with `A, C` finite implies `B` finite. -/
theorem prove_finite_of_exact {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Finite A] [Finite C] (f : A →+ B) (g : B →+ C)
    (hex : ∀ b : B, g b = 0 → ∃ a : A, f a = b) : Finite B := by
  classical
  have : Finite g.ker := by
    have hsurj : Function.Surjective (fun a : A => if h : g (f a) = 0 then (⟨f a, h⟩ : g.ker) else 0) := by
      rintro ⟨b, hb⟩
      obtain ⟨a, ha⟩ := hex b hb
      refine ⟨a, ?_⟩
      have hga : g (f a) = 0 := by rw [ha]; exact hb
      simp only [hga, ↓reduceDIte]
      exact Subtype.ext ha
    exact Finite.of_surjective _ hsurj
  have : Finite g.range := Subtype.finite
  let qEquiv : B ⧸ g.ker ≃+ g.range := QuotientAddGroup.quotientKerEquivRange g
  have : Finite (B ⧸ g.ker) := Finite.of_equiv _ qEquiv.toEquiv.symm
  let equivProd : B ≃ (B ⧸ g.ker) × g.ker := by
    have hsurj : Function.Surjective (QuotientAddGroup.mk' g.ker) :=
      QuotientAddGroup.mk'_surjective g.ker
    let sec : (B ⧸ g.ker) → B := Function.surjInv hsurj
    refine
      { toFun := fun b =>
          (QuotientAddGroup.mk' g.ker b,
            ⟨b - sec (QuotientAddGroup.mk' g.ker b), by
              change g (b - sec (QuotientAddGroup.mk' g.ker b)) = 0
              have hq : QuotientAddGroup.mk' g.ker (sec (QuotientAddGroup.mk' g.ker b)) =
                  QuotientAddGroup.mk' g.ker b := Function.surjInv_eq hsurj _
              have hmem : b - sec (QuotientAddGroup.mk' g.ker b) ∈ g.ker := by
                rw [← QuotientAddGroup.eq_iff_sub_mem]
                exact hq.symm
              exact hmem⟩)
        invFun := fun p => sec p.1 + p.2.1
        left_inv := fun b => by simp
        right_inv := fun ⟨q, ⟨k, hk⟩⟩ => by
          have hq : QuotientAddGroup.mk' g.ker (sec q + k) = q := by
            rw [map_add, Function.surjInv_eq hsurj q]
            have hk0 : QuotientAddGroup.mk' g.ker k = 0 :=
              (QuotientAddGroup.eq_zero_iff k).mpr hk
            rw [hk0, add_zero]
          ext
          · exact hq
          · simp [hq] }
  exact Finite.of_equiv _ equivProd.symm

/-- (3) Prime-factor induction: `Finite G[ℓ]` for all primes `ℓ` implies `Finite G[m]` for all `m > 0`. -/
theorem prove_nTorsion_finite_of_prime {G : Type} [AddCommGroup G]
    (hprime : ∀ ℓ : ℕ, ℓ.Prime → Finite (nTorsion (G := G) ℓ)) :
    ∀ m : ℕ, 0 < m → Finite (nTorsion (G := G) m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases hm1 : m = 1
    · subst hm1
      have : Subsingleton (nTorsion (G := G) 1) := by
        constructor
        rintro ⟨a, ha⟩ ⟨b, hb⟩
        have ha0 : a = 0 := by simpa [mem_nTorsion_iff] using ha
        have hb0 : b = 0 := by simpa [mem_nTorsion_iff] using hb
        exact Subtype.ext (ha0.trans hb0.symm)
      exact Finite.of_subsingleton
    · let ℓ := m.minFac
      have hℓp : ℓ.Prime := Nat.minFac_prime (by omega)
      have hℓdvd : ℓ ∣ m := Nat.minFac_dvd m
      obtain ⟨k, hk⟩ := hℓdvd
      have hkpos : 0 < k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0, mul_zero] at hk
        omega
      have hklt : k < m := by
        have hℓ2 : 2 ≤ ℓ := hℓp.two_le
        calc
          k = 1 * k := (one_mul k).symm
          _ < ℓ * k := Nat.mul_lt_mul_of_pos_right (by omega) hkpos
          _ = m := hk.symm
      have : Finite (nTorsion (G := G) ℓ) := hprime ℓ hℓp
      have : Finite (nTorsion (G := G) k) := ih k hklt hkpos
      let incl : nTorsion (G := G) ℓ →+ nTorsion (G := G) m :=
        { toFun := fun ⟨x, hx⟩ => ⟨x, by
            rw [mem_nTorsion_iff] at hx ⊢
            rw [hk, mul_comm, mul_smul, hx, smul_zero]⟩
          map_zero' := by ext; rfl
          map_add' := fun _ _ => by ext; rfl }
      let mulL : nTorsion (G := G) m →+ nTorsion (G := G) k :=
        { toFun := fun ⟨x, hx⟩ => ⟨ℓ • x, by
            rw [mem_nTorsion_iff] at hx ⊢
            rw [← mul_smul, mul_comm, ← hk]
            exact hx⟩
          map_zero' := by ext; simp
          map_add' := fun _ _ => by ext; simp [smul_add] }
      exact prove_finite_of_exact incl mulL (by
        rintro ⟨x, hx⟩ hmul
        have hℓx : ℓ • x = 0 := congr_arg Subtype.val hmul
        exact ⟨⟨x, (mem_nTorsion_iff (m := ℓ)).mpr hℓx⟩, rfl⟩)

/-- (5) Split-section normalization `b ↦ b - f*(e* b)`. -/
theorem prove_split_section_normalization {S X : Type} [AddCommGroup S] [AddCommGroup X]
    (fStar : S →+ X) (eStar : X →+ S) (hsec : ∀ s : S, eStar (fStar s) = s) :
    (∀ b : X, b = fStar (eStar b) + (b - fStar (eStar b)) ∧ eStar (b - fStar (eStar b)) = 0) ∧
    (∀ b : X, b ∈ fStar.range → b ∈ eStar.ker → b = 0) := by
  constructor
  · intro b
    refine ⟨by abel, ?_⟩
    rw [map_sub, hsec, sub_self]
  · intro b ⟨s, hs⟩ hker
    have hs0 : s = 0 := by
      have h1 : eStar (fStar s) = 0 := by rw [hs]; exact hker
      rwa [hsec] at h1
    rw [← hs, hs0, map_zero]

/-- (6) Abhyankar transcendence-degree arithmetic squeeze. -/
theorem prove_abhyankar_squeeze (tk tw tv dimB : ℕ)
    (_h1 : 1 ≤ tk) (h2 : tw + 1 = tk + dimB) (h3 : tw ≤ tv + dimB) (h4 : tv + 1 ≤ tk) :
    tv + 1 = tk := by
  omega

/-- (7) Characteristic-0 isogeny invariance of `det(1 - t • σ)`. -/
theorem prove_isogeny_det_eq {Q V W : Type} [Field Q] [CharZero Q]
    [AddCommGroup V] [Module Q V] [Module.Finite Q V]
    [AddCommGroup W] [Module Q W] [Module.Finite Q W]
    (σV : V →ₗ[Q] V) (σW : W →ₗ[Q] W)
    (φ : V →ₗ[Q] W) (η : W →ₗ[Q] V) (n : ℕ) (hn : 0 < n)
    (hηφ : ∀ v : V, η (φ v) = (n : Q) • v)
    (hφη : ∀ w : W, φ (η w) = (n : Q) • w)
    (heq : ∀ v : V, φ (σV v) = σW (φ v)) (t : Q) :
    (LinearMap.id - t • σV).det = (LinearMap.id - t • σW).det := by
  have hnQ : (n : Q) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  let e : V ≃ₗ[Q] W :=
    { toLinearMap := φ
      invFun := fun w => (n : Q)⁻¹ • η w
      left_inv := fun v => by
        simp [hηφ, smul_smul, inv_mul_cancel₀ hnQ]
      right_inv := fun w => by
        simp [map_smul, hφη, smul_smul, inv_mul_cancel₀ hnQ] }
  have hconj : e.conj (LinearMap.id - t • σV) = LinearMap.id - t • σW := by
    ext w
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, LinearMap.smul_apply]
    change φ (e.symm w - t • σV (e.symm w)) = w - t • σW w
    rw [map_sub, map_smul, heq]
    have hew : φ (e.symm w) = w := e.apply_symm_apply w
    rw [hew]
  rw [← hconj, LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj]

/-- (8) Weil RH nonvanishing at `s = 0`: `‖λ_i‖ = √q` with `q ≥ 2` implies `∏ (1 - λ_i) ≠ 0`. -/
theorem prove_weil_det_ne_zero (n q : ℕ) (eigs : Fin n → ℂ)
    (hq : 2 ≤ q) (hnorm : ∀ i : Fin n, ‖eigs i‖ = Real.sqrt (q : ℝ)) :
    (∏ i : Fin n, (1 - eigs i)) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro i _ hzero
  have heq : eigs i = 1 := (sub_eq_zero.mp hzero).symm
  have h1 : ‖eigs i‖ = 1 := by rw [heq, norm_one]
  rw [hnorm i] at h1
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hlt : (1 : ℝ) < Real.sqrt (q : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  linarith

/-- (9) Exponent-product assembly: `exp(H) | e1` and `exp(G/H) | e2` imply `exp(G) | e1 * e2`. -/
theorem prove_exponent_product {G : Type} [AddCommGroup G] (H : AddSubgroup G)
    (e1 e2 : ℕ) (he1 : 0 < e1) (he2 : 0 < e2)
    (hH : ∀ x ∈ H, e1 • x = 0) (hQ : ∀ x : G, e2 • x ∈ H) :
    0 < e1 * e2 ∧ ∀ x : G, (e1 * e2) • x = 0 := by
  refine ⟨Nat.mul_pos he1 he2, fun x => ?_⟩
  rw [mul_smul]
  exact hH (e2 • x) (hQ x)

theorem prove_core_algebra_group_and_linear_engines :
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
  ⟨fun _ _ _ _ _ _ _ N h => prove_nakayama_local N h,
   fun _ _ _ n hn hk => prove_finite_of_fg_of_nsmul_eq_zero n hn hk,
   fun _ _ _ _ _ S φ ht => prove_finite_range_of_fg_torsion S φ ht,
   fun _ _ hp => prove_nTorsion_finite_of_prime hp,
   fun _ _ _ _ _ _ _ _ f g hex => prove_finite_of_exact f g hex,
   fun _ _ _ _ fStar eStar hs => prove_split_section_normalization fStar eStar hs,
   prove_abhyankar_squeeze,
   fun _ _ _ _ _ _ _ _ _ _ _ σV σW φ η n hn h1 h2 h3 t =>
     prove_isogeny_det_eq σV σW φ η n hn h1 h2 h3 t,
   prove_weil_det_ne_zero,
   fun _ _ H e1 e2 h1 h2 hH hQ => prove_exponent_product H e1 e2 h1 h2 hH hQ⟩

end BSDCharP
