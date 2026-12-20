-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDCharP.Defs.Core
public import BSDCharP.Defs.Geometry

/-!
# Comparator Challenge file

Exact theorem statements for `lake comparator` verification. Every signature matches
`BSDCharP.Paper.Statements` identically, with proof bodies replaced by `sorry`.
-/

public section

namespace BSDCharP

open Polynomial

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
      Function.Injective φ) := by
  sorry

theorem core_norm_derivation_obstruction (p : ℕ) [Fact p.Prime] (h : Type) [Field h] [CharP h p] :
    (∃ D : Derivation h (SepClosureRatFunc h) (SepClosureRatFunc h), D (ratFuncT h) = 1) ∧
    (ratFuncT h ∉ coeffPthPowerSubring h p) ∧
    (∀ u : SepClosureRatFunc h, 1 + ratFuncT h ≠ u ^ p) ∧
    (∀ e f : ℕ, e * f = p → (e = p ∧ f = 1) ∨ (e = 1 ∧ f = p)) := by
  sorry

theorem core_artin_schreier_norm_identity (p : ℕ) [Fact p.Prime]
    (L : Type) [Field L] [CharP L p] (x b y z : L) (hx : x ≠ 0) (hz : z ^ p - z = x⁻¹) :
    (∏ j : ZMod p, (1 + x * b * (z + (j.val : L)))) =
      1 + x ^ (p - 1) * b ^ (p - 1) * (b - 1) ∧
    (b ^ (p - 1) * (b - 1) = x * y →
      (∏ j : ZMod p, (1 + x * b * (z + (j.val : L)))) = 1 + x ^ p * y) ∧
    ((X ^ p - X ^ (p - 1) - C (x * y) : Polynomial L).eval 1 = -(x * y) ∧
      (X ^ p - X ^ (p - 1) - C (x * y) : Polynomial L).derivative.eval 1 = 1) := by
  sorry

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
      0 < e1 * e2 ∧ ∀ x : G, (e1 * e2) • x = 0) := by
  sorry

theorem lem_2_1_residue_unramified (p : ℕ) [Fact p.Prime] (D : ResidueTestData p) :
    ¬ D.isRamifiedAtU := by
  sorry

theorem ex_2_2_sharpness (p : ℕ) [Fact p.Prime] (D : SharpnessModelData p) :
    (p • D.alpha = 0 ∧ D.alpha ≠ 0) ∧
    (∀ P : D.PrimeDivisor, D.isTameAt D.alpha P) ∧
    D.residueAtYInf ⟨D.alpha, D.alpha_mem_tameP⟩ = -D.chi ∧
    D.resChiX0 (D.residueAtYInf ⟨D.alpha, D.alpha_mem_tameP⟩) ≠ 0 ∧
    ¬ D.isTameAtGauss D.alpha := by
  sorry

theorem lem_3_1_separable_kernel (D : SeparableKernelData) :
    Finite D.resVE.ker := by
  sorry

theorem thm_1_2_fixed_open_brauer_finite (p : ℕ) [Fact p.Prime] (D : FixedOpenData p)
    (m : ℕ) (hm : 0 < m) :
    Finite (nTorsion (G := D.TV) m) := by
  sorry

theorem prop_4_1_dual_hom (p : ℕ) [Fact p.Prime] (D : DualAbelianData p) :
    (∃ φ : D.Sdiv →+ D.fixedOpenB.TV, Finite φ.ker) ∧
    (∀ m : ℕ, 0 < m → Finite (nTorsion (G := D.Sdiv) m)) := by
  sorry

theorem thm_1_3_dual_torsion_finite (p : ℕ) [Fact p.Prime] (D : DualAbelianData p)
    (m : ℕ) (hm : 0 < m) :
    Finite (nTorsion (G := D.Sdiv) m) := by
  sorry

theorem thm_1_1_iii_bsd_rank (p : ℕ) [Fact p.Prime] (D : BSDMainData p) :
    D.mwRankA = D.ordPhiA := by
  sorry

theorem thm_1_1_i_sha_div_finite (p : ℕ) [Fact p.Prime] (D : BSDMainData p) :
    Finite D.dual.Sdiv := by
  sorry

theorem thm_1_1_ii_stricter_sha_finite (p : ℕ) [Fact p.Prime] (D : BSDMainData p)
    (S : StricterFamilyData D.dual) :
    S.ShaSigma ≤ D.dual.Sdiv ∧ Finite S.ShaSigma := by
  sorry

theorem nonvacuity_interface_models :
    Nonempty (ResidueTestData 2) ∧
    Nonempty (SharpnessModelData 2) ∧
    Nonempty SeparableKernelData ∧
    Nonempty (FixedOpenData 2) ∧
    Nonempty (DualAbelianData 2) ∧
    Nonempty CompletionChartData ∧
    (∃ D0 : BSDMainData 2, D0.d = 0) ∧
    (∃ D1 : BSDMainData 2, D1.d = 1 ∧ Nonempty (StricterFamilyData D1.dual)) := by
  sorry

end BSDCharP
