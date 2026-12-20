-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDCharP.Defs.Core
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler

/-!
# Derivation `d/dT` on `h(T)^sep` and the norm-derivation obstruction

This module proves `core_norm_derivation_obstruction`:
1. Over any field `h`, the formal derivative `d/dT` on `h[T]` extends to an `h`-derivation
   `D : Derivation h (SepClosureRatFunc h) (SepClosureRatFunc h)` satisfying `D (ratFuncT h) = 1`.
2. In prime characteristic `p`, `D` vanishes identically on `coeffPthPowerSubring h p`, whence
   `ratFuncT h ∉ coeffPthPowerSubring h p` (ruling out both Case (a) and Case (b) of Lemma 2.1).
3. In prime characteristic `p`, `1 + ratFuncT h` is not a `p`-th power in `h(T)^sep`
   (Example 2.2 Gauss valuation obstruction).
4. Prime ramification dichotomy: if `e * f = p` with `p.Prime`, then
   `(e = p ∧ f = 1) ∨ (e = 1 ∧ f = p)`.
-/

public section

namespace BSDCharP.Proofs

open Polynomial TensorProduct

/-- Formal derivative `d/dT` on `h[T]` valued in `SepClosureRatFunc h` as an `h`-derivation. -/
noncomputable def polyDerivToSepClosure (h : Type) [Field h] :
    Derivation h (Polynomial h) (SepClosureRatFunc h) where
  toFun f := algebraMap (Polynomial h) (SepClosureRatFunc h) f.derivative
  map_add' f g := by
    simp only [map_add]
  map_smul' c f := by
    have : IsScalarTower h (Polynomial h) (SepClosureRatFunc h) :=
      IsScalarTower.of_algebraMap_eq' (by
        rw [IsScalarTower.algebraMap_eq h (RatFunc h) (SepClosureRatFunc h),
          IsScalarTower.algebraMap_eq h (Polynomial h) (RatFunc h),
          ← RingHom.comp_assoc,
          ← IsScalarTower.algebraMap_eq (Polynomial h) (RatFunc h) (SepClosureRatFunc h)])
    simp only [derivative_smul, RingHom.id_apply]
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def]
  map_one_eq_zero' := by
    change algebraMap (Polynomial h) (SepClosureRatFunc h) (1 : Polynomial h).derivative = 0
    simp only [derivative_one, map_zero]
  leibniz' f g := by
    change algebraMap (Polynomial h) (SepClosureRatFunc h) (f * g).derivative =
      f • algebraMap (Polynomial h) (SepClosureRatFunc h) g.derivative +
      g • algebraMap (Polynomial h) (SepClosureRatFunc h) f.derivative
    simp only [derivative_mul, map_add, map_mul, Algebra.smul_def]
    ring

/-- Extension of `d/dT` from `h[T]` to `SepClosureRatFunc h` via formal étaleness of
`h[T] → h(T) → h(T)^sep` and `KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale`. -/
noncomputable def sepClosureDerivation (h : Type) [Field h] :
    Derivation h (SepClosureRatFunc h) (SepClosureRatFunc h) := by
  let K1 := SepClosureRatFunc h
  haveI : IsScalarTower h (Polynomial h) K1 :=
    IsScalarTower.of_algebraMap_eq' (by
      rw [IsScalarTower.algebraMap_eq h (RatFunc h) K1,
        IsScalarTower.algebraMap_eq h (Polynomial h) (RatFunc h),
        ← RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq (Polynomial h) (RatFunc h) K1])
  haveI : Algebra.FormallyEtale (Polynomial h) (RatFunc h) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (Polynomial h))
  haveI : Algebra.FormallyEtale (RatFunc h) K1 :=
    Algebra.FormallyEtale.of_isSeparable (RatFunc h) K1
  haveI : Algebra.FormallyEtale (Polynomial h) K1 :=
    Algebra.FormallyEtale.comp (Polynomial h) (RatFunc h) K1
  let d0 : Derivation h (Polynomial h) K1 := polyDerivToSepClosure h
  let φ : KaehlerDifferential h (Polynomial h) →ₗ[Polynomial h] K1 :=
    d0.liftKaehlerDifferential
  let ψ : KaehlerDifferential h K1 →ₗ[K1] K1 :=
    (φ.liftBaseChange K1).comp
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale h (Polynomial h) K1).symm.toLinearMap
  exact ψ.compDer (KaehlerDifferential.D h K1)

theorem sepClosureDerivation_ratFuncT (h : Type) [Field h] :
    sepClosureDerivation h (ratFuncT h) = 1 := by
  let K1 := SepClosureRatFunc h
  have : IsScalarTower h (Polynomial h) K1 :=
    IsScalarTower.of_algebraMap_eq' (by
      rw [IsScalarTower.algebraMap_eq h (RatFunc h) K1,
        IsScalarTower.algebraMap_eq h (Polynomial h) (RatFunc h),
        ← RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq (Polynomial h) (RatFunc h) K1])
  have : Algebra.FormallyEtale (Polynomial h) (RatFunc h) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (Polynomial h))
  have : Algebra.FormallyEtale (RatFunc h) K1 :=
    Algebra.FormallyEtale.of_isSeparable (RatFunc h) K1
  have : Algebra.FormallyEtale (Polynomial h) K1 :=
    Algebra.FormallyEtale.comp (Polynomial h) (RatFunc h) K1
  have hT : ratFuncT h = algebraMap (Polynomial h) K1 (X : Polynomial h) := by
    rw [ratFuncT, ← RatFunc.algebraMap_X, ← IsScalarTower.algebraMap_apply]
  rw [hT]
  change ((polyDerivToSepClosure h).liftKaehlerDifferential.liftBaseChange K1)
    ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale h (Polynomial h) K1).symm
      (KaehlerDifferential.D h K1 (algebraMap (Polynomial h) K1 (X : Polynomial h)))) = 1
  rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_tmul, one_smul, Derivation.liftKaehlerDifferential_comp_D]
  change algebraMap (Polynomial h) K1 (X : Polynomial h).derivative = 1
  rw [derivative_X, map_one]

theorem sepClosureDerivation_eq_zero_of_mem_coeffPthPowerSubring
    (p : ℕ) [Fact p.Prime] (h : Type) [Field h] [CharP h p]
    {x : SepClosureRatFunc h} (hx : x ∈ coeffPthPowerSubring h p) :
    sepClosureDerivation h x = 0 := by
  have : CharP (SepClosureRatFunc h) p :=
    charP_of_injective_algebraMap (algebraMap h (SepClosureRatFunc h)).injective p
  refine Subring.closure_induction
    (p := fun y _ => sepClosureDerivation h y = 0) ?_ ?_ ?_ ?_ ?_ ?_ hx
  · rintro y (⟨r, rfl⟩ | ⟨u, rfl⟩)
    · exact (sepClosureDerivation h).map_algebraMap r
    · dsimp only
      rw [(sepClosureDerivation h).leibniz_pow u p, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  · exact map_zero (sepClosureDerivation h)
  · exact (sepClosureDerivation h).map_one_eq_zero
  · intro a b _ _ ha hb
    rw [map_add, ha, hb, add_zero]
  · intro a _ ha
    rw [map_neg, ha, neg_zero]
  · intro a b _ _ ha hb
    rw [(sepClosureDerivation h).leibniz, ha, hb, smul_zero, smul_zero, add_zero]

/-- Complete proof of `core_norm_derivation_obstruction`. -/
theorem core_norm_derivation_obstruction_proof
    (p : ℕ) [Fact p.Prime] (h : Type) [Field h] [CharP h p] :
    (∃ D : Derivation h (SepClosureRatFunc h) (SepClosureRatFunc h), D (ratFuncT h) = 1) ∧
    (ratFuncT h ∉ coeffPthPowerSubring h p) ∧
    (∀ u : SepClosureRatFunc h, 1 + ratFuncT h ≠ u ^ p) ∧
    (∀ e f : ℕ, e * f = p → (e = p ∧ f = 1) ∨ (e = 1 ∧ f = p)) := by
  refine ⟨⟨sepClosureDerivation h, sepClosureDerivation_ratFuncT h⟩, ?_, ?_, ?_⟩
  · intro hmem
    have h0 := sepClosureDerivation_eq_zero_of_mem_coeffPthPowerSubring p h hmem
    rw [sepClosureDerivation_ratFuncT] at h0
    exact one_ne_zero h0
  · intro u hu
    have hmem : u ^ p ∈ coeffPthPowerSubring h p :=
      Subring.subset_closure (Or.inr ⟨u, rfl⟩)
    have h0 := sepClosureDerivation_eq_zero_of_mem_coeffPthPowerSubring p h hmem
    rw [← hu, map_add, (sepClosureDerivation h).map_one_eq_zero, zero_add,
      sepClosureDerivation_ratFuncT] at h0
    exact one_ne_zero h0
  · intro e f hef
    have hp : p.Prime := Fact.out
    have hdvd : e ∣ p := ⟨f, hef.symm⟩
    rcases hp.eq_one_or_self_of_dvd e hdvd with rfl | rfl
    · right
      exact ⟨rfl, by simpa using hef⟩
    · left
      refine ⟨rfl, ?_⟩
      have hpos : 0 < e := hp.pos
      nlinarith

end BSDCharP.Proofs
