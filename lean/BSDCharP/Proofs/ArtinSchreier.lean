-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDCharP.Defs.Core
public import BSDCharP.Defs.Geometry
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Proof of the Artin–Schreier norm identity
-/

public section

namespace BSDCharP

open Polynomial

private lemma zmod_cast_neg {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [CharP L p]
    (j : ZMod p) : (((-j).val : ℕ) : L) = -((j.val : ℕ) : L) := by
  have hcast : ∀ a : ZMod p, ((a.val : ℕ) : L) = ZMod.castHom (dvd_refl p) L a := by
    intro a
    rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  rw [hcast (-j), hcast j, map_neg]

private lemma prod_X_sub_zmod {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [CharP L p] :
    (∏ j : ZMod p, (X - C ((j.val : ℕ) : L) : Polynomial L)) = X ^ p - X := by
  have hp : p.Prime := Fact.out
  have hmonic_rhs : (X ^ p - X : Polynomial L).Monic := by
    have hlt : (X : Polynomial L).degree < (X ^ p : Polynomial L).degree := by
      rw [degree_X_pow, degree_X]
      exact_mod_cast hp.one_lt
    exact (monic_X_pow p).sub_of_left hlt
  have hmonic_lhs : (∏ j : ZMod p, (X - C ((j.val : ℕ) : L) : Polynomial L)).Monic :=
    monic_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)
  have hroots : ∀ j : ZMod p, (X ^ p - X : Polynomial L).IsRoot ((j.val : ℕ) : L) := by
    intro j
    rw [IsRoot.def, eval_sub, eval_pow, eval_X]
    have hf : (((j.val : ℕ) : L) ^ p) = ((j.val : ℕ) : L) := by
      have hcast : ((j.val : ℕ) : L) = ZMod.castHom (dvd_refl p) L j := by
        rw [ZMod.castHom_apply, ZMod.cast_eq_val]
      rw [hcast, ← map_pow, ZMod.pow_card]
    rw [hf, sub_self]
  have hinj : Function.Injective (fun j : ZMod p => ((j.val : ℕ) : L)) := by
    intro a b hab
    dsimp only at hab
    have hcast : ∀ x : ZMod p, ((x.val : ℕ) : L) = ZMod.castHom (dvd_refl p) L x := by
      intro x
      rw [ZMod.castHom_apply, ZMod.cast_eq_val]
    rw [hcast a, hcast b] at hab
    exact (ZMod.castHom (dvd_refl p) L).injective hab
  have hdvd : (∏ j : ZMod p, (X - C ((j.val : ℕ) : L) : Polynomial L)) ∣ (X ^ p - X) := by
    refine Finset.prod_dvd_of_coprime ?_ (fun j _ => dvd_iff_isRoot.mpr (hroots j))
    intro a _ b _ hab
    exact pairwise_coprime_X_sub_C hinj hab
  have hdeg_lhs : (∏ j : ZMod p, (X - C ((j.val : ℕ) : L) : Polynomial L)).natDegree = p := by
    rw [natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)]
    simp [ZMod.card]
  have hdeg_rhs : (X ^ p - X : Polynomial L).natDegree = p := by
    have hlt : (X : Polynomial L).natDegree < (X ^ p : Polynomial L).natDegree := by
      rw [natDegree_X_pow, natDegree_X]
      exact hp.one_lt
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
  exact (eq_of_monic_of_dvd_of_natDegree_le hmonic_lhs hmonic_rhs hdvd
    (by rw [hdeg_lhs, hdeg_rhs])).symm

private lemma prod_add_zmod {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [CharP L p] (w : L) :
    (∏ j : ZMod p, (w + ((j.val : ℕ) : L))) = w ^ p - w := by
  have h1 : (∏ j : ZMod p, (w + ((j.val : ℕ) : L))) =
      ∏ j : ZMod p, (w - ((j.val : ℕ) : L)) := by
    refine Fintype.prod_equiv (Equiv.neg (ZMod p)) _ _ (fun j => ?_)
    simp only [Equiv.neg_apply, zmod_cast_neg, sub_neg_eq_add]
  rw [h1]
  have h2 := congr_arg (Polynomial.eval w) (prod_X_sub_zmod (p := p) (L := L))
  simpa [eval_prod, eval_sub, eval_X, eval_C, eval_pow] using h2

theorem prove_core_artin_schreier_norm_identity (p : ℕ) [Fact p.Prime]
    (L : Type) [Field L] [CharP L p] (x b y z : L) (hx : x ≠ 0) (hz : z ^ p - z = x⁻¹) :
    (∏ j : ZMod p, (1 + x * b * (z + (j.val : L)))) =
      1 + x ^ (p - 1) * b ^ (p - 1) * (b - 1) ∧
    (b ^ (p - 1) * (b - 1) = x * y →
      (∏ j : ZMod p, (1 + x * b * (z + (j.val : L)))) = 1 + x ^ p * y) ∧
    ((X ^ p - X ^ (p - 1) - C (x * y) : Polynomial L).eval 1 = -(x * y) ∧
      (X ^ p - X ^ (p - 1) - C (x * y) : Polynomial L).derivative.eval 1 = 1) := by
  have hp : p.Prime := Fact.out
  have hp1 : 1 ≤ p - 1 := Nat.le_sub_of_add_le hp.two_le
  have hp_sub : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
  have hnorm : (∏ j : ZMod p, (1 + x * b * (z + (j.val : L)))) =
      1 + x ^ (p - 1) * b ^ (p - 1) * (b - 1) := by
    by_cases hb0 : b = 0
    · subst hb0
      have h0pow : (0 : L) ^ (p - 1) = 0 := zero_pow (Nat.ne_of_gt hp1)
      simp [h0pow]
    · set c : L := x * b
      have hc : c ≠ 0 := mul_ne_zero hx hb0
      have hrew : ∀ j : ZMod p, 1 + c * (z + (j.val : L)) = c * ((z + c⁻¹) + (j.val : L)) := by
        intro j
        rw [mul_add, mul_add, mul_add, mul_inv_cancel₀ hc]
        ring
      calc
        (∏ j : ZMod p, (1 + x * b * (z + (j.val : L))))
            = ∏ j : ZMod p, (c * ((z + c⁻¹) + (j.val : L))) := by
              refine Finset.prod_congr rfl (fun j _ => hrew j)
        _ = c ^ p * ∏ j : ZMod p, ((z + c⁻¹) + (j.val : L)) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ZMod.card]
        _ = c ^ p * ((z + c⁻¹) ^ p - (z + c⁻¹)) := by
              rw [prod_add_zmod]
        _ = c ^ p * ((z ^ p - z) + (c⁻¹) ^ p - c⁻¹) := by
              rw [add_pow_char]
              ring
        _ = c ^ p * (x⁻¹ + (c⁻¹) ^ p - c⁻¹) := by
              rw [hz]
        _ = c ^ p * x⁻¹ + c ^ p * (c⁻¹) ^ p - c ^ p * c⁻¹ := by ring
        _ = (x ^ p * x⁻¹) * b ^ p + 1 - c ^ (p - 1) := by
              have h1 : c ^ p * (c⁻¹) ^ p = 1 := by
                rw [← mul_pow, mul_inv_cancel₀ hc, one_pow]
              have h2 : c ^ p * c⁻¹ = c ^ (p - 1) := by
                conv_lhs => rw [← hp_sub, pow_succ]
                rw [mul_assoc, mul_inv_cancel₀ hc, mul_one]
              have h3 : c ^ p * x⁻¹ = (x ^ p * x⁻¹) * b ^ p := by
                dsimp [c]; rw [mul_pow]; ring
              rw [h1, h2, h3]
        _ = x ^ (p - 1) * (b ^ (p - 1) * b) + 1 - x ^ (p - 1) * b ^ (p - 1) := by
              have hxpow : x ^ p * x⁻¹ = x ^ (p - 1) := by
                conv_lhs => rw [← hp_sub, pow_succ]
                rw [mul_assoc, mul_inv_cancel₀ hx, mul_one]
              have hbpow : b ^ p = b ^ (p - 1) * b := by
                conv_lhs => rw [← hp_sub, pow_succ]
              have hcpow : c ^ (p - 1) = x ^ (p - 1) * b ^ (p - 1) := mul_pow x b (p - 1)
              rw [hxpow, hbpow, hcpow]
        _ = 1 + x ^ (p - 1) * b ^ (p - 1) * (b - 1) := by ring
  refine ⟨hnorm, ?_, ?_, ?_⟩
  · intro hbeq
    rw [hnorm, mul_assoc, hbeq]
    have hxpow : x ^ (p - 1) * x = x ^ p := by rw [← pow_succ, hp_sub]
    calc
      1 + x ^ (p - 1) * (x * y) = 1 + (x ^ (p - 1) * x) * y := by ring
      _ = 1 + x ^ p * y := by rw [hxpow]
  · simp [eval_sub, eval_pow, eval_X, eval_C]
  · rw [derivative_sub, derivative_sub, derivative_X_pow, derivative_X_pow, derivative_C,
      eval_sub, eval_sub, eval_mul, eval_mul, eval_C, eval_C, eval_pow, eval_pow, eval_X,
      one_pow, one_pow, mul_one, mul_one, eval_zero, sub_zero, CharP.cast_eq_zero L p, zero_sub]
    have hpm1 : ((1 : ℕ) : L) + ((p - 1 : ℕ) : L) = 0 := by
      rw [← Nat.cast_add, add_comm, hp_sub, CharP.cast_eq_zero L p]
    rw [Nat.cast_one] at hpm1
    exact neg_eq_iff_add_eq_zero.mpr (by rw [add_comm]; exact hpm1)

end BSDCharP
