-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDCharP.Defs.Core
public import BSDCharP.Defs.Geometry
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Rescaled Hensel lifting, transcendence, and completion approximation

This module proves `core_hensel_rescaling_and_transcendence`:
1. Non-monic Hensel lifting (`f(Z) ≡ Z mod m`) deduced directly from Mathlib's monic
   `HenselianLocalRing` via shifting by `-1` and reversing the polynomial.
2. Single-parameter Taylor-rescaled Hensel lifting for `LocalPoly` charts (Lemma 2.1 Step 2).
3. Transcendence of `π^N T` and `π^N T^2` over `E` in all characteristics including `p = 2`.
4. Multi-variable completion-to-henselization Hensel approximation on `CompletionChartData`
   (Theorem 1.1(ii)).
-/

public section

namespace BSDCharP.Proofs

open Polynomial

/-! ### Part 1: Non-monic Hensel lifting from Mathlib's `HenselianLocalRing` -/

private theorem not_one_mem_maximalIdeal (R : Type) [CommRing R] [IsLocalRing R] :
    (1 : R) ∉ IsLocalRing.maximalIdeal R := by
  intro h1
  exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
    (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)

private theorem isUnit_of_add_one_mem_maximalIdeal {R : Type} [CommRing R] [IsLocalRing R]
    {a : R} (ha : a + 1 ∈ IsLocalRing.maximalIdeal R) : IsUnit a := by
  rw [← IsLocalRing.notMem_maximalIdeal]
  intro hmem
  have h1 : (1 : R) = (a + 1) - a := by ring
  exact not_one_mem_maximalIdeal R (h1 ▸ Ideal.sub_mem _ ha hmem)

private theorem isUnit_of_sub_one_mem_maximalIdeal {R : Type} [CommRing R] [IsLocalRing R]
    {a : R} (ha : a - 1 ∈ IsLocalRing.maximalIdeal R) : IsUnit a := by
  rw [← IsLocalRing.notMem_maximalIdeal]
  intro hmem
  have h1 : (1 : R) = a - (a - 1) := by ring
  exact not_one_mem_maximalIdeal R (h1 ▸ Ideal.sub_mem _ hmem ha)

theorem nonmonic_hensel_of_reduce_X
    (R : Type) [CommRing R] [HenselianLocalRing R] (f : Polynomial R)
    (h0 : f.coeff 0 ∈ IsLocalRing.maximalIdeal R)
    (h1 : f.coeff 1 - 1 ∈ IsLocalRing.maximalIdeal R)
    (hge : ∀ j : ℕ, 2 ≤ j → f.coeff j ∈ IsLocalRing.maximalIdeal R) :
    ∃ z : R, f.IsRoot z ∧ z ∈ IsLocalRing.maximalIdeal R := by
  let m := IsLocalRing.maximalIdeal R
  let d := f.natDegree
  have hd : 1 ≤ d := by
    by_contra hlt
    have hd0 : d = 0 := by omega
    have hc1 : f.coeff 1 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp [hc1] at h1
  let g : Polynomial R := f.comp (X - 1)
  have hg_deg : g.natDegree ≤ d := by
    have hX1 : (X - 1 : Polynomial R).natDegree ≤ 1 := by
      refine le_trans (natDegree_sub_le _ _) ?_
      simp
    calc g.natDegree ≤ f.natDegree * (X - 1 : Polynomial R).natDegree := natDegree_comp_le
      _ ≤ d * 1 := Nat.mul_le_mul_left d hX1
      _ = d := Nat.mul_one d
  have hg_coeff0 : g.coeff 0 = f.eval (-1) := by
    rw [coeff_zero_eq_eval_zero, eval_comp]
    simp
  have hu_add : g.coeff 0 + 1 ∈ m := by
    rw [hg_coeff0, eval_eq_sum_range]
    have hsplit := (Finset.sum_range_add_sum_Ico (fun j => f.coeff j * (-1 : R) ^ j)
      (show 2 ≤ d + 1 by omega)).symm
    rw [hsplit]
    have hfirst : (∑ j ∈ Finset.range 2, f.coeff j * (-1 : R) ^ j) + 1 =
        f.coeff 0 - (f.coeff 1 - 1) := by
      simp [Finset.sum_range_succ]
      ring
    have heq : (∑ j ∈ Finset.range 2, f.coeff j * (-1 : R) ^ j) +
        (∑ j ∈ Finset.Ico 2 (d + 1), f.coeff j * (-1 : R) ^ j) + 1 =
        (f.coeff 0 - (f.coeff 1 - 1)) +
        ∑ j ∈ Finset.Ico 2 (d + 1), f.coeff j * (-1 : R) ^ j := by
      rw [← hfirst]
      ring
    rw [heq]
    refine Ideal.add_mem m (Ideal.sub_mem m h0 h1) ?_
    refine Submodule.sum_mem m ?_
    intro j hj
    exact Ideal.mul_mem_right _ m (hge j (Finset.mem_Ico.mp hj).1)
  have hu_unit : IsUnit (g.coeff 0) := isUnit_of_add_one_mem_maximalIdeal hu_add
  obtain ⟨uUnit, huUnit⟩ := hu_unit
  let uInv : R := ↑uUnit⁻¹
  have huInv_mul : uInv * g.coeff 0 = 1 := by
    rw [← huUnit]; exact Units.inv_mul uUnit
  have hu_mul_inv : g.coeff 0 * uInv = 1 := by
    rw [← huUnit]; exact Units.mul_inv uUnit
  let P : Polynomial R :=
    C uInv * ∑ j ∈ Finset.range (d + 1), C (g.coeff j) * X ^ (d - j)
  have hP_deg : P.natDegree ≤ d := by
    refine le_trans (natDegree_C_mul_le _ _) ?_
    refine natDegree_sum_le_of_forall_le _ _ ?_
    intro j _
    exact le_trans (natDegree_C_mul_X_pow_le _ _) (Nat.sub_le d j)
  have hP_coeffd : P.coeff d = 1 := by
    simp only [P, coeff_C_mul, finsetSum_coeff]
    have hterm : ∀ j ∈ Finset.range (d + 1),
        g.coeff j * (X ^ (d - j)).coeff d = if d = d - j then g.coeff j else 0 := by
      intro j _
      rw [coeff_X_pow]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm]
    have hsum : (∑ j ∈ Finset.range (d + 1), if d = d - j then g.coeff j else 0) = g.coeff 0 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j hj hne
        have hjle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have : d ≠ d - j := by omega
        simp [this]
      · intro h0not
        exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ d)) h0not
    rw [hsum, huInv_mul]
  have hP_monic : P.Monic := monic_of_natDegree_le_of_coeff_eq_one d hP_deg hP_coeffd
  have hP_eval1 : P.eval 1 ∈ m := by
    have hgeval1 : g.eval 1 = f.coeff 0 := by
      simp [g, eval_comp, coeff_zero_eq_eval_zero]
    have hev : P.eval 1 = uInv * g.eval 1 := by
      simp only [P, eval_mul, eval_C, eval_finsetSum, eval_pow, eval_X, one_pow, mul_one]
      congr 1
      rw [eval_eq_sum_range' (Nat.lt_succ_of_le hg_deg)]
      simp
    rw [hev, hgeval1]
    exact Ideal.mul_mem_left m uInv h0
  have hP_deriv1 : IsUnit (P.derivative.eval 1) := by
    have hder : P.derivative.eval 1 = uInv * ((d : R) * f.coeff 0 - f.coeff 1) := by
      have hPder : P.derivative =
          C uInv * ∑ j ∈ Finset.range (d + 1),
            C (g.coeff j) * (C ((d - j : ℕ) : R) * X ^ (d - j - 1)) := by
        simp only [P, derivative_C_mul, map_sum, derivative_X_pow]
      rw [hPder]
      simp only [eval_mul, eval_C, eval_finsetSum, eval_pow, eval_X, one_pow, mul_one]
      congr 1
      have hsub : ∀ j ∈ Finset.range (d + 1),
          g.coeff j * ((d - j : ℕ) : R) = (d : R) * g.coeff j - g.coeff j * (j : R) := by
        intro j hj
        have hjle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [Nat.cast_sub hjle]
        ring
      rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have h1sum : ∑ j ∈ Finset.range (d + 1), g.coeff j = f.coeff 0 := by
        have := eval_eq_sum_range' (p := g) (n := d + 1) (Nat.lt_succ_of_le hg_deg) 1
        simp only [one_pow, mul_one] at this
        rw [← this]
        simp [g, eval_comp, coeff_zero_eq_eval_zero]
      have h2sum : ∑ j ∈ Finset.range (d + 1), g.coeff j * (j : R) = f.coeff 1 := by
        have hgd : g.derivative.eval 1 = f.coeff 1 := by
          have : g.derivative = f.derivative.comp (X - 1) := by
            simp [g, derivative_comp]
          rw [this, eval_comp]
          simp [← coeff_zero_eq_eval_zero, coeff_derivative]
        rw [← hgd]
        rw [eval_eq_sum_range' (p := g.derivative) (n := d) (by
          have := natDegree_derivative_le (p := g); omega)]
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, mul_zero, add_zero, one_pow, mul_one, coeff_derivative]
        refine Finset.sum_congr rfl ?_
        intro k _
        push_cast
        ring
      rw [h1sum, h2sum]
    rw [hder]
    have huInv_unit : IsUnit uInv := uUnit⁻¹.isUnit
    have hfac_unit : IsUnit ((d : R) * f.coeff 0 - f.coeff 1) := by
      refine isUnit_of_add_one_mem_maximalIdeal ?_
      have heq : (d : R) * f.coeff 0 - f.coeff 1 + 1 = (d : R) * f.coeff 0 - (f.coeff 1 - 1) := by
        ring
      rw [heq]
      exact Ideal.sub_mem m (Ideal.mul_mem_left m (d : R) h0) h1
    exact huInv_unit.mul hfac_unit
  obtain ⟨w, hw_root, hw_sub⟩ := HenselianLocalRing.is_henselian P hP_monic 1 hP_eval1 hP_deriv1
  have hw_unit : IsUnit w := isUnit_of_sub_one_mem_maximalIdeal hw_sub
  obtain ⟨wUnit, hwUnit⟩ := hw_unit
  let wInv : R := ↑wUnit⁻¹
  have hwInv_mul : wInv * w = 1 := by
    rw [← hwUnit]; exact Units.inv_mul wUnit
  have hw_mul_inv : w * wInv = 1 := by
    rw [← hwUnit]; exact Units.mul_inv wUnit
  refine ⟨wInv - 1, ?_, ?_⟩
  · show f.eval (wInv - 1) = 0
    have hfg : f.eval (wInv - 1) = g.eval wInv := by
      simp [g, eval_comp]
    rw [hfg]
    have hwd : w ^ d * g.eval wInv = 0 := by
      rw [eval_eq_sum_range' (Nat.lt_succ_of_le hg_deg), Finset.mul_sum]
      have hterm : ∀ j ∈ Finset.range (d + 1),
          w ^ d * (g.coeff j * wInv ^ j) = g.coeff j * w ^ (d - j) := by
        intro j hj
        have hjle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        calc w ^ d * (g.coeff j * wInv ^ j)
            = g.coeff j * (w ^ (d - j + j) * wInv ^ j) := by rw [Nat.sub_add_cancel hjle]; ring
          _ = g.coeff j * (w ^ (d - j) * (w * wInv) ^ j) := by rw [pow_add, mul_pow]; ring
          _ = g.coeff j * w ^ (d - j) := by rw [hw_mul_inv, one_pow, mul_one]
      rw [Finset.sum_congr rfl hterm]
      have hPw : P.eval w = 0 := hw_root
      simp only [P, eval_mul, eval_C, eval_finsetSum, eval_pow, eval_X] at hPw
      calc ∑ j ∈ Finset.range (d + 1), g.coeff j * w ^ (d - j)
          = (g.coeff 0 * uInv) * ∑ j ∈ Finset.range (d + 1), g.coeff j * w ^ (d - j) := by
            rw [hu_mul_inv, one_mul]
        _ = g.coeff 0 * (uInv * ∑ j ∈ Finset.range (d + 1), g.coeff j * w ^ (d - j)) := by ring
        _ = g.coeff 0 * 0 := by rw [hPw]
        _ = 0 := mul_zero _
    have hwd_unit : IsUnit (w ^ d) := by
      rw [← hwUnit]
      exact (wUnit ^ d).isUnit
    exact hwd_unit.mul_right_eq_zero.mp hwd
  · have hzeq : wInv - 1 = -(wInv * (w - 1)) := by
      calc wInv - 1 = wInv - wInv * w := by rw [hwInv_mul]
        _ = -(wInv * (w - 1)) := by ring
    rw [hzeq]
    exact Submodule.neg_mem m (Ideal.mul_mem_left m wInv hw_sub)

/-! ### Part 2: Valuation arithmetic helpers on `DiscreteValuedField` -/

private theorem val_neg_one {L : Type*} [Field L] (v : DiscreteValuedField L) :
    v.val (-1) = 0 := by
  have hsq : v.val ((-1 : L) * (-1 : L)) = 0 := by
    rw [neg_one_mul, neg_neg, v.val_one]
  rw [v.val_mul] at hsq
  rcases Option.eq_none_or_eq_some (v.val (-1)) with htop | ⟨z, hz⟩
  · change v.val (-1) = ⊤ at htop
    rw [htop] at hsq
    exact absurd hsq (by simp)
  · change v.val (-1) = (z : WithTop ℤ) at hz
    rw [hz] at hsq ⊢
    have hz0 : z + z = 0 := by exact_mod_cast hsq
    have : z = 0 := by omega
    simp [this]

private theorem val_neg {L : Type*} [Field L] (v : DiscreteValuedField L) (x : L) :
    v.val (-x) = v.val x := by
  have h : -x = (-1 : L) * x := by ring
  rw [h, v.val_mul, val_neg_one, zero_add]

private theorem val_sub_ge {L : Type*} [Field L] (v : DiscreteValuedField L) (x y : L) :
    min (v.val x) (v.val y) ≤ v.val (x - y) := by
  rw [sub_eq_add_neg]
  simpa [val_neg] using v.val_add_ge x (-y)

private theorem val_pow_nat {L : Type*} [Field L] (v : DiscreteValuedField L) (x : L) (n : ℕ) :
    v.val (x ^ n) = n • v.val x := by
  induction n with
  | zero => simp [v.val_one]
  | succ k ih =>
    rw [pow_succ, v.val_mul, ih, succ_nsmul]

private theorem val_uniformizer_pow {L : Type*} [Field L] (v : DiscreteValuedField L) (n : ℕ) :
    v.val (v.uniformizer ^ n) = ((n : ℤ) : WithTop ℤ) := by
  rw [val_pow_nat, v.val_uniformizer]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, ih]
    norm_cast

private theorem uniformizer_ne_zero {L : Type*} [Field L] (v : DiscreteValuedField L) :
    v.uniformizer ≠ 0 := by
  intro h0
  have := v.val_uniformizer
  rw [h0, v.val_zero] at this
  exact WithTop.top_ne_coe this

private theorem exists_int_val_of_ne_zero {L : Type*} [Field L] (v : DiscreteValuedField L)
    {x : L} (hx : x ≠ 0) : ∃ z : ℤ, v.val x = (z : WithTop ℤ) := by
  rcases Option.eq_none_or_eq_some (v.val x) with htop | ⟨z, hz⟩
  · exact absurd ((v.val_eq_top_iff x).mp htop) hx
  · exact ⟨z, hz⟩

private theorem val_inv_of_eq {L : Type*} [Field L] (v : DiscreteValuedField L)
    {x : L} {z : ℤ} (hx : v.val x = (z : WithTop ℤ)) :
    v.val x⁻¹ = ((-z : ℤ) : WithTop ℤ) := by
  have hxne : x ≠ 0 := by
    intro h0; rw [h0, v.val_zero] at hx; exact WithTop.top_ne_coe hx
  have hmul : v.val (x * x⁻¹) = 0 := by rw [mul_inv_cancel₀ hxne, v.val_one]
  rw [v.val_mul, hx] at hmul
  rcases Option.eq_none_or_eq_some (v.val x⁻¹) with htop | ⟨w, hw⟩
  · change v.val x⁻¹ = ⊤ at htop
    rw [htop] at hmul
    exact absurd hmul (by simp)
  · change v.val x⁻¹ = (w : WithTop ℤ) at hw
    rw [hw] at hmul ⊢
    have hzw : z + w = 0 := by exact_mod_cast hmul
    have : w = -z := by omega
    simp [this]

private theorem val_div_of_eq {L : Type*} [Field L] (v : DiscreteValuedField L)
    {x y : L} {zx zy : ℤ} (hx : v.val x = (zx : WithTop ℤ)) (hy : v.val y = (zy : WithTop ℤ)) :
    v.val (x / y) = ((zx - zy : ℤ) : WithTop ℤ) := by
  rw [div_eq_mul_inv, v.val_mul, hx, val_inv_of_eq v hy]
  norm_cast

private theorem val_div_ge_of_eq {L : Type*} [Field L] (v : DiscreteValuedField L)
    {x y : L} {M zy : ℤ} (hx : (M : WithTop ℤ) ≤ v.val x) (hy : v.val y = (zy : WithTop ℤ)) :
    ((M - zy : ℤ) : WithTop ℤ) ≤ v.val (x / y) := by
  rw [div_eq_mul_inv, v.val_mul, val_inv_of_eq v hy]
  calc ((M - zy : ℤ) : WithTop ℤ) = (M : WithTop ℤ) + ((-zy : ℤ) : WithTop ℤ) := by
        norm_cast
    _ ≤ v.val x + ((-zy : ℤ) : WithTop ℤ) := add_le_add hx le_rfl

private theorem val_mul_ge_int {L : Type*} [Field L] (v : DiscreteValuedField L)
    {x y : L} {a b : ℤ} (hx : (a : WithTop ℤ) ≤ v.val x) (hy : (b : WithTop ℤ) ≤ v.val y) :
    ((a + b : ℤ) : WithTop ℤ) ≤ v.val (x * y) := by
  rw [v.val_mul]
  calc ((a + b : ℤ) : WithTop ℤ) = (a : WithTop ℤ) + (b : WithTop ℤ) := by norm_cast
    _ ≤ v.val x + v.val y := add_le_add hx hy

private theorem val_sum_ge {ι L : Type*} [Field L] (v : DiscreteValuedField L)
    (s : Finset ι) (f : ι → L) (B : WithTop ℤ) (h : ∀ i ∈ s, B ≤ v.val (f i)) :
    B ≤ v.val (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [v.val_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine le_trans (le_min (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))) (v.val_add_ge _ _)

private theorem val_add_eq_left_of_lt {L : Type*} [Field L] (v : DiscreteValuedField L)
    {x y : L} (h : v.val x < v.val y) : v.val (x + y) = v.val x := by
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have h1 : v.val x = v.val ((x + y) - y) := by ring_nf
    have h2 : min (v.val (x + y)) (v.val y) ≤ v.val ((x + y) - y) := val_sub_ge v (x + y) y
    rw [← h1] at h2
    exact not_lt_of_ge h2 (lt_min hgt h)
  · exact le_trans (le_min le_rfl (le_of_lt h)) (v.val_add_ge x y)

private theorem val_pow_ge_int {L : Type*} [Field L] (v : DiscreteValuedField L)
    {x : L} {a : ℤ} (hx : (a : WithTop ℤ) ≤ v.val x) (n : ℕ) :
    ((n * a : ℤ) : WithTop ℤ) ≤ v.val (x ^ n) := by
  induction n with
  | zero =>
    simp [v.val_one]
  | succ k ih =>
    rw [pow_succ]
    have hmul := val_mul_ge_int v ih hx
    simpa [Nat.cast_succ, add_mul, one_mul] using hmul

private theorem exists_lower_bound_finset {ι L : Type*} [Field L] (v : DiscreteValuedField L)
    (s : Finset ι) (f : ι → L) :
    ∃ M : ℤ, ∀ i ∈ s, (M : WithTop ℤ) ≤ v.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨M, hM⟩ := ih
    by_cases hfa : f a = 0
    · refine ⟨M, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · rw [hfa, v.val_zero]; exact le_top
      · exact hM i his
    · obtain ⟨za, hza⟩ := exists_int_val_of_ne_zero v hfa
      refine ⟨min M za, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · rw [hza]; exact_mod_cast min_le_right M za
      · exact le_trans (by exact_mod_cast min_le_left M za) (hM i his)

/-! ### Part 3: Single-parameter `LocalPoly` Taylor-rescaled Hensel lifting -/

private theorem poly_eval₂_sub_eval_zero_continuous
    {E L : Type*} [Field E] [Field L] (ι : E →+* L) (v : DiscreteValuedField L)
    (p : Polynomial E) (B : ℤ) :
    ∃ N : ℕ, 1 ≤ N ∧
      ∀ τ : L, ((N : ℤ) : WithTop ℤ) ≤ v.val τ →
        (B : WithTop ℤ) ≤ v.val (p.eval₂ ι τ - ι (p.eval 0)) := by
  obtain ⟨M, hM⟩ := exists_lower_bound_finset v (Finset.Ico 1 (p.natDegree + 1))
    (fun k => ι (p.coeff k))
  let N : ℕ := max 1 (Int.toNat (B - M))
  refine ⟨N, le_max_left _ _, fun τ hτ => ?_⟩
  have hdiff : p.eval₂ ι τ - ι (p.eval 0) =
      ∑ k ∈ Finset.Ico 1 (p.natDegree + 1), ι (p.coeff k) * τ ^ k := by
    rw [eval₂_eq_sum_range, ← coeff_zero_eq_eval_zero]
    have hsplit := (Finset.sum_range_add_sum_Ico (fun k => ι (p.coeff k) * τ ^ k)
      (Nat.succ_le_succ (Nat.zero_le p.natDegree))).symm
    rw [hsplit]
    simp
  rw [hdiff]
  refine val_sum_ge v _ _ (B : WithTop ℤ) ?_
  intro k hk
  have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
  have hτN : ((N : ℤ) : WithTop ℤ) ≤ v.val τ := hτ
  have hpow : (((k : ℤ) * (N : ℤ) : ℤ) : WithTop ℤ) ≤ v.val (τ ^ k) :=
    val_pow_ge_int v hτN k
  have hmul := val_mul_ge_int v (hM k hk) hpow
  refine le_trans ?_ hmul
  have hBN : B - M ≤ (N : ℤ) := by
    have : Int.toNat (B - M) ≤ N := le_max_right _ _
    omega
  have hkN : (N : ℤ) ≤ (k : ℤ) * (N : ℤ) := by
    have hk' : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk1
    have hN' : (0 : ℤ) ≤ (N : ℤ) := by omega
    nlinarith
  exact_mod_cast (show B ≤ M + (k : ℤ) * (N : ℤ) by omega)

private theorem localPoly_continuous
    {E L : Type*} [Field E] [Field L] (ι : E →+* L) (v : DiscreteValuedField L)
    (c : LocalPoly E) (B : ℤ) :
    ∃ N : ℕ, 1 ≤ N ∧
      ∀ τ : L, ((N : ℤ) : WithTop ℤ) ≤ v.val τ →
        c.den.eval₂ ι τ ≠ 0 ∧
        (B : WithTop ℤ) ≤ v.val (c.evalAt ι τ - ι c.evalZero) := by
  have hd0_ne : ι (c.den.eval 0) ≠ 0 := by
    intro h0
    exact c.den_eval_zero_ne ((map_eq_zero ι).mp h0)
  obtain ⟨zd, hzd⟩ := exists_int_val_of_ne_zero v hd0_ne
  obtain ⟨zn, hzn⟩ := exists_lower_bound_finset v {0} (fun _ => ι (c.num.eval 0))
  have hzn0 : (zn : WithTop ℤ) ≤ v.val (ι (c.num.eval 0)) := hzn 0 (Finset.mem_singleton_self 0)
  obtain ⟨N1, hN1_pos, hN1⟩ :=
    poly_eval₂_sub_eval_zero_continuous ι v c.den (max (zd + 1) (B + 2 * zd - zn))
  obtain ⟨N2, hN2_pos, hN2⟩ :=
    poly_eval₂_sub_eval_zero_continuous ι v c.num (B + zd)
  refine ⟨max N1 N2, le_trans hN1_pos (le_max_left _ _), fun τ hτ => ?_⟩
  have hτ1 : ((N1 : ℤ) : WithTop ℤ) ≤ v.val τ :=
    le_trans (by exact_mod_cast le_max_left N1 N2) hτ
  have hτ2 : ((N2 : ℤ) : WithTop ℤ) ≤ v.val τ :=
    le_trans (by exact_mod_cast le_max_right N1 N2) hτ
  have hden_diff := hN1 τ hτ1
  have hnum_diff := hN2 τ hτ2
  have hden_val : v.val (c.den.eval₂ ι τ) = (zd : WithTop ℤ) := by
    have heq : c.den.eval₂ ι τ = ι (c.den.eval 0) + (c.den.eval₂ ι τ - ι (c.den.eval 0)) := by
      ring
    rw [heq]
    have hlt : v.val (ι (c.den.eval 0)) < v.val (c.den.eval₂ ι τ - ι (c.den.eval 0)) := by
      rw [hzd]
      refine lt_of_lt_of_le ?_ hden_diff
      exact_mod_cast (lt_of_lt_of_le (show zd < zd + 1 by omega) (le_max_left _ _))
    rw [val_add_eq_left_of_lt v hlt, hzd]
  have hden_ne : c.den.eval₂ ι τ ≠ 0 := by
    intro h0
    rw [h0, v.val_zero] at hden_val
    exact WithTop.top_ne_coe hden_val
  refine ⟨hden_ne, ?_⟩
  have hsub_eq : c.evalAt ι τ - ι c.evalZero =
      ((c.num.eval₂ ι τ - ι (c.num.eval 0)) * ι (c.den.eval 0) -
        ι (c.num.eval 0) * (c.den.eval₂ ι τ - ι (c.den.eval 0))) /
      (c.den.eval₂ ι τ * ι (c.den.eval 0)) := by
    simp only [LocalPoly.evalAt, LocalPoly.evalZero, map_div₀]
    field_simp [hden_ne, hd0_ne]
    ring
  rw [hsub_eq]
  have hdenom_val : v.val (c.den.eval₂ ι τ * ι (c.den.eval 0)) = ((2 * zd : ℤ) : WithTop ℤ) := by
    rw [v.val_mul, hden_val, hzd]
    norm_cast
    ring_nf
  have ht1 : ((B + 2 * zd : ℤ) : WithTop ℤ) ≤
      v.val ((c.num.eval₂ ι τ - ι (c.num.eval 0)) * ι (c.den.eval 0)) := by
    have := val_mul_ge_int v hnum_diff (le_of_eq hzd.symm)
    simpa [add_assoc, two_mul] using this
  have ht2 : ((B + 2 * zd : ℤ) : WithTop ℤ) ≤
      v.val (ι (c.num.eval 0) * (c.den.eval₂ ι τ - ι (c.den.eval 0))) := by
    have hdd : ((B + 2 * zd - zn : ℤ) : WithTop ℤ) ≤
        v.val (c.den.eval₂ ι τ - ι (c.den.eval 0)) :=
      le_trans (by exact_mod_cast le_max_right (zd + 1) (B + 2 * zd - zn)) hden_diff
    have := val_mul_ge_int v hzn0 hdd
    have hzn_eq : zn + (B + 2 * zd - zn) = B + 2 * zd := by ring
    rwa [hzn_eq] at this
  have hnum_ge : ((B + 2 * zd : ℤ) : WithTop ℤ) ≤
      v.val ((c.num.eval₂ ι τ - ι (c.num.eval 0)) * ι (c.den.eval 0) -
        ι (c.num.eval 0) * (c.den.eval₂ ι τ - ι (c.den.eval 0))) :=
    le_trans (le_min ht1 ht2) (val_sub_ge v _ _)
  have hres := val_div_ge_of_eq v hnum_ge hdenom_val
  have : B + 2 * zd - 2 * zd = B := by ring
  rwa [this] at hres

theorem localPoly_hensel_rescaling
    (E L : Type) [Field E] [Field L] (ι : E →+* L) (vL : HenselianDVRField L)
    (m r : ℕ) (hm : 1 ≤ m)
    (gC : Fin (m + 1) → LocalPoly E) (hC : Fin (r + 1) → LocalPoly E)
    (hg0 : (gC ⟨0, Nat.zero_lt_succ m⟩).evalZero = 0)
    (hg1 : (gC ⟨1, Nat.succ_lt_succ hm⟩).evalZero ≠ 0)
    (hh0 : (hC ⟨0, Nat.zero_lt_succ r⟩).evalZero ≠ 0) :
    ∃ N0 : ℕ, 1 ≤ N0 ∧
      ∀ τ : L, (N0 : WithTop ℤ) ≤ vL.val τ →
        (∀ j, (gC j).den.eval₂ ι τ ≠ 0) ∧
        (∀ j, (hC j).den.eval₂ ι τ ≠ 0) ∧
        ∃ y : L,
          (∑ j : Fin (m + 1), (gC j).evalAt ι τ * y ^ (j : ℕ)) = 0 ∧
          (∑ j : Fin (r + 1), (hC j).evalAt ι τ * y ^ (j : ℕ)) ≠ 0 := by
  let v := vL.toDiscreteValuedField
  let _ : IsLocalRing v.valRing := vL.isLocalRing
  let _ : HenselianLocalRing v.valRing := vL.henselian
  let c10 : L := ι (gC ⟨1, Nat.succ_lt_succ hm⟩).evalZero
  let d00 : L := ι (hC ⟨0, Nat.zero_lt_succ r⟩).evalZero
  have hc10_ne : c10 ≠ 0 := fun h => hg1 ((map_eq_zero ι).mp h)
  have hd00_ne : d00 ≠ 0 := fun h => hh0 ((map_eq_zero ι).mp h)
  obtain ⟨zc1, hzc1⟩ := exists_int_val_of_ne_zero v hc10_ne
  obtain ⟨zd0, hzd0⟩ := exists_int_val_of_ne_zero v hd00_ne
  obtain ⟨Mg, hMg⟩ := exists_lower_bound_finset v Finset.univ (fun j : Fin (m + 1) => ι (gC j).evalZero)
  obtain ⟨Mh, hMh⟩ := exists_lower_bound_finset v Finset.univ (fun j : Fin (r + 1) => ι (hC j).evalZero)
  -- Choose K0 ≥ 1 so that rescaled limiting coefficients for j ≥ 2 (g) and j ≥ 1 (h) have val ≥ 1
  let K0 : ℕ := max 1 (max (Int.toNat (1 + zc1 - Mg)) (Int.toNat (1 + zd0 - Mh)))
  have hK0_pos : 1 ≤ K0 := le_max_left _ _
  have hK0_g : 1 + zc1 - Mg ≤ (K0 : ℤ) := by
    have : Int.toNat (1 + zc1 - Mg) ≤ K0 := le_trans (le_max_left _ _) (le_max_right _ _)
    omega
  have hK0_h : 1 + zd0 - Mh ≤ (K0 : ℤ) := by
    have : Int.toNat (1 + zd0 - Mh) ≤ K0 := le_trans (le_max_right _ _) (le_max_right _ _)
    omega
  -- Choose threshold B so that close coefficients satisfy all valuation bounds
  let B : ℤ := max (max (1 + (K0 : ℤ) + zc1) (1 + zd0)) (max Mg Mh)
  have hcont_g : ∀ j : Fin (m + 1), ∃ N : ℕ, 1 ≤ N ∧
      ∀ τ : L, ((N : ℤ) : WithTop ℤ) ≤ v.val τ →
        (gC j).den.eval₂ ι τ ≠ 0 ∧
        (B : WithTop ℤ) ≤ v.val ((gC j).evalAt ι τ - ι (gC j).evalZero) :=
    fun j => localPoly_continuous ι v (gC j) B
  have hcont_h : ∀ j : Fin (r + 1), ∃ N : ℕ, 1 ≤ N ∧
      ∀ τ : L, ((N : ℤ) : WithTop ℤ) ≤ v.val τ →
        (hC j).den.eval₂ ι τ ≠ 0 ∧
        (B : WithTop ℤ) ≤ v.val ((hC j).evalAt ι τ - ι (hC j).evalZero) :=
    fun j => localPoly_continuous ι v (hC j) B
  choose Ng hNg_pos hNg using hcont_g
  choose Nh hNh_pos hNh using hcont_h
  let N0 : ℕ := max 1 (max (Finset.univ.sup Ng) (Finset.univ.sup Nh))
  refine ⟨N0, le_max_left _ _, fun τ hτ => ?_⟩
  have hτ_g : ∀ j : Fin (m + 1),
      (gC j).den.eval₂ ι τ ≠ 0 ∧
      (B : WithTop ℤ) ≤ v.val ((gC j).evalAt ι τ - ι (gC j).evalZero) := by
    intro j
    refine hNg j τ (le_trans ?_ hτ)
    have hle : Ng j ≤ N0 :=
      le_trans (le_trans (Finset.le_sup (f := Ng) (Finset.mem_univ j)) (le_max_left _ _))
        (le_max_right _ _)
    exact_mod_cast hle
  have hτ_h : ∀ j : Fin (r + 1),
      (hC j).den.eval₂ ι τ ≠ 0 ∧
      (B : WithTop ℤ) ≤ v.val ((hC j).evalAt ι τ - ι (hC j).evalZero) := by
    intro j
    refine hNh j τ (le_trans ?_ hτ)
    have hle : Nh j ≤ N0 :=
      le_trans (le_trans (Finset.le_sup (f := Nh) (Finset.mem_univ j)) (le_max_right _ _))
        (le_max_right _ _)
    exact_mod_cast hle
  refine ⟨fun j => (hτ_g j).1, fun j => (hτ_h j).1, ?_⟩
  let piK : L := v.uniformizer ^ K0
  have hpiK_val : v.val piK = ((K0 : ℤ) : WithTop ℤ) := val_uniformizer_pow v K0
  have hpiK_ne : piK ≠ 0 := pow_ne_zero K0 (uniformizer_ne_zero v)
  have hscale_ne : piK * c10 ≠ 0 := mul_ne_zero hpiK_ne hc10_ne
  have hscale_val : v.val (piK * c10) = (((K0 : ℤ) + zc1 : ℤ) : WithTop ℤ) := by
    rw [v.val_mul, hpiK_val, hzc1]; norm_cast
  -- Coefficient values in L of the rescaled polynomial fTilde(Z) = (piK * c10)⁻¹ * g(τ, piK * Z)
  let aL : Fin (m + 1) → L := fun j => piK ^ (j : ℕ) * (gC j).evalAt ι τ / (piK * c10)
  have haL0 : (1 : WithTop ℤ) ≤ v.val (aL ⟨0, Nat.zero_lt_succ m⟩) := by
    have hdiff := (hτ_g ⟨0, Nat.zero_lt_succ m⟩).2
    rw [hg0, map_zero, sub_zero] at hdiff
    have hge : ((1 + (K0 : ℤ) + zc1 : ℤ) : WithTop ℤ) ≤ v.val ((gC ⟨0, Nat.zero_lt_succ m⟩).evalAt ι τ) :=
      le_trans (by exact_mod_cast le_trans (le_max_left _ _) (le_max_left _ _)) hdiff
    have hdiv := val_div_ge_of_eq v hge hscale_val
    have h1eq : 1 + (K0 : ℤ) + zc1 - ((K0 : ℤ) + zc1) = 1 := by ring
    rw [h1eq] at hdiv
    simpa [aL] using hdiv
  have haL1_sub : (1 : WithTop ℤ) ≤ v.val (aL ⟨1, Nat.succ_lt_succ hm⟩ - 1) := by
    have heq : aL ⟨1, Nat.succ_lt_succ hm⟩ - 1 =
        ((gC ⟨1, Nat.succ_lt_succ hm⟩).evalAt ι τ - c10) / c10 := by
      simp only [aL, pow_one]
      field_simp [hpiK_ne, hc10_ne]
    rw [heq]
    have hdiff := (hτ_g ⟨1, Nat.succ_lt_succ hm⟩).2
    have hge : ((1 + zc1 : ℤ) : WithTop ℤ) ≤
        v.val ((gC ⟨1, Nat.succ_lt_succ hm⟩).evalAt ι τ - c10) := by
      refine le_trans ?_ hdiff
      exact_mod_cast (le_trans (show 1 + zc1 ≤ 1 + (K0 : ℤ) + zc1 by omega)
        (le_trans (le_max_left _ _) (le_max_left _ _)))
    have hdiv := val_div_ge_of_eq v hge hzc1
    have h1eq : 1 + zc1 - zc1 = 1 := by ring
    rwa [h1eq] at hdiv
  have haL1_ge0 : (0 : WithTop ℤ) ≤ v.val (aL ⟨1, Nat.succ_lt_succ hm⟩) := by
    have heq : aL ⟨1, Nat.succ_lt_succ hm⟩ = 1 + (aL ⟨1, Nat.succ_lt_succ hm⟩ - 1) := by ring
    rw [heq]
    have hlt : v.val (1 : L) < v.val (aL ⟨1, Nat.succ_lt_succ hm⟩ - 1) := by
      rw [v.val_one]
      exact lt_of_lt_of_le (by exact_mod_cast (show (0 : ℤ) < 1 by omega)) haL1_sub
    rw [val_add_eq_left_of_lt v hlt, v.val_one]
  have haL_ge2 : ∀ j : Fin (m + 1), 2 ≤ (j : ℕ) → (1 : WithTop ℤ) ≤ v.val (aL j) := by
    intro j hj2
    have hdiff := (hτ_g j).2
    have hcoeff_ge : (Mg : WithTop ℤ) ≤ v.val ((gC j).evalAt ι τ) := by
      have heq : (gC j).evalAt ι τ =
          ι (gC j).evalZero + ((gC j).evalAt ι τ - ι (gC j).evalZero) := by ring
      rw [heq]
      refine le_trans (le_min (hMg j (Finset.mem_univ j)) ?_) (v.val_add_ge _ _)
      refine le_trans ?_ hdiff
      have hMgB : Mg ≤ B := le_trans (le_max_left Mg Mh) (le_max_right _ _)
      exact_mod_cast hMgB
    have hpi_pow : v.val (piK ^ (j : ℕ)) = (((j : ℤ) * (K0 : ℤ) : ℤ) : WithTop ℤ) := by
      rw [val_pow_nat, hpiK_val]
      induction (j : ℕ) with
      | zero => simp
      | succ k ih =>
        rw [succ_nsmul, ih]
        norm_cast
        ring
    have hnum_ge := val_mul_ge_int v (le_of_eq hpi_pow.symm) hcoeff_ge
    have hdiv := val_div_ge_of_eq v hnum_ge hscale_val
    refine le_trans ?_ hdiv
    have hj' : (2 : ℤ) ≤ (j : ℤ) := by exact_mod_cast hj2
    have hK' : (1 : ℤ) ≤ (K0 : ℤ) := by exact_mod_cast hK0_pos
    have hcalc : (1 : ℤ) ≤ (j : ℤ) * (K0 : ℤ) + Mg - ((K0 : ℤ) + zc1) := by nlinarith
    exact_mod_cast hcalc
  have haL_mem : ∀ j : Fin (m + 1), aL j ∈ v.valRing := by
    intro j
    change (0 : WithTop ℤ) ≤ v.val (aL j)
    by_cases hj0 : (j : ℕ) = 0
    · have : j = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hj0
      rw [this]
      exact le_trans (by exact_mod_cast (show (0 : ℤ) ≤ 1 by omega)) haL0
    · by_cases hj1 : (j : ℕ) = 1
      · have : j = ⟨1, Nat.succ_lt_succ hm⟩ := Fin.ext hj1
        rw [this]
        exact haL1_ge0
      · exact le_trans (by exact_mod_cast (show (0 : ℤ) ≤ 1 by omega)) (haL_ge2 j (by omega))
  let fTilde : Polynomial v.valRing :=
    ∑ j : Fin (m + 1), C (⟨aL j, haL_mem j⟩ : v.valRing) * X ^ (j : ℕ)
  have hfTilde_coeff : ∀ k : ℕ,
      fTilde.coeff k = if hk : k < m + 1 then ⟨aL ⟨k, hk⟩, haL_mem ⟨k, hk⟩⟩ else 0 := by
    intro k
    simp only [fTilde, finsetSum_coeff, coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hne
        have : k ≠ (j : ℕ) := fun h => hne (Fin.ext h.symm)
        simp [this]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · refine Finset.sum_eq_zero ?_
      intro j _
      have : k ≠ (j : ℕ) := by omega
      simp [this]
  have hf0 : fTilde.coeff 0 ∈ IsLocalRing.maximalIdeal v.valRing := by
    rw [hfTilde_coeff 0]
    simp only [Nat.zero_lt_succ, ↓reduceDIte]
    rw [vL.mem_maximalIdeal_iff]
    exact haL0
  have hf1 : fTilde.coeff 1 - 1 ∈ IsLocalRing.maximalIdeal v.valRing := by
    rw [hfTilde_coeff 1]
    simp only [Nat.succ_lt_succ hm, ↓reduceDIte]
    rw [vL.mem_maximalIdeal_iff]
    exact haL1_sub
  have hfge : ∀ k : ℕ, 2 ≤ k → fTilde.coeff k ∈ IsLocalRing.maximalIdeal v.valRing := by
    intro k hk2
    rw [hfTilde_coeff k]
    split_ifs with hk
    · rw [vL.mem_maximalIdeal_iff]
      exact haL_ge2 ⟨k, hk⟩ hk2
    · exact Ideal.zero_mem _
  obtain ⟨Z, hZ_root, hZ_mem⟩ := nonmonic_hensel_of_reduce_X v.valRing fTilde hf0 hf1 hfge
  have hZ_val : (1 : WithTop ℤ) ≤ v.val Z.1 := (vL.mem_maximalIdeal_iff Z).mp hZ_mem
  refine ⟨piK * Z.1, ?_, ?_⟩
  · -- g(τ, piK * Z) = (piK * c10) * (fTilde.eval Z).1 = 0
    have hZ_eval : (fTilde.eval Z).1 = 0 := congrArg Subtype.val hZ_root
    have hsum_eq : (∑ j : Fin (m + 1), (gC j).evalAt ι τ * (piK * Z.1) ^ (j : ℕ)) =
        (piK * c10) * (fTilde.eval Z).1 := by
      have hfZ : (fTilde.eval Z).1 = ∑ j : Fin (m + 1), aL j * Z.1 ^ (j : ℕ) := by
        simp only [fTilde, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
          AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, SubmonoidClass.coe_pow]
      rw [hfZ, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      simp only [aL, mul_pow]
      field_simp [hpiK_ne, hc10_ne]
    rw [hsum_eq, hZ_eval, mul_zero]
  · -- h(τ, piK * Z) / d00 has valuation 0, hence h(τ, piK * Z) ≠ 0
    intro hzero
    let tail : L := ∑ j ∈ Finset.univ.filter (fun j : Fin (r + 1) => 1 ≤ (j : ℕ)),
      (hC j).evalAt ι τ * (piK * Z.1) ^ (j : ℕ) / d00
    have hsplit_h : (∑ j : Fin (r + 1), (hC j).evalAt ι τ * (piK * Z.1) ^ (j : ℕ)) / d00 =
        1 + (((hC ⟨0, Nat.zero_lt_succ r⟩).evalAt ι τ - d00) / d00 + tail) := by
      have h0split : (∑ j : Fin (r + 1), (hC j).evalAt ι τ * (piK * Z.1) ^ (j : ℕ)) =
          (hC ⟨0, Nat.zero_lt_succ r⟩).evalAt ι τ +
          ∑ j ∈ Finset.univ.filter (fun j : Fin (r + 1) => 1 ≤ (j : ℕ)),
            (hC j).evalAt ι τ * (piK * Z.1) ^ (j : ℕ) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, Nat.zero_lt_succ r⟩ : Fin (r + 1)))]
        simp only [pow_zero, mul_one]
        congr 1
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext j
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
        constructor
        · intro hne
          have hvalne : (j : ℕ) ≠ 0 := fun h0 => hne (Fin.ext h0)
          omega
        · intro hge h0; rw [h0] at hge; simp at hge
      rw [h0split, add_div]
      have hsumdiv : (∑ j ∈ Finset.univ.filter (fun j : Fin (r + 1) => 1 ≤ (j : ℕ)),
          (hC j).evalAt ι τ * (piK * Z.1) ^ (j : ℕ)) / d00 = tail := by
        simp only [tail, div_eq_mul_inv, Finset.sum_mul]
      rw [hsumdiv]
      have h1div : (hC ⟨0, Nat.zero_lt_succ r⟩).evalAt ι τ / d00 =
          1 + ((hC ⟨0, Nat.zero_lt_succ r⟩).evalAt ι τ - d00) / d00 := by
        field_simp [hd00_ne]
        ring
      rw [h1div]; ring
    have hzero_div : (∑ j : Fin (r + 1), (hC j).evalAt ι τ * (piK * Z.1) ^ (j : ℕ)) / d00 = 0 := by
      rw [hzero, zero_div]
    have hterm0 : (1 : WithTop ℤ) ≤ v.val (((hC ⟨0, Nat.zero_lt_succ r⟩).evalAt ι τ - d00) / d00) := by
      have hdiff := (hτ_h ⟨0, Nat.zero_lt_succ r⟩).2
      have hge : ((1 + zd0 : ℤ) : WithTop ℤ) ≤
          v.val ((hC ⟨0, Nat.zero_lt_succ r⟩).evalAt ι τ - d00) :=
        le_trans (by exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _)) hdiff
      have hdiv := val_div_ge_of_eq v hge hzd0
      have h1eq : 1 + zd0 - zd0 = 1 := by ring
      rwa [h1eq] at hdiv
    have htail : (1 : WithTop ℤ) ≤ v.val tail := by
      refine val_sum_ge v _ _ (1 : WithTop ℤ) ?_
      intro j hj
      have hj1 : 1 ≤ (j : ℕ) := (Finset.mem_filter.mp hj).2
      have hdiff := (hτ_h j).2
      have hcoeff_ge : (Mh : WithTop ℤ) ≤ v.val ((hC j).evalAt ι τ) := by
        have heq : (hC j).evalAt ι τ =
            ι (hC j).evalZero + ((hC j).evalAt ι τ - ι (hC j).evalZero) := by ring
        rw [heq]
        refine le_trans (le_min (hMh j (Finset.mem_univ j)) ?_) (v.val_add_ge _ _)
        refine le_trans ?_ hdiff
        have hMhB : Mh ≤ B := le_trans (le_max_right Mg Mh) (le_max_right _ _)
        exact_mod_cast hMhB
      have hy_ge : (((K0 : ℤ) + 1 : ℤ) : WithTop ℤ) ≤ v.val (piK * Z.1) :=
        val_mul_ge_int v (le_of_eq hpiK_val.symm) hZ_val
      have hypow_ge := val_pow_ge_int v hy_ge (j : ℕ)
      have hnum_ge := val_mul_ge_int v hcoeff_ge hypow_ge
      have hdiv := val_div_ge_of_eq v hnum_ge hzd0
      refine le_trans ?_ hdiv
      have hj' : (1 : ℤ) ≤ (j : ℤ) := by exact_mod_cast hj1
      have hK' : (1 : ℤ) ≤ (K0 : ℤ) := by exact_mod_cast hK0_pos
      have hcalc : (1 : ℤ) ≤ Mh + (j : ℤ) * ((K0 : ℤ) + 1) - zd0 := by nlinarith
      exact_mod_cast hcalc
    have hpert : (1 : WithTop ℤ) ≤
        v.val (((hC ⟨0, Nat.zero_lt_succ r⟩).evalAt ι τ - d00) / d00 + tail) :=
      le_trans (le_min hterm0 htail) (v.val_add_ge _ _)
    have hlt : v.val (1 : L) <
        v.val (((hC ⟨0, Nat.zero_lt_succ r⟩).evalAt ι τ - d00) / d00 + tail) := by
      rw [v.val_one]
      exact lt_of_lt_of_le (by exact_mod_cast (show (0 : ℤ) < 1 by omega)) hpert
    have hv0 : v.val ((∑ j : Fin (r + 1), (hC j).evalAt ι τ * (piK * Z.1) ^ (j : ℕ)) / d00) = 0 := by
      rw [hsplit_h, val_add_eq_left_of_lt v hlt, v.val_one]
    rw [hzero_div, v.val_zero] at hv0
    exact WithTop.top_ne_coe hv0

/-! ### Part 4: Transcendence of `π^N T` and `π^N T^2` in all characteristics (including `p = 2`) -/

private theorem transcendental_mul_pow
    (E L : Type) [Field E] [Field L] (ι : E →+* L) (π : E) (T : L) (N k : ℕ)
    (hπ : π ≠ 0) (hk : 1 ≤ k)
    (hT : ∀ q : Polynomial E, q ≠ 0 → q.eval₂ ι T ≠ 0) :
    ∀ q : Polynomial E, q ≠ 0 → q.eval₂ ι (ι π ^ N * T ^ k) ≠ 0 := by
  intro q hq
  let s : Polynomial E := C (π ^ N) * X ^ k
  have hs_ne : s ≠ 0 := mul_ne_zero (C_ne_zero.mpr (pow_ne_zero N hπ)) (pow_ne_zero k X_ne_zero)
  have hs_deg : s.natDegree = k := natDegree_C_mul_X_pow k (π ^ N) (pow_ne_zero N hπ)
  have hcomp_ne : q.comp s ≠ 0 := by
    intro h0
    rcases (Polynomial.comp_eq_zero_iff).mp h0 with hq0 | ⟨_, hs0⟩
    · exact hq hq0
    · have : s.natDegree = 0 := by rw [hs0, natDegree_C]
      omega
  have heval : (q.comp s).eval₂ ι T = q.eval₂ ι (ι π ^ N * T ^ k) := by
    rw [eval₂_comp]
    simp [s, eval₂_pow, map_pow]
  rw [← heval]
  exact hT (q.comp s) hcomp_ne

/-! ### Part 5: Multi-variable completion-to-henselization Hensel approximation -/

private theorem mvPoly_continuous
    {K L : Type*} [Field K] [Field L] {g : ℕ}
    (ι : K →+* L) (v : DiscreteValuedField L)
    (p : MvPolynomial (Fin g) K) (c0 : Fin g → L) (B : ℤ) :
    ∃ M : ℤ, ∀ c : Fin g → L,
      (∀ i : Fin g, (M : WithTop ℤ) ≤ v.val (c0 i - c i)) →
      (B : WithTop ℤ) ≤ v.val (MvPolynomial.eval₂ ι c0 p - MvPolynomial.eval₂ ι c p) := by
  induction p using MvPolynomial.induction_on generalizing B with
  | C a =>
    refine ⟨0, fun c _ => ?_⟩
    rw [MvPolynomial.eval₂_C, MvPolynomial.eval₂_C, sub_self, v.val_zero]
    exact le_top
  | add p q ihp ihq =>
    obtain ⟨Mp, hMp⟩ := ihp B
    obtain ⟨Mq, hMq⟩ := ihq B
    refine ⟨max Mp Mq, fun c hc => ?_⟩
    have hp := hMp c (fun i => le_trans (by exact_mod_cast le_max_left Mp Mq) (hc i))
    have hq := hMq c (fun i => le_trans (by exact_mod_cast le_max_right Mp Mq) (hc i))
    have heq : MvPolynomial.eval₂ ι c0 (p + q) - MvPolynomial.eval₂ ι c (p + q) =
        (MvPolynomial.eval₂ ι c0 p - MvPolynomial.eval₂ ι c p) +
        (MvPolynomial.eval₂ ι c0 q - MvPolynomial.eval₂ ι c q) := by
      simp only [MvPolynomial.eval₂_add]; ring
    rw [heq]
    exact le_trans (le_min hp hq) (v.val_add_ge _ _)
  | mul_X p i ihp =>
    obtain ⟨zp, hzp⟩ := exists_lower_bound_finset v {0} (fun _ => MvPolynomial.eval₂ ι c0 p)
    have hzp0 : (zp : WithTop ℤ) ≤ v.val (MvPolynomial.eval₂ ι c0 p) :=
      hzp 0 (Finset.mem_singleton_self 0)
    obtain ⟨zci, hzci⟩ := exists_lower_bound_finset v {0} (fun _ => c0 i)
    have hzci0 : (zci : WithTop ℤ) ≤ v.val (c0 i) := hzci 0 (Finset.mem_singleton_self 0)
    obtain ⟨Mp, hMp⟩ := ihp (max (B - zci) zp)
    refine ⟨max Mp (B - zp), fun c hc => ?_⟩
    have hp := hMp c (fun j => le_trans (by exact_mod_cast le_max_left Mp (B - zp)) (hc j))
    have hci : ((B - zp : ℤ) : WithTop ℤ) ≤ v.val (c0 i - c i) :=
      le_trans (by exact_mod_cast le_max_right Mp (B - zp)) (hc i)
    have hpc_ge : (zp : WithTop ℤ) ≤ v.val (MvPolynomial.eval₂ ι c p) := by
      have heq : MvPolynomial.eval₂ ι c p =
          MvPolynomial.eval₂ ι c0 p - (MvPolynomial.eval₂ ι c0 p - MvPolynomial.eval₂ ι c p) := by
        ring
      rw [heq]
      exact le_trans (le_min hzp0 (le_trans (by exact_mod_cast le_max_right (B - zci) zp) hp))
        (val_sub_ge v _ _)
    have heq : MvPolynomial.eval₂ ι c0 (p * MvPolynomial.X i) -
        MvPolynomial.eval₂ ι c (p * MvPolynomial.X i) =
        (MvPolynomial.eval₂ ι c0 p - MvPolynomial.eval₂ ι c p) * c0 i +
        MvPolynomial.eval₂ ι c p * (c0 i - c i) := by
      simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]; ring
    rw [heq]
    have ht1 : (B : WithTop ℤ) ≤ v.val ((MvPolynomial.eval₂ ι c0 p - MvPolynomial.eval₂ ι c p) * c0 i) := by
      have hp1 : ((B - zci : ℤ) : WithTop ℤ) ≤
          v.val (MvPolynomial.eval₂ ι c0 p - MvPolynomial.eval₂ ι c p) :=
        le_trans (by exact_mod_cast le_max_left (B - zci) zp) hp
      have hmul := val_mul_ge_int v hp1 hzci0
      have hBeq : B - zci + zci = B := by ring
      rwa [hBeq] at hmul
    have ht2 : (B : WithTop ℤ) ≤ v.val (MvPolynomial.eval₂ ι c p * (c0 i - c i)) := by
      have hmul := val_mul_ge_int v hpc_ge hci
      have hBeq : zp + (B - zp) = B := by ring
      rwa [hBeq] at hmul
    exact le_trans (le_min ht1 ht2) (v.val_add_ge _ _)

private theorem pow_sub_pow_continuous
    {L : Type*} [Field L] (v : DiscreteValuedField L) (y0 : L) (n : ℕ) (B : ℤ) :
    ∃ M : ℤ, ∀ y : L,
      (M : WithTop ℤ) ≤ v.val (y0 - y) →
      (B : WithTop ℤ) ≤ v.val (y0 ^ n - y ^ n) := by
  induction n generalizing B with
  | zero =>
    refine ⟨0, fun y _ => ?_⟩
    rw [pow_zero, pow_zero, sub_self, v.val_zero]
    exact le_top
  | succ k ih =>
    obtain ⟨zy0, hzy0⟩ := exists_lower_bound_finset v {0} (fun _ => y0)
    have hzy0' : (zy0 : WithTop ℤ) ≤ v.val y0 := hzy0 0 (Finset.mem_singleton_self 0)
    obtain ⟨zyk, hzyk⟩ := exists_lower_bound_finset v {0} (fun _ => y0 ^ k)
    have hzyk' : (zyk : WithTop ℤ) ≤ v.val (y0 ^ k) := hzyk 0 (Finset.mem_singleton_self 0)
    obtain ⟨Mk, hMk⟩ := ih (max (B - zy0) zyk)
    refine ⟨max Mk (B - zyk), fun y hy => ?_⟩
    have hpow := hMk y (le_trans (by exact_mod_cast le_max_left Mk (B - zyk)) hy)
    have hyk_ge : (zyk : WithTop ℤ) ≤ v.val (y ^ k) := by
      have heq : y ^ k = y0 ^ k - (y0 ^ k - y ^ k) := by ring
      rw [heq]
      exact le_trans (le_min hzyk' (le_trans (by exact_mod_cast le_max_right (B - zy0) zyk) hpow))
        (val_sub_ge v _ _)
    have heq : y0 ^ (k + 1) - y ^ (k + 1) = (y0 ^ k - y ^ k) * y0 + y ^ k * (y0 - y) := by
      rw [pow_succ, pow_succ]; ring
    rw [heq]
    have ht1 : (B : WithTop ℤ) ≤ v.val ((y0 ^ k - y ^ k) * y0) := by
      have h1 : ((B - zy0 : ℤ) : WithTop ℤ) ≤ v.val (y0 ^ k - y ^ k) :=
        le_trans (by exact_mod_cast le_max_left (B - zy0) zyk) hpow
      have hmul := val_mul_ge_int v h1 hzy0'
      have hBeq : B - zy0 + zy0 = B := by ring
      rwa [hBeq] at hmul
    have ht2 : (B : WithTop ℤ) ≤ v.val (y ^ k * (y0 - y)) := by
      have h2 : ((B - zyk : ℤ) : WithTop ℤ) ≤ v.val (y0 - y) :=
        le_trans (by exact_mod_cast le_max_right Mk (B - zyk)) hy
      have hmul := val_mul_ge_int v hyk_ge h2
      have hBeq : zyk + (B - zyk) = B := by ring
      rwa [hBeq] at hmul
    exact le_trans (le_min ht1 ht2) (v.val_add_ge _ _)

private theorem taylor_coeff_continuous
    {K L : Type*} [Field K] [Field L] {g : ℕ}
    (ι : K →+* L) (v : DiscreteValuedField L)
    (P : Polynomial (MvPolynomial (Fin g) K)) (c0 : Fin g → L) (y0 : L) (j : ℕ) (B : ℤ) :
    ∃ M : ℤ, ∀ (c : Fin g → L) (y : L),
      (∀ i : Fin g, (M : WithTop ℤ) ≤ v.val (c0 i - c i)) →
      (M : WithTop ℤ) ≤ v.val (y0 - y) →
      (B : WithTop ℤ) ≤
        v.val (((P.map (MvPolynomial.eval₂Hom ι c0)).taylor y0).coeff j -
          ((P.map (MvPolynomial.eval₂Hom ι c)).taylor y).coeff j) := by
  have htaylor_formula : ∀ (c : Fin g → L) (y : L),
      ((P.map (MvPolynomial.eval₂Hom ι c)).taylor y).coeff j =
        ∑ k ∈ Finset.range (P.natDegree + 1),
          MvPolynomial.eval₂ ι c (P.coeff (k + j)) * (y ^ k * (((k + j).choose j : ℕ) : L)) := by
    intro c y
    rw [Polynomial.taylor_coeff]
    have hdeg1 : (P.map (MvPolynomial.eval₂Hom ι c)).natDegree ≤ P.natDegree :=
      Polynomial.natDegree_map_le
    have hdeg2 : (Polynomial.hasseDeriv j (P.map (MvPolynomial.eval₂Hom ι c))).natDegree <
        P.natDegree + 1 := by
      have hhd : (Polynomial.hasseDeriv j (P.map (MvPolynomial.eval₂Hom ι c))).natDegree ≤
          (P.map (MvPolynomial.eval₂Hom ι c)).natDegree := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr ?_
        intro k hk
        rw [Polynomial.hasseDeriv_coeff]
        have hk0 : (P.map (MvPolynomial.eval₂Hom ι c)).coeff (k + j) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        simp [hk0]
      omega
    rw [Polynomial.eval_eq_sum_range' hdeg2]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [Polynomial.hasseDeriv_coeff, Polynomial.coeff_map, MvPolynomial.coe_eval₂Hom]
    ring
  have hterm_cont : ∀ k ∈ Finset.range (P.natDegree + 1),
      ∃ Mk : ℤ, ∀ (c : Fin g → L) (y : L),
        (∀ i : Fin g, (Mk : WithTop ℤ) ≤ v.val (c0 i - c i)) →
        (Mk : WithTop ℤ) ≤ v.val (y0 - y) →
        (B : WithTop ℤ) ≤
          v.val (MvPolynomial.eval₂ ι c0 (P.coeff (k + j)) *
              (y0 ^ k * (((k + j).choose j : ℕ) : L)) -
            MvPolynomial.eval₂ ι c (P.coeff (k + j)) *
              (y ^ k * (((k + j).choose j : ℕ) : L))) := by
    intro k _
    obtain ⟨zc, hzc⟩ := exists_lower_bound_finset v {0}
      (fun _ => MvPolynomial.eval₂ ι c0 (P.coeff (k + j)))
    have hzc0 : (zc : WithTop ℤ) ≤ v.val (MvPolynomial.eval₂ ι c0 (P.coeff (k + j))) :=
      hzc 0 (Finset.mem_singleton_self 0)
    obtain ⟨zy, hzy⟩ := exists_lower_bound_finset v {0} (fun _ => y0 ^ k)
    have hzy0 : (zy : WithTop ℤ) ≤ v.val (y0 ^ k) := hzy 0 (Finset.mem_singleton_self 0)
    obtain ⟨zb, hzb⟩ := exists_lower_bound_finset v {0} (fun _ => (((k + j).choose j : ℕ) : L))
    have hzb0 : (zb : WithTop ℤ) ≤ v.val (((k + j).choose j : ℕ) : L) :=
      hzb 0 (Finset.mem_singleton_self 0)
    obtain ⟨M1, hM1⟩ := mvPoly_continuous ι v (P.coeff (k + j)) c0 (max (B - zy - zb) zc)
    obtain ⟨M2, hM2⟩ := pow_sub_pow_continuous v y0 k (B - zc - zb)
    refine ⟨max M1 M2, fun c y hc hy => ?_⟩
    have hc' := hM1 c (fun i => le_trans (by exact_mod_cast le_max_left M1 M2) (hc i))
    have hy' := hM2 y (le_trans (by exact_mod_cast le_max_right M1 M2) hy)
    have hpc_ge : (zc : WithTop ℤ) ≤ v.val (MvPolynomial.eval₂ ι c (P.coeff (k + j))) := by
      have heq : MvPolynomial.eval₂ ι c (P.coeff (k + j)) =
          MvPolynomial.eval₂ ι c0 (P.coeff (k + j)) -
          (MvPolynomial.eval₂ ι c0 (P.coeff (k + j)) - MvPolynomial.eval₂ ι c (P.coeff (k + j))) := by
        ring
      rw [heq]
      exact le_trans (le_min hzc0 (le_trans (by exact_mod_cast le_max_right (B - zy - zb) zc) hc'))
        (val_sub_ge v _ _)
    have heq : MvPolynomial.eval₂ ι c0 (P.coeff (k + j)) *
          (y0 ^ k * (((k + j).choose j : ℕ) : L)) -
        MvPolynomial.eval₂ ι c (P.coeff (k + j)) *
          (y ^ k * (((k + j).choose j : ℕ) : L)) =
        ((MvPolynomial.eval₂ ι c0 (P.coeff (k + j)) - MvPolynomial.eval₂ ι c (P.coeff (k + j))) *
          y0 ^ k +
        MvPolynomial.eval₂ ι c (P.coeff (k + j)) * (y0 ^ k - y ^ k)) *
        (((k + j).choose j : ℕ) : L) := by ring
    rw [heq]
    have ht1 : ((B - zb : ℤ) : WithTop ℤ) ≤
        v.val ((MvPolynomial.eval₂ ι c0 (P.coeff (k + j)) -
          MvPolynomial.eval₂ ι c (P.coeff (k + j))) * y0 ^ k) := by
      have h1 : ((B - zy - zb : ℤ) : WithTop ℤ) ≤
          v.val (MvPolynomial.eval₂ ι c0 (P.coeff (k + j)) -
            MvPolynomial.eval₂ ι c (P.coeff (k + j))) :=
        le_trans (by exact_mod_cast le_max_left (B - zy - zb) zc) hc'
      have hmul := val_mul_ge_int v h1 hzy0
      have hBeq : B - zy - zb + zy = B - zb := by ring
      rwa [hBeq] at hmul
    have ht2 : ((B - zb : ℤ) : WithTop ℤ) ≤
        v.val (MvPolynomial.eval₂ ι c (P.coeff (k + j)) * (y0 ^ k - y ^ k)) := by
      have hmul := val_mul_ge_int v hpc_ge hy'
      have hBeq : zc + (B - zc - zb) = B - zb := by ring
      rwa [hBeq] at hmul
    have hsum_ge := le_trans (le_min ht1 ht2) (v.val_add_ge _ _)
    have hmul := val_mul_ge_int v hsum_ge hzb0
    have hBeq : B - zb + zb = B := by ring
    rwa [hBeq] at hmul
  have hmax : ∀ s : Finset ℕ, s ⊆ Finset.range (P.natDegree + 1) →
      ∃ Ms : ℤ, ∀ k ∈ s, ∀ (c : Fin g → L) (y : L),
        (∀ i : Fin g, (Ms : WithTop ℤ) ≤ v.val (c0 i - c i)) →
        (Ms : WithTop ℤ) ≤ v.val (y0 - y) →
        (B : WithTop ℤ) ≤
          v.val (MvPolynomial.eval₂ ι c0 (P.coeff (k + j)) *
              (y0 ^ k * (((k + j).choose j : ℕ) : L)) -
            MvPolynomial.eval₂ ι c (P.coeff (k + j)) *
              (y ^ k * (((k + j).choose j : ℕ) : L))) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert a s ha ih =>
      obtain ⟨Ms, hMs⟩ := ih (Finset.Subset.trans (Finset.subset_insert a s) hs)
      obtain ⟨Ma, hMa⟩ := hterm_cont a (hs (Finset.mem_insert_self a s))
      refine ⟨max Ms Ma, fun k hk c y hc hy => ?_⟩
      rcases Finset.mem_insert.mp hk with rfl | hks
      · exact hMa c y (fun i => le_trans (by exact_mod_cast le_max_right Ms Ma) (hc i))
          (le_trans (by exact_mod_cast le_max_right Ms Ma) hy)
      · exact hMs k hks c y (fun i => le_trans (by exact_mod_cast le_max_left Ms Ma) (hc i))
          (le_trans (by exact_mod_cast le_max_left Ms Ma) hy)
  obtain ⟨M, hM⟩ := hmax (Finset.range (P.natDegree + 1)) (Finset.Subset.refl _)
  refine ⟨M, fun c y hc hy => ?_⟩
  rw [htaylor_formula c0 y0, htaylor_formula c y, ← Finset.sum_sub_distrib]
  exact val_sum_ge v _ _ (B : WithTop ℤ) (fun k hk => hM k hk c y hc hy)

theorem completion_chart_hensel_approx (chart : CompletionChartData) :
    ∃ (c : Fin chart.g → chart.Kh) (y : chart.Kh),
      evalMvPoly chart.ιK chart.f c y = 0 ∧ evalMvPoly chart.ιK chart.h c y ≠ 0 := by
  let vH := chart.vH.toDiscreteValuedField
  let _ : IsLocalRing vH.valRing := chart.vH.isLocalRing
  let _ : HenselianLocalRing vH.valRing := chart.vH.henselian
  let ιHat : chart.K →+* chart.KHat := chart.ιH.comp chart.ιK
  let f0 : Polynomial chart.KHat := chart.f.map (MvPolynomial.eval₂Hom ιHat chart.c0)
  let h0 : Polynomial chart.KHat := chart.h.map (MvPolynomial.eval₂Hom ιHat chart.c0)
  let a0 : ℕ → chart.KHat := fun j => (f0.taylor chart.y0).coeff j
  let d0 : ℕ → chart.KHat := fun j => (h0.taylor chart.y0).coeff j
  have ha0_zero : a0 0 = 0 := by
    simp only [a0, Polynomial.taylor_coeff_zero]
    exact chart.f_root
  have ha0_one_ne : a0 1 ≠ 0 := by
    simp only [a0, Polynomial.taylor_coeff_one]
    have hder : f0.derivative = chart.f.derivative.map (MvPolynomial.eval₂Hom ιHat chart.c0) := by
      simp [f0, Polynomial.derivative_map]
    rw [hder]
    exact chart.fDeriv_ne
  have hd0_zero_ne : d0 0 ≠ 0 := by
    simp only [d0, Polynomial.taylor_coeff_zero]
    exact chart.h_ne
  obtain ⟨za1, hza1⟩ := exists_int_val_of_ne_zero chart.vHat ha0_one_ne
  obtain ⟨zd0, hzd0⟩ := exists_int_val_of_ne_zero chart.vHat hd0_zero_ne
  let df : ℕ := chart.f.natDegree
  let dh : ℕ := chart.h.natDegree
  obtain ⟨Mf, hMf⟩ := exists_lower_bound_finset chart.vHat (Finset.range (df + 1)) a0
  obtain ⟨Mh, hMh⟩ := exists_lower_bound_finset chart.vHat (Finset.range (dh + 1)) d0
  let m : ℕ := max 1 (max (Int.toNat (1 + za1 - Mf)) (Int.toNat (1 + zd0 - Mh)))
  have hm_pos : 1 ≤ m := le_max_left _ _
  have hm_f : 1 + za1 - Mf ≤ (m : ℤ) := by
    have : Int.toNat (1 + za1 - Mf) ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
    omega
  have hm_h : 1 + zd0 - Mh ≤ (m : ℤ) := by
    have : Int.toNat (1 + zd0 - Mh) ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
    omega
  let B : ℤ := max (max (1 + (m : ℤ) + za1) (za1 + 1)) (max (zd0 + 1) (max Mf Mh))
  have hcont_f : ∀ j ∈ Finset.range (df + 1),
      ∃ Mj : ℤ, ∀ (c : Fin chart.g → chart.KHat) (b : chart.KHat),
        (∀ i : Fin chart.g, (Mj : WithTop ℤ) ≤ chart.vHat.val (chart.c0 i - c i)) →
        (Mj : WithTop ℤ) ≤ chart.vHat.val (chart.y0 - b) →
        (B : WithTop ℤ) ≤
          chart.vHat.val (a0 j - ((chart.f.map (MvPolynomial.eval₂Hom ιHat c)).taylor b).coeff j) :=
    fun j _ => taylor_coeff_continuous ιHat chart.vHat chart.f chart.c0 chart.y0 j B
  have hcont_h : ∀ j ∈ Finset.range (dh + 1),
      ∃ Mj : ℤ, ∀ (c : Fin chart.g → chart.KHat) (b : chart.KHat),
        (∀ i : Fin chart.g, (Mj : WithTop ℤ) ≤ chart.vHat.val (chart.c0 i - c i)) →
        (Mj : WithTop ℤ) ≤ chart.vHat.val (chart.y0 - b) →
        (B : WithTop ℤ) ≤
          chart.vHat.val (d0 j - ((chart.h.map (MvPolynomial.eval₂Hom ιHat c)).taylor b).coeff j) :=
    fun j _ => taylor_coeff_continuous ιHat chart.vHat chart.h chart.c0 chart.y0 j B
  have hmax_all :
      ∃ M : ℤ,
        (∀ j ∈ Finset.range (df + 1), ∀ (c : Fin chart.g → chart.KHat) (b : chart.KHat),
          (∀ i : Fin chart.g, (M : WithTop ℤ) ≤ chart.vHat.val (chart.c0 i - c i)) →
          (M : WithTop ℤ) ≤ chart.vHat.val (chart.y0 - b) →
          (B : WithTop ℤ) ≤
            chart.vHat.val (a0 j - ((chart.f.map (MvPolynomial.eval₂Hom ιHat c)).taylor b).coeff j)) ∧
        (∀ j ∈ Finset.range (dh + 1), ∀ (c : Fin chart.g → chart.KHat) (b : chart.KHat),
          (∀ i : Fin chart.g, (M : WithTop ℤ) ≤ chart.vHat.val (chart.c0 i - c i)) →
          (M : WithTop ℤ) ≤ chart.vHat.val (chart.y0 - b) →
          (B : WithTop ℤ) ≤
            chart.vHat.val (d0 j - ((chart.h.map (MvPolynomial.eval₂Hom ιHat c)).taylor b).coeff j)) := by
    have hcombine : ∀ {s : Finset ℕ} {P : ℕ → (Fin chart.g → chart.KHat) → chart.KHat → Prop},
        (∀ j ∈ s, ∃ Mj : ℤ, ∀ c b,
          (∀ i, (Mj : WithTop ℤ) ≤ chart.vHat.val (chart.c0 i - c i)) →
          (Mj : WithTop ℤ) ≤ chart.vHat.val (chart.y0 - b) → P j c b) →
        ∃ M : ℤ, ∀ j ∈ s, ∀ c b,
          (∀ i, (M : WithTop ℤ) ≤ chart.vHat.val (chart.c0 i - c i)) →
          (M : WithTop ℤ) ≤ chart.vHat.val (chart.y0 - b) → P j c b := by
      intro s P hP
      induction s using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | insert a s ha ih =>
        obtain ⟨Ms, hMs⟩ := ih (fun j hj => hP j (Finset.mem_insert_of_mem hj))
        obtain ⟨Ma, hMa⟩ := hP a (Finset.mem_insert_self a s)
        refine ⟨max Ms Ma, fun j hj c b hc hb => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hjs
        · exact hMa c b (fun i => le_trans (by exact_mod_cast le_max_right Ms Ma) (hc i))
            (le_trans (by exact_mod_cast le_max_right Ms Ma) hb)
        · exact hMs j hjs c b (fun i => le_trans (by exact_mod_cast le_max_left Ms Ma) (hc i))
            (le_trans (by exact_mod_cast le_max_left Ms Ma) hb)
    obtain ⟨M1, hM1⟩ := hcombine hcont_f
    obtain ⟨M2, hM2⟩ := hcombine hcont_h
    refine ⟨max M1 M2,
      fun j hj c b hc hb => hM1 j hj c b
        (fun i => le_trans (by exact_mod_cast le_max_left M1 M2) (hc i))
        (le_trans (by exact_mod_cast le_max_left M1 M2) hb),
      fun j hj c b hc hb => hM2 j hj c b
        (fun i => le_trans (by exact_mod_cast le_max_right M1 M2) (hc i))
        (le_trans (by exact_mod_cast le_max_right M1 M2) hb)⟩
  obtain ⟨M, hMf_cont, hMh_cont⟩ := hmax_all
  choose c hc_dense using fun i : Fin chart.g => chart.dense (chart.c0 i) M
  obtain ⟨b, hb_dense⟩ := chart.dense chart.y0 M
  let fc : Polynomial chart.Kh := chart.f.map (MvPolynomial.eval₂Hom chart.ιK c)
  let hcPoly : Polynomial chart.Kh := chart.h.map (MvPolynomial.eval₂Hom chart.ιK c)
  let ac : ℕ → chart.Kh := fun j => (fc.taylor b).coeff j
  let dc : ℕ → chart.Kh := fun j => (hcPoly.taylor b).coeff j
  have hac_map : ∀ j : ℕ,
      chart.ιH (ac j) = ((chart.f.map (MvPolynomial.eval₂Hom ιHat (chart.ιH ∘ c))).taylor (chart.ιH b)).coeff j := by
    intro j
    have hmap : fc.map chart.ιH = chart.f.map (MvPolynomial.eval₂Hom ιHat (chart.ιH ∘ c)) := by
      simp only [fc, Polynomial.map_map]
      congr 1
      ext x
      · simp [ιHat]
      · simp
    rw [← hmap]
    simp only [ac, ← Polynomial.coeff_map, Polynomial.map_taylor]
  have hdc_map : ∀ j : ℕ,
      chart.ιH (dc j) = ((chart.h.map (MvPolynomial.eval₂Hom ιHat (chart.ιH ∘ c))).taylor (chart.ιH b)).coeff j := by
    intro j
    have hmap : hcPoly.map chart.ιH = chart.h.map (MvPolynomial.eval₂Hom ιHat (chart.ιH ∘ c)) := by
      simp only [hcPoly, Polynomial.map_map]
      congr 1
      ext x
      · simp [ιHat]
      · simp
    rw [← hmap]
    simp only [dc, ← Polynomial.coeff_map, Polynomial.map_taylor]
  have hdf_ge1 : 1 ≤ df := by
    by_contra hlt
    have hdf0 : df = 0 := by omega
    have hdeg_f0 : f0.natDegree = 0 := by
      have : f0.natDegree ≤ df := Polynomial.natDegree_map_le
      omega
    have hder0 : f0.derivative = 0 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg_f0, Polynomial.derivative_C]
    have ha01 : a0 1 = 0 := by
      simp [a0, Polynomial.taylor_coeff_one, hder0]
    exact ha0_one_ne ha01
  have hclose_f : ∀ j ∈ Finset.range (df + 1),
      (B : WithTop ℤ) ≤ chart.vHat.val (a0 j - chart.ιH (ac j)) := by
    intro j hj
    rw [hac_map j]
    exact hMf_cont j hj (chart.ιH ∘ c) (chart.ιH b) hc_dense hb_dense
  have hclose_h : ∀ j ∈ Finset.range (dh + 1),
      (B : WithTop ℤ) ≤ chart.vHat.val (d0 j - chart.ιH (dc j)) := by
    intro j hj
    rw [hdc_map j]
    exact hMh_cont j hj (chart.ιH ∘ c) (chart.ιH b) hc_dense hb_dense
  have hac1_val : vH.val (ac 1) = (za1 : WithTop ℤ) := by
    rw [← chart.val_compat]
    have heq : chart.ιH (ac 1) = a0 1 - (a0 1 - chart.ιH (ac 1)) := by ring
    rw [heq, sub_eq_add_neg]
    have hlt : chart.vHat.val (a0 1) < chart.vHat.val (-(a0 1 - chart.ιH (ac 1))) := by
      rw [val_neg, hza1]
      refine lt_of_lt_of_le ?_ (hclose_f 1 (Finset.mem_range.mpr (by omega)))
      exact_mod_cast (lt_of_lt_of_le (show za1 < za1 + 1 by omega)
        (le_trans (le_max_right _ _) (le_max_left _ _)))
    rw [val_add_eq_left_of_lt chart.vHat hlt, hza1]
  have hac1_ne : ac 1 ≠ 0 := by
    intro h0; rw [h0, vH.val_zero] at hac1_val; exact WithTop.top_ne_coe hac1_val
  have hdc0_val : vH.val (dc 0) = (zd0 : WithTop ℤ) := by
    rw [← chart.val_compat]
    have heq : chart.ιH (dc 0) = d0 0 - (d0 0 - chart.ιH (dc 0)) := by ring
    rw [heq, sub_eq_add_neg]
    have hlt : chart.vHat.val (d0 0) < chart.vHat.val (-(d0 0 - chart.ιH (dc 0))) := by
      rw [val_neg, hzd0]
      refine lt_of_lt_of_le ?_ (hclose_h 0 (Finset.mem_range.mpr (Nat.zero_lt_succ dh)))
      exact_mod_cast (lt_of_lt_of_le (show zd0 < zd0 + 1 by omega)
        (le_trans (le_max_left _ _) (le_max_right _ _)))
    rw [val_add_eq_left_of_lt chart.vHat hlt, hzd0]
  have hdc0_ne : dc 0 ≠ 0 := by
    intro h0; rw [h0, vH.val_zero] at hdc0_val; exact WithTop.top_ne_coe hdc0_val
  let pim : chart.Kh := vH.uniformizer ^ m
  have hpim_val : vH.val pim = ((m : ℤ) : WithTop ℤ) := val_uniformizer_pow vH m
  have hpim_ne : pim ≠ 0 := pow_ne_zero m (uniformizer_ne_zero vH)
  have hscale_ne : pim * ac 1 ≠ 0 := mul_ne_zero hpim_ne hac1_ne
  have hscale_val : vH.val (pim * ac 1) = (((m : ℤ) + za1 : ℤ) : WithTop ℤ) := by
    rw [vH.val_mul, hpim_val, hac1_val]; norm_cast
  let cCoeff : Fin (df + 1) → chart.Kh := fun j => pim ^ (j : ℕ) * ac j / (pim * ac 1)
  have hc0_ge1 : (1 : WithTop ℤ) ≤ vH.val (cCoeff ⟨0, Nat.zero_lt_succ df⟩) := by
    have hclose0 := hclose_f 0 (Finset.mem_range.mpr (Nat.zero_lt_succ df))
    rw [ha0_zero, zero_sub, val_neg, chart.val_compat] at hclose0
    have hge : ((1 + (m : ℤ) + za1 : ℤ) : WithTop ℤ) ≤ vH.val (ac 0) :=
      le_trans (by exact_mod_cast le_trans (le_max_left _ _) (le_max_left _ _)) hclose0
    have hdiv := val_div_ge_of_eq vH hge hscale_val
    have h1eq : 1 + (m : ℤ) + za1 - ((m : ℤ) + za1) = 1 := by ring
    rw [h1eq] at hdiv
    simpa [cCoeff] using hdiv
  have hc1_eq1 : cCoeff ⟨1, Nat.succ_lt_succ hdf_ge1⟩ = 1 := by
    simp only [cCoeff, pow_one]
    exact div_self hscale_ne
  have hc_ge2 : ∀ j : Fin (df + 1), 2 ≤ (j : ℕ) → (1 : WithTop ℤ) ≤ vH.val (cCoeff j) := by
    intro j hj2
    have hac_ge : (Mf : WithTop ℤ) ≤ vH.val (ac j) := by
      rw [← chart.val_compat]
      have heq : chart.ιH (ac j) = a0 j - (a0 j - chart.ιH (ac j)) := by ring
      rw [heq]
      refine le_trans (le_min (hMf j (Finset.mem_range.mpr j.2)) ?_) (val_sub_ge chart.vHat _ _)
      refine le_trans ?_ (hclose_f j (Finset.mem_range.mpr j.2))
      exact_mod_cast le_trans (le_max_left Mf Mh) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hpi_pow : vH.val (pim ^ (j : ℕ)) = (((j : ℤ) * (m : ℤ) : ℤ) : WithTop ℤ) := by
      rw [val_pow_nat, hpim_val]
      induction (j : ℕ) with
      | zero => simp
      | succ k ih => rw [succ_nsmul, ih]; norm_cast; ring
    have hnum_ge := val_mul_ge_int vH (le_of_eq hpi_pow.symm) hac_ge
    have hdiv := val_div_ge_of_eq vH hnum_ge hscale_val
    refine le_trans ?_ hdiv
    have hj' : (2 : ℤ) ≤ (j : ℤ) := by exact_mod_cast hj2
    have hm' : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm_pos
    have hcalc : (1 : ℤ) ≤ (j : ℤ) * (m : ℤ) + Mf - ((m : ℤ) + za1) := by nlinarith
    exact_mod_cast hcalc
  have hc_mem : ∀ j : Fin (df + 1), cCoeff j ∈ vH.valRing := by
    intro j
    change (0 : WithTop ℤ) ≤ vH.val (cCoeff j)
    by_cases hj0 : (j : ℕ) = 0
    · rw [show j = ⟨0, Nat.zero_lt_succ df⟩ from Fin.ext hj0]
      exact le_trans (by exact_mod_cast (show (0 : ℤ) ≤ 1 by omega)) hc0_ge1
    · by_cases hj1 : (j : ℕ) = 1
      · rw [show j = ⟨1, Nat.succ_lt_succ hdf_ge1⟩ from Fin.ext hj1, hc1_eq1, vH.val_one]
      · exact le_trans (by exact_mod_cast (show (0 : ℤ) ≤ 1 by omega)) (hc_ge2 j (by omega))
  let fTilde : Polynomial vH.valRing :=
    ∑ j : Fin (df + 1), Polynomial.C (⟨cCoeff j, hc_mem j⟩ : vH.valRing) * X ^ (j : ℕ)
  have hfTilde_coeff : ∀ k : ℕ,
      fTilde.coeff k = if hk : k < df + 1 then ⟨cCoeff ⟨k, hk⟩, hc_mem ⟨k, hk⟩⟩ else 0 := by
    intro k
    simp only [fTilde, finsetSum_coeff, coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hne
        have : k ≠ (j : ℕ) := fun h => hne (Fin.ext h.symm)
        simp [this]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · refine Finset.sum_eq_zero ?_
      intro j _
      have : k ≠ (j : ℕ) := by omega
      simp [this]
  have hf0 : fTilde.coeff 0 ∈ IsLocalRing.maximalIdeal vH.valRing := by
    rw [hfTilde_coeff 0]
    simp only [Nat.zero_lt_succ, ↓reduceDIte]
    rw [chart.vH.mem_maximalIdeal_iff]
    exact hc0_ge1
  have hf1 : fTilde.coeff 1 - 1 ∈ IsLocalRing.maximalIdeal vH.valRing := by
    rw [hfTilde_coeff 1]
    simp only [Nat.succ_lt_succ hdf_ge1, ↓reduceDIte]
    have hsub0 : (⟨cCoeff ⟨1, Nat.succ_lt_succ hdf_ge1⟩, hc_mem ⟨1, Nat.succ_lt_succ hdf_ge1⟩⟩ : vH.valRing) - 1 = 0 := by
      ext; exact sub_eq_zero.mpr hc1_eq1
    rw [hsub0]
    exact Ideal.zero_mem _
  have hfge : ∀ k : ℕ, 2 ≤ k → fTilde.coeff k ∈ IsLocalRing.maximalIdeal vH.valRing := by
    intro k hk2
    rw [hfTilde_coeff k]
    split_ifs with hk
    · rw [chart.vH.mem_maximalIdeal_iff]
      exact hc_ge2 ⟨k, hk⟩ hk2
    · exact Ideal.zero_mem _
  obtain ⟨Z, hZ_root, hZ_mem⟩ := nonmonic_hensel_of_reduce_X vH.valRing fTilde hf0 hf1 hfge
  have hZ_val : (1 : WithTop ℤ) ≤ vH.val Z.1 := (chart.vH.mem_maximalIdeal_iff Z).mp hZ_mem
  refine ⟨c, b + pim * Z.1, ?_, ?_⟩
  · change fc.eval (b + pim * Z.1) = 0
    have htaylor_eval : fc.eval (b + pim * Z.1) = (fc.taylor b).eval (pim * Z.1) := by
      have := Polynomial.taylor_eval_sub b fc (b + pim * Z.1)
      simpa [add_sub_cancel_left] using this.symm
    rw [htaylor_eval]
    have hdeg_fc : (fc.taylor b).natDegree < df + 1 := by
      have h1 : (fc.taylor b).natDegree ≤ fc.natDegree := by
        rw [Polynomial.natDegree_taylor]
      have h2 : fc.natDegree ≤ df := Polynomial.natDegree_map_le
      omega
    rw [Polynomial.eval_eq_sum_range' hdeg_fc]
    have hsum_eq : (∑ j ∈ Finset.range (df + 1), ac j * (pim * Z.1) ^ j) =
        (pim * ac 1) * (fTilde.eval Z).1 := by
      have hfZ : (fTilde.eval Z).1 = ∑ j : Fin (df + 1), cCoeff j * Z.1 ^ (j : ℕ) := by
        simp only [fTilde, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
          AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, SubmonoidClass.coe_pow]
      rw [hfZ, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl ?_
      intro j _
      simp only [cCoeff, mul_pow]
      field_simp [hpim_ne, hac1_ne]
    change (∑ j ∈ Finset.range (df + 1), ac j * (pim * Z.1) ^ j) = 0
    have hZ_eval : (fTilde.eval Z).1 = 0 := congrArg Subtype.val hZ_root
    rw [hsum_eq, hZ_eval, mul_zero]
  · change hcPoly.eval (b + pim * Z.1) ≠ 0
    intro hzero
    have htaylor_eval : hcPoly.eval (b + pim * Z.1) = (hcPoly.taylor b).eval (pim * Z.1) := by
      have := Polynomial.taylor_eval_sub b hcPoly (b + pim * Z.1)
      simpa [add_sub_cancel_left] using this.symm
    rw [htaylor_eval] at hzero
    have hdeg_hc : (hcPoly.taylor b).natDegree < dh + 1 := by
      have h1 : (hcPoly.taylor b).natDegree ≤ hcPoly.natDegree := by
        rw [Polynomial.natDegree_taylor]
      have h2 : hcPoly.natDegree ≤ dh := Polynomial.natDegree_map_le
      omega
    rw [Polynomial.eval_eq_sum_range' hdeg_hc] at hzero
    have hsplit : (∑ j ∈ Finset.range (dh + 1), dc j * (pim * Z.1) ^ j) / dc 0 =
        1 + ∑ j ∈ Finset.Ico 1 (dh + 1), dc j * (pim * Z.1) ^ j / dc 0 := by
      have hs := (Finset.sum_range_add_sum_Ico (fun j => dc j * (pim * Z.1) ^ j)
        (Nat.succ_le_succ (Nat.zero_le dh))).symm
      rw [hs, Finset.sum_range_one, pow_zero, mul_one, add_div, div_self hdc0_ne]
      congr 1
      simp only [div_eq_mul_inv, Finset.sum_mul]
    have htail : (1 : WithTop ℤ) ≤
        vH.val (∑ j ∈ Finset.Ico 1 (dh + 1), dc j * (pim * Z.1) ^ j / dc 0) := by
      refine val_sum_ge vH _ _ (1 : WithTop ℤ) ?_
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      have hjlt : j < dh + 1 := (Finset.mem_Ico.mp hj).2
      have hdc_ge : (Mh : WithTop ℤ) ≤ vH.val (dc j) := by
        rw [← chart.val_compat]
        have heq : chart.ιH (dc j) = d0 j - (d0 j - chart.ιH (dc j)) := by ring
        rw [heq]
        refine le_trans (le_min (hMh j (Finset.mem_range.mpr hjlt)) ?_) (val_sub_ge chart.vHat _ _)
        refine le_trans ?_ (hclose_h j (Finset.mem_range.mpr hjlt))
        exact_mod_cast le_trans (le_max_right Mf Mh) (le_trans (le_max_right _ _) (le_max_right _ _))
      have hy_ge : (((m : ℤ) + 1 : ℤ) : WithTop ℤ) ≤ vH.val (pim * Z.1) :=
        val_mul_ge_int vH (le_of_eq hpim_val.symm) hZ_val
      have hypow_ge := val_pow_ge_int vH hy_ge j
      have hnum_ge := val_mul_ge_int vH hdc_ge hypow_ge
      have hdiv := val_div_ge_of_eq vH hnum_ge hdc0_val
      refine le_trans ?_ hdiv
      have hj' : (1 : ℤ) ≤ (j : ℤ) := by exact_mod_cast hj1
      have hm' : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm_pos
      have hcalc : (1 : ℤ) ≤ Mh + (j : ℤ) * ((m : ℤ) + 1) - zd0 := by nlinarith
      exact_mod_cast hcalc
    have hlt : vH.val (1 : chart.Kh) <
        vH.val (∑ j ∈ Finset.Ico 1 (dh + 1), dc j * (pim * Z.1) ^ j / dc 0) := by
      rw [vH.val_one]
      exact lt_of_lt_of_le (by exact_mod_cast (show (0 : ℤ) < 1 by omega)) htail
    have hv0 : vH.val ((∑ j ∈ Finset.range (dh + 1), dc j * (pim * Z.1) ^ j) / dc 0) = 0 := by
      rw [hsplit, val_add_eq_left_of_lt vH hlt, vH.val_one]
    have hzero_div : (∑ j ∈ Finset.range (dh + 1), dc j * (pim * Z.1) ^ j) / dc 0 = 0 := by
      change (∑ j ∈ Finset.range (dh + 1), (hcPoly.taylor b).coeff j * (pim * Z.1) ^ j) / dc 0 = 0
      rw [hzero, zero_div]
    rw [hzero_div, vH.val_zero] at hv0
    exact WithTop.top_ne_coe hv0

/-! ### Part 6: Injectivity of `E`-algebra maps from an integral domain algebraic over `E[t]` -/

theorem injective_of_algebraic_of_transcendental
    (E A L : Type) [Field E] [CommRing A] [IsDomain A] [Algebra E A] [Field L]
    (ι : E →+* L) (φ : A →+* L) (tA : A)
    (hcompat : ∀ c : E, φ (algebraMap E A c) = ι c)
    (halg : ∀ a : A, a ≠ 0 →
      ∃ (n : ℕ) (c : Fin (n + 1) → Polynomial E),
        c ⟨0, Nat.zero_lt_succ n⟩ ≠ 0 ∧
        (∑ k : Fin (n + 1), aeval tA (c k) * a ^ (k : ℕ)) = 0)
    (htrans : ∀ q : Polynomial E, q ≠ 0 → q.eval₂ ι (φ tA) ≠ 0) :
    Function.Injective φ := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra hne
  obtain ⟨n, c, hc0, hsum⟩ := halg a hne
  have hmap : φ (∑ k : Fin (n + 1), aeval tA (c k) * a ^ (k : ℕ)) = 0 := by
    rw [hsum, map_zero]
  rw [map_sum] at hmap
  have hsingle : (∑ k : Fin (n + 1), φ (aeval tA (c k) * a ^ (k : ℕ))) =
      φ (aeval tA (c ⟨0, Nat.zero_lt_succ n⟩)) := by
    rw [Finset.sum_eq_single ⟨0, Nat.zero_lt_succ n⟩]
    · simp
    · intro k _ hk
      have hkpos : (k : ℕ) ≠ 0 := fun h0 => hk (Fin.ext h0)
      rw [map_mul, map_pow, ha, zero_pow hkpos, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [hsingle] at hmap
  have heval : φ (aeval tA (c ⟨0, Nat.zero_lt_succ n⟩)) =
      (c ⟨0, Nat.zero_lt_succ n⟩).eval₂ ι (φ tA) := by
    rw [aeval_def, Polynomial.hom_eval₂]
    congr 1
    ext x
    exact hcompat x
  rw [heval] at hmap
  exact htrans (c ⟨0, Nat.zero_lt_succ n⟩) hc0 hmap

/-- Complete proof of `core_hensel_rescaling_and_transcendence`. -/
theorem core_hensel_rescaling_and_transcendence_proof :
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
  refine ⟨nonmonic_hensel_of_reduce_X, localPoly_hensel_rescaling, ?_,
    completion_chart_hensel_approx, injective_of_algebraic_of_transcendental⟩
  intro E L _ _ ι π T N hπ hT
  exact ⟨by simpa using transcendental_mul_pow E L ι π T N 1 hπ le_rfl hT,
    transcendental_mul_pow E L ι π T N 2 hπ (by omega) hT⟩

end BSDCharP.Proofs
