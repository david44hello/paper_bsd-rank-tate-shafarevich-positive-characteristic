-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDCharP.Defs.Core
public import BSDCharP.Defs.Geometry
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Abstract interface inhabitation models at `p = 2` (and `d = 0, 1`)

Exhibits concrete inhabitants of every interface structure in `BSDCharP.Defs.Geometry`.
This is an abstract inhabitation check only and does not claim a geometric realization
or exercise every branch antecedent.
-/

public section

noncomputable section

namespace BSDCharP

open Polynomial
open scoped Classical

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private def transportHenselianDVR {L : Type} [Field L]
    (v : DiscreteValuedField L) {R : Type} [CommRing R] [IsLocalRing R]
    [HenselianRing R (IsLocalRing.maximalIdeal R)]
    (e : v.valRing ≃+* R) : HenselianDVRField L := by
  have hLoc : IsLocalRing v.valRing := by
    refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self (fun a => ?_)
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (e a) with h1 | h2
    · left
      have h := h1.map e.symm.toRingHom
      simpa using h
    · right
      have h := h2.map e.symm.toRingHom
      simpa [map_sub, map_one] using h
  letI := hLoc
  have hmem : ∀ x : v.valRing,
      x ∈ IsLocalRing.maximalIdeal v.valRing ↔ (1 : WithTop ℤ) ≤ v.val x.1 := by
    intro x
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    constructor
    · intro hnu
      by_cases h0 : x.1 = 0
      · rw [h0, v.val_zero]; exact le_top
      · have hx0 : (0 : WithTop ℤ) ≤ v.val x.1 := x.2
        rcases Option.eq_none_or_eq_some (v.val x.1) with htop | ⟨z, hz⟩
        · exact absurd ((v.val_eq_top_iff x.1).mp htop) h0
        · change v.val x.1 = (z : WithTop ℤ) at hz
          rw [hz] at hx0 ⊢
          have hz0 : 0 ≤ z := by exact_mod_cast hx0
          by_contra hlt
          have hzeq : z = 0 := by
            have : ¬ (1 : ℤ) ≤ z := by exact_mod_cast hlt
            omega
          apply hnu
          refine isUnit_iff_exists_inv.mpr ⟨⟨x.1⁻¹, ?_⟩, Subtype.ext (mul_inv_cancel₀ h0)⟩
          change (0 : WithTop ℤ) ≤ v.val x.1⁻¹
          have hmul : v.val (x.1 * x.1⁻¹) = 0 := by rw [mul_inv_cancel₀ h0, v.val_one]
          rw [v.val_mul, hz, hzeq] at hmul
          have hinv0 : v.val x.1⁻¹ = 0 := by simpa using hmul
          rw [hinv0]
    · intro h1 hu
      obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hu
      have hmul : v.val (x.1 * y.1) = 0 := by
        have hxy : x.1 * y.1 = 1 := congr_arg Subtype.val hy
        rw [hxy, v.val_one]
      rw [v.val_mul] at hmul
      have hy0 : (0 : WithTop ℤ) ≤ v.val y.1 := y.2
      have hge : (1 : WithTop ℤ) ≤ v.val x.1 + v.val y.1 := by
        calc (1 : WithTop ℤ) = 1 + 0 := (add_zero 1).symm
          _ ≤ v.val x.1 + v.val y.1 := add_le_add h1 hy0
      rw [hmul] at hge
      exact absurd (show (1 : ℤ) ≤ 0 by exact_mod_cast hge) (by omega)
  have hHens : HenselianLocalRing v.valRing := by
    refine { toIsLocalRing := hLoc, is_henselian := ?_ }
    intro f hf a0 ha0 hderiv
    have heval_map : ∀ (q : Polynomial v.valRing) (a : v.valRing),
        (q.map e.toRingHom).eval (e a) = e (q.eval a) := by
      intro q a
      rw [Polynomial.eval_map]
      exact (Polynomial.hom_eval₂ q (RingHom.id _) e.toRingHom a).symm
    have hmap_monic : (f.map e.toRingHom).Monic := hf.map e.toRingHom
    have hmap_eval : (f.map e.toRingHom).eval (e a0) ∈ IsLocalRing.maximalIdeal R := by
      rw [heval_map]
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at ha0 ⊢
      intro hu
      exact ha0 (by simpa using hu.map e.symm.toRingHom)
    have hmap_deriv : IsUnit (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)
        ((f.map e.toRingHom).derivative.eval (e a0))) := by
      rw [Polynomial.derivative_map, heval_map]
      exact (hderiv.map e.toRingHom).map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R))
    obtain ⟨b, hb_root, hb_sub⟩ :=
      HenselianRing.is_henselian (R := R) (I := IsLocalRing.maximalIdeal R)
        (f.map e.toRingHom) hmap_monic (e a0) hmap_eval hmap_deriv
    refine ⟨e.symm b, ?_, ?_⟩
    · rw [Polynomial.IsRoot.def] at hb_root ⊢
      apply e.injective
      rw [map_zero, ← heval_map, e.apply_symm_apply]
      exact hb_root
    · rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hb_sub ⊢
      intro hu
      apply hb_sub
      have h2 : e (e.symm b - a0) = b - e a0 := by rw [map_sub, e.apply_symm_apply]
      rw [← h2]
      exact hu.map e.toRingHom
  exact
    { toDiscreteValuedField := v
      isLocalRing := hLoc
      mem_maximalIdeal_iff := hmem
      henselian := hHens }

private def laurentDiscreteVal (k : Type) [Field k] :
    DiscreteValuedField (LaurentSeries k) where
  val x := x.orderTop
  val_zero := HahnSeries.orderTop_zero
  val_eq_top_iff _ := HahnSeries.orderTop_eq_top
  val_one := HahnSeries.orderTop_one
  val_mul x y := HahnSeries.orderTop_mul x y
  val_add_ge _ _ := HahnSeries.min_orderTop_le_orderTop_add
  uniformizer := HahnSeries.single 1 (1 : k)
  val_uniformizer := HahnSeries.orderTop_single one_ne_zero

private def laurentPowerSeriesHom (k : Type) [Field k] :
    PowerSeries k →+* (laurentDiscreteVal k).valRing :=
  (HahnSeries.ofPowerSeries ℤ k).codRestrict (laurentDiscreteVal k).valRing (fun f => by
    change (0 : WithTop ℤ) ≤ (HahnSeries.ofPowerSeries ℤ k f).orderTop
    rw [HahnSeries.le_orderTop_iff_forall]
    intro i hi
    have hlt : i < 0 := by exact_mod_cast hi
    rw [HahnSeries.ofPowerSeries_apply]
    exact HahnSeries.embDomain_of_notMem_range (by
      rintro ⟨n, hn⟩
      change (n : ℤ) = i at hn
      omega))

private def laurentValRingEquiv (k : Type) [Field k] :
    (laurentDiscreteVal k).valRing ≃+* PowerSeries k :=
  (RingEquiv.ofBijective (laurentPowerSeriesHom k) (by
    constructor
    · intro f g hfg
      have h1 : HahnSeries.ofPowerSeries ℤ k f = HahnSeries.ofPowerSeries ℤ k g :=
        congr_arg Subtype.val hfg
      ext n
      have h2 := congr_arg (fun s : LaurentSeries k => s.coeff (n : ℤ)) h1
      simpa [LaurentSeries.coeff_coe_powerSeries] using h2
    · intro x
      refine ⟨PowerSeries.mk (fun n => x.1.coeff (n : ℤ)), ?_⟩
      apply Subtype.ext
      ext n
      by_cases hn : 0 ≤ n
      · lift n to ℕ using hn
        change (HahnSeries.ofPowerSeries ℤ k (PowerSeries.mk fun n => x.1.coeff ↑n)).coeff ↑n = x.1.coeff ↑n
        simp [LaurentSeries.coeff_coe_powerSeries]
      · push Not at hn
        change (HahnSeries.ofPowerSeries ℤ k (PowerSeries.mk fun n => x.1.coeff ↑n)).coeff n = x.1.coeff n
        rw [HahnSeries.ofPowerSeries_apply]
        rw [HahnSeries.embDomain_of_notMem_range (by rintro ⟨m, hm⟩; change (m : ℤ) = n at hm; omega)]
        have hlt : (n : WithTop ℤ) < x.1.orderTop :=
          lt_of_lt_of_le (by exact_mod_cast hn) x.2
        rw [HahnSeries.coeff_eq_zero_of_lt_orderTop hlt])).symm

private def laurentHenselianDVR (k : Type) [Field k] :
    HenselianDVRField (LaurentSeries k) := by
  have hmax : IsLocalRing.maximalIdeal (PowerSeries k) = Ideal.span {PowerSeries.X} :=
    PowerSeries.maximalIdeal_eq_span_X
  haveI : IsAdicComplete (IsLocalRing.maximalIdeal (PowerSeries k)) (PowerSeries k) := by
    rw [hmax]
    infer_instance
  exact transportHenselianDVR (laurentDiscreteVal k) (laurentValRingEquiv k)

private def concreteCompletionChart : CompletionChartData where
  g := 0
  K := LaurentSeries (ZMod 2)
  Kh := LaurentSeries (ZMod 2)
  KHat := LaurentSeries (ZMod 2)
  ιK := RingHom.id _
  ιH := RingHom.id _
  vHat := laurentDiscreteVal (ZMod 2)
  vH := laurentHenselianDVR (ZMod 2)
  val_compat := fun _ => rfl
  dense := fun x _ => ⟨x, by simp [laurentDiscreteVal]⟩
  f := X
  h := 1
  c0 := Fin.elim0
  y0 := 0
  f_root := by simp [evalMvPoly]
  fDeriv_ne := by simp [evalMvPolyDerivY]
  h_ne := by simp [evalMvPoly]

private def concreteSharpnessModel : SharpnessModelData 2 := by
  let Fh := LaurentSeries (ZMod 2)
  haveI : CharP Fh 2 := (RingHom.charP_iff_charP (HahnSeries.C (R := ZMod 2) (Γ := ℤ)) 2).mp inferInstance
  let L := AlgebraicClosure Fh
  let x : Fh := HahnSeries.single 1 1
  have hdeg : (X ^ 2 - X - C (algebraMap Fh L x)⁻¹ : Polynomial L).degree ≠ 0 := by
    have hnd : (X ^ 2 - X - C (algebraMap Fh L x)⁻¹ : Polynomial L).natDegree = 2 := by
      have h1 : (X ^ 2 - X : Polynomial L).natDegree = 2 := by
        rw [natDegree_sub_eq_left_of_natDegree_lt (by simp), natDegree_X_pow]
      rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [h1, natDegree_C]; omega), h1]
    rw [degree_eq_natDegree (by intro h0; rw [h0, natDegree_zero] at hnd; omega), hnd]
    simp
  let z0 : L := Classical.choose
    (IsAlgClosed.exists_root (X ^ 2 - X - C (algebraMap Fh L x)⁻¹ : Polynomial L) hdeg)
  have hz0 : z0 ^ 2 - z0 = (algebraMap Fh L x)⁻¹ := by
    have hr := Classical.choose_spec
      (IsAlgClosed.exists_root (X ^ 2 - X - C (algebraMap Fh L x)⁻¹ : Polynomial L) hdeg)
    rw [IsRoot.def, eval_sub, eval_sub, eval_pow, eval_X, eval_C] at hr
    exact sub_eq_zero.mp hr
  exact
    { kField := ZMod 2
      Fh := Fh
      vFh := laurentHenselianDVR (ZMod 2)
      x := x
      y := 1
      val_x := (laurentDiscreteVal (ZMod 2)).val_uniformizer
      val_y := (laurentDiscreteVal (ZMod 2)).val_one
      L := L
      ιFhL := algebraMap Fh L
      z := z0
      artin_schreier_eq := hz0
      F := Fh
      vYInf := laurentDiscreteVal (ZMod 2)
      xF := 1
      yF := HahnSeries.single (-1) 1
      valYInf_x := (laurentDiscreteVal (ZMod 2)).val_one
      valYInf_y := HahnSeries.orderTop_single one_ne_zero
      BrF := ZMod 2
      BrFTameP := ⊤
      alpha := 1
      alpha_p_tors := by decide
      alpha_mem_tameP := trivial
      H1kx := ZMod 2
      chi := 1
      residueAtYInf := AddSubgroup.subtype ⊤
      residue_of_valYInf := fun n hn => by
        have h1 : (laurentDiscreteVal (ZMod 2)).val (1 + (1 : Fh) ^ 2 * HahnSeries.single (-1) 1) =
            ((-1 : ℤ) : WithTop ℤ) := by
          change HahnSeries.orderTop ((1 : LaurentSeries (ZMod 2)) +
            (1 : LaurentSeries (ZMod 2)) ^ 2 * HahnSeries.single (-1) 1) = ((-1 : ℤ) : WithTop ℤ)
          apply le_antisymm
          · exact HahnSeries.orderTop_le_of_coeff_ne_zero (by
              rw [one_pow, one_mul, HahnSeries.coeff_add, HahnSeries.coeff_one, HahnSeries.coeff_single]
              simp)
          · rw [HahnSeries.le_orderTop_iff_forall]
            intro m hm
            have hmZ : m < -1 := by exact_mod_cast hm
            have hm0 : m ≠ 0 := by omega
            have hm1 : m ≠ -1 := by omega
            rw [one_pow, one_mul, HahnSeries.coeff_add, HahnSeries.coeff_one, HahnSeries.coeff_single]
            simp [hm0, hm1]
        rw [h1] at hn
        have hn_eq : n = -1 := by exact_mod_cast hn.symm
        subst hn_eq
        decide
      H1kxSh := ZMod 2
      resChiX0 := AddMonoidHom.id (ZMod 2)
      e0_x0 := 2
      d0_x0 := 2
      vz_x0 := -1
      e0_x0_bounds := ⟨by omega, le_refl 2, le_refl 2⟩
      pole_val_x0 := by norm_num
      chi_ramified_of_deg_gt_one := fun _ => by decide
      PrimeDivisor := PUnit
      divX0 := PUnit.unit
      isTameAt := fun _ _ => True
      tame_away_from_x0 := fun _ _ => trivial
      tame_at_x0_of_base_norm := fun _ => trivial
      isTameAtGauss := fun a => a = 0
      zero_tame_at_gauss := rfl
      gauss_tame_norm_data := fun h => absurd h (by decide) }

/-- Embedding `RatFunc (ZMod 2) →+* LaurentSeries (RatFunc (ZMod 2))` sending `X ↦ π` (`single 1 1`). -/
private def ratFuncToLaurent :
    RatFunc (ZMod 2) →+* LaurentSeries (RatFunc (ZMod 2)) := by
  let baseHom : Polynomial (ZMod 2) →+* LaurentSeries (RatFunc (ZMod 2)) :=
    Polynomial.eval₂RingHom
      ((HahnSeries.C (R := RatFunc (ZMod 2)) (Γ := ℤ)).comp (algebraMap (ZMod 2) (RatFunc (ZMod 2))))
      (HahnSeries.single (1 : ℤ) (1 : RatFunc (ZMod 2)))
  have hcoeff : ∀ (q : Polynomial (ZMod 2)) (n : ℕ),
      (baseHom q).coeff (n : ℤ) = algebraMap (ZMod 2) (RatFunc (ZMod 2)) (q.coeff n) := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p1 p2 ih1 ih2 =>
      intro n; simp [map_add, ih1, ih2]
    | monomial k a =>
      intro n
      have hpow : (HahnSeries.single (1 : ℤ) (1 : RatFunc (ZMod 2))) ^ k =
          HahnSeries.single (k : ℤ) (1 : RatFunc (ZMod 2)) := by
        induction k with
        | zero => ext i; simp [HahnSeries.coeff_one]
        | succ m ihm =>
          rw [pow_succ, ihm, HahnSeries.single_mul_single, one_mul]; congr 1
      rw [show baseHom (monomial k a) =
          HahnSeries.C (algebraMap (ZMod 2) (RatFunc (ZMod 2)) a) *
            (HahnSeries.single (1 : ℤ) (1 : RatFunc (ZMod 2))) ^ k by
        simp [baseHom]]
      rw [hpow, HahnSeries.C_apply, HahnSeries.single_mul_single, mul_one, zero_add,
        HahnSeries.coeff_single, Polynomial.coeff_monomial]
      by_cases hkn : k = n
      · subst hkn; simp
      · simp [hkn, Ne.symm hkn]
  have hinj : Function.Injective baseHom := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    ext n
    have hc := hcoeff q n
    rw [hq, HahnSeries.coeff_zero] at hc
    exact (algebraMap (ZMod 2) (RatFunc (ZMod 2))).injective (by simpa using hc.symm)
  exact IsLocalization.lift (M := nonZeroDivisors (Polynomial (ZMod 2)))
    (g := baseHom) (fun y => isUnit_iff_ne_zero.mpr (by
      intro h0
      have hy0 : (y : Polynomial (ZMod 2)) = 0 := hinj (by rw [h0, map_zero])
      exact nonZeroDivisors.ne_zero y.2 hy0))

private lemma ratFuncToLaurent_algebraMap (q : Polynomial (ZMod 2)) :
    ratFuncToLaurent (algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) q) =
      Polynomial.eval₂RingHom
        ((HahnSeries.C (R := RatFunc (ZMod 2)) (Γ := ℤ)).comp (algebraMap (ZMod 2) (RatFunc (ZMod 2))))
        (HahnSeries.single (1 : ℤ) (1 : RatFunc (ZMod 2))) q := by
  dsimp [ratFuncToLaurent]
  exact IsLocalization.lift_eq _ q

private def concreteResidueTest : ResidueTestData 2 := by
  let E := RatFunc (ZMod 2)
  let L := LaurentSeries E
  let ι := ratFuncToLaurent
  have hpi_img : ι RatFunc.X = HahnSeries.single (1 : ℤ) (1 : E) := by
    have hX : (RatFunc.X : E) = algebraMap (Polynomial (ZMod 2)) E Polynomial.X := rfl
    rw [hX]
    dsimp [ι]
    rw [ratFuncToLaurent_algebraMap]
    simp
  have hT_ne : HahnSeries.single (0 : ℤ) (RatFunc.X : E) ≠ 0 := by
    intro h0
    have hc := congr_arg (fun s : L => s.coeff 0) h0
    simp at hc
    exact RatFunc.X_ne_zero hc
  let TL : Lˣ := Units.mk0 (HahnSeries.single (0 : ℤ) (RatFunc.X : E)) hT_ne
  have halg_ne : ∀ r : Polynomial (ZMod 2), r ≠ 0 →
      algebraMap (Polynomial (ZMod 2)) E r ≠ 0 := fun r hr h0 =>
    hr (IsFractionRing.injective (Polynomial (ZMod 2)) E (by rw [h0, map_zero]))
  have hTL_trans : ∀ q : Polynomial E, q ≠ 0 → q.eval₂ ι TL.1 ≠ 0 := by
    intro q hq hev
    have hmk : ∀ i : Fin (q.natDegree + 1),
        ∃ (num den : Polynomial (ZMod 2)), den ≠ 0 ∧
          q.coeff i.1 = algebraMap (Polynomial (ZMod 2)) E num /
            algebraMap (Polynomial (ZMod 2)) E den := by
      intro i
      obtain ⟨⟨num, ⟨den, hden⟩⟩, hEq⟩ := IsLocalization.surj
        (nonZeroDivisors (Polynomial (ZMod 2))) (q.coeff i.1)
      have hden0 : den ≠ 0 := nonZeroDivisors.ne_zero hden
      have hdenE : algebraMap (Polynomial (ZMod 2)) E den ≠ 0 := halg_ne den hden0
      exact ⟨num, den, hden0, by rw [eq_div_iff hdenE]; simpa [mul_comm] using hEq⟩
    choose num den hden0 hqcoeff using hmk
    set Dden : Polynomial (ZMod 2) := ∏ i : Fin (q.natDegree + 1), den i
    have hDden0 : Dden ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hden0 i)
    let p_i : Fin (q.natDegree + 1) → Polynomial (ZMod 2) := fun i =>
      num i * ∏ j ∈ Finset.univ.erase i, den j
    have hmul_coeff : ∀ i : Fin (q.natDegree + 1),
        algebraMap (Polynomial (ZMod 2)) E Dden * q.coeff i.1 =
          algebraMap (Polynomial (ZMod 2)) E (p_i i) := by
      intro i
      have hsplit : Dden = den i * ∏ j ∈ Finset.univ.erase i, den j :=
        (Finset.mul_prod_erase Finset.univ den (Finset.mem_univ i)).symm
      rw [hqcoeff i, hsplit, map_mul]
      have hdenE : algebraMap (Polynomial (ZMod 2)) E (den i) ≠ 0 := halg_ne (den i) (hden0 i)
      calc
        algebraMap (Polynomial (ZMod 2)) E (den i) *
            algebraMap (Polynomial (ZMod 2)) E (∏ j ∈ Finset.univ.erase i, den j) *
            (algebraMap (Polynomial (ZMod 2)) E (num i) /
              algebraMap (Polynomial (ZMod 2)) E (den i))
            = (algebraMap (Polynomial (ZMod 2)) E (den i) /
                algebraMap (Polynomial (ZMod 2)) E (den i)) *
              (algebraMap (Polynomial (ZMod 2)) E (num i) *
                algebraMap (Polynomial (ZMod 2)) E (∏ j ∈ Finset.univ.erase i, den j)) := by ring
        _ = algebraMap (Polynomial (ZMod 2)) E (p_i i) := by
            rw [div_self hdenE, one_mul, ← map_mul]
    have hsum0 : (∑ i : Fin (q.natDegree + 1),
        ι (algebraMap (Polynomial (ZMod 2)) E (p_i i)) * TL.1 ^ (i : ℕ)) = 0 := by
      have h1 : ι (algebraMap (Polynomial (ZMod 2)) E Dden) * q.eval₂ ι TL.1 = 0 := by
        rw [hev, mul_zero]
      rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range] at h1
      rw [← h1]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← mul_assoc, ← map_mul, hmul_coeff i]
    have hp_zero : ∀ i : Fin (q.natDegree + 1), p_i i = 0 := by
      have hcoeff_all : ∀ (n : ℕ) (i : Fin (q.natDegree + 1)), (p_i i).coeff n = 0 := by
        intro n
        have hcoeff_sum : ∀ {α : Type} (s : Finset α) (f : α → L),
            (∑ a ∈ s, f a).coeff (n : ℤ) = ∑ a ∈ s, (f a).coeff (n : ℤ) := by
          intro α s f
          induction s using Finset.cons_induction with
          | empty => simp
          | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, HahnSeries.coeff_add, ih]
        have hm : (∑ i : Fin (q.natDegree + 1),
            (ι (algebraMap (Polynomial (ZMod 2)) E (p_i i)) * TL.1 ^ (i : ℕ)).coeff (n : ℤ)) = 0 := by
          rw [← hcoeff_sum, hsum0, HahnSeries.coeff_zero]
        have hTL_pow : ∀ k : ℕ, TL.1 ^ k = HahnSeries.single (0 : ℤ) ((RatFunc.X : E) ^ k) := by
          intro k
          induction k with
          | zero => ext i; simp [HahnSeries.coeff_one]
          | succ r ihr =>
            rw [pow_succ, ihr]
            change HahnSeries.single 0 (RatFunc.X ^ r) * HahnSeries.single 0 RatFunc.X = _
            rw [HahnSeries.single_mul_single, zero_add, pow_succ]
        have hterm : ∀ i : Fin (q.natDegree + 1),
            (ι (algebraMap (Polynomial (ZMod 2)) E (p_i i)) * TL.1 ^ (i : ℕ)).coeff (n : ℤ) =
              algebraMap (ZMod 2) E ((p_i i).coeff n) * (RatFunc.X : E) ^ (i : ℕ) := by
          intro i
          rw [hTL_pow i.1]
          have hιp : ι (algebraMap (Polynomial (ZMod 2)) E (p_i i)) =
              Polynomial.eval₂RingHom
                ((HahnSeries.C (R := E) (Γ := ℤ)).comp (algebraMap (ZMod 2) E))
                (HahnSeries.single (1 : ℤ) (1 : E)) (p_i i) :=
            ratFuncToLaurent_algebraMap (p_i i)
          rw [hιp, HahnSeries.coeff_mul_single, sub_zero]
          have hpc : (Polynomial.eval₂RingHom
              ((HahnSeries.C (R := E) (Γ := ℤ)).comp (algebraMap (ZMod 2) E))
              (HahnSeries.single (1 : ℤ) (1 : E)) (p_i i)).coeff (n : ℤ) =
              algebraMap (ZMod 2) E ((p_i i).coeff n) := by
            induction p_i i using Polynomial.induction_on' with
            | add a b iha ihb =>
                rw [map_add, HahnSeries.coeff_add, Polynomial.coeff_add, map_add, iha, ihb]
            | monomial k a =>
              have hpow : (HahnSeries.single (1 : ℤ) (1 : E)) ^ k = HahnSeries.single (k : ℤ) (1 : E) := by
                induction k with
                | zero => ext j; simp [HahnSeries.coeff_one]
                | succ r ihr => rw [pow_succ, ihr, HahnSeries.single_mul_single, one_mul]; congr 1
              rw [show Polynomial.eval₂RingHom
                  ((HahnSeries.C (R := E) (Γ := ℤ)).comp (algebraMap (ZMod 2) E))
                  (HahnSeries.single (1 : ℤ) (1 : E)) (monomial k a) =
                  HahnSeries.C (algebraMap (ZMod 2) E a) *
                    (HahnSeries.single (1 : ℤ) (1 : E)) ^ k by simp]
              rw [hpow, HahnSeries.C_apply, HahnSeries.single_mul_single, mul_one, zero_add,
                HahnSeries.coeff_single, Polynomial.coeff_monomial]
              by_cases hkn : k = n
              · subst hkn; simp
              · simp [hkn, Ne.symm hkn]
          rw [hpc]
        have hpolyE : (∑ i : Fin (q.natDegree + 1),
            algebraMap (ZMod 2) E ((p_i i).coeff n) * (RatFunc.X : E) ^ (i : ℕ)) = 0 := by
          rw [← hm]
          exact Finset.sum_congr rfl (fun i _ => (hterm i).symm)
        let Qn : Polynomial (ZMod 2) := ∑ i : Fin (q.natDegree + 1), Polynomial.monomial i.1 ((p_i i).coeff n)
        have hQn0 : algebraMap (Polynomial (ZMod 2)) E Qn = 0 := by
          rw [map_sum, ← hpolyE]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
          rfl
        have hQn_zero : Qn = 0 := (map_eq_zero_iff (algebraMap (Polynomial (ZMod 2)) E)
          (IsFractionRing.injective (Polynomial (ZMod 2)) E)).mp hQn0
        intro i
        have hc := congr_arg (fun r : Polynomial (ZMod 2) => r.coeff i.1) hQn_zero
        simp only [Qn, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at hc
        rw [Finset.sum_eq_single i (fun j _ hji => by simp [Fin.val_ne_of_ne hji])
          (fun hi => absurd (Finset.mem_univ i) hi)] at hc
        simpa using hc
      intro i; ext n; exact hcoeff_all n i
    have hlead_ne : q.coeff q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
    let iLast : Fin (q.natDegree + 1) := ⟨q.natDegree, Nat.lt_succ_self _⟩
    have hzero := hmul_coeff iLast
    rw [hp_zero iLast, map_zero] at hzero
    exact hlead_ne ((mul_eq_zero.mp hzero).resolve_left (halg_ne Dden hDden0))
  exact
    { R0h := ZMod 2
      Rh := PUnit
      Et_h := ⊤
      Et_h_surj_mod_m := by simp
      BrF := PUnit
      alpha := 0
      alpha_p_tors := rfl
      DivValF := PUnit
      BrFsh := fun _ => PUnit
      resShF := fun _ => 0
      alpha_tame := fun _ => rfl
      E := E
      L := L
      ιEL := ι
      vL := laurentHenselianDVR E
      piE := RatFunc.X
      piE_ne_zero := RatFunc.X_ne_zero
      val_piE := by rw [hpi_img]; exact (laurentDiscreteVal E).val_uniformizer
      T_L := TL
      val_T_L := HahnSeries.orderTop_single RatFunc.X_ne_zero
      T_L_transcendental := hTL_trans
      trdegF := 2
      trdegE := 1
      trdegU := 0
      v_divisorial := rfl
      u_divisorial := rfl
      A := Polynomial E
      tA := Polynomial.X
      A_alg_over_Et := fun a ha => ⟨1, fun k => if k.1 = 0 then -a else 1,
        by simp [ha], by rw [Fin.sum_univ_two]; simp [aeval_X_left]⟩
      degG := 1
      degH := 0
      degG_ge_one := le_refl 1
      gCoeffs := fun i => if i.1 = 0 then ⟨0, 1, by simp⟩ else ⟨1, 1, by simp⟩
      hCoeffs := fun _ => ⟨1, 1, by simp⟩
      g0_evalZero := by simp [LocalPoly.evalZero]
      g1_evalZero_ne := by simp [LocalPoly.evalZero]
      h0_evalZero_ne := by simp [LocalPoly.evalZero]
      chartMap := fun τ _ _ _ _ _ _ => ⟨Polynomial.eval₂RingHom ι τ, fun _ => by simp, by simp⟩
      BrFhTameP := PUnit
      BrP := PUnit
      BrE_p := PUnit
      H1E_p := PUnit
      resFFh := 0
      inclEh := 0
      resVh := 0
      symUniformizerH := 0
      hu_wu_section := fun _ _ => rfl
      hu_wu_exact := fun _ _ _ => ⟨PUnit.unit, rfl⟩
      resFP := 0
      inclEP := 0
      symUniformizerP := 0
      descend_split_equality := fun _ _ _ => rfl
      BrL' := PUnit
      betaL' := 0
      symbol := fun _ => 1
      pullback_valuation_and_split := fun _ _ _ _ _ _ =>
        ⟨1, rfl, fun _ => ⟨PUnit.unit, 0, 0, rfl, fun _ => rfl, fun _ => rfl⟩⟩
      hField := ZMod 2
      isRamifiedAtU := False
      ramified_norm_data := fun h _ => False.elim h }

private abbrev trivialSepKernel : SeparableKernelData where
  BrV := PUnit
  BrE := PUnit
  BrV0 := PUnit
  BrW := PUnit
  BrL := PUnit
  resVE := 0
  resVV0 := 0
  resV0W := 0
  resEL := 0
  resWL := 0
  res_comm := fun _ => rfl
  resVV0_injective := fun _ _ _ => rfl
  resWL_injective := fun _ _ _ => rfl
  galoisOrder := 1
  galoisOrder_pos := Nat.one_pos
  H2Units := PUnit
  H1Pic := PUnit
  H2_fg := inferInstance
  H1_fg := inferInstance
  H2_annihilated := fun _ => rfl
  H1_annihilated := fun _ => rfl
  Q1 := PUnit
  S1 := ⊥
  q1Surj := 0
  q1Surj_surjective := fun _ => ⟨0, rfl⟩
  Q2 := PUnit
  S2 := ⊥
  q2Surj := 0
  q2Surj_surjective := fun _ => ⟨0, rfl⟩
  edgeMap := 0
  kerEdgeEmbed := 0
  kerEdgeEmbed_injective := fun _ _ _ => Subtype.ext (Subtype.ext rfl)

private abbrev trivialFixedOpen : FixedOpenData 2 where
  BrV := PUnit
  DivValF := PUnit
  BrFsh := fun _ => PUnit
  locResF := fun _ => 0
  H2Et := fun _ _ _ => PUnit
  H1GalH1Geom := fun _ _ _ => PUnit
  H0GalH2Geom := fun _ _ _ => PUnit
  hsLeft := fun _ _ _ => 0
  hsRight := fun _ _ _ => 0
  hs_exact := fun _ _ _ _ _ => ⟨PUnit.unit, rfl⟩
  kummerSurj := fun _ _ _ => 0
  kummerSurj_surjective := fun _ _ _ _ => ⟨PUnit.unit, Subtype.ext rfl⟩
  BrV' := PUnit
  DivValE := PUnit
  BrEsh := fun _ => PUnit
  locResE := fun _ => 0
  pullback := 0
  resVal := fun _ => PUnit.unit
  embSh := fun _ => 0
  pullback_loc_comm := fun _ _ => rfl
  sepKernel := trivialSepKernel
  sepKernelEmbed := 0
  sepKernelEmbed_injective := fun _ _ _ => rfl
  sepKernel_ker_le := fun _ _ => rfl
  numBoundary := 0
  H1Generic := fun _ => PUnit
  H1Etale := fun _ => ⊥
  H0Boundary := fun _ => PUnit
  H1CohBoundary := fun _ => PUnit
  asLeft := fun _ => 0
  asRight := fun _ => 0
  as_exact := fun _ _ _ => ⟨PUnit.unit, Subtype.ext rfl⟩
  boundaryResidue := fun _ => 0
  Codim1Point := fun i => Fin.elim0 i
  H1LocalU := fun _ _ => PUnit
  resAtU := fun _ _ => 0
  residueTest := fun _ i => Fin.elim0 i
  residueTest_matches_char := fun _ i => Fin.elim0 i
  zariski_nagata_purity := fun _ _ _ => rfl
  BrY := PUnit
  brY_to_V' := 0
  brY_to_V'_injective := fun _ _ _ => rfl
  Codim1Y := PUnit
  isOpenPointY := fun _ => True
  boundaryPointY := fun i => Fin.elim0 i
  codim1Y_dichotomy := fun _ => Or.inl trivial
  inBrLocalY := fun _ _ => True
  inBrLocalY_of_open := fun _ _ _ => trivial
  H3Supp := fun _ => PUnit
  H3SuppH := fun _ => PUnit
  obstR := fun _ => 0
  obstRh := fun _ => 0
  excision := fun _ => 0
  excision_injective := fun _ _ _ _ => rfl
  excision_comm := fun _ _ => rfl
  obstR_zero_implies_local := fun i => Fin.elim0 i
  hu_wu_henselian_extend := fun _ _ _ => rfl
  brauer_purity_Y := fun _ _ => ⟨PUnit.unit, rfl⟩
  H1Q := PUnit
  H0Omega := PUnit
  H1Z1 := PUnit
  cartierLeft := 0
  cartierRight := 0
  cartier_exact := fun _ _ => ⟨PUnit.unit, rfl⟩
  kummerQSurj := 0
  kummerQSurj_surjective := fun _ => ⟨PUnit.unit, Subtype.ext rfl⟩

private abbrev trivialDualAbelian (d : ℕ) : DualAbelianData 2 where
  H1KA := PUnit
  H1KA_torsion := fun _ => isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1, Nat.one_pos, rfl⟩
  DivValK := PUnit
  H1KvSh := fun _ => PUnit
  locRes := fun _ => 0
  H2K := PUnit
  BrB := PUnit
  H0R2 := PUnit
  edgeMap := 0
  fStar := 0
  eStar := 0
  eStar_fStar := fun _ => rfl
  edge_fStar := fun _ => rfl
  H1PicB := PUnit
  qLeray := 0
  qLeray_surjective := fun _ => ⟨0, rfl⟩
  qLeray_ker := fun _ => ⟨fun _ => ⟨PUnit.unit, rfl⟩, fun _ => rfl⟩
  poincareMap := 0
  NS := PUnit
  NS_fg := inferInstance
  NS_inv := ⊥
  connectingMap := 0
  connectingMap_range := fun _ _ => ⟨0, rfl⟩
  BrKB := PUnit
  brB_to_KB := 0
  brB_to_KB_injective := fun _ _ _ => rfl
  fixedOpenB := trivialFixedOpen
  brModel_to_KB := 0
  brModel_to_KB_injective := fun _ _ _ => rfl
  Codim1B := PUnit
  dominatesU := fun _ => True
  inBrLocal := fun _ _ => True
  brauer_purity_B := fun _ _ => ⟨PUnit.unit, rfl⟩
  inBrLocal_of_dominates := fun _ _ _ => trivial
  vertical_divVal := fun _ h => absurd trivial h
  H1R := fun _ _ => PUnit
  resRK := fun _ _ => 0
  vertical_stalk_lifts := fun _ _ _ _ => ⟨PUnit.unit, rfl⟩
  inBrLocal_of_vertical_lift := fun _ _ _ _ _ _ => trivial
  trdegK := d
  dimB := 1
  wIsTrivialOnK := fun _ => True
  trdegResidueW := fun _ => 0
  trdegResidueV := fun _ => 0
  w_divisorial_eq := fun _ h => absurd trivial h
  abhyankar_ineq := fun _ h => absurd trivial h
  nontrivial_res_bound := fun _ h => absurd trivial h
  trdegK_pos_of_nontrivial := fun _ h => absurd trivial h
  tame_of_trivial_on_K := fun _ _ _ _ _ => rfl
  resValKB := fun _ h _ => absurd trivial h
  tame_of_divisorial_restriction := fun _ _ _ _ _ _ _ h _ _ => absurd trivial h

private abbrev trivialBSD0 : BSDMainData 2 where
  d := 0
  dual := trivialDualAbelian 0
  d_eq_trdegK := rfl
  mwRankA := 0
  ordPhiA := 0
  qCard := 2
  qCard_ge_two := fun _ => le_refl 2
  lang_vanishing := fun _ _ => rfl
  mwRank_zero_of_d_zero := fun _ => rfl
  weilDim := 0
  weilEigs := fun i => Fin.elim0 i
  weil_rh := fun _ i => Fin.elim0 i
  ord_zero_of_det_ne_zero := fun _ _ => rfl
  ClosedPointU := PUnit
  Qell := ℚ
  H1A := fun _ => PUnit
  H1B := fun _ => PUnit
  frobA := fun _ => 0
  frobB := fun _ => 0
  isogDeg := 1
  isogDeg_pos := fun _ => Nat.one_pos
  phiStar := fun _ => 0
  etaStar := fun _ => 0
  eta_comp_phi := fun _ _ _ => rfl
  phi_comp_eta := fun _ _ _ => rfl
  phi_equivariant := fun _ _ _ => rfl
  tateForDivisors := True
  openai_div_tate := trivial
  rkPic0B := 0
  ordPhiB := 0
  ekq_cor_4_12 := fun _ _ => rfl
  biduality_rank := rfl
  ord_eq_of_local_factors := fun _ _ => rfl
  Sha := ⊥
  Sha_le_Sdiv := fun _ _ => by change AddMonoidHom.pi (trivialDualAbelian 0).locRes _ = 0; ext
  ekq_thm_A_exp := fun _ _ => ⟨1, Nat.one_pos, fun _ _ => rfl⟩
  ekq_prop_3_32 := fun _ => ⟨1, Nat.one_pos, fun _ _ => rfl⟩

private abbrev trivialBSD1 : BSDMainData 2 where
  d := 1
  dual := trivialDualAbelian 1
  d_eq_trdegK := rfl
  mwRankA := 0
  ordPhiA := 0
  qCard := 2
  qCard_ge_two := fun h => absurd h (by omega)
  lang_vanishing := fun h _ => absurd h (by omega)
  mwRank_zero_of_d_zero := fun h => absurd h (by omega)
  weilDim := 0
  weilEigs := fun i => Fin.elim0 i
  weil_rh := fun h _ => absurd h (by omega)
  ord_zero_of_det_ne_zero := fun h _ => absurd h (by omega)
  ClosedPointU := PUnit
  Qell := ℚ
  H1A := fun _ => PUnit
  H1B := fun _ => PUnit
  frobA := fun _ => 0
  frobB := fun _ => 0
  isogDeg := 1
  isogDeg_pos := fun _ => Nat.one_pos
  phiStar := fun _ => 0
  etaStar := fun _ => 0
  eta_comp_phi := fun _ _ _ => rfl
  phi_comp_eta := fun _ _ _ => rfl
  phi_equivariant := fun _ _ _ => rfl
  tateForDivisors := True
  openai_div_tate := trivial
  rkPic0B := 0
  ordPhiB := 0
  ekq_cor_4_12 := fun _ _ => rfl
  biduality_rank := rfl
  ord_eq_of_local_factors := fun _ _ => rfl
  Sha := ⊥
  Sha_le_Sdiv := fun _ _ => by change AddMonoidHom.pi (trivialDualAbelian 1).locRes _ = 0; ext
  ekq_thm_A_exp := fun _ _ => ⟨1, Nat.one_pos, fun _ _ => rfl⟩
  ekq_prop_3_32 := fun _ => ⟨1, Nat.one_pos, fun _ _ => rfl⟩

private def trivialStricter : StricterFamilyData trivialBSD1.dual where
  Sigma := PUnit
  incl := fun _ => PUnit.unit
  H1Lw := fun _ => PUnit
  resLw := fun _ => 0
  isCompletion := fun _ => False
  resToSh := fun _ _ => 0
  resToSh_compat := fun _ _ _ => rfl
  completion_chart := fun _ h _ _ => False.elim h

theorem prove_nonvacuity_interface_models :
    Nonempty (ResidueTestData 2) ∧
    Nonempty (SharpnessModelData 2) ∧
    Nonempty SeparableKernelData ∧
    Nonempty (FixedOpenData 2) ∧
    Nonempty (DualAbelianData 2) ∧
    Nonempty CompletionChartData ∧
    (∃ D0 : BSDMainData 2, D0.d = 0) ∧
    (∃ D1 : BSDMainData 2, D1.d = 1 ∧ Nonempty (StricterFamilyData D1.dual)) :=
  ⟨⟨concreteResidueTest⟩, ⟨concreteSharpnessModel⟩, ⟨trivialSepKernel⟩, ⟨trivialFixedOpen⟩,
   ⟨trivialDualAbelian 1⟩, ⟨concreteCompletionChart⟩, ⟨trivialBSD0, rfl⟩,
   ⟨trivialBSD1, rfl, ⟨trivialStricter⟩⟩⟩

end BSDCharP
