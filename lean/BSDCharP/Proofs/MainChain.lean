-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDCharP.Defs.Core
public import BSDCharP.Defs.Geometry
import BSDCharP.Proofs.AlgebraEngines
import BSDCharP.Proofs.ArtinSchreier
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Ring

/-!
# Proof of the main theorem chain (Lemma 2.1, Example 2.2, Lemma 3.1, Theorem 1.2,
Proposition 4.1, Theorem 1.3, Theorem 1.1(i)–(iii))
-/

public section

namespace BSDCharP

open Polynomial

/-- Hypothesis bundle for `core_hensel_rescaling_and_transcendence`. -/
abbrev HenselEngineType : Prop :=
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
    Function.Injective φ)

/-- Hypothesis bundle for `core_norm_derivation_obstruction`. -/
abbrev DerivEngineType : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (h : Type) [Field h] [CharP h p],
    (∃ D : Derivation h (SepClosureRatFunc h) (SepClosureRatFunc h), D (ratFuncT h) = 1) ∧
    (ratFuncT h ∉ coeffPthPowerSubring h p) ∧
    (∀ u : SepClosureRatFunc h, 1 + ratFuncT h ≠ u ^ p) ∧
    (∀ e f : ℕ, e * f = p → (e = p ∧ f = 1) ∨ (e = 1 ∧ f = p))

private lemma val_pow_eq {L : Type*} [Field L] (v : DiscreteValuedField L) (a : L) (n : ℕ) :
    v.val (a ^ n) = n • v.val a := by
  induction n with
  | zero => simp [v.val_one]
  | succ k ih => rw [pow_succ, v.val_mul, ih, succ_nsmul]

private lemma val_pi_pow {L : Type*} [Field L] (v : DiscreteValuedField L) (a : L)
    (ha : v.val a = 1) (n : ℕ) : v.val (a ^ n) = (n : WithTop ℤ) := by
  rw [val_pow_eq, ha]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, ih]
    norm_cast

private lemma val_neg_eq {L : Type*} [Field L] (v : DiscreteValuedField L) (a : L) :
    v.val (-a) = v.val a := by
  have hneg1 : v.val (-1) = 0 := by
    have hsq : v.val ((-1 : L) * (-1 : L)) = 0 := by
      rw [neg_one_mul, neg_neg, v.val_one]
    rw [v.val_mul] at hsq
    rcases Option.eq_none_or_eq_some (v.val (-1)) with htop | ⟨z, hz⟩
    · change v.val (-1) = ⊤ at htop; rw [htop] at hsq; exact absurd hsq (by simp)
    · change v.val (-1) = (z : WithTop ℤ) at hz; rw [hz] at hsq ⊢
      have : z + z = 0 := by exact_mod_cast hsq
      have : z = 0 := by omega
      simp [this]
  rw [show -a = (-1 : L) * a by ring, v.val_mul, hneg1, zero_add]

private lemma val_add_eq_right_of_lt {L : Type*} [Field L] (v : DiscreteValuedField L)
    {a b : L} (hlt : v.val b < v.val a) : v.val (a + b) = v.val b := by
  apply le_antisymm
  · have h1 := v.val_add_ge (a + b) (-a)
    rw [show a + b + -a = b by ring, val_neg_eq] at h1
    by_contra hnot
    push Not at hnot
    have hmin : v.val b < min (v.val (a + b)) (v.val a) := lt_min hnot hlt
    exact not_lt_of_ge h1 hmin
  · exact le_trans (le_min (le_of_lt hlt) (le_refl _)) (v.val_add_ge a b)

/-- **Lemma 2.1**: Local wild-ramification detection. -/
theorem prove_lem_2_1_residue_unramified (hHensel : HenselEngineType) (hDeriv : DerivEngineType)
    (p : ℕ) [Fact p.Prime] (D : ResidueTestData p) :
    ¬ D.isRamifiedAtU := by
  -- Step 1: Nakayama identification R^h = E[t]_(t)^h, Hu-Wu exactness on henselian tame p-group,
  -- and filtered-colimit descent of the SINGLE derived split equality to Br(P)
  have hEt : D.Et_h = ⊤ := prove_nakayama_local D.Et_h D.Et_h_surj_mod_m
  let χ : D.H1E_p := D.resVh (D.resFFh D.alpha)
  have hdiff_zero : D.resVh (D.resFFh D.alpha - D.symUniformizerH χ) = 0 := by
    rw [map_sub, D.hu_wu_section hEt χ, sub_self]
  obtain ⟨β, hβ⟩ := D.hu_wu_exact hEt (D.resFFh D.alpha - D.symUniformizerH χ) hdiff_zero
  have hsplitH : D.resFFh D.alpha = D.inclEh β + D.symUniformizerH χ := by
    rw [hβ, sub_add_cancel]
  have hsplitP : D.resFP D.alpha = D.inclEP β + D.symUniformizerP χ :=
    D.descend_split_equality β χ hsplitH
  -- Step 2: Two Gauss-valuation substitutions at the same N0
  obtain ⟨N0, hN0pos, hLift⟩ :=
    hHensel.2.1 D.E D.L D.ιEL D.vL D.degG D.degH D.degG_ge_one D.gCoeffs D.hCoeffs
      D.g0_evalZero D.g1_evalZero_ne D.h0_evalZero_ne
  have hpi_ne : D.ιEL D.piE ≠ 0 := by
    intro h0
    have h1 := D.val_piE
    rw [h0, D.vL.val_zero] at h1
    exact absurd h1 (by simp)
  have hpiN_ne : (D.ιEL D.piE) ^ N0 ≠ 0 := pow_ne_zero N0 hpi_ne
  let piNUnit : D.Lˣ := Units.mk0 ((D.ιEL D.piE) ^ N0) hpiN_ne
  let τ1 : D.Lˣ := piNUnit * D.T_L
  let τ2 : D.Lˣ := piNUnit * (D.T_L * D.T_L)
  have hτ1_val : D.vL.val τ1.1 = (N0 : WithTop ℤ) := by
    change D.vL.val ((D.ιEL D.piE) ^ N0 * D.T_L.1) = (N0 : WithTop ℤ)
    rw [D.vL.val_mul, val_pi_pow D.vL.toDiscreteValuedField (D.ιEL D.piE) D.val_piE N0,
      D.val_T_L, add_zero]
  have hτ2_val : D.vL.val τ2.1 = (N0 : WithTop ℤ) := by
    change D.vL.val ((D.ιEL D.piE) ^ N0 * (D.T_L.1 * D.T_L.1)) = (N0 : WithTop ℤ)
    rw [D.vL.val_mul, D.vL.val_mul, val_pi_pow D.vL.toDiscreteValuedField (D.ιEL D.piE) D.val_piE N0,
      D.val_T_L, add_zero, add_zero]
  have h1leN0 : (1 : WithTop ℤ) ≤ (N0 : WithTop ℤ) := by
    exact_mod_cast (show (1 : ℤ) ≤ (N0 : ℤ) by omega)
  have htrans := hHensel.2.2.1 D.E D.L D.ιEL D.piE D.T_L.1 N0 D.piE_ne_zero D.T_L_transcendental
  have htrans1 : ∀ q : Polynomial D.E, q ≠ 0 → q.eval₂ D.ιEL τ1.1 ≠ 0 := htrans.1
  have htrans2 : ∀ q : Polynomial D.E, q ≠ 0 → q.eval₂ D.ιEL τ2.1 ≠ 0 := by
    intro q hq
    have hsq : τ2.1 = D.ιEL D.piE ^ N0 * D.T_L.1 ^ 2 := by
      change (D.ιEL D.piE) ^ N0 * (D.T_L.1 * D.T_L.1) = D.ιEL D.piE ^ N0 * D.T_L.1 ^ 2
      rw [sq]
    rw [hsq]
    exact htrans.2 q hq
  obtain ⟨hg1, hh1, y1, hgy1, hhy1⟩ := hLift τ1.1 (by rw [hτ1_val])
  obtain ⟨hg2, hh2, y2, hgy2, hhy2⟩ := hLift τ2.1 (by rw [hτ2_val])
  obtain ⟨φ1, hφ1E, hφ1t⟩ := D.chartMap τ1.1 y1 htrans1 hg1 hh1 hgy1 hhy1
  obtain ⟨φ2, hφ2E, hφ2t⟩ := D.chartMap τ2.1 y2 htrans2 hg2 hh2 hgy2 hhy2
  have hφ1_inj : Function.Injective φ1 :=
    hHensel.2.2.2.2 D.E D.A D.L D.ιEL φ1 D.tA hφ1E D.A_alg_over_Et (by rw [hφ1t]; exact htrans1)
  have hφ2_inj : Function.Injective φ2 :=
    hHensel.2.2.2.2 D.E D.A D.L D.ιEL φ2 D.tA hφ2E D.A_alg_over_Et (by rw [hφ2t]; exact htrans2)
  obtain ⟨trdegW1, htr1, hpb1⟩ :=
    D.pullback_valuation_and_split φ1 hφ1_inj τ1 hφ1E hφ1t (by rw [hτ1_val]; exact h1leN0)
  obtain ⟨trdegW2, htr2, hpb2⟩ :=
    D.pullback_valuation_and_split φ2 hφ2_inj τ2 hφ2E hφ2t (by rw [hτ2_val]; exact h1leN0)
  have hdiv1 : trdegW1 + 1 = D.trdegF := by
    have := D.u_divisorial; have := D.v_divisorial; omega
  have hdiv2 : trdegW2 + 1 = D.trdegF := by
    have := D.u_divisorial; have := D.v_divisorial; omega
  obtain ⟨w1, resPL1, embSh1, hcompat1, hbeta1, hsym1⟩ := hpb1 hdiv1
  obtain ⟨w2, resPL2, embSh2, hcompat2, hbeta2, hsym2⟩ := hpb2 hdiv2
  have heval1 : D.betaL' β + (D.symbol χ τ1).toAdd = 0 := by
    calc
      D.betaL' β + (D.symbol χ τ1).toAdd
          = resPL1 (D.inclEP β) + resPL1 (D.symUniformizerP χ) := by rw [hbeta1 β, hsym1 χ]
      _ = resPL1 (D.inclEP β + D.symUniformizerP χ) := (map_add resPL1 _ _).symm
      _ = resPL1 (D.resFP D.alpha) := by rw [← hsplitP]
      _ = embSh1 (D.resShF w1 D.alpha) := hcompat1
      _ = embSh1 0 := by rw [D.alpha_tame w1]
      _ = 0 := map_zero embSh1
  have heval2 : D.betaL' β + (D.symbol χ τ2).toAdd = 0 := by
    calc
      D.betaL' β + (D.symbol χ τ2).toAdd
          = resPL2 (D.inclEP β) + resPL2 (D.symUniformizerP χ) := by rw [hbeta2 β, hsym2 χ]
      _ = resPL2 (D.inclEP β + D.symUniformizerP χ) := (map_add resPL2 _ _).symm
      _ = resPL2 (D.resFP D.alpha) := by rw [← hsplitP]
      _ = embSh2 (D.resShF w2 D.alpha) := hcompat2
      _ = embSh2 0 := by rw [D.alpha_tame w2]
      _ = 0 := map_zero embSh2
  have hτ2_eq : τ2 = τ1 * D.T_L := by
    dsimp [τ1, τ2]
    rw [mul_assoc]
  have hsymT : (D.symbol χ D.T_L).toAdd = 0 := by
    have hmul : (D.symbol χ τ2).toAdd = (D.symbol χ τ1).toAdd + (D.symbol χ D.T_L).toAdd := by
      rw [hτ2_eq, map_mul, toAdd_mul]
    rw [hmul] at heval2
    have hsub : (D.betaL' β + ((D.symbol χ τ1).toAdd + (D.symbol χ D.T_L).toAdd)) -
        (D.betaL' β + (D.symbol χ τ1).toAdd) = 0 := by
      rw [heval2, heval1, sub_self]
    simpa [add_assoc] using hsub
  -- Step 3: Prove degree persistence d1 = p, trivial Galois action on kML',
  -- deduce T = z_bar^p ∈ coeffPthPowerSubring, contradict d/dT
  intro hram
  obtain ⟨e, f, e₁, f₁, d₁, hef, he_le, hf_le, hef₁_le, hd₁_le, hdegP⟩ :=
    D.ramified_norm_data hram hsymT
  have hd₁_eq : d₁ = p := by
    have hmul_le : e * f ≤ e₁ * f₁ := Nat.mul_le_mul he_le hf_le
    omega
  obtain ⟨w_z, kML', hFieldK, hCharK, ι_sep, hM, galAct, hpw, hgalSep, hnormRed, hCaseA, hCaseB⟩ :=
    hdegP hd₁_eq
  let _ := hFieldK
  let _ := hCharK
  have hp : p.Prime := Fact.out
  have hw0 : w_z = 0 := by
    have hpZ : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    exact (mul_eq_zero.mp hpw).resolve_left hpZ
  obtain ⟨z_bar, hz_bar⟩ := hnormRed hw0
  have hD := hDeriv p D.hField
  have hmem : ratFuncT D.hField ∈ coeffPthPowerSubring D.hField p := by
    rcases hD.2.2.2 e f hef with ⟨he, hf⟩ | ⟨he, hf⟩
    · -- Case (a): e = p, f = 1, ι_sep surjective ⇒ galAct acts trivially on all kML'
      have hsurj := hCaseA he hf
      obtain ⟨u, hu⟩ := hsurj z_bar
      have hgal_eq : ∀ j : Fin p, galAct j z_bar = z_bar := by
        intro j
        rw [← hu, hgalSep j u]
      have hz_pow : ι_sep (ratFuncT D.hField) = z_bar ^ p := by
        rw [hz_bar]
        calc
          (∏ j : Fin p, galAct j z_bar) = ∏ _ : Fin p, z_bar :=
            Finset.prod_congr rfl (fun j _ => hgal_eq j)
          _ = z_bar ^ p := by simp
      have heq : ι_sep (ratFuncT D.hField) = ι_sep (u ^ p) := by
        rw [hz_pow, ← hu, map_pow]
      have hT : ratFuncT D.hField = u ^ p := ι_sep.injective heq
      rw [hT]
      exact Subring.subset_closure (Or.inr ⟨u, rfl⟩)
    · -- Case (b): e = 1, f = p, hM^p ⊂ h, kML' = Subring.closure (hM ∪ range ι_sep)
      obtain ⟨hM_pow, hgen⟩ := hCaseB he hf
      -- First PROVE galAct j fixes every element of kML' (using (σ(a) - a)^p = σ(a^p) - a^p = 0 on hM!)
      have hgal_all : ∀ (j : Fin p) (x : kML'), galAct j x = x := by
        intro j
        let FixJ : Subring kML' :=
          { carrier := {x : kML' | galAct j x = x}
            mul_mem' := fun {a b} ha hb => by change galAct j (a * b) = a * b; rw [map_mul, ha, hb]
            one_mem' := map_one (galAct j)
            add_mem' := fun {a b} ha hb => by change galAct j (a + b) = a + b; rw [map_add, ha, hb]
            zero_mem' := map_zero (galAct j)
            neg_mem' := fun {a} ha => by change galAct j (-a) = -a; rw [map_neg, ha] }
        have hsubFix : (hM : Set kML') ∪ Set.range ι_sep ⊆ (FixJ : Set kML') := by
          rintro x (hxM | ⟨y, rfl⟩)
          · change galAct j x = x
            obtain ⟨c, hc⟩ := hM_pow x hxM
            have hpow0 : (galAct j x - x) ^ p = 0 := by
              have hadd : (galAct j x - x) ^ p + x ^ p = (galAct j x) ^ p := by
                rw [← add_pow_char, sub_add_cancel]
              have hsame : (galAct j x) ^ p = x ^ p := by
                rw [← map_pow, hc, hgalSep j]
              rw [hsame] at hadd
              exact add_right_cancel (hadd.trans (zero_add (x ^ p)).symm)
            exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow0)
          · exact hgalSep j y
        have htopFix : (⊤ : Subring kML') ≤ FixJ := by
          rw [← hgen]; exact Subring.closure_le.mpr hsubFix
        intro x
        exact htopFix trivial
      have hz_pow : ι_sep (ratFuncT D.hField) = z_bar ^ p := by
        rw [hz_bar]
        calc
          (∏ j : Fin p, galAct j z_bar) = ∏ _ : Fin p, z_bar :=
            Finset.prod_congr rfl (fun j _ => hgal_all j z_bar)
          _ = z_bar ^ p := by simp
      -- Next PROVE (kML')^p ⊂ (coeffPthPowerSubring hField p).map ι_sep via Frobenius subring
      let target : Subring kML' := (coeffPthPowerSubring D.hField p).map ι_sep
      let S : Subring kML' :=
        { carrier := {x : kML' | x ^ p ∈ target}
          mul_mem' := fun {a b} ha hb => by
            change (a * b) ^ p ∈ target; rw [mul_pow]; exact target.mul_mem ha hb
          one_mem' := by
            change (1 : kML') ^ p ∈ target; rw [one_pow]; exact target.one_mem
          add_mem' := fun {a b} ha hb => by
            change (a + b) ^ p ∈ target; rw [add_pow_char]; exact target.add_mem ha hb
          zero_mem' := by
            change (0 : kML') ^ p ∈ target; rw [zero_pow hp.ne_zero]; exact target.zero_mem
          neg_mem' := fun {a} ha => by
            change (-a) ^ p ∈ target
            have hneg : (-a) ^ p = -(a ^ p) := by
              have h0 : (a + (-a)) ^ p = 0 := by rw [add_neg_cancel, zero_pow hp.ne_zero]
              rw [add_pow_char] at h0
              exact eq_neg_of_add_eq_zero_right h0
            rw [hneg]; exact target.neg_mem ha }
      have hsub : (hM : Set kML') ∪ Set.range ι_sep ⊆ (S : Set kML') := by
        rintro x (hxM | ⟨y, rfl⟩)
        · change x ^ p ∈ target
          obtain ⟨c, hc⟩ := hM_pow x hxM
          rw [hc]
          exact ⟨algebraMap D.hField (SepClosureRatFunc D.hField) c,
            Subring.subset_closure (Or.inl ⟨c, rfl⟩), rfl⟩
        · change (ι_sep y) ^ p ∈ target
          rw [← map_pow]
          exact ⟨y ^ p, Subring.subset_closure (Or.inr ⟨y, rfl⟩), rfl⟩
      have htop : (⊤ : Subring kML') ≤ S := by
        rw [← hgen]; exact Subring.closure_le.mpr hsub
      have hzS : z_bar ^ p ∈ target := htop trivial
      rw [← hz_pow] at hzS
      obtain ⟨w, hw, hwi⟩ := hzS
      have hEq : w = ratFuncT D.hField := ι_sep.injective hwi
      rwa [← hEq]
  exact hD.2.1 hmem

/-- **Example 2.2**: Sharpness on `ℙ¹_k × ℙ¹_k`, proving Hensel lifting of `b ∈ O_{Fh}`,
Artin–Schreier norm identity, `v_{y=∞}(1 + x^p y) = -1`, `¬ p ∣ (-1)`, exact order `p`,
wild residue `-χ`, and Gauss obstruction. -/
theorem prove_ex_2_2_sharpness (hDeriv : DerivEngineType) (p : ℕ) [Fact p.Prime]
    (D : SharpnessModelData p) :
    (p • D.alpha = 0 ∧ D.alpha ≠ 0) ∧
    (∀ P : D.PrimeDivisor, D.isTameAt D.alpha P) ∧
    D.residueAtYInf ⟨D.alpha, D.alpha_mem_tameP⟩ = -D.chi ∧
    D.resChiX0 (D.residueAtYInf ⟨D.alpha, D.alpha_mem_tameP⟩) ≠ 0 ∧
    ¬ D.isTameAtGauss D.alpha := by
  have hp : p.Prime := Fact.out
  have hp_sub : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
  -- Construct b in the Henselian base O_{Fh} via Mathlib's HenselianLocalRing
  let _ : IsLocalRing D.vFh.valRing := D.vFh.isLocalRing
  let _ : HenselianLocalRing D.vFh.valRing := D.vFh.henselian
  have hxy_val : D.vFh.val (D.x * D.y) = 1 := by
    rw [D.vFh.val_mul, D.val_x, D.val_y, add_zero]
  let xyO : D.vFh.valRing := ⟨D.x * D.y, by
    change (0 : WithTop ℤ) ≤ D.vFh.val (D.x * D.y)
    rw [hxy_val]
    exact_mod_cast (show (0 : ℤ) ≤ 1 by omega)⟩
  let Ppoly : Polynomial D.vFh.valRing := X ^ p - X ^ (p - 1) - C xyO
  have hP_monic : Ppoly.Monic := by
    have hlt1 : (X ^ (p - 1) : Polynomial D.vFh.valRing).degree <
        (X ^ p : Polynomial D.vFh.valRing).degree := by
      rw [degree_X_pow, degree_X_pow]
      exact_mod_cast Nat.sub_lt hp.pos Nat.one_pos
    have h1 : (X ^ p - X ^ (p - 1) : Polynomial D.vFh.valRing).Monic :=
      (monic_X_pow p).sub_of_left hlt1
    have hdeg1 : (X ^ p - X ^ (p - 1) : Polynomial D.vFh.valRing).degree = p := by
      rw [degree_sub_eq_left_of_degree_lt hlt1, degree_X_pow]
    have hlt2 : (C xyO : Polynomial D.vFh.valRing).degree <
        (X ^ p - X ^ (p - 1) : Polynomial D.vFh.valRing).degree := by
      rw [hdeg1]
      exact lt_of_le_of_lt degree_C_le (by exact_mod_cast hp.pos)
    exact h1.sub_of_left hlt2
  have hP_eval1 : Ppoly.eval 1 ∈ IsLocalRing.maximalIdeal D.vFh.valRing := by
    rw [D.vFh.mem_maximalIdeal_iff]
    have hev : (Ppoly.eval 1).1 = -(D.x * D.y) := by
      simp [Ppoly, xyO]
    rw [hev, val_neg_eq D.vFh.toDiscreteValuedField, hxy_val]
  have hP_deriv1 : IsUnit (Ppoly.derivative.eval 1) := by
    have hpoly : Ppoly.derivative.eval 1 = (1 : D.vFh.valRing) := by
      apply Subtype.ext
      have h1 : (Ppoly.map D.vFh.valRing.subtype) =
          (X ^ p - X ^ (p - 1) - C (D.x * D.y) : Polynomial D.Fh) := by
        simp [Ppoly, xyO]
      have h2 : (Ppoly.derivative.eval 1).1 =
          (X ^ p - X ^ (p - 1) - C (D.x * D.y) : Polynomial D.Fh).derivative.eval 1 := by
        rw [← h1, Polynomial.derivative_map, Polynomial.eval_map]
        simp
      rw [h2, derivative_sub, derivative_sub, derivative_X_pow, derivative_X_pow, derivative_C,
        eval_sub, eval_sub, eval_mul, eval_mul, eval_C, eval_C, eval_pow, eval_pow, eval_X,
        one_pow, one_pow, mul_one, mul_one, eval_zero, sub_zero, CharP.cast_eq_zero D.Fh p, zero_sub]
      have hpm1 : ((1 : ℕ) : D.Fh) + ((p - 1 : ℕ) : D.Fh) = 0 := by
        rw [← Nat.cast_add, add_comm, hp_sub, CharP.cast_eq_zero D.Fh p]
      rw [Nat.cast_one] at hpm1
      exact neg_eq_iff_add_eq_zero.mpr (by rw [add_comm]; exact hpm1)
    rw [hpoly]
    exact isUnit_one
  obtain ⟨bO, hb_root, _⟩ := D.vFh.henselian.is_henselian Ppoly hP_monic 1 hP_eval1 hP_deriv1
  have hb_eq_Fh : bO.1 ^ (p - 1) * (bO.1 - 1) = D.x * D.y := by
    have hval0 : (Ppoly.eval bO).1 = 0 := congr_arg Subtype.val hb_root
    have hsub : bO.1 ^ p - bO.1 ^ (p - 1) - D.x * D.y = 0 := by
      simpa [Ppoly, eval_sub, eval_pow, eval_X, eval_C, xyO] using hval0
    have hbp : bO.1 ^ p = bO.1 ^ (p - 1) * bO.1 := by
      rw [← pow_succ, hp_sub]
    have : bO.1 ^ (p - 1) * (bO.1 - 1) = bO.1 ^ p - bO.1 ^ (p - 1) := by rw [hbp]; ring
    rw [this]
    exact sub_eq_zero.mp hsub
  have hx_ne : D.x ≠ 0 := by
    intro h0
    have h1 := D.val_x
    rw [h0, D.vFh.val_zero] at h1
    exact absurd h1 (by simp)
  have hιx_ne : D.ιFhL D.x ≠ 0 := (map_ne_zero D.ιFhL).mpr hx_ne
  have hAS := prove_core_artin_schreier_norm_identity p D.L (D.ιFhL D.x) (D.ιFhL bO.1)
    (D.ιFhL D.y) D.z hιx_ne D.artin_schreier_eq
  have hb_eq_L : (D.ιFhL bO.1) ^ (p - 1) * (D.ιFhL bO.1 - 1) = D.ιFhL D.x * D.ιFhL D.y := by
    rw [← map_pow, ← map_one D.ιFhL, ← map_sub, ← map_mul, ← map_mul, hb_eq_Fh]
  -- Derive v_{y=∞}(1 + x^p y) = -1, hence ∂_{y=∞} α = -χ
  have hval_xy : D.vYInf.val (D.xF ^ p * D.yF) = ((-1 : ℤ) : WithTop ℤ) := by
    rw [D.vYInf.val_mul, val_pow_eq D.vYInf D.xF p, D.valYInf_x, nsmul_zero, D.valYInf_y, zero_add]
  have hval_1xy : D.vYInf.val (1 + D.xF ^ p * D.yF) = ((-1 : ℤ) : WithTop ℤ) := by
    rw [val_add_eq_right_of_lt D.vYInf (by
      rw [hval_xy, D.vYInf.val_one]
      exact_mod_cast (show (-1 : ℤ) < 0 by omega)), hval_xy]
  have hres_eq : D.residueAtYInf ⟨D.alpha, D.alpha_mem_tameP⟩ = -D.chi := by
    have h := D.residue_of_valYInf (-1) hval_1xy
    simpa using h
  -- Derive e0_x0 = d0_x0 = p > 1 from p * vz_x0 = -e0_x0, hence χ and -χ are wildly ramified at x = 0
  have hd0_eq : D.d0_x0 = p := by
    obtain ⟨he0_1, he0_d0, hd0_p⟩ := D.e0_x0_bounds
    have hdvdZ : (p : ℤ) ∣ (D.e0_x0 : ℤ) := ⟨-D.vz_x0, by linarith [D.pole_val_x0]⟩
    have hdvdN : p ∣ D.e0_x0 := Int.ofNat_dvd.mp hdvdZ
    have hle : p ≤ D.e0_x0 := Nat.le_of_dvd (by omega) hdvdN
    omega
  have hwild : D.resChiX0 (D.residueAtYInf ⟨D.alpha, D.alpha_mem_tameP⟩) ≠ 0 := by
    rw [hres_eq, map_neg, neg_ne_zero]
    exact D.chi_ramified_of_deg_gt_one (by rw [hd0_eq]; exact hp.one_lt)
  -- Derive ¬ isTameAtGauss alpha: prove e₁ = d₁ = p from p * vz = -e₁, reduce norm product to u^p, contradict d/dT
  have hnot_gauss : ¬ D.isTameAtGauss D.alpha := by
    intro hgauss
    obtain ⟨e₁, d₁, vz, he1_1, he1_d1, hd1_p, hpoleG, hnormG⟩ := D.gauss_tame_norm_data hgauss
    have he1_eq : e₁ = p := by
      have hdvdZ : (p : ℤ) ∣ (e₁ : ℤ) := ⟨-vz, by linarith⟩
      have hdvdN : p ∣ e₁ := Int.ofNat_dvd.mp hdvdZ
      have hle : p ≤ e₁ := Nat.le_of_dvd (by omega) hdvdN
      omega
    have hd1_eq : d₁ = p := by omega
    obtain ⟨wz, kG, hFieldG, hCharG, ι_sep, galAct, hpwz, hsurj, hgalSep, hred⟩ :=
      hnormG he1_eq hd1_eq
    let _ := hFieldG
    let _ := hCharG
    have hwz0 : wz = 0 := by
      have hpZ : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
      exact (mul_eq_zero.mp hpwz).resolve_left hpZ
    obtain ⟨z_bar, hz_bar⟩ := hred hwz0
    obtain ⟨u, hu⟩ := hsurj z_bar
    have hgal_eq : ∀ j : Fin p, galAct j z_bar = z_bar := fun j => by
      rw [← hu, hgalSep j u]
    have hz_pow : ι_sep (1 + ratFuncT D.kField) = ι_sep (u ^ p) := by
      rw [hz_bar]
      calc
        (∏ j : Fin p, galAct j z_bar) = ∏ _ : Fin p, z_bar :=
          Finset.prod_congr rfl (fun j _ => hgal_eq j)
        _ = z_bar ^ p := by simp
        _ = (ι_sep u) ^ p := by rw [hu]
        _ = ι_sep (u ^ p) := (map_pow ι_sep u p).symm
    exact (hDeriv p D.kField).2.2.1 u (ι_sep.injective hz_pow)
  have halpha_ne : D.alpha ≠ 0 := by
    intro h0
    rw [h0] at hnot_gauss
    exact hnot_gauss D.zero_tame_at_gauss
  refine ⟨⟨D.alpha_p_tors, halpha_ne⟩, ?_, hres_eq, hwild, hnot_gauss⟩
  intro P
  by_cases hP : P = D.divX0
  · subst hP
    exact D.tame_at_x0_of_base_norm ⟨bO.1, hAS.2.1 hb_eq_L⟩
  · exact D.tame_away_from_x0 P hP

/-- **Lemma 3.1**: Finite separable Brauer kernel `ker(Br(V) → Br(E))` is finite. -/
theorem prove_lem_3_1_separable_kernel (D : SeparableKernelData) :
    Finite D.resVE.ker := by
  have : Module.Finite ℤ D.H2Units := D.H2_fg
  have : Module.Finite ℤ D.H1Pic := D.H1_fg
  have : Finite D.H2Units :=
    prove_finite_of_fg_of_nsmul_eq_zero D.galoisOrder D.galoisOrder_pos D.H2_annihilated
  have : Finite D.H1Pic :=
    prove_finite_of_fg_of_nsmul_eq_zero D.galoisOrder D.galoisOrder_pos D.H1_annihilated
  have : Finite D.S1 := Subtype.finite
  have : Finite D.S2 := Subtype.finite
  have : Finite D.Q1 := Finite.of_surjective D.q1Surj D.q1Surj_surjective
  have : Finite D.Q2 := Finite.of_surjective D.q2Surj D.q2Surj_surjective
  have : Finite D.edgeMap.ker := Finite.of_injective D.kerEdgeEmbed D.kerEdgeEmbed_injective
  have : Finite D.resV0W.ker :=
    prove_finite_of_exact D.edgeMap.ker.subtype D.edgeMap (fun b hb => ⟨⟨b, hb⟩, rfl⟩)
  let emb : D.resVE.ker → D.resV0W.ker := fun ⟨x, hx⟩ =>
    ⟨D.resVV0 x, by
      change D.resV0W (D.resVV0 x) = 0
      apply D.resWL_injective
      rw [map_zero, ← D.res_comm, hx, map_zero]⟩
  have hemb : Function.Injective emb := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    apply Subtype.ext
    exact D.resVV0_injective (congr_arg Subtype.val hab)
  exact Finite.of_injective emb hemb

/-- **Theorem 1.2**: `T(V)[m]` is finite for every smooth integral `V/k` and every `m ≥ 1`. -/
theorem prove_thm_1_2_fixed_open_brauer_finite (hHensel : HenselEngineType)
    (hDeriv : DerivEngineType) (p : ℕ) [Fact p.Prime] (D : FixedOpenData p)
    (m : ℕ) (hm : 0 < m) :
    Finite (nTorsion (G := D.TV) m) := by
  refine prove_nTorsion_finite_of_prime (G := D.TV) ?_ m hm
  intro ℓ hℓ
  by_cases hℓp : ℓ = p
  · rcases hℓp.symm with rfl
    have hFinEtale : ∀ i : Fin D.numBoundary, Finite (D.H1Etale i) := fun i =>
      prove_finite_of_exact (D.asLeft i) (D.asRight i) (D.as_exact i)
    have : Finite (∀ i : Fin D.numBoundary, D.H1Etale i) := Pi.finite
    let resEtale : nTorsion (G := D.TV') p →+ (∀ i : Fin D.numBoundary, D.H1Etale i) :=
      { toFun := fun α i =>
          ⟨D.boundaryResidue i α,
            D.zariski_nagata_purity i (D.boundaryResidue i α) (fun u => by
              by_contra hne
              have hram : (D.residueTest α i u).isRamifiedAtU :=
                (D.residueTest_matches_char α i u).mpr hne
              exact prove_lem_2_1_residue_unramified hHensel hDeriv p (D.residueTest α i u) hram)⟩
        map_zero' := by ext i; exact map_zero (D.boundaryResidue i)
        map_add' := fun a b => by ext i; exact map_add (D.boundaryResidue i) a b }
    have : Finite D.H1Q :=
      prove_finite_of_exact D.cartierLeft D.cartierRight D.cartier_exact
    have : Finite (nTorsion (G := D.BrY) p) :=
      Finite.of_surjective D.kummerQSurj D.kummerQSurj_surjective
    -- Derive kernel injection resEtale.ker ↪ Br(Y)[p] via Milne excision + Hu-Wu + Česnavičius purity
    have hpurityKer : ∀ α : resEtale.ker,
        ∃ β : nTorsion (G := D.BrY) p, D.brY_to_V' β.1 = α.1.1.1 := by
      intro α
      have hloc : ∀ x : D.Codim1Y, D.inBrLocalY α.1.1.1 x := by
        intro x
        rcases D.codim1Y_dichotomy x with hopen | ⟨i, rfl⟩
        · exact D.inBrLocalY_of_open α.1.1.1 x hopen
        · have hres0 : D.boundaryResidue i α.1 = 0 := by
            have hi := congr_fun α.2 i
            exact congr_arg Subtype.val hi
          have hobRh : D.obstRh i α.1.1.1 = 0 := D.hu_wu_henselian_extend i α.1 hres0
          have hobR : D.obstR i α.1.1.1 = 0 := by
            apply D.excision_injective i
            rw [D.excision_comm, hobRh, map_zero]
          exact D.obstR_zero_implies_local i α.1.1.1 hobR
      obtain ⟨β, hβ⟩ := D.brauer_purity_Y α.1.1.1 hloc
      refine ⟨⟨β, ?_⟩, hβ⟩
      rw [mem_nTorsion_iff]
      apply D.brY_to_V'_injective
      rw [map_nsmul, map_zero, hβ]
      have hαp : p • α.1.1 = 0 := α.1.2
      exact congr_arg Subtype.val hαp
    choose kerLift hkerLift using hpurityKer
    have hkerLift_inj : Function.Injective kerLift := by
      intro a b hab
      have hval : a.1.1.1 = b.1.1.1 := by
        rw [← hkerLift a, ← hkerLift b, hab]
      apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
      exact hval
    have : Finite resEtale.ker := Finite.of_injective kerLift hkerLift_inj
    have hFinTV' : Finite (nTorsion (G := D.TV') p) :=
      prove_finite_of_exact resEtale.ker.subtype resEtale (fun b hb => ⟨⟨b, hb⟩, rfl⟩)
    -- Prove pullback sends T(V) into T(V') via valuation restriction + embSh
    have hpbT : ∀ α ∈ D.TV, D.pullback α ∈ D.TV' := by
      intro α hα
      change AddMonoidHom.pi D.locResE (D.pullback α) = 0
      ext w
      change D.locResE w (D.pullback α) = 0
      rw [D.pullback_loc_comm w α]
      have h0 : D.locResF (D.resVal w) α = 0 := congr_fun hα (D.resVal w)
      rw [h0, map_zero]
    let pbMap : nTorsion (G := D.TV) p →+ nTorsion (G := D.TV') p :=
      { toFun := fun ⟨⟨α, hαT⟩, hαp⟩ =>
          ⟨⟨D.pullback α, hpbT α hαT⟩, by
            rw [mem_nTorsion_iff] at hαp ⊢
            apply Subtype.ext
            have h0 : p • α = 0 := congr_arg Subtype.val hαp
            change p • D.pullback α = 0
            rw [← map_nsmul, h0, map_zero]⟩
        map_zero' := by ext; simp
        map_add' := fun a b => by ext; simp }
    have : Finite D.sepKernel.resVE.ker := prove_lem_3_1_separable_kernel D.sepKernel
    let pbKerEmb : pbMap.ker → D.sepKernel.resVE.ker := fun ⟨⟨⟨α, _⟩, _⟩, hker⟩ =>
      ⟨D.sepKernelEmbed α, D.sepKernel_ker_le α (congr_arg (fun z => z.1.1) hker)⟩
    have hpbKerEmb_inj : Function.Injective pbKerEmb := by
      rintro ⟨⟨⟨a, _⟩, _⟩, _⟩ ⟨⟨⟨b, _⟩, _⟩, _⟩ hab
      have hval : a = b := D.sepKernelEmbed_injective (congr_arg Subtype.val hab)
      subst hval
      rfl
    have : Finite pbMap.ker := Finite.of_injective pbKerEmb hpbKerEmb_inj
    exact prove_finite_of_exact pbMap.ker.subtype pbMap (fun b hb => ⟨⟨b, hb⟩, rfl⟩)
  · -- Case ℓ ≠ p: Hochschild–Serre exact sequence + Kummer surjection
    have : Finite (D.H2Et ℓ hℓ hℓp) :=
      prove_finite_of_exact (D.hsLeft ℓ hℓ hℓp) (D.hsRight ℓ hℓ hℓp) (D.hs_exact ℓ hℓ hℓp)
    have : Finite (nTorsion (G := D.BrV) ℓ) :=
      Finite.of_surjective (D.kummerSurj ℓ hℓ hℓp) (D.kummerSurj_surjective ℓ hℓ hℓp)
    let emb : nTorsion (G := D.TV) ℓ → nTorsion (G := D.BrV) ℓ := fun ⟨⟨α, _⟩, hα⟩ =>
      ⟨α, congr_arg Subtype.val hα⟩
    have hemb : Function.Injective emb := by
      rintro ⟨⟨a, _⟩, _⟩ ⟨⟨b, _⟩, _⟩ hab
      have hval : a = b := congr_arg Subtype.val hab
      subst hval
      rfl
    exact Finite.of_injective emb hemb

/-- **Proposition 4.1**: Construct the normalized algebraic Brauer lift from Leray + split
section, prove `S_div(A/K) → T(ℬ)` has finite kernel, and deduce bounded-torsion finiteness. -/
theorem prove_prop_4_1_dual_hom (hHensel : HenselEngineType) (hDeriv : DerivEngineType)
    (p : ℕ) [Fact p.Prime] (D : DualAbelianData p) :
    (∃ φ : D.Sdiv →+ D.fixedOpenB.TV, Finite φ.ker) ∧
    (∀ m : ℕ, 0 < m → Finite (nTorsion (G := D.Sdiv) m)) := by
  have hsplit := prove_split_section_normalization D.fStar D.eStar D.eStar_fStar
  have hnormExist : ∀ x : D.H1PicB,
      ∃ b : D.edgeMap.ker, D.qLeray b = x ∧ D.eStar b.1 = 0 := by
    intro x
    obtain ⟨b0, hb0⟩ := D.qLeray_surjective x
    let bNorm : D.edgeMap.ker :=
      ⟨b0.1 - D.fStar (D.eStar b0.1), by
        change D.edgeMap (b0.1 - D.fStar (D.eStar b0.1)) = 0
        rw [map_sub, b0.2, D.edge_fStar, sub_self]⟩
    refine ⟨bNorm, ?_, (hsplit.1 b0.1).2⟩
    have hdiff : b0 - bNorm = ⟨D.fStar (D.eStar b0.1), D.edge_fStar (D.eStar b0.1)⟩ := by
      ext; simp [bNorm]
    have hq0 : D.qLeray (b0 - bNorm) = 0 := by
      rw [D.qLeray_ker]
      exact ⟨D.eStar b0.1, by rw [hdiff]⟩
    rw [map_sub, sub_eq_zero] at hq0
    rw [← hq0, hb0]
  have hnormUniq : ∀ b1 b2 : D.edgeMap.ker,
      D.qLeray b1 = D.qLeray b2 → D.eStar b1.1 = 0 → D.eStar b2.1 = 0 → b1 = b2 := by
    intro b1 b2 hq he1 he2
    have hqsub : D.qLeray (b1 - b2) = 0 := by rw [map_sub, hq, sub_self]
    obtain ⟨s, hs⟩ := (D.qLeray_ker (b1 - b2)).mp hqsub
    have hkerE : (b1 - b2).1 ∈ D.eStar.ker := by
      change D.eStar (b1.1 - b2.1) = 0
      rw [map_sub, he1, he2, sub_self]
    have h0 : (b1 - b2).1 = 0 := hsplit.2 (b1 - b2).1 ⟨s, hs⟩ hkerE
    exact sub_eq_zero.mp (Subtype.ext h0)
  choose lerayLiftFun hlerayQ hlerayE using hnormExist
  let lerayLift : D.H1PicB →+ D.edgeMap.ker :=
    { toFun := lerayLiftFun
      map_zero' := hnormUniq _ 0 (by rw [hlerayQ, map_zero]) (hlerayE 0) (map_zero D.eStar)
      map_add' := fun x y =>
        hnormUniq _ (lerayLiftFun x + lerayLiftFun y)
          (by rw [hlerayQ, map_add, hlerayQ, hlerayQ])
          (hlerayE (x + y))
          (by change D.eStar ((lerayLiftFun x).1 + (lerayLiftFun y).1) = 0
              rw [map_add, hlerayE x, hlerayE y, add_zero]) }
  have hleray_inj : Function.Injective lerayLift := by
    intro x y hxy
    rw [← hlerayQ x, ← hlerayQ y]
    exact congr_arg D.qLeray hxy
  have hexist : ∀ ξ : D.Sdiv,
      ∃ αB : D.fixedOpenB.TV,
        D.brModel_to_KB αB.1 = D.brB_to_KB (lerayLift (D.poincareMap ξ.1)).1 := by
    intro ξ
    have hlocal : ∀ x : D.Codim1B, D.inBrLocal (D.brB_to_KB (lerayLift (D.poincareMap ξ.1)).1) x := by
      intro x
      by_cases hdom : D.dominatesU x
      · exact D.inBrLocal_of_dominates (lerayLift (D.poincareMap ξ.1)).1 x hdom
      · have hvan : D.locRes (D.vertical_divVal x hdom) ξ.1 = 0 :=
          congr_fun ξ.2 (D.vertical_divVal x hdom)
        obtain ⟨ξR, hξR⟩ := D.vertical_stalk_lifts x hdom ξ.1 hvan
        exact D.inBrLocal_of_vertical_lift x hdom ξR (lerayLift (D.poincareMap ξ.1))
          (by rw [hξR]; exact hlerayQ (D.poincareMap ξ.1)) (hlerayE (D.poincareMap ξ.1))
    obtain ⟨αB, hαB⟩ := D.brauer_purity_B _ hlocal
    have hTV : αB ∈ D.fixedOpenB.TV := by
      change AddMonoidHom.pi D.fixedOpenB.locResF αB = 0
      ext w
      change D.fixedOpenB.locResF w αB = 0
      by_cases htriv : D.wIsTrivialOnK w
      · exact D.tame_of_trivial_on_K (lerayLift (D.poincareMap ξ.1)).1 αB hαB w htriv
      · have hsq : D.trdegResidueV w + 1 = D.trdegK :=
          prove_abhyankar_squeeze D.trdegK (D.trdegResidueW w) (D.trdegResidueV w) D.dimB
            (D.trdegK_pos_of_nontrivial w htriv) (D.w_divisorial_eq w htriv)
            (D.abhyankar_ineq w htriv) (D.nontrivial_res_bound w htriv)
        exact D.tame_of_divisorial_restriction ξ.1 (lerayLift (D.poincareMap ξ.1)) αB
          (hlerayQ (D.poincareMap ξ.1)) (hlerayE (D.poincareMap ξ.1)) hαB w htriv hsq
          (congr_fun ξ.2 (D.resValKB w htriv hsq))
    exact ⟨⟨αB, hTV⟩, hαB⟩
  choose φFun hφFun using hexist
  let φ : D.Sdiv →+ D.fixedOpenB.TV :=
    { toFun := φFun
      map_zero' := by
        apply Subtype.ext
        apply D.brModel_to_KB_injective
        rw [hφFun 0]
        change D.brB_to_KB (lerayLift (D.poincareMap 0)).1 = D.brModel_to_KB 0
        simp
      map_add' := fun a b => by
        apply Subtype.ext
        apply D.brModel_to_KB_injective
        rw [hφFun (a + b)]
        change D.brB_to_KB (lerayLift (D.poincareMap (a.1 + b.1))).1 =
          D.brModel_to_KB ((φFun a).1 + (φFun b).1)
        rw [map_add D.brModel_to_KB, hφFun a, hφFun b, map_add D.poincareMap, map_add lerayLift,
          AddSubgroup.coe_add, map_add D.brB_to_KB] }
  have hNSfg : Module.Finite ℤ D.NS := D.NS_fg
  have hRangeFin : Finite D.connectingMap.range :=
    prove_finite_range_of_fg_torsion D.NS_inv D.connectingMap D.H1KA_torsion
  have hKerFin : Finite φ.ker := by
    let emb : φ.ker → D.connectingMap.range := fun ⟨ξ, hξ⟩ =>
      ⟨ξ.1, by
        have hpoinc : D.poincareMap ξ.1 = 0 := by
          apply hleray_inj
          apply Subtype.ext
          apply D.brB_to_KB_injective
          have h0 : (φFun ξ).1 = 0 := congr_arg Subtype.val hξ
          rw [← hφFun ξ, h0, map_zero]
          change (0 : D.BrKB) = D.brB_to_KB (lerayLift 0).1
          simp
        exact D.connectingMap_range ξ.1 hpoinc⟩
    have hemb : Function.Injective emb := by
      rintro ⟨⟨a, _⟩, _⟩ ⟨⟨b, _⟩, _⟩ hab
      have hval : a = b := congr_arg Subtype.val hab
      subst hval
      rfl
    exact Finite.of_injective emb hemb
  refine ⟨⟨φ, hKerFin⟩, fun m hm => ?_⟩
  have : Finite φ.ker := hKerFin
  have : Finite (nTorsion (G := D.fixedOpenB.TV) m) :=
    prove_thm_1_2_fixed_open_brauer_finite hHensel hDeriv p D.fixedOpenB m hm
  let φm : nTorsion (G := D.Sdiv) m →+ nTorsion (G := D.fixedOpenB.TV) m :=
    { toFun := fun ⟨ξ, hξ⟩ =>
        ⟨φ ξ, by
          rw [mem_nTorsion_iff] at hξ ⊢
          rw [← map_nsmul, hξ, map_zero]⟩
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp }
  let kerEmb : φm.ker → φ.ker := fun ⟨⟨ξ, _⟩, hker⟩ =>
    ⟨ξ, congr_arg Subtype.val hker⟩
  have hkerEmb : Function.Injective kerEmb := by
    rintro ⟨⟨a, _⟩, _⟩ ⟨⟨b, _⟩, _⟩ hab
    have hval : a = b := congr_arg Subtype.val hab
    subst hval
    rfl
  have : Finite φm.ker := Finite.of_injective kerEmb hkerEmb
  exact prove_finite_of_exact φm.ker.subtype φm (fun b hb => ⟨⟨b, hb⟩, rfl⟩)

/-- **Theorem 1.3**: Unconditional bounded-torsion finiteness `S_div(A/K)[m]`. -/
theorem prove_thm_1_3_dual_torsion_finite (hHensel : HenselEngineType) (hDeriv : DerivEngineType)
    (p : ℕ) [Fact p.Prime] (D : DualAbelianData p) (m : ℕ) (hm : 0 < m) :
    Finite (nTorsion (G := D.Sdiv) m) :=
  (prove_prop_4_1_dual_hom hHensel hDeriv p D).2 m hm

/-- **Theorem 1.1(iii)**: Birch–Swinnerton-Dyer rank conjecture `rk A(K) = ord_{s=d} Φ_1(A/K, s)`. -/
theorem prove_thm_1_1_iii_bsd_rank (p : ℕ) [Fact p.Prime] (D : BSDMainData p) :
    D.mwRankA = D.ordPhiA := by
  by_cases hd0 : D.d = 0
  · have hmw : D.mwRankA = 0 := D.mwRank_zero_of_d_zero hd0
    have hdet : (∏ i : Fin D.weilDim, (1 - D.weilEigs i)) ≠ 0 :=
      prove_weil_det_ne_zero D.weilDim D.qCard D.weilEigs
        (D.qCard_ge_two hd0) (D.weil_rh hd0)
    have hord : D.ordPhiA = 0 := D.ord_zero_of_det_ne_zero hd0 hdet
    rw [hmw, hord]
  · have hd1 : 1 ≤ D.d := Nat.pos_of_ne_zero hd0
    have hloc : ∀ y (t : D.Qell),
        (LinearMap.id - t • D.frobB y).det = (LinearMap.id - t • D.frobA y).det :=
      fun y t =>
        prove_isogeny_det_eq (D.frobB y) (D.frobA y) (D.phiStar y) (D.etaStar y)
          D.isogDeg (D.isogDeg_pos hd1) (D.eta_comp_phi hd1 y)
          (D.phi_comp_eta hd1 y) (D.phi_equivariant hd1 y) t
    rw [D.biduality_rank, D.ekq_cor_4_12 hd1 D.openai_div_tate, D.ord_eq_of_local_factors hd1 hloc]

/-- **Theorem 1.1(i)**: Unconditional finiteness of `S_div(A/K)`. -/
theorem prove_thm_1_1_i_sha_div_finite (hHensel : HenselEngineType) (hDeriv : DerivEngineType)
    (p : ℕ) [Fact p.Prime] (D : BSDMainData p) :
    Finite D.dual.Sdiv := by
  by_cases hd0 : D.d = 0
  · have : Subsingleton D.dual.Sdiv := by
      constructor
      rintro ⟨a, _⟩ ⟨b, _⟩
      exact Subtype.ext ((D.lang_vanishing hd0 a).trans (D.lang_vanishing hd0 b).symm)
    exact Finite.of_subsingleton
  · have hd1 : 1 ≤ D.d := Nat.pos_of_ne_zero hd0
    have hbsd : D.mwRankA = D.ordPhiA := prove_thm_1_1_iii_bsd_rank p D
    obtain ⟨e1, he1, hSha⟩ := D.ekq_thm_A_exp hd1 hbsd
    obtain ⟨e2, he2, hQ⟩ := D.ekq_prop_3_32 hd1
    let ShaInSdiv : AddSubgroup D.dual.Sdiv :=
      { carrier := {x : D.dual.Sdiv | x.1 ∈ D.Sha}
        zero_mem' := D.Sha.zero_mem
        add_mem' := fun ha hb => D.Sha.add_mem ha hb
        neg_mem' := fun ha => D.Sha.neg_mem ha }
    obtain ⟨hMpos, hMkill⟩ :=
      prove_exponent_product ShaInSdiv e1 e2 he1 he2
        (fun x hx => Subtype.ext (hSha x.1 hx))
        (fun x => hQ x.1 x.2)
    have : Finite (nTorsion (G := D.dual.Sdiv) (e1 * e2)) :=
      prove_thm_1_3_dual_torsion_finite hHensel hDeriv p D.dual (e1 * e2) hMpos
    let emb : D.dual.Sdiv → nTorsion (G := D.dual.Sdiv) (e1 * e2) :=
      fun x => ⟨x, hMkill x⟩
    have hemb : Function.Injective emb := fun a b hab => congr_arg Subtype.val hab
    exact Finite.of_injective emb hemb

/-- **Theorem 1.1(ii)**: Finiteness under every stricter local triviality condition (per-place
completion vs intermediate subfield fixed before `ξ`, using Hensel approximation for completions). -/
theorem prove_thm_1_1_ii_stricter_sha_finite (hHensel : HenselEngineType) (hDeriv : DerivEngineType)
    (p : ℕ) [Fact p.Prime] (D : BSDMainData p) (S : StricterFamilyData D.dual) :
    S.ShaSigma ≤ D.dual.Sdiv ∧ Finite S.ShaSigma := by
  have hle : S.ShaSigma ≤ D.dual.Sdiv := by
    intro ξ hξ
    change AddMonoidHom.pi D.dual.locRes ξ = 0
    ext v
    change D.dual.locRes v ξ = 0
    have hLv : S.resLw (S.incl v) ξ = 0 := congr_fun hξ (S.incl v)
    by_cases hcomp : S.isCompletion v
    · obtain ⟨C, hchart⟩ := S.completion_chart v hcomp ξ hLv
      exact hchart (hHensel.2.2.2.1 C)
    · rw [← S.resToSh_compat v hcomp ξ, hLv, map_zero]
  have : Finite D.dual.Sdiv := prove_thm_1_1_i_sha_div_finite hHensel hDeriv p D
  let emb : S.ShaSigma → D.dual.Sdiv := fun ⟨ξ, hξ⟩ => ⟨ξ, hle hξ⟩
  have hemb : Function.Injective emb := fun a b hab =>
    Subtype.ext (congr_arg (fun z : D.dual.Sdiv => z.1) hab)
  exact ⟨hle, Finite.of_injective emb hemb⟩

end BSDCharP
