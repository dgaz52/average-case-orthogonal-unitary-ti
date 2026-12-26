/-
Copyright (c) 2026 David Ganz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported to the module system in 2026. For third-party work see NOTICE.
-/
module
public import TI.M0733

@[expose] public section
set_option linter.all false

-- Module 557/1686: Mathproof.Meta.Problem18IrreducibleLower20260930
-- Third-party (see NOTICE B13): Adapted from Fermat's Last Theorem in Lean 4 (https://github.com/anthropics/fermats-last-theorem, P2M/Sol/S_Polynomial_exists_le_card_lt_monic_irreducible_map_pairwise_isCoprime.lean), Copyright 2026 Anthropic, PBC, Apache-2.0; modified 2026 by David Ganz.
section
/-! Generalized from the registered FLT P2M CCOUNT generator-count proof;
all field extensions and generator sets are constructed here. -/
namespace Mathproof.Problem18IrreducibleLower20260930
open Polynomial IntermediateField
open scoped BigOperators
noncomputable section
theorem sum_pow_le (ℓ m : ℕ) (hℓ : 2 ≤ ℓ) : ∑ d ∈ Finset.range (m + 1), ℓ ^ d ≤ ℓ ^ (m + 1) := by
  induction m with
  | zero => simp; omega
  | succ m ih =>
    rw [Finset.sum_range_succ]
    calc ∑ d ∈ Finset.range (m + 1), ℓ ^ d + ℓ ^ (m + 1) ≤ ℓ ^ (m + 1) + ℓ ^ (m + 1) := by omega
      _ = 2 * ℓ ^ (m + 1) := by ring
      _ ≤ ℓ * ℓ ^ (m + 1) := Nat.mul_le_mul_right _ hℓ
      _ = ℓ ^ (m + 1 + 1) := by ring

theorem exists_finset_monic_irreducible (K : Type*) [Field K] [Fintype K] (D : ℕ) (hD : 1 ≤ D) :
    ∃ S : Finset (Polynomial K),
      (∀ f ∈ S, f.Monic ∧ f.natDegree = D ∧ Irreducible f) ∧
      (Nat.card K) ^ D ≤ D * S.card + (Nat.card K) ^ (D / 2 + 1) := by
  classical
  have hD0 : D ≠ 0 := by omega
  let p := ringChar K
  letI : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  letI : NeZero D := ⟨hD0⟩
  let E := FiniteField.Extension K p D
  letI : Fintype E := Fintype.ofFinite E
  have hcardK : Fintype.card E = (Nat.card K) ^ D := by
    rw [← Nat.card_eq_fintype_card]; exact FiniteField.natCard_extension K p D
  have hfin : Module.finrank K E = D := FiniteField.finrank_extension K p D
  have hint : ∀ α : E, IsIntegral K α := fun α => Algebra.IsIntegral.isIntegral α

  let gen : Finset E := Finset.univ.filter fun α => (minpoly K α).natDegree = D
  let S : Finset (Polynomial K) := gen.image (minpoly K)
  refine ⟨S, ?_, ?_⟩
  · intro f hf
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hf
    exact ⟨minpoly.monic (hint α), (Finset.mem_filter.mp hα).2, minpoly.irreducible (hint α)⟩
  ·
    have hfib : gen.card ≤ D * S.card := by
      refine Finset.card_le_mul_card_image _ D (fun f hf => ?_)
      obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hf
      have hdeg : (minpoly K α).natDegree = D := (Finset.mem_filter.mp hα).2

      calc (gen.filter fun a => minpoly K a = minpoly K α).card
          ≤ ((minpoly K α).map (algebraMap K E)).roots.toFinset.card := by
            apply Finset.card_le_card
            intro β hβ
            have hβ' : minpoly K β = minpoly K α := (Finset.mem_filter.mp hβ).2
            rw [Multiset.mem_toFinset, mem_roots ((minpoly.monic (hint α)).map _).ne_zero, IsRoot, eval_map,
              ← aeval_def, ← hβ']
            exact minpoly.aeval _ _
        _ ≤ ((minpoly K α).map (algebraMap K E)).roots.card := Multiset.toFinset_card_le _
        _ ≤ ((minpoly K α).map (algebraMap K E)).natDegree := card_roots' _
        _ = D := by rw [(minpoly.monic (hint α)).natDegree_map, hdeg]

    have hnongen : (Finset.univ.filter fun α : E => (minpoly K α).natDegree ≠ D).card ≤
        ∑ d ∈ Finset.range (D / 2 + 1), (Nat.card K) ^ d := by

      let R : ℕ → Finset E := fun d => ((X ^ (Nat.card K) ^ d - X : Polynomial E)).roots.toFinset
      have hRcard : ∀ d, (R d).card ≤ (Nat.card K) ^ d := by
        intro d
        rcases Nat.eq_zero_or_pos d with rfl | hd
        ·
          simp [R]
        · have h1 : 1 < (Nat.card K) ^ d := Nat.one_lt_pow hd.ne' (Finite.one_lt_card : 1 < Nat.card K)
          calc (R d).card ≤ (X ^ (Nat.card K) ^ d - X : Polynomial E).roots.card := Multiset.toFinset_card_le _
            _ ≤ (X ^ (Nat.card K) ^ d - X : Polynomial E).natDegree := card_roots' _
            _ = (Nat.card K) ^ d := FiniteField.X_pow_card_sub_X_natDegree_eq h1
      have hsub : (Finset.univ.filter fun α : E => (minpoly K α).natDegree ≠ D) ⊆
          (Finset.range (D / 2 + 1)).biUnion R := by
        intro α hα
        have hne : (minpoly K α).natDegree ≠ D := (Finset.mem_filter.mp hα).2
        set d := (minpoly K α).natDegree with hd

        have hdvd : d ∣ D := by
          have h1 : Module.finrank K K⟮α⟯ = d := IntermediateField.adjoin.finrank (hint α)
          have h2 := Module.finrank_mul_finrank K K⟮α⟯ E
          rw [h1, hfin] at h2
          exact Dvd.intro _ h2
        have hle : d ≤ D := by
          have := minpoly.natDegree_le (A := K) α
          rwa [hfin] at this
        have hdpos : 0 < d := (minpoly.natDegree_pos (hint α))
        have hd2 : d ≤ D / 2 := by
          obtain ⟨k, hk⟩ := hdvd
          have hk2 : 2 ≤ k := by
            by_contra hk2
            push Not at hk2
            interval_cases k
            · simp at hk; omega
            · rw [mul_one] at hk; exact hne hk.symm
          rw [Nat.le_div_iff_mul_le (by norm_num)]
          calc d * 2 ≤ d * k := Nat.mul_le_mul_left d hk2
            _ = D := hk.symm

        have hpow : α ^ (Nat.card K) ^ d = α := by
          let L := K⟮α⟯
          haveI : Fintype L := Fintype.ofFinite L
          have hcardL : Fintype.card L = (Nat.card K) ^ d := by
            rw [Module.card_eq_pow_finrank (K := K) (V := L), ← Nat.card_eq_fintype_card, IntermediateField.adjoin.finrank (hint α)]
          have a_mem : α ∈ L := IntermediateField.mem_adjoin_simple_self K α
          have := FiniteField.pow_card (⟨α, a_mem⟩ : L)
          rw [hcardL] at this
          exact congrArg Subtype.val this
        refine Finset.mem_biUnion.mpr ⟨d, Finset.mem_range.mpr (by omega), ?_⟩
        have h1 : 1 < (Nat.card K) ^ d := Nat.one_lt_pow hdpos.ne' (Finite.one_lt_card : 1 < Nat.card K)
        rw [Multiset.mem_toFinset, mem_roots (FiniteField.X_pow_card_sub_X_ne_zero h1), IsRoot]
        simp only [Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,hpow,sub_self]
      calc (Finset.univ.filter fun α : E => (minpoly K α).natDegree ≠ D).card
          ≤ ((Finset.range (D / 2 + 1)).biUnion R).card := Finset.card_le_card hsub
        _ ≤ ∑ d ∈ Finset.range (D / 2 + 1), (R d).card := Finset.card_biUnion_le
        _ ≤ ∑ d ∈ Finset.range (D / 2 + 1), (Nat.card K) ^ d := Finset.sum_le_sum fun d _ => hRcard d

    have hsplit : Fintype.card E =
        gen.card + (Finset.univ.filter fun α : E => (minpoly K α).natDegree ≠ D).card := by
      rw [← Finset.card_univ]
      exact (Finset.card_filter_add_card_filter_not _).symm
    have := sum_pow_le (Nat.card K) (D / 2) (Finite.one_lt_card : 2 ≤ Nat.card K)
    omega

/-- Actual all-finite-field lower bound for the monic irreducible count. -/
theorem irreducible_count_lower (K : Type*) [Field K] [Fintype K]
    (d : ℕ) (hd : 0 < d) :
    Nat.card K^d ≤ d*Nat.card
      (Mathproof.Problem18MonicDivisibilityBoundary20260930.IrreducibleDegree (K := K) d) +
      Nat.card K^(d/2+1) := by
  classical
  obtain ⟨S,hS,hcount⟩ := exists_finset_monic_irreducible K d hd
  let f : S → Mathproof.Problem18MonicDivisibilityBoundary20260930.IrreducibleDegree (K := K) d :=
    fun x => ⟨⟨x.val,(hS x.val x.property).1,(hS x.val x.property).2.1⟩,
      (hS x.val x.property).2.2⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun z => z.val.val) h
  have hc := Nat.card_le_card_of_injective f hf
  have hs : S.card ≤ Nat.card
      (Mathproof.Problem18MonicDivisibilityBoundary20260930.IrreducibleDegree (K := K) d) := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using hc
  exact hcount.trans (Nat.add_le_add_right (Nat.mul_le_mul_left d hs) _)

end
end Mathproof.Problem18IrreducibleLower20260930
end

-- Module 558/1686: Mathproof.Meta.Problem18SpectralWindowMean20260930
-- End of third-party portion.
section
set_option autoImplicit false
namespace Mathproof.Problem18SpectralWindowMean20260930
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open scoped BigOperators
open Mathproof.Problem18MonicDivisibilityBoundary20260930
open Mathproof.Problem18IrreducibleLower20260930

/-- The entire geometric error, including both degree parities, has a uniform finite bound. -/
theorem half_degree_geometric_sum (N : ℕ) :
    (∑ d ∈ Finset.range N,(1/2:ℝ)^(d/2)) ≤ 4 := by
  have he (n : ℕ) : (∑ d ∈ Finset.range (2*n),(1/2:ℝ)^(d/2))=
      4*(1-(1/2:ℝ)^n) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [show 2*(n+1)=2*n+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,ih]
      rw [show (2*n)/2=n by omega,show (2*n+1)/2=n by omega,pow_succ]
      ring
  calc
    _ ≤ ∑ d ∈ Finset.range (2*N),(1/2:ℝ)^(d/2) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (by intros; positivity)
    _ = 4*(1-(1/2:ℝ)^N) := he N
    _ ≤ 4 := by
      have hp : (0:ℝ) ≤ (1/2:ℝ)^N := by positivity
      linarith

/-- The actual irreducible degree count has the harmonic main term and a summable error. -/
theorem ordinary_degree_mean_lower (K : Type*) [Field K] [Fintype K]
    (d : ℕ) (hd : 2 ≤ d) :
    1/(d:ℝ)-(1/2:ℝ)^(d/2) ≤
      (Nat.card (IrreducibleDegree (K := K) d):ℝ)/(Nat.card K:ℝ)^d := by
  let q := Nat.card K
  let m := d/2
  have hq : 2 ≤ q := Finite.one_lt_card
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hmd : 2*m ≤ d := by dsimp [m]; omega
  have hn : q^(m+1)*2^m ≤ d*q^d := by
    have h2 : 2^m=2*2^(m-1) := by
      rw [← pow_succ']; congr 1; omega
    calc
      _ = 2*(q^(m+1)*2^(m-1)) := by rw [h2]; ring
      _ ≤ 2*(q^(m+1)*q^(m-1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq _))
      _ = 2*q^(2*m) := by rw [← pow_add,show m+1+(m-1)=2*m by omega]
      _ ≤ d*q^d := Nat.mul_le_mul hd (Nat.pow_le_pow_right (by omega) hmd)
  have hqr : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have hdr : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  have hqp : (0:ℝ)<(q:ℝ)^d := pow_pos hqr _
  have h2p : (0:ℝ)<(2:ℝ)^m := by positivity
  have herr : (q:ℝ)^(m+1)/((d:ℝ)*(q:ℝ)^d) ≤ (1/2:ℝ)^m := by
    rw [div_pow,one_pow]
    apply (div_le_div_iff₀ (mul_pos hdr hqp) h2p).mpr
    simpa only [one_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using (show
      ((q^(m+1)*2^m:ℕ):ℝ) ≤ ((d*q^d:ℕ):ℝ) by exact_mod_cast hn)
  have hc := irreducible_count_lower K d (by omega)
  have hcr : (q:ℝ)^d ≤ (d:ℝ)*Nat.card (IrreducibleDegree (K := K) d)+(q:ℝ)^(m+1) := by
    exact_mod_cast hc
  have hmain : 1/(d:ℝ)-
      (Nat.card (IrreducibleDegree (K := K) d):ℝ)/(q:ℝ)^d ≤ (1/2:ℝ)^m := by
    calc
      _ = ((q:ℝ)^d-(d:ℝ)*Nat.card (IrreducibleDegree (K := K) d))/
          ((d:ℝ)*(q:ℝ)^d) := by field_simp [hdr.ne',hqr.ne'] <;> ring
      _ ≤ (q:ℝ)^(m+1)/((d:ℝ)*(q:ℝ)^d) :=
        div_le_div_of_nonneg_right (by linarith) (mul_pos hdr hqp).le
      _ ≤ _ := herr
  dsimp [m,q] at hmain
  linarith

/-- Jev round33: actual finite-field irreducible weights on the spectral window. -/
theorem ordinary_window_mean_lower (K : Type*) [Field K] [Fintype K]
    (D L : ℕ) (hD : 2 ≤ D) (hDL : D ≤ L) :
    Real.log (L+1:ℝ)-Real.log (D:ℝ)-5 ≤
      ∑ d ∈ Finset.Icc D L,
        (Nat.card (IrreducibleDegree (K := K) d):ℝ)/(Nat.card K:ℝ)^d := by
  have hpart : Finset.Icc 1 L=Finset.Icc 1 (D-1) ∪ Finset.Icc D L := by
    ext d
    simp only [Finset.mem_Icc,Finset.mem_union]
    omega
  have hdis : Disjoint (Finset.Icc 1 (D-1)) (Finset.Icc D L) := by
    apply Finset.disjoint_left.mpr
    intro d hd he
    simp only [Finset.mem_Icc] at hd he
    omega
  have hsplit : (harmonic L:ℝ)=(harmonic (D-1):ℝ)+
      ∑ d ∈ Finset.Icc D L,1/(d:ℝ) := by
    simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
    rw [hpart,Finset.sum_union hdis]
    simp only [one_div]
  have hlo := log_add_one_le_harmonic L
  have hhi := harmonic_le_one_add_log (D-1)
  have hlog : Real.log ((D-1:ℕ):ℝ) ≤ Real.log (D:ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0<D-1 by omega))
      (by exact_mod_cast Nat.sub_le D 1)
  have herror : (∑ d ∈ Finset.Icc D L,(1/2:ℝ)^(d/2)) ≤ 4 := by
    apply le_trans _ (half_degree_geometric_sum (L+1))
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro d hd
      simp only [Finset.mem_Icc,Finset.mem_range] at hd ⊢
      omega
    · intros; positivity
  have hpoint := Finset.sum_le_sum (s := Finset.Icc D L) (fun d hd =>
    ordinary_degree_mean_lower K d (hD.trans (Finset.mem_Icc.mp hd).1))
  rw [Finset.sum_sub_distrib] at hpoint
  push_cast at hlo
  linarith

end
end Mathproof.Problem18SpectralWindowMean20260930
end

-- Module 559/1686: Mathproof.Meta.Problem18SpectralWindowWeights20260930
section
set_option autoImplicit false
namespace Mathproof.Problem18SpectralWindowWeights20260930
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open scoped BigOperators
open Mathproof.Problem18SpectralWindowMean20260930
open Mathproof.Problem18MonicDivisibilityBoundary20260930
variable (K : Type*) [Field K] [Fintype K]
noncomputable local instance (d : ℕ) : Fintype (IrreducibleDegree (K := K) d) := Fintype.ofFinite _

abbrev Window (D L : ℕ) :=
  (d : {d : ℕ // d ∈ Finset.Icc D L}) × IrreducibleDegree (K := K) d.val

theorem sum_window (D L : ℕ) (w : ℕ → ℝ) :
    (∑ z : Window K D L,w z.1.val)=
      ∑ d ∈ Finset.Icc D L,(Nat.card (IrreducibleDegree (K := K) d):ℝ)*w d := by
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
  simpa only [Nat.cast_id] using (Finset.sum_coe_sort (Finset.Icc D L)
    (fun d => (Fintype.card (IrreducibleDegree (K := K) d):ℝ)*w d))

theorem ordinary_degree_mean_upper (d : ℕ) (hd : 0<d) :
    (Nat.card (IrreducibleDegree (K := K) d):ℝ)/(Nat.card K:ℝ)^d ≤ 1/(d:ℝ) := by
  have hc := irreducible_card_mul_degree_le (K := K) d hd
  have hcard : 0<Nat.card K := Nat.card_pos
  have hq : (0:ℝ)<(Nat.card K:ℝ)^d := by positivity
  have hdr : (0:ℝ)<d := by exact_mod_cast hd
  apply (div_le_div_iff₀ hq hdr).mpr
  simpa only [one_mul,Nat.cast_mul,Nat.cast_pow] using (show
    ((Nat.card (IrreducibleDegree (K := K) d)*d:ℕ):ℝ) ≤ ((Nat.card K^d:ℕ):ℝ) by exact_mod_cast hc)

theorem ordinary_window_mean_upper (D L : ℕ) (hD : 1 ≤ D) :
    (∑ d ∈ Finset.Icc D L,(Nat.card (IrreducibleDegree (K := K) d):ℝ)/(Nat.card K:ℝ)^d) ≤
      1+Real.log (L:ℝ) := by
  have hs : (∑ d ∈ Finset.Icc D L,1/(d:ℝ)) ≤ (harmonic L:ℝ) := by
    simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro d hd
      exact Finset.mem_Icc.mpr ⟨hD.trans (Finset.mem_Icc.mp hd).1,(Finset.mem_Icc.mp hd).2⟩
    · intro d hd hn; positivity
  exact (Finset.sum_le_sum (fun d hd => ordinary_degree_mean_upper K d
    (by have := (Finset.mem_Icc.mp hd).1; omega))).trans (hs.trans (harmonic_le_one_add_log L))

/-- Both parities of the actual unitary denominator have a uniform summable perturbation. -/
theorem reciprocal_signed_bound (x s : ℝ) (hx : 2 ≤ x) (hslo : -1 ≤ s) (hshi : s ≤ 1) :
    1/x-2/x^2 ≤ 1/(x-s) ∧ 1/(x-s) ≤ 1/x+2/x^2 := by
  have hx0 : 0<x := by linarith
  have hden : 0<x-s := by linarith
  have hlo : 1/x-2/x^2=(x-2)/x^2 := by field_simp [hx0.ne'] <;> ring
  have hhi : 1/x+2/x^2=(x+2)/x^2 := by field_simp [hx0.ne'] <;> ring
  rw [hlo,hhi]
  constructor
  · apply (div_le_div_iff₀ (pow_pos hx0 _) hden).mpr
    nlinarith [mul_nonneg (show 0≤x-2 by linarith) (show 0 ≤ s + 1 by linarith)]
  · apply (div_le_div_iff₀ hden (pow_pos hx0 _)).mpr
    nlinarith [mul_nonneg (show 0≤x+2 by linarith) (show 0≤1-s by linarith)]

theorem unitary_degree_mean_bounds (d : ℕ) (hd : 0<d) :
    (Nat.card (IrreducibleDegree (K := K) d):ℝ)/(Nat.card K:ℝ)^d-2/(Nat.card K:ℝ)^d ≤
      (Nat.card (IrreducibleDegree (K := K) d):ℝ)/((Nat.card K:ℝ)^d-(-1:ℝ)^d) ∧
    (Nat.card (IrreducibleDegree (K := K) d):ℝ)/((Nat.card K:ℝ)^d-(-1:ℝ)^d) ≤
      (Nat.card (IrreducibleDegree (K := K) d):ℝ)/(Nat.card K:ℝ)^d+2/(Nat.card K:ℝ)^d := by
  let x : ℝ := (Nat.card K:ℝ)^d
  let I : ℝ := Nat.card (IrreducibleDegree (K := K) d)
  have hq : (2:ℝ)≤Nat.card K := by exact_mod_cast (Finite.one_lt_card : 2≤Nat.card K)
  have hx : 2≤x := hq.trans (le_self_pow₀ (by linarith) hd.ne')
  have hx0 : 0<x := by linarith
  have hI0 : 0≤I := by dsimp [I]; positivity
  have hI : I≤x := by
    have hc := irreducible_card_mul_degree_le (K := K) d hd
    have hh : Nat.card (IrreducibleDegree (K := K) d) ≤ Nat.card K^d := by nlinarith
    dsimp [I,x]
    exact_mod_cast hh
  have hs : |(-1:ℝ)^d|≤1 := by simp
  have hr := reciprocal_signed_bound x ((-1:ℝ)^d) hx (abs_le.mp hs).1 (abs_le.mp hs).2
  have he : I*(2/x^2)≤2/x := by
    calc
      _ = (I/x)*(2/x) := by field_simp [hx0.ne'] <;> ring
      _ ≤ 1*(2/x) := mul_le_mul_of_nonneg_right ((div_le_one hx0).mpr hI) (by positivity)
      _ = _ := one_mul _
  have hl := mul_le_mul_of_nonneg_left hr.1 hI0
  have hu := mul_le_mul_of_nonneg_left hr.2 hI0
  simp only [mul_sub,mul_add,mul_one_div] at hl hu
  change I/x-2/x ≤ I/(x-(-1:ℝ)^d) ∧ I/(x-(-1:ℝ)^d) ≤ I/x+2/x
  constructor <;> nlinarith

theorem reciprocal_window_sum_le (D L : ℕ) :
    (∑ d ∈ Finset.Icc D L,2/(Nat.card K:ℝ)^d) ≤ 8 := by
  have hq : (2:ℝ)≤Nat.card K := by exact_mod_cast (Finite.one_lt_card : 2≤Nat.card K)
  have hp (d : ℕ) : (1/(Nat.card K:ℝ)^d) ≤ (1/2:ℝ)^(d/2) := by
    rw [div_pow,one_pow]
    apply one_div_le_one_div_of_le (by positivity)
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (Nat.div_le_self d 2)).trans
      (pow_le_pow_left₀ (by norm_num) hq d)
  have hs : (∑ d ∈ Finset.Icc D L,(1/2:ℝ)^(d/2)) ≤ 4 := by
    apply le_trans _ (half_degree_geometric_sum (L+1))
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro d hd; exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hd).2; omega)
    · intros; positivity
  calc
    _ = 2*∑ d ∈ Finset.Icc D L,1/(Nat.card K:ℝ)^d := by rw [Finset.mul_sum]; congr 1; ext d; ring
    _ ≤ 2*∑ d ∈ Finset.Icc D L,(1/2:ℝ)^(d/2) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun d _ => hp d)) (by norm_num)
    _ ≤ 8 := by linarith

/-- Actual unitary local primary weights have the required logarithmic window mean. -/
theorem unitary_window_mean_bounds (D L : ℕ) (hD : 2≤D) (hDL : D≤L) :
    Real.log (L+1:ℝ)-Real.log (D:ℝ)-13 ≤
      (∑ d ∈ Finset.Icc D L,
        (Nat.card (IrreducibleDegree (K := K) d):ℝ)/((Nat.card K:ℝ)^d-(-1:ℝ)^d)) ∧
    (∑ d ∈ Finset.Icc D L,
        (Nat.card (IrreducibleDegree (K := K) d):ℝ)/((Nat.card K:ℝ)^d-(-1:ℝ)^d)) ≤
      9+Real.log (L:ℝ) := by
  have hlo := ordinary_window_mean_lower K D L hD hDL
  have hhi := ordinary_window_mean_upper K D L (by omega)
  have he := reciprocal_window_sum_le K D L
  have hl := Finset.sum_le_sum (s := Finset.Icc D L) (fun d hd =>
    (unitary_degree_mean_bounds K d (by have := (Finset.mem_Icc.mp hd).1; omega)).1)
  have hu := Finset.sum_le_sum (s := Finset.Icc D L) (fun d hd =>
    (unitary_degree_mean_bounds K d (by have := (Finset.mem_Icc.mp hd).1; omega)).2)
  rw [Finset.sum_sub_distrib] at hl
  rw [Finset.sum_add_distrib] at hu
  constructor <;> linarith

end
end Mathproof.Problem18SpectralWindowWeights20260930
end

-- Module 560/1686: Mathproof.Meta.Problem18HermitianSpectralSieve20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18HermitianSpectralSieve20261001
noncomputable section
open Classical Polynomial Module
open scoped BigOperators
open Mathproof.Problem18InvolutionNorm20260930
open Mathproof.Problem18HermitianAmbientJoint20261001
open Mathproof.Problem18SelfAdjointBlockCount20260930
open Mathproof.Problem18SpectralWindowWeights20260930
variable {K V : Type*} [Field K] [Fintype K] [StarRing K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] Finset.univ

def windowPolynomial {F : Type*} [Field F] [Fintype F] {D L : ℕ} (z : Window F D L) : F[X] := z.2.val.val

theorem windowPolynomial_injective {F : Type*} [Field F] [Fintype F] (D L : ℕ) :
    Function.Injective (windowPolynomial (F:=F) (D:=D) (L:=L)) := by
  intro x y he
  have hd : x.1.val=y.1.val := x.2.val.property.2.symm.trans ((congrArg Polynomial.natDegree he).trans y.2.val.property.2)
  have hd' : x.1=y.1 := Subtype.ext hd
  cases x with
  | mk d x =>
    cases y with
    | mk e y =>
      dsimp only at hd'
      cases hd'
      congr 1
      exact Subtype.ext (Subtype.ext he)

private theorem denominator_cast (q d : ℕ) (hq : 2≤q) (hd : 1≤d) :
    ((if Odd d then q^d+1 else q^d-1 : ℕ) : ℝ)=(q:ℝ)^d-(-1:ℝ)^d := by
  by_cases ho : Odd d
  · simp only [ho,if_pos,Nat.cast_add,Nat.cast_pow,Nat.cast_one,ho.neg_one_pow]
    ring
  · have he : Even d := (Nat.even_or_odd d).resolve_right ho
    have hp : 1≤q^d := Nat.one_le_pow _ _ (by omega)
    rw [if_neg ho,Nat.cast_sub hp,Nat.cast_pow,Nat.cast_one,he.neg_one_pow]

/-- Genuine full Hermitian samples satisfy the logarithm-squared spectral failure bound.
The events are the actual simple-primary polynomial events, including the paired branch. -/
theorem spectral_window_failure_le
    (hcard : Nat.card K=Nat.card (fixedField (starRingAut : K ≃+* K))^2)
    (hstar : ∀ a : K,star a=a^Nat.card (fixedField (starRingAut : K ≃+* K)))
    (B : V →ₗ⋆[K] V →ₗ[K] K) (hB : B.IsSymm) (hnB : B.Nondegenerate)
    (b : ℕ) (hb : 1≤b) (hbn : b≤Module.finrank K V)
    (hlarge : (2:ℝ)^80*(1+Real.log (b:ℝ))^2≤b) :
    let t := Nat.ceil (Real.log (b:ℝ))+1
    let D := 4096*t
    let L := b/(1024*t)
    (Nat.card {T : SelfAdjointOperators (starRingAut : K ≃+* K) B //
      ∀ z : Window (fixedField (starRingAut : K ≃+* K)) D L,
        ¬PrimaryEvent ((windowPolynomial z).map
          (algebraMap (fixedField (starRingAut : K ≃+* K)) K)) T.val} : ℝ)/
      Nat.card (SelfAdjointOperators (starRingAut : K ≃+* K) B) ≤
        (Real.exp 64+2)*(1+Real.log (b:ℝ))^2/b := by
  let F := fixedField (starRingAut : K ≃+* K)
  letI : Fintype F := Fintype.ofFinite _
  letI : Finite V := Finite.of_injective (Module.finBasis K V).equivFun (Module.finBasis K V).equivFun.injective
  letI : Finite (Module.End K V) := Finite.of_injective (fun T : Module.End K V=>(T:V→V)) DFunLike.coe_injective
  let Ω := SelfAdjointOperators (starRingAut : K ≃+* K) B
  letI : Fintype Ω := Fintype.ofFinite _
  let t := Nat.ceil (Real.log (b:ℝ))+1
  let D := 4096*t
  let L := b/(1024*t)
  let k := 8*t
  let I := Window F D L
  letI : Fintype I := Fintype.ofFinite _
  let P (T : Ω) (z : I) := PrimaryEvent ((windowPolynomial z).map (algebraMap F K)) T.val
  let q := Nat.card F
  let w (z : I) : ℝ := 1/((q:ℝ)^z.1.val-(-1:ℝ)^z.1.val)
  let ε := Real.exp (-3*Real.log (b:ℝ))
  have hw := Mathproof.Problem18SpectralWindowParameters20260930.window_parameters b hb hlarge
  change 2≤D ∧ D≤L ∧ Even k ∧ _ ∧ k*L≤b/128 ∧ _ ∧ _ at hw
  have hq : 2≤q := Finite.one_lt_card
  have hqR : (2:ℝ)≤q := by exact_mod_cast hq
  have hd (z : I) : 2≤z.1.val := hw.1.trans (Finset.mem_Icc.mp z.1.property).1
  have hden (z : I) : 1≤(q:ℝ)^z.1.val-(-1:ℝ)^z.1.val := by
    have hp : (2:ℝ)≤(q:ℝ)^z.1.val := hqR.trans (le_self_pow₀ (by linarith) (by have:=hd z; omega))
    have hs : |(-1:ℝ)^z.1.val|≤1 := by simp
    linarith [(abs_le.mp hs).2]
  have hw0 (z : I) : 0≤w z := by dsimp only [w]; exact div_nonneg (by norm_num) (by linarith [hden z])
  have hw1 (z : I) : w z≤1 := by dsimp only [w]; exact (div_le_one (by linarith [hden z])).mpr (hden z)
  have hmean : (∑ z : I,w z)=∑ d∈Finset.Icc D L,
      (Nat.card (Mathproof.Problem18MonicDivisibilityBoundary20260930.IrreducibleDegree (K:=F) d):ℝ)/
        ((q:ℝ)^d-(-1:ℝ)^d) := by
    have hsum := sum_window F D L (fun d=>1/((q:ℝ)^d-(-1:ℝ)^d))
    have hsum' : (∑ z : I,w z)=∑ d∈Finset.Icc D L,
        (Nat.card (Mathproof.Problem18MonicDivisibilityBoundary20260930.IrreducibleDegree (K:=F) d):ℝ)*
          (1/((q:ℝ)^d-(-1:ℝ)^d)) := by
      convert! hsum using 1 <;> congr! (postTransparency := .reducible)
    rw [hsum']
    apply Finset.sum_congr rfl
    intro d _
    ring
  have hmeans := unitary_window_mean_bounds F D L hw.1 hw.2.1
  have hml : Real.log (b:ℝ)-2*Real.log (1+Real.log (b:ℝ))-64≤∑ z:I,w z := by
    rw [hmean]
    exact hw.2.2.2.2.2.1.trans hmeans.1
  have hmu : (∑ z:I,w z)≤(5/4:ℝ)*Real.log (b:ℝ) := by
    rw [hmean]
    exact hmeans.2.trans hw.2.2.2.2.2.2
  apply Mathproof.Problem18UniformFiniteSieve20261001.uniform_sieve_bound P w hw0 hw1
    (b:ℝ) 64 ε (by exact_mod_cast hb) (Real.exp_nonneg _) le_rfl hml hmu k hw.2.2.1 hw.2.2.2.1
  intro s hs
  let g (i : s) := windowPolynomial i.val
  have hm (i : s) : (g i).Monic := i.val.2.val.property.1
  have hi (i : s) : Irreducible (g i) := i.val.2.property
  have hinj : Function.Injective g := (windowPolynomial_injective D L).comp Subtype.val_injective
  have hj : Nat.card s≤k := by simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using hs
  have hlo (i : s) : D≤(g i).natDegree := by
    rw [show (g i).natDegree=i.val.1.val from i.val.2.val.property.2]
    exact (Finset.mem_Icc.mp i.val.1.property).1
  have hhi (i : s) : (g i).natDegree≤L := by
    rw [show (g i).natDegree=i.val.1.val from i.val.2.val.property.2]
    exact (Finset.mem_Icc.mp i.val.1.property).2
  have he := Mathproof.Problem18HermitianWindowJoint20261001.window_joint_estimate
    hcard hstar B hB hnB b hb hbn hlarge g hm hi hinj hj hlo hhi
  let N : ℕ := ∏ i:s,if Odd (g i).natDegree then q^(g i).natDegree+1 else q^(g i).natDegree-1
  have hNeq : (N:ℝ)=∏ i:s,((q:ℝ)^i.val.1.val-(-1:ℝ)^i.val.1.val) := by
    dsimp only [N]
    rw [Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [denominator_cast q _ hq (by have:=hlo i; have:=hw.1; omega)]
    rw [show (g i).natDegree=i.val.1.val from i.val.2.val.property.2]
  have hN : (0:ℝ)<N := by rw [hNeq]; exact Finset.prod_pos (fun i _=>by linarith [hden i.val])
  have hc : Nat.card {T : Ω//∀ i:s,PrimaryEvent ((g i).map (algebraMap F K)) T.val}=
      Nat.card {T : Ω//∀ i∈s,P T i} := by
    apply Nat.card_congr
    exact Equiv.subtypeEquiv (Equiv.refl _) (fun T=>by simp only [P,g,Subtype.forall,Equiv.refl_apply])
  have he' : |((Nat.card {T : Ω//∀ i∈s,P T i}:ℝ)/Nat.card Ω)*(N:ℝ)-1|≤ε := by
    have he₀ : |((Nat.card {T : Ω//∀ i:s,PrimaryEvent ((g i).map (algebraMap F K)) T.val}:ℝ)/
        Nat.card Ω)*(N:ℝ)-1|≤ε := he
    rw [hc] at he₀
    exact he₀
  have hp := Mathproof.Problem18UniformFiniteSieve20261001.relative_joint_divide _ _ _ hN he'
  have hweight : (N:ℝ)⁻¹=∏ i∈s,w i := by
    rw [hNeq,←Finset.prod_inv_distrib]
    simpa only [w,one_div] using (Finset.prod_coe_sort s (fun i=>((q:ℝ)^i.1.val-(-1:ℝ)^i.1.val)⁻¹))
  rwa [hweight] at hp
end
end Mathproof.Problem18HermitianSpectralSieve20261001
end

-- Module 561/1686: Mathproof.Meta.Problem18OppositeGramPrimary20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
namespace Mathproof.Problem18OppositeGramPrimary20261001
noncomputable section
open Polynomial
open Mathproof.Problem18SpectralMarkedRange20260930
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- A polynomial with nonzero constant term has no common kernel with its operator. -/
theorem eq_zero_of_nonzero_primary (S : Module.End K V) (p : K[X]) (hp : p.coeff 0≠0)
    (x : V) (hx : (aeval S p) x=0) (hSx : S x=0) : x=0 := by
  have hc : IsCoprime (X : K[X]) p := irreducible_X.coprime_iff_not_dvd.mpr
    (fun hd => hp (X_dvd_iff.mp hd))
  obtain ⟨u,v,huv⟩ := hc
  have he := congrArg (fun f : K[X] => (aeval S f) x) huv
  simpa only [map_add,map_mul,map_one,aeval_X,LinearMap.add_apply,Module.End.mul_apply,
    hSx,hx,map_zero,add_zero,Module.End.one_apply] using he.symm

/-- A nonzero primary polynomial forces invertibility of the actual restricted operator. -/
theorem primary_restriction_bijective [FiniteDimensional K V]
    (S : Module.End K V) (p : K[X]) (hp : p.coeff 0≠0)
    (hU : ∀ x∈LinearMap.ker (aeval S p),S x∈LinearMap.ker (aeval S p)) :
    Function.Bijective (S.restrict hU) := by
  have hi : Function.Injective (S.restrict hU) := by
    apply LinearMap.ker_eq_bot.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    apply Subtype.ext
    exact eq_zero_of_nonzero_primary S p hp x.val x.property (congrArg Subtype.val hx)
  exact ⟨hi,LinearMap.surjective_of_injective hi⟩

private theorem primary_event_mul_left (p z g : K[X]) (hp : p≠0) (hc : IsCoprime p z) :
    (p∣z*g ∧ IsCoprime p ((z*g)/p)) ↔ (p∣g ∧ IsCoprime p (g/p)) := by
  have hquot (hd : p∣g) : (z*g)/p=z*(g/p) := by
    obtain ⟨a,rfl⟩ := hd
    rw [show z*(p*a)=p*(z*a) by ring,mul_div_cancel_left₀ _ hp,mul_div_cancel_left₀ _ hp]
  constructor
  · rintro ⟨hd,hc'⟩
    have hd' : p∣g := hc.dvd_of_dvd_mul_left hd
    rw [hquot hd'] at hc'
    exact ⟨hd',(IsCoprime.mul_right_iff.mp hc').2⟩
  · rintro ⟨hd,hc'⟩
    exact ⟨dvd_mul_of_dvd_right hd z,by rw [hquot hd]; exact hc.mul_right hc'⟩

/-- The precise simple-product event used by the Hermitian sieve is preserved,
including the even-degree case where the mapped base polynomial has two factors. -/
theorem opposite_charpoly_primary_event_iff {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n K) (B : Matrix n m K)
    (p : K[X]) (hp : p.coeff 0≠0) :
    (p∣(A*B).charpoly ∧ IsCoprime p ((A*B).charpoly/p)) ↔
      (p∣(B*A).charpoly ∧ IsCoprime p ((B*A).charpoly/p)) := by
  have hp0 : p≠0 := fun he=>hp (by rw [he,coeff_zero])
  have hc : IsCoprime p (X : K[X]) := (irreducible_X.coprime_iff_not_dvd.mpr
    (fun hd=>hp (X_dvd_iff.mp hd))).symm
  rw [←primary_event_mul_left p (X^Fintype.card n) (A*B).charpoly hp0 hc.pow_right,
    Matrix.charpoly_mul_comm' A B,
    primary_event_mul_left p (X^Fintype.card m) (B*A).charpoly hp0 hc.pow_right]

end
end Mathproof.Problem18OppositeGramPrimary20261001
end

-- Module 562/1686: Mathproof.Meta.Problem18StandardGramTransfer20260930
section
/-! Actual symmetric Gram event transfer in the characteristic-two branch.
The odd-characteristic theorem is imported from OrthogonalSecondMoment. -/
namespace Mathproof.Problem18StandardGramTransfer20260930
open scoped BigOperators Matrix
open Mathproof.Problem18CharTwoGram20260930
open Mathproof.Problem18FourierCore20260930

open Classical in
/-- Every exceptional family of symmetric matrices transfers to an actual
characteristic-two rectangular Gram law, uniformly in field and dimensions. -/
theorem charTwo_gram_event_probability_le
    {K : Type*} [Field K] [Fintype K] [CharP K 2]
    (n m : ℕ) (hm : n ≤ m) (E : Finset (SymMat n K)) :
    ((Finset.univ.filter (fun x : Fin m → (Fin n → K) =>
      gramSymm x ∈ E)).card : ℝ) / Fintype.card (Fin m → (Fin n → K)) ≤
    Real.sqrt (5 * ((E.card : ℝ) / Fintype.card (SymMat n K))) := by
  have h := image_event_probability_le_sqrt
    (gramSymm (K := K) : (Fin m → Fin n → K) → SymMat n K) E 5 (by norm_num)
    (charTwo_gram_density_second_moment_le n m hm)
  convert h using 1
  congr 2
  apply congrArg Finset.card
  ext x
  simp

end Mathproof.Problem18StandardGramTransfer20260930
end

-- Module 563/1686: Mathproof.Meta.Problem18RectangularHermitianTransfer20260930
section
/-! Actual rectangular Hermitian Gram transfer, including square flattenings. -/
namespace Mathproof.Problem18RectangularHermitianTransfer20260930
open scoped BigOperators
open Finset Matrix
open FiniteFieldOrthogonalUnitaryTI
open Mathproof.Problem18HermitianSecondMoment20260930

open Classical in
/-- The density of every rectangular Hermitian Gram matrix with at least as many columns as rows relative to the uniform
Hermitian law has second moment at most `5/2`, in every characteristic. -/
theorem rectangular_hermitian_gram_density_second_moment_le
    {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K]
    [Algebra F K] [StarRing K]
    (hcard : Nat.card K = Nat.card F ^ 2)
    (hstar : ∀ x : K, star x = x ^ Nat.card F) (n m : ℕ) (hm : n ≤ m) :
    (Fintype.card (selfAdjoint (Matrix (Fin n) (Fin n) K)) : ℝ) *
        ∑ y, ‖uniformImageWeight
          (fun x : Fin m → (Fin n → K) =>
            gramHermitian (fun a b => x b a)) y‖ ^ 2 ≤ 5 / 2 := by
  classical
  have hp : 0 < ringChar F :=
    Nat.pos_of_ne_zero (CharP.ringChar_ne_zero_of_finite F)
  obtain ⟨ψ, hψ⟩ := Fintype.exists_ne_of_one_lt_card
    (show 1 < Fintype.card (AddChar F ℂ) by
      rw [AddChar.card_eq]
      exact Fintype.one_lt_card)
    (1 : AddChar F ℂ)
  have hparseval :=
    uniform_sum_density_second_moment
      (rankOneHermitian (K := K) (i := Fin n)) m
  simp only [sum_rankOneHermitian_eq_gram] at hparseval
  let e := Equiv.ofBijective (hermitianTraceCharacter hstar ψ)
    (hermitianTraceCharacter_bijective (i := Fin n) hcard hstar ψ hψ)
  rw [← Equiv.sum_comp e] at hparseval
  have he (Z : selfAdjoint (Matrix (Fin n) (Fin n) K)) :
      (‖(∑ x, e Z (rankOneHermitian x)) /
          (Fintype.card (Fin n → K) : ℂ)‖ ^ 2) ^ m =
        (((Fintype.card F : ℝ) ^ Z.val.rank)⁻¹) ^ (2 * m) := by
    change
      (‖(∑ x, hermitianTraceCharacter hstar ψ Z (rankOneHermitian x)) /
          (Fintype.card (Fin n → K) : ℂ)‖ ^ 2) ^ m = _
    have hd : instDecidableEqFin n = Classical.decEq (Fin n) := Subsingleton.elim _ _
    rw [hd]
    rw [rankOneGram_fourier_exact hcard hstar hp ψ hψ Z]
    have hK : Fintype.card K = Fintype.card F ^ 2 := by
      simpa only [Nat.card_eq_fintype_card] using hcard
    simp only [hK, Nat.cast_pow, inv_pow, ← pow_mul]
    congr 1 <;> ring
  simp_rw [he] at hparseval
  rw [hparseval]
  exact hermitian_point_energy_sum_bound hcard hstar n (2 * m) (by omega)

open Classical in
/-- Uniform exceptional families transfer to every actual rectangular
Hermitian Gram law with the same absolute constant 5/2. -/
theorem rectangular_hermitian_gram_event_probability_le
    {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K]
    [Algebra F K] [StarRing K]
    (hcard : Nat.card K = Nat.card F ^ 2)
    (hstar : ∀ x : K, star x = x ^ Nat.card F) (n m : ℕ) (hm : n ≤ m)
    (E : Finset (selfAdjoint (Matrix (Fin n) (Fin n) K))) :
    ((Finset.univ.filter (fun x : Fin m → (Fin n → K) =>
      gramHermitian (fun a b => x b a) ∈ E)).card : ℝ) /
        Fintype.card (Fin m → (Fin n → K)) ≤
      Real.sqrt ((5 / 2 : ℝ) *
        ((E.card : ℝ) /
          Fintype.card (selfAdjoint (Matrix (Fin n) (Fin n) K)))) := by
  have h := image_event_probability_le_sqrt
    (fun x : Fin m → (Fin n → K) =>
      gramHermitian (fun a b => x b a)) E (5 / 2)
    (by norm_num)
    (rectangular_hermitian_gram_density_second_moment_le hcard hstar n m hm)
  convert h using 1
  congr 2
  apply congrArg Finset.card
  ext x
  simp

end Mathproof.Problem18RectangularHermitianTransfer20260930
end

-- Module 564/1686: Mathproof.Meta.Problem18RectangularPrimaryTransfer20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18RectangularPrimaryTransfer20261001
noncomputable section
open Classical Polynomial Matrix
open scoped Matrix
open Mathproof.Problem18FourierCore20260930
open Mathproof.Problem18OppositeGramPrimary20261001
variable {K ι : Type*} [Field K] [Fintype K]

/-- Absence of the literal simple-primary events, including a product of conjugate factors. -/
def NoPrimary {n : Type*} [Fintype n] [DecidableEq n]
    (p : ι→K[X]) (S : Matrix n n K) : Prop :=
  ∀ i,¬(p i∣S.charpoly ∧ IsCoprime (p i) (S.charpoly/p i))

/-- The actual exceptional event is identical in the tall and wide Gram orientations. -/
theorem noPrimary_opposite_iff {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (p : ι→K[X]) (hp : ∀ i,(p i).coeff 0≠0)
    (A : Matrix n m K) (B : Matrix m n K) :
    NoPrimary p (A*B) ↔ NoPrimary p (B*A) := by
  apply forall_congr'
  intro i
  exact not_congr (opposite_charpoly_primary_event_iff A B (p i) (hp i))

private theorem card_filter {X : Type*} [Fintype X] (P : X→Prop) :
    (Finset.univ.filter P).card=Nat.card {x : X//P x} := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]

private theorem transpose_event_card {n m : ℕ} (P : Matrix (Fin n) (Fin m) K→Prop) :
    Nat.card {x : Matrix (Fin m) (Fin n) K//P (Matrix.transpose x)}=
      Nat.card {N : Matrix (Fin n) (Fin m) K//P N} :=
  Nat.card_congr ((Matrix.transposeAddEquiv (Fin m) (Fin n) K).toEquiv.subtypeEquiv (fun _=>Iff.rfl))

private theorem transpose_space_card (n m : ℕ) :
    Nat.card (Fin m → Fin n → K)=Nat.card (Matrix (Fin n) (Fin m) K) :=
  Nat.card_congr (Matrix.transposeAddEquiv (Fin m) (Fin n) K).toEquiv

private theorem hermitian_rows_card [StarRing K] (n m : ℕ)
    (p : ι→K[X]) (hp : ∀ i,(p i).coeff 0≠0) :
    Nat.card {x : Fin m→Fin n→K // NoPrimary p (gramHermitian (fun a b=>x b a)).val}=
      Nat.card {N : Matrix (Fin n) (Fin m) K // NoPrimary p (Nᴴ*N)} := by
  have he : Nat.card {x : Fin m→Fin n→K // NoPrimary p (gramHermitian (fun a b=>x b a)).val}=
      Nat.card {x : Matrix (Fin m) (Fin n) K // NoPrimary p ((Matrix.transpose x)ᴴ*(Matrix.transpose x))} := by
    apply Nat.card_congr
    exact (Equiv.refl _).subtypeEquiv (fun x=>noPrimary_opposite_iff p hp (Matrix.transpose x) (Matrix.transpose x)ᴴ)
  exact he.trans (transpose_event_card (fun N : Matrix (Fin n) (Fin m) K=>NoPrimary p (Nᴴ*N)))

/-- The actual odd-field rectangular Gram law transfers nonzero primary events with
constant12, with no rank condition and with the larger orientation in the conclusion. -/
theorem odd_rectangular_primary_failure_le [StarRing K] [TrivialStar K]
    (h2 : (2:K)≠0) (n m : ℕ) (hm : n ≤ m)
    (p : ι→K[X]) (hp : ∀ i,(p i).coeff 0≠0) :
    (Nat.card {N : Matrix (Fin n) (Fin m) K // NoPrimary p (Nᴴ*N)} : ℝ)/
      Nat.card (Matrix (Fin n) (Fin m) K)  ≤
    Real.sqrt (12*((Nat.card {H : selfAdjoint (Matrix (Fin n) (Fin n) K)//NoPrimary p H.val}:ℝ)/
      Nat.card (selfAdjoint (Matrix (Fin n) (Fin n) K)))) := by
  let E := Finset.univ.filter (fun H : selfAdjoint (Matrix (Fin n) (Fin n) K)=>NoPrimary p H.val)
  have h := Mathproof.Problem18OrthogonalSecondMoment20260930.orthogonal_gram_event_probability_le
    h2 n m hm E
  simp only [E,Finset.mem_filter,Finset.mem_univ,true_and] at h
  simp only [card_filter,←Nat.card_eq_fintype_card] at h
  rw [hermitian_rows_card n m p hp,transpose_space_card n m] at h
  exact h

/-- Every characteristic of a quadratic field has the actual Hermitian rectangular
transfer with constant5/2 and identical nonzero-primary event in both orientations. -/
theorem hermitian_rectangular_primary_failure_le {F : Type*} [Field F] [Fintype F]
    [Algebra F K] [StarRing K] (hcard : Nat.card K=Nat.card F^2)
    (hstar : ∀ x : K,star x=x^Nat.card F) (n m : ℕ) (hm : n ≤ m)
    (p : ι→K[X]) (hp : ∀ i,(p i).coeff 0≠0) :
    (Nat.card {N : Matrix (Fin n) (Fin m) K // NoPrimary p (Nᴴ*N)} : ℝ)/
      Nat.card (Matrix (Fin n) (Fin m) K)  ≤
    Real.sqrt ((5/2:ℝ)*((Nat.card {H : selfAdjoint (Matrix (Fin n) (Fin n) K)//NoPrimary p H.val}:ℝ)/
      Nat.card (selfAdjoint (Matrix (Fin n) (Fin n) K)))) := by
  let E := Finset.univ.filter (fun H : selfAdjoint (Matrix (Fin n) (Fin n) K)=>NoPrimary p H.val)
  have h := Mathproof.Problem18RectangularHermitianTransfer20260930.rectangular_hermitian_gram_event_probability_le
    hcard hstar n m hm E
  simp only [E,Finset.mem_filter,Finset.mem_univ,true_and] at h
  simp only [card_filter,←Nat.card_eq_fintype_card] at h
  change (Nat.card {x : Fin m → Fin n → K // NoPrimary p
    (gramHermitian (fun a b => x b a)).val} : ℝ) / Nat.card (Fin m → Fin n → K) ≤ _ at h
  rw [hermitian_rows_card n m p hp,transpose_space_card n m] at h
  exact h

/-- The characteristic-two symmetric law has its own actual diagonal distribution;
its complete Gram event transfer has constant5, including square flattenings. -/
theorem charTwo_rectangular_primary_failure_le [CharP K 2]
    (n m : ℕ) (hm : n ≤ m) (p : ι→K[X]) (hp : ∀ i,(p i).coeff 0≠0) :
    (Nat.card {N : Matrix (Fin n) (Fin m) K // NoPrimary p (N.transpose*N)} : ℝ)/
      Nat.card (Matrix (Fin n) (Fin m) K)  ≤
    Real.sqrt (5*((Nat.card {H : Mathproof.Problem18CharTwoGram20260930.SymMat n K//NoPrimary p H.val}:ℝ)/
      Nat.card (Mathproof.Problem18CharTwoGram20260930.SymMat n K))) := by
  let E := Finset.univ.filter (fun H : Mathproof.Problem18CharTwoGram20260930.SymMat n K=>NoPrimary p H.val)
  have h := Mathproof.Problem18StandardGramTransfer20260930.charTwo_gram_event_probability_le n m hm E
  simp only [E,Finset.mem_filter,Finset.mem_univ,true_and] at h
  simp only [card_filter,←Nat.card_eq_fintype_card] at h
  have he : Nat.card {x : Fin m→Fin n→K // NoPrimary p (Mathproof.Problem18CharTwoGram20260930.gramSymm x).val}=
      Nat.card {N : Matrix (Fin n) (Fin m) K // NoPrimary p (N.transpose*N)} := by
    calc
      _ = Nat.card {x : Matrix (Fin m) (Fin n) K // NoPrimary p (x*(Matrix.transpose x))} := by
        apply Nat.card_congr
        apply (Equiv.refl _).subtypeEquiv
        intro x
        let X : Matrix (Fin m) (Fin n) K := x
        have hg : (Mathproof.Problem18CharTwoGram20260930.gramSymm x).val=X.transpose * X := by
          rw [Mathproof.Problem18CharTwoGram20260930.gramSymm,
            Mathproof.Problem18CharTwoGram20260930.sum_rankOneSymm_eq_gram]
          rfl
        rw [hg]
        exact noPrimary_opposite_iff p hp X.transpose X
      _ = _ := transpose_event_card (fun N : Matrix (Fin n) (Fin m) K=>NoPrimary p (N.transpose*N))
  rw [he,transpose_space_card n m] at h
  exact h
end
end Mathproof.Problem18RectangularPrimaryTransfer20261001
end

-- Module 565/1686: Mathproof.Meta.Problem18TensorSpectralTransfer20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18TensorSpectralTransfer20261001
noncomputable section
open Classical Polynomial Matrix
open scoped Matrix BigOperators
open Mathproof.Problem18RectangularPrimaryTransfer20261001
variable {K ι : Type*} [Field K] [Fintype K]

def density {X : Type*} (P : X→Prop) : ℝ := (Nat.card {x : X//P x}:ℝ)/Nat.card X

private theorem density_equiv {X Y : Type*} (e : X≃Y) (P : X→Prop) (Q : Y→Prop)
    (he : ∀ x,P x ↔ Q (e x)) : density P=density Q := by
  unfold density
  rw [Nat.card_congr (e.subtypeEquiv he),Nat.card_congr e]

/-- Flattening the two column indices is an actual bijection of uniform tensor samples. -/
def flattenEquiv (a b c : ℕ) :
    Matrix (Fin c) (Fin a×Fin b) K ≃ Matrix (Fin c) (Fin (a*b)) K :=
  Matrix.reindex (Equiv.refl _) finProdFinEquiv

/-- The actual large Gram matrix is unchanged by this column reindexing. -/
theorem flatten_gram [StarRing K] (a b c : ℕ) (A : Matrix (Fin c) (Fin a×Fin b) K) :
    (flattenEquiv a b c A)*(flattenEquiv a b c A)ᴴ=A*Aᴴ := by
  ext i j
  change (∑ k : Fin (a*b),A i (finProdFinEquiv.symm k)*star (A j (finProdFinEquiv.symm k)))=
    ∑ k : Fin a×Fin b,A i k*star (A j k)
  exact finProdFinEquiv.symm.sum_comp (fun k=>A i k*star (A j k))

/-- Both flattening orientations have tested dimension at least the sorted median. -/
theorem median_le_tested_dimension (a b c : ℕ) (ha : 1 ≤ a) (hbc : b ≤ c) :
    b ≤ min c (a*b) := by
  apply le_min hbc
  simpa using Nat.mul_le_mul_right b ha

private theorem small_large_density [StarRing K] (n m : ℕ)
    (p : ι→K[X]) (hp : ∀ i,(p i).coeff 0≠0) :
    density (fun N : Matrix (Fin n) (Fin m) K=>NoPrimary p (N*Nᴴ))=
      density (fun N : Matrix (Fin n) (Fin m) K=>NoPrimary p (Nᴴ*N)) := by
  apply density_equiv (Equiv.refl _)
  intro N
  exact noPrimary_opposite_iff p hp N Nᴴ

private theorem transpose_density [StarRing K] (n m : ℕ) (p : ι→K[X]) :
    density (fun N : Matrix (Fin n) (Fin m) K=>NoPrimary p (N*Nᴴ))=
      density (fun N : Matrix (Fin m) (Fin n) K=>NoPrimary p (Nᴴ*N)) := by
  apply density_equiv (Matrix.conjTransposeAddEquiv (Fin n) (Fin m) K).toEquiv
  intro N
  change NoPrimary p (N*Nᴴ) ↔ NoPrimary p ((Nᴴ)ᴴ*Nᴴ)
  rw [Matrix.conjTranspose_conjTranspose]

/-- Exact tensor Gram spectral transfer in every odd-field format, including tall
and wide flattenings. The uniform comparison ensemble has the actual smaller dimension. -/
theorem odd_tensor_primary_failure_le [StarRing K] [TrivialStar K]
    (h2 : (2:K)≠0) (a b c : ℕ) (p : ι→K[X]) (hp : ∀ i,(p i).coeff 0≠0) :
    density (fun A : Matrix (Fin c) (Fin a×Fin b) K=>NoPrimary p (A*Aᴴ))  ≤
      Real.sqrt (12*density (fun H : selfAdjoint (Matrix (Fin (min c (a*b))) (Fin (min c (a*b))) K)=>
        NoPrimary p H.val)) := by
  have hf : density (fun A : Matrix (Fin c) (Fin a×Fin b) K=>NoPrimary p (A*Aᴴ))=
      density (fun N : Matrix (Fin c) (Fin (a*b)) K=>NoPrimary p (N*Nᴴ)) := by
    apply density_equiv (flattenEquiv a b c)
    intro A
    rw [flatten_gram]
  rw [hf]
  rcases le_total c (a*b) with h | h
  · rw [min_eq_left h,small_large_density c (a*b) p hp]
    exact odd_rectangular_primary_failure_le h2 c (a*b) h p hp
  · rw [min_eq_right h,transpose_density c (a*b) p]
    exact odd_rectangular_primary_failure_le h2 (a*b) c h p hp

/-- Exact tensor Gram spectral transfer in every quadratic-field format and every
characteristic, with the audited5/2 energy constant and no rank hypothesis. -/
theorem hermitian_tensor_primary_failure_le {F : Type*} [Field F] [Fintype F]
    [Algebra F K] [StarRing K] (hcard : Nat.card K=Nat.card F^2)
    (hstar : ∀ x : K,star x=x^Nat.card F) (a b c : ℕ)
    (p : ι→K[X]) (hp : ∀ i,(p i).coeff 0≠0) :
    density (fun A : Matrix (Fin c) (Fin a×Fin b) K=>NoPrimary p (A*Aᴴ))  ≤
      Real.sqrt ((5/2:ℝ)*density (fun H : selfAdjoint (Matrix (Fin (min c (a*b))) (Fin (min c (a*b))) K)=>
        NoPrimary p H.val)) := by
  have hf : density (fun A : Matrix (Fin c) (Fin a×Fin b) K=>NoPrimary p (A*Aᴴ))=
      density (fun N : Matrix (Fin c) (Fin (a*b)) K=>NoPrimary p (N*Nᴴ)) := by
    apply density_equiv (flattenEquiv a b c)
    intro A
    rw [flatten_gram]
  rw [hf]
  rcases le_total c (a*b) with h | h
  · rw [min_eq_left h,small_large_density c (a*b) p hp]
    exact hermitian_rectangular_primary_failure_le hcard hstar c (a*b) h p hp
  · rw [min_eq_right h,transpose_density c (a*b) p]
    exact hermitian_rectangular_primary_failure_le hcard hstar (a*b) c h p hp

/-- Characteristic-two ordinary tensors use the actual symmetric Gram ensemble;
the alternating complement remains inside its already audited density law. -/
theorem charTwo_tensor_primary_failure_le [CharP K 2]
    (a b c : ℕ) (p : ι→K[X]) (hp : ∀ i,(p i).coeff 0≠0) :
    density (fun A : Matrix (Fin c) (Fin a×Fin b) K=>NoPrimary p (A*A.transpose))  ≤
      Real.sqrt (5*density (fun H : Mathproof.Problem18CharTwoGram20260930.SymMat (min c (a*b)) K=>
        NoPrimary p H.val)) := by
  have hf : density (fun A : Matrix (Fin c) (Fin a×Fin b) K=>NoPrimary p (A*A.transpose))=
      density (fun N : Matrix (Fin c) (Fin (a*b)) K=>NoPrimary p (N*N.transpose)) := by
    apply density_equiv (flattenEquiv a b c)
    intro A
    have hg : (flattenEquiv a b c A)*(flattenEquiv a b c A).transpose=A*A.transpose := by
      ext i j
      change (∑ k : Fin (a*b),A i (finProdFinEquiv.symm k)*A j (finProdFinEquiv.symm k))=
        ∑ k : Fin a×Fin b,A i k*A j k
      exact finProdFinEquiv.symm.sum_comp (fun k=>A i k*A j k)
    rw [hg]
  rw [hf]
  rcases le_total c (a*b) with h | h
  · rw [min_eq_left h]
    have he : density (fun N : Matrix (Fin c) (Fin (a*b)) K=>NoPrimary p (N*N.transpose))=
        density (fun N : Matrix (Fin c) (Fin (a*b)) K=>NoPrimary p (N.transpose*N)) := by
      apply density_equiv (Equiv.refl _)
      intro N
      exact noPrimary_opposite_iff p hp N N.transpose
    rw [he]
    exact charTwo_rectangular_primary_failure_le c (a*b) h p hp
  · rw [min_eq_right h]
    have he : density (fun N : Matrix (Fin c) (Fin (a*b)) K=>NoPrimary p (N*N.transpose))=
        density (fun N : Matrix (Fin (a*b)) (Fin c) K=>NoPrimary p (N.transpose*N)) := by
      apply density_equiv (Matrix.transposeAddEquiv (Fin c) (Fin (a*b)) K).toEquiv
      intro N
      rfl
    rw [he]
    exact charTwo_rectangular_primary_failure_le (a*b) c h p hp
end
end Mathproof.Problem18TensorSpectralTransfer20261001
end

-- Module 566/1686: Mathproof.Meta.Problem18HermitianSpectralMatrix20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18HermitianSpectralMatrix20261001
noncomputable section
open Classical Polynomial Matrix Module
open scoped Matrix BigOperators
open Mathproof.Problem18UnitaryFinalFactor20260930
open Mathproof.Problem18SelfAdjointBlockCount20260930
open Mathproof.Problem18HermitianSpectralSieve20261001
open Mathproof.Problem18HermitianAmbientJoint20261001
open Mathproof.Problem18InvolutionNorm20260930
open Mathproof.Problem18SpectralWindowWeights20260930
open Mathproof.Problem18RectangularPrimaryTransfer20261001
open Mathproof.Problem18TensorSpectralTransfer20261001
variable {K : Type*} [Field K] [Fintype K] [StarRing K]
set_option backward.isDefEq.respectTransparency false

theorem matrix_selfAdjoint {n : ℕ} (S : Module.End K (Fin n→K))
    (hS : ∀ x y,standardHermitian n (S x) y=standardHermitian n x (S y)) :
    IsSelfAdjoint S.toMatrix' := by
  change S.toMatrix'.IsHermitian
  ext i j
  have h := hS (Pi.single i 1) (Pi.single j 1)
  simpa [standardHermitian_apply,Matrix.conjTranspose_apply,LinearMap.toMatrix'_apply] using h

theorem operator_selfAdjoint {n : ℕ} (M : selfAdjoint (Matrix (Fin n) (Fin n) K)) :
    ∀ x y,standardHermitian n (M.val.toLin' x) y=standardHermitian n x (M.val.toLin' y) := by
  intro x y
  rw [standardHermitian_apply,standardHermitian_apply]
  change star (M.val*ᵥx) ⬝ᵥ y=star x ⬝ᵥ (M.val*ᵥy)
  rw [Matrix.star_mulVec,←Matrix.dotProduct_mulVec]
  have hM : M.valᴴ=M.val := M.property
  rw [hM]

/-- Actual uniform standard-Hermitian operators and Hermitian matrices are in bijection. -/
def standardMatrixEquiv (n : ℕ) :
    SelfAdjointOperators (starRingAut : K ≃+* K) (standardHermitian (K:=K) n) ≃
      selfAdjoint (Matrix (Fin n) (Fin n) K) where
  toFun S := ⟨S.val.toMatrix',matrix_selfAdjoint S.val S.property⟩
  invFun M := ⟨M.val.toLin',operator_selfAdjoint M⟩
  left_inv S := Subtype.ext (Matrix.toLin'_toMatrix' S.val)
  right_inv M := Subtype.ext (LinearMap.toMatrix'_toLin' M.val)

theorem standardMatrixEquiv_charpoly (n : ℕ)
    (S : SelfAdjointOperators (starRingAut : K ≃+* K) (standardHermitian (K:=K) n)) :
    (standardMatrixEquiv n S).val.charpoly=S.val.charpoly := by
  change S.val.toMatrix'.charpoly=S.val.charpoly
  rw [←Matrix.charpoly_toLin',Matrix.toLin'_toMatrix']

/-- Every tested actual irreducible has nonzero constant coefficient; X never lies in the window. -/
theorem window_constant_ne_zero {F : Type*} [Field F] [Fintype F] {D L : ℕ}
    (hD : 2 ≤ D) (z : Window F D L) : (windowPolynomial z).coeff 0≠0 := by
  intro hz
  have he : (X:F[X])=windowPolynomial z := Polynomial.eq_of_monic_of_associated
    monic_X z.2.val.property.1 (irreducible_X.associated_of_dvd z.2.property (X_dvd_iff.mpr hz))
  have hd := congrArg Polynomial.natDegree he
  rw [natDegree_X] at hd
  change 1=z.2.val.val.natDegree at hd
  rw [z.2.val.property.2] at hd
  have hlo := (Finset.mem_Icc.mp z.1.property).1
  omega

/-- The audited sieve applies to the actual full matrix ensemble used by Gram transfer. -/
theorem matrix_spectral_failure_le
    (hcard : Nat.card K=Nat.card (fixedField (starRingAut : K ≃+* K))^2)
    (hstar : ∀ x : K,star x=x^Nat.card (fixedField (starRingAut : K ≃+* K)))
    (n b : ℕ) (hb : 1 ≤ b) (hbn : b ≤ n)
    (hlarge : (2:ℝ)^80*(1+Real.log (b:ℝ))^2 ≤ b) :
    let D := 4096*(Nat.ceil (Real.log (b:ℝ))+1)
    let L := b/(1024*(Nat.ceil (Real.log (b:ℝ))+1))
    density (fun H : selfAdjoint (Matrix (Fin n) (Fin n) K)=>
      NoPrimary (fun z : Window (fixedField (starRingAut : K ≃+* K)) D L=>
        (windowPolynomial z).map (algebraMap (fixedField (starRingAut : K ≃+* K)) K)) H.val) ≤
      (Real.exp 64+2)*(1+Real.log (b:ℝ))^2/b := by
  dsimp only
  let F := fixedField (starRingAut : K ≃+* K)
  let D := 4096*(Nat.ceil (Real.log (b:ℝ))+1)
  let L := b/(1024*(Nat.ceil (Real.log (b:ℝ))+1))
  let B := standardHermitian (K:=K) n
  have hnB : B.Nondegenerate := by
    have hl := standardHermitian_separating (K:=K) n
    exact ⟨hl,fun x hx=>hl x (fun y=>(standardHermitian_symm n).isRefl.eq_zero (hx y))⟩
  have hs := spectral_window_failure_le hcard hstar B (standardHermitian_symm n) hnB b hb (by simpa using hbn) hlarge
  have hc : Nat.card {S : SelfAdjointOperators (starRingAut : K ≃+* K) B //
      ∀ z : Window F D L,¬PrimaryEvent ((windowPolynomial z).map (algebraMap F K)) S.val}=
    Nat.card {H : selfAdjoint (Matrix (Fin n) (Fin n) K) //
      NoPrimary (fun z : Window F D L=>(windowPolynomial z).map (algebraMap F K)) H.val} := by
    apply Nat.card_congr
    apply (standardMatrixEquiv n).subtypeEquiv
    intro S
    simp only [NoPrimary,PrimaryEvent,standardMatrixEquiv_charpoly]
  have hfull := Nat.card_congr (standardMatrixEquiv (K:=K) n)
  change (Nat.card {S : SelfAdjointOperators (starRingAut : K ≃+* K) B //
      ∀ z : Window F D L,¬PrimaryEvent ((windowPolynomial z).map (algebraMap F K)) S.val}:ℝ)/
      Nat.card (SelfAdjointOperators (starRingAut : K ≃+* K) B) ≤ _ at hs
  rw [hc,hfull] at hs
  exact hs

/-- Literal tensor Gram spectral success, quantitatively, in every sorted unitary format. -/
theorem tensor_spectral_failure_le
    (hcard : Nat.card K=Nat.card (fixedField (starRingAut : K ≃+* K))^2)
    (hstar : ∀ x : K,star x=x^Nat.card (fixedField (starRingAut : K ≃+* K)))
    (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hbc : b ≤ c)
    (hlarge : (2:ℝ)^80*(1+Real.log (b:ℝ))^2 ≤ b) :
    let D := 4096*(Nat.ceil (Real.log (b:ℝ))+1)
    let L := b/(1024*(Nat.ceil (Real.log (b:ℝ))+1))
    density (fun A : Matrix (Fin c) (Fin a×Fin b) K=>
      NoPrimary (fun z : Window (fixedField (starRingAut : K ≃+* K)) D L=>
        (windowPolynomial z).map (algebraMap (fixedField (starRingAut : K ≃+* K)) K)) (A*Aᴴ)) ≤
      Real.sqrt ((5/2:ℝ)*(Real.exp 64+2))*(1+Real.log (b:ℝ))/Real.sqrt (b:ℝ) := by
  dsimp only
  let F := fixedField (starRingAut : K ≃+* K)
  letI : Fintype F := Fintype.ofFinite _
  let D := 4096*(Nat.ceil (Real.log (b:ℝ))+1)
  let L := b/(1024*(Nat.ceil (Real.log (b:ℝ))+1))
  let p (z : Window F D L) := (windowPolynomial z).map (algebraMap F K)
  have hp (z : Window F D L) : (p z).coeff 0≠0 := by
    rw [Polynomial.coeff_map,_root_.map_ne_zero]
    exact window_constant_ne_zero (by dsimp only [D]; omega) z
  have ht := hermitian_tensor_primary_failure_le (F:=F) hcard hstar a b c p hp
  have hs := matrix_spectral_failure_le hcard hstar (min c (a*b)) b hb
    (median_le_tested_dimension a b c ha hbc) hlarge
  have hs' := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 5/2))
  have hh := ht.trans hs'
  have hbR : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hl : 0 ≤ 1+Real.log (b:ℝ) := by linarith [Real.log_nonneg hbR]
  have heq : Real.sqrt ((5/2:ℝ)*((Real.exp 64+2)*(1+Real.log (b:ℝ))^2/b))=
      Real.sqrt ((5/2:ℝ)*(Real.exp 64+2))*(1+Real.log (b:ℝ))/Real.sqrt (b:ℝ) := by
    have hrad : (5/2:ℝ)*((Real.exp 64+2)*(1+Real.log (b:ℝ))^2/b)=
        ((5/2:ℝ)*(Real.exp 64+2))*(1+Real.log (b:ℝ))^2/b := by ring
    rw [hrad,Real.sqrt_div,Real.sqrt_mul (by positivity),Real.sqrt_sq_eq_abs,abs_of_nonneg hl] <;> positivity
  rw [heq] at hh
  exact hh
end
end Mathproof.Problem18HermitianSpectralMatrix20261001
end

-- Module 567/1686: Mathproof.Meta.Problem18IntrinsicPrimarySplit20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
namespace Mathproof.Problem18IntrinsicPrimarySplit20261001
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Polynomial
open Mathproof.Problem18PrimaryRestrictionBoundary20260930
open Mathproof.Problem18PrimaryNonzeroBoundary20260930
open Mathproof.Problem18PrimaryKernelCharpoly20260930
open Mathproof.Meta.Problem18SpectralBlocks20260930
open Mathproof.Meta.Problem18SpectralDecomposition20260930
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Both actual coprime characteristic kernels are regular; no complement model is postulated. -/
theorem primary_restrictions_nondegenerate
    (B : LinearMap.BilinForm K V) (hB : B.IsSymm) (hn : B.Nondegenerate)
    (S : Module.End K V) (hS : ∀ x y,B (S x) y=B x (S y))
    (f g : K[X]) (hc : IsCoprime f g) (hχ : S.charpoly=f*g) :
    (B.restrict (LinearMap.ker (aeval S f))).Nondegenerate ∧
      (B.restrict (LinearMap.ker (aeval S g))).Nondegenerate := by
  have h := bilinear_primarySpaces_nondegenerate_of_charpoly_eq_mul hB.isRefl hn hS hc 1 1
    (by simpa only [pow_one] using hχ)
  change (B.domRestrict₁₂ (LinearMap.ker (aeval S (f^1))) (LinearMap.ker (aeval S (f^1)))).Nondegenerate ∧
    (B.domRestrict₁₂ (LinearMap.ker (aeval S (g^1))) (LinearMap.ker (aeval S (g^1)))).Nondegenerate at h
  rw [pow_one,pow_one] at h
  exact h

/-- The actual primary splitting simultaneously transports the operator and its form. -/
theorem exists_intrinsic_primary_coordinates
    (B : LinearMap.BilinForm K V) (hB : B.IsSymm) (hn : B.Nondegenerate)
    (S : Module.End K V) (hS : ∀ x y,B (S x) y=B x (S y))
    (f g : K[X]) (hf : f.Monic) (hg : g.Monic) (hc : IsCoprime f g)
    (hχ : S.charpoly=f*g) :
    ∃ e : (LinearMap.ker (aeval S f) × LinearMap.ker (aeval S g)) ≃ₗ[K] V,
      (∀ x y,B (e x) (e y)=B x.1.val y.1.val+B x.2.val y.2.val) ∧
      (∀ x,e ((S.restrict (primary_kernel_invariant S f)) x.1,
          (S.restrict (primary_kernel_invariant S g)) x.2)=S (e x)) ∧
      (S.restrict (primary_kernel_invariant S f)).charpoly=f ∧
      (S.restrict (primary_kernel_invariant S g)).charpoly=g ∧
      (B.restrict (LinearMap.ker (aeval S f))).Nondegenerate ∧
      (B.restrict (LinearMap.ker (aeval S g))).Nondegenerate := by
  let e := Submodule.prodEquivOfIsCompl (LinearMap.ker (aeval S f))
    (LinearMap.ker (aeval S g)) (isCompl_primarySpaces_of_charpoly_eq_mul hc hχ)
  refine ⟨e,?_,?_,coprime_primary_charpoly S f g hf hg hc hχ,
    coprime_primary_charpoly S g f hg hf hc.symm (hχ.trans (mul_comm f g)),
    primary_restrictions_nondegenerate B hB hn S hS f g hc hχ⟩
  · intro x y
    change B (x.1.val+x.2.val) (y.1.val+y.2.val)=_
    have hfg : B x.1.val y.2.val=0 := coprime_kernels_pairing_eq_zero hS hc x.1.property y.2.property
    have hgf : B x.2.val y.1.val=0 := coprime_kernels_pairing_eq_zero hS hc.symm x.2.property y.1.property
    simp only [map_add,LinearMap.add_apply,hfg,hgf,add_zero,zero_add]
  · intro x
    change S x.1.val+S x.2.val=S (x.1.val+x.2.val)
    exact (S.map_add _ _).symm
end
end Mathproof.Problem18IntrinsicPrimarySplit20261001
end

-- Module 568/1686: Mathproof.Meta.Problem18OrdinaryIntrinsicMarking20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
namespace Mathproof.Problem18OrdinaryIntrinsicMarking20261001
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical Polynomial Module
open Mathproof.Problem18FormEmbeddingFiber20260930
open Mathproof.Problem18SelfAdjointBlockCount20260930
open Mathproof.Problem18MarkedPrimaryCount20260930
open Mathproof.Problem18MarkedSpectralFiber20260930
open Mathproof.Problem18SpectralForgetCoordinates20260930
open Mathproof.Problem18SpectralMarkedRange20260930
open Mathproof.Problem18PrimaryRestrictionBoundary20260930
open Mathproof.Problem18PrimaryKernelCharpoly20260930
open Mathproof.Meta.Problem18SpectralDecomposition20260930
open Mathproof.Meta.Problem18SpectralBlocks20260930
variable {K V W Z : Type*} [Field K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]

/-- The source form is recovered on the literal primary kernel of an actual
conjugated block operator, with an explicit coordinate equivalence. -/
theorem conjugate_kernel_coordinates
    (B : LinearMap.BilinForm K V) (C : LinearMap.BilinForm K W)
    (H : LinearMap.BilinForm K Z) (e : (V×W) ≃ₗ[K] Z)
    (he : ∀ x y,H (e x) (e y)=B x.1 y.1+C x.2 y.2)
    (R : Module.End K V) (D : Module.End K W) (hc : IsCoprime R.charpoly D.charpoly) :
    ∃ j : V ≃ₗ[K] LinearMap.ker (aeval (e.conj (R.prodMap D)) R.charpoly),
      ∀ x y,H (j x).val (j y).val=B x y := by
  let f := e.toLinearMap.comp (LinearMap.inl K V W)
  have hf : Function.Injective f := by
    intro x y h
    have hh := e.injective h
    exact congrArg Prod.fst hh
  have hr : LinearMap.range f=LinearMap.ker (aeval (e.conj (R.prodMap D)) R.charpoly) :=
    (conjugate_primary_kernel R D e hc).symm
  let j := (LinearEquiv.ofInjective f hf).trans (LinearEquiv.ofEq _ _ hr)
  refine ⟨j,?_⟩
  intro x y
  change H (e (x,0)) (e (y,0))=B x y
  simpa only [map_zero,add_zero] using he (x,0) (y,0)

/-- Actual isometries to both coprime kernels assemble to an actual spectral
marking. No transitivity or form-class coverage premise is used here. -/
theorem marking_of_kernel_coordinates
    (B : LinearMap.BilinForm K V) (C : LinearMap.BilinForm K W)
    (T : SelfAdjointOperators (RingEquiv.refl K) (sumForm (RingEquiv.refl K) B C))
    (p q : K[X]) (hp : p.Monic) (hq : q.Monic) (hc : IsCoprime p q)
    (hχ : T.val.charpoly=p*q)
    (e : V ≃ₗ[K] LinearMap.ker (aeval T.val p))
    (k : W ≃ₗ[K] LinearMap.ker (aeval T.val q))
    (he : ∀ x y,(sumForm (RingEquiv.refl K) B C) (e x).val (e y).val=B x y)
    (hk : ∀ x y,(sumForm (RingEquiv.refl K) B C) (k x).val (k y).val=C x y) :
    Nonempty (SpectralMarkings (RingEquiv.refl K) B C p T) := by
  let H := sumForm (RingEquiv.refl K) B C
  let U := LinearMap.ker (aeval T.val p)
  let Z := LinearMap.ker (aeval T.val q)
  let E := Submodule.prodEquivOfIsCompl U Z (isCompl_primarySpaces_of_charpoly_eq_mul hc hχ)
  have hE (x y : U×Z) : H (E x) (E y)=H x.1.val y.1.val+H x.2.val y.2.val := by
    change H (x.1.val+x.2.val) (y.1.val+y.2.val)=_
    have hfg : H x.1.val y.2.val=0 := coprime_kernels_pairing_eq_zero T.property hc x.1.property y.2.property
    have hgf : H x.2.val y.1.val=0 := coprime_kernels_pairing_eq_zero T.property hc.symm x.2.property y.1.property
    simp only [map_add,LinearMap.add_apply,hfg,hgf,add_zero,zero_add]
  let Q : Isometries (RingEquiv.refl K) H := ⟨(e.prodCongr k).trans E,by
    intro x y
    rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,hE]
    exact congrArg₂ (·+·) (he x.1 y.1) (hk x.2 y.2)⟩
  let R := T.val.restrict (primary_kernel_invariant T.val p)
  let S : SelfAdjointOperators (RingEquiv.refl K) B := ⟨e.symm.conj R,by
    intro x y
    rw [←he,←he]
    change H (e (e.symm (R (e x)))).val (e y).val=H (e x).val (e (e.symm (R (e y)))).val
    rw [e.apply_symm_apply,e.apply_symm_apply]
    exact T.property (e x).val (e y).val⟩
  let j := restrictionToOrbit (RingEquiv.refl K) B C Q
  refine ⟨⟨j,⟨S,?_,?_⟩⟩⟩
  · change (e.symm.conj R).charpoly=p
    rw [LinearEquiv.charpoly_conj]
    exact coprime_primary_charpoly T.val p q hp hq hc hχ
  · intro x
    have hj (z : V) : j.val z=(e z).val := by
      change E (e z,k 0)=(e z).val
      rw [map_zero]
      change (e z).val+0=(e z).val
      exact add_zero _
    rw [hj,hj]
    change T.val (e x).val=(e (e.symm (R (e x)))).val
    rw [e.apply_symm_apply]
    rfl

/-- A genuine marking constructs both actual primary and complementary form
coordinates; the complementary type is retained rather than discarded. -/
theorem kernel_coordinates_of_marking
    (B : LinearMap.BilinForm K V) (C : LinearMap.BilinForm K W) (hB : B.SeparatingLeft)
    (T : SelfAdjointOperators (RingEquiv.refl K) (sumForm (RingEquiv.refl K) B C))
    (p : K[X]) (hc : IsCoprime p (T.val.charpoly/p))
    (M : SpectralMarkings (RingEquiv.refl K) B C p T) :
    (∃ e : V ≃ₗ[K] LinearMap.ker (aeval T.val p),
      ∀ x y,(sumForm (RingEquiv.refl K) B C) (e x).val (e y).val=B x y) ∧
    (∃ k : W ≃ₗ[K] LinearMap.ker (aeval T.val (T.val.charpoly/p)),
      ∀ x y,(sumForm (RingEquiv.refl K) B C) (k x).val (k y).val=C x y) := by
  let σ := RingEquiv.refl K
  let Q : Isometries σ (sumForm σ B C) := Classical.choose M.1.property
  let N : MarkedFiber σ B C M.2.val M.1.val := ⟨T,M.2.property.2⟩
  let D := markedFiberEquiv σ B C hB M.2.val M.1 N
  have hT : T.val=Q.val.conj (M.2.val.val.prodMap D.val) := by
    have hh := congrArg (fun U : MarkedFiber σ B C M.2.val M.1.val=>U.val.val)
      ((markedFiberEquiv σ B C hB M.2.val M.1).symm_apply_apply N)
    exact hh.symm
  have hD : T.val.charpoly/p=D.val.charpoly := by
    rw [markedFiber_charpoly σ B C hB M.2.val M.1 N,M.2.property.1,
      mul_div_cancel_left₀ _ (M.2.property.1 ▸ M.2.val.val.charpoly_monic.ne_zero)]
  have hcop : IsCoprime M.2.val.val.charpoly D.val.charpoly := by
    rw [M.2.property.1,←hD]
    exact hc
  constructor
  · obtain ⟨j,hj⟩ := conjugate_kernel_coordinates B C (sumForm σ B C) Q.val Q.property
      M.2.val.val D.val hcop
    have hk : LinearMap.ker (aeval (Q.val.conj (M.2.val.val.prodMap D.val)) M.2.val.val.charpoly)=
        LinearMap.ker (aeval T.val p) :=
      congrArg LinearMap.ker (congrArg₂ (fun (R : Module.End K (V×W)) (f : K[X])=>aeval R f)
        hT.symm M.2.property.1)
    refine ⟨j.trans (LinearEquiv.ofEq _ _ hk),fun x y=>?_⟩
    simpa only [LinearEquiv.trans_apply,LinearEquiv.coe_ofEq_apply] using hj x y
  · let Q' := (LinearEquiv.prodComm K W V).trans Q.val
    have hQ' (x y : W×V) : (sumForm σ B C) (Q' x) (Q' y)=C x.1 y.1+B x.2 y.2 := by
      change (sumForm σ B C) (Q.val (x.2,x.1)) (Q.val (y.2,y.1))=_
      rw [Q.property,sumForm_apply,add_comm]
    have hT' : Q'.conj (D.val.prodMap M.2.val.val)=T.val := by
      calc
        _=Q.val.conj (M.2.val.val.prodMap D.val) := by apply LinearMap.ext; intro x; rfl
        _=T.val := hT.symm
    obtain ⟨j,hj⟩ := conjugate_kernel_coordinates C B (sumForm σ B C) Q' hQ' D.val M.2.val.val hcop.symm
    have hk : LinearMap.ker (aeval (Q'.conj (D.val.prodMap M.2.val.val)) D.val.charpoly)=
        LinearMap.ker (aeval T.val (T.val.charpoly/p)) :=
      congrArg LinearMap.ker (congrArg₂ (fun (R : Module.End K (V×W)) (f : K[X])=>aeval R f)
        hT' hD.symm)
    refine ⟨j.trans (LinearEquiv.ofEq _ _ hk),fun x y=>?_⟩
    simpa only [LinearEquiv.trans_apply,LinearEquiv.coe_ofEq_apply] using hj x y
end
end Mathproof.Problem18OrdinaryIntrinsicMarking20261001
end

-- Module 569/1686: Mathproof.Meta.Problem18OrdinaryJointCount20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
namespace Mathproof.Problem18OrdinaryJointCount20260930
noncomputable section
open Classical Polynomial
open scoped BigOperators
open Mathproof.Problem18FormEmbeddingFiber20260930
open Mathproof.Problem18SelfAdjointBlockCount20260930
open Mathproof.Problem18SpectralJointCount20260930
open Mathproof.Problem18SquarefreeClassicalCount20260930
variable {K V W ι : Type*} [Field K] [Fintype K] [Fintype ι] [Nonempty ι]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  (g : ι → K[X]) [∀ i,Fact (Irreducible (g i))]
set_option backward.isDefEq.respectTransparency false

noncomputable def sourceOperatorsEquiv (B : LinearMap.BilinForm K V) :
    SourceOperators (RingEquiv.refl K) B (∏ i,g i) ≃
      Mathproof.Problem18SquarefreeOperatorCount20260930.Operators g B where
  toFun S := ⟨S.val.val,S.property,S.val.property⟩
  invFun S := ⟨⟨S.val,S.property.2⟩,S.property.1⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private theorem isometries_pos_m0568 [Finite V] (B : LinearMap.BilinForm K V) :
    0<Nat.card (Isometries (RingEquiv.refl K) B) := by
  letI : Nonempty (Isometries (RingEquiv.refl K) B) := ⟨⟨LinearEquiv.refl K V,fun _ _ => rfl⟩⟩
  letI : Finite (V ≃ₗ[K] V) := Finite.of_injective
    (fun e : V ≃ₗ[K] V => (e : V → V)) DFunLike.coe_injective
  exact Nat.card_pos

/-- Actual ordinary symmetric joint-primary count over an odd finite field. -/
theorem odd_joint_operator_card (hodd : ringChar K≠2)
    (hm : ∀ i,(g i).Monic) (hcop : Pairwise (fun i j => IsCoprime (g i) (g j)))
    (B : LinearMap.BilinForm K V) (C : LinearMap.BilinForm K W)
    (hB : B.IsSymm) (hnB : B.Nondegenerate)
    (hdim : Module.finrank K V=∑ i,(g i).natDegree) :
    Nat.card (JointOperators (RingEquiv.refl K) B C (∏ i,g i))*2*
        Nat.card (Isometries (RingEquiv.refl K) C)=
      Nat.card (Isometries (RingEquiv.refl K) (sumForm (RingEquiv.refl K) B C))*
        Nat.card {D : SelfAdjointOperators (RingEquiv.refl K) C // IsCoprime (∏ i,g i) D.val.charpoly} := by
  letI : Finite V := Finite.of_injective (Module.finBasis K V).equivFun
    (Module.finBasis K V).equivFun.injective
  letI : Finite W := Finite.of_injective (Module.finBasis K W).equivFun
    (Module.finBasis K W).equivFun.injective
  have hc := odd_squarefree_operator_card g hodd hm hcop B hB hnB hdim
  rw [← Nat.card_congr (sourceOperatorsEquiv g B)] at hc
  change Nat.card (SourceOperators (RingEquiv.refl K) B (∏ i,g i))*2=
    Nat.card (Isometries (RingEquiv.refl K) B) at hc
  have h := joint_operator_card_identity (RingEquiv.refl K) B C hnB (∏ i,g i)
  apply Nat.eq_of_mul_eq_mul_right (isometries_pos_m0568 B)
  calc
    _ = (Nat.card (JointOperators (RingEquiv.refl K) B C (∏ i,g i))*
      Nat.card (Isometries (RingEquiv.refl K) B)*Nat.card (Isometries (RingEquiv.refl K) C))*2 := by ring
    _ = _ := by rw [h,← hc]; ring

/-- Characteristic-two nonalternating primary blocks retain the actual possibly alternating complement. -/
theorem charTwo_joint_operator_card [CharP K 2]
    (hm : ∀ i,(g i).Monic) (hcop : Pairwise (fun i j => IsCoprime (g i) (g j)))
    (B : LinearMap.BilinForm K V) (C : LinearMap.BilinForm K W)
    (hB : B.IsSymm) (hnB : B.Nondegenerate) (haB : ¬B.IsAlt)
    (hdim : Module.finrank K V=∑ i,(g i).natDegree) :
    Nat.card (JointOperators (RingEquiv.refl K) B C (∏ i,g i))*
        Nat.card (Isometries (RingEquiv.refl K) C)=
      Nat.card (Isometries (RingEquiv.refl K) (sumForm (RingEquiv.refl K) B C))*
        Nat.card {D : SelfAdjointOperators (RingEquiv.refl K) C // IsCoprime (∏ i,g i) D.val.charpoly} := by
  letI : Finite V := Finite.of_injective (Module.finBasis K V).equivFun
    (Module.finBasis K V).equivFun.injective
  letI : Finite W := Finite.of_injective (Module.finBasis K W).equivFun
    (Module.finBasis K W).equivFun.injective
  have hc := charTwo_squarefree_operator_card g hm hcop B hB hnB haB hdim
  rw [← Nat.card_congr (sourceOperatorsEquiv g B)] at hc
  change Nat.card (SourceOperators (RingEquiv.refl K) B (∏ i,g i))=
    Nat.card (Isometries (RingEquiv.refl K) B) at hc
  have h := joint_operator_card_identity (RingEquiv.refl K) B C hnB (∏ i,g i)
  rw [hc] at h
  apply Nat.eq_of_mul_eq_mul_right (isometries_pos_m0568 B)
  calc
    _ = Nat.card (JointOperators (RingEquiv.refl K) B C (∏ i,g i))*
      Nat.card (Isometries (RingEquiv.refl K) B)*Nat.card (Isometries (RingEquiv.refl K) C) := by ring
    _ = _ := by rw [h]; ring
end
end Mathproof.Problem18OrdinaryJointCount20260930
end

-- Module 570/1686: Mathproof.Meta.Problem18OrdinaryClassJointCount20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
namespace Mathproof.Problem18OrdinaryClassJointCount20261001
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical Polynomial Module
open scoped BigOperators
open Mathproof.Problem18FormEmbeddingFiber20260930
open Mathproof.Problem18SelfAdjointBlockCount20260930
open Mathproof.Problem18MarkedPrimaryCount20260930
open Mathproof.Problem18MarkedSpectralFiber20260930
open Mathproof.Problem18SpectralForgetCoordinates20260930
open Mathproof.Problem18SpectralJointCount20260930
open Mathproof.Problem18OrdinaryIntrinsicMarking20261001
variable {K V W : Type*} [Field K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- The unmarked actual kernel event retains the two actual form types. -/
def KernelEvent (B : LinearMap.BilinForm K V) (C : LinearMap.BilinForm K W) (p : K[X])
    (T : SelfAdjointOperators (RingEquiv.refl K) (sumForm (RingEquiv.refl K) B C)) : Prop :=
  p ∣ T.val.charpoly ∧ IsCoprime p (T.val.charpoly/p) ∧
    (∃ e : V ≃ₗ[K] LinearMap.ker (aeval T.val p),
      ∀ x y,(sumForm (RingEquiv.refl K) B C) (e x).val (e y).val=B x y) ∧
    (∃ k : W ≃ₗ[K] LinearMap.ker (aeval T.val (T.val.charpoly/p)),
      ∀ x y,(sumForm (RingEquiv.refl K) B C) (k x).val (k y).val=C x y)

abbrev KernelOperators (B : LinearMap.BilinForm K V) (C : LinearMap.BilinForm K W) (p : K[X]) :=
  {T : SelfAdjointOperators (RingEquiv.refl K) (sumForm (RingEquiv.refl K) B C) // KernelEvent B C p T}

/-- Actual primary-kernel coordinates and actual spectral markings define the
same unmarked event; the marking is constructed, not assumed. -/
theorem kernel_event_iff (B : LinearMap.BilinForm K V) (C : LinearMap.BilinForm K W)
    (hB : B.SeparatingLeft) (p : K[X]) (hp : p.Monic)
    (T : SelfAdjointOperators (RingEquiv.refl K) (sumForm (RingEquiv.refl K) B C)) :
    KernelEvent B C p T ↔
      IsCoprime p (T.val.charpoly/p) ∧ Nonempty (SpectralMarkings (RingEquiv.refl K) B C p T) := by
  constructor
  · rintro ⟨hd,hc,⟨e,he⟩,⟨k,hk⟩⟩
    have hχ : T.val.charpoly=p*(T.val.charpoly/p) :=
      (EuclideanDomain.mul_div_cancel' hp.ne_zero hd).symm
    have hq : (T.val.charpoly/p).Monic := hp.of_mul_monic_left (hχ ▸ T.val.charpoly_monic)
    exact ⟨hc,marking_of_kernel_coordinates B C T p (T.val.charpoly/p) hp hq hc hχ e k he hk⟩
  · rintro ⟨hc,⟨M⟩⟩
    have hcoords := kernel_coordinates_of_marking B C hB T p hc M
    let N : MarkedFiber (RingEquiv.refl K) B C M.2.val M.1.val := ⟨T,M.2.property.2⟩
    have hχ := markedFiber_charpoly (RingEquiv.refl K) B C hB M.2.val M.1 N
    rw [M.2.property.1] at hχ
    exact ⟨⟨_,hχ⟩,hc,hcoords⟩

noncomputable def kernelOperatorsEquiv (B : LinearMap.BilinForm K V) (C : LinearMap.BilinForm K W)
    (hB : B.SeparatingLeft) (p : K[X]) (hp : p.Monic) :
    KernelOperators B C p ≃ JointOperators (RingEquiv.refl K) B C p :=
  Equiv.subtypeEquivRight (kernel_event_iff B C hB p hp)

/-- Exact ordinary odd-field joint weight for the actual unmarked kernel event. -/
theorem odd_kernel_event_card [Fintype K] {ι : Type*} [Fintype ι] [Nonempty ι]
    (g : ι → K[X]) [∀ i,Fact (Irreducible (g i))] (hodd : ringChar K ≠ 2)
    (hm : ∀ i,(g i).Monic) (hcop : Pairwise (fun i j => IsCoprime (g i) (g j)))
    (B : LinearMap.BilinForm K V) (C : LinearMap.BilinForm K W)
    (hB : B.IsSymm) (hnB : B.Nondegenerate)
    (hdim : Module.finrank K V=∑ i,(g i).natDegree) :
    Nat.card (KernelOperators B C (∏ i,g i))*2*Nat.card (Isometries (RingEquiv.refl K) C)=
      Nat.card (Isometries (RingEquiv.refl K) (sumForm (RingEquiv.refl K) B C))*
        Nat.card {D : SelfAdjointOperators (RingEquiv.refl K) C // IsCoprime (∏ i,g i) D.val.charpoly} := by
  have hp : (∏ i,g i).Monic := Polynomial.monic_prod_of_monic _ _ (fun i _=>hm i)
  rw [Nat.card_congr (kernelOperatorsEquiv B C hnB.1 (∏ i,g i) hp)]
  exact Mathproof.Problem18OrdinaryJointCount20260930.odd_joint_operator_card g hodd hm hcop B C hB hnB hdim

/-- Exact characteristic-two weight, including a genuinely alternating complement. -/
theorem charTwo_kernel_event_card [Fintype K] [CharP K 2]
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (g : ι → K[X]) [∀ i,Fact (Irreducible (g i))]
    (hm : ∀ i,(g i).Monic) (hcop : Pairwise (fun i j => IsCoprime (g i) (g j)))
    (B : LinearMap.BilinForm K V) (C : LinearMap.BilinForm K W)
    (hB : B.IsSymm) (hnB : B.Nondegenerate) (haB : ¬B.IsAlt)
    (hdim : Module.finrank K V=∑ i,(g i).natDegree) :
    Nat.card (KernelOperators B C (∏ i,g i))*Nat.card (Isometries (RingEquiv.refl K) C)=
      Nat.card (Isometries (RingEquiv.refl K) (sumForm (RingEquiv.refl K) B C))*
        Nat.card {D : SelfAdjointOperators (RingEquiv.refl K) C // IsCoprime (∏ i,g i) D.val.charpoly} := by
  have hp : (∏ i,g i).Monic := Polynomial.monic_prod_of_monic _ _ (fun i _=>hm i)
  rw [Nat.card_congr (kernelOperatorsEquiv B C hnB.1 (∏ i,g i) hp)]
  exact Mathproof.Problem18OrdinaryJointCount20260930.charTwo_joint_operator_card g hm hcop B C hB hnB haB hdim
/-- Actual positive-dimensional squarefree primary events force a nonalternating
source in characteristic two; this removes no actual event from the type sum. -/
theorem charTwo_event_source_not_alternating [Fintype K] [CharP K 2] [Nontrivial V]
    (B : LinearMap.BilinForm K V) (C : LinearMap.BilinForm K W)
    (hB : B.IsSymm) (hnB : B.Nondegenerate) (p : K[X]) (hp : p.Monic) (hs : Squarefree p)
    (T : SelfAdjointOperators (RingEquiv.refl K) (sumForm (RingEquiv.refl K) B C))
    (hT : KernelEvent B C p T) : ¬B.IsAlt := by
  letI : Finite V := Finite.of_injective (Module.finBasis K V).equivFun (Module.finBasis K V).equivFun.injective
  obtain ⟨_,⟨M⟩⟩ := (kernel_event_iff B C hnB.1 p hp T).mp hT
  apply Mathproof.Problem18GramEmbeddingCard20260930.squarefree_balanced_not_alternating
    B hB hnB M.2.val.val M.2.val.property
  rwa [M.2.property.1]

end
end Mathproof.Problem18OrdinaryClassJointCount20261001
end

-- Module 571/1686: Mathproof.Meta.Problem18AtlasDeterminantProduct20261001
/-
Square classes of a field and the determinant (discriminant) class of a nondegenerate
bilinear form, with its multiplicativity under orthogonal decomposition.

Clean-room module: declaration statements match the interface of
`Mathproof.Meta.Problem18AtlasDeterminantProduct20261001` (namespace kept so that a content
swap is transparent to downstream modules); all proofs written from Mathlib only.
-/
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18AtlasDeterminantProduct20261001

section SquareClasses
variable (F : Type*) [Field F]

/-- The subgroup of squares in `Fˣ`. -/
def squareUnits : Subgroup Fˣ := (powMonoidHom 2 : Fˣ →* Fˣ).range

/-- The square-class group `Fˣ / (Fˣ)²`. -/
abbrev SquareClass := Fˣ ⧸ squareUnits F

/-- The projection onto square classes. -/
def squareClass : Fˣ →* SquareClass F := QuotientGroup.mk' (squareUnits F)

theorem squareClass_eq_one (a : Fˣ) : squareClass F a = 1 ↔ ∃ b : Fˣ, b^2 = a := by
  change (QuotientGroup.mk' (squareUnits F)) a = 1 ↔ _
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  simp only [squareUnits, MonoidHom.mem_range, powMonoidHom_apply]

end SquareClasses

section Gram
variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
  [Fintype ι] [DecidableEq ι]
variable (B : LinearMap.BilinForm F V) (hB : B.Nondegenerate)

/-- The Gram determinant of `B` in the basis `b`, as a unit. -/
def gramUnit (b : Module.Basis ι F V) : Fˣ :=
  Units.mk0 (LinearMap.BilinForm.toMatrix b B).det
    ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hB)

/-- The determinant class of `B`, computed in the basis `b`. -/
def determinantClass (b : Module.Basis ι F V) : SquareClass F :=
  squareClass F (gramUnit B hB b)

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem determinantClass_reindex (b : Module.Basis ι F V) (e : ι ≃ κ) :
    determinantClass B hB (b.reindex e) = determinantClass B hB b := by
  unfold determinantClass
  congr 1
  apply Units.ext
  simp only [gramUnit, Units.val_mk0]
  have hm : LinearMap.BilinForm.toMatrix (b.reindex e) B =
      Matrix.reindex e e (LinearMap.BilinForm.toMatrix b B) := by
    ext i j
    simp [LinearMap.BilinForm.toMatrix_apply, Module.Basis.reindex_apply]
  rw [hm, Matrix.det_reindex_self]

end Gram

section Product
variable {F V ι κ μ : Type*} [Field F] [AddCommGroup V] [Module F V]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]

end Product

end Mathproof.Problem18AtlasDeterminantProduct20261001
end
end

-- Module 572/1686: Mathproof.Meta.Problem18DeterminantClassIsometry20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
namespace Mathproof.Problem18DeterminantClassIsometry20261001
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Mathproof.Problem18AtlasDeterminantProduct20261001
variable {K : Type*} [Field K]

/-- Equality in the actual determinant-class quotient is exactly the scalar square-ratio condition. -/
theorem squareClass_eq_iff_isSquare_ratio (a b : Kˣ) :
    squareClass K a=squareClass K b ↔ IsSquare ((a:K)/(b:K)) := by
  constructor
  · intro he
    have hh : squareClass K (a/b)=1 := by rw [map_div,he,div_self']
    obtain ⟨u,hu⟩ := (squareClass_eq_one K (a/b)).mp hh
    refine ⟨(u:K),?_⟩
    simpa only [Units.val_div_eq_div_val,Units.val_pow_eq_pow_val,Units.val_mul,pow_two] using (congrArg Units.val hu).symm
  · intro hh
    obtain ⟨s,hs⟩ := hh.exists_sq
    have hs0 : s≠0 := by
      intro hz
      apply div_ne_zero a.ne_zero b.ne_zero
      simpa only [hz,zero_pow (by decide : 2≠0)] using hs
    let u : Kˣ := Units.mk0 s hs0
    have hu : u^2=a/b := by
      apply Units.ext
      simp only [Units.val_pow_eq_pow_val,Units.val_div_eq_div_val]
      change s^2=(a:K)/(b:K)
      exact hs.symm
    have he := (squareClass_eq_one K (a/b)).mpr ⟨u,hu⟩
    rw [map_div] at he
    exact div_eq_one.mp he

/-- Actual odd-field form isometry is precisely equality of the intrinsic determinant classes. -/
theorem determinantClass_eq_iff_isometry [Fintype K]
    {V W : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (hodd : ringChar K≠2) {n : ℕ}
    (C : LinearMap.BilinForm K V) (B : LinearMap.BilinForm K W)
    (bC : Module.Basis (Fin n) K V) (bB : Module.Basis (Fin n) K W)
    (hsC : C.IsSymm) (hsB : B.IsSymm) (hnC : C.Nondegenerate) (hnB : B.Nondegenerate) :
    determinantClass C hnC bC=determinantClass B hnB bB ↔
      ∃ e : V ≃ₗ[K] W,∀ x y,B (e x) (e y)=C x y := by
  rw [Mathproof.Problem18OddFormDeterminantIsometry20260930.isometry_iff_square_determinant_ratio
    hodd C B bC bB hsC hsB hnC hnB]
  exact squareClass_eq_iff_isSquare_ratio (gramUnit C hnC bC) (gramUnit B hnB bB)
end
end Mathproof.Problem18DeterminantClassIsometry20261001
end

-- Module 573/1686: Mathproof.Meta.Problem18AtlasSquareClassCard20261001
/-
Cardinality of the square-class group of a finite field: it has one element in
characteristic two and two elements otherwise.

Clean-room module: declaration statements match the interface of
`Mathproof.Meta.Problem18AtlasSquareClassCard20261001` (namespace kept so that a content
swap is transparent to downstream modules); all proofs written from Mathlib only.
NOTE for the content swap: the import below names the clean-room determinant module;
in the swapped original file it must name `Mathproof.Meta.Problem18AtlasDeterminantProduct20261001`.
-/
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical
namespace Mathproof.Problem18AtlasSquareClassCard20261001
open Mathproof.Problem18AtlasDeterminantProduct20261001

variable {F : Type*} [Field F]

theorem sq_eq_one_iff_mem_signs (a : F) : a ^ 2 = 1 ↔ a ∈ ({1, -1} : Finset F) := by
  rw [Finset.mem_insert, Finset.mem_singleton]
  rw [sq]
  exact mul_self_eq_one_iff

/-- The scalars squaring to one are exactly the elements of `{1, -1}`. -/
def squareOneEquivSigns : {a : F // a ^ 2 = 1} ≃ (↑({1, -1} : Finset F) : Type _) where
  toFun a := ⟨a.1, (sq_eq_one_iff_mem_signs a.1).1 a.2⟩
  invFun a := ⟨a.1, (sq_eq_one_iff_mem_signs a.1).2 a.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

private theorem one_eq_neg_one_iff : (1 : F) = -1 ↔ (2 : F) = 0 := by
  rw [eq_neg_iff_add_eq_zero, one_add_one_eq_two]

theorem card_squareOne : Nat.card {a : F // a ^ 2 = 1} = if (2 : F) = 0 then 1 else 2 := by
  rw [Nat.card_congr (squareOneEquivSigns (F := F)), Nat.card_eq_fintype_card,
    Fintype.card_coe]
  split_ifs with h2
  · have h1 : (1 : F) = -1 := one_eq_neg_one_iff.2 h2
    rw [← h1]
    simp
  · have h1 : (1 : F) ≠ -1 := fun h => h2 (one_eq_neg_one_iff.1 h)
    exact Finset.card_pair h1

/-- Units of order dividing two are the same as scalars squaring to one. -/
def squareOneUnitsEquiv : rootsOfUnity 2 F ≃ {a : F // a^2 = 1} where
  toFun a := ⟨(a.1 : F), (mem_rootsOfUnity' 2 a.1).1 a.2⟩
  invFun a :=
    ⟨Units.mk0 a.1 (by
        intro h0
        have h := a.2
        rw [h0] at h
        norm_num at h),
      (mem_rootsOfUnity' 2 _).2 a.2⟩
  left_inv a := Subtype.ext (Units.ext rfl)
  right_inv a := Subtype.ext rfl

theorem card_squareOneUnits : Nat.card (rootsOfUnity 2 F) = if (2 : F) = 0 then 1 else 2 := by
  rw [Nat.card_congr (squareOneUnitsEquiv (F := F)), card_squareOne]

variable (F)

theorem card_squareClass [Finite F] : Nat.card (SquareClass F) = if (2 : F) = 0 then 1 else 2 := by
  rw [← card_squareOneUnits (F := F)]
  let f : Fˣ →* Fˣ := powMonoidHom 2
  have h1 : Nat.card (squareUnits F) * (squareUnits F).index = Nat.card Fˣ :=
    (squareUnits F).card_mul_index
  have h2 : Nat.card f.ker * f.ker.index = Nat.card Fˣ := f.ker.card_mul_index
  rw [Subgroup.index_ker] at h2
  have hpos : 0 < Nat.card (squareUnits F) := Nat.card_pos
  have hker : f.ker = rootsOfUnity 2 F := (rootsOfUnity_eq_ker).symm
  have hidx : (squareUnits F).index = Nat.card f.ker := by
    have h3 : Nat.card (squareUnits F) * (squareUnits F).index =
        Nat.card (squareUnits F) * Nat.card f.ker := by
      rw [h1, ← h2, mul_comm]
      rfl
    exact Nat.eq_of_mul_eq_mul_left hpos h3
  rw [← hker, ← hidx]
  rfl

end Mathproof.Problem18AtlasSquareClassCard20261001
end
end

-- Module 574/1686: Mathproof.Meta.Problem18OddFormClassRepresentatives20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
namespace Mathproof.Problem18OddFormClassRepresentatives20261001
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
open Mathproof.Problem18AtlasDeterminantProduct20261001
open Mathproof.Problem18AtlasSquareClassCard20261001
open Mathproof.Problem18DeterminantClassIsometry20261001
open Mathproof.Problem18DiagonalFormOrder20260930
open Mathproof.Problem18OddFormDeterminantIsometry20260930
variable {K : Type*} [Field K] [Fintype K]

/-- A representative of an actual finite square class, not a postulated form type. -/
noncomputable def representativeUnit (c : SquareClass K) : Kˣ := Quotient.out c

@[simp] theorem representativeUnit_class (c : SquareClass K) :
    squareClass K (representativeUnit c)=c := Quotient.out_eq' c

noncomputable def modelCoefficients (n : ℕ) (c : SquareClass K) : Fin (n+1) → K :=
  Fin.cons (representativeUnit c : K) (fun _ => 1)
noncomputable def modelForm (n : ℕ) (c : SquareClass K) :
    LinearMap.BilinForm K (Fin (n+1) → K) := diagonalForm (modelCoefficients n c)

theorem modelCoefficients_nonzero (n : ℕ) (c : SquareClass K) :
    ∀ j,modelCoefficients n c j≠0 := by
  intro j
  cases j using Fin.cases
  · exact (representativeUnit c).ne_zero
  · exact one_ne_zero

theorem modelForm_symmetric (n : ℕ) (c : SquareClass K) : (modelForm n c).IsSymm :=
  diagonalForm_symmetric _
theorem modelForm_nondegenerate (n : ℕ) (c : SquareClass K) : (modelForm n c).Nondegenerate :=
  diagonalForm_nondegenerate _ (modelCoefficients_nonzero n c)

/-- The canonical form has exactly the specified intrinsic determinant class. -/
theorem modelForm_determinantClass (n : ℕ) (c : SquareClass K) :
    determinantClass (modelForm n c) (modelForm_nondegenerate n c)
      (Pi.basisFun K (Fin (n+1)))=c := by
  have he : gramUnit (modelForm n c) (modelForm_nondegenerate n c)
      (Pi.basisFun K (Fin (n+1)))=representativeUnit c := by
    apply Units.ext
    change ((diagonalForm (modelCoefficients n c)).toMatrix (Pi.basisFun K (Fin (n+1)))).det=_
    rw [diagonal_gram_det,Fin.prod_univ_succ]
    simp [modelCoefficients]
  rw [determinantClass,he,representativeUnit_class]

/-- Distinct actual square classes give disjoint isometry types in the finite model family. -/
theorem models_isometric_iff (hodd : ringChar K≠2) (n : ℕ) (c d : SquareClass K) :
    (∃ e : (Fin (n+1) → K) ≃ₗ[K] (Fin (n+1) → K),∀ x y,
      modelForm n d (e x) (e y)=modelForm n c x y) ↔ c=d := by
  rw [← determinantClass_eq_iff_isometry hodd (modelForm n c) (modelForm n d)
    (Pi.basisFun K _) (Pi.basisFun K _) (modelForm_symmetric n c) (modelForm_symmetric n d)
    (modelForm_nondegenerate n c) (modelForm_nondegenerate n d),
    modelForm_determinantClass,modelForm_determinantClass]

/-- The actual exhaustive odd-field model menu has exactly two entries. -/
theorem model_index_card (hodd : ringChar K≠2) : Nat.card (SquareClass K)=2 := by
  rw [card_squareClass,if_neg (Ring.two_ne_zero hodd)]

end
end Mathproof.Problem18OddFormClassRepresentatives20261001
end

-- Module 575/1686: Mathproof.Meta.Problem18RegularFormClasses20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
namespace Mathproof.Problem18RegularFormClasses20261001
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Mathproof.Problem18AtlasDeterminantProduct20261001
open Mathproof.Problem18DeterminantClassIsometry20261001
variable (K : Type*) [Field K] [Fintype K]

abbrev RegularForm (n : ℕ) :=
  {B : LinearMap.BilinForm K (Fin n → K) // B.IsSymm ∧ B.Nondegenerate}

def Isometric {n : ℕ} (B C : RegularForm K n) : Prop :=
  ∃ e : (Fin n → K) ≃ₗ[K] (Fin n → K),∀ x y,C.val (e x) (e y)=B.val x y

instance formSetoid (n : ℕ) : Setoid (RegularForm K n) where
  r := Isometric K
  iseqv := {
    refl := fun B => ⟨LinearEquiv.refl K _,fun _ _ => rfl⟩
    symm := by
      rintro B C ⟨e,he⟩
      refine ⟨e.symm,fun x y => ?_⟩
      simpa only [e.apply_symm_apply] using (he (e.symm x) (e.symm y)).symm
    trans := by
      rintro B C D ⟨e,he⟩ ⟨f,hf⟩
      exact ⟨e.trans f,fun x y => (hf (e x) (e y)).trans (he x y)⟩ }

abbrev FormClass (n : ℕ) := Quotient (formSetoid K n)

instance finite_regularForm (n : ℕ) : Finite (RegularForm K n) := by
  letI : Finite (LinearMap.BilinForm K (Fin n → K)) := Finite.of_injective
    (fun B : LinearMap.BilinForm K (Fin n → K) => fun x y => B x y)
    (by intro B C h; apply LinearMap.ext; intro x; apply LinearMap.ext; intro y; exact congrFun (congrFun h x) y)
  infer_instance

noncomputable def representative {n : ℕ} (c : FormClass K n) : RegularForm K n := Quotient.out c

/-- The finite model family is built from actual forms and covers every actual form. -/
theorem representative_covers {n : ℕ} (B : RegularForm K n) :
    Isometric K B (representative K (Quotient.mk _ B)) :=
  Quotient.exact (Quotient.out_eq' (Quotient.mk _ B)).symm

/-- Actual distinct model indices give disjoint form isometry classes. -/
theorem representative_isometric_iff {n : ℕ} (c d : FormClass K n) :
    Isometric K (representative K c) (representative K d) ↔ c=d := by
  constructor
  · intro h
    have he := Quotient.sound (s:=formSetoid K n) h
    simpa only [representative,Quotient.out_eq'] using he
  · rintro rfl
    exact ⟨LinearEquiv.refl K _,fun _ _ => rfl⟩

/-- Alternation is an intrinsic invariant of actual form isometry. -/
theorem isometric_isAlt_iff {n : ℕ} {B C : RegularForm K n} (h : Isometric K B C) :
    B.val.IsAlt ↔ C.val.IsAlt := by
  obtain ⟨e,he⟩ := h
  constructor
  · intro hB x
    obtain ⟨x,rfl⟩ := e.surjective x
    rw [he]
    exact hB x
  · intro hC x
    rw [←he]
    exact hC (e x)

noncomputable def alternationClass {n : ℕ} : FormClass K n → Bool := by
  classical
  exact Quotient.lift (fun B => decide B.val.IsAlt) (by
    intro B C h
    exact congrArg (fun p : Prop => decide p) (propext (isometric_isAlt_iff K h)))

/-- The exhaustive characteristic-two model family has at most two actual classes,
including the alternating class and the zero-dimensional complement. -/
theorem charTwo_class_card_le_two [CharP K 2] (n : ℕ) : Nat.card (FormClass K n)≤2 := by
  classical
  have hi : Function.Injective (alternationClass K (n:=n)) := by
    intro c d
    refine Quotient.inductionOn₂ c d ?_
    intro B C h
    have he : B.val.IsAlt ↔ C.val.IsAlt := by
      have hh : decide B.val.IsAlt=decide C.val.IsAlt := h
      by_cases hb : B.val.IsAlt <;> by_cases hc : C.val.IsAlt <;> simp_all
    apply Quotient.sound
    by_cases hb : B.val.IsAlt
    · exact Mathproof.Problem18AlternatingClassification20260930.alternating_isometry_of_finrank_eq
        B.val C.val hb (he.mp hb) B.property.2 C.property.2 rfl
    · exact Mathproof.Problem18CharTwoNonalternating20260930.nonalternating_isometry_of_finrank_eq
        B.val C.val B.property.1 C.property.1 B.property.2 C.property.2 hb
        (fun hc => hb (he.mpr hc)) rfl
  simpa using Nat.card_le_card_of_injective (alternationClass K (n:=n)) hi

noncomputable def determinantClassMap (hodd : ringChar K≠2) {n : ℕ} :
    FormClass K n → SquareClass K :=
  Quotient.lift (fun B => determinantClass B.val B.property.2 (Pi.basisFun K (Fin n)))
    (by
      intro B C h
      exact (determinantClass_eq_iff_isometry hodd B.val C.val (Pi.basisFun K _) (Pi.basisFun K _)
        B.property.1 C.property.1 B.property.2 C.property.2).mpr h)

/-- In odd characteristic the actual exhaustive model family injects into determinant square classes. -/
theorem odd_class_card_le_two (hodd : ringChar K≠2) (n : ℕ) : Nat.card (FormClass K n)≤2 := by
  have hi : Function.Injective (determinantClassMap K hodd (n:=n)) := by
    intro c d
    refine Quotient.inductionOn₂ c d ?_
    intro B C h
    apply Quotient.sound
    exact (determinantClass_eq_iff_isometry hodd B.val C.val (Pi.basisFun K _) (Pi.basisFun K _)
      B.property.1 C.property.1 B.property.2 C.property.2).mp h
  have h := Nat.card_le_card_of_injective (determinantClassMap K hodd (n:=n)) hi
  rw [Mathproof.Problem18OddFormClassRepresentatives20261001.model_index_card hodd] at h
  exact h

/-- Every finite field and every dimension has an actual exhaustive disjoint menu of at most two models. -/
theorem class_card_le_two (n : ℕ) : Nat.card (FormClass K n)≤2 := by
  by_cases h : ringChar K=2
  · letI : CharP K 2 := by rw [←h]; infer_instance
    exact charTwo_class_card_le_two K n
  · exact odd_class_card_le_two K h n
end
end Mathproof.Problem18RegularFormClasses20261001
end

-- Module 576/1686: Mathproof.Meta.Problem18RegularComplementCoordinates20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
namespace Mathproof.Problem18RegularComplementCoordinates20261001
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Mathproof.Problem18AtlasDeterminantProduct20261001
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Every actual regular subspace has an actual regular orthogonal complement. -/
theorem complement_nondegenerate (B : LinearMap.BilinForm K V) (hs : B.IsSymm)
    (hn : B.Nondegenerate) (W : Submodule K V) (hW : (B.restrict W).Nondegenerate) :
    (B.restrict (B.orthogonal W)).Nondegenerate := by
  apply (B.restrict_nondegenerate_iff_isCompl_orthogonal hs.isRefl).mpr
  rw [B.orthogonal_orthogonal hn hs.isRefl]
  exact (B.isCompl_orthogonal_of_restrict_nondegenerate hs.isRefl hW).symm

end
end Mathproof.Problem18RegularComplementCoordinates20261001
end

-- Module 577/1686: Mathproof.Meta.Problem18RegularImageClassification20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
namespace Mathproof.Problem18RegularImageClassification20261001
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Mathproof.Problem18RegularFormClasses20261001
open Mathproof.Problem18FormEmbeddingFiber20260930
open Mathproof.Problem18IsometricEmbeddingRange20260930
variable {K V : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Every actual regular symmetric form has coordinates in the finite disjoint model family. -/
theorem exists_model_coordinates (B : LinearMap.BilinForm K V) (hs : B.IsSymm) (hn : B.Nondegenerate) :
    ∃ c : FormClass K (Module.finrank K V),∃ e : (Fin (Module.finrank K V) → K) ≃ₗ[K] V,
      ∀ x y,B (e x) (e y)=(representative K c).val x y := by
  let e := (Module.finBasis K V).equivFun.symm
  let C := B.comp e.toLinearMap e.toLinearMap
  have hCs : C.IsSymm := by constructor; intro x y; exact hs.eq (e x) (e y)
  have hCn : C.Nondegenerate := by
    constructor
    · intro x hx
      apply e.injective
      rw [map_zero]
      apply hn.1
      intro y
      obtain ⟨y,rfl⟩ := e.surjective y
      exact hx y
    · intro y hy
      apply e.injective
      rw [map_zero]
      apply hn.2
      intro x
      obtain ⟨x,rfl⟩ := e.surjective x
      exact hy x
  let D : RegularForm K (Module.finrank K V) := ⟨C,hCs,hCn⟩
  let c : FormClass K (Module.finrank K V) := Quotient.mk _ D
  obtain ⟨T,hT⟩ := representative_covers K D
  refine ⟨c,T.symm.trans e,?_⟩
  intro x y
  change C (T.symm x) (T.symm y)=(representative K c).val x y
  simpa only [T.apply_symm_apply] using (hT (T.symm x) (T.symm y)).symm

end
end Mathproof.Problem18RegularImageClassification20261001
end

-- Module 578/1686: Mathproof.Meta.Problem18OrdinaryIntrinsicCoordinates20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
namespace Mathproof.Problem18OrdinaryIntrinsicCoordinates20261001
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical Polynomial Module
open Mathproof.Problem18RegularFormClasses20261001
open Mathproof.Problem18RegularImageClassification20261001
open Mathproof.Problem18FormEmbeddingFiber20260930
open Mathproof.Problem18SelfAdjointBlockCount20260930
open Mathproof.Problem18PrimaryRestrictionBoundary20260930
open Mathproof.Problem18PrimaryNonzeroBoundary20260930
variable {K V : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

end
end Mathproof.Problem18OrdinaryIntrinsicCoordinates20261001
end

-- Module 579/1686: Mathproof.Meta.Problem18OrdinaryIntrinsicPartition20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
namespace Mathproof.Problem18OrdinaryIntrinsicPartition20261001
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical Polynomial Module
open scoped BigOperators
open Mathproof.Problem18RegularFormClasses20261001
open Mathproof.Problem18RegularImageClassification20261001
open Mathproof.Problem18SelfAdjointBlockCount20260930
open Mathproof.Problem18PrimaryRestrictionBoundary20260930
open Mathproof.Problem18PrimaryNonzeroBoundary20260930
variable {K V : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- A class fits precisely when there is an actual form isometry. -/
def ModelFits {n : ℕ} (B : LinearMap.BilinForm K V) (c : FormClass K n) : Prop :=
  ∃ e : (Fin n → K) ≃ₗ[K] V,∀ x y,B (e x) (e y)=(representative K c).val x y

theorem modelFits_unique {n : ℕ} (B : LinearMap.BilinForm K V)
    {c d : FormClass K n} (hc : ModelFits B c) (hd : ModelFits B d) : c=d := by
  obtain ⟨e,he⟩ := hc
  obtain ⟨f,hf⟩ := hd
  apply (representative_isometric_iff K c d).mp
  refine ⟨e.trans f.symm,?_⟩
  intro x y
  rw [←hf]
  change B (f (f.symm (e x))) (f (f.symm (e y)))=(representative K c).val x y
  rw [f.apply_symm_apply,f.apply_symm_apply,he]

def ClassifiedEvent (B : LinearMap.BilinForm K V) (p : K[X])
    (cd : FormClass K p.natDegree × FormClass K (Module.finrank K V-p.natDegree))
    (S : SelfAdjointOperators (RingEquiv.refl K) B) : Prop :=
  p∣S.val.charpoly ∧ IsCoprime p (S.val.charpoly/p) ∧
    ModelFits (B.restrict (LinearMap.ker (aeval S.val p))) cd.1 ∧
    ModelFits (B.restrict (LinearMap.ker (aeval S.val (S.val.charpoly/p)))) cd.2

/-- Every actual simple-primary event belongs to exactly one actual class pair,
including alternating complement classes in characteristic two. -/
theorem event_classes_unique (B : LinearMap.BilinForm K V) (hB : B.IsSymm)
    (hnB : B.Nondegenerate) (p : K[X]) (hm : p.Monic)
    (S : SelfAdjointOperators (RingEquiv.refl K) B)
    (hdvd : p∣S.val.charpoly) (hc : IsCoprime p (S.val.charpoly/p)) :
    ∃! cd : FormClass K p.natDegree × FormClass K (Module.finrank K V-p.natDegree),
      ClassifiedEvent B p cd S := by
  let q := S.val.charpoly/p
  have hχ : S.val.charpoly=p*q := (EuclideanDomain.mul_div_cancel' hm.ne_zero hdvd).symm
  have hq : q.Monic := hm.of_mul_monic_left (hχ ▸ S.val.charpoly_monic)
  let U := LinearMap.ker (aeval S.val p)
  let Z := LinearMap.ker (aeval S.val q)
  obtain ⟨e,_,_,hχU,hχZ,hnU,hnZ⟩ :=
    Mathproof.Problem18IntrinsicPrimarySplit20261001.exists_intrinsic_primary_coordinates
      B hB hnB S.val S.property p q hm hq hc hχ
  have hdu : Module.finrank K U=p.natDegree := by
    simpa only [LinearMap.charpoly_natDegree] using congrArg Polynomial.natDegree hχU
  have hdz : Module.finrank K Z=Module.finrank K V-p.natDegree := by
    have hh : Module.finrank K U+Module.finrank K Z=Module.finrank K V := by
      simpa only [Module.finrank_prod] using e.finrank_eq
    rw [hdu] at hh
    omega
  have hu : ∃ c : FormClass K p.natDegree,ModelFits (B.restrict U) c := by
    have hu0 : ∃ c : FormClass K (Module.finrank K U),ModelFits (B.restrict U) c :=
      exists_model_coordinates (B.restrict U) (hB.restrict U) hnU
    rw [hdu] at hu0
    exact hu0
  have hz : ∃ c : FormClass K (Module.finrank K V-p.natDegree),ModelFits (B.restrict Z) c := by
    have hz0 : ∃ c : FormClass K (Module.finrank K Z),ModelFits (B.restrict Z) c :=
      exists_model_coordinates (B.restrict Z) (hB.restrict Z) hnZ
    rw [hdz] at hz0
    exact hz0
  obtain ⟨c,hcU⟩ := hu
  obtain ⟨d,hdZ⟩ := hz
  refine ⟨(c,d),⟨hdvd,hc,hcU,hdZ⟩,?_⟩
  intro cd hcd
  exact Prod.ext (modelFits_unique (B.restrict U) hcd.2.2.1 hcU)
    (modelFits_unique (B.restrict Z) hcd.2.2.2 hdZ)

local instance (n : ℕ) : Fintype (FormClass K n) := Fintype.ofFinite _

/-- Exact disjoint exhaustive cardinal assembly over the finite actual form menu.
The summands remain actual operator events, with no chosen-distribution premise. -/
theorem intrinsic_event_card_sum (B : LinearMap.BilinForm K V) (hB : B.IsSymm)
    (hnB : B.Nondegenerate) (p : K[X]) (hm : p.Monic) :
    Nat.card {S : SelfAdjointOperators (RingEquiv.refl K) B //
      p∣S.val.charpoly ∧ IsCoprime p (S.val.charpoly/p)}=
      ∑ cd : FormClass K p.natDegree × FormClass K (Module.finrank K V-p.natDegree),
        Nat.card {S : SelfAdjointOperators (RingEquiv.refl K) B // ClassifiedEvent B p cd S} := by
  letI : Finite V := Finite.of_injective (Module.finBasis K V).equivFun (Module.finBasis K V).equivFun.injective
  letI : Finite (Module.End K V) := Finite.of_injective (fun T : Module.End K V=>(T:V→V)) DFunLike.coe_injective
  let X := (cd : FormClass K p.natDegree × FormClass K (Module.finrank K V-p.natDegree)) ×
    {S : SelfAdjointOperators (RingEquiv.refl K) B // ClassifiedEvent B p cd S}
  let Y := {S : SelfAdjointOperators (RingEquiv.refl K) B //
    p∣S.val.charpoly ∧ IsCoprime p (S.val.charpoly/p)}
  let f : X→Y := fun z=>⟨z.2.val,z.2.property.1,z.2.property.2.1⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨cd,S⟩ ⟨ce,T⟩ he
      have hST : S.val=T.val := congrArg Subtype.val he
      have hcd : cd=ce := by
        have hu := event_classes_unique B hB hnB p hm S.val S.property.1 S.property.2.1
        exact hu.unique S.property (hST.symm ▸ T.property)
      subst ce
      exact congrArg (Sigma.mk cd) (Subtype.ext hST)
    · intro S
      obtain ⟨cd,hcd,_⟩ := event_classes_unique B hB hnB p hm S.val S.property.1 S.property.2
      exact ⟨⟨cd,⟨S.val,hcd⟩⟩,rfl⟩
  have he := Nat.card_congr (Equiv.ofBijective f hf)
  rw [show Nat.card X=∑ cd : FormClass K p.natDegree × FormClass K (Module.finrank K V-p.natDegree),
    Nat.card {S : SelfAdjointOperators (RingEquiv.refl K) B // ClassifiedEvent B p cd S} by
      exact Nat.card_sigma] at he
  exact he.symm
end
end Mathproof.Problem18OrdinaryIntrinsicPartition20261001
end

-- Module 580/1686: Mathproof.Meta.Problem18OrdinarySampleNormalization20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18OrdinarySampleNormalization20261001
noncomputable section
open Module
open Mathproof.Problem18FormEmbeddingFiber20260930
open Mathproof.Problem18SelfAdjointBlockCount20260930
open Mathproof.Problem18BilinearAnchorTransport20260930
variable {K V W : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]
set_option backward.isDefEq.respectTransparency false

noncomputable def operatorIsometryEquiv
    (B : LinearMap.BilinForm K V) (C : LinearMap.BilinForm K W)
    (e : V ≃ₗ[K] W) (he : ∀ x y,C (e x) (e y)=B x y) :
    SelfAdjointOperators (RingEquiv.refl K) B ≃ SelfAdjointOperators (RingEquiv.refl K) C :=
  Equiv.subtypeEquiv e.conj.toEquiv (fun T => by
    constructor
    · intro h x y
      obtain ⟨x,rfl⟩ := e.surjective x
      obtain ⟨y,rfl⟩ := e.surjective y
      change C (e (T (e.symm (e x)))) (e y)=C (e x) (e (T (e.symm (e y))))
      simpa only [e.symm_apply_apply,he] using h x y
    · intro h x y
      have hh := h (e x) (e y)
      change C (e (T (e.symm (e x)))) (e y)=C (e x) (e (T (e.symm (e y)))) at hh
      simpa only [e.symm_apply_apply,he] using hh)

/-- The full symmetric self-adjoint ensemble has the same exact cardinality for
all regular symmetric forms, including characteristic-two alternating complements. -/
theorem sample_card (B : LinearMap.BilinForm K V) (hB : B.IsSymm) (hnB : B.Nondegenerate) :
    Nat.card (SelfAdjointOperators (RingEquiv.refl K) B)=
      Nat.card K^((Module.finrank K V).choose 2+Module.finrank K V) := by
  let e := (Module.finBasis K V).equivFun
  let C := form e B
  have hnC : C.Nondegenerate := form_nondegenerate e B hnB
  have hsC (x y) : C y x=C x y := hB.eq (e.symm y) (e.symm x)
  let E := operatorIsometryEquiv B C e (fun x y => by
    change B (e.symm (e x)) (e.symm (e y))=B x y
    rw [e.symm_apply_apply,e.symm_apply_apply])
  let Ec : SelfAdjointOperators (RingEquiv.refl K) C ≃
      Mathproof.Problem18SelfAdjointCoordinateRestriction20260930.selfAdjointSpace (RingEquiv.refl K) C :=
    { toFun := fun S => ⟨S.val,S.property⟩
      invFun := fun S => ⟨S.val,S.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr E,Nat.card_congr Ec]
  exact Mathproof.Problem18ExactSelfAdjointCard20260930.symmetric_card_exact C hnC.1 hsC
end
end Mathproof.Problem18OrdinarySampleNormalization20261001
end

-- Module 581/1686: Mathproof.Meta.Problem18OrdinaryClassTransport20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18OrdinaryClassTransport20261001
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical Polynomial Module
open scoped BigOperators
open Mathproof.Problem18FormEmbeddingFiber20260930
open Mathproof.Problem18SelfAdjointBlockCount20260930
open Mathproof.Problem18OrdinaryClassJointCount20261001
open Mathproof.Problem18OrdinaryIntrinsicPartition20261001
open Mathproof.Problem18OrdinarySampleNormalization20261001
open Mathproof.Problem18RegularFormClasses20261001
open Mathproof.Problem18PrimaryNonzeroBoundary20260930
open Mathproof.Meta.Problem18SpectralDecomposition20260930
open Mathproof.Meta.Problem18SpectralBlocks20260930
variable {K V W Z : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]

/-- Polynomial kernels transport under the actual ambient coordinate change. -/
noncomputable def conjugateKernelEquiv (e : V ≃ₗ[K] W) (S : Module.End K V) (p : K[X]) :
    LinearMap.ker (aeval S p) ≃ₗ[K] LinearMap.ker (aeval (e.conj S) p) := by
  have h (x : V) : aeval (e.conj S) p (e x)=e (aeval S p x) := by
    have heq : e.conj S=(e.conjAlgEquiv K) S := by
      apply LinearMap.ext
      intro z
      rfl
    rw [heq,aeval_algHom_apply (e.conjAlgEquiv K) S p]
    change e (aeval S p (e.symm (e x)))=e (aeval S p x)
    rw [e.symm_apply_apply]
  refine {
    toFun := fun x=>⟨e x.val,by rw [LinearMap.mem_ker,h,x.property,map_zero]⟩
    invFun := fun y=>⟨e.symm y.val,by
      apply e.injective
      rw [map_zero,←h,e.apply_symm_apply]
      exact y.property⟩
    left_inv := fun x=>Subtype.ext (e.symm_apply_apply x.val)
    right_inv := fun y=>Subtype.ext (e.apply_symm_apply y.val)
    map_add' := fun x y=>Subtype.ext (e.map_add x.val y.val)
    map_smul' := fun c x=>Subtype.ext (e.map_smul c x.val) }

/-- Having the specified actual primary form is invariant under actual ambient
isometry, including the zero-dimensional and alternating possibilities. -/
theorem kernel_coordinates_conj_iff (B : LinearMap.BilinForm K V)
    (C : LinearMap.BilinForm K W) (D : LinearMap.BilinForm K Z)
    (e : V ≃ₗ[K] W) (he : ∀ x y,C (e x) (e y)=B x y)
    (S : Module.End K V) (p : K[X]) :
    (∃ j : Z ≃ₗ[K] LinearMap.ker (aeval S p),∀ x y,B (j x).val (j y).val=D x y) ↔
    (∃ j : Z ≃ₗ[K] LinearMap.ker (aeval (e.conj S) p),∀ x y,C (j x).val (j y).val=D x y) := by
  let E := conjugateKernelEquiv e S p
  constructor
  · rintro ⟨j,hj⟩
    refine ⟨j.trans E,fun x y=>?_⟩
    change C (e (j x).val) (e (j y).val)=D x y
    rw [he,hj]
  · rintro ⟨j,hj⟩
    refine ⟨j.trans E.symm,fun x y=>?_⟩
    change B (e.symm (j x).val) (e.symm (j y).val)=D x y
    rw [←he,e.apply_symm_apply,e.apply_symm_apply,hj]

/-- Each intrinsic class summand is the literal kernel event in any actual
orthogonal model of that same pair of classes. -/
noncomputable def classifiedOperatorsEquiv
    (H : LinearMap.BilinForm K V) (p : K[X])
    (cd : FormClass K p.natDegree × FormClass K (Module.finrank K V-p.natDegree))
    (e : ((Fin p.natDegree→K) × (Fin (Module.finrank K V-p.natDegree)→K)) ≃ₗ[K] V)
    (he : ∀ x y,H (e x) (e y)=(representative K cd.1).val x.1 y.1+(representative K cd.2).val x.2 y.2) :
    KernelOperators (representative K cd.1).val (representative K cd.2).val p ≃
      {S : SelfAdjointOperators (RingEquiv.refl K) H // ClassifiedEvent H p cd S} := by
  let B := (representative K cd.1).val
  let C := (representative K cd.2).val
  let A := sumForm (RingEquiv.refl K) B C
  let E := operatorIsometryEquiv A H e he
  refine E.subtypeEquiv (fun S=>?_)
  have hχ : (E S).val.charpoly=S.val.charpoly := LinearEquiv.charpoly_conj e S.val
  have hp := kernel_coordinates_conj_iff A H B e he S.val p
  have hq := kernel_coordinates_conj_iff A H C e he S.val (S.val.charpoly/p)
  change (p∣S.val.charpoly ∧ IsCoprime p (S.val.charpoly/p) ∧ _ ∧ _) ↔
    (p∣(E S).val.charpoly ∧ IsCoprime p ((E S).val.charpoly/p) ∧ _ ∧ _)
  rw [hχ]
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr hp hq))

/-- A nonempty actual class event constructs its own ambient sum-form isometry.
Consequently all incompatible class summands in the exhaustive sum are empty. -/
theorem classified_event_has_model (H : LinearMap.BilinForm K V)
    (p : K[X]) (hm : p.Monic)
    (cd : FormClass K p.natDegree × FormClass K (Module.finrank K V-p.natDegree))
    (S : SelfAdjointOperators (RingEquiv.refl K) H) (hS : ClassifiedEvent H p cd S) :
    ∃ e : ((Fin p.natDegree→K) × (Fin (Module.finrank K V-p.natDegree)→K)) ≃ₗ[K] V,
      ∀ x y,H (e x) (e y)=(representative K cd.1).val x.1 y.1+(representative K cd.2).val x.2 y.2 := by
  obtain ⟨hd,hc,⟨e,he⟩,⟨k,hk⟩⟩ := hS
  let q := S.val.charpoly/p
  have hχ : S.val.charpoly=p*q := (EuclideanDomain.mul_div_cancel' hm.ne_zero hd).symm
  let U := LinearMap.ker (aeval S.val p)
  let Z := LinearMap.ker (aeval S.val q)
  let E := Submodule.prodEquivOfIsCompl U Z (isCompl_primarySpaces_of_charpoly_eq_mul hc hχ)
  refine ⟨(e.prodCongr k).trans E,fun x y=>?_⟩
  change H ((e x.1).val+(k x.2).val) ((e y.1).val+(k y.2).val)=_
  have hfg : H (e x.1).val (k y.2).val=0 :=
    coprime_kernels_pairing_eq_zero S.property hc (e x.1).property (k y.2).property
  have hgf : H (k x.2).val (e y.1).val=0 :=
    coprime_kernels_pairing_eq_zero S.property hc.symm (k x.2).property (e y.1).property
  simp only [map_add,LinearMap.add_apply,hfg,hgf,add_zero,zero_add]
  exact congrArg₂ (·+·) (he x.1 y.1) (hk x.2 y.2)
/-- Each compatible intrinsic odd-field summand has the exact ordinary primary
weight already proved by orbit counting. The ambient form is the literal input. -/
theorem odd_classified_event_card {ι : Type*} [Fintype ι] [Nonempty ι]
    (g : ι → K[X]) [∀ i,Fact (Irreducible (g i))] (hodd : ringChar K ≠ 2)
    (hm : ∀ i,(g i).Monic) (hc : Pairwise (fun i j=>IsCoprime (g i) (g j)))
    (H : LinearMap.BilinForm K V)
    (cd : FormClass K (∏ i,g i).natDegree × FormClass K (Module.finrank K V-(∏ i,g i).natDegree))
    (e : ((Fin (∏ i,g i).natDegree→K) × (Fin (Module.finrank K V-(∏ i,g i).natDegree)→K)) ≃ₗ[K] V)
    (he : ∀ x y,H (e x) (e y)=(representative K cd.1).val x.1 y.1+(representative K cd.2).val x.2 y.2) :
    Nat.card {S : SelfAdjointOperators (RingEquiv.refl K) H // ClassifiedEvent H (∏ i,g i) cd S} *
        2*Nat.card (Isometries (RingEquiv.refl K) (representative K cd.2).val)=
      Nat.card (Isometries (RingEquiv.refl K) H)*
        Nat.card {D : SelfAdjointOperators (RingEquiv.refl K) (representative K cd.2).val //
          IsCoprime (∏ i,g i) D.val.charpoly} := by
  rw [←Nat.card_congr (classifiedOperatorsEquiv H (∏ i,g i) cd e he)]
  have h := odd_kernel_event_card g hodd hm hc (representative K cd.1).val
    (representative K cd.2).val (representative K cd.1).property.1
    (representative K cd.1).property.2 (by
      simpa using Polynomial.natDegree_prod_of_monic _ _ (fun i _=>hm i))
  rw [Mathproof.Problem18FormIsometryTransport20260930.isometry_card_eq
    (RingEquiv.refl K) _ H e he] at h
  exact h

/-- The characteristic-two summand keeps the true complementary form, including
its alternating isometry group. -/
theorem charTwo_classified_event_card [CharP K 2]
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (g : ι → K[X]) [∀ i,Fact (Irreducible (g i))]
    (hm : ∀ i,(g i).Monic) (hc : Pairwise (fun i j=>IsCoprime (g i) (g j)))
    (H : LinearMap.BilinForm K V)
    (cd : FormClass K (∏ i,g i).natDegree × FormClass K (Module.finrank K V-(∏ i,g i).natDegree))
    (ha : ¬(representative K cd.1).val.IsAlt)
    (e : ((Fin (∏ i,g i).natDegree→K) × (Fin (Module.finrank K V-(∏ i,g i).natDegree)→K)) ≃ₗ[K] V)
    (he : ∀ x y,H (e x) (e y)=(representative K cd.1).val x.1 y.1+(representative K cd.2).val x.2 y.2) :
    Nat.card {S : SelfAdjointOperators (RingEquiv.refl K) H // ClassifiedEvent H (∏ i,g i) cd S} *
        Nat.card (Isometries (RingEquiv.refl K) (representative K cd.2).val)=
      Nat.card (Isometries (RingEquiv.refl K) H)*
        Nat.card {D : SelfAdjointOperators (RingEquiv.refl K) (representative K cd.2).val //
          IsCoprime (∏ i,g i) D.val.charpoly} := by
  rw [←Nat.card_congr (classifiedOperatorsEquiv H (∏ i,g i) cd e he)]
  have h := charTwo_kernel_event_card g hm hc (representative K cd.1).val
    (representative K cd.2).val (representative K cd.1).property.1
    (representative K cd.1).property.2 ha (by
      simpa using Polynomial.natDegree_prod_of_monic _ _ (fun i _=>hm i))
  rw [Mathproof.Problem18FormIsometryTransport20260930.isometry_card_eq
    (RingEquiv.refl K) _ H e he] at h
  exact h

end
end Mathproof.Problem18OrdinaryClassTransport20261001
end

-- Module 582/1686: Mathproof.Meta.Problem18OrdinaryRegularSubspaceCount20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18OrdinaryRegularSubspaceCount20261001
noncomputable section
open Classical Polynomial Module
open Mathproof.Problem18FormEmbeddingFiber20260930
open Mathproof.Problem18SelfAdjointBlockCount20260930
open Mathproof.Problem18SpectralJointCount20260930
variable {K V : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
set_option backward.isDefEq.respectTransparency false

abbrev Preservers (B : LinearMap.BilinForm K V) (U : Submodule K V) :=
  {T : SelfAdjointOperators (RingEquiv.refl K) B // ∀ x∈U,T.val x∈U}

def restrictedOperator (B : LinearMap.BilinForm K V) (U : Submodule K V) (T : Preservers B U) :
    SelfAdjointOperators (RingEquiv.refl K) (B.restrict U) :=
  ⟨T.val.val.restrict T.property,fun x y=>T.val.property x.val y.val⟩

noncomputable def splitCoordinates (B : LinearMap.BilinForm K V) (hB : B.IsSymm)
    (U : Submodule K V) (hU : (B.restrict U).Nondegenerate) :
    (U×B.orthogonal U) ≃ₗ[K] V :=
  Submodule.prodEquivOfIsCompl U (B.orthogonal U)
    (B.isCompl_orthogonal_of_restrict_nondegenerate hB.isRefl hU)

theorem split_pairing_m0581 (B : LinearMap.BilinForm K V) (hB : B.IsSymm)
    (U : Submodule K V) (hU : (B.restrict U).Nondegenerate) (x y : U×B.orthogonal U) :
    B (splitCoordinates B hB U hU x) (splitCoordinates B hB U hU y)=
      sumForm (RingEquiv.refl K) (B.restrict U) (B.restrict (B.orthogonal U)) x y := by
  change B (x.1.val+x.2.val) (y.1.val+y.2.val)=B x.1.val y.1.val+B x.2.val y.2.val
  have hxy : B x.1.val y.2.val=0 := y.2.property x.1.val x.1.property
  have hyx : B x.2.val y.1.val=0 := hB.isRefl _ _ (x.2.property y.1.val y.1.property)
  simp only [map_add,LinearMap.add_apply,hxy,hyx,add_zero,zero_add]

theorem split_inverse_mem (B : LinearMap.BilinForm K V) (hB : B.IsSymm)
    (U : Submodule K V) (hU : (B.restrict U).Nondegenerate) (x : V) :
    ((splitCoordinates B hB U hU).symm x).2=0 ↔ x∈U := by
  let e := splitCoordinates B hB U hU
  constructor
  · intro hz
    have he := e.apply_symm_apply x
    change (e.symm x).1.val+(e.symm x).2.val=x at he
    rw [hz] at he
    simp only [ZeroMemClass.coe_zero,add_zero] at he
    exact he ▸ (e.symm x).1.property
  · intro hx
    have he : e.symm x=(⟨x,hx⟩,0) := by
      apply e.injective
      rw [e.apply_symm_apply]
      change x=x+0
      exact (add_zero x).symm
    rw [he]

noncomputable def splitOperatorEquiv (B : LinearMap.BilinForm K V) (hB : B.IsSymm)
    (U : Submodule K V) (hU : (B.restrict U).Nondegenerate) :
    SelfAdjointOperators (RingEquiv.refl K) B ≃
      SelfAdjointOperators (RingEquiv.refl K)
        (sumForm (RingEquiv.refl K) (B.restrict U) (B.restrict (B.orthogonal U))) :=
  Mathproof.Problem18OrdinarySampleNormalization20261001.operatorIsometryEquiv _ _
    (splitCoordinates B hB U hU).symm (fun x y=>by
      rw [←split_pairing_m0581 B hB U hU]
      simp only [LinearEquiv.apply_symm_apply])

noncomputable def preserverEquiv (B : LinearMap.BilinForm K V) (hB : B.IsSymm)
    (U : Submodule K V) (hU : (B.restrict U).Nondegenerate) :
    Preservers B U ≃ PreservedFirst (RingEquiv.refl K) (B.restrict U) (B.restrict (B.orthogonal U)) :=
  (splitOperatorEquiv B hB U hU).subtypeEquiv (fun T=>by
    constructor
    · intro ht x
      change ((splitCoordinates B hB U hU).symm (T.val (x.val+0))).2=0
      rw [add_zero]
      exact (split_inverse_mem B hB U hU _).mpr (ht x.val x.property)
    · intro ht x hx
      apply (split_inverse_mem B hB U hU _).mp
      have hh := ht ⟨x,hx⟩
      change ((splitCoordinates B hB U hU).symm (T.val (x+0))).2=0 at hh
      simpa only [add_zero] using hh)

private theorem firstOperator_restricted (B : LinearMap.BilinForm K V) (hB : B.IsSymm)
    (U : Submodule K V) (hU : (B.restrict U).Nondegenerate) (T : Preservers B U) :
    firstOperator (RingEquiv.refl K) (B.restrict U) (B.restrict (B.orthogonal U))
      (preserverEquiv B hB U hU T)=restrictedOperator B U T := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  let e := splitCoordinates B hB U hU
  change (e.symm (T.val.val (x.val+0))).1.val=T.val.val x.val
  rw [add_zero]
  have he := e.apply_symm_apply (T.val.val x.val)
  change (e.symm (T.val.val x.val)).1.val+(e.symm (T.val.val x.val)).2.val=T.val.val x.val at he
  have hz := (split_inverse_mem B hB U hU (T.val.val x.val)).mpr (T.property x.val x.property)
  rw [hz] at he
  simpa only [ZeroMemClass.coe_zero,add_zero] using he

/-- Exact actual restriction fibers on a fixed regular subspace. The complementary
form is retained literally, including characteristic-two alternating complements. -/
theorem regular_subspace_charpoly_card (B : LinearMap.BilinForm K V) (hB : B.IsSymm)
    (U : Submodule K V) (hU : (B.restrict U).Nondegenerate) (h : K[X]) :
    Nat.card {T : Preservers B U // (restrictedOperator B U T).val.charpoly=h}=
      Nat.card (SourceOperators (RingEquiv.refl K) (B.restrict U) h)*
        Nat.card (SelfAdjointOperators (RingEquiv.refl K) (B.restrict (B.orthogonal U))) := by
  let E : {T : Preservers B U // (restrictedOperator B U T).val.charpoly=h} ≃
      {T : PreservedFirst (RingEquiv.refl K) (B.restrict U) (B.restrict (B.orthogonal U)) //
        (firstOperator (RingEquiv.refl K) (B.restrict U) (B.restrict (B.orthogonal U)) T).val.charpoly=h} :=
    (preserverEquiv B hB U hU).subtypeEquiv (fun T=>by rw [firstOperator_restricted])
  let F : {T : PreservedFirst (RingEquiv.refl K) (B.restrict U) (B.restrict (B.orthogonal U)) //
        (firstOperator (RingEquiv.refl K) (B.restrict U) (B.restrict (B.orthogonal U)) T).val.charpoly=h} ≃
      {z : SelfAdjointOperators (RingEquiv.refl K) (B.restrict U) ×
        SelfAdjointOperators (RingEquiv.refl K) (B.restrict (B.orthogonal U)) // z.1.val.charpoly=h} :=
    (blockEquiv (RingEquiv.refl K) (B.restrict U) (B.restrict (B.orthogonal U)) hU.1).subtypeEquiv
      (fun T=>Iff.rfl)
  let G : {z : SelfAdjointOperators (RingEquiv.refl K) (B.restrict U) ×
      SelfAdjointOperators (RingEquiv.refl K) (B.restrict (B.orthogonal U)) // z.1.val.charpoly=h} ≃
      SourceOperators (RingEquiv.refl K) (B.restrict U) h ×
        SelfAdjointOperators (RingEquiv.refl K) (B.restrict (B.orthogonal U)) :=
    { toFun := fun z=>(⟨z.val.1,z.property⟩,z.val.2)
      invFun := fun z=>⟨(z.1.val,z.2),z.1.property⟩
      left_inv := fun _=>rfl
      right_inv := fun _=>rfl }
  rw [Nat.card_congr (E.trans (F.trans G)),Nat.card_prod]
end
end Mathproof.Problem18OrdinaryRegularSubspaceCount20261001
end

-- Module 583/1686: Mathproof.Meta.Problem18OrdinaryIrreducibleMass20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18OrdinaryIrreducibleMass20261001
noncomputable section
open Classical Polynomial Module
open Mathproof.Problem18FormEmbeddingFiber20260930
open Mathproof.Problem18SelfAdjointBlockCount20260930
open Mathproof.Problem18SpectralJointCount20260930
open Mathproof.Problem18BoundaryOperatorDensity20260930
open Mathproof.Problem18FinalFactor20260930
variable {K V : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
set_option backward.isDefEq.respectTransparency false

private def sourceEquiv (B : LinearMap.BilinForm K V) (h : K[X]) :
    SourceOperators (RingEquiv.refl K) B h ≃ OperatorsOf B h where
  toFun S := ⟨S.val.val,S.property,S.val.property⟩
  invFun S := ⟨⟨S.val,S.property.2⟩,S.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The actual irreducible polynomial fiber is uniformly bounded in every
regular symmetric space. Alternating characteristic-two fibers are exactly empty. -/
theorem irreducible_source_card_le (B : LinearMap.BilinForm K V) (hB : B.IsSymm)
    (hnB : B.Nondegenerate) (h : K[X]) (hm : h.Monic) (hi : Irreducible h)
    (hd : Module.finrank K V=h.natDegree) :
    (Nat.card (SourceOperators (RingEquiv.refl K) B h):ℝ)  ≤
      3*(Nat.card K:ℝ)^((Module.finrank K V).choose 2) := by
  letI : Finite V := Finite.of_injective (Module.finBasis K V).equivFun
    (Module.finBasis K V).equivFun.injective
  rw [Nat.card_congr (sourceEquiv B h)]
  by_cases hodd : ringChar K≠2
  · have hc := odd_polynomial_operator_card hodd h hm hi.squarefree hi.natDegree_pos B hB hnB hd
    change Nat.card (OperatorsOf B h)*2=Nat.card (Isometries (RingEquiv.refl K) B) at hc
    have hcR : (Nat.card (OperatorsOf B h):ℝ)*2=Nat.card (Isometries (RingEquiv.refl K) B) := by exact_mod_cast hc
    have hu := (Mathproof.Problem18OddOrderBounds20260930.symmetric_isometry_bounds hodd B hB hnB).2
    nlinarith [show (0:ℝ) ≤ Nat.card (OperatorsOf B h) by positivity]
  · have hchar : ringChar K=2 := not_ne_iff.mp hodd
    letI : CharP K 2 := by rw [←hchar]; infer_instance
    have hn : 0<Module.finrank K V := hd.symm ▸ hi.natDegree_pos
    letI : Nontrivial V := Module.nontrivial_of_finrank_pos hn
    by_cases halt : B.IsAlt
    · letI : IsEmpty (OperatorsOf B h) := ⟨fun S=>
        Mathproof.Problem18GramEmbeddingCard20260930.squarefree_balanced_not_alternating
          B hB hnB S.val S.property.2 (S.property.1.symm ▸ hi.squarefree) halt⟩
      rw [Nat.card_of_isEmpty,Nat.cast_zero]
      positivity
    · have hc := charTwo_polynomial_operator_card h hm hi.squarefree hi.natDegree_pos B hB hnB halt hd
      change Nat.card (OperatorsOf B h)=Nat.card (Isometries (RingEquiv.refl K) B) at hc
      rw [hc]
      let n := Module.finrank K V
      have haI : ¬(standardForm (K:=K) n).IsAlt := by
        intro ha
        have hz := ha.self_eq_zero (Pi.single (⟨0,hn⟩:Fin n) 1)
        simpa [standardForm,Matrix.toBilin'_apply'] using hz
      obtain ⟨e,he⟩ := Mathproof.Problem18CharTwoNonalternating20260930.nonalternating_isometry_of_finrank_eq
        B (standardForm (K:=K) n) hB (standardForm_symm n) hnB
        (standardForm_nondegenerate n) halt haI (by simp [n])
      rw [Mathproof.Problem18FormIsometryTransport20260930.isometry_card_eq
        (RingEquiv.refl K) B (standardForm n) e he]
      exact (Mathproof.Problem18OrthogonalOrderRatios20260930.standard_isometry_bounds n).2

end
end Mathproof.Problem18OrdinaryIrreducibleMass20261001
end

-- Module 584/1686: Mathproof.Meta.Problem18OrdinaryRegularSubspaceBound20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18OrdinaryRegularSubspaceBound20261001
noncomputable section
open Classical Polynomial Module
open Mathproof.Problem18FormEmbeddingFiber20260930
open Mathproof.Problem18SelfAdjointBlockCount20260930
open Mathproof.Problem18SpectralJointCount20260930
open Mathproof.Problem18OrdinaryRegularSubspaceCount20261001
variable {K V : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

private theorem choose_add_two (d c : ℕ) :
    (d+c).choose 2=d.choose 2+c.choose 2+d*c := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show d+1+c=(d+c)+1 by omega,Nat.choose_succ_succ',Nat.choose_one_right,
      Nat.choose_succ_succ',Nat.choose_one_right,ih]
    ring

/-- Actual regular-subspace fibers pay the full independent restriction cost,
with no group-type assumption on the complementary form. -/
theorem regular_subspace_fiber_bound (B : LinearMap.BilinForm K V) (hB : B.IsSymm)
    (hnB : B.Nondegenerate) (U : Submodule K V) (hU : (B.restrict U).Nondegenerate)
    (h : K[X]) (hm : h.Monic) (hi : Irreducible h) (hd : Module.finrank K U=h.natDegree) :
    (Nat.card {T : Preservers B U // (restrictedOperator B U T).val.charpoly=h}:ℝ)*
      (Nat.card K:ℝ)^(h.natDegree*(Module.finrank K V-h.natDegree)+h.natDegree) ≤
        3*Nat.card (SelfAdjointOperators (RingEquiv.refl K) B) := by
  let d := Module.finrank K U
  let c := Module.finrank K (B.orthogonal U)
  let n := Module.finrank K V
  have hsum : d+c=n := by
    have he := (splitCoordinates B hB U hU).finrank_eq
    simpa only [Module.finrank_prod] using he
  have hnC := Mathproof.Problem18RegularComplementCoordinates20261001.complement_nondegenerate B hB hnB U hU
  have hc := Mathproof.Problem18OrdinaryIrreducibleMass20261001.irreducible_source_card_le
    (B.restrict U) (hB.restrict U) hU h hm hi hd
  have he : d.choose 2+(c.choose 2+c)+(h.natDegree*(n-h.natDegree)+h.natDegree)=n.choose 2+n := by
    have hdc : h.natDegree=d := hd.symm
    rw [hdc,←hsum,choose_add_two]
    simp only [Nat.add_sub_cancel_left]
    ring
  rw [regular_subspace_charpoly_card B hB U hU h,Nat.cast_mul,
    Mathproof.Problem18OrdinarySampleNormalization20261001.sample_card
      (B.restrict (B.orthogonal U)) (hB.restrict _) hnC,
    Mathproof.Problem18OrdinarySampleNormalization20261001.sample_card B hB hnB,Nat.cast_pow,Nat.cast_pow]
  calc
    _ ≤ (3*(Nat.card K:ℝ)^(d.choose 2))*(Nat.card K:ℝ)^(c.choose 2+c)*
        (Nat.card K:ℝ)^(h.natDegree*(n-h.natDegree)+h.natDegree) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = 3*(Nat.card K:ℝ)^(n.choose 2+n) := by
      rw [mul_assoc (3:ℝ),←pow_add,mul_assoc,←pow_add,he]
end
end Mathproof.Problem18OrdinaryRegularSubspaceBound20261001
end

-- Module 585/1686: Mathproof.Meta.Problem18OrdinaryIsotropicOccurrence20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18OrdinaryIsotropicOccurrence20261001
noncomputable section
open Classical Polynomial Module
open Mathproof.Problem18AnchorInvariant20260930
open Mathproof.Problem18SelfAdjointBlockCount20260930
open Mathproof.Problem18PrimaryWitnessTransport20261001
open Mathproof.Problem18FullSelfAdjointCoordinates20260930
open Mathproof.Problem18BilinearAnchorTransport20260930
variable {K V : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
set_option backward.isDefEq.respectTransparency false

def IsotropicOccurrence (B : LinearMap.BilinForm K V) (h : K[X])
    (S : SelfAdjointOperators (RingEquiv.refl K) B) : Prop :=
  ∃ (U : Submodule K V) (hU : Preserves U S.val),
    Module.finrank K U=h.natDegree ∧ (S.val.restrict hU).charpoly=h ∧ U≤U.orthogonalBilin B

/-- Uniform isotropic primary occurrence for every actual regular symmetric form,
including alternating forms and repeated residual spectra. -/
theorem isotropic_occurrence_bound
    (B : LinearMap.BilinForm K V) (hB : B.IsSymm) (hnB : B.Nondegenerate)
    (h : K[X]) (hm : h.Monic) (hi : Irreducible h) (hd : 2*h.natDegree≤Module.finrank K V) :
    (Nat.card {S : SelfAdjointOperators (RingEquiv.refl K) B // IsotropicOccurrence B h S} : ℝ)*
      (Nat.card K : ℝ)^h.natDegree ≤
        8*Nat.card (SelfAdjointOperators (RingEquiv.refl K) B) := by
  letI : Finite V := Finite.of_injective (Module.finBasis K V).equivFun
    (Module.finBasis K V).equivFun.injective
  let σ := RingEquiv.refl K
  let e := (Module.finBasis K V).equivFun
  let C := form e B
  have hnC : C.Nondegenerate := form_nondegenerate e B hnB
  have hsC (x y) : C y x=C x y := hB.eq (e.symm y) (e.symm x)
  have he (x y) : C (e x) (e y)=B x y := by
    change B (e.symm (e x)) (e.symm (e y))=B x y
    rw [e.symm_apply_apply,e.symm_apply_apply]
  let Ec : SelfAdjointOperators σ C ≃
      Mathproof.Problem18SelfAdjointCoordinateRestriction20260930.selfAdjointSpace σ C :=
    { toFun := fun S=>⟨S.val,S.property⟩
      invFun := fun S=>⟨S.val,S.property⟩
      left_inv := fun _=>rfl
      right_inv := fun _=>rfl }
  let E := (Mathproof.Problem18OrdinarySampleNormalization20261001.operatorIsometryEquiv B C e he).trans Ec
  let X := {S : SelfAdjointOperators σ B // IsotropicOccurrence B h S}
  let Y := {S : Mathproof.Problem18SelfAdjointCoordinateRestriction20260930.selfAdjointSpace σ C //
    Mathproof.Problem18GeneralIsotropicPrimaryUnion20261001.IsotropicPrimaryEvent σ C h S}
  let f : X → Y := fun S => ⟨E S.val,by
    obtain ⟨U,hU,hdu,hcu,hiu⟩ := S.property
    obtain ⟨hZ,hχ⟩ := restriction_transport e S.val.val U hU
    let Z := U.map e.toLinearMap
    have hzdim : Module.finrank K Z=h.natDegree := (e.submoduleMap U).finrank_eq.symm.trans hdu
    have hziso : Z≤Z.orthogonalBilin C := isotropic_transport σ B C e he U hiu
    refine ⟨⟨Z,hzdim,?_⟩,hZ,hχ.trans hcu⟩
    intro x hx y hy
    exact hziso hy x hx⟩
  have hf : Function.Injective f := by
    intro S T heq
    apply Subtype.ext
    apply E.injective
    exact congrArg Subtype.val heq
  have hcount := Nat.card_le_card_of_injective f hf
  have hb := Mathproof.Problem18GeneralIsotropicPrimaryUnion20261001.isotropic_primary_union_bound
    σ (1:K) (fun _=>rfl) (by simp) C hnC (fun x y=>by simpa only [σ,one_mul,RingEquiv.refl_apply] using hsC x y)
    h hm hi hd
  rw [diagonalSpace_id_card] at hb
  have hs : Nat.card (Mathproof.Problem18SelfAdjointCoordinateRestriction20260930.selfAdjointSpace σ C)=
      Nat.card (SelfAdjointOperators σ B) := (Nat.card_congr E).symm
  rw [hs] at hb
  have hr : (Nat.card X : ℝ)≤Nat.card Y := by exact_mod_cast hcount
  exact (mul_le_mul_of_nonneg_right hr (by positivity)).trans hb
end
end Mathproof.Problem18OrdinaryIsotropicOccurrence20261001
end

-- Module 586/1686: Mathproof.Meta.Problem18OrdinaryOccurrenceBound20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18OrdinaryOccurrenceBound20261001
noncomputable section
open Classical Polynomial Module
open scoped BigOperators
open Mathproof.Problem18SelfAdjointBlockCount20260930
open Mathproof.Problem18OrdinaryRegularSubspaceCount20261001
open Mathproof.Problem18OrdinaryIsotropicOccurrence20261001
variable {K V : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

abbrev RegularSpace (B : LinearMap.BilinForm K V) (d : ℕ) :=
  {U : Submodule K V // Module.finrank K U=d ∧ (B.restrict U).Nondegenerate}
local instance (B : LinearMap.BilinForm K V) (d : ℕ) : Fintype (RegularSpace B d) := by
  letI : Finite V := Finite.of_injective (Module.finBasis K V).equivFun (Module.finBasis K V).equivFun.injective
  exact Fintype.ofFinite _

def RegularOccurrence (B : LinearMap.BilinForm K V) (h : K[X])
    (T : SelfAdjointOperators (RingEquiv.refl K) B) : Prop :=
  ∃ U : RegularSpace B h.natDegree,∃ hU : ∀ x∈U.val,T.val x∈U.val,(T.val.restrict hU).charpoly=h

private theorem regular_event_card_le_sum (B : LinearMap.BilinForm K V) (h : K[X]) :
    Nat.card {T : SelfAdjointOperators (RingEquiv.refl K) B // RegularOccurrence B h T} ≤
      ∑ U : RegularSpace B h.natDegree,Nat.card {T : Preservers B U.val //
        (restrictedOperator B U.val T).val.charpoly=h} := by
  letI : Finite V := Finite.of_injective (Module.finBasis K V).equivFun (Module.finBasis K V).equivFun.injective
  letI : Finite (Module.End K V) := Finite.of_injective (fun T : Module.End K V=>(T:V→V)) DFunLike.coe_injective
  let X := (U : RegularSpace B h.natDegree) × {T : Preservers B U.val //
    (restrictedOperator B U.val T).val.charpoly=h}
  let f : X → {T : SelfAdjointOperators (RingEquiv.refl K) B // RegularOccurrence B h T} :=
    fun z=>⟨z.2.val.val,z.1,z.2.val.property,z.2.property⟩
  have hf : Function.Surjective f := by
    intro T
    obtain ⟨U,hU,hχ⟩ := T.property
    exact ⟨⟨U,⟨⟨T.val,hU⟩,hχ⟩⟩,rfl⟩
  simpa only [X,Nat.card_sigma] using Nat.card_le_card_of_surjective f hf

/-- The regular part of actual irreducible occurrence is counted over all actual
subspaces, so no isometry-class or alternating-complement term can be omitted. -/
theorem regular_occurrence_bound (B : LinearMap.BilinForm K V) (hB : B.IsSymm)
    (hnB : B.Nondegenerate) (h : K[X]) (hm : h.Monic) (hi : Irreducible h)
    (hd : h.natDegree ≤ Module.finrank K V) :
    (Nat.card {T : SelfAdjointOperators (RingEquiv.refl K) B // RegularOccurrence B h T}:ℝ)*
      (Nat.card K:ℝ)^h.natDegree ≤ 12*Nat.card (SelfAdjointOperators (RingEquiv.refl K) B) := by
  letI : Finite V := Finite.of_injective (Module.finBasis K V).equivFun (Module.finBasis K V).equivFun.injective
  letI : Finite (Module.End K V) := Finite.of_injective (fun T : Module.End K V=>(T:V→V)) DFunLike.coe_injective
  let d := h.natDegree
  let N := d*(Module.finrank K V-d)
  have hf (U : RegularSpace B d) :
      (Nat.card {T : Preservers B U.val // (restrictedOperator B U.val T).val.charpoly=h}:ℝ)*
        (Nat.card K:ℝ)^(N+d) ≤ 3*Nat.card (SelfAdjointOperators (RingEquiv.refl K) B) :=
    Mathproof.Problem18OrdinaryRegularSubspaceBound20261001.regular_subspace_fiber_bound
      B hB hnB U.val U.property.2 h hm hi U.property.1
  have hc : (Nat.card {T : SelfAdjointOperators (RingEquiv.refl K) B // RegularOccurrence B h T}:ℝ) ≤
      ∑ U : RegularSpace B d,(Nat.card {T : Preservers B U.val //
        (restrictedOperator B U.val T).val.charpoly=h}:ℝ) := by
    exact_mod_cast regular_event_card_le_sum B h
  have hs : (Nat.card {T : SelfAdjointOperators (RingEquiv.refl K) B // RegularOccurrence B h T}:ℝ)*
      (Nat.card K:ℝ)^(N+d) ≤ (Nat.card (RegularSpace B d):ℝ)*(3*Nat.card (SelfAdjointOperators (RingEquiv.refl K) B)) := by
    calc
      _ ≤ (∑ U : RegularSpace B d,(Nat.card {T : Preservers B U.val //
          (restrictedOperator B U.val T).val.charpoly=h}:ℝ))*(Nat.card K:ℝ)^(N+d) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
      _ = ∑ U : RegularSpace B d,(Nat.card {T : Preservers B U.val //
          (restrictedOperator B U.val T).val.charpoly=h}:ℝ)*(Nat.card K:ℝ)^(N+d) := Finset.sum_mul ..
      _ ≤ ∑ _U : RegularSpace B d,3*(Nat.card (SelfAdjointOperators (RingEquiv.refl K) B):ℝ) :=
        Finset.sum_le_sum (fun U _=>hf U)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
  have hforget : Nat.card (RegularSpace B d) ≤ Nat.card {U : Submodule K V // Module.finrank K U=d} :=
    Nat.card_le_card_of_injective (fun U : RegularSpace B d=>⟨U.val,U.property.1⟩)
      (fun x y he=>Subtype.ext (congrArg (fun z : {U : Submodule K V // Module.finrank K U=d}=>z.val) he))
  have hg : (Nat.card (RegularSpace B d):ℝ) ≤ 4*(Nat.card K:ℝ)^N := by
    have hh := (Mathproof.Problem18ExtensionSubspaceFraction20260930.subspace_card_bounds (K:=K) (V:=V) d hd).2
    exact (show (Nat.card (RegularSpace B d):ℝ) ≤ Nat.card {U : Submodule K V // Module.finrank K U=d} by exact_mod_cast hforget).trans
      (by simpa only [Nat.card_eq_fintype_card] using hh)
  have ht := hs.trans (mul_le_mul_of_nonneg_right hg (by positivity))
  have hq : (0:ℝ)<Nat.card K := by exact_mod_cast (Nat.card_pos (α:=K))
  apply le_of_mul_le_mul_right (a:=(Nat.card K:ℝ)^N) _ (pow_pos hq N)
  rw [pow_add] at ht
  nlinarith

private theorem union_card {X : Type*} [Finite X] (A P Q : X→Prop)
    (h : ∀ x,A x→P x∨Q x) : Nat.card {x//A x} ≤ Nat.card {x//P x}+Nat.card {x//Q x} := by
  let f : {x//A x} → Sum {x//P x} {x//Q x} := fun x=>
    if hp : P x.val then Sum.inl ⟨x.val,hp⟩ else Sum.inr ⟨x.val,(h x.val x.property).resolve_left hp⟩
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    have hh := congrArg (Sum.elim (fun z : {x//P x}=>z.val) (fun z : {x//Q x}=>z.val)) he
    by_cases hx : P x.val <;> by_cases hy : P y.val <;> simpa [f,hx,hy] using hh
  simpa only [Nat.card_sum] using Nat.card_le_card_of_injective f hf

/-- Every actual full ordinary symmetric ensemble has irreducible occurrence at most
20/q^degree, in all characteristics and for every regular ambient form. -/
theorem irreducible_occurrence_bound (B : LinearMap.BilinForm K V) (hB : B.IsSymm)
    (hnB : B.Nondegenerate) (h : K[X]) (hm : h.Monic) (hi : Irreducible h)
    (hd : 2*h.natDegree ≤ Module.finrank K V) :
    (Nat.card {T : SelfAdjointOperators (RingEquiv.refl K) B // h∣T.val.charpoly}:ℝ)*
      (Nat.card K:ℝ)^h.natDegree ≤ 20*Nat.card (SelfAdjointOperators (RingEquiv.refl K) B) := by
  letI : Finite V := Finite.of_injective (Module.finBasis K V).equivFun (Module.finBasis K V).equivFun.injective
  letI : Finite (Module.End K V) := Finite.of_injective (fun T : Module.End K V=>(T:V→V)) DFunLike.coe_injective
  have hcover (T : SelfAdjointOperators (RingEquiv.refl K) B) (ht : h∣T.val.charpoly) :
      RegularOccurrence B h T ∨ IsotropicOccurrence B h T := by
    obtain ⟨U,hU,hdu,hχ,hreg|hiso⟩ :=
      Mathproof.Problem18SimpleSesquilinearWitness20261001.simple_primary_charpoly_witness
        (RingEquiv.refl K) T.val h hm hi ht B T.property
    · left
      have hnU : (B.restrict U).Nondegenerate := by
        have hl : (B.restrict U).SeparatingLeft := by
          intro x hx
          apply Subtype.ext
          have hz : x.val∈U⊓U.orthogonalBilin B :=
            ⟨x.property,fun y hy=>hB.isRefl.eq_zero (hx ⟨y,hy⟩)⟩
          exact hreg.le hz
        exact ⟨hl,fun x hx=>hl x (fun y=>(hB.restrict U).isRefl.eq_zero (hx y))⟩
      exact ⟨⟨U,hdu,hnU⟩,hU,hχ⟩
    · exact Or.inr ⟨U,hU,hdu,hχ,hiso⟩
  have hu := union_card (fun T : SelfAdjointOperators (RingEquiv.refl K) B=>h∣T.val.charpoly)
    (RegularOccurrence B h) (IsotropicOccurrence B h) hcover
  have hr := regular_occurrence_bound B hB hnB h hm hi (by omega)
  have hs := isotropic_occurrence_bound B hB hnB h hm hi hd
  have huR : (Nat.card {T : SelfAdjointOperators (RingEquiv.refl K) B // h∣T.val.charpoly}:ℝ) ≤
      (Nat.card {T : SelfAdjointOperators (RingEquiv.refl K) B // RegularOccurrence B h T}:ℝ)+
        Nat.card {T : SelfAdjointOperators (RingEquiv.refl K) B // IsotropicOccurrence B h T} := by exact_mod_cast hu
  have hmul := mul_le_mul_of_nonneg_right huR (show (0:ℝ) ≤ (Nat.card K:ℝ)^h.natDegree by positivity)
  nlinarith
end
end Mathproof.Problem18OrdinaryOccurrenceBound20261001
end

-- Module 587/1686: Mathproof.Meta.Problem18OrdinaryResidualUnion20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18OrdinaryResidualUnion20261001
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical Polynomial Module
open scoped BigOperators
open Mathproof.Problem18SelfAdjointBlockCount20260930
variable {K V ι : Type*} [Field K] [Fintype K] [Fintype ι]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The residual spectrum of every actual regular ordinary form, including an
alternating complement, has this uniform selected-factor union bound. -/
theorem residual_union_bound (B : LinearMap.BilinForm K V) (hB : B.IsSymm)
    (hnB : B.Nondegenerate) (g : ι→K[X])
    (hm : ∀ i,(g i).Monic) (hi : ∀ i,Irreducible (g i))
    (D : ℕ) (hlo : ∀ i,D≤(g i).natDegree)
    (hhi : ∀ i,2*(g i).natDegree≤Module.finrank K V) :
    (Nat.card {T : SelfAdjointOperators (RingEquiv.refl K) B //
        ¬IsCoprime (∏ i,g i) T.val.charpoly}:ℝ)*(Nat.card K:ℝ)^D ≤
      20*Nat.card ι*Nat.card (SelfAdjointOperators (RingEquiv.refl K) B) := by
  letI : Finite V := Finite.of_injective (Module.finBasis K V).equivFun (Module.finBasis K V).equivFun.injective
  letI : Finite (Module.End K V) := Finite.of_injective (fun T : Module.End K V=>(T:V→V)) DFunLike.coe_injective
  let X := SelfAdjointOperators (RingEquiv.refl K) B
  let P (T : X) := ¬IsCoprime (∏ i,g i) T.val.charpoly
  let Q (i : ι) (T : X) := g i∣T.val.charpoly
  have hcover (T : X) (ht : P T) : ∃ i,Q i T := by
    by_contra hn
    push_neg at hn
    apply ht
    exact IsCoprime.prod_left (fun i _=>(hi i).coprime_iff_not_dvd.mpr (hn i))
  let M : {T : X//P T} → ((i : ι) × {T : X//Q i T}) := fun T=>
    ⟨Classical.choose (hcover T.val T.property),T.val,Classical.choose_spec (hcover T.val T.property)⟩
  have hM : Function.Injective M := by
    intro S T he
    exact Subtype.ext (congrArg (fun z : (i : ι) × {T : X//Q i T}=>z.2.val) he)
  have hc := Nat.card_le_card_of_injective M hM
  rw [Nat.card_sigma] at hc
  have hr : (Nat.card {T : X//P T}:ℝ)≤∑ i:ι,(Nat.card {T : X//Q i T}:ℝ) := by exact_mod_cast hc
  have hq : (1:ℝ)≤Nat.card K := by exact_mod_cast (Nat.card_pos (α:=K))
  have hb (i : ι) : (Nat.card {T : X//Q i T}:ℝ)*(Nat.card K:ℝ)^D≤20*Nat.card X := by
    have h := Mathproof.Problem18OrdinaryOccurrenceBound20261001.irreducible_occurrence_bound
      B hB hnB (g i) (hm i) (hi i) (hhi i)
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (hlo i)) (by positivity)).trans h
  calc
    _ ≤ (∑ i:ι,(Nat.card {T : X//Q i T}:ℝ))*(Nat.card K:ℝ)^D :=
      mul_le_mul_of_nonneg_right hr (by positivity)
    _ = ∑ i:ι,(Nat.card {T : X//Q i T}:ℝ)*(Nat.card K:ℝ)^D := Finset.sum_mul ..
    _ ≤ ∑ _i:ι,20*(Nat.card X:ℝ) := Finset.sum_le_sum (fun i _=>hb i)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]; ring

/-- Actual residual coprimality probability, without an assumed residual law. -/
theorem residual_probability_bounds (B : LinearMap.BilinForm K V) (hB : B.IsSymm)
    (hnB : B.Nondegenerate) (g : ι→K[X])
    (hm : ∀ i,(g i).Monic) (hi : ∀ i,Irreducible (g i))
    (D : ℕ) (hlo : ∀ i,D≤(g i).natDegree)
    (hhi : ∀ i,2*(g i).natDegree≤Module.finrank K V) :
    let t := (Nat.card {T : SelfAdjointOperators (RingEquiv.refl K) B //
      IsCoprime (∏ i,g i) T.val.charpoly}:ℝ)/Nat.card (SelfAdjointOperators (RingEquiv.refl K) B)
    0≤t ∧ t≤1 ∧ 1-t≤20*Nat.card ι/(Nat.card K:ℝ)^D := by
  letI : Finite V := Finite.of_injective (Module.finBasis K V).equivFun (Module.finBasis K V).equivFun.injective
  letI : Finite (Module.End K V) := Finite.of_injective (fun T : Module.End K V=>(T:V→V)) DFunLike.coe_injective
  let X := SelfAdjointOperators (RingEquiv.refl K) B
  letI : Fintype X := Fintype.ofFinite _
  letI : Nonempty X := ⟨⟨0,by intro x y; simp⟩⟩
  let P (T : X) := IsCoprime (∏ i,g i) T.val.charpoly
  let r : ℝ := Nat.card {T : X//P T}
  let z : ℝ := Nat.card {T : X//¬P T}
  let s : ℝ := Nat.card X
  have hs : 0<s := by dsimp only [s]; exact_mod_cast (Nat.card_pos (α:=X))
  have htotal : r+z=s := by
    have hc := Fintype.card_subtype_compl P
    have hl := Fintype.card_subtype_le P
    have he : Fintype.card {T : X//P T}+Fintype.card {T : X//¬P T}=Fintype.card X := by omega
    simpa only [r,z,s,Nat.card_eq_fintype_card,Nat.cast_add] using congrArg (fun n:ℕ=>(n:ℝ)) he
  have hr : 0≤ r := by positivity
  have hz : 0≤z := by positivity
  change 0≤ r/s ∧ r/s≤1 ∧ 1-r/s≤_
  refine ⟨div_nonneg hr hs.le,(div_le_one hs).mpr (by linarith),?_⟩
  have hq : (0:ℝ)<Nat.card K := by exact_mod_cast (Nat.card_pos (α:=K))
  have hb := residual_union_bound B hB hnB g hm hi D hlo hhi
  change z*(Nat.card K:ℝ)^D≤20*Nat.card ι*s at hb
  apply (le_div_iff₀ (pow_pos hq D)).mpr
  apply le_of_mul_le_mul_right (a:=s) _ hs
  have he : (1-r/s)*(Nat.card K:ℝ)^D*s=z*(Nat.card K:ℝ)^D := by
    field_simp [hs.ne']
    nlinarith [htotal]
  rw [he]
  exact hb
end
end Mathproof.Problem18OrdinaryResidualUnion20261001
end

-- Module 588/1686: Mathproof.Meta.Problem18OrthogonalRelativeProducts20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18OrthogonalRelativeProducts20261001
noncomputable section
open scoped BigOperators
open Mathproof.Problem18OddOrderBounds20260930
open Mathproof.Problem18CharTwoOrderBounds20260930
open Mathproof.Problem18ClassicalOrderRatios20260930

/-- A tail of the actual even-power order product is uniformly close to one. -/
theorem even_power_tail_error (q : ℝ) (hq : 2 ≤ q) (m k : ℕ) (hm : 1 ≤ m) :
    |(∏ j∈Finset.range k,(1-(q^(2*(m+j+1)))⁻¹))-1| ≤ 2*(q^m)⁻¹ := by
  let r := q⁻¹
  have hq0 : 0<q := by linarith
  have hr : 0 ≤ r := inv_nonneg.mpr hq0.le
  have hh : r ≤ 1/2 := by
    dsimp only [r]
    rw [inv_eq_one_div]
    exact (div_le_iff₀ hq0).mpr (by linarith)
  have hb : r^m ≤ 1/2 := (pow_le_pow_of_le_one hr (by linarith) hm).trans (by simpa using hh)
  have hs : (∑ j∈Finset.range k,|-((q^(2*(m+j+1)))⁻¹)|) ≤ r^m := by
    calc
      _ = ∑ j∈Finset.range k,r^(2*(m+j+1)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [abs_neg,abs_of_nonneg (by positivity),inv_pow]
      _  ≤  ∑ j∈Finset.range k,r^(m+(j+1)) := Finset.sum_le_sum (fun j _ =>
        pow_le_pow_of_le_one hr (by linarith) (by omega))
      _ = r^m*(∑ j∈Finset.range k,r^(j+1)) := by simp_rw [pow_add]; rw [Finset.mul_sum]
      _  ≤  r^m*1 := mul_le_mul_of_nonneg_left (geometric_error_sum r hr hh k) (pow_nonneg hr m)
      _ = r^m := mul_one _
  simpa only [sub_eq_add_neg,r,inv_pow] using
    finite_product_error (Finset.range k) (fun j => -((q^(2*(m+j+1)))⁻¹))
      (r^m) (pow_nonneg hr m) hb hs

/-- Exact separation of the stable prefix and the actual even-power tail. -/
theorem even_power_product_split (q : ℝ) (m k : ℕ) :
    evenPowerProduct q (m+k)=evenPowerProduct q m*
      ∏ j∈Finset.range k,(1-(q^(2*(m+j+1)))⁻¹) := by
  simp only [evenPowerProduct,Finset.prod_range_add]

/-- Parity and discriminant corrections preserve the small tail error. -/
theorem corrected_ratio_error (δ a b t : ℝ) (hδ : 0 ≤ δ) (hh : δ ≤ 1/4)
    (ha : |a| ≤ δ) (hb : |b| ≤ δ) (ht : |t-1| ≤ 2*δ) :
    |(1+a)*t/(1+b)-1| ≤ 8*δ := by
  obtain ⟨ha0,ha1⟩ := abs_le.mp ha
  obtain ⟨hb0,hb1⟩ := abs_le.mp hb
  obtain ⟨ht0,ht1⟩ := abs_le.mp ht
  have hden : 0<1+b := by linarith
  have hamin : 0 ≤ 1-δ := by linarith
  have htmin : 0 ≤ 1-2*δ := by linarith
  have hmul0 : (1-δ)*(1-2*δ) ≤ (1+a)*t :=
    mul_le_mul (by linarith) (by linarith) htmin (by linarith)
  have hmul1 : (1+a)*t ≤ (1+δ)*(1+2*δ) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hs : δ^2 ≤ δ/4 := by nlinarith [mul_le_mul_of_nonneg_left hh hδ]
  apply abs_le.mpr
  constructor
  · apply le_sub_iff_add_le.mpr
    apply (le_div_iff₀ hden).mpr
    nlinarith [mul_le_mul_of_nonneg_left hb1 hδ]
  · apply sub_le_iff_le_add.mpr
    apply (div_le_iff₀ hden).mpr
    nlinarith [mul_le_mul_of_nonneg_left hb0 hδ]
end
end Mathproof.Problem18OrthogonalRelativeProducts20261001
end

-- Module 589/1686: Mathproof.Meta.Problem18OddRelativeOrder20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18OddRelativeOrder20261001
noncomputable section
open scoped BigOperators
open Mathproof.Problem18OddOrderBounds20260930
open Mathproof.Problem18OddFormOrderProduct20260930
open Mathproof.Problem18WeightedOddSphereCard20260930
open Mathproof.Problem18OrthogonalRelativeProducts20261001
open Mathproof.Problem18FormEmbeddingFiber20260930
variable {K : Type*} [Field K] [Fintype K]

/-- Every positive-dimensional actual odd symmetric form has the same stable product,
with its parity/determinant correction explicitly bounded. -/
theorem diagonal_order_profile (hodd : ringChar K≠2) {n : ℕ} (hn : 0<n)
    (a : Fin n → K) (ha : ∀ i,a i≠0) :
    ∃ ε : ℝ,|ε| ≤ ((Nat.card K:ℝ)^(n/2))⁻¹ ∧
      (order a:ℝ)=2*(1+ε)*(Nat.card K:ℝ)^(n.choose 2)*evenPowerProduct (Nat.card K) ((n-1)/2) := by
  classical
  have hq : 0<(Nat.card K:ℝ) := by exact_mod_cast (Nat.card_pos (α:=K))
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · obtain ⟨m,hm⟩ : ∃ m,n=2*m+2 := ⟨(n-2)/2,by omega⟩
    subst n
    refine ⟨-(quadraticChar K (discriminant a):ℝ)/(Nat.card K:ℝ)^(m+1),?_,?_⟩
    · have hd : |(quadraticChar K (discriminant a):ℝ)|=1 := by
        rcases quadraticChar_dichotomy (discriminant_nonzero a ha) with h | h <;> rw [h] <;> norm_num
      rw [abs_div,abs_neg,hd,abs_of_pos (pow_pos hq _),show (2*m+2)/2=m+1 by omega]
      exact le_of_eq (one_div _)
    · rw [even_order_normalized hodd m a ha,show (2*m+2-1)/2=m by omega]
      simp only [neg_div,sub_eq_add_neg]
  · obtain ⟨m,hm⟩ : ∃ m,n=2*m+1 := ⟨n/2,by omega⟩
    subst n
    refine ⟨0,by simp only [abs_zero]; positivity,?_⟩
    rw [odd_order_normalized hodd m a ha,show (2*m+1-1)/2=m by omega]
    simp

/-- Actual odd orthogonal order quotients approach their leading q-power uniformly
in both parity and determinant class. -/
theorem diagonal_order_ratio_error (hodd : ringChar K≠2) {n c : ℕ} (hc : 8 ≤ c) (hcn : c ≤ n)
    (a : Fin n → K) (b : Fin c → K) (ha : ∀ i,a i≠0) (hb : ∀ i,b i≠0) :
    |(order a:ℝ)/((order b:ℝ)*(Nat.card K:ℝ)^(n.choose 2-c.choose 2))-1| ≤
      8*((Nat.card K:ℝ)^(c/4))⁻¹ := by
  classical
  let q : ℝ := Nat.card K
  have hq : 2 ≤ q := by dsimp only [q]; exact_mod_cast (Finite.one_lt_card (α:=K))
  have hq0 : 0<q := by linarith
  have hq1 : 1 ≤ q := by linarith
  let δ := (q^(c/4))⁻¹
  obtain ⟨x,hx,hax⟩ := diagonal_order_profile hodd (by omega : 0<n) a ha
  obtain ⟨y,hy,hby⟩ := diagonal_order_profile hodd (by omega : 0<c) b hb
  have hδ0 : 0 ≤ δ := by positivity
  have hδ : δ ≤ 1/4 := by
    have hpow : 4 ≤ q^(c/4) := calc
      4=2^2 := by norm_num
      _ ≤ q^2 := pow_le_pow_left₀ (by norm_num) hq 2
      _ ≤ q^(c/4) := pow_le_pow_right₀ hq1 (by omega)
    dsimp only [δ]
    rw [inv_eq_one_div]
    exact (div_le_iff₀ (pow_pos hq0 _)).mpr (by nlinarith)
  have hx' : |x| ≤ δ := hx.trans (inv_le_inv₀ (pow_pos hq0 _) (pow_pos hq0 _) |>.mpr
    (pow_le_pow_right₀ hq1 (by omega : c/4 ≤ n/2)))
  have hy' : |y| ≤ δ := hy.trans (inv_le_inv₀ (pow_pos hq0 _) (pow_pos hq0 _) |>.mpr
    (pow_le_pow_right₀ hq1 (by omega : c/4 ≤ c/2)))
  let m := (c-1)/2
  let k := (n-1)/2-m
  have hmk : m+k=(n-1)/2 := by dsimp [m,k]; omega
  let t := ∏ j∈Finset.range k,(1-(q^(2*(m+j+1)))⁻¹)
  have ht : |t-1| ≤ 2*δ := (even_power_tail_error q hq m k (by dsimp [m]; omega)).trans
    (mul_le_mul_of_nonneg_left (inv_le_inv₀ (pow_pos hq0 _) (pow_pos hq0 _) |>.mpr
      (pow_le_pow_right₀ hq1 (by dsimp [m]; omega : c/4 ≤ m))) (by norm_num))
  have hpref : evenPowerProduct q m≠0 := ne_of_gt
    ((Real.exp_pos (-2)).trans_le (even_power_product_bounds q hq m).1)
  have hden : 1+y≠0 := by have h := abs_le.mp hy'; linarith
  have hchoose : c.choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 hcn
  have hpow : q^(n.choose 2)=q^(c.choose 2)*q^(n.choose 2-c.choose 2) := by
    rw [←pow_add,Nat.add_sub_of_le hchoose]
  have heq : (order a:ℝ)/((order b:ℝ)*q^(n.choose 2-c.choose 2))=(1+x)*t/(1+y) := by
    rw [hax,hby,←hmk,even_power_product_split,hpow]
    change (2*(1+x)*(q^(c.choose 2)*q^(n.choose 2-c.choose 2))*(evenPowerProduct q m*t))/
      ((2*(1+y)*q^(c.choose 2)*evenPowerProduct q m)*q^(n.choose 2-c.choose 2))=_
    field_simp
    <;> ring
  rw [heq]
  exact corrected_ratio_error δ x y t hδ0 hδ hx' hy' ht

/-- The near-one quotient applies to every actual regular symmetric ambient form
and every actual regular complement, retaining both determinant classes. -/
theorem symmetric_order_ratio_error {V W : Type*}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (hodd : ringChar K≠2) (B : LinearMap.BilinForm K V) (C : LinearMap.BilinForm K W)
    (hB : B.IsSymm) (hC : C.IsSymm) (hnB : B.Nondegenerate) (hnC : C.Nondegenerate)
    (hc : 8 ≤ Module.finrank K W) (hcn : Module.finrank K W ≤ Module.finrank K V) :
    |(Nat.card (Isometries (RingEquiv.refl K) B):ℝ)/
      ((Nat.card (Isometries (RingEquiv.refl K) C):ℝ)*
        (Nat.card K:ℝ)^((Module.finrank K V).choose 2-(Module.finrank K W).choose 2))-1| ≤
      8*((Nat.card K:ℝ)^(Module.finrank K W/4))⁻¹ := by
  obtain ⟨a,ha,heB⟩ := Mathproof.Problem18OddFormCoordinates20260930.exists_diagonal_order
    B hB hnB (Ring.two_ne_zero hodd)
  obtain ⟨b,hb,heC⟩ := Mathproof.Problem18OddFormCoordinates20260930.exists_diagonal_order
    C hC hnC (Ring.two_ne_zero hodd)
  rw [heB,heC]
  simpa only [order,Int.cast_natCast] using diagonal_order_ratio_error hodd hc hcn a b ha hb

end
end Mathproof.Problem18OddRelativeOrder20261001
end

-- Module 590/1686: Mathproof.Meta.Problem18OddFormClassCard20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
namespace Mathproof.Problem18OddFormClassCard20261001
noncomputable section
open Mathproof.Problem18RegularFormClasses20261001
open Mathproof.Problem18OddFormClassRepresentatives20261001
open Mathproof.Problem18AtlasDeterminantProduct20261001

/-- Both actual determinant classes occur in every positive odd-field dimension. -/
theorem odd_class_card_eq_two {K : Type*} [Field K] [Fintype K]
    (hodd : ringChar K ≠ 2) (n : ℕ) (hn : 0 < n) :
    Nat.card (FormClass K n)=2 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let f (c : SquareClass K) : FormClass K (m+1) :=
    Quotient.mk _ ⟨modelForm m c,modelForm_symmetric m c,modelForm_nondegenerate m c⟩
  have hf : Function.Injective f := by
    intro c d he
    exact (models_isometric_iff hodd m c d).mp (Quotient.exact he)
  have hl := Nat.card_le_card_of_injective f hf
  rw [model_index_card hodd] at hl
  exact Nat.le_antisymm (odd_class_card_le_two K hodd (m+1)) hl
/-- The two determinant classes classify all actual positive-dimensional regular
symmetric forms, with the surjectivity witnesses given by the audited diagonal models. -/
theorem determinantClassMap_bijective {K : Type*} [Field K] [Fintype K]
    (hodd : ringChar K ≠ 2) (n : ℕ) (hn : 0<n) :
    Function.Bijective (determinantClassMap K hodd (n:=n)) := by
  constructor
  · intro c d
    refine Quotient.inductionOn₂ c d ?_
    intro B C h
    apply Quotient.sound
    exact (Mathproof.Problem18DeterminantClassIsometry20261001.determinantClass_eq_iff_isometry
      hodd B.val C.val (Pi.basisFun K _) (Pi.basisFun K _)
      B.property.1 C.property.1 B.property.2 C.property.2).mp h
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    intro c
    refine ⟨Quotient.mk _ ⟨modelForm m c,modelForm_symmetric m c,modelForm_nondegenerate m c⟩,?_⟩
    exact modelForm_determinantClass m c
end
end Mathproof.Problem18OddFormClassCard20261001
end

-- Module 591/1686: Mathproof.Meta.Problem18AnchorMetricSplit20261001
/- Clean-room rewrite (2026-10-04); no third-party code.
Anchor-metric splitting: a regular metric decomposes as a prescribed hyperbolic
summand plus an explicit residual model. -/
section
set_option autoImplicit false
namespace Mathproof.Problem18AnchorMetricSplit20261001
noncomputable section
open Classical Module Matrix
open scoped BigOperators
open Mathproof.Problem18FormEmbeddingFiber20260930
open Mathproof.Problem18AtlasDeterminantProduct20261001
open Mathproof.Problem18OddFormClassRepresentatives20261001
open Mathproof.Problem18HyperbolicGramCoordinates20260930
variable {K V : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
set_option backward.isDefEq.respectTransparency false

private theorem hyperbolic_symmetric (m : ℕ) :
    (hyperbolicMetric m (1:K)).toBilin'.IsSymm := by
  apply Matrix.isSymm_toBilin'_iff_isSymm.mpr
  apply Matrix.IsSymm.reindex
  ext i j
  cases i <;> cases j <;> simp [metricBlocks,Matrix.fromBlocks,Matrix.transpose_apply,Matrix.one_apply,eq_comm]

theorem sum_nondegenerate {W : Type*} [AddCommGroup W] [Module K W]
    (B : LinearMap.BilinForm K V) (C : LinearMap.BilinForm K W)
    (hnB : B.Nondegenerate) (hnC : C.Nondegenerate) :
    (sumForm (RingEquiv.refl K) B C).Nondegenerate := by
  constructor
  · intro x hx
    apply Prod.ext
    · apply hnB.1
      intro y
      have hh := hx (y,0)
      change B x.1 y+C x.2 0=0 at hh
      simpa using hh
    · apply hnC.1
      intro y
      have hh := hx (0,y)
      change B x.1 0+C x.2 y=0 at hh
      simpa using hh
  · intro x hx
    apply Prod.ext
    · apply hnB.2
      intro y
      have hh := hx (y,0)
      change B y x.1+C 0 x.2=0 at hh
      simpa using hh
    · apply hnC.2
      intro y
      have hh := hx (0,y)
      change B 0 x.1+C y x.2=0 at hh
      simpa using hh

/-- The determinant class of an orthogonal sum in the concatenated coordinate
basis is the product of the two determinant classes (block-diagonal Gram matrix). -/
theorem sum_determinantClass {n s : ℕ}
    (B : LinearMap.BilinForm K (Fin n→K)) (C : LinearMap.BilinForm K (Fin s→K))
    (hnB : B.Nondegenerate) (hnC : C.Nondegenerate) :
    determinantClass (sumForm (RingEquiv.refl K) B C) (sum_nondegenerate B C hnB hnC)
      (((Pi.basisFun K (Fin n)).prod (Pi.basisFun K (Fin s))).reindex finSumFinEquiv)=
    determinantClass B hnB (Pi.basisFun K (Fin n))*determinantClass C hnC (Pi.basisFun K (Fin s)) := by
  rw [determinantClass_reindex]
  unfold determinantClass
  rw [← map_mul]
  congr 1
  apply Units.ext
  simp only [gramUnit, Units.val_mul, Units.val_mk0]
  have hm : LinearMap.BilinForm.toMatrix ((Pi.basisFun K (Fin n)).prod (Pi.basisFun K (Fin s)))
      (sumForm (RingEquiv.refl K) B C : LinearMap.BilinForm K ((Fin n→K)×(Fin s→K))) =
      Matrix.fromBlocks (LinearMap.BilinForm.toMatrix (Pi.basisFun K (Fin n)) B) 0 0
        (LinearMap.BilinForm.toMatrix (Pi.basisFun K (Fin s)) C) := by
    ext (i | i) (j | j) <;>
      simp only [LinearMap.BilinForm.toMatrix_apply, Module.Basis.prod_apply, Sum.elim_inl,
        Sum.elim_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply] <;>
      exact (sumForm_apply (RingEquiv.refl K) B C _ _).trans (by simp)
  rw [hm, Matrix.det_fromBlocks_zero₂₁]

/-- Every odd-field regular symmetric metric admits the prescribed number of
hyperbolic pairs as soon as one residual dimension remains. -/
theorem odd_anchor_metric_split (hodd : ringChar K≠2) (m r : ℕ)
    (B : LinearMap.BilinForm K V) (hs : B.IsSymm) (hn : B.Nondegenerate)
    (b : Module.Basis (Fin ((m+m)+(r+1))) K V) :
    ∃ c : SquareClass K,
      ∃ e : ((Fin (m+m)→K)×(Fin (r+1)→K)) ≃ₗ[K] V,
        ∀ x y,B (e x) (e y)=sumForm (RingEquiv.refl K)
          (hyperbolicMetric m (1:K)).toBilin' (modelForm r c) x y := by
  let H := (hyperbolicMetric m (1:K)).toBilin'
  have hnH : H.Nondegenerate := LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr
    (hyperbolicMetric_det_ne_zero m (1:K) one_ne_zero)
  let c := determinantClass B hn b / determinantClass H hnH (Pi.basisFun K (Fin (m+m)))
  let C := modelForm r c
  have hnC : C.Nondegenerate := modelForm_nondegenerate r c
  let A : LinearMap.BilinForm K ((Fin (m+m)→K)×(Fin (r+1)→K)) := sumForm (RingEquiv.refl K) H C
  have hnA : A.Nondegenerate := sum_nondegenerate H C hnH hnC
  have hsA : A.IsSymm := ⟨fun x y=>congrArg₂ (·+·)
    ((hyperbolic_symmetric m).eq x.1 y.1) ((modelForm_symmetric r c).eq x.2 y.2)⟩
  let bA := ((Pi.basisFun K (Fin (m+m))).prod (Pi.basisFun K (Fin (r+1)))).reindex finSumFinEquiv
  have hd : determinantClass A hnA bA=determinantClass B hn b := by
    rw [sum_determinantClass H C hnH hnC,modelForm_determinantClass]
    dsimp only [c]
    exact mul_div_cancel (determinantClass H hnH (Pi.basisFun K (Fin (m+m)))) (determinantClass B hn b)
  obtain ⟨e,he⟩ := (Mathproof.Problem18DeterminantClassIsometry20261001.determinantClass_eq_iff_isometry
    hodd A B bA b hsA hs hnA hn).mp hd
  exact ⟨c,e,he⟩
private theorem modelForm_not_alt (r : ℕ) (c : SquareClass K) : ¬(modelForm r c).IsAlt := by
  intro h
  have hh := h (Pi.single (0 : Fin (r+1)) 1)
  have hz : modelCoefficients r c 0=0 := by
    simpa [modelForm,Mathproof.Problem18DiagonalFormOrder20260930.diagonalForm_apply, Pi.single_apply] using hh
  exact modelCoefficients_nonzero r c 0 hz

/-- The same prescribed hyperbolic summand exists in every characteristic-two
nonalternating regular metric; its residual model is constructed explicitly. -/
theorem charTwo_anchor_metric_split [CharP K 2] (m r : ℕ)
    (B : LinearMap.BilinForm K V) (hs : B.IsSymm) (hn : B.Nondegenerate) (ha : ¬B.IsAlt)
    (b : Module.Basis (Fin ((m+m)+(r+1))) K V) :
    ∃ e : ((Fin (m+m)→K)×(Fin (r+1)→K)) ≃ₗ[K] V,
      ∀ x y,B (e x) (e y)=sumForm (RingEquiv.refl K)
        (hyperbolicMetric m (1:K)).toBilin' (modelForm r (1 : SquareClass K)) x y := by
  let H := (hyperbolicMetric m (1:K)).toBilin'
  have hnH : H.Nondegenerate := LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr
    (hyperbolicMetric_det_ne_zero m (1:K) one_ne_zero)
  let C := modelForm r (1 : SquareClass K)
  have hnC : C.Nondegenerate := modelForm_nondegenerate r 1
  let A : LinearMap.BilinForm K ((Fin (m+m)→K)×(Fin (r+1)→K)) := sumForm (RingEquiv.refl K) H C
  have hnA : A.Nondegenerate := sum_nondegenerate H C hnH hnC
  have hsA : A.IsSymm := ⟨fun x y=>congrArg₂ (·+·)
    ((hyperbolic_symmetric m).eq x.1 y.1) ((modelForm_symmetric r (1 : SquareClass K)).eq x.2 y.2)⟩
  have haA : ¬A.IsAlt := by
    intro h
    apply modelForm_not_alt r (1 : SquareClass K)
    intro x
    have hh := h (0,x)
    change H 0 0+C x x=0 at hh
    simpa using hh
  letI : Finite V := Finite.of_injective b.equivFun b.equivFun.injective
  have hdV : Module.finrank K V=(m+m)+(r+1) := by simpa using b.equivFun.finrank_eq
  apply Mathproof.Problem18CharTwoNonalternating20260930.nonalternating_isometry_of_finrank_eq
    A B hsA hs hnA hn haA ha
  simpa using hdV.symm
/-- Every actual Hermitian metric admits any dimensionally admissible prescribed
hyperbolic summand; no norm-solving or model-isometry premise is supplied. -/
theorem hermitian_anchor_metric_split [StarRing K]
    {F : Type*} [Field F] [Fintype F] [Algebra F K]
    (hcard : Nat.card K=Nat.card F^2) (hstar : ∀ x : K,star x=x^Nat.card F)
    (m r : ℕ) (B : V →ₗ⋆[K] V →ₗ[K] K) (hs : B.IsSymm) (hn : B.Nondegenerate)
    (b : Module.Basis (Fin ((m+m)+r)) K V) :
    ∃ e : ((Fin (m+m)→K)×(Fin r→K)) ≃ₗ[K] V,
      ∀ x y,B (e x) (e y)=sumForm (starRingAut : K ≃+* K)
        (Mathproof.Problem18ClassicalOrbitBoundary20260930.matrixHermitian (hyperbolicMetric m (1:K)))
        (Mathproof.Problem18UnitaryFinalFactor20260930.standardHermitian r) x y := by
  have hmH : (hyperbolicMetric m (1:K)).IsHermitian := by
    apply Matrix.IsHermitian.reindex
    ext i j
    cases i <;> cases j <;> simp [metricBlocks,Matrix.fromBlocks,Matrix.conjTranspose_apply,Matrix.one_apply,eq_comm,apply_ite]
  let H := Mathproof.Problem18ClassicalOrbitBoundary20260930.matrixHermitian (hyperbolicMetric m (1:K))
  have hsH : H.IsSymm := Mathproof.Problem18ClassicalOrbitBoundary20260930.matrixHermitian_symm hmH
  have hnH : H.Nondegenerate := by
    have hh : H.SeparatingLeft := Mathproof.Problem18ClassicalOrbitBoundary20260930.matrixHermitian_separating
      (hyperbolicMetric_det_ne_zero m (1:K) one_ne_zero)
    exact ⟨hh,fun x hx=>hh x (fun y=>hsH.isRefl.eq_zero (hx y))⟩
  let C := Mathproof.Problem18UnitaryFinalFactor20260930.standardHermitian (K:=K) r
  have hsC : C.IsSymm := Mathproof.Problem18UnitaryFinalFactor20260930.standardHermitian_symm r
  have hnC : C.Nondegenerate := by
    have hh : C.SeparatingLeft := Mathproof.Problem18UnitaryFinalFactor20260930.standardHermitian_separating r
    exact ⟨hh,fun x hx=>hh x (fun y=>hsC.isRefl.eq_zero (hx y))⟩
  let A := sumForm (starRingAut : K ≃+* K) H C
  have hsA : A.IsSymm := Mathproof.Problem18HermitianOccurrenceBound20261001.sum_symmetric H C hsH hsC
  have hnA : A.Nondegenerate := Mathproof.Problem18HermitianOccurrenceBound20261001.sum_nondegenerate H C hnH hnC
  apply Problem18HermitianRegularWitt20260929.exists_isometry_equiv_of_finrank_eq
    hcard hstar A B hsA hs hnA.1 hn.1
  have hdV : Module.finrank K V=(m+m)+r := by simpa using b.equivFun.finrank_eq
  simpa using hdV.symm
end
end Mathproof.Problem18AnchorMetricSplit20261001
end

-- Module 592/1686: Mathproof.Meta.Problem18OrdinaryCompatibleClasses20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18OrdinaryCompatibleClasses20261001
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical Module
open Mathproof.Problem18AtlasDeterminantProduct20261001
open Mathproof.Problem18DeterminantClassIsometry20261001
open Mathproof.Problem18RegularFormClasses20261001
open Mathproof.Problem18OddFormClassCard20261001
open Mathproof.Problem18FormEmbeddingFiber20260930
open Mathproof.Problem18AnchorMetricSplit20261001
variable {K V : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Compatibility means an actual isometry of the orthogonal direct sum with
its input ambient form. -/
def Compatible {n s : ℕ} (H : LinearMap.BilinForm K V)
    (cd : FormClass K n × FormClass K s) : Prop :=
  ∃ e : ((Fin n→K)×(Fin s→K)) ≃ₗ[K] V,
    ∀ x y,H (e x) (e y)=(representative K cd.1).val x.1 y.1+(representative K cd.2).val x.2 y.2

private theorem representative_determinant (hodd : ringChar K ≠ 2) {n : ℕ}
    (c : FormClass K n) :
    determinantClass (representative K c).val (representative K c).property.2 (Pi.basisFun K (Fin n))=
      determinantClassMap K hodd c := by
  exact congrArg (determinantClassMap K hodd) (Quotient.out_eq' c)

/-- The determinant-product lemma (Problem18AtlasDeterminantProduct20261001, clean-room) identifies the exact
compatible class pairs. -/
theorem odd_compatible_iff (hodd : ringChar K ≠ 2) {n s : ℕ}
    (H : LinearMap.BilinForm K V) (hH : H.IsSymm) (hnH : H.Nondegenerate)
    (b : Module.Basis (Fin (n+s)) K V) (cd : FormClass K n × FormClass K s) :
    Compatible H cd ↔ determinantClassMap K hodd cd.1*determinantClassMap K hodd cd.2=
      determinantClass H hnH b := by
  let B := (representative K cd.1).val
  let C := (representative K cd.2).val
  have hnB : B.Nondegenerate := (representative K cd.1).property.2
  have hnC : C.Nondegenerate := (representative K cd.2).property.2
  let A : LinearMap.BilinForm K ((Fin n→K)×(Fin s→K)) := sumForm (RingEquiv.refl K) B C
  have hnA : A.Nondegenerate := sum_nondegenerate B C hnB hnC
  have hA : A.IsSymm := ⟨fun x y=>congrArg₂ (·+·)
    ((representative K cd.1).property.1.eq x.1 y.1)
    ((representative K cd.2).property.1.eq x.2 y.2)⟩
  let bA := ((Pi.basisFun K (Fin n)).prod (Pi.basisFun K (Fin s))).reindex finSumFinEquiv
  have hh := determinantClass_eq_iff_isometry hodd A H bA b hA hH hnA hnH
  rw [sum_determinantClass B C hnB hnC,representative_determinant hodd,
    representative_determinant hodd] at hh
  exact hh.symm

/-- Exactly two actual source/complement class pairs fit every odd-field
ambient form when both dimensions are positive. No class is omitted or counted twice. -/
theorem odd_compatible_card_eq_two (hodd : ringChar K ≠ 2) {n s : ℕ}
    (hn : 0<n) (hs : 0<s)
    (H : LinearMap.BilinForm K V) (hH : H.IsSymm) (hnH : H.Nondegenerate)
    (b : Module.Basis (Fin (n+s)) K V) :
    Nat.card {cd : FormClass K n × FormClass K s // Compatible H cd}=2 := by
  let f : {cd : FormClass K n × FormClass K s // Compatible H cd} → FormClass K n := fun cd=>cd.val.1
  have hf : Function.Bijective f := by
    constructor
    · intro cd ce he
      apply Subtype.ext
      apply Prod.ext he
      apply (determinantClassMap_bijective hodd s hs).injective
      have hd := (odd_compatible_iff hodd H hH hnH b cd.val).mp cd.property
      have hc := (odd_compatible_iff hodd H hH hnH b ce.val).mp ce.property
      change cd.val.1=ce.val.1 at he
      rw [he] at hd
      exact mul_left_cancel (hd.trans hc.symm)
    · intro c
      obtain ⟨d,hd⟩ := (determinantClassMap_bijective hodd s hs).surjective
        ((determinantClassMap K hodd c)⁻¹*determinantClass H hnH b)
      refine ⟨⟨(c,d),(odd_compatible_iff hodd H hH hnH b (c,d)).mpr ?_⟩,rfl⟩
      rw [hd]
      simp only [←mul_assoc,mul_inv_cancel,mul_one,one_mul]
  rw [Nat.card_congr (Equiv.ofBijective f hf)]
  exact odd_class_card_eq_two hodd n hn
/-- The characteristic-two nonalternating source class is unique whenever it
occurs, by the actual audited form classifier. -/
theorem charTwo_nonalternating_class_unique [CharP K 2] {n : ℕ}
    (c d : FormClass K n) (hc : ¬(representative K c).val.IsAlt)
    (hd : ¬(representative K d).val.IsAlt) : c=d := by
  apply (representative_isometric_iff K c d).mp
  exact Mathproof.Problem18CharTwoNonalternating20260930.nonalternating_isometry_of_finrank_eq
    (representative K c).val (representative K d).val
    (representative K c).property.1 (representative K d).property.1
    (representative K c).property.2 (representative K d).property.2 hc hd rfl

/-- Every actual complement type, including the alternating one, is compatible
with a nonalternating source inside a nonalternating ambient form. -/
theorem charTwo_compatible [CharP K 2] {n s : ℕ}
    (H : LinearMap.BilinForm K V) (hH : H.IsSymm) (hnH : H.Nondegenerate) (haH : ¬H.IsAlt)
    (b : Module.Basis (Fin (n+s)) K V) (cd : FormClass K n × FormClass K s)
    (haB : ¬(representative K cd.1).val.IsAlt) : Compatible H cd := by
  letI : Finite V := Finite.of_injective b.equivFun b.equivFun.injective
  let B := (representative K cd.1).val
  let C := (representative K cd.2).val
  let A : LinearMap.BilinForm K ((Fin n→K)×(Fin s→K)) := sumForm (RingEquiv.refl K) B C
  have hnA : A.Nondegenerate := sum_nondegenerate B C
    (representative K cd.1).property.2 (representative K cd.2).property.2
  have hA : A.IsSymm := ⟨fun x y=>congrArg₂ (·+·)
    ((representative K cd.1).property.1.eq x.1 y.1)
    ((representative K cd.2).property.1.eq x.2 y.2)⟩
  have haA : ¬A.IsAlt := by
    intro hh
    apply haB
    intro x
    have hz := hh (x,0)
    change B x x+C 0 0=0 at hz
    simpa using hz
  apply Mathproof.Problem18CharTwoNonalternating20260930.nonalternating_isometry_of_finrank_eq
    A H hA hH hnA hnH haA haH
  rw [Module.finrank_prod]
  simpa using b.equivFun.finrank_eq.symm

end
end Mathproof.Problem18OrdinaryCompatibleClasses20261001
end

-- Module 593/1686: Mathproof.Meta.Problem18OrdinaryOddJointEstimate20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18OrdinaryOddJointEstimate20261001
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical Polynomial Module
open scoped BigOperators
open Mathproof.Problem18FormEmbeddingFiber20260930
open Mathproof.Problem18SelfAdjointBlockCount20260930
open Mathproof.Problem18RegularFormClasses20261001
open Mathproof.Problem18OrdinaryIntrinsicPartition20261001
open Mathproof.Problem18OrdinarySampleNormalization20261001
variable {K V ι : Type*} [Field K] [Fintype K] [Fintype ι] [Nonempty ι]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

private theorem product_error_m0592 (R t δ ε : ℝ) (ht0 : 0≤t) (ht1 : t≤1)
    (hR : |R-1|≤δ) (ht : 1-t≤ε) : |R*t-1|≤δ+ε := by
  have hd : 0≤δ := (abs_nonneg _).trans hR
  calc
    |R*t-1|=|(R-1)*t+(t-1)| := by congr 1; ring
    _ ≤ |(R-1)*t|+|t-1| := abs_add_le _ _
    _ = |R - 1| * t+(1-t) := by
      rw [abs_mul,abs_of_nonneg ht0,abs_of_nonpos (by linarith : t-1≤0)]
      ring
    _ ≤ δ*t+ε := add_le_add (mul_le_mul_of_nonneg_right hR ht0) ht
    _ ≤ δ+ε := by nlinarith

/-- A complete actual odd-field class summand has the expected half-weight,
with uniform complement-order and residual-spectrum errors. -/
theorem classified_joint_estimate (g : ι→K[X]) [∀ i,Fact (Irreducible (g i))]
    (hodd : ringChar K ≠ 2) (hm : ∀ i,(g i).Monic)
    (hcop : Pairwise (fun i j=>IsCoprime (g i) (g j)))
    (H : LinearMap.BilinForm K V) (hH : H.IsSymm) (hnH : H.Nondegenerate)
    (hc : (∏ i,g i).natDegree+8≤Module.finrank K V)
    (cd : FormClass K (∏ i,g i).natDegree × FormClass K (Module.finrank K V-(∏ i,g i).natDegree))
    (e : ((Fin (∏ i,g i).natDegree→K) × (Fin (Module.finrank K V-(∏ i,g i).natDegree)→K)) ≃ₗ[K] V)
    (he : ∀ x y,H (e x) (e y)=(representative K cd.1).val x.1 y.1+(representative K cd.2).val x.2 y.2)
    (D : ℕ) (hlo : ∀ i,D≤(g i).natDegree)
    (hhi : ∀ i,2*(g i).natDegree≤Module.finrank K V-(∏ i,g i).natDegree) :
    |2*((Nat.card {S : SelfAdjointOperators (RingEquiv.refl K) H //
        ClassifiedEvent H (∏ i,g i) cd S}:ℝ)/Nat.card (SelfAdjointOperators (RingEquiv.refl K) H))*
        (Nat.card K:ℝ)^(∏ i,g i).natDegree-1| ≤
      8*((Nat.card K:ℝ)^((Module.finrank K V-(∏ i,g i).natDegree)/4))⁻¹+
        20*Nat.card ι/(Nat.card K:ℝ)^D := by
  let n := Module.finrank K V
  let d := (∏ i,g i).natDegree
  let c := n-d
  let C := (representative K cd.2).val
  have hC : C.IsSymm := (representative K cd.2).property.1
  have hnC : C.Nondegenerate := (representative K cd.2).property.2
  have hcDim : Module.finrank K (Fin c→K)=c := by simp
  let q : ℝ := Nat.card K
  let ga : ℝ := Nat.card (Isometries (RingEquiv.refl K) H)
  let gc : ℝ := Nat.card (Isometries (RingEquiv.refl K) C)
  let sa : ℝ := Nat.card (SelfAdjointOperators (RingEquiv.refl K) H)
  let sc : ℝ := Nat.card (SelfAdjointOperators (RingEquiv.refl K) C)
  let r : ℝ := Nat.card {T : SelfAdjointOperators (RingEquiv.refl K) C // IsCoprime (∏ i,g i) T.val.charpoly}
  let x : ℝ := Nat.card {S : SelfAdjointOperators (RingEquiv.refl K) H // ClassifiedEvent H (∏ i,g i) cd S}
  have hq : 0<q := by dsimp only [q]; exact_mod_cast (Nat.card_pos (α:=K))
  have hsa : sa=q^(n.choose 2+n) := by
    dsimp only [sa,q,n]
    rw [sample_card H hH hnH,Nat.cast_pow]
  have hsc : sc=q^(c.choose 2+c) := by
    dsimp only [sc,q,C]
    rw [sample_card _ hC hnC,hcDim,Nat.cast_pow]
  have hsa0 : 0<sa := by rw [hsa]; positivity
  have hsc0 : 0<sc := by rw [hsc]; positivity
  have hgc0 : 0<gc := by
    have hb := (Mathproof.Problem18OddOrderBounds20260930.symmetric_isometry_bounds hodd C hC hnC).1
    exact (mul_pos (Real.exp_pos (-2)) (pow_pos hq _)).trans_le hb
  have hc0 : 8≤ c := by dsimp [c,n,d]; omega
  have hcn : c≤n := Nat.sub_le _ _
  have hdn : d+c=n := by dsimp [c,n,d]; omega
  have hchoose : c.choose 2≤n.choose 2 := Nat.choose_le_choose 2 hcn
  have hexp : (c.choose 2+c)+d+(n.choose 2-c.choose 2)=n.choose 2+n := by omega
  have hp : sa=sc*q^d*q^(n.choose 2-c.choose 2) := by
    rw [hsa,hsc,←pow_add,←pow_add,hexp]
  have hcard := Mathproof.Problem18OrdinaryClassTransport20261001.odd_classified_event_card
    g hodd hm hcop H cd e he
  have hcardR : x*2*gc=ga*r := by dsimp only [x,gc,ga,r]; exact_mod_cast hcard
  have hratio : 2*(x/sa)*q^d=(ga/(gc*q^(n.choose 2-c.choose 2)))*(r/sc) := by
    rw [hp]
    field_simp [hsc0.ne',hgc0.ne',hq.ne']
    nlinarith [hcardR]
  have hR := Mathproof.Problem18OddRelativeOrder20261001.symmetric_order_ratio_error
    hodd H C hH hC hnH hnC (by simpa [c,n,d] using hc0) (by simpa [c,n,d] using hcn)
  have ht := Mathproof.Problem18OrdinaryResidualUnion20261001.residual_probability_bounds
    C hC hnC g hm (fun i=>Fact.out) D hlo (by simpa using hhi)
  change 0≤ r/sc ∧ r/sc≤1 ∧ 1-r/sc≤20*Nat.card ι/q^D at ht
  change |2*(x/sa)*q^d-1|≤_
  rw [hratio]
  exact product_error_m0592 _ _ _ _ ht.1 ht.2.1 (by simpa [ga,gc,q,n,c,d] using hR) ht.2.2
/-- The full ordinary odd-field joint event is the exhaustive actual type sum.
Both determinant classes are counted and the complement is unrestricted. -/
theorem ambient_joint_estimate (g : ι→K[X]) [∀ i,Fact (Irreducible (g i))]
    (hodd : ringChar K ≠ 2) (hm : ∀ i,(g i).Monic)
    (hcop : Pairwise (fun i j=>IsCoprime (g i) (g j)))
    (H : LinearMap.BilinForm K V) (hH : H.IsSymm) (hnH : H.Nondegenerate)
    (hd : 0<(∏ i,g i).natDegree) (hc : (∏ i,g i).natDegree+8≤Module.finrank K V)
    (D : ℕ) (hlo : ∀ i,D≤(g i).natDegree)
    (hhi : ∀ i,2*(g i).natDegree≤Module.finrank K V-(∏ i,g i).natDegree) :
    |((Nat.card {S : SelfAdjointOperators (RingEquiv.refl K) H //
        (∏ i,g i)∣S.val.charpoly ∧ IsCoprime (∏ i,g i) (S.val.charpoly/(∏ i,g i))}:ℝ)/
      Nat.card (SelfAdjointOperators (RingEquiv.refl K) H))*(Nat.card K:ℝ)^(∏ i,g i).natDegree-1| ≤
      8*((Nat.card K:ℝ)^((Module.finrank K V-(∏ i,g i).natDegree)/4))⁻¹+
        20*Nat.card ι/(Nat.card K:ℝ)^D := by
  let p := ∏ i,g i
  have hp : p.Monic := Polynomial.monic_prod_of_monic _ _ (fun i _=>hm i)
  let d := p.natDegree
  let c := Module.finrank K V-d
  let I := FormClass K d × FormClass K c
  letI : Fintype (FormClass K d) := Fintype.ofFinite _
  letI : Fintype (FormClass K c) := Fintype.ofFinite _
  let q : ℝ := Nat.card K
  let sa : ℝ := Nat.card (SelfAdjointOperators (RingEquiv.refl K) H)
  let x (cd : I) : ℝ := Nat.card {S : SelfAdjointOperators (RingEquiv.refl K) H // ClassifiedEvent H p cd S}
  let P (cd : I) := Mathproof.Problem18OrdinaryCompatibleClasses20261001.Compatible H cd
  let E : ℝ := 8*(q^(c/4))⁻¹+20*Nat.card ι/q^D
  have hdc : d+c=Module.finrank K V := by dsimp [c,d,p]; omega
  let b := (Module.finBasis K V).reindex (finCongr hdc.symm)
  have hcard : Nat.card {cd : I//P cd}=2 :=
    Mathproof.Problem18OrdinaryCompatibleClasses20261001.odd_compatible_card_eq_two
      hodd hd (by dsimp [c,d,p]; omega) H hH hnH b
  have hcount : (∑ cd:I,if P cd then (1:ℝ) else 0)=2 := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.sum_boole,Nat.cast_ofNat] using
      congrArg (fun n:ℕ=>(n:ℝ)) hcard
  have hxs : (Nat.card {S : SelfAdjointOperators (RingEquiv.refl K) H //
      p∣S.val.charpoly ∧ IsCoprime p (S.val.charpoly/p)}:ℝ)=∑ cd:I,x cd := by
    dsimp only [x]
    exact_mod_cast intrinsic_event_card_sum H hH hnH p hp
  have hterm (cd : I) : |2*(x cd/sa)*q^d-(if P cd then 1 else 0)|≤
      if P cd then E else 0 := by
    by_cases hP : P cd
    · rw [if_pos hP,if_pos hP]
      obtain ⟨e,he⟩ := hP
      exact classified_joint_estimate g hodd hm hcop H hH hnH hc cd e he D hlo hhi
    · rw [if_neg hP,if_neg hP]
      have hz : x cd=0 := by
        letI : IsEmpty {S : SelfAdjointOperators (RingEquiv.refl K) H // ClassifiedEvent H p cd S} :=
          ⟨fun S=>hP (Mathproof.Problem18OrdinaryClassTransport20261001.classified_event_has_model H p hp cd S.val S.property)⟩
        simp only [x,Nat.card_of_isEmpty,Nat.cast_zero]
      rw [hz]
      simp
  have hs := (Finset.abs_sum_le_sum_abs (fun cd:I=>2*(x cd/sa)*q^d-(if P cd then 1 else 0))
    Finset.univ).trans (Finset.sum_le_sum (fun cd _=>hterm cd))
  have hz : (∑ cd:I,(2*(x cd/sa)*q^d-(if P cd then 1 else 0)))=
      2*((∑ cd:I,x cd)/sa*q^d-1) := by
    rw [Finset.sum_sub_distrib,hcount,←Finset.sum_mul,←Finset.mul_sum,←Finset.sum_div]
    ring
  have he : (∑ cd:I,if P cd then E else 0)=2*E := by
    calc
      _ = ∑ cd:I,(if P cd then (1:ℝ) else 0)*E := by
        apply Finset.sum_congr rfl
        intro cd _
        split_ifs <;> simp
      _ = (∑ cd:I,if P cd then (1:ℝ) else 0)*E := (Finset.sum_mul ..).symm
      _ = 2*E := by rw [hcount]
  rw [hz,he,abs_mul] at hs
  norm_num at hs
  change |((Nat.card {S : SelfAdjointOperators (RingEquiv.refl K) H //
      p∣S.val.charpoly ∧ IsCoprime p (S.val.charpoly/p)}:ℝ)/sa)*q^d-1|≤E
  rw [hxs]
  nlinarith

end
end Mathproof.Problem18OrdinaryOddJointEstimate20261001
end

-- Module 594/1686: Mathproof.Meta.Problem18AlternatingGroupOrder20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18AlternatingGroupOrder20260930
open scoped BigOperators
open Mathproof.Problem18FormEmbeddingFiber20260930
open Mathproof.Problem18FormOddRecurrence20260930
open Mathproof.Problem18FormIsometryTransport20260930
open Mathproof.Problem18FinalFactor20260930
open Mathproof.Problem18CharTwoNonalternating20260930
open Mathproof.Problem18CharTwoOrthogonalColumn20260930
variable {K V : Type*} [Field K] [Fintype K] [CharP K 2]
  [AddCommGroup V] [Module K V] [Finite V] [FiniteDimensional K V]
attribute [local instance] starRingOfComm

theorem scalar_line_symmetry (a b c : K) : 1*a*b+c=1*b*a+c := by
  ring

/-- A scalar line plus an alternating space has a canonical vector fixed by every isometry. -/
theorem scalar_alternating_fixed (C : LinearMap.BilinForm K V) (ha : C.IsAlt)
    (hn : C.Nondegenerate)
    (Q : Isometries (RingEquiv.refl K) (sumForm (RingEquiv.refl K) (scalarForm 1) C)) :
    ∀ a,Q.val (a,0)=(a,0) := by
  have hfirst (z : K×V) : (Q.val z).1=z.1 := by
    apply CharTwo.sq_injective
    have hh := Q.property z z
    change 1*((Q.val z).1*(Q.val z).1)+C (Q.val z).2 (Q.val z).2=
      1*(z.1*z.1)+C z.2 z.2 at hh
    simpa only [one_mul,ha.self_eq_zero,add_zero,pow_two] using hh
  have hfix : Q.val (1,0)=(1,0) := by
    apply Prod.ext
    · exact hfirst (1,0)
    · apply hn.1
      intro v
      obtain ⟨z,hz⟩ := Q.val.surjective (0,v)
      have hh := Q.property (1,0) z
      rw [hz] at hh
      have hzero : z.1=0 := by simpa only [hz] using (hfirst z).symm
      simpa only [sumForm_apply,scalarForm_apply,mul_zero,map_zero,LinearMap.zero_apply,
        zero_add,add_zero,hzero,one_mul] using hh
  intro a
  have hh := Q.val.map_smul a ((1:K),0)
  simpa only [Prod.smul_mk,smul_eq_mul,mul_one,smul_zero,hfix] using hh

/-- Adding a scalar line does not change the full isometry cardinal of an alternating space. -/
theorem scalar_alternating_card (C : LinearMap.BilinForm K V) (ha : C.IsAlt)
    (hn : C.Nondegenerate) :
    Nat.card (Isometries (RingEquiv.refl K) (sumForm (RingEquiv.refl K) (scalarForm 1) C))=
      Nat.card (Isometries (RingEquiv.refl K) C) := by
  let e : Isometries (RingEquiv.refl K) (sumForm (RingEquiv.refl K) (scalarForm 1) C) ≃
      FixedLeft (RingEquiv.refl K) (scalarForm 1) C := {
    toFun Q := ⟨Q,scalar_alternating_fixed C ha hn Q⟩
    invFun Q := Q.val
    left_inv _ := rfl
    right_inv _ := rfl }
  exact (Nat.card_congr e).trans (fixedLeft_card (RingEquiv.refl K) (scalarForm 1) C
    (scalarForm_separating 1 one_ne_zero))

/-- The standard form's actual linear isometries are the standard orthogonal matrices. -/
noncomputable def standardIsometryEquiv (n : ℕ) :
    Isometries (RingEquiv.refl K) (standardForm (K:=K) n) ≃ Matrix.orthogonalGroup (Fin n) K where
  toFun Q := ⟨LinearMap.toMatrix' Q.val.toLinearMap,by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    let M := LinearMap.toMatrix' Q.val.toLinearMap
    have hm : (standardForm n).comp M.toLin' M.toLin'=standardForm n := by
      apply LinearMap.ext
      intro x
      apply LinearMap.ext
      intro y
      change standardForm n (M.toLin' x) (M.toLin' y)=standardForm n x y
      dsimp only [M]
      rw [Matrix.toLin'_toMatrix']
      exact Q.property x y
    have hh := congrArg LinearMap.BilinForm.toMatrix' hm
    rw [standardForm_pullback_matrix] at hh
    change M.transpose*M=1
    simpa [standardForm] using hh⟩
  invFun Q := ⟨orthogonalEquiv Q.val (Matrix.mem_unitaryGroup_iff'.mp Q.property),
    orthogonalEquiv_preserves Q.val (Matrix.mem_unitaryGroup_iff'.mp Q.property)⟩
  left_inv Q := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    change (LinearMap.toMatrix' Q.val.toLinearMap).toLin' x=Q.val x
    rw [Matrix.toLin'_toMatrix']
    rfl
  right_inv Q := by
    apply Subtype.ext
    change LinearMap.toMatrix' Q.val.toLin'=Q.val
    exact LinearMap.toMatrix'_toLin' Q.val

/-- Exact full isometry order for every finite nondegenerate alternating space in characteristic two.
No choice of symplectic basis or assumed group-order formula is required. -/
theorem alternating_isometry_order (C : LinearMap.BilinForm K V) (ha : C.IsAlt)
    (hn : C.Nondegenerate) :
    Nat.card (Isometries (RingEquiv.refl K) C)=
      ∏ k ∈ Finset.range (Module.finrank K V),
        (Nat.card K^(k+1)-(if Odd (k+2) then 1 else 0)) := by
  classical
  let B : LinearMap.BilinForm K (K×V) := sumForm (RingEquiv.refl K) (scalarForm (1:K)) C
  have hBa (x y : K×V) : B x y=x.1*y.1+C x.2 y.2 := by
    change 1*(x.1*y.1)+C x.2 y.2=x.1*y.1+C x.2 y.2
    rw [one_mul]
  have hs : B.IsSymm := by
    constructor
    intro x y
    have hc : C x.2 y.2=C y.2 x.2 := by
      simpa only [CharTwo.neg_eq] using ha.neg_eq x.2 y.2
    rw [hBa,hBa,hc]
    simpa only [one_mul] using scalar_line_symmetry x.1 y.1 (C y.2 x.2)
  have hb : B.Nondegenerate := by
    constructor
    · intro x hx
      have hx1 : x.1=0 := by simpa only [hBa,mul_one,map_zero,add_zero] using hx (1,0)
      have hx2 : x.2=0 := hn.1 x.2 (fun y => by simpa only [hBa,mul_zero,zero_add] using hx (0,y))
      exact Prod.ext hx1 hx2
    · intro y hy
      have hy1 : y.1=0 := by simpa only [hBa,one_mul,map_zero,LinearMap.zero_apply,add_zero] using hy (1,0)
      have hy2 : y.2=0 := hn.2 y.2 (fun x => by simpa only [hBa,zero_mul,zero_add] using hy (0,x))
      exact Prod.ext hy1 hy2
  have hna : ¬B.IsAlt := by
    intro hh
    have hz := hh.self_eq_zero ((1:K),(0:V))
    simpa only [hBa,one_mul,map_zero,LinearMap.zero_apply,add_zero,one_ne_zero] using hz
  let n := Module.finrank K V
  have hnaI : ¬(standardForm (K:=K) (n+1)).IsAlt := by
    intro hh
    have hz := hh.self_eq_zero (Pi.single (0:Fin (n+1)) 1)
    simpa [standardForm,Matrix.toBilin'_apply'] using hz
  have hdim_arith : 1+n=n+1 := by simp only [add_comm, mul_comm]
  obtain ⟨e,he⟩ := nonalternating_isometry_of_finrank_eq B (standardForm (K:=K) (n+1))
    hs (standardForm_symm _) hb (standardForm_nondegenerate _) hna hnaI
    (by simp only [Module.finrank_prod,Module.finrank_self,Module.finrank_pi,Module.finrank_self,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]; exact hdim_arith)
  calc
    Nat.card (Isometries (RingEquiv.refl K) C)=Nat.card (Isometries (RingEquiv.refl K) B) :=
      (scalar_alternating_card C ha hn).symm
    _=Nat.card (Isometries (RingEquiv.refl K) (standardForm (K:=K) (n+1))) :=
      isometry_card_eq (RingEquiv.refl K) B _ e he
    _=Nat.card (Matrix.orthogonalGroup (Fin (n+1)) K) := Nat.card_congr (standardIsometryEquiv (K:=K) _)
    _=_ := orthogonal_order_product_charTwo n

end Mathproof.Problem18AlternatingGroupOrder20260930
end
end

-- Module 595/1686: Mathproof.Meta.Problem18CharTwoRelativeOrder20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18CharTwoRelativeOrder20261001
noncomputable section
open scoped BigOperators
open Mathproof.Problem18CharTwoOrderBounds20260930
open Mathproof.Problem18ClassicalOrderRatios20260930

/-- The characteristic-two stable product has the same geometric tail control,
with the absent factors retained literally as zero corrections. -/
theorem order_tail_error (q : ℝ) (hq : 2 ≤ q) (n m : ℕ) (hn : 1 ≤ n) :
    |(∏ k∈Finset.range m,orderFactor q (n+k))-1| ≤ 2*(q^n)⁻¹ := by
  classical
  let r := q⁻¹
  have hq0 : 0<q := by linarith
  have hr0 : 0 ≤ r := inv_nonneg.mpr hq0.le
  have hr : r ≤ 1/2 := by
    dsimp only [r]
    rw [inv_eq_one_div]
    exact (div_le_iff₀ hq0).mpr (by linarith)
  have hb : r^n ≤ 1/2 := (pow_le_pow_of_le_one hr0 (by linarith) hn).trans (by simpa using hr)
  let x := fun k => -(if Odd (n+k+2) then (q^(n+k+1))⁻¹ else 0)
  have hx (k : ℕ) : |x k| ≤ r^(n+k+1) := by
    dsimp only [x]
    split_ifs <;> simp only [abs_neg,abs_of_nonneg (by positivity : 0 ≤ (q^(n+k+1))⁻¹),
      r,inv_pow,le_refl,neg_zero,abs_zero] <;> positivity
  have htail : (∑ k∈Finset.range m,r^(n+k+1))≤ r^n := by
    calc
      _ = r^n*(∑ k∈Finset.range m,r^(k+1)) := by
        simp_rw [show ∀ k:ℕ,n+k+1=n+(k+1) from fun k=>by omega,pow_add]
        rw [Finset.mul_sum]
      _ ≤ r^n*1 := mul_le_mul_of_nonneg_left (geometric_error_sum r hr0 hr m) (pow_nonneg hr0 n)
      _ = r^n := mul_one _
  have hs : (∑ k∈Finset.range m,|x k|) ≤ r^n :=
    (Finset.sum_le_sum (fun k _ => hx k)).trans htail
  simpa only [x,orderFactor,sub_eq_add_neg,r,inv_pow] using
    finite_product_error (Finset.range m) x (r^n) (pow_nonneg hr0 n) hb hs

/-- Exact normalized actual orthogonal order in characteristic two. -/
theorem orthogonal_order_normalized {K : Type*} [Field K] [Fintype K] [CharP K 2] (n : ℕ) :
    (Nat.card (Matrix.orthogonalGroup (Fin (n+1)) K):ℝ)=
      (Nat.card K:ℝ)^((n+1).choose 2)*∏ k∈Finset.range n,orderFactor (Nat.card K) k := by
  classical
  have hnat : 1 ≤ Nat.card K := Nat.card_pos
  rw [Mathproof.Problem18CharTwoOrthogonalColumn20260930.orthogonal_order_product_charTwo,Nat.cast_prod]
  have he : (∏ k∈Finset.range n,((Nat.card K^(k+1)-(if Odd (k+2) then 1 else 0):ℕ):ℝ))=
      ∏ k∈Finset.range n,((Nat.card K:ℝ)^(k+1)-(if Odd (k+2) then 1 else 0)) := by
    apply Finset.prod_congr rfl
    intro k hk
    by_cases ho : Odd (k+2)
    · rw [if_pos ho,if_pos ho,Nat.cast_sub (Nat.one_le_pow (k+1) _ hnat)]
      simp
    · simp [ho]
  rw [he,product_normalization _ (by exact_mod_cast (Nat.card_pos (α:=K)).ne')]

/-- Actual characteristic-two ordinary orthogonal group ratios are uniformly near one. -/
theorem orthogonal_order_ratio_error {K : Type*} [Field K] [Fintype K] [CharP K 2]
    (n m : ℕ) (hn : 1 ≤ n) :
    |(Nat.card (Matrix.orthogonalGroup (Fin (n+m+1)) K):ℝ)/
      ((Nat.card (Matrix.orthogonalGroup (Fin (n+1)) K):ℝ)*
        (Nat.card K:ℝ)^((n+m+1).choose 2-(n+1).choose 2))-1| ≤ 2*((Nat.card K:ℝ)^n)⁻¹ := by
  have hq : 2 ≤ (Nat.card K:ℝ) := by exact_mod_cast (Finite.one_lt_card (α:=K))
  have hq0 : (Nat.card K:ℝ)≠0 := by exact_mod_cast (Nat.card_pos (α:=K)).ne'
  have hg : (Nat.card (Matrix.orthogonalGroup (Fin (n+1)) K):ℝ)≠0 := by
    exact_mod_cast (Nat.card_pos (α:=Matrix.orthogonalGroup (Fin (n+1)) K)).ne'
  have he : (Nat.card (Matrix.orthogonalGroup (Fin (n+m+1)) K):ℝ)/
      ((Nat.card (Matrix.orthogonalGroup (Fin (n+1)) K):ℝ)*
        (Nat.card K:ℝ)^((n+m+1).choose 2-(n+1).choose 2))=
      ∏ k∈Finset.range m,orderFactor (Nat.card K) (n+k) := by
    apply (div_eq_iff (mul_ne_zero hg (pow_ne_zero _ hq0))).mpr
    rw [orthogonal_order_normalized,orthogonal_order_normalized,Finset.prod_range_add]
    have hle : (n+1).choose 2 ≤ (n+m+1).choose 2 := Nat.choose_le_choose 2 (by omega)
    have hp : (Nat.card K:ℝ)^((n+m+1).choose 2)=
        (Nat.card K:ℝ)^((n+1).choose 2)*(Nat.card K:ℝ)^((n+m+1).choose 2-(n+1).choose 2) := by
      rw [←pow_add,Nat.add_sub_of_le hle]
    rw [hp]
    ring
  rw [he]
  exact order_tail_error _ hq n m hn
/-- Actual nonalternating forms have the standard group cardinal by the audited
all-characteristic-two classifier. -/
theorem nonalternating_isometry_card {K V : Type*} [Field K] [Fintype K] [CharP K 2]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V) (hB : B.IsSymm) (hnB : B.Nondegenerate)
    (haB : ¬B.IsAlt) (hn : 0<Module.finrank K V) :
    Nat.card (Mathproof.Problem18FormEmbeddingFiber20260930.Isometries (RingEquiv.refl K) B)=
      Nat.card (Matrix.orthogonalGroup (Fin (Module.finrank K V)) K) := by
  letI : Finite V := Finite.of_injective (Module.finBasis K V).equivFun (Module.finBasis K V).equivFun.injective
  let n := Module.finrank K V
  let C := Mathproof.Problem18FinalFactor20260930.standardForm (K:=K) n
  have haC : ¬C.IsAlt := by
    intro ha
    have hh := ha.self_eq_zero (Pi.single (⟨0,hn⟩ : Fin n) (1:K))
    simpa [C,Mathproof.Problem18FinalFactor20260930.standardForm,Matrix.toBilin'_apply'] using hh
  obtain ⟨e,he⟩ := Mathproof.Problem18CharTwoNonalternating20260930.nonalternating_isometry_of_finrank_eq
    B C hB (Mathproof.Problem18FinalFactor20260930.standardForm_symm n)
    hnB (Mathproof.Problem18FinalFactor20260930.standardForm_nondegenerate n) haB haC (by simp [n])
  rw [Mathproof.Problem18FormIsometryTransport20260930.isometry_card_eq (RingEquiv.refl K) B C e he]
  exact Nat.card_congr (Mathproof.Problem18OddOrderBounds20260930.standardIsometryEquiv n)

/-- The near-one ratio applies to the literal nonalternating ambient and
complement forms; their chosen model coordinates do not enter the conclusion. -/
theorem nonalternating_order_ratio_error {K V W : Type*} [Field K] [Fintype K] [CharP K 2]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (B : LinearMap.BilinForm K V) (C : LinearMap.BilinForm K W)
    (hB : B.IsSymm) (hC : C.IsSymm) (hnB : B.Nondegenerate) (hnC : C.Nondegenerate)
    (haB : ¬B.IsAlt) (haC : ¬C.IsAlt)
    (hc : 2≤Module.finrank K W) (hcn : Module.finrank K W≤Module.finrank K V) :
    |(Nat.card (Mathproof.Problem18FormEmbeddingFiber20260930.Isometries (RingEquiv.refl K) B):ℝ)/
      ((Nat.card (Mathproof.Problem18FormEmbeddingFiber20260930.Isometries (RingEquiv.refl K) C):ℝ)*
        (Nat.card K:ℝ)^((Module.finrank K V).choose 2-(Module.finrank K W).choose 2))-1| ≤
      2*((Nat.card K:ℝ)^(Module.finrank K W-1))⁻¹ := by
  rw [nonalternating_isometry_card B hB hnB haB (by omega),
    nonalternating_isometry_card C hC hnC haC (by omega)]
  have he1 : Module.finrank K W-1+1=Module.finrank K W := by omega
  have he2 : Module.finrank K W-1+(Module.finrank K V-Module.finrank K W)+1=Module.finrank K V := by omega
  let O (n:ℕ) : ℝ := Nat.card (Matrix.orthogonalGroup (Fin n) K)
  have hh := orthogonal_order_ratio_error (K:=K)
    (Module.finrank K W-1) (Module.finrank K V-Module.finrank K W) (by omega)
  change |O (Module.finrank K W-1+(Module.finrank K V-Module.finrank K W)+1)/
    (O (Module.finrank K W-1+1)*(Nat.card K:ℝ)^
      ((Module.finrank K W-1+(Module.finrank K V-Module.finrank K W)+1).choose 2-
        (Module.finrank K W-1+1).choose 2))-1|≤_ at hh
  rw [he1,he2] at hh
  exact hh

/-- Alternating complements have the additional full q^dimension factor in
their group order, providing the suppressed term in the ordinary type sum. -/
theorem alternating_isometry_lower {K V : Type*} [Field K] [Fintype K] [CharP K 2]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (C : LinearMap.BilinForm K V) (haC : C.IsAlt) (hnC : C.Nondegenerate) :
    Real.exp (-2)*(Nat.card K:ℝ)^((Module.finrank K V).choose 2+Module.finrank K V)≤
      (Nat.card (Mathproof.Problem18FormEmbeddingFiber20260930.Isometries (RingEquiv.refl K) C):ℝ) := by
  letI : Finite V := Finite.of_injective (Module.finBasis K V).equivFun (Module.finBasis K V).equivFun.injective
  have he : Nat.card (Mathproof.Problem18FormEmbeddingFiber20260930.Isometries (RingEquiv.refl K) C)=
      Nat.card (Matrix.orthogonalGroup (Fin (Module.finrank K V+1)) K) := by
    rw [Mathproof.Problem18AlternatingGroupOrder20260930.alternating_isometry_order C haC hnC,
      Mathproof.Problem18CharTwoOrthogonalColumn20260930.orthogonal_order_product_charTwo]
  rw [he]
  have hchoose : (Module.finrank K V+1).choose 2=(Module.finrank K V).choose 2+Module.finrank K V := by
    simpa only [Nat.reduceSucc,Nat.choose_one_right,Nat.succ_eq_add_one,add_comm] using
      (Nat.choose_succ_succ (Module.finrank K V) 1)
  simpa only [hchoose] using (orthogonal_order_bounds (K:=K) (Module.finrank K V)).1

end
end Mathproof.Problem18CharTwoRelativeOrder20261001
end

-- Module 596/1686: Mathproof.Meta.Problem18CharTwoMainClasses20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18CharTwoMainClasses20261001
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical Polynomial Module
open Mathproof.Problem18RegularFormClasses20261001
open Mathproof.Problem18OrdinaryCompatibleClasses20261001
open Mathproof.Problem18OrdinaryIntrinsicPartition20261001
open Mathproof.Problem18SelfAdjointBlockCount20260930
variable {K V : Type*} [Field K] [Fintype K] [CharP K 2]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- A concrete ordinary standard form witnesses the nonalternating class. -/
theorem exists_nonalternating_class (n : ℕ) (hn : 0<n) :
    ∃ c : FormClass K n,¬(representative K c).val.IsAlt := by
  let B : RegularForm K n := ⟨Mathproof.Problem18FinalFactor20260930.standardForm n,
    Mathproof.Problem18FinalFactor20260930.standardForm_symm n,
    Mathproof.Problem18FinalFactor20260930.standardForm_nondegenerate n⟩
  have haB : ¬B.val.IsAlt := by
    intro ha
    have hz := ha.self_eq_zero (Pi.single (⟨0,hn⟩ : Fin n) (1:K))
    simpa [B,Mathproof.Problem18FinalFactor20260930.standardForm,Matrix.toBilin'_apply'] using hz
  refine ⟨Quotient.mk _ B,?_⟩
  intro ha
  exact haB ((isometric_isAlt_iff K (representative_covers K B)).mpr ha)

/-- Exactly one actual class pair has both source and complement nonalternating. -/
theorem main_pair_card_eq_one {n s : ℕ} (hn : 0<n) (hs : 0<s) :
    Nat.card {cd : FormClass K n × FormClass K s //
      ¬(representative K cd.1).val.IsAlt ∧ ¬(representative K cd.2).val.IsAlt}=1 := by
  apply Nat.card_eq_one_iff_unique.mpr
  constructor
  · constructor
    intro cd ce
    apply Subtype.ext
    exact Prod.ext
      (charTwo_nonalternating_class_unique cd.val.1 ce.val.1 cd.property.1 ce.property.1)
      (charTwo_nonalternating_class_unique cd.val.2 ce.val.2 cd.property.2 ce.property.2)
  · obtain ⟨c,hc⟩ := exists_nonalternating_class (K:=K) n hn
    obtain ⟨d,hd⟩ := exists_nonalternating_class (K:=K) s hs
    exact ⟨⟨(c,d),hc,hd⟩⟩

/-- An actual positive-degree squarefree class event can never have an
alternating source. This exclusion is proved from the event itself. -/
theorem classified_source_not_alternating (H : LinearMap.BilinForm K V)
    (p : K[X]) (hm : p.Monic) (hs : Squarefree p) (hd : 0<p.natDegree)
    (cd : FormClass K p.natDegree × FormClass K (Module.finrank K V-p.natDegree))
    (S : SelfAdjointOperators (RingEquiv.refl K) H) (hS : ClassifiedEvent H p cd S) :
    ¬(representative K cd.1).val.IsAlt := by
  obtain ⟨e,he⟩ := Mathproof.Problem18OrdinaryClassTransport20261001.classified_event_has_model H p hm cd S hS
  let E := Mathproof.Problem18OrdinaryClassTransport20261001.classifiedOperatorsEquiv H p cd e he
  let T := E.symm ⟨S,hS⟩
  letI : Nonempty (Fin p.natDegree) := ⟨⟨0,hd⟩⟩
  exact Mathproof.Problem18OrdinaryClassJointCount20261001.charTwo_event_source_not_alternating
    (representative K cd.1).val (representative K cd.2).val (representative K cd.1).property.1
    (representative K cd.1).property.2 p hm hs T.val T.property

/-- The finite actual type menu has at most four pairs, before any incompatible
or alternating-source zero summands are removed. -/
theorem all_pair_card_le_four (n s : ℕ) : Nat.card (FormClass K n × FormClass K s)≤4 := by
  rw [Nat.card_prod]
  have h := Nat.mul_le_mul (class_card_le_two K n) (class_card_le_two K s)
  norm_num at h ⊢
  exact h
end
end Mathproof.Problem18CharTwoMainClasses20261001
end

-- Module 597/1686: Mathproof.Meta.Problem18OrdinaryCharTwoJointEstimate20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18OrdinaryCharTwoJointEstimate20261001
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical Polynomial Module
open scoped BigOperators
open Mathproof.Problem18FormEmbeddingFiber20260930
open Mathproof.Problem18SelfAdjointBlockCount20260930
open Mathproof.Problem18RegularFormClasses20261001
open Mathproof.Problem18OrdinaryIntrinsicPartition20261001
open Mathproof.Problem18OrdinarySampleNormalization20261001
open Mathproof.Problem18CharTwoRelativeOrder20261001
variable {K V ι : Type*} [Field K] [Fintype K] [CharP K 2] [Fintype ι] [Nonempty ι]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

private theorem isometries_pos_m0596 {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (C : LinearMap.BilinForm K W) : 0<(Nat.card (Isometries (RingEquiv.refl K) C):ℝ) := by
  letI : Finite W := Finite.of_injective (Module.finBasis K W).equivFun (Module.finBasis K W).equivFun.injective
  letI : Finite (W ≃ₗ[K] W) := Finite.of_injective
    (fun e : W ≃ₗ[K] W=>(e:W→W)) DFunLike.coe_injective
  letI : Nonempty (Isometries (RingEquiv.refl K) C) := ⟨⟨LinearEquiv.refl K W,fun _ _=>rfl⟩⟩
  exact_mod_cast (Nat.card_pos (α:=Isometries (RingEquiv.refl K) C))

/-- Exact normalization of every actual characteristic-two class summand. The
complement remains the actual represented form, including the alternating class. -/
theorem normalized_class_identity (g : ι→K[X]) [∀ i,Fact (Irreducible (g i))]
    (hm : ∀ i,(g i).Monic) (hcop : Pairwise (fun i j=>IsCoprime (g i) (g j)))
    (H : LinearMap.BilinForm K V) (hH : H.IsSymm) (hnH : H.Nondegenerate)
    (hdn : (∏ i,g i).natDegree≤Module.finrank K V)
    (cd : FormClass K (∏ i,g i).natDegree × FormClass K (Module.finrank K V-(∏ i,g i).natDegree))
    (haB : ¬(representative K cd.1).val.IsAlt)
    (e : ((Fin (∏ i,g i).natDegree→K) × (Fin (Module.finrank K V-(∏ i,g i).natDegree)→K)) ≃ₗ[K] V)
    (he : ∀ x y,H (e x) (e y)=(representative K cd.1).val x.1 y.1+(representative K cd.2).val x.2 y.2) :
    let c := Module.finrank K V-(∏ i,g i).natDegree
    let C := (representative K cd.2).val
    ((Nat.card {S : SelfAdjointOperators (RingEquiv.refl K) H // ClassifiedEvent H (∏ i,g i) cd S}:ℝ)/
      Nat.card (SelfAdjointOperators (RingEquiv.refl K) H))*(Nat.card K:ℝ)^(∏ i,g i).natDegree=
    ((Nat.card (Isometries (RingEquiv.refl K) H):ℝ)/
      (Nat.card (Isometries (RingEquiv.refl K) C)*(Nat.card K:ℝ)^((Module.finrank K V).choose 2-c.choose 2)))*
    ((Nat.card {T : SelfAdjointOperators (RingEquiv.refl K) C // IsCoprime (∏ i,g i) T.val.charpoly}:ℝ)/
      Nat.card (SelfAdjointOperators (RingEquiv.refl K) C)) := by
  dsimp only
  let n := Module.finrank K V
  let d := (∏ i,g i).natDegree
  let c := n-d
  let C := (representative K cd.2).val
  have hC : C.IsSymm := (representative K cd.2).property.1
  have hnC : C.Nondegenerate := (representative K cd.2).property.2
  have hcDim : Module.finrank K (Fin c→K)=c := by simp
  let q : ℝ := Nat.card K
  let ga : ℝ := Nat.card (Isometries (RingEquiv.refl K) H)
  let gc : ℝ := Nat.card (Isometries (RingEquiv.refl K) C)
  let sa : ℝ := Nat.card (SelfAdjointOperators (RingEquiv.refl K) H)
  let sc : ℝ := Nat.card (SelfAdjointOperators (RingEquiv.refl K) C)
  let r : ℝ := Nat.card {T : SelfAdjointOperators (RingEquiv.refl K) C // IsCoprime (∏ i,g i) T.val.charpoly}
  let x : ℝ := Nat.card {S : SelfAdjointOperators (RingEquiv.refl K) H // ClassifiedEvent H (∏ i,g i) cd S}
  have hq : 0<q := by dsimp only [q]; exact_mod_cast (Nat.card_pos (α:=K))
  have hsa : sa=q^(n.choose 2+n) := by
    dsimp only [sa,q,n]
    rw [sample_card H hH hnH,Nat.cast_pow]
  have hsc : sc=q^(c.choose 2+c) := by
    dsimp only [sc,q,C]
    rw [sample_card _ hC hnC,hcDim,Nat.cast_pow]
  have hsc0 : 0<sc := by rw [hsc]; positivity
  have hgc0 : 0<gc := isometries_pos_m0596 C
  have hcn : c≤n := Nat.sub_le _ _
  have hdn' : d+c=n := Nat.add_sub_of_le hdn
  have hchoose : c.choose 2≤n.choose 2 := Nat.choose_le_choose 2 hcn
  have hexp : (c.choose 2+c)+d+(n.choose 2-c.choose 2)=n.choose 2+n := by omega
  have hp : sa=sc*q^d*q^(n.choose 2-c.choose 2) := by
    rw [hsa,hsc,←pow_add,←pow_add,hexp]
  have hcard := Mathproof.Problem18OrdinaryClassTransport20261001.charTwo_classified_event_card
    g hm hcop H cd haB e he
  have hcardR : x*gc=ga*r := by dsimp only [x,gc,ga,r]; exact_mod_cast hcard
  change x/sa*q^d=(ga/(gc*q^(n.choose 2-c.choose 2)))*(r/sc)
  rw [hp]
  field_simp [hsc0.ne',hgc0.ne',hq.ne']
  nlinarith [hcardR]

private theorem product_error_m0596 (R t δ ε : ℝ) (ht0 : 0≤t) (ht1 : t≤1)
    (hR : |R-1|≤δ) (ht : 1-t≤ε) : |R*t-1|≤δ+ε := by
  have hd : 0≤δ := (abs_nonneg _).trans hR
  calc
    |R*t-1|=|(R-1)*t+(t-1)| := by congr 1; ring
    _ ≤ |(R-1)*t|+|t-1| := abs_add_le _ _
    _ = |R - 1| * t+(1-t) := by
      rw [abs_mul,abs_of_nonneg ht0,abs_of_nonpos (by linarith : t-1≤0)]
      ring
    _ ≤ δ*t+ε := add_le_add (mul_le_mul_of_nonneg_right hR ht0) ht
    _ ≤ δ+ε := by nlinarith

/-- The actual nonalternating-complement term is near its full q^-degree weight. -/
theorem main_class_estimate (g : ι→K[X]) [∀ i,Fact (Irreducible (g i))]
    (hm : ∀ i,(g i).Monic) (hcop : Pairwise (fun i j=>IsCoprime (g i) (g j)))
    (H : LinearMap.BilinForm K V) (hH : H.IsSymm) (hnH : H.Nondegenerate) (haH : ¬H.IsAlt)
    (hc : (∏ i,g i).natDegree+2≤Module.finrank K V)
    (cd : FormClass K (∏ i,g i).natDegree × FormClass K (Module.finrank K V-(∏ i,g i).natDegree))
    (haB : ¬(representative K cd.1).val.IsAlt) (haC : ¬(representative K cd.2).val.IsAlt)
    (e : ((Fin (∏ i,g i).natDegree→K) × (Fin (Module.finrank K V-(∏ i,g i).natDegree)→K)) ≃ₗ[K] V)
    (he : ∀ x y,H (e x) (e y)=(representative K cd.1).val x.1 y.1+(representative K cd.2).val x.2 y.2)
    (D : ℕ) (hlo : ∀ i,D≤(g i).natDegree)
    (hhi : ∀ i,2*(g i).natDegree≤Module.finrank K V-(∏ i,g i).natDegree) :
    |((Nat.card {S : SelfAdjointOperators (RingEquiv.refl K) H // ClassifiedEvent H (∏ i,g i) cd S}:ℝ)/
      Nat.card (SelfAdjointOperators (RingEquiv.refl K) H))*(Nat.card K:ℝ)^(∏ i,g i).natDegree-1| ≤
      2*((Nat.card K:ℝ)^(Module.finrank K V-(∏ i,g i).natDegree-1))⁻¹+20*Nat.card ι/(Nat.card K:ℝ)^D := by
  rw [normalized_class_identity g hm hcop H hH hnH (by omega) cd haB e he]
  let C := (representative K cd.2).val
  have hcDim : Module.finrank K (Fin (Module.finrank K V-(∏ i,g i).natDegree)→K)=
      Module.finrank K V-(∏ i,g i).natDegree := by simp
  have ht := Mathproof.Problem18OrdinaryResidualUnion20261001.residual_probability_bounds C
    (representative K cd.2).property.1 (representative K cd.2).property.2 g hm (fun i=>Fact.out)
    D hlo (by simpa using hhi)
  have hR := nonalternating_order_ratio_error H C hH (representative K cd.2).property.1
    hnH (representative K cd.2).property.2 haH haC (by rw [hcDim]; omega)
    (by rw [hcDim]; exact Nat.sub_le _ _)
  exact product_error_m0596 _ _ _ _ ht.1 ht.2.1 (by simpa only [hcDim] using hR) ht.2.2
/-- The genuine alternating-complement term is retained and uniformly suppressed
by q raised to its full dimension. -/
theorem alternating_class_bound (g : ι→K[X]) [∀ i,Fact (Irreducible (g i))]
    (hm : ∀ i,(g i).Monic) (hcop : Pairwise (fun i j=>IsCoprime (g i) (g j)))
    (H : LinearMap.BilinForm K V) (hH : H.IsSymm) (hnH : H.Nondegenerate) (haH : ¬H.IsAlt)
    (hc : (∏ i,g i).natDegree+2≤Module.finrank K V)
    (cd : FormClass K (∏ i,g i).natDegree × FormClass K (Module.finrank K V-(∏ i,g i).natDegree))
    (haB : ¬(representative K cd.1).val.IsAlt) (haC : (representative K cd.2).val.IsAlt)
    (e : ((Fin (∏ i,g i).natDegree→K) × (Fin (Module.finrank K V-(∏ i,g i).natDegree)→K)) ≃ₗ[K] V)
    (he : ∀ x y,H (e x) (e y)=(representative K cd.1).val x.1 y.1+(representative K cd.2).val x.2 y.2)
    (D : ℕ) (hlo : ∀ i,D≤(g i).natDegree)
    (hhi : ∀ i,2*(g i).natDegree≤Module.finrank K V-(∏ i,g i).natDegree) :
    ((Nat.card {S : SelfAdjointOperators (RingEquiv.refl K) H // ClassifiedEvent H (∏ i,g i) cd S}:ℝ)/
      Nat.card (SelfAdjointOperators (RingEquiv.refl K) H))*(Nat.card K:ℝ)^(∏ i,g i).natDegree ≤
      Real.exp 2*((Nat.card K:ℝ)^(Module.finrank K V-(∏ i,g i).natDegree))⁻¹ := by
  rw [normalized_class_identity g hm hcop H hH hnH (by omega) cd haB e he]
  let n := Module.finrank K V
  let c := n-(∏ i,g i).natDegree
  let C := (representative K cd.2).val
  let q : ℝ := Nat.card K
  let ga : ℝ := Nat.card (Isometries (RingEquiv.refl K) H)
  let gc : ℝ := Nat.card (Isometries (RingEquiv.refl K) C)
  have hcDim : Module.finrank K (Fin c→K)=c := by simp
  have hn : 0<n := by dsimp [n]; omega
  have hq : 0<q := by dsimp only [q]; exact_mod_cast (Nat.card_pos (α:=K))
  have hgc : 0<gc := isometries_pos_m0596 C
  have hga : ga≤q^(n.choose 2) := by
    dsimp only [ga,q]
    rw [nonalternating_isometry_card H hH hnH haH hn]
    have heN : n-1+1=n := by omega
    let O (j : ℕ) : ℝ := Nat.card (Matrix.orthogonalGroup (Fin j) K)
    have hb := (Mathproof.Problem18CharTwoOrderBounds20260930.orthogonal_order_bounds (K:=K) (n-1)).2
    change O (n-1+1)≤(Nat.card K:ℝ)^((n-1+1).choose 2) at hb
    rw [heN] at hb
    exact hb
  have hlow : Real.exp (-2)*q^(c.choose 2+c)≤gc := by
    simpa [gc,q,c,n] using alternating_isometry_lower C haC (representative K cd.2).property.2
  have hchoose : c.choose 2≤n.choose 2 := Nat.choose_le_choose 2 (Nat.sub_le _ _)
  have hpow : q^(c.choose 2+c)*q^(n.choose 2-c.choose 2)=q^c*q^(n.choose 2) := by
    rw [←pow_add,←pow_add]
    congr 1
    omega
  have hR : ga/(gc*q^(n.choose 2-c.choose 2))≤Real.exp 2*(q^c)⁻¹ := by
    apply (div_le_iff₀ (mul_pos hgc (pow_pos hq _))).mpr
    calc
      ga≤q^(n.choose 2) := hga
      _ = (Real.exp 2*(q^c)⁻¹*q^(n.choose 2-c.choose 2))*(Real.exp (-2)*q^(c.choose 2+c)) := by
        rw [Real.exp_neg]
        field_simp [hq.ne',(Real.exp_pos 2).ne']
        nlinarith [hpow]
      _ ≤ (Real.exp 2*(q^c)⁻¹*q^(n.choose 2-c.choose 2))*gc :=
        mul_le_mul_of_nonneg_left hlow (by positivity)
      _ = (Real.exp 2*(q^c)⁻¹)*(gc*q^(n.choose 2-c.choose 2)) := by ring
  have ht := Mathproof.Problem18OrdinaryResidualUnion20261001.residual_probability_bounds C
    (representative K cd.2).property.1 (representative K cd.2).property.2 g hm (fun i=>Fact.out)
    D hlo (by simpa using hhi)
  have hR0 : 0≤ga/(gc*q^(n.choose 2-c.choose 2)) := by positivity
  exact (mul_le_of_le_one_right hR0 ht.2.1).trans hR

/-- Full actual ordinary characteristic-two joint comparison. The alternating
complement contribution is counted rather than replaced by a Pfaffian ensemble. -/
theorem ambient_joint_estimate (g : ι→K[X]) [∀ i,Fact (Irreducible (g i))]
    (hm : ∀ i,(g i).Monic) (hcop : Pairwise (fun i j=>IsCoprime (g i) (g j)))
    (hs : Squarefree (∏ i,g i))
    (H : LinearMap.BilinForm K V) (hH : H.IsSymm) (hnH : H.Nondegenerate) (haH : ¬H.IsAlt)
    (hd : 0<(∏ i,g i).natDegree) (hc : (∏ i,g i).natDegree+2≤Module.finrank K V)
    (D : ℕ) (hlo : ∀ i,D≤(g i).natDegree)
    (hhi : ∀ i,2*(g i).natDegree≤Module.finrank K V-(∏ i,g i).natDegree) :
    |((Nat.card {S : SelfAdjointOperators (RingEquiv.refl K) H //
        (∏ i,g i)∣S.val.charpoly ∧ IsCoprime (∏ i,g i) (S.val.charpoly/(∏ i,g i))}:ℝ)/
      Nat.card (SelfAdjointOperators (RingEquiv.refl K) H))*(Nat.card K:ℝ)^(∏ i,g i).natDegree-1| ≤
      2*((Nat.card K:ℝ)^(Module.finrank K V-(∏ i,g i).natDegree-1))⁻¹+
        20*Nat.card ι/(Nat.card K:ℝ)^D+
        4*Real.exp 2*((Nat.card K:ℝ)^(Module.finrank K V-(∏ i,g i).natDegree))⁻¹ := by
  let p := ∏ i,g i
  have hp : p.Monic := Polynomial.monic_prod_of_monic _ _ (fun i _=>hm i)
  let d := p.natDegree
  let c := Module.finrank K V-d
  let I := FormClass K d × FormClass K c
  letI : Fintype (FormClass K d) := Fintype.ofFinite _
  letI : Fintype (FormClass K c) := Fintype.ofFinite _
  let q : ℝ := Nat.card K
  let sa : ℝ := Nat.card (SelfAdjointOperators (RingEquiv.refl K) H)
  let x (cd : I) : ℝ := Nat.card {S : SelfAdjointOperators (RingEquiv.refl K) H // ClassifiedEvent H p cd S}
  let Main (cd : I) := ¬(representative K cd.1).val.IsAlt ∧ ¬(representative K cd.2).val.IsAlt
  let E : ℝ := 2*(q^(c-1))⁻¹+20*Nat.card ι/q^D
  let η : ℝ := Real.exp 2*(q^c)⁻¹
  have hη : 0≤η := by positivity
  have hdc : d+c=Module.finrank K V := by dsimp [c,d,p]; omega
  let b := (Module.finBasis K V).reindex (finCongr hdc.symm)
  have hcard : Nat.card {cd : I//Main cd}=1 :=
    Mathproof.Problem18CharTwoMainClasses20261001.main_pair_card_eq_one hd (by dsimp [c,d,p]; omega)
  have hcount : (∑ cd:I,if Main cd then (1:ℝ) else 0)=1 := by
    rw [Finset.sum_boole, ←Fintype.card_subtype Main, ←Nat.card_eq_fintype_card, hcard]
    norm_num
  have hfour : (Nat.card I:ℝ)≤4 := by
    exact_mod_cast Mathproof.Problem18CharTwoMainClasses20261001.all_pair_card_le_four (K:=K) d c
  have hxs : (Nat.card {S : SelfAdjointOperators (RingEquiv.refl K) H //
      p∣S.val.charpoly ∧ IsCoprime p (S.val.charpoly/p)}:ℝ)=∑ cd:I,x cd := by
    dsimp only [x]
    exact_mod_cast intrinsic_event_card_sum H hH hnH p hp
  have hterm (cd : I) : |(x cd/sa)*q^d-(if Main cd then 1 else 0)|≤
      (if Main cd then E else 0)+η := by
    by_cases hB : ¬(representative K cd.1).val.IsAlt
    · obtain ⟨e,he⟩ := Mathproof.Problem18OrdinaryCompatibleClasses20261001.charTwo_compatible
        H hH hnH haH b cd hB
      by_cases hC : ¬(representative K cd.2).val.IsAlt
      · have hM : Main cd := ⟨hB,hC⟩
        rw [if_pos hM,if_pos hM]
        exact (main_class_estimate g hm hcop H hH hnH haH hc cd hB hC e he D hlo hhi).trans
          (le_add_of_nonneg_right hη)
      · have hM : ¬Main cd := fun h=>hC h.2
        rw [if_neg hM,if_neg hM,sub_zero,zero_add,abs_of_nonneg (by positivity)]
        exact alternating_class_bound g hm hcop H hH hnH haH hc cd hB (not_not.mp hC) e he D hlo hhi
    · have hM : ¬Main cd := fun h=>hB h.1
      have hz : x cd=0 := by
        letI : IsEmpty {S : SelfAdjointOperators (RingEquiv.refl K) H // ClassifiedEvent H p cd S} :=
          ⟨fun S=>hB (Mathproof.Problem18CharTwoMainClasses20261001.classified_source_not_alternating
            H p hp hs hd cd S.val S.property)⟩
        simp only [x,Nat.card_of_isEmpty,Nat.cast_zero]
      rw [if_neg hM,if_neg hM,hz]
      simpa using hη
  have hh := (Finset.abs_sum_le_sum_abs (fun cd:I=>(x cd/sa)*q^d-(if Main cd then 1 else 0))
    Finset.univ).trans (Finset.sum_le_sum (fun cd _=>hterm cd))
  have hz : (∑ cd:I,((x cd/sa)*q^d-(if Main cd then 1 else 0)))=
      (∑ cd:I,x cd)/sa*q^d-1 := by
    rw [Finset.sum_sub_distrib,hcount,←Finset.sum_mul,←Finset.sum_div]
  have he : (∑ cd:I,((if Main cd then E else 0)+η))=E+(Nat.card I:ℝ)*η := by
    rw [Finset.sum_add_distrib]
    have he1 : (∑ cd:I,if Main cd then E else 0)=E := by
      calc
        _ = ∑ cd:I,(if Main cd then (1:ℝ) else 0)*E := by
          apply Finset.sum_congr rfl
          intro cd _
          split_ifs <;> simp
        _ = (∑ cd:I,if Main cd then (1:ℝ) else 0)*E := (Finset.sum_mul ..).symm
        _ = E := by rw [hcount,one_mul]
    rw [he1]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
  rw [hz,he] at hh
  have hh' := hh.trans (add_le_add (le_refl E) (mul_le_mul_of_nonneg_right hfour hη))
  change |((Nat.card {S : SelfAdjointOperators (RingEquiv.refl K) H //
      p∣S.val.charpoly ∧ IsCoprime p (S.val.charpoly/p)}:ℝ)/sa)*q^d-1|≤E+4*Real.exp 2*(q^c)⁻¹
  rw [hxs]
  simpa only [η,mul_assoc] using hh'

end
end Mathproof.Problem18OrdinaryCharTwoJointEstimate20261001
end

-- Module 598/1686: Mathproof.Meta.Problem18OrdinarySpectralJointError20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
namespace Mathproof.Problem18OrdinarySpectralJointError20261001
noncomputable section

/-- The complete ordinary type-sum errors fit the already audited factorial-
moment tolerance; this uses no independence of the primary events. -/
theorem ordinary_error_small (q b : ℝ) (hq : 2≤q) (hb : 1≤b)
    (t c D j : ℕ) (ht : 1≤t) (hlog : Real.log b≤t)
    (hc : 512*t≤ c) (hD : 64*t≤D) (hj : j≤8*t) :
    64/q^(c/4)+(20*(j:ℝ))/q^D≤Real.exp (-3*Real.log b) := by
  have hq0 : 0<q := by linarith
  have hq1 : 1≤q := by linarith
  have heff : 32*t≤ c/16 := by omega
  have hexp : c/16+5≤ c/4 := by omega
  have h32 : (32:ℝ)≤q^5 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hq 5
    norm_num at hh
    exact hh
  have hp : 32*q^(c/16)≤q^(c/4) := by
    calc
      _ ≤ q^(c/16)*q^5 := by nlinarith [pow_pos hq0 (c/16)]
      _ = q^(c/16+5) := (pow_add _ _ _).symm
      _ ≤ q^(c/4) := pow_le_pow_right₀ hq1 hexp
  have hfirst : 64/q^(c/4)≤2/q^(c/16) := by
    apply (div_le_div_iff₀ (pow_pos hq0 _) (pow_pos hq0 _)).mpr
    nlinarith
  have hsecond : (20*(j:ℝ))/q^D≤(22*(j:ℝ))/q^(D/2) := by
    calc
      _ ≤ (22*(j:ℝ))/q^D := div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α:=ℝ) j]) (pow_nonneg hq0.le _)
      _ ≤ (22*(j:ℝ))/q^(D/2) := div_le_div_of_nonneg_left (by positivity)
        (pow_pos hq0 _) (pow_le_pow_right₀ hq1 (Nat.div_le_self _ _))
  exact (add_le_add hfirst hsecond).trans
    (Mathproof.Problem18SpectralJointError20261001.joint_error_small q b hq hb
      t (c/16) D j ht hlog heff hD hj)
end
end Mathproof.Problem18OrdinarySpectralJointError20261001
end

-- Module 599/1686: Mathproof.Meta.Problem18OrdinaryWindowJoint20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18OrdinaryWindowJoint20261001
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical Polynomial Module
open scoped BigOperators
open Mathproof.Problem18SelfAdjointBlockCount20260930
open Mathproof.Problem18SelectedFactorIndex20261001
variable {K V ι : Type*} [Field K] [Fintype K] [Fintype ι] [Nonempty ι]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

def PrimaryEvent (f : K[X]) (S : Module.End K V) : Prop :=
  f∣S.charpoly ∧ IsCoprime f (S.charpoly/f)

/-- Actual ordinary multi-primary events satisfy exactly the relative error
required by the certified finite sieve, in every finite characteristic. -/
theorem window_joint_estimate
    (B : LinearMap.BilinForm K V) (hB : B.IsSymm) (hnB : B.Nondegenerate) (haB : ¬B.IsAlt)
    (b : ℕ) (hb : 1≤b) (hbn : b≤Module.finrank K V)
    (hlarge : (2:ℝ)^80*(1+Real.log (b:ℝ))^2≤b)
    (g : ι→K[X]) (hm : ∀ i,(g i).Monic) (hi : ∀ i,Irreducible (g i)) (hinj : Function.Injective g)
    (hj : Nat.card ι≤8*(Nat.ceil (Real.log (b:ℝ))+1))
    (hlo : ∀ i,4096*(Nat.ceil (Real.log (b:ℝ))+1)≤(g i).natDegree)
    (hhi : ∀ i,(g i).natDegree≤b/(1024*(Nat.ceil (Real.log (b:ℝ))+1))) :
    |((Nat.card {S : SelfAdjointOperators (RingEquiv.refl K) B //∀ i,PrimaryEvent (g i) S.val}:ℝ)/
      Nat.card (SelfAdjointOperators (RingEquiv.refl K) B))*(∏ i,(Nat.card K:ℝ)^(g i).natDegree)-1| ≤
      Real.exp (-3*Real.log (b:ℝ)) := by
  letI (i : ι) : Fact (Irreducible (g i)) := ⟨hi i⟩
  let t := Nat.ceil (Real.log (b:ℝ))+1
  let D := 4096*t
  let L := b/(1024*t)
  let k := 8*t
  let p := ∏ i,g i
  let d := p.natDegree
  let c := Module.finrank K V-d
  let q : ℝ := Nat.card K
  have ht : 1≤t := by dsimp [t]; omega
  have hdeg : d=∑ i,(g i).natDegree := Polynomial.natDegree_prod_of_monic _ _ (fun i _=>hm i)
  have hw := Mathproof.Problem18SpectralWindowParameters20260930.window_parameters b hb hlarge
  change 2≤D ∧ D≤L ∧ Even k ∧ _ ∧ k*L≤b/128 ∧ _ ∧ _ at hw
  have hd : d≤k*L := by
    rw [hdeg]
    calc
      _ ≤ ∑ _i:ι,L := Finset.sum_le_sum (fun i _=>hhi i)
      _ = Nat.card ι*L := by simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card]
      _ ≤ k*L := Nat.mul_le_mul_right L hj
  have hdk : d≤b/128 := hd.trans hw.2.2.2.2.1
  have hk : 1≤k := by dsimp [k]; omega
  have hL : L≤b/128 := by nlinarith [hw.2.2.2.2.1]
  have hb128 : 128*(b/128)≤b := by nlinarith [Nat.div_mul_le_self b 128]
  have hDc : 512*t≤ c := by
    have hDL := hw.2.1
    dsimp only [D] at hDL
    dsimp only [c]
    omega
  have hc : d+8≤Module.finrank K V := by dsimp only [c] at hDc; omega
  have hmargin : ∀ i,2*(g i).natDegree≤ c := by
    intro i
    have hh := hhi i
    change (g i).natDegree≤L at hh
    dsimp only [c]
    omega
  have hdpos : 0<d := by
    let i := Classical.arbitrary ι
    rw [hdeg]
    exact (hi i).natDegree_pos.trans_le (Finset.single_le_sum (fun j _=>Nat.zero_le ((g j).natDegree)) (Finset.mem_univ i))
  have hcop := selected_coprime g hm hi hinj
  have hpSq : Squarefree p := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro i _ j _ hij
      exact (hcop hij).isRelPrime
    · intro i _
      exact (hi i).squarefree
  have hq : 2≤q := by dsimp only [q]; exact_mod_cast (Finite.one_lt_card (α:=K))
  have hq0 : 0<q := by linarith
  have hq1 : 1≤q := by linarith
  have herr : |((Nat.card {S : SelfAdjointOperators (RingEquiv.refl K) B //
      p∣S.val.charpoly ∧ IsCoprime p (S.val.charpoly/p)}:ℝ)/
      Nat.card (SelfAdjointOperators (RingEquiv.refl K) B))*q^d-1|≤64/q^(c/4)+20*Nat.card ι/q^D := by
    by_cases ho : ringChar K ≠ 2
    · have he := Mathproof.Problem18OrdinaryOddJointEstimate20261001.ambient_joint_estimate
        g ho hm hcop B hB hnB hdpos hc D hlo hmargin
      apply he.trans
      change 8*(q^(c/4))⁻¹+20*Nat.card ι/q^D≤_
      simp only [div_eq_mul_inv]
      have hp : 0≤(q^(c/4))⁻¹ := by positivity
      nlinarith
    · letI : CharP K 2 := by rw [←not_not.mp ho]; infer_instance
      have he := Mathproof.Problem18OrdinaryCharTwoJointEstimate20261001.ambient_joint_estimate
        g hm hcop hpSq B hB hnB haB hdpos (by change d+2≤Module.finrank K V; omega) D hlo hmargin
      apply he.trans
      have h1 : (q^(c-1))⁻¹≤(q^(c/4))⁻¹ :=
        (inv_le_inv₀ (pow_pos hq0 _) (pow_pos hq0 _)).mpr (pow_le_pow_right₀ hq1 (by omega))
      have h2 : (q^c)⁻¹≤(q^(c/4))⁻¹ :=
        (inv_le_inv₀ (pow_pos hq0 _) (pow_pos hq0 _)).mpr (pow_le_pow_right₀ hq1 (Nat.div_le_self _ _))
      have hexp : Real.exp 2≤9 := by
        rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
        nlinarith [Real.exp_one_lt_three,Real.exp_pos 1]
      have hmexp := mul_le_mul_of_nonneg_right hexp (show 0≤(q^c)⁻¹ by positivity)
      change 2*(q^(c-1))⁻¹+20*Nat.card ι/q^D+4*Real.exp 2*(q^c)⁻¹≤_
      simp only [div_eq_mul_inv]
      nlinarith [show 0≤(q^(c/4))⁻¹ by positivity]
  have hcount : Nat.card {S : SelfAdjointOperators (RingEquiv.refl K) B //
      p∣S.val.charpoly ∧ IsCoprime p (S.val.charpoly/p)}=
      Nat.card {S : SelfAdjointOperators (RingEquiv.refl K) B //∀ i,PrimaryEvent (g i) S.val} := by
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight (fun S=>Mathproof.Problem18SimpleProductEvent20261001.simple_product_iff
      g (fun i=>(hi i).ne_zero) hcop S.val.charpoly)
  have hweight : (∏ i,(Nat.card K:ℝ)^(g i).natDegree)=q^d := by
    rw [Finset.prod_pow_eq_pow_sum,←hdeg]
  rw [hcount] at herr
  rw [hweight]
  exact herr.trans (Mathproof.Problem18OrdinarySpectralJointError20261001.ordinary_error_small q (b:ℝ)
    hq (by exact_mod_cast hb) t c D (Nat.card ι) ht
    (by have:=Nat.le_ceil (Real.log (b:ℝ)); dsimp [t]; push_cast; linarith)
    hDc (by dsimp [D]; omega) hj)
end
end Mathproof.Problem18OrdinaryWindowJoint20261001
end

-- Module 600/1686: Mathproof.Meta.Problem18OrdinarySpectralSieve20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18OrdinarySpectralSieve20261001
noncomputable section
open Classical Polynomial Module
open scoped BigOperators
open Mathproof.Problem18OrdinaryWindowJoint20261001
open Mathproof.Problem18HermitianSpectralSieve20261001
open Mathproof.Problem18SelfAdjointBlockCount20260930
open Mathproof.Problem18SpectralWindowWeights20260930
variable {K V : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] Finset.univ

/-- Genuine full ordinary symmetric samples satisfy the logarithm-squared spectral failure bound.
The events are the actual simple-primary polynomial events, including every actual complementary form class. -/
theorem spectral_window_failure_le
    (B : LinearMap.BilinForm K V) (hB : B.IsSymm) (hnB : B.Nondegenerate) (haB : ¬B.IsAlt)
    (b : ℕ) (hb : 1≤b) (hbn : b≤Module.finrank K V)
    (hlarge : (2:ℝ)^80*(1+Real.log (b:ℝ))^2≤b) :
    let t := Nat.ceil (Real.log (b:ℝ))+1
    let D := 4096*t
    let L := b/(1024*t)
    (Nat.card {T : SelfAdjointOperators (RingEquiv.refl K) B //
      ∀ z : Window K D L,
        ¬PrimaryEvent (windowPolynomial z) T.val} : ℝ)/
      Nat.card (SelfAdjointOperators (RingEquiv.refl K) B) ≤
        (Real.exp 64+2)*(1+Real.log (b:ℝ))^2/b := by
  letI : Finite V := Finite.of_injective (Module.finBasis K V).equivFun (Module.finBasis K V).equivFun.injective
  letI : Finite (Module.End K V) := Finite.of_injective (fun T : Module.End K V=>(T:V→V)) DFunLike.coe_injective
  let Ω := SelfAdjointOperators (RingEquiv.refl K) B
  letI : Fintype Ω := Fintype.ofFinite _
  letI : Nonempty Ω := ⟨⟨0,by intro x y; simp⟩⟩
  let t := Nat.ceil (Real.log (b:ℝ))+1
  let D := 4096*t
  let L := b/(1024*t)
  let k := 8*t
  let I := Window K D L
  letI : Fintype I := Fintype.ofFinite _
  let P (T : Ω) (z : I) := PrimaryEvent (windowPolynomial z) T.val
  let q := Nat.card K
  let w (z : I) : ℝ := 1/(q:ℝ)^z.1.val
  let ε := Real.exp (-3*Real.log (b:ℝ))
  have hw := Mathproof.Problem18SpectralWindowParameters20260930.window_parameters b hb hlarge
  change 2≤D ∧ D≤L ∧ Even k ∧ _ ∧ k*L≤b/128 ∧ _ ∧ _ at hw
  have hq : 2≤q := Finite.one_lt_card
  have hqR : (2:ℝ)≤q := by exact_mod_cast hq
  have hd (z : I) : 2≤z.1.val := hw.1.trans (Finset.mem_Icc.mp z.1.property).1
  have hden (z : I) : 1≤(q:ℝ)^z.1.val := one_le_pow₀ (by linarith)
  have hw0 (z : I) : 0≤w z := by dsimp only [w]; exact div_nonneg (by norm_num) (by linarith [hden z])
  have hw1 (z : I) : w z≤1 := by dsimp only [w]; exact (div_le_one (by linarith [hden z])).mpr (hden z)
  have hmean : (∑ z : I,w z)=∑ d∈Finset.Icc D L,
      (Nat.card (Mathproof.Problem18MonicDivisibilityBoundary20260930.IrreducibleDegree (K:=K) d):ℝ)/
        ((q:ℝ)^d) := by
    have hsum := sum_window K D L (fun d=>1/((q:ℝ)^d))
    have hsum' : (∑ z : I,w z)=∑ d∈Finset.Icc D L,
        (Nat.card (Mathproof.Problem18MonicDivisibilityBoundary20260930.IrreducibleDegree (K:=K) d):ℝ)*
          (1/((q:ℝ)^d)) := by
      convert! hsum using 1 <;> congr! (postTransparency := .reducible)
    rw [hsum']
    apply Finset.sum_congr rfl
    intro d _
    ring
  have hmlo := Mathproof.Problem18SpectralWindowMean20260930.ordinary_window_mean_lower K D L hw.1 hw.2.1
  have hmhi := ordinary_window_mean_upper K D L (by omega)
  have hml : Real.log (b:ℝ)-2*Real.log (1+Real.log (b:ℝ))-64≤∑ z:I,w z := by
    rw [hmean]
    linarith [hw.2.2.2.2.2.1]
  have hmu : (∑ z:I,w z)≤(5/4:ℝ)*Real.log (b:ℝ) := by
    rw [hmean]
    linarith [hw.2.2.2.2.2.2]
  apply Mathproof.Problem18UniformFiniteSieve20261001.uniform_sieve_bound P w hw0 hw1
    (b:ℝ) 64 ε (by exact_mod_cast hb) (Real.exp_nonneg _) le_rfl hml hmu k hw.2.2.1 hw.2.2.2.1
  intro s hs
  by_cases hs0 : s.Nonempty
  · letI : Nonempty s := hs0.coe_sort
    let g (i : s) := windowPolynomial i.val
    have hm (i : s) : (g i).Monic := i.val.2.val.property.1
    have hi (i : s) : Irreducible (g i) := i.val.2.property
    have hinj : Function.Injective g := (windowPolynomial_injective D L).comp Subtype.val_injective
    have hj : Nat.card s≤k := by simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using hs
    have hlo (i : s) : D≤(g i).natDegree := by
      rw [show (g i).natDegree=i.val.1.val from i.val.2.val.property.2]
      exact (Finset.mem_Icc.mp i.val.1.property).1
    have hhi (i : s) : (g i).natDegree≤L := by
      rw [show (g i).natDegree=i.val.1.val from i.val.2.val.property.2]
      exact (Finset.mem_Icc.mp i.val.1.property).2
    have he := Mathproof.Problem18OrdinaryWindowJoint20261001.window_joint_estimate
      B hB hnB haB b hb hbn hlarge g hm hi hinj hj hlo hhi
    let N : ℝ := ∏ i:s,(q:ℝ)^(g i).natDegree
    have hNeq : N=∏ i:s,(q:ℝ)^i.val.1.val := by
      apply Finset.prod_congr rfl
      intro i _
      rw [show (g i).natDegree=i.val.1.val from i.val.2.val.property.2]
    have hN : 0<N := by rw [hNeq]; exact Finset.prod_pos (fun i _=>by positivity)
    have hc : Nat.card {T : Ω//∀ i:s,PrimaryEvent (g i) T.val}=
        Nat.card {T : Ω//∀ i∈s,P T i} := by
      apply Nat.card_congr
      exact Equiv.subtypeEquiv (Equiv.refl _) (fun T=>by simp only [P,g,Subtype.forall,Equiv.refl_apply])
    have he' : |((Nat.card {T : Ω//∀ i∈s,P T i}:ℝ)/Nat.card Ω)*(N:ℝ)-1|≤ε := by
      have he₀ : |((Nat.card {T : Ω//∀ i:s,PrimaryEvent (g i) T.val}:ℝ)/
          Nat.card Ω)*(N:ℝ)-1|≤ε := he
      rw [hc] at he₀
      exact he₀
    have hp := Mathproof.Problem18UniformFiniteSieve20261001.relative_joint_divide _ _ _ hN he'
    have hweight : (N:ℝ)⁻¹=∏ i∈s,w i := by
      rw [hNeq,←Finset.prod_inv_distrib]
      simpa only [w,one_div] using (Finset.prod_coe_sort s (fun i=>((q:ℝ)^i.1.val)⁻¹))
    rwa [hweight] at hp
  · have hse : s=∅ := Finset.not_nonempty_iff_eq_empty.mp hs0
    subst s
    have hΩ : 0<Nat.card Ω := Nat.card_pos
    have he : Nat.card {T : Ω//∀ i∈(∅:Finset I),P T i}=Nat.card Ω := by
      apply Nat.card_congr
      exact Equiv.subtypeUnivEquiv (by intro T; simp)
    simp only [he,Finset.prod_empty,mul_one]
    rw [div_self (by exact_mod_cast (Nat.ne_of_gt hΩ)),sub_self,abs_zero]
    exact Real.exp_nonneg _
end
end Mathproof.Problem18OrdinarySpectralSieve20261001
end

-- Module 601/1686: Mathproof.Meta.Problem18OrdinarySpectralMatrix20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18OrdinarySpectralMatrix20261001
noncomputable section
open Classical Polynomial Matrix Module
open scoped Matrix BigOperators
open Mathproof.Problem18FinalFactor20260930
open Mathproof.Problem18SelfAdjointBlockCount20260930
open Mathproof.Problem18OrdinaryWindowJoint20261001
open Mathproof.Problem18OrdinarySpectralSieve20261001
open Mathproof.Problem18HermitianSpectralSieve20261001 (windowPolynomial)
open Mathproof.Problem18HermitianSpectralMatrix20261001 (window_constant_ne_zero)
open Mathproof.Problem18SpectralWindowWeights20260930
open Mathproof.Problem18RectangularPrimaryTransfer20261001
open Mathproof.Problem18TensorSpectralTransfer20261001
open Mathproof.Problem18CharTwoGram20260930 (SymMat)
variable {K : Type*} [Field K] [Fintype K]
set_option backward.isDefEq.respectTransparency false

private theorem standardForm_apply (n : ℕ) (x y : Fin n→K) :
    standardForm n x y=x ⬝ᵥ y := by
  simp only [standardForm,Matrix.toBilin'_apply',Matrix.one_mulVec]

theorem matrix_symmetric {n : ℕ} (S : Module.End K (Fin n→K))
    (hS : ∀ x y,standardForm n (S x) y=standardForm n x (S y)) :
    S.toMatrix'.IsSymm := by
  ext i j
  have h := hS (Pi.single i 1) (Pi.single j 1)
  simpa [standardForm_apply,LinearMap.toMatrix'_apply] using h

theorem operator_symmetric {n : ℕ} (M : SymMat n K) :
    ∀ x y,standardForm n (M.val.toLin' x) y=standardForm n x (M.val.toLin' y) := by
  intro x y
  rw [standardForm_apply,standardForm_apply]
  change (M.val*ᵥx) ⬝ᵥ y=x ⬝ᵥ (M.val*ᵥy)
  rw [Matrix.dotProduct_mulVec]
  rw [←Matrix.mulVec_transpose,M.property]

/-- Literal full symmetric matrices are exactly self-adjoint operators for I. -/
def standardMatrixEquiv (n : ℕ) :
    SelfAdjointOperators (RingEquiv.refl K) (standardForm (K:=K) n) ≃ SymMat n K where
  toFun S := ⟨S.val.toMatrix',matrix_symmetric S.val S.property⟩
  invFun M := ⟨M.val.toLin',operator_symmetric M⟩
  left_inv S := Subtype.ext (Matrix.toLin'_toMatrix' S.val)
  right_inv M := Subtype.ext (LinearMap.toMatrix'_toLin' M.val)

theorem standardMatrixEquiv_charpoly (n : ℕ)
    (S : SelfAdjointOperators (RingEquiv.refl K) (standardForm (K:=K) n)) :
    (standardMatrixEquiv n S).val.charpoly=S.val.charpoly := by
  change S.val.toMatrix'.charpoly=S.val.charpoly
  rw [←Matrix.charpoly_toLin',Matrix.toLin'_toMatrix']

/-- Full ordinary matrix spectral failure has the same uniform logarithmic bound
in odd and even characteristic; no alternating sample replacement is made. -/
theorem matrix_spectral_failure_le (n b : ℕ) (hb : 1≤b) (hbn : b≤n)
    (hlarge : (2:ℝ)^80*(1+Real.log (b:ℝ))^2≤b) :
    let D := 4096*(Nat.ceil (Real.log (b:ℝ))+1)
    let L := b/(1024*(Nat.ceil (Real.log (b:ℝ))+1))
    density (fun H : SymMat n K=>NoPrimary (fun z : Window K D L=>windowPolynomial z) H.val)≤
      (Real.exp 64+2)*(1+Real.log (b:ℝ))^2/b := by
  dsimp only
  let D := 4096*(Nat.ceil (Real.log (b:ℝ))+1)
  let L := b/(1024*(Nat.ceil (Real.log (b:ℝ))+1))
  let B := standardForm (K:=K) n
  have haB : ¬B.IsAlt := by
    intro ha
    have hz := ha.self_eq_zero (Pi.single (⟨0,by omega⟩ : Fin n) (1:K))
    simpa [B,standardForm,Matrix.toBilin'_apply'] using hz
  have hs := spectral_window_failure_le B (standardForm_symm n) (standardForm_nondegenerate n)
    haB b hb (by simpa using hbn) hlarge
  have hc : Nat.card {S : SelfAdjointOperators (RingEquiv.refl K) B //
      ∀ z : Window K D L,¬PrimaryEvent (windowPolynomial z) S.val}=
    Nat.card {H : SymMat n K // NoPrimary (fun z : Window K D L=>windowPolynomial z) H.val} := by
    apply Nat.card_congr
    apply (standardMatrixEquiv n).subtypeEquiv
    intro S
    simp only [NoPrimary,PrimaryEvent,standardMatrixEquiv_charpoly]
  have hfull := Nat.card_congr (standardMatrixEquiv (K:=K) n)
  change (Nat.card {S : SelfAdjointOperators (RingEquiv.refl K) B //
      ∀ z : Window K D L,¬PrimaryEvent (windowPolynomial z) S.val}:ℝ)/
      Nat.card (SelfAdjointOperators (RingEquiv.refl K) B)≤_ at hs
  rw [hc,hfull] at hs
  exact hs

private theorem sqrt_failure {b C : ℝ} (hb : 1≤b) (hC : 0≤C) :
    Real.sqrt (C*((Real.exp 64+2)*(1+Real.log b)^2/b))=
      Real.sqrt (C*(Real.exp 64+2))*(1+Real.log b)/Real.sqrt b := by
  have hl : 0≤1+Real.log b := by linarith [Real.log_nonneg hb]
  have hrad : C*((Real.exp 64+2)*(1+Real.log b)^2/b)=
      (C*(Real.exp 64+2))*(1+Real.log b)^2/b := by ring
  rw [hrad,Real.sqrt_div,Real.sqrt_mul (by positivity),Real.sqrt_sq_eq_abs,abs_of_nonneg hl] <;> positivity

/-- Literal tensor Gram failure in every sorted odd-field format. -/
theorem odd_tensor_spectral_failure_le [StarRing K] [TrivialStar K] (h2 : (2:K)≠0)
    (a b c : ℕ) (ha : 1≤a) (hb : 1≤b) (hbc : b≤ c)
    (hlarge : (2:ℝ)^80*(1+Real.log (b:ℝ))^2≤b) :
    let D := 4096*(Nat.ceil (Real.log (b:ℝ))+1)
    let L := b/(1024*(Nat.ceil (Real.log (b:ℝ))+1))
    density (fun A : Matrix (Fin c) (Fin a×Fin b) K=>
      NoPrimary (fun z : Window K D L=>windowPolynomial z) (A*Aᴴ))≤
      Real.sqrt (12*(Real.exp 64+2))*(1+Real.log (b:ℝ))/Real.sqrt (b:ℝ) := by
  dsimp only
  let D := 4096*(Nat.ceil (Real.log (b:ℝ))+1)
  let L := b/(1024*(Nat.ceil (Real.log (b:ℝ))+1))
  let p (z : Window K D L) := windowPolynomial z
  have hp (z : Window K D L) : (p z).coeff 0≠0 := window_constant_ne_zero (by dsimp [D]; omega) z
  have ht := odd_tensor_primary_failure_le h2 a b c p hp
  have hs := matrix_spectral_failure_le (K:=K) (min c (a*b)) b hb
    (median_le_tested_dimension a b c ha hbc) hlarge
  have he : density (fun H : selfAdjoint (Matrix (Fin (min c (a*b))) (Fin (min c (a*b))) K)=>NoPrimary p H.val)=
      density (fun H : SymMat (min c (a*b)) K=>NoPrimary p H.val) := by
    let e : selfAdjoint (Matrix (Fin (min c (a*b))) (Fin (min c (a*b))) K) ≃
        SymMat (min c (a*b)) K :=
      (Mathproof.Problem18OddConditionedGram20260930.matrixEquiv (K:=K) (min c (a*b))).symm
    unfold density
    have hv (H : selfAdjoint (Matrix (Fin (min c (a*b))) (Fin (min c (a*b))) K)) :
        (e H).val=H.val := rfl
    have hc := Nat.card_congr (e.subtypeEquiv
      (p := fun H=>NoPrimary p H.val) (q := fun H=>NoPrimary p H.val)
      (fun H=>by rw [hv H]))
    rw [hc,Nat.card_congr e]
  rw [he] at ht
  have hh := ht.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ)≤12)))
  rw [sqrt_failure (by exact_mod_cast hb) (by norm_num : (0:ℝ)≤12)] at hh
  exact hh

/-- Literal characteristic-two ordinary tensor Gram failure, including tall and
wide flattenings and all actual alternating complementary strata. -/
theorem charTwo_tensor_spectral_failure_le [CharP K 2]
    (a b c : ℕ) (ha : 1≤a) (hb : 1≤b) (hbc : b≤ c)
    (hlarge : (2:ℝ)^80*(1+Real.log (b:ℝ))^2≤b) :
    let D := 4096*(Nat.ceil (Real.log (b:ℝ))+1)
    let L := b/(1024*(Nat.ceil (Real.log (b:ℝ))+1))
    density (fun A : Matrix (Fin c) (Fin a×Fin b) K=>
      NoPrimary (fun z : Window K D L=>windowPolynomial z) (A*A.transpose))≤
      Real.sqrt (5*(Real.exp 64+2))*(1+Real.log (b:ℝ))/Real.sqrt (b:ℝ) := by
  dsimp only
  let D := 4096*(Nat.ceil (Real.log (b:ℝ))+1)
  let L := b/(1024*(Nat.ceil (Real.log (b:ℝ))+1))
  let p (z : Window K D L) := windowPolynomial z
  have hp (z : Window K D L) : (p z).coeff 0≠0 := window_constant_ne_zero (by dsimp [D]; omega) z
  have ht := charTwo_tensor_primary_failure_le a b c p hp
  have hs := matrix_spectral_failure_le (K:=K) (min c (a*b)) b hb
    (median_le_tested_dimension a b c ha hbc) hlarge
  have hh := ht.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ)≤5)))
  rw [sqrt_failure (by exact_mod_cast hb) (by norm_num : (0:ℝ)≤5)] at hh
  exact hh
end
end Mathproof.Problem18OrdinarySpectralMatrix20261001
end

-- Module 602/1686: Mathproof.Meta.Problem18AnchorSelectionNormalization20261001
section
set_option autoImplicit false
namespace Mathproof.Problem18AnchorSelectionNormalization20261001
noncomputable section
open Classical
open scoped BigOperators
open Mathproof.Problem18RootConditionedAssembly20261001
variable {Ω X : Type*} [Fintype Ω] [Fintype X]

/-- Finite averaging is exactly the actual uniform product-sample probability. -/
theorem reference_eq_product (P : Ω→X→Prop) :
    reference P=probability (fun z : Ω×X=>P z.1 z.2) := by
  let e : {z : Ω×X//P z.1 z.2}≃((g : Ω)×{x : X//P g x}) :=
    { toFun := fun z=>⟨z.val.1,z.val.2,z.property⟩
      invFun := fun z=>⟨(z.1,z.2.val),z.2.property⟩
      left_inv := fun _=>rfl
      right_inv := fun _=>rfl }
  unfold reference probability
  rw [Nat.card_congr e,Nat.card_sigma,Nat.cast_sum,Fintype.card_prod,Nat.cast_mul]
  rw [←Finset.sum_div,div_div]
  congr 1
  ring

/-- Exposing only admissible anchors changes their sampling weight by the
actual fraction of admissible anchors, before any event estimate is used. -/
theorem restricted_reference_eq (G : Ω→Prop) (P : Ω→X→Prop) :
    ((Fintype.card {g : Ω//G g}:ℝ)/Fintype.card Ω)*reference (fun g : {g : Ω//G g}=>P g.val)=
      probability (fun z : Ω×X=>G z.1 ∧ P z.1 z.2) := by
  let e : {z : Ω×X//G z.1 ∧ P z.1 z.2}≃((g : {g : Ω//G g})×{x : X//P g.val x}) :=
    { toFun := fun z=>⟨⟨z.val.1,z.property.1⟩,z.val.2,z.property.2⟩
      invFun := fun z=>⟨(z.1.val,z.2.val),z.1.property,z.2.property⟩
      left_inv := fun _=>rfl
      right_inv := fun _=>rfl }
  unfold reference probability
  rw [Nat.card_congr e,Nat.card_sigma,Nat.cast_sum,Fintype.card_prod,Nat.cast_mul,←Finset.sum_div,div_div]
  by_cases hg : Fintype.card {g : Ω//G g}=0
  · letI : IsEmpty {g : Ω//G g} := Fintype.card_eq_zero_iff.mp hg
    simp [hg]
  · have hgR : (Fintype.card {g : Ω//G g}:ℝ)≠0 := by exact_mod_cast hg
    simp only [div_eq_mul_inv,mul_inv_rev]
    calc
      _ = ((Fintype.card {g : Ω//G g}:ℝ)*(Fintype.card {g : Ω//G g}:ℝ)⁻¹)*
        ((∑ g : {g : Ω//G g},(Nat.card {x : X//P g.val x}:ℝ))*
          ((Fintype.card X:ℝ)⁻¹*(Fintype.card Ω:ℝ)⁻¹)) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hgR,one_mul]

/-- Dropping the full-rank restriction in the reference event costs no inverse
rank probability. All dependence of P on the exposed anchor is retained. -/
theorem restricted_reference_le (G : Ω→Prop) (P : Ω→X→Prop) :
    ((Fintype.card {g : Ω//G g}:ℝ)/Fintype.card Ω)*reference (fun g : {g : Ω//G g}=>P g.val)≤
      reference P := by
  rw [restricted_reference_eq,reference_eq_product]
  unfold probability
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.card_le_card_of_injective
    (fun z : {z : Ω×X//G z.1 ∧ P z.1 z.2}=>(⟨z.val,z.property.2⟩ :
      {z : Ω×X//P z.1 z.2}))
    (by intro x y h; exact Subtype.ext (congrArg (fun z : {z : Ω×X//P z.1 z.2}=>z.val) h))
/-- A conditioned estimate on the genuine injective-anchor population yields
an unconditional raw-sample estimate after multiplying by its sampling fraction.
The error decreases and the ideal event loses its rank restriction safely. -/
theorem admissible_raw_bound {Y : Type*} [Fintype Y]
    (G : Ω→Prop) (P : Ω→X→Prop) (Q : Ω→Y→Prop) (κ ε : ℝ)
    (hκ : 0≤κ) (hε : 0≤ε)
    (h : reference (fun g : {g : Ω//G g}=>P g.val)≤
      κ*(reference (fun g : {g : Ω//G g}=>Q g.val)+ε)) :
    probability (fun z : Ω×X=>G z.1 ∧ P z.1 z.2)≤κ*(reference Q+ε) := by
  let f : ℝ := (Fintype.card {g : Ω//G g}:ℝ)/Fintype.card Ω
  have hf0 : 0≤f := by positivity
  have hf1 : f≤1 := div_le_one_of_le₀ (by exact_mod_cast Fintype.card_subtype_le G) (by positivity)
  rw [←restricted_reference_eq G P]
  change f*reference (fun g : {g : Ω//G g}=>P g.val)≤_
  calc
    _ ≤ f*(κ*(reference (fun g : {g : Ω//G g}=>Q g.val)+ε)) := mul_le_mul_of_nonneg_left h hf0
    _ = κ*(f*reference (fun g : {g : Ω//G g}=>Q g.val)+f*ε) := by ring
    _ ≤ κ*(reference Q+ε) := mul_le_mul_of_nonneg_left
      (add_le_add (restricted_reference_le G Q) (by nlinarith)) hκ
end
end Mathproof.Problem18AnchorSelectionNormalization20261001
end

-- Module 603/1686: Mathproof.Meta.Problem18IrreducibleUnionNumerics20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18IrreducibleUnionNumerics20260930

/-- A deliberately loose polynomial absorption bound avoids fractional powers. -/
theorem succ_le_two_pow (n : ℕ) : n+1 ≤ 2^n := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [pow_succ]; omega

theorem rank_cutoff_exponent (n r : ℕ) (hr : 256 ≤ r) (hrn : 2*r ≤ n) :
    3*n+2*r ≤ n*r/8 := by
  apply (Nat.le_div_iff_mul_le (by omega : 0<8)).mpr
  have hm := Nat.mul_le_mul_left n hr
  nlinarith

/-- The complete at-most-2n degree/involution prefactor costs less than q^r.
In particular this is stronger than the required 256*q^(-r/128). -/
theorem degree_involution_union_bound (q : ℝ) (hq : 2 ≤ q)
    (n r : ℕ) (hr : 256 ≤ r) (hrn : 2*r ≤ n) :
    (2*n : ℝ)*(64*(r+5)*q^(2*n)*(q^(n*r/8))⁻¹) ≤
      256*(q^r)⁻¹ := by
  have hq0 : 0<q := by linarith
  have hq1 : 1≤q := by linarith
  have hnq : (n : ℝ) ≤ q^n := by
    have h : (n+1 : ℝ) ≤ (2 : ℝ)^n := by exact_mod_cast succ_le_two_pow n
    exact (by linarith : (n : ℝ) ≤ (2 : ℝ)^n).trans (pow_le_pow_left₀ (by norm_num) hq n)
  have hrq : (r+1 : ℝ) ≤ q^r := by
    have h : (r+1 : ℝ) ≤ (2 : ℝ)^r := by exact_mod_cast succ_le_two_pow r
    exact h.trans (pow_le_pow_left₀ (by norm_num) hq r)
  have hpref : (2*n : ℝ)*(64*(r+5)) ≤ 256*((n : ℝ)*(r+1)) := by
    have hr' : (3 : ℝ)≤ r := by exact_mod_cast (show 3≤ r by omega)
    have hn' : (0 : ℝ)≤n := by positivity
    nlinarith
  have hprod : (n : ℝ)*(r+1) ≤ q^(n+r) := by
    rw [pow_add]
    exact mul_le_mul hnq hrq (by positivity) (by positivity)
  have hexp := rank_cutoff_exponent n r hr hrn
  have hpow : q^(3*n+2*r) ≤ q^(n*r/8) := pow_le_pow_right₀ hq1 hexp
  have hcancel : q^(3*n+r)*(q^(n*r/8))⁻¹ ≤ (q^r)⁻¹ := by
    rw [← one_div (q^r)]
    apply (le_div_iff₀ (pow_pos hq0 r)).mpr
    change q^(3*n+r)*(q^(n*r/8))⁻¹*q^r ≤ 1
    rw [mul_right_comm, ← pow_add]
    have heq : 3*n+r+r=3*n+2*r := by omega
    rw [heq, ← div_eq_mul_inv]
    exact (div_le_one (pow_pos hq0 _)).mpr hpow
  calc
    _ = ((2*n : ℝ)*(64*(r+5)))*q^(2*n)*(q^(n*r/8))⁻¹ := by ring
    _ ≤ (256*((n : ℝ)*(r+1)))*q^(2*n)*(q^(n*r/8))⁻¹ := by gcongr
    _ ≤ (256*q^(n+r))*q^(2*n)*(q^(n*r/8))⁻¹ := by gcongr
    _ = 256*(q^(3*n+r)*(q^(n*r/8))⁻¹) := by
      rw [mul_assoc 256, ← pow_add]
      have heq : n+r+2*n=3*n+r := by omega
      rw [heq]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcancel (by norm_num)

end Mathproof.Problem18IrreducibleUnionNumerics20260930
end

-- Module 604/1686: Mathproof.Meta.Problem18ReducibleUnionNumerics20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18ReducibleUnionNumerics20260930
open scoped BigOperators

theorem shifted_weighted_geometric (N : ℕ) :
    (∑j∈Finset.range N,((j : ℝ)+2)*(1/2 : ℝ)^(j+1))=
      3-2*(N+3)*(1/2 : ℝ)^(N+1) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ,ih]
    simp only [Nat.cast_add,Nat.cast_one,pow_succ]
    ring

theorem shifted_weighted_geometric_le (N : ℕ) :
    (∑j∈Finset.range N,((j : ℝ)+2)*(1/2 : ℝ)^(j+1))≤3 := by
  rw [shifted_weighted_geometric]
  have h : (0 : ℝ)≤2*(N+3)*(1/2 : ℝ)^(N+1) := by positivity
  linarith

theorem reducible_exponent (r k : ℕ) (hr : 256≤ r) (hk : 1≤k) :
    (r+127)/128+2*k≤k*r/32 := by
  have hbase : (r+127)/128+2≤ r/32 := by omega
  have hmul : k*(r/32)≤k*r/32 := by
    apply (Nat.le_div_iff_mul_le (by omega : 0<32)).mpr
    have h := Nat.div_mul_le_self r 32
    nlinarith
  have h := Nat.mul_le_mul_left k hbase
  have hc : (r+127)/128≤k*((r+127)/128) := by
    simpa only [one_mul] using Nat.mul_le_mul_right ((r+127)/128) hk
  nlinarith

theorem reducible_term_le (q : ℝ) (hq : 2≤q) (r k : ℕ)
    (hr : 256≤ r) (hk : 1≤k) :
    32*(k+1)*q^k*(q^(k*r/32))⁻¹≤
      32*(q^((r+127)/128))⁻¹*((k+1)*(1/2 : ℝ)^k) := by
  have hq0 : 0<q := by linarith
  have hq1 : 1≤q := by linarith
  let c := (r+127)/128
  have hp : q^(c+2*k)≤q^(k*r/32) := pow_le_pow_right₀ hq1 (reducible_exponent r k hr hk)
  have hinv := one_div_le_one_div_of_le (pow_pos hq0 (c+2*k)) hp
  have h2 : (2 : ℝ)^k≤q^k := pow_le_pow_left₀ (by norm_num) hq k
  have h2inv : (q^k)⁻¹≤(1/2 : ℝ)^k := by
    simpa only [one_div,inv_pow] using one_div_le_one_div_of_le (by positivity : (0 : ℝ)<2^k) h2
  calc
    _ ≤ 32*(k+1)*q^k*(q^(c+2*k))⁻¹ := by
      exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using hinv) (by positivity)
    _ = 32*(q^c)⁻¹*(k+1)*(q^k)⁻¹ := by
      rw [pow_add,pow_mul]
      field_simp
      <;> ring
    _ ≤ 32*(q^c)⁻¹*(k+1)*(1/2 : ℝ)^k :=
      mul_le_mul_of_nonneg_left h2inv (by positivity)
    _ = _ := by ring

/-- The two geometric witness families have a dimension-free summed anchor
bound; ceil(r/128) makes subsequent integer-power assembly exact. -/
theorem reducible_sum_le (q : ℝ) (hq : 2≤q) (r N : ℕ) (hr : 256≤ r) :
    (∑j∈Finset.range N,32*((j+1 : ℕ)+1 : ℝ)*q^(j+1)*(q^((j+1)*r/32))⁻¹)≤
      96*(q^((r+127)/128))⁻¹ := by
  have hq0 : 0<q := by linarith
  calc
    _ ≤ ∑j∈Finset.range N,32*(q^((r+127)/128))⁻¹*
        (((j+1 : ℕ)+1 : ℝ)*(1/2 : ℝ)^(j+1)) := by
      apply Finset.sum_le_sum
      intro j hj
      simpa only [Nat.cast_add,Nat.cast_one] using reducible_term_le q hq r (j+1) hr (by omega)
    _ = 32*(q^((r+127)/128))⁻¹*
        (∑j∈Finset.range N,((j : ℝ)+2)*(1/2 : ℝ)^(j+1)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      push_cast
      ring
    _ ≤ 32*(q^((r+127)/128))⁻¹*3 :=
      mul_le_mul_of_nonneg_left (shifted_weighted_geometric_le N) (by positivity)
    _ = _ := by ring

theorem twice_choose_two_add (k : ℕ) : 2*k.choose 2+k=k*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ,Nat.choose_one_right]
    nlinarith

theorem isotropic_exponent (n k : ℕ) (hk : 2*k≤n) :
    k*(n-k)-k.choose 2=(k.choose 2+k*(n-2*k))+k := by
  have hc := twice_choose_two_add k
  have h1 := Nat.sub_add_cancel (show k≤n by omega)
  have h2 := Nat.sub_add_cancel hk
  have hmul : k*(n-k)=k*(n-2*k)+k*k := by nlinarith
  omega

/-- The actual finite-family sum bound from a uniform codimension estimate. -/
theorem weighted_card_bound {S I : Type*} [Fintype S] [Nonempty S] [Fintype I]
    (P : I → S → Prop) (q : ℝ) (hq : 0<q) (d e : ℕ) (C : ℝ)
    (hc : (Fintype.card I : ℝ)≤C*q^(d+e))
    (hp : ∀i,(Nat.card {s : S // P i s} : ℝ)*q^d≤Fintype.card S) :
    (∑i : I,(Nat.card {s : S // P i s} : ℝ)/Fintype.card S)≤C*q^e := by
  have hs : (0 : ℝ)<Fintype.card S := by positivity
  have hd : 0<q^d := pow_pos hq d
  have hi (i : I) : (Nat.card {s : S // P i s} : ℝ)/Fintype.card S≤(q^d)⁻¹ := by
    apply (div_le_iff₀ hs).mpr
    have h := (le_div_iff₀ hd).mpr (hp i)
    simpa only [div_eq_mul_inv,mul_comm] using h
  calc
    _ ≤ ∑i : I,(q^d)⁻¹ := Finset.sum_le_sum (fun i _ => hi i)
    _ = Fintype.card I*(q^d)⁻¹ := by simp
    _ ≤ C*q^(d+e)*(q^d)⁻¹ := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = C*q^e := by rw [pow_add]; field_simp

end Mathproof.Problem18ReducibleUnionNumerics20260930
end

-- Module 605/1686: Mathproof.Meta.Problem18WeightedGeometricPreservation20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18WeightedGeometricPreservation20260930
open scoped BigOperators
open Module
open Mathproof.Problem18SelfAdjointCoordinateRestriction20260930
open Mathproof.Problem18SesquiOperatorForm20260930
open Mathproof.Problem18GeometricPreservationCount20260930
open Mathproof.Problem18IsotropicSubspaceCount20260930
open Mathproof.Problem18ReducibleUnionNumerics20260930
open Mathproof.Problem18AnchorInvariant20260930
variable {K : Type*} [Field K] [Fintype K] {n : ℕ}
variable (τ : K ≃+* K) (B : Form (V := Fin n → K) τ)

abbrev NondegenerateSubspace (k : ℕ) :=
  {W : Submodule K (Fin n → K) // finrank K W=k ∧ W ⊓ W.orthogonalBilin B=⊥}

abbrev GeometricSubspace (k : ℕ) := NondegenerateSubspace τ B k ⊕ IsotropicSubspace τ B k

def underlying {k : ℕ} : GeometricSubspace τ B k → Submodule K (Fin n → K)
  | Sum.inl W => W.val
  | Sum.inr W => W.val

theorem underlying_finrank {k : ℕ} (W : GeometricSubspace τ B k) :
    finrank K (underlying τ B W)=k := by cases W with
  | inl W => exact W.property.1
  | inr W => exact W.property.1

local instance : Finite (Module.End K (Fin n → K)) :=
  Finite.of_injective (fun T : Module.End K (Fin n → K) => (T : _ → _)) DFunLike.coe_injective
local instance : Nonempty (selfAdjointSpace τ B) := ⟨0⟩
noncomputable local instance : Fintype (selfAdjointSpace τ B) := Fintype.ofFinite _
noncomputable local instance (k : ℕ) : Fintype (NondegenerateSubspace τ B k) := Fintype.ofFinite _
noncomputable local instance (k : ℕ) : Fintype (IsotropicSubspace τ B k) := Fintype.ofFinite _

theorem nondegenerate_weighted_bound (eps : K) (hτ : Function.Involutive τ)
    (heps : eps*τ eps=1) (hB : B.Nondegenerate) (hsym : ∀x y,B y x=eps*τ (B x y))
    (k : ℕ) (hk : k≤n) :
    (∑W : NondegenerateSubspace τ B k,
      (Nat.card {T : selfAdjointSpace τ B // Preserves W.val T.val} : ℝ)/
        Fintype.card (selfAdjointSpace τ B))≤4 := by
  classical
  have hcard := Nat.card_le_card_of_injective
    (fun W : NondegenerateSubspace τ B k =>
      (⟨W.val,W.property.1⟩ : {W : Submodule K (Fin n → K) // finrank K W=k}))
    (by intro x y h; exact Subtype.ext (congrArg (fun z : {W : Submodule K (Fin n → K) // finrank K W=k} => z.val) h))
  have hc : (Fintype.card (NondegenerateSubspace τ B k) : ℝ)≤
      4*(Fintype.card K : ℝ)^(k*(n-k)+0) := by
    have hh : (Nat.card (NondegenerateSubspace τ B k) : ℝ)≤
        Nat.card {W : Submodule K (Fin n → K) // finrank K W=k} := by exact_mod_cast hcard
    simpa only [Nat.card_eq_fintype_card,add_zero] using
      hh.trans (Mathproof.Problem18Grassmann20260929.subspace_card_bound n k hk)
  have hp (W : NondegenerateSubspace τ B k) :
      (Nat.card {T : selfAdjointSpace τ B // Preserves W.val T.val} : ℝ)*
        (Fintype.card K : ℝ)^(k*(n-k))≤Fintype.card (selfAdjointSpace τ B) := by
    have hh := nondegenerate_preservation_card_mul_le τ eps hτ heps B hB hsym W.val W.property.2
    rw [W.property.1,Nat.card_eq_fintype_card (α := selfAdjointSpace τ B)] at hh
    exact_mod_cast hh
  simpa only [pow_zero,mul_one] using weighted_card_bound
    (fun W : NondegenerateSubspace τ B k => fun T : selfAdjointSpace τ B => Preserves W.val T.val)
    (Fintype.card K : ℝ) (by positivity) (k*(n-k)) 0 4 hc hp

theorem isotropic_weighted_bound (eps : K) (hτ : Function.Involutive τ)
    (heps : eps*τ eps=1) (hB : B.Nondegenerate) (hsym : ∀x y,B y x=eps*τ (B x y))
    (k : ℕ) (hk : 2*k≤n) :
    (∑W : IsotropicSubspace τ B k,
      (Nat.card {T : selfAdjointSpace τ B // Preserves W.val T.val} : ℝ)/
        Fintype.card (selfAdjointSpace τ B))≤4*(Fintype.card K : ℝ)^k := by
  classical
  have hc : (Fintype.card (IsotropicSubspace τ B k) : ℝ)≤
      4*(Fintype.card K : ℝ)^((k.choose 2+k*(n-2*k))+k) := by
    simpa only [Nat.card_eq_fintype_card,isotropic_exponent n k hk] using
      Mathproof.Problem18IsotropicCountBound20260930.isotropic_card_bound τ B hB k hk
  have hp (W : IsotropicSubspace τ B k) :
      (Nat.card {T : selfAdjointSpace τ B // Preserves W.val T.val} : ℝ)*
        (Fintype.card K : ℝ)^(k.choose 2+k*(n-2*k))≤Fintype.card (selfAdjointSpace τ B) := by
    have hW : W.val≤W.val.orthogonalBilin B := fun x hx y hy => W.property.2 y hy x hx
    have hh := isotropic_preservation_card_mul_le τ eps hτ heps B hB hsym W.val hW
    rw [W.property.1,Nat.card_eq_fintype_card (α := selfAdjointSpace τ B)] at hh
    exact_mod_cast hh
  exact weighted_card_bound
    (fun W : IsotropicSubspace τ B k => fun T : selfAdjointSpace τ B => Preserves W.val T.val)
    (Fintype.card K : ℝ) (by positivity) (k.choose 2+k*(n-2*k)) k 4 hc hp

theorem geometric_weighted_bound (eps : K) (hτ : Function.Involutive τ)
    (heps : eps*τ eps=1) (hB : B.Nondegenerate) (hsym : ∀x y,B y x=eps*τ (B x y))
    (k : ℕ) (hk : 2*k≤n) :
    (∑W : GeometricSubspace τ B k,
      (Nat.card {T : selfAdjointSpace τ B // Preserves (underlying τ B W) T.val} : ℝ)/
        Fintype.card (selfAdjointSpace τ B))≤8*(Fintype.card K : ℝ)^k := by
  rw [Fintype.sum_sum_type]
  have h1 := nondegenerate_weighted_bound τ B eps hτ heps hB hsym k (by omega)
  have h2 := isotropic_weighted_bound τ B eps hτ heps hB hsym k hk
  have hq : (1 : ℝ)≤(Fintype.card K : ℝ)^k := one_le_pow₀ (by exact_mod_cast Fintype.card_pos)
  change _+_≤_
  dsimp only [underlying]
  linarith

end Mathproof.Problem18WeightedGeometricPreservation20260930
end

-- Module 606/1686: Mathproof.Meta.Problem18AnchorShift20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Shift concentration for an actual invariant-subspace event
-/

namespace Mathproof.Problem18AnchorShift20260930

open scoped BigOperators
open Mathproof.Problem18AnchorBilinear20260930
open Mathproof.Problem18AnchorFourier20260930
open Problem18MatrixAlgebraClassification20260929

variable {K V : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [Fintype V]

set_option maxHeartbeats 400000

end Mathproof.Problem18AnchorShift20260930
end

-- Module 607/1686: Mathproof.Meta.Problem18AnchorShiftCard20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18AnchorShiftCard20260930
open scoped BigOperators
open Mathproof.Problem18AnchorFourier20260930
open Mathproof.Problem18FourierCore20260930

/-- Finite cardinality version of the actual hyperbolic quotient shift theorem. -/
theorem hyperbolic_shift_fiber_card_le
    {X G Q : Type*} [AddCommGroup X] [Fintype X]
    [AddCommGroup G] [AddCommGroup Q] [Fintype Q]
    (h : X → X →+ G) (m : ℕ) (π : G →+ Q) (z : G) :
    Nat.card {u : Fin m → X×X // π (∑ j, h (u j).1 (u j).2)=π z} ≤
      Nat.card {u : Fin m → X×X // π (∑ j, h (u j).1 (u j).2)=0} := by
  classical
  have hb := hyperbolic_uniform_coset_shift_le h m π z
  simp only [uniformImageWeight, norm_div, Complex.norm_natCast] at hb
  have hc := (div_le_div_iff_of_pos_right (by positivity :
    (0 : ℝ)<Fintype.card (Fin m → X×X))).mp hb
  simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype] using
    (show (Finset.univ.filter (fun u : Fin m → X×X =>
      π (∑ j, h (u j).1 (u j).2)=π z)).card ≤
      (Finset.univ.filter (fun u : Fin m → X×X =>
      π (∑ j, h (u j).1 (u j).2)=0)).card from by exact_mod_cast hc)

/-- Every affine shift can only reduce the probability of a linear anchor event. -/
theorem hyperbolic_shift_submodule_card_le
    {K X M : Type*} [Field K] [AddCommGroup X] [Fintype X]
    [AddCommGroup M] [Module K M] [Fintype M]
    (h : X → X →+ M) (m : ℕ) (L : Submodule K M) (shift : M) :
    Nat.card {u : Fin m → X×X // shift+(∑ j, h (u j).1 (u j).2) ∈ L} ≤
      Nat.card {u : Fin m → X×X // (∑ j, h (u j).1 (u j).2) ∈ L} := by
  classical
  letI : Finite (M ⧸ L) := Finite.of_surjective L.mkQ
    (LinearMap.range_eq_top.mp L.range_mkQ)
  letI : Fintype (M ⧸ L) := Fintype.ofFinite _
  have hb := hyperbolic_shift_fiber_card_le h m L.mkQ.toAddMonoidHom (-shift)
  have hshift (v : M) : L.mkQ v=L.mkQ (-shift) ↔ shift+v∈L := by
    change (Submodule.Quotient.mk v : M ⧸ L)=Submodule.Quotient.mk (-shift) ↔ _
    rw [Submodule.Quotient.eq]
    simp [sub_neg_eq_add,add_comm]
  change Nat.card {u : Fin m → X×X // L.mkQ (∑ j, h (u j).1 (u j).2)=L.mkQ (-shift)} ≤
    Nat.card {u : Fin m → X×X // L.mkQ (∑ j, h (u j).1 (u j).2)=0} at hb
  simp only [hshift] at hb
  simpa only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using hb

end Mathproof.Problem18AnchorShiftCard20260930
end

-- Module 608/1686: Mathproof.Meta.Problem18AnchorFixedEvent20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! # Fixed-subspace preservation event versus the rectangular cross event -/
namespace Mathproof.Problem18AnchorFixedEvent20260930

open scoped BigOperators Matrix
open Matrix
open Mathproof.Problem18AnchorInvariant20260930
open Mathproof.Problem18AnchorCrossEvent20260930
open Mathproof.Problem18AnchorEventMap20260930

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Fintype K] [Fintype V] [DecidableEq K]

/-- For any injective adapted coordinate family, the actual fixed-subspace
preservation event is bounded by the exact rectangular cross-zero event.
The division-free form can be cast to any ordered probability field later. -/
theorem preservingSample_card_mul_le_crossZero
    (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (eps : K) (heps : eps ^ 2 = 1)
    (W : Submodule K V) {k z m : ℕ}
    (E : (Fin (k + z) → K) →ₗ[K] V)
    (hE : Function.Injective E)
    (hw : ∀ i, leftTestVector E i ∈ W)
    (hv : ∀ l, RightOrthogonalTo B W (rightTestVector E l)) :
    Nat.card {u : Fin m → V × V //
        Preserves W (∑ j,
          Mathproof.Problem18AnchorBilinear20260930.anchorPair
            B eps (u j).1 (u j).2)} *
      Nat.card
        (Matrix (Fin k) (Fin (m + m)) K ×
          Matrix (Fin z) (Fin (m + m)) K) ≤
      Nat.card (CrossZeroPairs (K := K) k (m + m) z) *
        Nat.card (Fin m → V × V) := by
  let g :
      {u : Fin m → V × V //
        Preserves W (∑ j,
          Mathproof.Problem18AnchorBilinear20260930.anchorPair
            B eps (u j).1 (u j).2)} →
      {u : Fin m → V × V //
        ∀ i, (anchorMatrixMap B eps E u).1.mulVec
          ((anchorMatrixMap B eps E u).2 i) = 0} :=
    fun u => ⟨u.1,
      (invariantSampleToCrossZero B eps
        (leftTestVector E) (rightTestVector E) hw hv u.1 u.2).property⟩
  have hg : Function.Injective g := by
    intro a b hab
    exact Subtype.ext (congrArg (fun x => x.1) hab)
  have hle :
      Nat.card {u : Fin m → V × V //
        Preserves W (∑ j,
          Mathproof.Problem18AnchorBilinear20260930.anchorPair
            B eps (u j).1 (u j).2)} ≤
      Nat.card {u : Fin m → V × V //
        ∀ i, (anchorMatrixMap B eps E u).1.mulVec
          ((anchorMatrixMap B eps E u).2 i) = 0} :=
    Nat.card_le_card_of_injective g hg
  calc
    _ ≤ Nat.card {u : Fin m → V × V //
          ∀ i, (anchorMatrixMap B eps E u).1.mulVec
            ((anchorMatrixMap B eps E u).2 i) = 0} *
        Nat.card
          (Matrix (Fin k) (Fin (m + m)) K ×
            Matrix (Fin z) (Fin (m + m)) K) :=
      Nat.mul_le_mul_right _ hle
    _ = _ := anchorMatrixMap_crossZero_card_mul B hB eps heps E hE

end Mathproof.Problem18AnchorFixedEvent20260930
end

