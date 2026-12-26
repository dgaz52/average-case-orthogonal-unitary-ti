/-
Copyright (c) 2026 David Ganz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported to the module system in 2026. For third-party work see NOTICE.
-/
module
public import TI.M0123
public import TI.M0163

@[expose] public section
set_option linter.all false

-- Module 164/1686: Mathproof.Meta.Problem18MonicDivisibilityBoundary20260930
-- End of third-party portion.
section
/-! Exact finite-field polynomial counting for the matrix boundary.
Euclidean-division coordinates were located in the federated library's
Erdos157/PolynomialDivision and MonicProgressions; this adaptation is checked in
this canonical environment. -/
namespace Mathproof.Problem18MonicDivisibilityBoundary20260930
open Polynomial
open scoped BigOperators
variable {K : Type*} [Field K]

abbrev MonicDegree (n : ℕ) := {p : K[X] // p.Monic ∧ p.natDegree=n}

noncomputable def monicQuotient {n : ℕ} (g : K[X]) (hg : g.Monic)
    (hgn : g.natDegree ≤ n) (f : MonicDegree (K := K) n) :
    MonicDegree (K := K) (n-g.natDegree) := by
  have hd : g.degree ≤ f.1.degree := by
    rw [degree_eq_natDegree hg.ne_zero, degree_eq_natDegree f.2.1.ne_zero, f.2.2]
    exact WithBot.coe_le_coe.mpr hgn
  refine ⟨f.1 /ₘ g,?_,?_⟩
  · rw [Monic.def,leadingCoeff_divByMonic_of_monic hg hd]
    exact f.2.1.leadingCoeff
  · rw [natDegree_divByMonic _ hg, f.2.2]

noncomputable def monicDivisibleEquiv {n : ℕ} (g : K[X]) (hg : g.Monic)
    (hgn : g.natDegree ≤ n) :
    {f : MonicDegree (K := K) n // g ∣ f.1} ≃ MonicDegree (K := K) (n-g.natDegree) where
  toFun f := monicQuotient g hg hgn f.1
  invFun h := ⟨⟨g*h.1,hg.mul h.2.1,by
    rw [hg.natDegree_mul h.2.1,h.2.2]; omega⟩,dvd_mul_right _ _⟩
  left_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    change g*(f.1.1 /ₘ g)=f.1.1
    have he := modByMonic_add_div f.1.1 g
    rw [(modByMonic_eq_zero_iff_dvd hg).mpr f.2,zero_add] at he
    exact he
  right_inv h := by
    apply Subtype.ext
    exact mul_divByMonic_cancel_left h.1 hg

/-- Exact count, with a concrete inverse given by monic division. -/
theorem card_monic_divisible [Finite K] {n : ℕ} (g : K[X]) (hg : g.Monic)
    (hgn : g.natDegree ≤ n) :
    Nat.card {f : MonicDegree (K := K) n // g ∣ f.1} = Nat.card K ^ (n-g.natDegree) := by
  rw [Nat.card_congr (monicDivisibleEquiv g hg hgn)]
  exact FiniteFieldOrthogonalUnitaryTI.card_monic_polynomials _

/-- The repeated-factor event has its exact finite-space cardinality. -/
theorem card_monic_square_divisible [Finite K] {n : ℕ} (g : K[X]) (hg : g.Monic)
    (hgn : 2*g.natDegree ≤ n) :
    Nat.card {f : MonicDegree (K := K) n // g^2 ∣ f.1} =
      Nat.card K ^ (n-2*g.natDegree) := by
  have hd : (g^2).natDegree=2*g.natDegree := by rw [natDegree_pow]
  simpa only [hd] using card_monic_divisible (g^2) (hg.pow 2) (hd ▸ hgn)

/-- A divisor with excessive degree occurs zero times. -/
theorem card_monic_divisible_of_degree_gt [Finite K] {n : ℕ} (g : K[X])
    (hgn : n < g.natDegree) :
    Nat.card {f : MonicDegree (K := K) n // g ∣ f.1}=0 := by
  apply Nat.card_eq_zero.mpr
  left
  exact ⟨fun f => by
    have hd := natDegree_le_of_dvd f.2 f.1.2.1.ne_zero
    rw [f.1.2.2] at hd
    omega⟩

abbrev IrreducibleDegree (d : ℕ) := {f : MonicDegree (K := K) d // Irreducible f.1}

noncomputable instance monicFinite [Finite K] (n : ℕ) : Finite (MonicDegree (K := K) n) :=
  Finite.of_equiv (Fin n → K) (FiniteFieldOrthogonalUnitaryTI.monicCoefficients n).symm

/-- Different monic irreducibles are coprime; normalization prevents associates from colliding. -/
theorem monic_irreducibles_coprime {d : ℕ}
    (f g : IrreducibleDegree (K := K) d) (hfg : f ≠ g) : IsCoprime f.1.1 g.1.1 := by
  rcases f.2.isCoprime_or_dvd g.1.1 with h | h
  · exact h
  · exfalso
    apply hfg
    apply Subtype.ext
    apply Subtype.ext
    exact eq_of_monic_of_associated f.1.2.1 g.1.2.1
      ((irreducible_iff_prime.mp f.2).associated_of_dvd (irreducible_iff_prime.mp g.2) h)

/-- The universal irreducible-count bound used in the elementary squarefree sieve. -/
theorem irreducible_card_mul_degree_le [Finite K] (d : ℕ) (hd : 0 < d) :
    Nat.card (IrreducibleDegree (K := K) d) * d ≤ Nat.card K ^ d := by
  classical
  letI : Fintype (IrreducibleDegree (K := K) d) := Fintype.ofFinite _
  let f : IrreducibleDegree (K := K) d → K[X] := fun p => p.1.1
  have hp : (∏ p, f p) ∣ (X : K[X]) ^ (Nat.card K)^d - X := by
    apply Fintype.prod_dvd_of_coprime
    · intro p q hpq
      exact monic_irreducibles_coprime p q hpq
    · intro p
      apply p.2.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp
      change p.1.1.natDegree ∣ d
      rw [p.1.2.2]
  have hm : (∏ p, f p).Monic := monic_prod_of_monic _ _ (fun p _ => p.1.2.1)
  have hpdeg : (∏ p, f p).natDegree = Nat.card (IrreducibleDegree (K := K) d)*d := by
    rw [natDegree_prod _ _ (fun p _ => p.1.2.1.ne_zero)]
    simp only [f, Subtype.forall]
    simp only [show ∀ p : IrreducibleDegree (K := K) d, p.1.1.natDegree=d from fun p => p.1.2.2,
      Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, smul_eq_mul]
  have hq : 1 < Nat.card K := Finite.one_lt_card
  have hpow : 1 < Nat.card K ^ d := one_lt_pow₀ hq (Nat.ne_of_gt hd)
  have hx : ((X : K[X]) ^ (Nat.card K)^d - X).natDegree = (Nat.card K)^d := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa only [natDegree_X, natDegree_X_pow] using hpow), natDegree_X_pow]
  have hnz : (X : K[X]) ^ (Nat.card K)^d - X ≠ 0 := by
    intro he
    have := congrArg Polynomial.natDegree he
    rw [hx,natDegree_zero] at this
    omega
  have hb := natDegree_le_of_dvd hp hnz
  simpa only [hpdeg,hx] using hb
end Mathproof.Problem18MonicDivisibilityBoundary20260930
end

-- Module 165/1686: Mathproof.Meta.Problem18SquarefreeSieveBoundary20260930
section
namespace Mathproof.Problem18SquarefreeSieveBoundary20260930
open Polynomial
open scoped BigOperators
open Mathproof.Problem18MonicDivisibilityBoundary20260930
variable {K : Type*} [Field K]

abbrev NonzeroIrreducibleDegree (d : ℕ) :=
  {g : IrreducibleDegree (K := K) d // g.1.1 ≠ X}

noncomputable instance monicFintype [Finite K] (n : ℕ) : Fintype (MonicDegree (K := K) n) :=
  Fintype.ofFinite _

noncomputable instance irreducibleFintype [Finite K] (d : ℕ) :
    Fintype (IrreducibleDegree (K := K) d) := Fintype.ofFinite _

noncomputable instance nonzeroIrreducibleFintype [Finite K] (d : ℕ) :
    Fintype (NonzeroIrreducibleDegree (K := K) d) := Fintype.ofFinite _

def Good {n : ℕ} (f : MonicDegree (K := K) n) : Prop := Squarefree f.1 ∧ ¬ X ∣ f.1

noncomputable def repeatCount [Finite K] (n d : ℕ) : ℕ := if 2*d ≤ n then Nat.card K^(n-2*d) else 0

theorem card_repeat [Finite K] {n d : ℕ} (g : NonzeroIrreducibleDegree (K := K) d) :
    Nat.card {f : MonicDegree (K := K) n // g.1.1.1^2 ∣ f.1}=repeatCount (K := K) n d := by
  unfold repeatCount
  split_ifs with h
  · simpa only [g.1.1.2.2] using card_monic_square_divisible g.1.1.1 g.1.1.2.1
      (by simpa only [g.1.1.2.2] using h)
  · apply card_monic_divisible_of_degree_gt
    rw [natDegree_pow,g.1.1.2.2]
    omega

theorem nonzero_irreducible_card_zero [Finite K] :
    Nat.card (NonzeroIrreducibleDegree (K := K) 0)=0 := by
  apply Nat.card_eq_zero.mpr
  left
  refine ⟨fun g => ?_⟩
  have h := g.1.2.natDegree_pos
  rw [g.1.1.2.2] at h
  omega

noncomputable def linearIrreducibleEquiv :
    IrreducibleDegree (K := K) 1 ≃ MonicDegree (K := K) 1 where
  toFun := Subtype.val
  invFun f := ⟨f,irreducible_of_degree_eq_one (by
    rw [degree_eq_natDegree f.2.1.ne_zero,f.2.2]; rfl)⟩
  left_inv f := by apply Subtype.ext; rfl
  right_inv f := rfl

theorem irreducible_card_one [Finite K] :
    Nat.card (IrreducibleDegree (K := K) 1)=Nat.card K := by
  rw [Nat.card_congr (linearIrreducibleEquiv (K := K)),
    FiniteFieldOrthogonalUnitaryTI.card_monic_polynomials,pow_one]

/-- The factor X is omitted because its square is already excluded by nonzero constant term. -/
theorem nonzero_irreducible_card_one [Finite K] :
    Nat.card (NonzeroIrreducibleDegree (K := K) 1)=Nat.card K-1 := by
  classical
  let x : IrreducibleDegree (K := K) 1 := ⟨⟨X,monic_X,natDegree_X⟩,irreducible_X⟩
  have he (g : IrreducibleDegree (K := K) 1) : g.1.1 ≠ X ↔ g ≠ x := by
    constructor
    · intro h hg
      apply h
      exact congrArg (fun t : IrreducibleDegree (K := K) 1 => t.1.1) hg
    · intro h hg
      apply h
      exact Subtype.ext (Subtype.ext hg)
  rw [Nat.card_congr (Equiv.subtypeEquivRight he),Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl,Fintype.card_subtype_eq,← Nat.card_eq_fintype_card,
    irreducible_card_one]

theorem nonzero_irreducible_card_mul_degree_le [Finite K] (d : ℕ) (hd : 0 < d) :
    Nat.card (NonzeroIrreducibleDegree (K := K) d)*d ≤ Nat.card K^d :=
  (Nat.mul_le_mul_right d (Nat.card_le_card_of_injective
    (Subtype.val : NonzeroIrreducibleDegree (K := K) d → IrreducibleDegree (K := K) d)
    Subtype.val_injective)).trans (irreducible_card_mul_degree_le d hd)

/-- An actual bad polynomial has a normalized repeated irreducible factor distinct from X. -/
theorem bad_covered {n : ℕ} (f : MonicDegree (K := K) n) (hf : ¬Good f) :
    X ∣ f.1 ∨ ∃ (d : Fin (n+1)) (g : NonzeroIrreducibleDegree (K := K) d), g.1.1.1^2 ∣ f.1 := by
  classical
  by_cases hx : X ∣ f.1
  · exact Or.inl hx
  right
  have hsf : ¬Squarefree f.1 := fun h => hf ⟨h,hx⟩
  rw [squarefree_iff_irreducible_sq_not_dvd_of_ne_zero f.2.1.ne_zero] at hsf
  push_neg at hsf
  obtain ⟨h,hhi,hdiv⟩ := hsf
  let g := normalize h
  have hgm : g.Monic := monic_normalize hhi.ne_zero
  have hgi : Irreducible g := (associated_normalize h).irreducible hhi
  have hgsq : g^2 ∣ f.1 := by
    rw [pow_two]
    exact ((normalize_associated h).mul_mul (normalize_associated h)).dvd.trans hdiv
  have hgf : g ∣ f.1 := (dvd_pow_self g (by decide : 2 ≠ 0)).trans hgsq
  have hgn : g.natDegree ≤ n := by
    have hd := natDegree_le_of_dvd hgf f.2.1.ne_zero
    simpa only [f.2.2] using hd
  have hgx : g ≠ X := by intro he; apply hx; simpa only [he] using hgf
  exact ⟨⟨g.natDegree,by omega⟩,⟨⟨⟨g,hgm,rfl⟩,hgi⟩,hgx⟩,hgsq⟩

/-- Elementary finite union bound, applied below only to the actual polynomial events. -/
theorem card_le_good_add_sum_bad {A I : Type*} [Fintype A] [Fintype I]
    (P : A → Prop) (Q : I → A → Prop)
    (hcover : ∀ x, ¬P x → ∃ i, Q i x) :
    Nat.card A ≤ Nat.card {x : A // P x} + ∑ i : I, Nat.card {x : A // Q i x} := by
  classical
  have hsub : (Finset.univ.filter fun x : A => ¬P x) ⊆
      Finset.univ.biUnion (fun i : I => Finset.univ.filter (Q i)) := by
    intro x hx
    obtain ⟨i,hi⟩ := hcover x (Finset.mem_filter.mp hx).2
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  have hb := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le)
  have hb' : Nat.card {x : A // ¬P x} ≤ ∑ i : I, Nat.card {x : A // Q i x} := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype] using hb
  have ht : Nat.card {x : A // ¬P x} = Nat.card A-Nat.card {x : A // P x} := by
    simp only [Nat.card_eq_fintype_card,Fintype.card_subtype_compl]
  have hp : Nat.card {x : A // P x} ≤ Nat.card A :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  omega

/-- A completely explicit lower sieve for squarefree monic polynomials with nonzero constant. -/
theorem squarefree_nonzero_card_sieve [Finite K] (n : ℕ) (hn : 0 < n) :
    Nat.card K^n ≤ Nat.card {f : MonicDegree (K := K) n // Good f} +
      Nat.card K^(n-1) + ∑ d : Fin (n+1),
        Nat.card (NonzeroIrreducibleDegree (K := K) d)*repeatCount (K := K) n d := by
  classical
  let I := Option (Σ d : Fin (n+1), NonzeroIrreducibleDegree (K := K) d)
  let Q : I → MonicDegree (K := K) n → Prop := fun i f =>
    match i with
    | none => X ∣ f.1
    | some v => v.2.1.1.1^2 ∣ f.1
  have hcov : ∀ f, ¬Good f → ∃ i : I, Q i f := by
    intro f hf
    rcases bad_covered f hf with h | ⟨d,g,hg⟩
    · exact ⟨none,h⟩
    · exact ⟨some ⟨d,g⟩,hg⟩
  have hb := card_le_good_add_sum_bad Good Q hcov
  have hx : Nat.card {f : MonicDegree (K := K) n // X ∣ f.1}=Nat.card K^(n-1) := by
    simpa only [natDegree_X] using card_monic_divisible (X : K[X]) monic_X (by rw [natDegree_X]; omega)
  have hsum : (∑ i : I, Nat.card {f : MonicDegree (K := K) n // Q i f}) =
      Nat.card K^(n-1) + ∑ d : Fin (n+1),
        Nat.card (NonzeroIrreducibleDegree (K := K) d)*repeatCount (K := K) n d := by
    rw [Fintype.sum_option,Fintype.sum_sigma]
    simp only [Q,hx]
    simp_rw [card_repeat]
    simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card]
  rw [hsum] at hb
  simpa only [FiniteFieldOrthogonalUnitaryTI.card_monic_polynomials,← add_assoc] using hb
end Mathproof.Problem18SquarefreeSieveBoundary20260930
end

-- Module 166/1686: Mathproof.Meta.Problem18SquarefreeDensityBoundary20260930
section
namespace Mathproof.Problem18SquarefreeDensityBoundary20260930
open Polynomial
open scoped BigOperators
open Mathproof.Problem18MonicDivisibilityBoundary20260930
open Mathproof.Problem18SquarefreeSieveBoundary20260930
variable {K : Type*} [Field K] [Finite K]

noncomputable def contribution (n d : ℕ) : ℝ :=
  (Nat.card (NonzeroIrreducibleDegree (K := K) d) * repeatCount (K := K) n d : ℕ) /
    (Nat.card K : ℝ)^n

theorem field_card_real_two : (2 : ℝ) ≤ Nat.card K := by
  exact_mod_cast (show 2 ≤ Nat.card K from Finite.one_lt_card)

theorem contribution_le_quotient (n d : ℕ) :
    contribution (K := K) n d ≤
      (Nat.card (NonzeroIrreducibleDegree (K := K) d) : ℝ) /
        ((Nat.card K : ℝ)^d * (Nat.card K : ℝ)^d) := by
  have hq : (0 : ℝ) < Nat.card K := lt_of_lt_of_le (by norm_num) (field_card_real_two (K := K))
  unfold contribution repeatCount
  split_ifs with hd
  · push_cast
    have hp : (Nat.card K : ℝ)^(n-2*d)*
        ((Nat.card K : ℝ)^d*(Nat.card K : ℝ)^d)=(Nat.card K : ℝ)^n := by
      rw [← pow_add,← pow_add]
      congr 1
      omega
    rw [← hp]
    apply le_of_eq
    field_simp [(ne_of_gt hq)]
  · simp only [mul_zero,Nat.cast_zero,zero_div]
    positivity

theorem contribution_le_irreducible (n d : ℕ) (hd : 0 < d) :
    contribution (K := K) n d ≤ ((Nat.card K : ℝ)⁻¹)^d / d := by
  have hq : (0 : ℝ) < Nat.card K := lt_of_lt_of_le (by norm_num) (field_card_real_two (K := K))
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hc : (Nat.card (NonzeroIrreducibleDegree (K := K) d) : ℝ)*d ≤
      (Nat.card K : ℝ)^d := by
    exact_mod_cast nonzero_irreducible_card_mul_degree_le (K := K) d hd
  refine (contribution_le_quotient n d).trans ?_
  rw [inv_pow,inv_eq_one_div,div_div]
  apply (div_le_div_iff₀ (mul_pos (pow_pos hq _) (pow_pos hq _))
    (mul_pos (pow_pos hq _) hdR)).mpr
  have hh := mul_le_mul_of_nonneg_left hc (le_of_lt (pow_pos hq d))
  nlinarith

theorem contribution_zero (n : ℕ) : contribution (K := K) n 0=0 := by
  unfold contribution
  rw [nonzero_irreducible_card_zero,zero_mul,Nat.cast_zero,zero_div]

theorem contribution_one_le (n : ℕ) : contribution (K := K) n 1 ≤ 1/4 := by
  have hq2 := field_card_real_two (K := K)
  have hq : (0 : ℝ) < Nat.card K := by linarith
  refine (contribution_le_quotient n 1).trans ?_
  rw [nonzero_irreducible_card_one,Nat.cast_sub (by have := Finite.one_lt_card (α := K); omega),
    Nat.cast_one,pow_one]
  apply (div_le_iff₀ (mul_pos hq hq)).mpr
  nlinarith [sq_nonneg ((Nat.card K : ℝ)-2)]

theorem contribution_two_le (n : ℕ) : contribution (K := K) n 2 ≤ 1/8 := by
  have hq2 := field_card_real_two (K := K)
  have hqi : (Nat.card K : ℝ)⁻¹ ≤ 1/2 := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ (by linarith : (0 : ℝ) < Nat.card K)).mpr
    linarith
  have hn : (0 : ℝ) ≤ (Nat.card K : ℝ)⁻¹ := by positivity
  have hp := pow_le_pow_left₀ hn hqi 2
  have hh := contribution_le_irreducible (K := K) n 2 (by decide)
  norm_num at hp hh ⊢
  nlinarith

theorem contribution_tail_le (n d : ℕ) (hd : 3 ≤ d) :
    contribution (K := K) n d ≤ (1/2 : ℝ)^d / 3 := by
  have hq2 := field_card_real_two (K := K)
  have hqi : (Nat.card K : ℝ)⁻¹ ≤ 1/2 := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ (by linarith : (0 : ℝ) < Nat.card K)).mpr
    linarith
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  refine (contribution_le_irreducible n d (by omega)).trans ?_
  calc
    ((Nat.card K : ℝ)⁻¹)^d / d ≤ ((Nat.card K : ℝ)⁻¹)^d / 3 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hdR
    _ ≤ (1/2 : ℝ)^d/3 := by gcongr

theorem geometric_tail_le (m : ℕ) :
    (∑ i ∈ Finset.range m, (1/2 : ℝ)^(3+i)/3) ≤ 1/12 := by
  have hg := geom_sum_mul_neg (1/2 : ℝ) m
  have hp := pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) m
  have hsum : (∑ i ∈ Finset.range m, (1/2 : ℝ)^(3+i)/3) =
      (1/24 : ℝ)*∑ i ∈ Finset.range m, (1/2 : ℝ)^i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [pow_add]
    ring
  rw [hsum]
  linarith

theorem total_contribution_le (n : ℕ) (hn : 2 ≤ n) :
    (∑ d : Fin (n+1), contribution (K := K) n d) ≤ 11/24 := by
  rw [Fin.sum_univ_eq_sum_range]
  rw [show n+1=3+(n-2) by omega,Finset.sum_range_add]
  have hprefix : (∑ d ∈ Finset.range 3, contribution (K := K) n d) ≤ 3/8 := by
    norm_num [Finset.sum_range_succ,contribution_zero]
    linarith [contribution_one_le (K := K) n,contribution_two_le (K := K) n]
  have htail : (∑ d ∈ Finset.range (n-2), contribution (K := K) n (3+d)) ≤ 1/12 := by
    apply le_trans _ (geometric_tail_le (n-2))
    apply Finset.sum_le_sum
    intro d hd
    exact contribution_tail_le n (3+d) (by omega)
  linarith

/-- Explicit constant density for the actual polynomial source set, uniformly in the finite field. -/
theorem squarefree_nonzero_density_ge (n : ℕ) (hn : 2 ≤ n) :
    (1/24 : ℝ) ≤ (Nat.card {f : MonicDegree (K := K) n // Good f} : ℝ) /
      (Nat.card K : ℝ)^n := by
  have hq2 := field_card_real_two (K := K)
  have hq : (0 : ℝ) < Nat.card K := by linarith
  have hqpow : (0 : ℝ) < (Nat.card K : ℝ)^n := pow_pos hq _
  have hs := squarefree_nonzero_card_sieve (K := K) n (by omega)
  have hsR : (Nat.card K : ℝ)^n ≤
      (Nat.card {f : MonicDegree (K := K) n // Good f} : ℝ) +
      (Nat.card K : ℝ)^(n-1) + ∑ d : Fin (n+1),
        (Nat.card (NonzeroIrreducibleDegree (K := K) d)*repeatCount (K := K) n d : ℕ) := by
    exact_mod_cast hs
  have hdiv := div_le_div_of_nonneg_right hsR (le_of_lt hqpow)
  rw [div_self (ne_of_gt hqpow),add_div,add_div,Nat.cast_sum,Finset.sum_div] at hdiv
  have hx : (Nat.card K : ℝ)^(n-1)/(Nat.card K : ℝ)^n ≤ 1/2 := by
    have he : (Nat.card K : ℝ)^(n-1)*(Nat.card K : ℝ)=(Nat.card K : ℝ)^n := by
      rw [← pow_succ]
      congr 1
      omega
    apply (div_le_iff₀ hqpow).mpr
    rw [← he]
    have hh := mul_le_mul_of_nonneg_left hq2 (le_of_lt (pow_pos hq (n-1)))
    nlinarith
  have ht := total_contribution_le (K := K) n hn
  unfold contribution at ht
  linarith

/-- The counting predicate is exactly squarefreeness and invertible constant coefficient. -/
theorem squarefree_nonzero_constant_density_ge (n : ℕ) (hn : 2 ≤ n) :
    (1/24 : ℝ) ≤
      (Nat.card {f : MonicDegree (K := K) n // Squarefree f.1 ∧ f.1.coeff 0 ≠ 0} : ℝ) /
        (Nat.card K : ℝ)^n := by
  simpa only [Good,Polynomial.X_dvd_iff] using squarefree_nonzero_density_ge (K := K) n hn
end Mathproof.Problem18SquarefreeDensityBoundary20260930
end

-- Module 167/1686: Mathproof.Meta.Problem18PolynomialWeightBoundary20260930
section
namespace Mathproof.Problem18PolynomialWeightBoundary20260930
open Polynomial
open scoped BigOperators
open Mathproof.Problem18MonicDivisibilityBoundary20260930
open Mathproof.Problem18SquarefreeSieveBoundary20260930
open Mathproof.Problem18SquarefreeDensityBoundary20260930
variable {K : Type*} [Field K] [Finite K]
attribute [local instance] Classical.propDecidable

noncomputable def weight {n : ℕ} (f : MonicDegree (K := K) n) : ℝ := by
  classical
  exact ∑ d : Fin (n+1), ∑ g : IrreducibleDegree (K := K) d,
    if g.1.1 ∣ f.1 then ((Nat.card K : ℝ)⁻¹)^d.val else 0

noncomputable def mass (d : ℕ) : ℝ :=
  (Nat.card (IrreducibleDegree (K := K) d) : ℝ) /
    ((Nat.card K : ℝ)^d * (Nat.card K : ℝ)^d)

theorem weight_nonneg {n : ℕ} (f : MonicDegree (K := K) n) : 0 ≤ weight f := by
  classical
  unfold weight
  positivity

theorem irreducible_card_zero : Nat.card (IrreducibleDegree (K := K) 0)=0 := by
  apply Nat.card_eq_zero.mpr
  left
  refine ⟨fun g => ?_⟩
  have h := g.2.natDegree_pos
  rw [g.1.2.2] at h
  omega

theorem divisor_weight_sum {n d : ℕ} (hd : d ≤ n)
    (g : IrreducibleDegree (K := K) d) :
    (∑ f : MonicDegree (K := K) n,
      if g.1.1 ∣ f.1 then ((Nat.card K : ℝ)⁻¹)^d else 0) /
      (Nat.card K : ℝ)^n = 1 / ((Nat.card K : ℝ)^d*(Nat.card K : ℝ)^d) := by
  classical
  have hq : (0 : ℝ) < Nat.card K := lt_of_lt_of_le (by norm_num) (field_card_real_two (K := K))
  have hc := card_monic_divisible (n := n) g.1.1 g.1.2.1 (by simpa only [g.1.2.2] using hd)
  rw [g.1.2.2] at hc
  have he : (∑ f : MonicDegree (K := K) n,
      if g.1.1 ∣ f.1 then ((Nat.card K : ℝ)⁻¹)^d else 0) =
      (Nat.card {f : MonicDegree (K := K) n // g.1.1 ∣ f.1} : ℝ)*((Nat.card K : ℝ)⁻¹)^d := by
    simp [Nat.card_eq_fintype_card,Fintype.card_subtype,← Finset.sum_filter]
  rw [he,hc,Nat.cast_pow]
  have hp : (Nat.card K : ℝ)^(n-d)*(Nat.card K : ℝ)^d=(Nat.card K : ℝ)^n := by
    rw [← pow_add,Nat.sub_add_cancel hd]
  rw [← hp,inv_pow]
  field_simp [ne_of_gt hq]

theorem weight_expectation_eq (n : ℕ) :
    (∑ f : MonicDegree (K := K) n, weight f)/(Nat.card K : ℝ)^n =
      ∑ d : Fin (n+1), mass (K := K) d := by
  classical
  unfold weight
  rw [Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.sum_comm,Finset.sum_div]
  simp_rw [divisor_weight_sum (by omega : d.val ≤ n)]
  simp [mass,Nat.card_eq_fintype_card,div_eq_mul_inv]

theorem mass_le (d : ℕ) (hd : 0 < d) :
    mass (K := K) d ≤ ((Nat.card K : ℝ)⁻¹)^d/d := by
  have hq : (0 : ℝ) < Nat.card K := lt_of_lt_of_le (by norm_num) (field_card_real_two (K := K))
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hc : (Nat.card (IrreducibleDegree (K := K) d) : ℝ)*d ≤ (Nat.card K : ℝ)^d := by
    exact_mod_cast irreducible_card_mul_degree_le (K := K) d hd
  unfold mass
  rw [inv_pow,inv_eq_one_div,div_div]
  apply (div_le_div_iff₀ (mul_pos (pow_pos hq _) (pow_pos hq _))
    (mul_pos (pow_pos hq _) hdR)).mpr
  have hh := mul_le_mul_of_nonneg_left hc (le_of_lt (pow_pos hq d))
  nlinarith

theorem mass_zero : mass (K := K) 0=0 := by
  unfold mass
  rw [irreducible_card_zero,Nat.cast_zero,zero_div]

theorem mass_one_le : mass (K := K) 1 ≤ 1/2 := by
  have hq2 := field_card_real_two (K := K)
  have hq : (0 : ℝ) < Nat.card K := by linarith
  simp only [mass,irreducible_card_one,pow_one]
  apply (div_le_iff₀ (mul_pos hq hq)).mpr
  nlinarith

theorem mass_tail_le (d : ℕ) (hd : 2 ≤ d) : mass (K := K) d ≤ (1/2 : ℝ)^d/2 := by
  have hq2 := field_card_real_two (K := K)
  have hqi : (Nat.card K : ℝ)⁻¹ ≤ 1/2 := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ (by linarith : (0 : ℝ) < Nat.card K)).mpr
    linarith
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  refine (mass_le d (by omega)).trans ?_
  calc
    ((Nat.card K : ℝ)⁻¹)^d/d ≤ ((Nat.card K : ℝ)⁻¹)^d/2 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hdR
    _ ≤ (1/2 : ℝ)^d/2 := by gcongr

theorem geometric_weight_tail_le (m : ℕ) :
    (∑ i ∈ Finset.range m, (1/2 : ℝ)^(2+i)/2) ≤ 1/4 := by
  have hg := geom_sum_mul_neg (1/2 : ℝ) m
  have hp := pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) m
  have hsum : (∑ i ∈ Finset.range m, (1/2 : ℝ)^(2+i)/2) =
      (1/8 : ℝ)*∑ i ∈ Finset.range m, (1/2 : ℝ)^i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [pow_add]
    ring
  rw [hsum]
  linarith

theorem weight_expectation_le (n : ℕ) (hn : 1 ≤ n) :
    (∑ f : MonicDegree (K := K) n, weight f)/(Nat.card K : ℝ)^n ≤ 3/4 := by
  rw [weight_expectation_eq,Fin.sum_univ_eq_sum_range]
  rw [show n+1=2+(n-1) by omega,Finset.sum_range_add]
  have hprefix : (∑ d ∈ Finset.range 2, mass (K := K) d) ≤ 1/2 := by
    simpa [Finset.sum_range_succ,mass_zero] using mass_one_le (K := K)
  have htail : (∑ d ∈ Finset.range (n-1), mass (K := K) (2+d)) ≤ 1/4 := by
    apply le_trans _ (geometric_weight_tail_le (n-1))
    apply Finset.sum_le_sum
    intro d hd
    exact mass_tail_le (2+d) (by omega)
  linarith

/-- Finite Markov bound proved from the actual nonnegative divisor weight. -/
theorem heavy_weight_density_le (n : ℕ) (hn : 1 ≤ n) :
    (Nat.card {f : MonicDegree (K := K) n // 36 < weight f} : ℝ) /
      (Nat.card K : ℝ)^n ≤ 1/48 := by
  classical
  have hq : (0 : ℝ) < Nat.card K := lt_of_lt_of_le (by norm_num) (field_card_real_two (K := K))
  have hsum : (36 : ℝ)*Nat.card {f : MonicDegree (K := K) n // 36 < weight f} ≤
      ∑ f : MonicDegree (K := K) n, weight f := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype,mul_comm]
    calc
      _ = ∑ f ∈ Finset.univ.filter (fun f : MonicDegree (K := K) n => 36 < weight f), (36 : ℝ) := by simp
      _ ≤ ∑ f ∈ Finset.univ.filter (fun f : MonicDegree (K := K) n => 36 < weight f), weight f := by
        apply Finset.sum_le_sum
        intro f hf
        exact le_of_lt (Finset.mem_filter.mp hf).2
      _ ≤ ∑ f : MonicDegree (K := K) n, weight f :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; exact weight_nonneg _)
  have hh := div_le_div_of_nonneg_right hsum (le_of_lt (pow_pos hq n))
  rw [mul_div_assoc] at hh
  linarith [weight_expectation_le (K := K) n hn]

/-- A concrete family of squarefree polynomials with nonzero constant term and bounded
sum of reciprocal primary field sizes has uniform positive density. -/
theorem bounded_weight_good_density_ge (n : ℕ) (hn : 2 ≤ n) :
    (1/48 : ℝ) ≤
      (Nat.card {f : MonicDegree (K := K) n // Good f ∧ weight f ≤ 36} : ℝ) /
        (Nat.card K : ℝ)^n := by
  classical
  have hc : Nat.card {f : MonicDegree (K := K) n // Good f} ≤
      Nat.card {f : MonicDegree (K := K) n // Good f ∧ weight f ≤ 36} +
      Nat.card {f : MonicDegree (K := K) n // 36 < weight f} := by
    simp only [Nat.card_eq_fintype_card,Fintype.card_subtype]
    apply le_trans _ (Finset.card_union_le _ _)
    apply Finset.card_le_card
    intro f hf
    have hg := (Finset.mem_filter.mp hf).2
    by_cases hw : weight f ≤ 36
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg,hw⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_not_ge hw⟩)
  have hcR : (Nat.card {f : MonicDegree (K := K) n // Good f} : ℝ) ≤
      (Nat.card {f : MonicDegree (K := K) n // Good f ∧ weight f ≤ 36} : ℝ) +
      (Nat.card {f : MonicDegree (K := K) n // 36 < weight f} : ℝ) := by exact_mod_cast hc
  have hq : (0 : ℝ) < Nat.card K := lt_of_lt_of_le (by norm_num) (field_card_real_two (K := K))
  have hh := div_le_div_of_nonneg_right hcR (le_of_lt (pow_pos hq n))
  rw [add_div] at hh
  linarith [squarefree_nonzero_density_ge (K := K) n hn,heavy_weight_density_le (K := K) n (by omega)]

end Mathproof.Problem18PolynomialWeightBoundary20260930
end

-- Module 168/1686: Mathproof.Meta.Problem18EulerProductBounds20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18EulerProductBounds20260930
open scoped BigOperators

/-- A uniform lower estimate valid at the worst finite-field factor x=1/2. -/
theorem log_one_sub_lower (x : ℝ) (hx : 0 ≤ x) (hh : x ≤ 1/2) :
    -2*x ≤ Real.log (1-x) := by
  have hy : 0 < 1-x := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hy)
  rw [Real.log_inv] at h
  have hr : (1-x)⁻¹-1 ≤ 2*x := by
    apply sub_le_iff_le_add.mpr
    rw [inv_eq_one_div]
    apply (div_le_iff₀ hy).mpr
    nlinarith
  linarith

/-- Every finite Euler product has the proved exponential lower bound. -/
theorem finite_product_lower {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i∈s,0 ≤ x i) (hh : ∀ i∈s,x i ≤ 1/2) :
    Real.exp (-2*∑ i∈s,x i) ≤ ∏ i∈s,(1-x i) := by
  calc
    _ = ∏ i∈s,Real.exp (-2*x i) := by
      rw [← Real.exp_sum,Finset.mul_sum]
    _ ≤ _ := Finset.prod_le_prod₀ (fun i hi => (Real.exp_pos _).le) (fun i hi => by
      calc Real.exp (-2*x i) ≤ Real.exp (Real.log (1-x i)) :=
             Real.exp_le_exp.mpr (log_one_sub_lower (x i) (hx i hi) (hh i hi))
           _ = 1-x i := Real.exp_log (by have h := hh i hi; linarith))

/-- A bounded irreducible reciprocal-weight sum gives constant cyclic-vector success. -/
theorem finite_product_lower_of_sum {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i∈s,0 ≤ x i) (hh : ∀ i∈s,x i ≤ 1/2) (M : ℝ)
    (hM : ∑ i∈s,x i ≤ M) : Real.exp (-2*M) ≤ ∏ i∈s,(1-x i) := by
  exact (Real.exp_le_exp.mpr (by linarith)).trans (finite_product_lower s x hx hh)

theorem finite_product_lower_sum36 {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i∈s,0 ≤ x i) (hh : ∀ i∈s,x i ≤ 1/2)
    (hM : ∑ i∈s,x i ≤ 36) : Real.exp (-72) ≤ ∏ i∈s,(1-x i) := by
  convert finite_product_lower_of_sum s x hx hh 36 hM using 1 <;> norm_num

end Mathproof.Problem18EulerProductBounds20260930
end

-- Module 169/1686: Mathproof.Meta.Problem18CyclicPrimaryDensity20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
noncomputable section
namespace Mathproof.Problem18CyclicPrimaryDensity20260930
open Polynomial
open scoped BigOperators
open Mathproof.Problem18CyclicPrimaryVectors20260930
open Mathproof.Problem18DistinctDegreeSquare20260930
variable {K V ι : Type*} [Field K] [Fintype K] [Fintype ι]
  [AddCommGroup V] [Module K V]

/-- Exact success fraction of actual cyclic-vector sampling in primary coordinates. -/
theorem cyclic_vector_fraction (S : Module.End K V) (g : ι → K[X])
    [∀ i,Fact (Irreducible (g i))]
    (hcop : Pairwise (fun i j => IsCoprime (g i) (g j)))
    (E : (∀ i,AdjoinRoot (g i)) ≃ₗ[K] V)
    (hE : ∀ x,E (fun i => AdjoinRoot.root (g i)*x i)=S (E x)) :
    (Nat.card {x : V // PolynomiallyCyclic S x} : ℝ)/(Nat.card V:ℝ)=
      ∏ i,(1-((Nat.card K:ℝ)^(g i).natDegree)⁻¹) := by
  classical
  have hc := cyclic_vector_card S g hcop E hE
  have hv : Nat.card V=∏ i,Nat.card K^(g i).natDegree := by
    rw [Nat.card_congr E.symm.toEquiv,Nat.card_pi]
    apply Finset.prod_congr rfl
    intro i _
    exact adjoinRoot_card (g i)
  rw [hc,hv,Nat.cast_prod,Nat.cast_prod,← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have hq : 1≤Nat.card K := Nat.one_le_iff_ne_zero.mpr (Nat.card_pos.ne')
  have hp : 1≤Nat.card K^(g i).natDegree := one_le_pow₀ hq
  rw [Nat.cast_sub hp,Nat.cast_one,Nat.cast_pow]
  have hz : (Nat.card K:ℝ)^(g i).natDegree≠0 := by positivity
  field_simp

end Mathproof.Problem18CyclicPrimaryDensity20260930
end
end

-- Module 170/1686: Mathproof.Meta.Problem18PrimaryWeightCoordinates20260930
section
noncomputable section
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18PrimaryWeightCoordinates20260930
open Polynomial UniqueFactorizationMonoid
open scoped BigOperators
open Mathproof.Problem18BoundaryNormalizedFactors20260930
open Mathproof.Problem18MonicDivisibilityBoundary20260930
open Mathproof.Problem18SquarefreeSieveBoundary20260930
open Mathproof.Problem18PolynomialWeightBoundary20260930
variable {K : Type*} [Field K] [Fintype K]

abbrev DegreeDivisorIndex {n : ℕ} (f : MonicDegree (K:=K) n) :=
  Σ d : Fin (n+1),{g : IrreducibleDegree (K:=K) d // g.val.val ∣ f.val}

noncomputable def factorDegreeIndex {n : ℕ} (f : MonicDegree (K:=K) n)
    (p : FactorIndex f.val) : DegreeDivisorIndex f := by
  classical
  have hd : p.val ∣ f.val := dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp p.property)
  have hn : p.val.natDegree<n+1 := by
    have hh := natDegree_le_of_dvd hd f.property.1.ne_zero
    rw [f.property.2] at hh
    omega
  exact ⟨⟨p.val.natDegree,hn⟩,⟨⟨⟨p.val,factor_monic f.val p,rfl⟩,
    factor_irreducible f.val p⟩,hd⟩⟩

noncomputable def factorDegreeEquiv {n : ℕ} (f : MonicDegree (K:=K) n) :
    FactorIndex f.val ≃ DegreeDivisorIndex f where
  toFun := factorDegreeIndex f
  invFun z := ⟨z.2.val.val.val,by
    classical
    apply Multiset.mem_toFinset.mpr
    exact (mem_normalizedFactors_iff' f.property.1.ne_zero).mpr
      ⟨z.2.val.property,z.2.val.val.property.1.normalize_eq_self,z.2.property⟩⟩
  left_inv p := by apply Subtype.ext; rfl
  right_inv z := by
    rcases z with ⟨⟨d,hd⟩,⟨⟨⟨p,hm,hdeg⟩,hi⟩,hdiv⟩⟩
    cases hdeg
    rfl

/-- The counted bounded polynomial weight is exactly the reciprocal primary-field sum. -/
theorem weight_eq_primary_sum {n : ℕ} (f : MonicDegree (K:=K) n) :
    weight f=∑ p : FactorIndex f.val,((Nat.card K:ℝ)^p.val.natDegree)⁻¹ := by
  classical
  calc
    weight f = ∑ d : Fin (n+1),∑ g : {g : IrreducibleDegree (K:=K) d // g.val.val ∣ f.val},
        ((Nat.card K:ℝ)⁻¹)^d.val := by
      unfold weight
      apply Finset.sum_congr rfl
      intro d _
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (by simp) (fun _ => ((Nat.card K:ℝ)⁻¹)^d.val)
    _ = ∑ z : DegreeDivisorIndex f,((Nat.card K:ℝ)⁻¹)^z.1.val :=
      (Fintype.sum_sigma (fun z : DegreeDivisorIndex f => ((Nat.card K:ℝ)⁻¹)^z.1.val)).symm
    _ = ∑ p : FactorIndex f.val,((Nat.card K:ℝ)^p.val.natDegree)⁻¹ := by
      symm
      apply Fintype.sum_equiv (factorDegreeEquiv f)
      intro p
      change ((Nat.card K:ℝ)^p.val.natDegree)⁻¹=((Nat.card K:ℝ)⁻¹)^p.val.natDegree
      exact (inv_pow (Nat.card K:ℝ) p.val.natDegree).symm

end Mathproof.Problem18PrimaryWeightCoordinates20260930
end
end

-- Module 171/1686: Mathproof.Meta.Problem18SquarefreeQuotientUnits20260930
section
set_option autoImplicit false
namespace Mathproof.Problem18SquarefreeQuotientUnits20260930
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Polynomial
open scoped BigOperators
open Mathproof.Problem18SquarefreeQuotientAlgebra20260930
open Mathproof.Problem18BoundaryNormalizedFactors20260930

/-- Actual CRT unit count for a product of distinct monic irreducibles. -/
theorem product_quotient_units_card {K ι : Type*} [Field K] [Fintype K] [Fintype ι]
    (g : ι → K[X]) [∀ i,Fact (Irreducible (g i))]
    (hm : ∀ i,(g i).Monic) (hcop : Pairwise (fun i j => IsCoprime (g i) (g j))) :
    Nat.card (AdjoinRoot (∏ i,g i))ˣ=∏ i,(Nat.card K^(g i).natDegree-1) := by
  classical
  letI (i : ι) : FiniteDimensional K (AdjoinRoot (g i)) :=
    (AdjoinRoot.powerBasis (Fact.out : Irreducible (g i)).ne_zero).finite
  letI (i : ι) : Finite (AdjoinRoot (g i)) :=
    Finite.of_injective (Module.finBasis K (AdjoinRoot (g i))).equivFun
      (Module.finBasis K (AdjoinRoot (g i))).equivFun.injective
  let e := (Units.mapEquiv (quotientPrimaryEquiv g hm hcop).toRingEquiv.toMulEquiv).trans
    (MulEquiv.piUnits : (∀ i,AdjoinRoot (g i))ˣ ≃* ∀ i,(AdjoinRoot (g i))ˣ)
  rw [Nat.card_congr e.toEquiv,Nat.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  rw [Nat.card_units,Mathproof.Problem18DistinctDegreeSquare20260930.adjoinRoot_card]

/-- Exact unit count of the actual squarefree quotient, with no selected factorization premise. -/
theorem squarefree_quotient_units_card {K : Type*} [Field K] [Fintype K]
    (f : K[X]) (hm : f.Monic) (hs : Squarefree f) :
    Nat.card (AdjoinRoot f)ˣ=∏ i : FactorIndex f,(Nat.card K^i.val.natDegree-1) := by
  let g : FactorIndex f → K[X] := fun i => i.val
  letI (i : FactorIndex f) : Fact (Irreducible (g i)) := ⟨factor_irreducible f i⟩
  have hcop : Pairwise (fun i j : FactorIndex f => IsCoprime (g i) (g j)) := by
    intro i j hij
    apply (factor_irreducible f i).coprime_iff_not_dvd.mpr
    intro hd
    have ha := ((factor_irreducible f i).dvd_irreducible_iff_associated (factor_irreducible f j)).mp hd
    exact hij (Subtype.ext (Polynomial.eq_of_monic_of_associated (factor_monic f i) (factor_monic f j) ha))
  have h := product_quotient_units_card g (factor_monic f) hcop
  have hf : f=∏ i,g i := factor_product f hm hs
  rwa [← hf] at h

/-- The exact normalized unit fraction is the actual finite Euler product. -/
theorem squarefree_quotient_units_fraction {K : Type*} [Field K] [Fintype K]
    (f : K[X]) (hm : f.Monic) (hs : Squarefree f) :
    (Nat.card (AdjoinRoot f)ˣ:ℝ)/(Nat.card K:ℝ)^f.natDegree=
      ∏ i : FactorIndex f,(1-((Nat.card K:ℝ)^i.val.natDegree)⁻¹) := by
  classical
  have hdeg : f.natDegree=∑ i : FactorIndex f,i.val.natDegree := by
    conv_lhs => rw [factor_product f hm hs]
    exact Polynomial.natDegree_prod_of_monic _ _ (fun i _ => factor_monic f i)
  have hp : (Nat.card K:ℝ)^f.natDegree=∏ i : FactorIndex f,(Nat.card K:ℝ)^i.val.natDegree := by
    rw [Finset.prod_pow_eq_pow_sum,hdeg]
  rw [squarefree_quotient_units_card f hm hs,hp,Nat.cast_prod,← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have hq : 1≤Nat.card K := Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'
  have hpow : 1≤Nat.card K^i.val.natDegree := one_le_pow₀ hq
  rw [Nat.cast_sub hpow,Nat.cast_one,Nat.cast_pow]
  have hz : (Nat.card K:ℝ)^i.val.natDegree≠0 := by positivity
  field_simp

/-- The counted bounded-weight polynomial family supplies a uniform actual quotient-unit mass. -/
theorem squarefree_quotient_units_lower {K : Type*} [Field K] [Fintype K]
    {n : ℕ} (f : Mathproof.Problem18MonicDivisibilityBoundary20260930.MonicDegree (K:=K) n)
    (hs : Squarefree f.val)
    (hY : Mathproof.Problem18PolynomialWeightBoundary20260930.weight f≤36) :
    Real.exp (-72)≤(Nat.card (AdjoinRoot f.val)ˣ:ℝ)/(Nat.card K:ℝ)^n := by
  classical
  have he := squarefree_quotient_units_fraction f.val f.property.1 hs
  rw [f.property.2] at he
  rw [he]
  rw [Mathproof.Problem18PrimaryWeightCoordinates20260930.weight_eq_primary_sum] at hY
  apply Mathproof.Problem18EulerProductBounds20260930.finite_product_lower_sum36
    Finset.univ (fun i : FactorIndex f.val => ((Nat.card K:ℝ)^i.val.natDegree)⁻¹)
  · intro i _; positivity
  · intro i _
    have hq : (2:ℝ)≤Nat.card K := by exact_mod_cast (show 2≤Nat.card K from Finite.one_lt_card)
    have hd : (1 : ℕ) ≤ (i.val : K[X]).natDegree := (factor_irreducible f.val i).natDegree_pos
    have hp : (2:ℝ)≤(Nat.card K:ℝ)^i.val.natDegree :=
      hq.trans (le_self_pow₀ (by linarith) (by omega))
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hp
  · exact hY
section BaseChange
variable {F K : Type*} [Field F] [Field K] (i : F →+* K) (f : F[X])

noncomputable def quotientBaseMap : AdjoinRoot f →+* AdjoinRoot (f.map i) :=
  AdjoinRoot.map i f (f.map i) dvd_rfl

@[simp] theorem quotientBaseMap_mk (p : F[X]) :
    quotientBaseMap i f (AdjoinRoot.mk f p)=AdjoinRoot.mk (f.map i) (p.map i) := by
  unfold quotientBaseMap AdjoinRoot.map
  rw [AdjoinRoot.lift_mk,← AdjoinRoot.aeval_eq]
  simp only [Polynomial.aeval_def,Polynomial.eval₂_map]
  rfl

/-- The coefficient-field inclusion remains injective on the actual polynomial quotients. -/
theorem quotientBaseMap_injective : Function.Injective (quotientBaseMap i f) := by
  apply (injective_iff_map_eq_zero (quotientBaseMap i f)).mpr
  intro x hx
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective x
  rw [quotientBaseMap_mk,AdjoinRoot.mk_eq_zero] at hx
  rw [AdjoinRoot.mk_eq_zero]
  exact (Polynomial.map_dvd_map' i).mp hx

/-- If coefficient conjugation fixes the base coefficients, it fixes the entire base quotient image. -/
theorem quotientBaseMap_fixed (σ : K ≃+* K)
    (hσ : ∀ a : F,σ (i a)=i a)
    (φ : AdjoinRoot (f.map i) ≃+* AdjoinRoot (f.map i))
    (hc : ∀ a : K,φ (AdjoinRoot.of (f.map i) a)=AdjoinRoot.of (f.map i) (σ a))
    (hr : φ (AdjoinRoot.root (f.map i))=AdjoinRoot.root (f.map i))
    (x : AdjoinRoot f) : φ (quotientBaseMap i f x)=quotientBaseMap i f x := by
  have he : φ.toRingHom.comp (quotientBaseMap i f)=quotientBaseMap i f := by
    apply AdjoinRoot.ringHom_ext
    · ext a
      change φ (quotientBaseMap i f (AdjoinRoot.of f a))=quotientBaseMap i f (AdjoinRoot.of f a)
      simp only [quotientBaseMap,AdjoinRoot.map_of,hc,hσ]
    · change φ (quotientBaseMap i f (AdjoinRoot.root f))=quotientBaseMap i f (AdjoinRoot.root f)
      simp only [quotientBaseMap,AdjoinRoot.map_root,hr]
  exact congrArg (fun g : AdjoinRoot f →+* AdjoinRoot (f.map i) => g x) he

/-- An actual injection of base quotient units into the fixed units of the extension quotient. -/
noncomputable def baseUnitsFixedEmbedding (σ : K ≃+* K)
    (hσ : ∀ a : F,σ (i a)=i a)
    (φ : AdjoinRoot (f.map i) ≃+* AdjoinRoot (f.map i))
    (hc : ∀ a : K,φ (AdjoinRoot.of (f.map i) a)=AdjoinRoot.of (f.map i) (σ a))
    (hr : φ (AdjoinRoot.root (f.map i))=AdjoinRoot.root (f.map i)) :
    (AdjoinRoot f)ˣ ↪ {u : (AdjoinRoot (f.map i))ˣ // φ u.val=u.val} where
  toFun u := ⟨Units.map (quotientBaseMap i f).toMonoidHom u,
    quotientBaseMap_fixed i f σ hσ φ hc hr u.val⟩
  inj' u v h := Units.map_injective (quotientBaseMap_injective i f) (congrArg Subtype.val h)
end BaseChange
end
end Mathproof.Problem18SquarefreeQuotientUnits20260930
end

-- Module 172/1686: Mathproof.Meta.Problem18UnitaryPolynomialOperatorLower20260930
section
set_option autoImplicit false
namespace Mathproof.Problem18UnitaryPolynomialOperatorLower20260930
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Polynomial
open Mathproof.Problem18SquarefreeHermitianModel20260930
open Mathproof.Problem18HermitianFixedPrimaryBoundary20260930
open Mathproof.Problem18SquarefreeQuotientUnits20260930
open Mathproof.Problem18EtaleHermitianOperatorLower20260930
open Mathproof.Problem18PrimaryOperatorOrbit20260930
open Mathproof.Problem18MonicDivisibilityBoundary20260930
open Mathproof.Problem18PolynomialWeightBoundary20260930
variable {F K V : Type*} [Field F] [Fintype F] [Field K] [Fintype K]
  [Algebra F K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Every actual bounded-weight squarefree base polynomial supplies this operator mass.
All quotient, fixed-unit, trace-form and frame-count objects are constructed internally. -/
theorem bounded_weight_operator_mass
    (hcard : Nat.card K=Nat.card F^2) (hstar : ∀ a : K,star a=a^Nat.card F)
    {n : ℕ} (f : MonicDegree (K:=F) n) (hs : Squarefree f.val) (hY : weight f≤36)
    (B : V →ₗ⋆[K] V →ₗ[K] K) (hB : B.IsSymm) (hnB : B.SeparatingLeft)
    (hd : Module.finrank K V=n) :
    Real.exp (-72)*(Nat.card (isometrySubgroup (fun x y => B x y)):ℝ) ≤
      (Nat.card {S : Module.End K V // S.charpoly=f.val.map (algebraMap F K) ∧
        ∀ x y,B (S x) y=B x (S y)}:ℝ)*(Nat.card F:ℝ)^n := by
  classical
  let i := algebraMap F K
  let p := f.val.map i
  have hm : p.Monic := f.property.1.map i
  have hpdeg : p.natDegree=n := (f.property.1.natDegree_map i).trans f.property.2
  have hs' : Squarefree p := ((PerfectField.separable_iff_squarefree.mpr hs).map).squarefree
  let σ : K ≃+* K := starRingAut
  have hfix (a : F) : σ (i a)=i a := by
    change star (i a)=i a
    rw [hstar,← map_pow]
    congr 1
    simpa only [Nat.card_eq_fintype_card] using FiniteField.pow_card a
  have hpfix : p.map σ.toRingHom=p := by
    ext j
    simp only [p,Polynomial.coeff_map]
    exact hfix _
  have hass : Associated (p.map σ.toRingHom) p := by rw [hpfix]
  let φ := AdjoinRoot.mapRingEquiv σ p p hass
  have hφ : Function.Involutive φ := adjoinRoot_conjugation_involutive σ star_involutive p hass
  have hc (a : K) : φ (algebraMap K (AdjoinRoot p) a)=algebraMap K (AdjoinRoot p) (star a) :=
    AdjoinRoot.map_of σ.toRingHom p p hass.symm.dvd a
  have hr : φ (AdjoinRoot.root p)=AdjoinRoot.root p :=
    AdjoinRoot.map_root σ.toRingHom p p hass.symm.dvd
  let pb := AdjoinRoot.powerBasis hm.ne_zero
  letI : FiniteDimensional K (AdjoinRoot p) := pb.finite
  letI : Finite (AdjoinRoot p) := Finite.of_injective pb.basis.equivFun pb.basis.equivFun.injective
  letI : Finite V := Finite.of_injective (Module.finBasis K V).equivFun
    (Module.finBasis K V).equivFun.injective
  letI : Fintype V := Fintype.ofFinite V
  have hedim : Module.finrank K (AdjoinRoot p)=Module.finrank K V := by
    have h : Module.finrank K (AdjoinRoot p)=p.natDegree := finrank_quotient_span_eq_natDegree
    rw [h,hpdeg,hd]
  have hlo := operator_card_lower (F:=F) φ hc hcard hstar hφ
    (squarefree_quotient_trace_nondegenerate p hm hs') (AdjoinRoot.root p) hr
    (AdjoinRoot.adjoinRoot_eq_top (f := p)) B hB hnB hedim
  let u := baseUnitsFixedEmbedding i f.val σ hfix φ hc hr
  have hunit : Nat.card (AdjoinRoot f.val)ˣ≤Nat.card (FixedUnits φ) :=
    Nat.card_le_card_of_injective u u.injective
  have hchar : (LinearMap.mulLeft K (AdjoinRoot.root p)).charpoly=p := by
    rw [← LinearMap.charpoly_toMatrix _ pb.basis]
    change (Algebra.leftMulMatrix pb.basis pb.gen).charpoly=p
    rw [charpoly_leftMulMatrix,AdjoinRoot.minpoly_powerBasis_gen_of_monic hm]
  have hv : Nat.card V=Nat.card F^n*Nat.card F^n := by
    rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K:=K),hd,
      ← Nat.card_eq_fintype_card,hcard,pow_two,mul_pow]
  have hqF : (0:ℝ)<Nat.card F := by exact_mod_cast (Nat.card_pos (α := F))
  have hq : (0:ℝ)<(Nat.card F:ℝ)^n := pow_pos hqF n
  have hbase : Real.exp (-72)*(Nat.card F:ℝ)^n≤(Nat.card (AdjoinRoot f.val)ˣ:ℝ) :=
    (le_div_iff₀ hq).mp (squarefree_quotient_units_lower f hs hY)
  have hlo' : (Nat.card (FixedUnits φ):ℝ)*(Nat.card (isometrySubgroup (fun x y => B x y)):ℝ) ≤
      (Nat.card {S : Module.End K V // S.charpoly=p ∧ ∀ x y,B (S x) y=B x (S y)}:ℝ)*
        ((Nat.card F:ℝ)^n*(Nat.card F:ℝ)^n) := by
    have hh : (Nat.card (FixedUnits φ):ℝ)*(Nat.card (isometrySubgroup (fun x y => B x y)):ℝ) ≤
        (Nat.card (Operators (AdjoinRoot.root p) B):ℝ)*(Nat.card V:ℝ) := by exact_mod_cast hlo
    simpa only [Operators,hchar,hv,Nat.cast_mul,Nat.cast_pow] using hh
  apply (mul_le_mul_iff_left₀ hq).mp
  calc
    _ = (Real.exp (-72)*(Nat.card F:ℝ)^n)*(Nat.card (isometrySubgroup (fun x y => B x y)):ℝ) := by ring
    _ ≤ (Nat.card (FixedUnits φ):ℝ)*(Nat.card (isometrySubgroup (fun x y => B x y)):ℝ) :=
      mul_le_mul_of_nonneg_right (hbase.trans (by exact_mod_cast hunit)) (Nat.cast_nonneg _)
    _ ≤ _ := hlo'
    _ = _ := by ring
end
end Mathproof.Problem18UnitaryPolynomialOperatorLower20260930
end

-- Module 173/1686: Mathproof.Meta.Problem18BoundaryIsometryAssembly20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
noncomputable section
namespace Mathproof.Problem18BoundaryIsometryAssembly20260930
open Polynomial Module
open Mathproof.Problem18PrimaryIntertwinerBoundary20260930
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

theorem intertwiner_aeval (T : V ≃ₗ[K] W) (S : Module.End K V) (R : Module.End K W)
    (hT : ∀ x,T (S x)=R (T x)) (p : K[X]) (x : V) :
    T ((aeval S p) x)=(aeval R p) (T x) := by
  have hp (n : ℕ) (v : V) : T ((S^n) v)=(R^n) (T v) := by
    induction n with
    | zero => simp
    | succ n ih => simp only [pow_succ',Module.End.mul_apply,hT,ih]
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp only [aeval_add,LinearMap.add_apply,map_add,ihp,ihq]
  | monomial n a =>
    simp only [aeval_monomial,← Algebra.smul_def,LinearMap.smul_apply,map_smul,hp]

theorem intertwiner_primary_map (T : V ≃ₗ[K] W)
    (S : Module.End K V) (R : Module.End K W) (hT : ∀ x,T (S x)=R (T x)) (p : K[X]) :
    (LinearMap.ker (aeval S p)).map T.toLinearMap=LinearMap.ker (aeval R p) := by
  ext y
  rw [Submodule.mem_map,LinearMap.mem_ker]
  constructor
  · rintro ⟨x,hx,rfl⟩
    change (aeval R p) (T x)=0
    rw [← intertwiner_aeval T S R hT,LinearMap.mem_ker.mp hx,map_zero]
  · intro hy
    refine ⟨T.symm y,?_,T.apply_symm_apply y⟩
    apply LinearMap.mem_ker.mpr
    apply T.injective
    rw [intertwiner_aeval T S R hT,T.apply_symm_apply,hy,map_zero]

noncomputable def primaryIntertwiner (T : V ≃ₗ[K] W)
    (S : Module.End K V) (R : Module.End K W) (hT : ∀ x,T (S x)=R (T x)) (p : K[X]) :
    LinearMap.ker (aeval S p) ≃ₗ[K] LinearMap.ker (aeval R p) :=
  T.ofSubmodules _ _ (intertwiner_primary_map T S R hT p)

theorem primaryIntertwiner_apply (T : V ≃ₗ[K] W)
    (S : Module.End K V) (R : Module.End K W) (hT : ∀ x,T (S x)=R (T x)) (p : K[X])
    (x : LinearMap.ker (aeval S p)) :
    (primaryIntertwiner T S R hT p x : W)=T x := rfl

section Assemble
variable {ι : Type*} [Fintype ι] (L : ι → Type*)
  [∀ i,Field (L i)] [∀ i,Algebra K (L i)]
  [∀ i,FiniteDimensional K (L i)] [∀ i,Algebra.IsSeparable K (L i)]

end Assemble

section CharacteristicTwo
open Mathproof.Problem18BoundaryNormalizedFactors20260930
variable [Fintype K] [CharP K 2] [FiniteDimensional K V] [FiniteDimensional K W]

end CharacteristicTwo

end Mathproof.Problem18BoundaryIsometryAssembly20260930
end
end

-- Module 174/1686: Mathproof.Meta.Problem18KrylovBoundary20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
noncomputable section
namespace Mathproof.Problem18KrylovBoundary20260930
open Polynomial
open Mathproof.Problem18CyclicPrimaryVectors20260930
open Mathproof.Problem18PfaffianSimplePrimary20260930
variable {K V : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Cayley-Hamilton makes the infinite polynomial-orbit predicate a finite linear test. -/
theorem polynomiallyCyclic_iff_cyclicEvalMap_surjective (S : Module.End K V) (v : V) :
    PolynomiallyCyclic S v ↔
      Function.Surjective (cyclicEvalMap S v (Module.finrank K V)) := by
  constructor
  · intro hv y
    obtain ⟨p,hp⟩ := hv y
    have hm : p %ₘ S.charpoly ∈ Polynomial.degreeLT K (Module.finrank K V) := by
      rw [Polynomial.mem_degreeLT]
      have h := degree_modByMonic_lt p S.charpoly_monic
      simpa only [degree_eq_natDegree S.charpoly_monic.ne_zero,S.charpoly_natDegree] using h
    refine ⟨⟨p %ₘ S.charpoly,hm⟩,?_⟩
    change (aeval S (p %ₘ S.charpoly)) v=y
    rw [aeval_modByMonic_eq_self_of_root S.aeval_self_charpoly]
    exact hp
  · intro hv y
    obtain ⟨p,hp⟩ := hv y
    exact ⟨p.val,hp⟩

/-- The finite Krylov evaluation map is square, so the actual cyclic event is bijectivity. -/
theorem polynomiallyCyclic_iff_cyclicEvalMap_bijective (S : Module.End K V) (v : V) :
    PolynomiallyCyclic S v ↔
      Function.Bijective (cyclicEvalMap S v (Module.finrank K V)) := by
  rw [polynomiallyCyclic_iff_cyclicEvalMap_surjective]
  have hd : Module.finrank K (Polynomial.degreeLT K (Module.finrank K V))=
      Module.finrank K V := by
    rw [Module.finrank_eq_card_basis (Polynomial.degreeLT.basis K _),Fintype.card_fin]
  exact ⟨fun h => ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr h,h⟩,
    fun h => h.2⟩

end Mathproof.Problem18KrylovBoundary20260930
end
end

-- Module 175/1686: Mathproof.Meta.Problem18CharTwoCanonicalCyclic20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18CharTwoCanonicalCyclic20260930
open Polynomial
open scoped BigOperators
open Mathproof.Problem18BoundaryNormalizedFactors20260930
open Mathproof.Problem18CyclicPrimaryVectors20260930
variable {K V : Type*} [Field K] [Fintype K] [CharP K 2]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The actual canonical vector is a deterministic cyclic vector for every squarefree
selfadjoint operator in characteristic two. -/
theorem canonical_polynomiallyCyclic (S : Module.End K V)
    (B : LinearMap.BilinForm K V) (hB : B.IsRefl) (hn : B.Nondegenerate)
    (hS : Mathproof.Meta.Problem18SpectralBlocks20260930.IsSelfAdjointFor B S)
    (hs : Squarefree S.charpoly) (w : V) (hw : ∀ x,B w x^2=B x x) :
    PolynomiallyCyclic S w := by
  classical
  obtain ⟨E,c,hc,hE,hform⟩ := squarefree_trace_form S B hB hn hS hs
  let g : FactorIndex S.charpoly → K[X] := fun p => p.val
  letI : ∀ p : FactorIndex S.charpoly,Fact (Irreducible (g p)) :=
    fun p => ⟨factor_irreducible S.charpoly p⟩
  have hcop : Pairwise (fun i j => IsCoprime (g i) (g j)) := by
    intro i j hij
    exact (Mathproof.Problem18PrimaryAssemblyBoundary20260930.factor_coprime_complement
      S g (factor_product S.charpoly S.charpoly_monic hs) hs i).of_prod_right
      j (Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩)
  have hall : ∀ p,(E.symm w) p≠0 := by
    intro p hp
    letI : Field (AdjoinRoot p.val) := inferInstance
    letI : FiniteDimensional K (AdjoinRoot p.val) :=
      (AdjoinRoot.powerBasis (factor_irreducible S.charpoly p).ne_zero).finite
    letI : Algebra.IsSeparable K (AdjoinRoot p.val) := inferInstance
    letI : CharP (AdjoinRoot p.val) 2 := charP_of_injective_algebraMap
      (algebraMap K (AdjoinRoot p.val)).injective 2
    let b := Module.finBasis K (AdjoinRoot p.val)
    letI : Finite (AdjoinRoot p.val) := Finite.of_injective b.equivFun b.equivFun.injective
    have hpair (u : ∀ p : FactorIndex S.charpoly,AdjoinRoot p.val) (z : AdjoinRoot p.val) :
        B (E u) (E (Pi.single p z))=Algebra.trace K (AdjoinRoot p.val) (c p*u p*z) := by
      rw [hform,Finset.sum_eq_single p]
      · rw [Pi.single_eq_same]
      · intro j _ hj
        rw [Pi.single_eq_of_ne hj]
        simp only [mul_zero,map_zero]
      · intro hh
        exact (hh (Finset.mem_univ p)).elim
    have hzero (z : AdjoinRoot p.val) : Algebra.trace K (AdjoinRoot p.val) (c p*z*z)=0 := by
      have hh := hw (E (Pi.single p z))
      have hleft : B w (E (Pi.single p z))=0 := by
        rw [← E.apply_symm_apply w,hpair,hp,mul_zero,zero_mul,map_zero]
      rw [hleft,zero_pow (by decide : 2≠0),hpair,Pi.single_eq_same] at hh
      exact hh.symm
    apply hc p
    apply (traceForm_nondegenerate K (AdjoinRoot p.val)).1
    intro z
    obtain ⟨t,ht⟩ := (Finite.surjective_of_injective
      (f:=fun z : AdjoinRoot p.val => z^2) CharTwo.sq_injective) z
    change t^2=z at ht
    change Algebra.trace K (AdjoinRoot p.val) (c p*z)=0
    rw [← ht,pow_two,← mul_assoc]
    exact hzero t
  have hcyc := (polynomiallyCyclic_iff_primary_nonzero S g hcop E hE (E.symm w)).mpr hall
  rw [LinearEquiv.apply_symm_apply] at hcyc
  exact hcyc

/-- The canonical marker already constructed by finite symmetric Witt recovery is cyclic. -/
theorem canonicalMarker_polynomiallyCyclic [Finite V] (S : Module.End K V)
    (B : LinearMap.BilinForm K V) (hB : B.IsSymm) (hn : B.Nondegenerate)
    (hS : Mathproof.Meta.Problem18SpectralBlocks20260930.IsSelfAdjointFor B S)
    (hs : Squarefree S.charpoly) :
    PolynomiallyCyclic S (Problem18CharTwoMarkedWitt20260929.canonicalVector B hn hB) := by
  apply canonical_polynomiallyCyclic S B hB.isRefl hn hS hs
  intro x
  rw [hB.eq]
  exact (Problem18CharTwoMarkedWitt20260929.canonicalVector_diagonal B hn hB x).symm

end Mathproof.Problem18CharTwoCanonicalCyclic20260930
end
end

-- Module 176/1686: Mathproof.Meta.Problem18AlternatingClassification20260930
/-
Clean-room rewrite (2026-10-04); no third-party code.
-/
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Nondegenerate alternating bilinear forms

Over a field, a nondegenerate alternating form on a finite-dimensional space splits off a
hyperbolic plane; consequently the dimension is even and any two such forms of the same
dimension are isometric.
-/

namespace Mathproof.Problem18AlternatingClassification20260930

open Module

universe uK uV uW

section Helpers

variable {K : Type uK} [Field K]

/-- Bilinear expansion of a form on vectors of shape `a • e + b • f + u`, where `(e, f)` is a
hyperbolic pair and `u, v` are orthogonal to both `e` and `f`. -/
private theorem split_pairing_m0175 {M : Type*} [AddCommGroup M] [Module K M]
    (B : LinearMap.BilinForm K M) (halt : B.IsAlt) {e f u v : M} (hef : B e f = 1)
    (hu : B e u = 0 ∧ B f u = 0) (hv : B e v = 0 ∧ B f v = 0) (a b c d : K) :
    B (a • e + b • f + u) (c • e + d • f + v) = a * d - b * c + B u v := by
  have hee : B e e = 0 := halt.self_eq_zero e
  have hff : B f f = 0 := halt.self_eq_zero f
  have hfe : B f e = -1 := by rw [← halt.neg_eq, hef]
  have hue : B u e = 0 := by rw [← halt.neg_eq, hu.1, neg_zero]
  have huf : B u f = 0 := by rw [← halt.neg_eq, hu.2, neg_zero]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hee, hff, hef, hfe, hue, huf, hv.1, hv.2]
  ring

/-- Splitting off a hyperbolic plane from a nondegenerate alternating form. -/
private theorem hyperbolic_split {M : Type uV} [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] (B : LinearMap.BilinForm K M) (halt : B.IsAlt)
    (hB : B.Nondegenerate) (hpos : 0 < finrank K M) :
    ∃ (e f : M) (U : Submodule K M) (ψ : ((K × K) × U) ≃ₗ[K] M),
      B e f = 1 ∧
      (∀ p, ψ p = p.1.1 • e + p.1.2 • f + (p.2 : M)) ∧
      (∀ u : U, B e u = 0 ∧ B f u = 0) ∧
      (B.restrict U).IsAlt ∧ (B.restrict U).Nondegenerate ∧
      finrank K U + 2 = finrank K M := by
  obtain ⟨e, he⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := K) (M := M)).mp hpos
  have hex : ∃ f0, B e f0 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact he (hB.1 e hcon)
  obtain ⟨f0, hf0⟩ := hex
  set f : M := (B e f0)⁻¹ • f0 with hfdef
  have hef : B e f = 1 := by
    rw [hfdef, map_smul, smul_eq_mul, inv_mul_cancel₀ hf0]
  have hee : B e e = 0 := halt.self_eq_zero e
  have hff : B f f = 0 := halt.self_eq_zero f
  have hfe : B f e = -1 := by rw [← halt.neg_eq, hef]
  let U : Submodule K M := LinearMap.ker (B e) ⊓ LinearMap.ker (B f)
  have hmemU : ∀ v : M, v ∈ U ↔ B e v = 0 ∧ B f v = 0 := by
    intro v
    simp [U, Submodule.mem_inf, LinearMap.mem_ker]
  have hUorth : ∀ u : U, B e u = 0 ∧ B f u = 0 := fun u => (hmemU u).mp u.2
  let φ : ((K × K) × U) →ₗ[K] M :=
    { toFun := fun p => p.1.1 • e + p.1.2 • f + (p.2 : M)
      map_add' := by
        intro p q
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul]
        abel
      map_smul' := by
        intro c p
        simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, smul_eq_mul,
          RingHom.id_apply, smul_add, mul_smul] }
  have hφ : ∀ p, φ p = p.1.1 • e + p.1.2 • f + (p.2 : M) := fun _ => rfl
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨⟨a, b⟩, u⟩ h
    rw [hφ] at h
    obtain ⟨hu1, hu2⟩ := hUorth u
    have h1 := congrArg (B e) h
    have h2 := congrArg (B f) h
    simp only [map_add, map_smul, smul_eq_mul, hee, hef, hu1, map_zero] at h1
    simp only [map_add, map_smul, smul_eq_mul, hff, hfe, hu2, map_zero] at h2
    have hb : b = 0 := by simpa using h1
    have ha : a = 0 := by simpa using h2
    subst ha hb
    have hu0 : (u : M) = 0 := by simpa using h
    have : u = 0 := Subtype.ext hu0
    simp [this]
  have hsurj : Function.Surjective φ := by
    intro x
    refine ⟨((-B f x, B e x), ⟨x - (-B f x) • e - (B e x) • f, ?_⟩), ?_⟩
    · rw [hmemU]
      constructor
      · simp only [map_sub, map_smul, smul_eq_mul, hee, hef]
        ring
      · simp only [map_sub, map_smul, smul_eq_mul, hff, hfe]
        ring
    · rw [hφ]
      simp only
      abel
  let ψ : ((K × K) × U) ≃ₗ[K] M := LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩
  have hψ : ∀ p, ψ p = p.1.1 • e + p.1.2 • f + (p.2 : M) := fun _ => rfl
  have haltU : (B.restrict U).IsAlt := fun u => halt.self_eq_zero (u : M)
  have hnondegU : (B.restrict U).Nondegenerate := by
    refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft haltU.isRefl).mpr ?_
    intro u hu
    apply Subtype.ext
    apply hB.1
    intro y
    obtain ⟨⟨⟨a, b⟩, w⟩, rfl⟩ := ψ.surjective y
    rw [hψ]
    obtain ⟨hu1, hu2⟩ := hUorth u
    have hue : B u e = 0 := by rw [← halt.neg_eq, hu1, neg_zero]
    have huf : B u f = 0 := by rw [← halt.neg_eq, hu2, neg_zero]
    have huw : B u w = 0 := hu w
    simp only [map_add, map_smul, smul_eq_mul, hue, huf, huw, mul_zero, add_zero]
  have hdim : finrank K U + 2 = finrank K M := by
    have h := ψ.finrank_eq
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self] at h
    omega
  exact ⟨e, f, U, ψ, hef, hψ, hUorth, haltU, hnondegU, hdim⟩

private theorem even_aux (n : ℕ) :
    ∀ (M : Type uV) [AddCommGroup M] [Module K M] [FiniteDimensional K M]
      (B : LinearMap.BilinForm K M), B.IsAlt → B.Nondegenerate → finrank K M = n → Even n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro M _ _ _ B halt hB hn
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · exact h0 ▸ ⟨0, rfl⟩
    · obtain ⟨e, f, U, ψ, -, -, -, haltU, hnondegU, hdim⟩ :=
        hyperbolic_split B halt hB (hn ▸ hpos)
      have hlt : finrank K U < n := by omega
      have hev := ih (finrank K U) hlt U (B.restrict U) haltU hnondegU rfl
      rw [← hn, ← hdim]
      exact hev.add (by decide)

private theorem iso_aux (n : ℕ) :
    ∀ (M : Type uV) [AddCommGroup M] [Module K M] [FiniteDimensional K M]
      (N : Type uW) [AddCommGroup N] [Module K N] [FiniteDimensional K N]
      (B : LinearMap.BilinForm K M) (C : LinearMap.BilinForm K N),
      B.IsAlt → C.IsAlt → B.Nondegenerate → C.Nondegenerate →
      finrank K M = n → finrank K N = n →
      ∃ i : M ≃ₗ[K] N, ∀ x y, C (i x) (i y) = B x y := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro M _ _ _ N _ _ _ B C hB hC hBn hCn hM hN
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      refine ⟨LinearEquiv.ofFinrankEq M N (hM.trans hN.symm), fun x y => ?_⟩
      have : Subsingleton M := Module.finrank_zero_iff.mp hM
      rw [Subsingleton.elim x 0]
      simp
    · obtain ⟨e, f, U, ψ, hef, hψ, hUo, haltU, hnU, hdimU⟩ :=
        hyperbolic_split B hB hBn (hM ▸ hpos)
      obtain ⟨e', f', U', ψ', hef', hψ', hUo', haltU', hnU', hdimU'⟩ :=
        hyperbolic_split C hC hCn (hN ▸ hpos)
      have hlt : finrank K U < n := by omega
      obtain ⟨j, hj⟩ := ih (finrank K U) hlt U U' (B.restrict U) (C.restrict U')
        haltU haltU' hnU hnU' rfl (by omega)
      let i : M ≃ₗ[K] N :=
        ψ.symm.trans (((LinearEquiv.refl K (K × K)).prodCongr j).trans ψ')
      have hi : ∀ r, i (ψ r) = ψ' (r.1, j r.2) := by
        intro r
        simp [i]
      refine ⟨i, fun x y => ?_⟩
      obtain ⟨p, rfl⟩ := ψ.surjective x
      obtain ⟨q, rfl⟩ := ψ.surjective y
      rw [hi, hi, hψ', hψ', hψ, hψ,
        split_pairing_m0175 C hC hef' (hUo' _) (hUo' _),
        split_pairing_m0175 B hB hef (hUo _) (hUo _)]
      have := hj p.2 q.2
      change C (j p.2 : N) (j q.2 : N) = B p.2 q.2 at this
      simp only
      rw [this]

end Helpers

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

variable [FiniteDimensional K V]

/-- A nondegenerate alternating form lives on an even-dimensional space. -/
theorem even_finrank_of_nondegenerate_alt (B : LinearMap.BilinForm K V)
    (halt : B.IsAlt) (hB : B.Nondegenerate) : Even (finrank K V) :=
  even_aux (finrank K V) V B halt hB rfl

omit [FiniteDimensional K V] in
/-- On a sum `p + q` with `p ∈ P` and `q` orthogonal to `P`, a reflexive form splits. -/
theorem pairing_add_orthogonal (B : LinearMap.BilinForm K V) (hrefl : B.IsRefl)
    (P : Submodule K V) (x y : P × B.orthogonal P) :
    B ((x.1 : V) + x.2) ((y.1 : V) + y.2) =
      B (x.1 : V) (y.1 : V) + B (x.2 : V) (y.2 : V) := by
  have h12 : B (x.1 : V) (y.2 : V) = 0 :=
    (LinearMap.BilinForm.mem_orthogonal_iff.mp y.2.2) _ x.1.2
  have h21 : B (x.2 : V) (y.1 : V) = 0 :=
    hrefl _ _ ((LinearMap.BilinForm.mem_orthogonal_iff.mp x.2.2) _ y.1.2)
  simp only [map_add, LinearMap.add_apply, h12, h21, add_zero, zero_add]

variable {W : Type*} [AddCommGroup W] [Module K W]

/-- Nondegenerate alternating forms of the same finite dimension are isometric. -/
theorem alternating_isometry_of_finrank_eq [FiniteDimensional K W]
    (B : LinearMap.BilinForm K V) (C : LinearMap.BilinForm K W)
    (hB : B.IsAlt) (hC : C.IsAlt) (hBn : B.Nondegenerate) (hCn : C.Nondegenerate)
    (hdim : finrank K V = finrank K W) :
    ∃ i : V ≃ₗ[K] W, ∀ x y, C (i x) (i y) = B x y :=
  iso_aux (finrank K V) V W B C hB hC hBn hCn rfl hdim.symm

end Mathproof.Problem18AlternatingClassification20260930
end

-- Module 177/1686: Mathproof.Meta.Problem18CharTwoNonalternating20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18CharTwoNonalternating20260930
open Module
open Problem18CharTwoMarkedWitt20260929
variable {K V : Type*} [Field K] [Fintype K] [CharP K 2]
  [AddCommGroup V] [Module K V] [Finite V] [FiniteDimensional K V]

theorem canonical_ne_zero (B : LinearMap.BilinForm K V) (hB : B.IsSymm)
    (hn : B.Nondegenerate) (hna : ¬B.IsAlt) : canonicalVector B hn hB≠0 := by
  intro he
  apply hna
  intro x
  rw [canonicalVector_diagonal B hn hB,he,map_zero,zero_pow (by decide : 2≠0)]

theorem exists_unit (B : LinearMap.BilinForm K V) (hB : B.IsSymm)
    (hn : B.Nondegenerate) (hna : ¬B.IsAlt) : ∃ x,B x x=1 := by
  let e := canonicalVector B hn hB
  have he : e≠0 := canonical_ne_zero B hB hn hna
  have hf : B e≠0 := by
    intro hh
    apply he
    apply hn.1
    intro x
    rw [hh]
    rfl
  obtain ⟨x,hx⟩ := LinearMap.surjective hf (1:K)
  refine ⟨x,?_⟩
  rw [canonicalVector_diagonal B hn hB,hB.eq x e,hx,one_pow]

/-- A nonzero kernel direction supplies an actual unit vector distinct from the marker. -/
theorem exists_unit_ne_canonical (B : LinearMap.BilinForm K V) (hB : B.IsSymm)
    (hn : B.Nondegenerate) (hna : ¬B.IsAlt) (hd : 2≤finrank K V) :
    ∃ x,B x x=1 ∧ x≠canonicalVector B hn hB := by
  classical
  let e := canonicalVector B hn hB
  have he : e≠0 := canonical_ne_zero B hB hn hna
  have hf : B e≠0 := by
    intro hh
    apply he
    apply hn.1
    intro x
    rw [hh]
    rfl
  have hdim := Module.Dual.finrank_ker_add_one_of_ne_zero hf
  have hpos : 0<finrank K (LinearMap.ker (B e)) := by omega
  letI : Nontrivial (LinearMap.ker (B e)) := finrank_pos_iff.mp hpos
  obtain ⟨u,hu⟩ := exists_ne (0 : LinearMap.ker (B e))
  obtain ⟨x,hx⟩ := LinearMap.surjective hf (1:K)
  have unit_of_pair (z : V) (hz : B e z=1) : B z z=1 := by
    rw [canonicalVector_diagonal B hn hB,hB.eq z e,hz,one_pow]
  by_cases hxe : x=e
  · refine ⟨x+u,unit_of_pair _ ?_,?_⟩
    · rw [map_add,LinearMap.mem_ker.mp u.property,hx,add_zero]
    · intro hh
      apply hu
      apply Subtype.ext
      change (u:V)=0
      have hz : x+(u:V)=x := hh.trans hxe.symm
      exact add_left_cancel (hz.trans (add_zero x).symm)
  · exact ⟨x,unit_of_pair x hx,hxe⟩

/-- Removing a unit vector other than the canonical marker preserves nonalternation. -/
theorem unit_complement_nonalternating (B : LinearMap.BilinForm K V) (hB : B.IsSymm)
    (hn : B.Nondegenerate) (x : V) (hx : B x x=1)
    (hne : x≠canonicalVector B hn hB) :
    ¬(B.restrict (B.orthogonal (K ∙ x))).IsAlt := by
  let e := canonicalVector B hn hB
  have hxe : B x e=1 := by
    apply CharTwo.sq_injective
    change (B x (canonicalVector B hn hB))^2=1^2
    rw [← canonicalVector_diagonal B hn hB,hx,one_pow]
  have hx0 : B x x≠0 := by rw [hx]; exact one_ne_zero
  have hreg := LinearMap.BilinForm.restrict_nondegenerate_orthogonal_spanSingleton B hn hB.isRefl hx0
  have hzmem : e-x∈B.orthogonal (K ∙ x) := by
    intro y hy
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,map_sub,hxe,hx,sub_self,mul_zero]
  let z : B.orthogonal (K ∙ x) := ⟨e-x,hzmem⟩
  intro halt
  have hz : z=0 := by
    apply hreg.2
    intro u
    have hu : B (u:V) e=0 := by
      apply sq_eq_zero_iff.mp
      rw [← canonicalVector_diagonal B hn hB]
      exact halt u
    have hux : B (u:V) x=0 := hB.isRefl _ _ (u.property x (Submodule.mem_span_singleton_self x))
    change B (u:V) (e-x)=0
    rw [map_sub,hu,hux,sub_self]
  apply hne
  have hh : e-x=0 := congrArg (fun u : B.orthogonal (K ∙ x) => (u:V)) hz
  exact (sub_eq_zero.mp hh).symm

theorem exists_good_unit (D : LinearMap.BilinForm K V) (hs : D.IsSymm)
    (hn : D.Nondegenerate) (ha : ¬D.IsAlt) :
    ∃ x,D x x=1 ∧ (2≤finrank K V → x≠canonicalVector D hn hs) := by
  by_cases ht : 2≤finrank K V
  · obtain ⟨x,hx,he⟩ := exists_unit_ne_canonical D hs hn ha ht
    exact ⟨x,hx,fun _ => he⟩
  · obtain ⟨x,hx⟩ := exists_unit D hs hn ha
    exact ⟨x,hx,fun hh => (ht hh).elim⟩

variable {W : Type*} [AddCommGroup W] [Module K W] [Finite W] [FiniteDimensional K W]

theorem unit_lines_isometric (B : LinearMap.BilinForm K V) (C : LinearMap.BilinForm K W)
    (x : V) (y : W) (hx : B x x=1) (hy : C y y=1) :
    ∃ i : (K ∙ x) ≃ₗ[K] (K ∙ y),∀ a b,C (i a:W) (i b:W)=B (a:V) (b:V) := by
  have hx0 : x≠0 := by intro hh; simpa [hh] using hx
  have hy0 : y≠0 := by intro hh; simpa [hh] using hy
  let eV := LinearEquiv.toSpanNonzeroSingleton K V x hx0
  let eW := LinearEquiv.toSpanNonzeroSingleton K W y hy0
  refine ⟨eV.symm.trans eW,?_⟩
  intro a b
  obtain ⟨a,rfl⟩ := eV.surjective a
  obtain ⟨b,rfl⟩ := eV.surjective b
  simp only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  change C (a • y) (b • y)=B (a • x) (b • x)
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,hx,hy]

/-- Complete actual classification of nonalternating nonsingular symmetric forms
in characteristic two, over every finite field. -/
theorem nonalternating_isometry_of_finrank_eq
    (B : LinearMap.BilinForm K V) (C : LinearMap.BilinForm K W)
    (hB : B.IsSymm) (hC : C.IsSymm) (hnB : B.Nondegenerate) (hnC : C.Nondegenerate)
    (haB : ¬B.IsAlt) (haC : ¬C.IsAlt) (hdim : finrank K V=finrank K W) :
    ∃ i : V ≃ₗ[K] W,∀ x y,C (i x) (i y)=B x y := by
  classical
  generalize hd : finrank K V=d
  induction d using Nat.strong_induction_on generalizing V W with
  | ind d ih =>
    by_cases hd0 : d=0
    · letI : Subsingleton V := finrank_zero_iff.mp (hd.trans hd0)
      letI : Subsingleton W := finrank_zero_iff.mp (hdim.symm.trans (hd.trans hd0))
      exact ⟨LinearEquiv.ofSubsingleton V W,by intro x y; have hx : x=0 := Subsingleton.elim _ _; simp [hx]⟩
    obtain ⟨x,hx,hxe⟩ := exists_good_unit B hB hnB haB
    obtain ⟨y,hy,hye⟩ := exists_good_unit C hC hnC haC
    have hx0 : x≠0 := by intro hh; simpa [hh] using hx
    have hy0 : y≠0 := by intro hh; simpa [hh] using hy
    have hxB : B x x≠0 := by rw [hx]; exact one_ne_zero
    have hyC : C y y≠0 := by rw [hy]; exact one_ne_zero
    let P := K ∙ x
    let Q := B.orthogonal P
    let P' := K ∙ y
    let Q' := C.orthogonal P'
    have hcV : IsCompl P Q := LinearMap.BilinForm.isCompl_span_singleton_orthogonal hxB
    have hcW : IsCompl P' Q' := LinearMap.BilinForm.isCompl_span_singleton_orthogonal hyC
    have hqV : finrank K Q+1=finrank K V := by
      have hh := Submodule.finrank_add_eq_of_isCompl hcV
      have hp : finrank K P=1 := finrank_span_singleton hx0
      omega
    have hqW : finrank K Q'+1=finrank K W := by
      have hh := Submodule.finrank_add_eq_of_isCompl hcW
      have hp : finrank K P'=1 := finrank_span_singleton hy0
      omega
    have hnQ : (B.restrict Q).Nondegenerate :=
      LinearMap.BilinForm.restrict_nondegenerate_orthogonal_spanSingleton B hnB hB.isRefl hxB
    have hnQ' : (C.restrict Q').Nondegenerate :=
      LinearMap.BilinForm.restrict_nondegenerate_orthogonal_spanSingleton C hnC hC.isRefl hyC
    have hdQQ : finrank K Q=finrank K Q' := by omega
    have hlt : finrank K Q<d := by omega
    have hj : ∃ j : Q ≃ₗ[K] Q',∀ u v,C (j u:W) (j v:W)=B (u:V) (v:V) := by
      by_cases hq0 : finrank K Q=0
      · letI : Subsingleton Q := finrank_zero_iff.mp hq0
        letI : Subsingleton Q' := finrank_zero_iff.mp (hdQQ.symm.trans hq0)
        refine ⟨LinearEquiv.ofSubsingleton Q Q',?_⟩
        intro u v
        have hu : u=0 := Subsingleton.elim _ _
        simp [hu]
      · have haQ : ¬(B.restrict Q).IsAlt := unit_complement_nonalternating B hB hnB x hx (hxe (by omega))
        have haQ' : ¬(C.restrict Q').IsAlt := unit_complement_nonalternating C hC hnC y hy (hye (by omega))
        exact ih (finrank K Q) hlt (B.restrict Q) (C.restrict Q')
          (hB.restrict Q) (hC.restrict Q') hnQ hnQ' haQ haQ' hdQQ rfl
    obtain ⟨j,hj⟩ := hj
    obtain ⟨i,hi⟩ := unit_lines_isometric B C x y hx hy
    let v : (P×Q) ≃ₗ[K] V := Submodule.prodEquivOfIsCompl P Q hcV
    let w : (P'×Q') ≃ₗ[K] W := Submodule.prodEquivOfIsCompl P' Q' hcW
    refine ⟨v.symm.trans ((i.prodCongr j).trans w),?_⟩
    intro a b
    obtain ⟨a,rfl⟩ := v.surjective a
    obtain ⟨b,rfl⟩ := v.surjective b
    simp only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,LinearEquiv.prodCongr_apply]
    change C ((i a.1:W)+j a.2) ((i b.1:W)+j b.2)=B ((a.1:V)+a.2) ((b.1:V)+b.2)
    rw [Mathproof.Problem18AlternatingClassification20260930.pairing_add_orthogonal C hC.isRefl P' (i a.1,j a.2) (i b.1,j b.2),
      Mathproof.Problem18AlternatingClassification20260930.pairing_add_orthogonal B hB.isRefl P a b]
    exact congrArg₂ (·+·) (hi a.1 b.1) (hj a.2 b.2)

end Mathproof.Problem18CharTwoNonalternating20260930
end
end

-- Module 178/1686: Mathproof.Meta.Problem18OddSphereCard20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18OddSphereCard20260930
noncomputable section
open Classical
open scoped BigOperators
variable {K : Type*} [Field K] [Fintype K]

/-- Exact square-root fiber count from the actual finite-field quadratic character. -/
theorem square_fiber_card (hodd : ringChar K ≠ 2) (t : K) :
    (Nat.card {x : K // x^2=t} : ℤ)=quadraticChar K t+1 := by
  simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype,Set.toFinset_ofPred] using
    quadraticChar_card_sqrts hodd t

noncomputable def hyperbolaEquivUnits (t : K) (ht : t ≠ 0) :
    {uv : K × K // uv.1*uv.2=t} ≃ Kˣ where
  toFun uv := Units.mk0 uv.val.1 (by
    intro h; apply ht; rw [← uv.property,h,zero_mul])
  invFun u := ⟨(u.val,t/u.val),by
    dsimp
    rw [mul_div_cancel₀ _ u.ne_zero]⟩
  left_inv uv := by
    apply Subtype.ext
    change ((uv.val.1,t/uv.val.1) : K × K)=uv.val
    apply Prod.ext
    · rfl
    · apply (div_eq_iff (by
        intro h; apply ht; rw [← uv.property,h,zero_mul])).mpr
      exact ((mul_comm uv.val.2 uv.val.1).trans uv.property).symm
  right_inv u := by apply Units.ext; rfl

/-- The change of variables uses only the proved invertibility of two. -/
noncomputable def differenceSquareEquiv (hodd : ringChar K ≠ 2) (t : K) :
    {xy : K × K // xy.1^2-xy.2^2=t} ≃
      {uv : K × K // uv.1*uv.2=t} where
  toFun xy := ⟨(xy.val.1+xy.val.2,xy.val.1-xy.val.2),by
    dsimp
    calc _ = xy.val.1^2-xy.val.2^2 := by ring
         _ = t := xy.property⟩
  invFun uv := ⟨((uv.val.1+uv.val.2)/2,(uv.val.1-uv.val.2)/2),by
    dsimp
    have h2 := Ring.two_ne_zero hodd
    calc _ = uv.val.1*uv.val.2 := by field_simp; ring
         _ = t := uv.property⟩
  left_inv xy := by
    have h2 := Ring.two_ne_zero hodd
    apply Subtype.ext
    apply Prod.ext <;> dsimp <;> field_simp <;> ring
  right_inv uv := by
    have h2 := Ring.two_ne_zero hodd
    apply Subtype.ext
    apply Prod.ext <;> dsimp <;> field_simp <;> ring

noncomputable def differenceSquareFiberEquiv (t : K) :
    {xy : K × K // xy.1^2-xy.2^2=t} ≃
      Σ x : K,{y : K // y^2=x^2-t} where
  toFun xy := ⟨xy.val.1,⟨xy.val.2,by linear_combination -xy.property⟩⟩
  invFun xy := ⟨(xy.1,xy.2.val),by linear_combination -xy.2.property⟩
  left_inv xy := rfl
  right_inv xy := rfl

/-- The basic quadratic character correlation is proved by counting a hyperbola. -/
theorem quadratic_difference_sum (hodd : ringChar K ≠ 2) (t : K) (ht : t ≠ 0) :
    (∑ x : K,quadraticChar K (x^2-t)) = -1 := by
  have hc : Nat.card {xy : K × K // xy.1^2-xy.2^2=t}=Nat.card K-1 := by
    rw [Nat.card_congr (differenceSquareEquiv hodd t),
      Nat.card_congr (hyperbolaEquivUnits t ht),Nat.card_eq_fintype_card,
      Fintype.card_units,Nat.card_eq_fintype_card]
  have hf : (Nat.card {xy : K × K // xy.1^2-xy.2^2=t} : ℤ)=
      (∑ x : K,quadraticChar K (x^2-t))+Nat.card K := by
    rw [Nat.card_congr (differenceSquareFiberEquiv t),Nat.card_sigma,Nat.cast_sum]
    simp_rw [square_fiber_card hodd]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,Nat.card_eq_fintype_card]
  rw [hc,Nat.cast_sub (by exact Nat.one_le_of_lt (Nat.card_pos (α := K)))] at hf
  push_cast at hf
  linarith

end
end Mathproof.Problem18OddSphereCard20260930
end

-- Module 179/1686: Mathproof.Meta.Problem18WeightedOddSphereCard20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18WeightedOddSphereCard20260930
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open scoped BigOperators
open Mathproof.Problem18OddSphereCard20260930
variable {K : Type*} [Field K] [Fintype K]

/-- Scaling by the coefficient turns a weighted square fiber into an ordinary square fiber. -/
noncomputable def weightedSquareEquiv (a t : K) (ha : a ≠ 0) :
    {x : K // a*x^2=t} ≃ {y : K // y^2=a*t} where
  toFun x := ⟨a*x.val,by linear_combination a*x.property⟩
  invFun y := ⟨y.val/a,by
    calc a*(y.val/a)^2=y.val^2/a := by field_simp <;> ring
         _ = t := (div_eq_iff ha).mpr (y.property.trans (mul_comm a t))⟩
  left_inv x := by apply Subtype.ext; dsimp; field_simp
  right_inv y := by apply Subtype.ext; dsimp; field_simp

theorem weighted_square_card (hodd : ringChar K ≠ 2) (a t : K) (ha : a ≠ 0) :
    (Nat.card {x : K // a*x^2=t} : ℤ)=quadraticChar K (a*t)+1 := by
  rw [Nat.card_congr (weightedSquareEquiv a t ha),square_fiber_card hodd]

noncomputable def weightedBinaryFiberEquiv (a b t : K) (hb : b ≠ 0) :
    {xy : K × K // a*xy.1^2+b*xy.2^2=t} ≃
      Σ x : K,{z : K // z^2=b*t-a*b*x^2} where
  toFun xy := ⟨xy.val.1,⟨b*xy.val.2,by
    linear_combination b*xy.property⟩⟩
  invFun xz := ⟨(xz.1,xz.2.val/b),by
    dsimp
    apply mul_left_cancel₀ hb
    calc b*(a*xz.1^2+b*(xz.2.val/b)^2)=a*b*xz.1^2+xz.2.val^2 := by field_simp <;> ring
         _ = b*t := by linear_combination xz.2.property⟩
  left_inv xy := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · dsimp; field_simp
  right_inv xz := by
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      apply Subtype.ext
      dsimp
      field_simp

private theorem quadratic_difference_sum_all (hodd : ringChar K ≠ 2) (t : K) :
    (∑ x : K,quadraticChar K (x^2-t)) = -1+Nat.card K*(if t=0 then 1 else 0) := by
  by_cases ht : t=0
  · subst t
    have hq (x : K) : quadraticChar K (x^2-0)=if x=0 then 0 else 1 := by
      by_cases hx : x=0
      · simp [hx]
      · simp [hx,quadraticChar_sq_one' hx]
    simp_rw [hq]
    simp only [Finset.sum_ite,Finset.sum_const_zero,zero_add,Finset.sum_const,
      nsmul_eq_mul,mul_one,if_true]
    have hf : (Finset.univ.filter fun x : K => ¬x=0).card=Fintype.card K-1 := by
      have he : (Finset.univ.filter fun x : K => ¬x=0)=Finset.univ.erase 0 := by
        ext x; simp [and_comm]
      rw [he,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
    rw [hf,Nat.cast_sub (by exact Fintype.card_pos),← Nat.card_eq_fintype_card]
    push_cast
    ring
  · rw [quadratic_difference_sum hodd t ht,if_neg ht]
    ring

/-- Every nonsingular binary diagonal form is counted, including its zero fiber. -/
theorem weighted_binary_card (hodd : ringChar K ≠ 2) (a b t : K)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (Nat.card {xy : K × K // a*xy.1^2+b*xy.2^2=t} : ℤ)=
      Nat.card K-quadraticChar K (-a*b)+
        quadraticChar K (-a*b)*Nat.card K*(if t=0 then 1 else 0) := by
  rw [Nat.card_congr (weightedBinaryFiberEquiv a b t hb),Nat.card_sigma,Nat.cast_sum]
  simp_rw [square_fiber_card hodd]
  rw [Finset.sum_add_distrib]
  have he (x : K) : quadraticChar K (b*t-a*b*x^2)=
      quadraticChar K (-a*b)*quadraticChar K (x^2-t/a) := by
    rw [← map_mul]
    congr 1
    field_simp
    ring
  simp_rw [he]
  rw [← Finset.mul_sum,quadratic_difference_sum_all hodd]
  simp only [div_eq_zero_iff,ha,or_false,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,mul_one,← Nat.card_eq_fintype_card]
  ring

def weightedSum {n : ℕ} (a v : Fin n → K) : K := ∑ i,a i*(v i)^2
noncomputable def weightedCount {n : ℕ} (a : Fin n → K) (t : K) : ℤ :=
  Nat.card {v : Fin n → K // weightedSum a v=t}

noncomputable def weightedTwoStepEquiv {n : ℕ} (a : Fin (n+2) → K) (t : K) :
    {v : Fin (n+2) → K // weightedSum a v=t} ≃
      Σ v : Fin n → K,{xy : K × K // a 0*xy.1^2+a 1*xy.2^2=
        t-weightedSum (Fin.tail (Fin.tail a)) v} where
  toFun v := ⟨Fin.tail (Fin.tail v.val),⟨(v.val 0,v.val 1),by
    have h:=v.property
    simp only [weightedSum,Fin.sum_univ_succ] at h
    change a 0*(v.val 0)^2+a 1*(v.val 1)^2=
      t-∑ i : Fin n,a i.succ.succ*(v.val i.succ.succ)^2
    have hi : (1 : Fin (n+2))=Fin.succ (0 : Fin (n+1)) := by ext; simp
    rw [hi]
    linear_combination h⟩⟩
  invFun v := ⟨Fin.cons v.2.val.1 (Fin.cons v.2.val.2 v.1),by
    simp only [weightedSum,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
    have h:=v.2.property
    change a 0*(v.2.val.1)^2+a 1*(v.2.val.2)^2=
      t-∑ i : Fin n,a i.succ.succ*(v.1 i)^2 at h
    have hi : (1 : Fin (n+2))=Fin.succ (0 : Fin (n+1)) := by ext; simp
    simp only [hi] at h
    linear_combination h⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i <;> rfl
  right_inv v := by cases v; rfl

/-- Exact recurrence preserving the actual diagonal coefficients and determinant class. -/
theorem weightedCount_add_two (hodd : ringChar K ≠ 2) {n : ℕ}
    (a : Fin (n+2) → K) (ha : ∀ i,a i ≠ 0) (t : K) :
    weightedCount a t=(Nat.card K-quadraticChar K (-a 0*a 1))*(Nat.card K:ℤ)^n+
      quadraticChar K (-a 0*a 1)*Nat.card K*
        weightedCount (Fin.tail (Fin.tail a)) t := by
  unfold weightedCount
  rw [Nat.card_congr (weightedTwoStepEquiv a t),Nat.card_sigma,Nat.cast_sum]
  simp_rw [weighted_binary_card hodd (a 0) (a 1) _ (ha 0) (ha 1)]
  have he (v : Fin n → K) : (t-weightedSum (Fin.tail (Fin.tail a)) v=0) ↔
      weightedSum (Fin.tail (Fin.tail a)) v=t := by rw [sub_eq_zero,eq_comm]
  simp_rw [he]
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  have hs : (∑ v : Fin n → K,if weightedSum (Fin.tail (Fin.tail a)) v=t then (1:ℤ) else 0)=
      Nat.card {v : Fin n → K // weightedSum (Fin.tail (Fin.tail a)) v=t} := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    simp only [Finset.sum_boole]
  rw [hs]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fun,
    Fintype.card_fin,Nat.cast_pow]
  simp only [Nat.card_eq_fintype_card]
  ring

def discriminant {n : ℕ} (a : Fin n → K) : K := (-1:K)^(n/2)*∏ i,a i

theorem discriminant_add_two {n : ℕ} (a : Fin (n+2) → K) :
    discriminant a=(-a 0*a 1)*discriminant (Fin.tail (Fin.tail a)) := by
  unfold discriminant
  rw [show (n+2)/2=n/2+1 by omega,pow_succ]
  simp only [Fin.prod_univ_succ]
  have hi : (1 : Fin (n+2))=Fin.succ (0 : Fin (n+1)) := by ext; simp
  rw [hi]
  change (-1:K)^(n/2)*(-1)*(a 0*(a (Fin.succ 0)*(∏ i : Fin n,a i.succ.succ))) =
    (-a 0*a (Fin.succ 0))*((-1:K)^(n/2)*(∏ i : Fin n,a i.succ.succ))
  ring

@[simp] theorem weightedCount_zero (a : Fin 0 → K) (t : K) :
    weightedCount a t=if t=0 then 1 else 0 := by
  unfold weightedCount weightedSum
  by_cases ht : t=0
  · subst t; simp
  · simp [ht,eq_comm]

theorem weightedCount_one (hodd : ringChar K ≠ 2) (a : Fin 1 → K)
    (ha : a 0 ≠ 0) (t : K) : weightedCount a t=quadraticChar K (a 0*t)+1 := by
  have e : {v : Fin 1 → K // weightedSum a v=t} ≃ {x : K // a 0*x^2=t} :=
    Equiv.subtypeEquiv (Equiv.funUnique (Fin 1) K) (by
      intro v
      simp [weightedSum,Equiv.funUnique,Equiv.piUnique])
  unfold weightedCount
  rw [Nat.card_congr e,weighted_square_card hodd _ _ ha]

private theorem discriminant_char {n : ℕ} (a : Fin (n+2) → K) (t : K) :
    quadraticChar K (discriminant a*t)=
      quadraticChar K (-a 0*a 1)*quadraticChar K (discriminant (Fin.tail (Fin.tail a))*t) := by
  rw [discriminant_add_two,← map_mul]
  congr 1
  ring

/-- Odd-dimensional sphere count for every nondegenerate diagonal form and every target. -/
theorem weighted_odd_count (hodd : ringChar K ≠ 2) (m : ℕ)
    (a : Fin (2*m+1) → K) (ha : ∀ i,a i ≠ 0) (t : K) :
    weightedCount a t=(Nat.card K:ℤ)^(2*m)+
      quadraticChar K (discriminant a*t)*(Nat.card K:ℤ)^m := by
  induction m with
  | zero =>
    rw [weightedCount_one hodd a (ha 0)]
    simp [discriminant,Fin.prod_univ_succ,add_comm]
  | succ m ih =>
    revert a
    rw [show 2*(m+1)+1=(2*m+1)+2 by omega]
    intro a ha
    rw [weightedCount_add_two hodd a ha,
      ih (Fin.tail (Fin.tail a)) (fun i => ha i.succ.succ),discriminant_char a t]
    rw [show 2*(m+1)=2*m+2 by omega]
    simp only [pow_add,pow_succ]
    ring

/-- Even-dimensional sphere count retaining the determinant class and zero fiber. -/
theorem weighted_even_count (hodd : ringChar K ≠ 2) (m : ℕ)
    (a : Fin (2*m+2) → K) (ha : ∀ i,a i ≠ 0) (t : K) :
    weightedCount a t=(Nat.card K:ℤ)^(2*m+1)+
      quadraticChar K (discriminant a)*(Nat.card K:ℤ)^m*
        ((Nat.card K:ℤ)*(if t=0 then 1 else 0)-1) := by
  induction m with
  | zero =>
    rw [weightedCount_add_two hodd a ha,weightedCount_zero]
    simp only [Nat.mul_zero,zero_add,pow_zero,pow_one,mul_one]
    have hd : discriminant a=-a 0*a 1 := by
      simp [discriminant,Fin.prod_univ_succ]
    rw [hd]
    ring
  | succ m ih =>
    revert a
    rw [show 2*(m+1)+2=(2*m+2)+2 by omega]
    intro a ha
    have hc : quadraticChar K (discriminant a)=quadraticChar K (-a 0*a 1)*
        quadraticChar K (discriminant (Fin.tail (Fin.tail a))) := by
      rw [discriminant_add_two a,map_mul]
    rw [weightedCount_add_two hodd a ha,
      ih (Fin.tail (Fin.tail a)) (fun i => ha i.succ.succ),hc]
    rw [show 2*(m+1)=2*m+2 by omega]
    simp only [pow_add,pow_succ]
    ring

end
end Mathproof.Problem18WeightedOddSphereCard20260930
end

-- Module 180/1686: Mathproof.Meta.Problem18FormEmbeddingFiber20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
noncomputable section
namespace Mathproof.Problem18FormEmbeddingFiber20260930

variable {K V W : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable (σ : K ≃+* K)

abbrev Form (V : Type*) [AddCommGroup V] [Module K V] :=
  V →ₛₗ[σ.toRingHom] V →ₗ[K] K

abbrev Isometries (B : Form σ V) :=
  {T : V ≃ₗ[K] V // ∀ x y,B (T x) (T y)=B x y}

noncomputable def sumForm (B : Form σ V) (C : Form σ W) : Form σ (V × W) :=
  (B.comp (LinearMap.fst K V W)).compl₂ (LinearMap.fst K V W) +
    (C.comp (LinearMap.snd K V W)).compl₂ (LinearMap.snd K V W)

@[simp] theorem sumForm_apply (B : Form σ V) (C : Form σ W) (x y : V × W) :
    sumForm σ B C x y=B x.1 y.1+C x.2 y.2 := rfl

abbrev FixedLeft (B : Form σ V) (C : Form σ W) :=
  {Q : Isometries σ (sumForm σ B C) // ∀ x,Q.val (x,0)=(x,0)}

set_option backward.isDefEq.respectTransparency false in
/-- An isometry fixing a regular summand cannot mix its orthogonal complement into that summand. -/
theorem fixedLeft_first_zero (B : Form σ V) (C : Form σ W)
    (hB : B.SeparatingRight) (Q : FixedLeft σ B C) (w : W) :
    (Q.val.val (0,w)).1=0 := by
  apply hB
  intro x
  have h := Q.val.property (x,0) (0,w)
  rw [Q.property] at h
  simpa [sumForm_apply] using h

noncomputable def complementMap (B : Form σ V) (C : Form σ W)
    (Q : FixedLeft σ B C) : W →ₗ[K] W :=
  (LinearMap.snd K V W).comp (Q.val.val.toLinearMap.comp (LinearMap.inr K V W))

theorem fixedLeft_formula (B : Form σ V) (C : Form σ W)
    (hB : B.SeparatingRight) (Q : FixedLeft σ B C) (x : V) (w : W) :
    Q.val.val (x,w)=(x,complementMap σ B C Q w) := by
  have hz : Q.val.val (0,w)=(0,complementMap σ B C Q w) :=
    Prod.ext (fixedLeft_first_zero σ B C hB Q w) rfl
  have h := Q.val.val.map_add (x,0) (0,w)
  simpa only [Prod.mk_add_mk,add_zero,zero_add,Q.property,hz] using h

theorem complementMap_bijective (B : Form σ V) (C : Form σ W)
    (hB : B.SeparatingRight) (Q : FixedLeft σ B C) :
    Function.Bijective (complementMap σ B C Q) := by
  constructor
  · intro x y h
    have he : Q.val.val (0,x)=Q.val.val (0,y) := by
      rw [fixedLeft_formula σ B C hB,fixedLeft_formula σ B C hB,h]
    exact congrArg Prod.snd (Q.val.val.injective he)
  · intro y
    obtain ⟨⟨x,w⟩,h⟩ := Q.val.val.surjective (0,y)
    rw [fixedLeft_formula σ B C hB] at h
    exact ⟨w,congrArg Prod.snd h⟩

noncomputable def complementIsometry (B : Form σ V) (C : Form σ W)
    (hB : B.SeparatingRight) (Q : FixedLeft σ B C) : Isometries σ C :=
  ⟨LinearEquiv.ofBijective (complementMap σ B C Q) (complementMap_bijective σ B C hB Q),by
    intro x y
    have h := Q.val.property (0,x) (0,y)
    rw [fixedLeft_formula σ B C hB,fixedLeft_formula σ B C hB] at h
    simpa [sumForm_apply] using h⟩

noncomputable def extendComplement (B : Form σ V) (C : Form σ W)
    (D : Isometries σ C) : FixedLeft σ B C :=
  ⟨⟨(LinearEquiv.refl K V).prodCongr D.val,by
    intro x y
    change B x.1 y.1+C (D.val x.2) (D.val y.2)=B x.1 y.1+C x.2 y.2
    rw [D.property]⟩,by intro x; ext <;> simp⟩

/-- Exact stabilizer equivalence, including arbitrary alternating complements in characteristic two. -/
noncomputable def fixedLeftEquiv (B : Form σ V) (C : Form σ W)
    (hB : B.SeparatingRight) : FixedLeft σ B C ≃ Isometries σ C where
  toFun := complementIsometry σ B C hB
  invFun := extendComplement σ B C
  left_inv Q := by
    apply Subtype.ext
    apply Subtype.ext
    apply LinearEquiv.ext
    rintro ⟨x,w⟩
    exact (fixedLeft_formula σ B C hB Q x w).symm
  right_inv D := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    rfl

/-- The pointwise stabilizer cardinal is the genuine complement isometry cardinal. -/
theorem fixedLeft_card (B : Form σ V) (C : Form σ W) (hB : B.SeparatingRight) :
    Nat.card (FixedLeft σ B C)=Nat.card (Isometries σ C) :=
  Nat.card_congr (fixedLeftEquiv σ B C hB)

/-- Composition with an actual ambient isometry is a bijection of actual isometries. -/
noncomputable def isometryLeftEquiv (B : Form σ V) (P : Isometries σ B) :
    Isometries σ B ≃ Isometries σ B where
  toFun Q := ⟨Q.val.trans P.val,by intro x y; exact (P.property _ _).trans (Q.property x y)⟩
  invFun Q := ⟨Q.val.trans P.val.symm,by
    intro x y
    have h := P.property (P.val.symm (Q.val x)) (P.val.symm (Q.val y))
    rw [P.val.apply_symm_apply,P.val.apply_symm_apply] at h
    exact h.symm.trans (Q.property x y)⟩
  left_inv Q := by apply Subtype.ext; apply LinearEquiv.ext; intro x; exact P.val.symm_apply_apply _
  right_inv Q := by apply Subtype.ext; apply LinearEquiv.ext; intro x; exact P.val.apply_symm_apply _

noncomputable def restriction (B : Form σ V) (C : Form σ W)
    (Q : Isometries σ (sumForm σ B C)) : V →ₗ[K] V × W :=
  Q.val.toLinearMap.comp (LinearMap.inl K V W)

/-- Every fiber of an actual ambient isometry's restriction has the complement isometry cardinal. -/
noncomputable def restrictionFiberEquiv (B : Form σ V) (C : Form σ W)
    (hB : B.SeparatingRight) (P : Isometries σ (sumForm σ B C)) :
    {Q : Isometries σ (sumForm σ B C) // restriction σ B C Q=restriction σ B C P} ≃
      Isometries σ C := by
  let e : FixedLeft σ B C ≃
      {Q : Isometries σ (sumForm σ B C) // restriction σ B C Q=restriction σ B C P} :=
    (isometryLeftEquiv σ (sumForm σ B C) P).subtypeEquiv (fun Q => by
      constructor
      · intro h
        apply LinearMap.ext
        intro x
        change P.val (Q.val (x,0))=P.val (x,0)
        rw [h]
      · intro h x
        apply P.val.injective
        exact LinearMap.congr_fun h x)
  exact e.symm.trans (fixedLeftEquiv σ B C hB)

abbrev EmbeddingOrbit (B : Form σ V) (C : Form σ W) :=
  Set.range (restriction σ B C)

noncomputable def restrictionToOrbit (B : Form σ V) (C : Form σ W)
    (Q : Isometries σ (sumForm σ B C)) : EmbeddingOrbit σ B C :=
  ⟨restriction σ B C Q,⟨Q,rfl⟩⟩

noncomputable def orbitFiberEquiv (B : Form σ V) (C : Form σ W)
    (hB : B.SeparatingRight) (f : EmbeddingOrbit σ B C) :
    {Q : Isometries σ (sumForm σ B C) // restrictionToOrbit σ B C Q=f} ≃
      Isometries σ C := by
  let P := Classical.choose f.property
  have hP : restriction σ B C P=f.val := Classical.choose_spec f.property
  let e : {Q : Isometries σ (sumForm σ B C) // restrictionToOrbit σ B C Q=f} ≃
      {Q : Isometries σ (sumForm σ B C) // restriction σ B C Q=restriction σ B C P} :=
    Equiv.subtypeEquivRight (fun Q => by
      constructor
      · intro h
        exact (congrArg Subtype.val h).trans hP.symm
      · intro h
        exact Subtype.ext (h.trans hP))
  exact e.trans (restrictionFiberEquiv σ B C hB P)

/-- Exact orbit-stabilizer count for isometric embeddings with this actual orthogonal complement.
The orbit is the image of actual ambient isometries, not an assumed transitive action. -/
theorem embeddingOrbit_mul_complement_card [Finite V] [Finite W]
    (B : Form σ V) (C : Form σ W) (hB : B.SeparatingRight) :
    Nat.card (EmbeddingOrbit σ B C)*Nat.card (Isometries σ C)=
      Nat.card (Isometries σ (sumForm σ B C)) := by
  classical
  letI : Finite ((V × W) ≃ₗ[K] V × W) :=
    Finite.of_injective (fun e : (V × W) ≃ₗ[K] V × W => (e : V × W → V × W)) DFunLike.coe_injective
  letI : Fintype (EmbeddingOrbit σ B C) := Fintype.ofFinite _
  have h := Nat.card_congr (Equiv.sigmaFiberEquiv (restrictionToOrbit σ B C))
  rw [Nat.card_sigma] at h
  have hc (f : EmbeddingOrbit σ B C) :
      Nat.card {Q : Isometries σ (sumForm σ B C) // restrictionToOrbit σ B C Q=f}=
        Nat.card (Isometries σ C) := Nat.card_congr (orbitFiberEquiv σ B C hB f)
  simp_rw [hc] at h
  simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card] using h

end Mathproof.Problem18FormEmbeddingFiber20260930
end
end

-- Module 181/1686: Mathproof.Meta.Problem18FormUnitOrbit20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
noncomputable section
namespace Mathproof.Problem18FormUnitOrbit20260930
open Problem18FiniteSymmetricRecovery20260929 Problem18MarkedRecovery20260929
open Problem18CharTwoMarkedWitt20260929 Problem18FormEmbeddingFiber20260930
variable {K V : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [Finite V]

noncomputable def lineMap (x : V) : K →ₗ[K] V :=
  (LinearMap.id : K →ₗ[K] K).smulRight x

@[simp] theorem lineMap_apply (x : V) (a : K) : lineMap (K := K) x a=a • x := rfl

theorem lineMap_kernel (x : V) (hx : x≠0) : LinearMap.ker (lineMap (K := K) x)=⊥ := by
  apply LinearMap.ker_eq_bot'.mpr
  intro a ha
  exact (smul_eq_zero.mp ha).resolve_right hx

/-- Odd-characteristic Witt transitivity for the actual isometry set of any nonsingular symmetric form. -/
theorem symmetric_same_norm_transitive_odd
    (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate) (hsym : B.IsSymm)
    (htwo : (2:K)≠0) (x y : V) (hx : x≠0) (hy : y≠0) (hxy : B x x=B y y) :
    ∃ Q : Isometries (RingEquiv.refl K) B,Q.val x=y := by
  have hk : LinearMap.ker (augment (lineMap (K := K) x) (recoveryMarker B hB hsym))=
      LinearMap.ker (augment (lineMap (K := K) y) (recoveryMarker B hB hsym)) := by
    simp only [recoveryMarker,dif_neg htwo,augment_zero_ker_iff,lineMap_kernel (K := K) _ hx,lineMap_kernel (K := K) _ hy]
  have hg (a b : K) : B (lineMap (K := K) x a) (lineMap (K := K) x b)=B (lineMap (K := K) y a) (lineMap (K := K) y b) := by
    simp only [lineMap_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,hxy]
  obtain ⟨Q,hQ,hform⟩ := (finite_symmetric_recovery_iff B hB hsym (lineMap (K := K) x) (lineMap (K := K) y)).mpr ⟨hk,hg⟩
  exact ⟨⟨Q,hform⟩,by simpa only [lineMap_apply,one_smul] using hQ 1⟩

end Mathproof.Problem18FormUnitOrbit20260930
end
end

-- Module 182/1686: Mathproof.Meta.Problem18FormOddRecurrence20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
noncomputable section
namespace Mathproof.Problem18FormOddRecurrence20260930
open Mathproof.Problem18FormEmbeddingFiber20260930
open Mathproof.Problem18FormUnitOrbit20260930
variable {K W : Type*} [Field K] [Fintype K]
  [AddCommGroup W] [Module K W] [Finite W]

noncomputable def scalarForm (a : K) : LinearMap.BilinForm K K :=
  a • LinearMap.mul K K

@[simp] theorem scalarForm_apply (a x y : K) : scalarForm a x y=a*x*y := by
  change a*(x*y)=a*x*y
  ring

theorem scalarForm_separating (a : K) (ha : a≠0) : (scalarForm a).SeparatingRight := by
  intro x hx
  have h := hx 1
  simp only [scalarForm_apply,mul_one] at h
  exact (mul_eq_zero.mp h).resolve_left ha

/-- The scalar summand's actual embedding orbit is the entire nonzero norm sphere. -/
noncomputable def scalarEmbeddingOrbitEquiv (a : K) (ha : a≠0)
    (C : LinearMap.BilinForm K W)
    (hn : (sumForm (RingEquiv.refl K) (scalarForm a) C).Nondegenerate)
    (hs : LinearMap.BilinForm.IsSymm (sumForm (RingEquiv.refl K) (scalarForm a) C))
    (h2 : (2:K)≠0) :
    EmbeddingOrbit (RingEquiv.refl K) (scalarForm a) C ≃
      {x : K×W // sumForm (RingEquiv.refl K) (scalarForm a) C x x=a} := by
  let B := sumForm (RingEquiv.refl K) (scalarForm a) C
  have he : B (1,0) (1,0)=a := by
    change a*(1*1)+C 0 0=a
    simp
  let f : EmbeddingOrbit (RingEquiv.refl K) (scalarForm a) C →
      {x : K×W // B x x=a} := fun p => ⟨p.val 1,by
        obtain ⟨Q,hQ⟩ := p.property
        rw [← hQ]
        exact (Q.property (1,0) (1,0)).trans he⟩
  apply Equiv.ofBijective f
  constructor
  · intro p q hpq
    apply Subtype.ext
    apply LinearMap.ext
    intro t
    have h : p.val 1=q.val 1 := congrArg Subtype.val hpq
    have hp := p.val.map_smul t (1:K)
    have hq := q.val.map_smul t (1:K)
    simpa only [smul_eq_mul,mul_one] using hp.trans ((congrArg (t • ·) h).trans hq.symm)
  · intro x
    have hx : x.val≠0 := by
      intro h
      have hh := x.property
      rw [h,map_zero] at hh
      exact ha hh.symm
    have he0 : ((1:K),(0:W))≠(0:K×W) := by
      intro h
      exact one_ne_zero (congrArg Prod.fst h)
    obtain ⟨Q,hQ⟩ := symmetric_same_norm_transitive_odd B hn hs h2
      (1,0) x.val he0 hx (he.trans x.property.symm)
    exact ⟨restrictionToOrbit (RingEquiv.refl K) (scalarForm a) C Q,Subtype.ext hQ⟩

/-- Exact first-vector recurrence for any regular symmetric orthogonal complement in odd characteristic. -/
theorem isometry_card_scalar_sum (a : K) (ha : a≠0)
    (C : LinearMap.BilinForm K W)
    (hn : (sumForm (RingEquiv.refl K) (scalarForm a) C).Nondegenerate)
    (hs : LinearMap.BilinForm.IsSymm (sumForm (RingEquiv.refl K) (scalarForm a) C))
    (h2 : (2:K)≠0) :
    Nat.card (Isometries (RingEquiv.refl K) (sumForm (RingEquiv.refl K) (scalarForm a) C))=
      Nat.card {x : K×W // sumForm (RingEquiv.refl K) (scalarForm a) C x x=a}*
      Nat.card (Isometries (RingEquiv.refl K) C) := by
  have h := embeddingOrbit_mul_complement_card (RingEquiv.refl K) (scalarForm a) C
    (scalarForm_separating a ha)
  rw [Nat.card_congr (scalarEmbeddingOrbitEquiv a ha C hn hs h2)] at h
  exact h.symm

end Mathproof.Problem18FormOddRecurrence20260930
end
end

-- Module 183/1686: Mathproof.Meta.Problem18OddBinaryNormalization20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18OddBinaryNormalization20260930
open Mathproof.Problem18WeightedOddSphereCard20260930
open Mathproof.Problem18FormEmbeddingFiber20260930
open Mathproof.Problem18FormOddRecurrence20260930
variable {K : Type*} [Field K] [Fintype K]

/-- Every nonsingular binary form over an odd finite field actually represents one. -/
theorem exists_binary_unit (hodd : ringChar K≠2) (a b : K) (ha : a≠0) (hb : b≠0) :
    ∃ x y : K,a*x^2+b*y^2=1 := by
  classical
  have hc := weighted_binary_card hodd a b 1 ha hb
  simp only [one_ne_zero,if_false,mul_zero,add_zero] at hc
  have he := quadraticChar_sq_one (mul_ne_zero (neg_ne_zero.mpr ha) hb)
  have hq : (2:ℤ)≤Nat.card K := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast (show 2≤Fintype.card K from Fintype.one_lt_card (α:=K))
  have hp : 0<Nat.card {xy : K×K // a*xy.1^2+b*xy.2^2=1} := by
    have : (0:ℤ)<Nat.card {xy : K×K // a*xy.1^2+b*xy.2^2=1} := by nlinarith
    exact_mod_cast this
  obtain ⟨xy⟩ := (Nat.card_pos_iff.mp hp).1
  exact ⟨xy.val.1,xy.val.2,xy.property⟩

/-- Jev round32 selected this exact algebra tactic; its result is independently audited. -/
theorem binary_inverse_first (a b x y u v : K) (h : a*x^2+b*y^2=1) :
    a*x*(x*u-b*y*v)+b*y*(y*u+a*x*v)=u := by
  linear_combination u*h

/-- Jev round32 selected this exact form-preservation algebra tactic. -/
theorem binary_form_identity (a b x y u v s t : K) (h : a*x^2+b*y^2=1) :
    a*(x*u-b*y*v)*(x*s-b*y*t)+b*(y*u+a*x*v)*(y*s+a*x*t)=1*u*s+(a*b)*v*t := by
  linear_combination (u*s+a*b*v*t)*h

/-- The explicit binary normalization has determinant one. -/
noncomputable def binaryEquiv (a b x y : K) (h : a*x^2+b*y^2=1) :
    (K×K) ≃ₗ[K] (K×K) where
  toFun z := (x*z.1-b*y*z.2,y*z.1+a*x*z.2)
  invFun z := (a*x*z.1+b*y*z.2,-y*z.1+x*z.2)
  left_inv z := by
    apply Prod.ext
    · exact binary_inverse_first a b x y z.1 z.2 h
    · dsimp; linear_combination z.2*h
  right_inv z := by
    apply Prod.ext
    · dsimp; linear_combination z.1*h
    · dsimp; linear_combination z.2*h
  map_add' z w := by ext <;> dsimp <;> ring
  map_smul' c z := by ext <;> dsimp <;> ring

theorem binaryEquiv_pairing (a b x y : K) (h : a*x^2+b*y^2=1) (z w : K×K) :
    sumForm (RingEquiv.refl K) (scalarForm a) (scalarForm b)
      (binaryEquiv a b x y h z) (binaryEquiv a b x y h w)=
    sumForm (RingEquiv.refl K) (scalarForm 1) (scalarForm (a*b)) z w := by
  change a*((x*z.1-b*y*z.2)*(x*w.1-b*y*w.2))+
    b*((y*z.1+a*x*z.2)*(y*w.1+a*x*w.2))=1*(z.1*w.1)+(a*b)*(z.2*w.2)
  simpa only [mul_assoc] using binary_form_identity a b x y z.1 z.2 w.1 w.2 h

/-- Constructive binary isometry combining two arbitrary nonzero diagonal coefficients. -/
theorem exists_binary_normalization (hodd : ringChar K≠2) (a b : K) (ha : a≠0) (hb : b≠0) :
    ∃ e : (K×K) ≃ₗ[K] (K×K),∀ z w,
      sumForm (RingEquiv.refl K) (scalarForm a) (scalarForm b) (e z) (e w)=
      sumForm (RingEquiv.refl K) (scalarForm 1) (scalarForm (a*b)) z w := by
  obtain ⟨x,y,h⟩ := exists_binary_unit hodd a b ha hb
  exact ⟨binaryEquiv a b x y h,binaryEquiv_pairing a b x y h⟩

end Mathproof.Problem18OddBinaryNormalization20260930
end
end

-- Module 184/1686: Mathproof.Meta.Problem18FormIsometryTransport20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
noncomputable section
namespace Mathproof.Problem18FormIsometryTransport20260930
open Mathproof.Problem18FormEmbeddingFiber20260930
variable {K V W : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable (σ : K ≃+* K) (B : Form σ V) (C : Form σ W)

/-- Conjugating by an actual form isometry transports its full isometry carrier. -/
noncomputable def isometryConjugate (e : V ≃ₗ[K] W)
    (he : ∀ x y,C (e x) (e y)=B x y) (Q : Isometries σ B) : Isometries σ C :=
  ⟨e.symm.trans (Q.val.trans e),by
    intro x y
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨y,rfl⟩ := e.surjective y
    simp only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,he,Q.property]⟩

noncomputable def isometryTransport (e : V ≃ₗ[K] W)
    (he : ∀ x y,C (e x) (e y)=B x y) : Isometries σ B ≃ Isometries σ C where
  toFun := isometryConjugate σ B C e he
  invFun := isometryConjugate σ C B e.symm (by
    intro x y
    rw [← he,e.apply_symm_apply,e.apply_symm_apply])
  left_inv Q := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    simp [isometryConjugate]
  right_inv Q := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    simp [isometryConjugate]

theorem isometry_card_eq (e : V ≃ₗ[K] W)
    (he : ∀ x y,C (e x) (e y)=B x y) :
    Nat.card (Isometries σ B)=Nat.card (Isometries σ C) :=
  Nat.card_congr (isometryTransport σ B C e he)

end Mathproof.Problem18FormIsometryTransport20260930
end
end

-- Module 185/1686: Mathproof.Meta.Problem18DiagonalFormOrder20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18DiagonalFormOrder20260930
open scoped BigOperators
open Mathproof.Problem18FormEmbeddingFiber20260930
open Mathproof.Problem18FormOddRecurrence20260930
open Mathproof.Problem18FormIsometryTransport20260930
variable {K : Type*} [Field K] [Fintype K]

noncomputable def diagonalForm {n : ℕ} (a : Fin n → K) :
    LinearMap.BilinForm K (Fin n → K) := (Matrix.diagonal a).toBilin'

theorem diagonalForm_apply {n : ℕ} (a x y : Fin n → K) :
    diagonalForm a x y=∑ i,a i*x i*y i := by
  rw [diagonalForm,Matrix.toBilin'_apply']
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mulVec_diagonal]
  ring

theorem diagonalForm_symmetric {n : ℕ} (a : Fin n → K) : (diagonalForm a).IsSymm := by
  constructor
  intro x y
  rw [diagonalForm_apply,diagonalForm_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem diagonalForm_nondegenerate {n : ℕ} (a : Fin n → K) (ha : ∀ i,a i≠0) :
    (diagonalForm a).Nondegenerate := by
  apply LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero'
  rw [Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => ha i)

noncomputable def consEquiv (n : ℕ) : (K×(Fin n → K)) ≃ₗ[K] (Fin (n+1) → K) where
  toFun z := Fin.cons z.1 z.2
  invFun x := (x 0,Fin.tail x)
  left_inv z := by ext <;> simp
  right_inv x := Fin.cons_self_tail x
  map_add' x y := by ext i; cases i using Fin.cases <;> rfl
  map_smul' a x := by ext i; cases i using Fin.cases <;> rfl

theorem cons_pairing {n : ℕ} (a : Fin (n+1) → K) (x y : K×(Fin n → K)) :
    diagonalForm a (consEquiv n x) (consEquiv n y)=
      sumForm (RingEquiv.refl K) (scalarForm (a 0)) (diagonalForm (Fin.tail a)) x y := by
  rw [diagonalForm_apply,Fin.sum_univ_succ]
  change a 0*x.1*y.1+(∑ i,a i.succ*x.2 i*y.2 i)=
    scalarForm (a 0) x.1 y.1+diagonalForm (Fin.tail a) x.2 y.2
  rw [scalarForm_apply,diagonalForm_apply]
  rfl

theorem scalar_sum_nondegenerate {n : ℕ} (a : Fin (n+1) → K) (ha : ∀ i,a i≠0) :
    (sumForm (RingEquiv.refl K) (scalarForm (a 0)) (diagonalForm (Fin.tail a))).Nondegenerate := by
  have hn := diagonalForm_nondegenerate a ha
  constructor
  · intro x hx
    apply (consEquiv n).injective
    rw [map_zero]
    apply hn.1
    intro y
    obtain ⟨y,rfl⟩ := (consEquiv (K:=K) n).surjective y
    rw [cons_pairing]
    exact hx y
  · intro y hy
    apply (consEquiv n).injective
    rw [map_zero]
    apply hn.2
    intro x
    obtain ⟨x,rfl⟩ := (consEquiv (K:=K) n).surjective x
    rw [cons_pairing]
    exact hy x

theorem diagonal_isometry_card_recurrence {n : ℕ} (a : Fin (n+1) → K)
    (ha : ∀ i,a i≠0) (h2 : (2:K)≠0) :
    Nat.card (Isometries (RingEquiv.refl K) (diagonalForm a))=
      Nat.card {x : Fin (n+1) → K // (∑ i,a i*(x i)^2)=a 0}*
      Nat.card (Isometries (RingEquiv.refl K) (diagonalForm (Fin.tail a))) := by
  let B : LinearMap.BilinForm K (K×(Fin n → K)) := sumForm (RingEquiv.refl K) (scalarForm (a 0)) (diagonalForm (Fin.tail a))
  have hs : LinearMap.BilinForm.IsSymm B := by
    constructor
    intro x y
    dsimp only [B]
    rw [← cons_pairing,← cons_pairing]
    exact (diagonalForm_symmetric a).eq _ _
  have h := isometry_card_scalar_sum (a 0) (ha 0) (diagonalForm (Fin.tail a))
    (scalar_sum_nondegenerate a ha) hs h2
  rw [isometry_card_eq (RingEquiv.refl K) B (diagonalForm a) (consEquiv n) (cons_pairing a)] at h
  have hc : Nat.card {x : K×(Fin n → K) // B x x=a 0}=
      Nat.card {x : Fin (n+1) → K // (∑ i,a i*(x i)^2)=a 0} := by
    apply Nat.card_congr
    apply (consEquiv (K:=K) n).toEquiv.subtypeEquiv
    intro x
    have hp := cons_pairing a x x
    rw [diagonalForm_apply] at hp
    simpa only [B,pow_two,mul_assoc,LinearEquiv.coe_toEquiv] using (congrArg (fun z => z=a 0) hp.symm).to_iff
  rw [hc] at h
  exact h

end Mathproof.Problem18DiagonalFormOrder20260930
end
end

-- Module 186/1686: Mathproof.Meta.Problem18OddOrderAlgebra20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18OddOrderAlgebra20260930
/-- Cancelling the complementary discriminant signs in adjacent orthogonal orders. -/
theorem discriminant_cancel (q e : ℤ) (m : ℕ) (he : e^2=1) :
    (q^m+e)*(q^m-e)=q^(2*m)-1 := by
  rw [mul_comm 2 m,pow_mul]
  nlinarith

end Mathproof.Problem18OddOrderAlgebra20260930
end

-- Module 187/1686: Mathproof.Meta.Problem18OddFormOrderProduct20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
noncomputable section
namespace Mathproof.Problem18OddFormOrderProduct20260930
open Classical
open scoped BigOperators
open Mathproof.Problem18DiagonalFormOrder20260930
open Mathproof.Problem18FormEmbeddingFiber20260930
open Mathproof.Problem18WeightedOddSphereCard20260930
variable {K : Type*} [Field K] [Fintype K]

def order {n : ℕ} (a : Fin n → K) : ℤ :=
  Nat.card (Isometries (RingEquiv.refl K) (diagonalForm a))

def orderProduct (q : ℤ) (m : ℕ) := ∏ k∈Finset.range m,(q^(2*(k+1))-1)

theorem order_zero (a : Fin 0 → K) : order a=1 := by
  letI : Unique (Isometries (RingEquiv.refl K) (diagonalForm a)) :=
    ⟨⟨⟨LinearEquiv.refl K _,by intros; rfl⟩⟩,fun Q => Subtype.ext (Subsingleton.elim _ _)⟩
  simp [order,Nat.card_unique]

theorem order_recurrence (hodd : ringChar K≠2) {n : ℕ}
    (a : Fin (n+1) → K) (ha : ∀ i,a i≠0) :
    order a=weightedCount a (a 0)*order (Fin.tail a) := by
  have h := diagonal_isometry_card_recurrence a ha (Ring.two_ne_zero hodd)
  unfold order weightedCount weightedSum
  exact_mod_cast h

theorem discriminant_nonzero {n : ℕ} (a : Fin n → K) (ha : ∀ i,a i≠0) :
    discriminant a≠0 := by
  unfold discriminant
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (Finset.prod_ne_zero_iff.mpr (fun i _ => ha i))

theorem odd_head_discriminant (m : ℕ) (a : Fin (2*m+1) → K) (ha : a 0≠0) :
    quadraticChar K (discriminant a*a 0)=quadraticChar K (discriminant (Fin.tail a)) := by
  have he : discriminant a*a 0=(a 0)^2*discriminant (Fin.tail a) := by
    unfold discriminant
    rw [show (2*m+1)/2=m by omega,show (2*m)/2=m by omega,Fin.prod_univ_succ]
    simp only [Fin.tail]
    ring
  rw [he,map_mul,quadraticChar_sq_one' ha,one_mul]

theorem even_order_of_odd (hodd : ringChar K≠2) (m : ℕ)
    (hO : ∀ a : Fin (2*m+1) → K,(∀ i,a i≠0) →
      order a=2*(Nat.card K:ℤ)^(m*m)*orderProduct (Nat.card K) m)
    (a : Fin (2*m+2) → K) (ha : ∀ i,a i≠0) :
    order a=2*(Nat.card K:ℤ)^(m*(m+1))*
      ((Nat.card K:ℤ)^(m+1)-quadraticChar K (discriminant a))*orderProduct (Nat.card K) m := by
  rw [order_recurrence hodd a ha,weighted_even_count hodd m a ha,if_neg (ha 0),
    hO (Fin.tail a) (fun i => ha i.succ)]
  have hp : (Nat.card K:ℤ)^(2*m+1)=
      (Nat.card K:ℤ)^m*(Nat.card K:ℤ)^(m+1) := by rw [← pow_add]; congr 1; omega
  have hpow : (Nat.card K:ℤ)^(m*(m+1))=
      (Nat.card K:ℤ)^m*(Nat.card K:ℤ)^(m*m) := by
    rw [← pow_add]; congr 1; ring
  rw [hp,hpow]
  ring

theorem odd_order_step (hodd : ringChar K≠2) (m : ℕ)
    (hE : ∀ a : Fin (2*m+2) → K,(∀ i,a i≠0) →
      order a=2*(Nat.card K:ℤ)^(m*(m+1))*
        ((Nat.card K:ℤ)^(m+1)-quadraticChar K (discriminant a))*orderProduct (Nat.card K) m)
    (a : Fin (2*(m+1)+1) → K) (ha : ∀ i,a i≠0) :
    order a=2*(Nat.card K:ℤ)^((m+1)*(m+1))*orderProduct (Nat.card K) (m+1) := by
  have hdim : 2*(m+1)=2*m+2 := by omega
  have ht : order (Fin.tail a)=2*(Nat.card K:ℤ)^(m*(m+1))*
      ((Nat.card K:ℤ)^(m+1)-quadraticChar K (discriminant (Fin.tail a)))*
      orderProduct (Nat.card K) m := by
    generalize hb : Fin.tail a=b
    have hb0 : ∀ i,b i≠0 := by rw [← hb]; exact fun i => ha i.succ
    clear hb
    revert b hb0
    rw [hdim]
    exact hE
  rw [order_recurrence hodd a ha,weighted_odd_count hodd (m+1) a ha,
    odd_head_discriminant (m+1) a (ha 0),ht]
  let q : ℤ := Nat.card K
  let e : ℤ := quadraticChar K (discriminant (Fin.tail a))
  have he : e^2=1 := quadraticChar_sq_one (discriminant_nonzero (Fin.tail a) (fun i => ha i.succ))
  have hc := Mathproof.Problem18OddOrderAlgebra20260930.discriminant_cancel q e (m+1) he
  have hp : q^(2*(m+1))=q^(m+1)*q^(m+1) := by rw [← pow_add]; congr 1; omega
  have hpow : q^((m+1)*(m+1))=q^(m+1)*q^(m*(m+1)) := by
    rw [← pow_add]; congr 1; ring
  change (q^(2*(m+1))+e*q^(m+1))*(2*q^(m*(m+1))*(q^(m+1)-e)*orderProduct q m)=
    2*q^((m+1)*(m+1))*orderProduct q (m+1)
  have hprod : orderProduct q (m+1)=orderProduct q m*(q^(2*(m+1))-1) := by
    exact Finset.prod_range_succ (fun k => q^(2*(k+1))-1) m
  rw [hprod]
  change _=2*q^((m+1)*(m+1))*(orderProduct q m*(q^(2*(m+1))-1))
  rw [hp,hpow] at *
  linear_combination 2*q^(m+1)*q^(m*(m+1))*orderProduct q m * hc

/-- Exact odd-dimensional isometry order for every nondegenerate diagonal symmetric form. -/
theorem odd_order (hodd : ringChar K≠2) (m : ℕ)
    (a : Fin (2*m+1) → K) (ha : ∀ i,a i≠0) :
    order a=2*(Nat.card K:ℤ)^(m*m)*orderProduct (Nat.card K) m := by
  induction m with
  | zero =>
    rw [order_recurrence hodd a ha,weightedCount_one hodd a (ha 0),order_zero]
    simp only [← pow_two,quadraticChar_sq_one' (ha 0)]
    norm_num [orderProduct]
  | succ m ih =>
    exact odd_order_step hodd m (even_order_of_odd hodd m (fun b hb => ih b hb)) a ha

/-- Exact even-dimensional isometry order, with both actual determinant classes retained. -/
theorem even_order (hodd : ringChar K≠2) (m : ℕ)
    (a : Fin (2*m+2) → K) (ha : ∀ i,a i≠0) :
    order a=2*(Nat.card K:ℤ)^(m*(m+1))*
      ((Nat.card K:ℤ)^(m+1)-quadraticChar K (discriminant a))*orderProduct (Nat.card K) m :=
  even_order_of_odd hodd m (odd_order hodd m) a ha

end Mathproof.Problem18OddFormOrderProduct20260930
end
end

-- Module 188/1686: Mathproof.Meta.Problem18OddFormCoordinates20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18OddFormCoordinates20260930
open scoped BigOperators
open Mathproof.Problem18FormEmbeddingFiber20260930
open Mathproof.Problem18FormIsometryTransport20260930
open Mathproof.Problem18DiagonalFormOrder20260930
open Mathproof.Problem18OddFormOrderProduct20260930
variable {K V : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Every actual nondegenerate symmetric form in odd characteristic has nonzero
orthogonal coordinates; no classification or diagonalization premise is supplied. -/
theorem exists_diagonal_coordinates (B : LinearMap.BilinForm K V)
    (hB : B.IsSymm) (hn : B.Nondegenerate) (h2 : (2:K)≠0) :
    ∃ (a : Fin (Module.finrank K V) → K) (e : (Fin (Module.finrank K V) → K) ≃ₗ[K] V),
      (∀ i,a i≠0) ∧ ∀ x y,B (e x) (e y)=diagonalForm a x y := by
  classical
  letI := invertibleOfNonzero h2
  obtain ⟨b,hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis (LinearMap.BilinForm.isSymm_iff.mp hB)
  let a := fun i => B (b i) (b i)
  have hm : B.toMatrix b=Matrix.diagonal a := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    by_cases hij : i=j
    · subst j; simp [a]
    · simpa [Matrix.diagonal,hij] using hb hij
  refine ⟨a,b.equivFun.symm,?_,?_⟩
  · exact fun i => hb.not_isOrtho_basis_self_of_separatingLeft hn.1 i
  · intro x y
    rw [← B.dotProduct_toMatrix_mulVec b,hm]
    exact (Matrix.toBilin'_apply' _ x y).symm

/-- Exact isometry cardinal transfer to genuine orthogonal coordinates. -/
theorem exists_diagonal_order (B : LinearMap.BilinForm K V)
    (hB : B.IsSymm) (hn : B.Nondegenerate) (h2 : (2:K)≠0) :
    ∃ a : Fin (Module.finrank K V) → K,(∀ i,a i≠0) ∧
      Nat.card (Isometries (RingEquiv.refl K) B)=
        Nat.card (Isometries (RingEquiv.refl K) (diagonalForm a)) := by
  obtain ⟨a,e,ha,he⟩ := exists_diagonal_coordinates B hB hn h2
  exact ⟨a,ha,(isometry_card_eq (RingEquiv.refl K) (diagonalForm a) B e he).symm⟩

end Mathproof.Problem18OddFormCoordinates20260930
end
end

-- Module 189/1686: Mathproof.Meta.Problem18OddDiagonalNormalization20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18OddDiagonalNormalization20260930
open scoped BigOperators
open Mathproof.Problem18DiagonalFormOrder20260930
open Mathproof.Problem18OddBinaryNormalization20260930
open Mathproof.Problem18FormEmbeddingFiber20260930
open Mathproof.Problem18FormOddRecurrence20260930
variable {K : Type*} [Field K] [Fintype K]

noncomputable def splitTwo (n : ℕ) : ((K×K)×(Fin n→K)) ≃ₗ[K] (Fin (n+2)→K) where
  toFun z := Fin.cons z.1.1 (Fin.cons z.1.2 z.2)
  invFun v := ((v 0,v 1),Fin.tail (Fin.tail v))
  left_inv z := by ext <;> rfl
  right_inv v := by
    ext i
    cases i using Fin.cases
    · rfl
    · rename_i i
      cases i using Fin.cases <;> rfl
  map_add' z w := by
    ext i
    cases i using Fin.cases
    · rfl
    · rename_i i
      cases i using Fin.cases <;> rfl
  map_smul' c z := by
    ext i
    cases i using Fin.cases
    · rfl
    · rename_i i
      cases i using Fin.cases <;> rfl

theorem splitTwo_pairing {n : ℕ} (a b : K) (r : Fin n→K) (z w : (K×K)×(Fin n→K)) :
    diagonalForm (Fin.cons a (Fin.cons b r)) (splitTwo n z) (splitTwo n w)=
      a*z.1.1*w.1.1+b*z.1.2*w.1.2+diagonalForm r z.2 w.2 := by
  rw [diagonalForm_apply,Fin.sum_univ_succ,Fin.sum_univ_succ,diagonalForm_apply]
  change a*z.1.1*w.1.1+(b*z.1.2*w.1.2+∑ i,r i*z.2 i*w.2 i)=
    a*z.1.1*w.1.1+b*z.1.2*w.1.2+∑ i,r i*z.2 i*w.2 i
  ring

/-- A tail isometry extends by the identity on a specified first diagonal line. -/
theorem diagonal_head_transport {n : ℕ} (a : K) (b c : Fin n→K)
    (e : (Fin n→K) ≃ₗ[K] (Fin n→K))
    (he : ∀ x y,diagonalForm b (e x) (e y)=diagonalForm c x y) :
    ∃ E : (Fin (n+1)→K) ≃ₗ[K] (Fin (n+1)→K),∀ x y,
      diagonalForm (Fin.cons a b) (E x) (E y)=diagonalForm (Fin.cons a c) x y := by
  let D := LinearEquiv.prodCongr (LinearEquiv.refl K K) e
  let E := (consEquiv (K:=K) n).symm.trans (D.trans (consEquiv n))
  refine ⟨E,?_⟩
  intro x y
  obtain ⟨x,rfl⟩ := (consEquiv (K:=K) n).surjective x
  obtain ⟨y,rfl⟩ := (consEquiv (K:=K) n).surjective y
  change diagonalForm (Fin.cons a b) (consEquiv n (D x)) (consEquiv n (D y))=
    diagonalForm (Fin.cons a c) (consEquiv n x) (consEquiv n y)
  rw [cons_pairing,cons_pairing]
  change scalarForm a x.1 y.1+diagonalForm b (e x.2) (e y.2)=
    scalarForm a x.1 y.1+diagonalForm c x.2 y.2
  rw [he]

/-- A concrete binary isometry extends while preserving every other coordinate. -/
theorem diagonal_binary_transport {n : ℕ} (a b c d : K) (r : Fin n→K)
    (e : (K×K) ≃ₗ[K] (K×K))
    (he : ∀ z w,a*(e z).1*(e w).1+b*(e z).2*(e w).2=c*z.1*w.1+d*z.2*w.2) :
    ∃ E : (Fin (n+2)→K) ≃ₗ[K] (Fin (n+2)→K),∀ x y,
      diagonalForm (Fin.cons a (Fin.cons b r)) (E x) (E y)=
        diagonalForm (Fin.cons c (Fin.cons d r)) x y := by
  let D := LinearEquiv.prodCongr e (LinearEquiv.refl K (Fin n→K))
  let E := (splitTwo (K:=K) n).symm.trans (D.trans (splitTwo n))
  refine ⟨E,?_⟩
  intro x y
  obtain ⟨x,rfl⟩ := (splitTwo (K:=K) n).surjective x
  obtain ⟨y,rfl⟩ := (splitTwo (K:=K) n).surjective y
  change diagonalForm (Fin.cons a (Fin.cons b r)) (splitTwo n (D x)) (splitTwo n (D y))=
    diagonalForm (Fin.cons c (Fin.cons d r)) (splitTwo n x) (splitTwo n y)
  rw [splitTwo_pairing,splitTwo_pairing]
  change a*(e x.1).1*(e y.1).1+b*(e x.1).2*(e y.1).2+diagonalForm r x.2 y.2=
    c*x.1.1*y.1.1+d*x.1.2*y.1.2+diagonalForm r x.2 y.2
  rw [he]

def normalCoeffs (n : ℕ) (c : K) : Fin (n+1)→K := Fin.cons c (fun _ => 1)

/-- An actual isometry reduces every nondegenerate diagonal form to its exact product
coefficient followed by ones, over every odd finite field. -/
theorem exists_diagonal_normalization (hodd : ringChar K≠2) (n : ℕ)
    (a : Fin (n+1)→K) (ha : ∀ i,a i≠0) :
    ∃ E : (Fin (n+1)→K) ≃ₗ[K] (Fin (n+1)→K),∀ x y,
      diagonalForm a (E x) (E y)=diagonalForm (normalCoeffs n (∏ i,a i)) x y := by
  induction n with
  | zero =>
    have he : a=normalCoeffs 0 (∏ i,a i) := by
      ext i
      have hi : i=0 := Fin.ext (by omega)
      subst i
      simp [normalCoeffs,Fin.prod_univ_succ]
    exact ⟨LinearEquiv.refl K _,by intro x y; exact congrArg (fun b => diagonalForm b x y) he⟩
  | succ n ih =>
    obtain ⟨eT,hT⟩ := ih (Fin.tail a) (fun i => ha i.succ)
    let b := ∏ i,Fin.tail a i
    have hb : b≠0 := Finset.prod_ne_zero_iff.mpr (fun i _ => ha i.succ)
    obtain ⟨eH,hH⟩ := diagonal_head_transport (a 0) (Fin.tail a) (normalCoeffs n b) eT hT
    obtain ⟨eB,hB⟩ := exists_binary_normalization hodd (a 0) b (ha 0) hb
    let e := (LinearEquiv.prodComm K K K).trans eB
    have hpair (z w : K×K) :
        a 0*(e z).1*(e w).1+b*(e z).2*(e w).2=(a 0*b)*z.1*w.1+1*z.2*w.2 := by
      have hh := hB (z.2,z.1) (w.2,w.1)
      change a 0*((e z).1*(e w).1)+b*((e z).2*(e w).2)=1*(z.2*w.2)+(a 0*b)*(z.1*w.1) at hh
      simpa only [mul_assoc,add_comm] using hh
    obtain ⟨eP,hP⟩ := diagonal_binary_transport (a 0) b (a 0*b) 1 (fun _ : Fin n => 1) e hpair
    have hnorm : normalCoeffs (n+1) (∏ i,a i)=
        Fin.cons (a 0*b) (Fin.cons 1 (fun _ : Fin n => 1)) := by
      rw [Fin.prod_univ_succ]
      ext i
      cases i using Fin.cases
      · rfl
      · rename_i i
        cases i using Fin.cases <;> rfl
    refine ⟨eP.trans eH,?_⟩
    intro x y
    change diagonalForm a (eH (eP x)) (eH (eP y))=_
    have hh := hH (eP x) (eP y)
    rw [Fin.cons_self_tail] at hh
    rw [hh,hnorm]
    exact hP x y

end Mathproof.Problem18OddDiagonalNormalization20260930
end
end

-- Module 190/1686: Mathproof.Meta.Problem18OddFormDeterminantIsometry20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18OddFormDeterminantIsometry20260930
open scoped BigOperators
open Mathproof.Problem18DiagonalFormOrder20260930
open Mathproof.Problem18OddDiagonalNormalization20260930
open Mathproof.Problem18OddFormCoordinates20260930
variable {K V W : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

theorem gram_determinant_congruence {n : ℕ}
    (C : LinearMap.BilinForm K V) (B : LinearMap.BilinForm K W)
    (bC : Module.Basis (Fin n) K V) (bB : Module.Basis (Fin n) K W)
    (e : V ≃ₗ[K] W) (he : ∀ x y,B (e x) (e y)=C x y) :
    (C.toMatrix bC).det=(LinearMap.toMatrix bC bB e.toLinearMap).det^2*(B.toMatrix bB).det := by
  have hf : B.comp e.toLinearMap e.toLinearMap=C := by ext x y; exact he x y
  have hm := LinearMap.BilinForm.toMatrix_comp bB bC B e.toLinearMap e.toLinearMap
  rw [hf] at hm
  have hd := congrArg Matrix.det hm
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose] at hd
  rw [hd]
  ring

/-- Determinant squareclass is forced by an actual form isometry. -/
theorem isSquare_determinant_ratio_of_isometry {n : ℕ}
    (C : LinearMap.BilinForm K V) (B : LinearMap.BilinForm K W)
    (bC : Module.Basis (Fin n) K V) (bB : Module.Basis (Fin n) K W)
    (hB : B.Nondegenerate) (e : V ≃ₗ[K] W)
    (he : ∀ x y,B (e x) (e y)=C x y) :
    IsSquare ((C.toMatrix bC).det/(B.toMatrix bB).det) := by
  have hb := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero bB).mp hB
  rw [gram_determinant_congruence C B bC bB e he,mul_div_cancel_right₀ _ hb]
  exact IsSquare.sq _

@[simp] theorem diagonal_gram_det {n : ℕ} (a : Fin n→K) :
    ((diagonalForm a).toMatrix (Pi.basisFun K (Fin n))).det=∏ i,a i := by
  rw [LinearMap.BilinForm.toMatrix_basisFun,diagonalForm,
    LinearMap.BilinForm.toMatrix'_toBilin',Matrix.det_diagonal]

/-- Exact square-ratio criterion is sufficient for two arbitrary nonzero diagonal forms. -/
theorem diagonal_isometry_of_square_ratio (hodd : ringChar K≠2) (n : ℕ)
    (a b : Fin (n+1)→K) (ha : ∀ i,a i≠0) (hb : ∀ i,b i≠0)
    (hsq : IsSquare ((∏ i,a i)/(∏ i,b i))) :
    ∃ e : (Fin (n+1)→K) ≃ₗ[K] (Fin (n+1)→K),∀ x y,
      diagonalForm b (e x) (e y)=diagonalForm a x y := by
  classical
  obtain ⟨A,hA⟩ := exists_diagonal_normalization hodd n a ha
  obtain ⟨B,hB⟩ := exists_diagonal_normalization hodd n b hb
  obtain ⟨s,hs⟩ := hsq.exists_sq
  have hpa : (∏ i,a i)≠0 := Finset.prod_ne_zero_iff.mpr (fun i _ => ha i)
  have hpb : (∏ i,b i)≠0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hb i)
  have hs0 : s≠0 := by
    intro hh
    apply div_ne_zero hpa hpb
    simpa only [hh,zero_pow (by decide : 2≠0)] using hs
  have hprod : (∏ i,b i)*s^2=∏ i,a i := by
    have hh := (eq_div_iff hpb).mp hs.symm
    simpa only [mul_comm] using hh
  let D : (Fin (n+1)→K) ≃ₗ[K] (Fin (n+1)→K) :=
    LinearEquiv.piCongrRight (fun i => Fin.cases
      (Mathproof.Problem18PrimaryIntertwinerBoundary20260930.scalarEquiv (K:=K) s hs0)
      (fun _ => LinearEquiv.refl K K) i)
  have hD (x y : Fin (n+1)→K) :
      diagonalForm (normalCoeffs n (∏ i,b i)) (D x) (D y)=
        diagonalForm (normalCoeffs n (∏ i,a i)) x y := by
    rw [diagonalForm_apply,diagonalForm_apply]
    apply Finset.sum_congr rfl
    intro i _
    cases i using Fin.cases
    · change (∏ i,b i)*(s*x 0)*(s*y 0)=(∏ i,a i)*x 0*y 0
      rw [← hprod]
      ring
    · rfl
  let e := A.symm.trans (D.trans B)
  refine ⟨e,?_⟩
  intro x y
  obtain ⟨x,rfl⟩ := A.surjective x
  obtain ⟨y,rfl⟩ := A.surjective y
  simp only [e, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  change diagonalForm b (B (D x)) (B (D y))=diagonalForm a (A x) (A y)
  rw [hB,hA,hD]

/-- Complete finite-field symmetric-form classification, with actual arbitrary chosen Gram
bases and no supplied diagonal coordinates or classification premise. -/
theorem isometry_iff_square_determinant_ratio (hodd : ringChar K≠2) {n : ℕ}
    (C : LinearMap.BilinForm K V) (B : LinearMap.BilinForm K W)
    (bC : Module.Basis (Fin n) K V) (bB : Module.Basis (Fin n) K W)
    (hsC : C.IsSymm) (hsB : B.IsSymm) (hnC : C.Nondegenerate) (hnB : B.Nondegenerate) :
    (∃ e : V ≃ₗ[K] W,∀ x y,B (e x) (e y)=C x y) ↔
      IsSquare ((C.toMatrix bC).det/(B.toMatrix bB).det) := by
  constructor
  · rintro ⟨e,he⟩
    exact isSquare_determinant_ratio_of_isometry C B bC bB hnB e he
  · intro hsq
    have hdV : Module.finrank K V=n := by
      simpa using Module.finrank_eq_card_basis bC
    have hdW : Module.finrank K W=n := by
      simpa using Module.finrank_eq_card_basis bB
    cases n with
    | zero =>
      letI : Subsingleton V := Module.finrank_zero_iff.mp hdV
      letI : Subsingleton W := Module.finrank_zero_iff.mp hdW
      exact ⟨LinearEquiv.ofSubsingleton V W,by intro x y; have hx : x=0 := Subsingleton.elim _ _; simp [hx]⟩
    | succ n =>
      have hC := exists_diagonal_coordinates C hsC hnC (Ring.two_ne_zero hodd)
      have hB := exists_diagonal_coordinates B hsB hnB (Ring.two_ne_zero hodd)
      rw [hdV] at hC
      rw [hdW] at hB
      obtain ⟨a,A,ha,hA⟩ := hC
      obtain ⟨b,B',hb,hB'⟩ := hB
      have hsa := isSquare_determinant_ratio_of_isometry (diagonalForm a) C
        (Pi.basisFun K (Fin (n+1))) bC hnC A hA
      have hsb := isSquare_determinant_ratio_of_isometry (diagonalForm b) B
        (Pi.basisFun K (Fin (n+1))) bB hnB B' hB'
      rw [diagonal_gram_det] at hsa hsb
      have hcb := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero bC).mp hnC
      have hbb := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero bB).mp hnB
      have hpb : (∏ i,b i)≠0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hb i)
      have hsab : IsSquare ((∏ i,a i)/(∏ i,b i)) := by
        have hh := (hsa.mul hsq).div hsb
        have he : (((∏ i,a i)/(C.toMatrix bC).det)*
            ((C.toMatrix bC).det/(B.toMatrix bB).det))/
            ((∏ i,b i)/(B.toMatrix bB).det)=(∏ i,a i)/(∏ i,b i) := by
          field_simp
        rw [he] at hh
        exact hh
      obtain ⟨D,hD⟩ := diagonal_isometry_of_square_ratio hodd n a b ha hb hsab
      refine ⟨A.symm.trans (D.trans B'),?_⟩
      intro x y
      obtain ⟨x,rfl⟩ := A.surjective x
      obtain ⟨y,rfl⟩ := A.surjective y
      simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
      change B (B' (D x)) (B' (D y))=C (A x) (A y)
      rw [hB',hA,hD]

end Mathproof.Problem18OddFormDeterminantIsometry20260930
end
end

-- Module 191/1686: Mathproof.Meta.Problem18GramEmbeddingCard20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18GramEmbeddingCard20260930
open Mathproof.Problem18FormEmbeddingFiber20260930
open Mathproof.Problem18FormIsometryTransport20260930
variable {K V W U : Type*} [Field K]
  [AddCommGroup V] [Module K V] [Finite V]
  [AddCommGroup W] [Module K W] [Finite W]
  [AddCommGroup U] [Module K U] [Finite U]

abbrev GramMaps (σ : K ≃+* K) (B : Form σ V) (A : Form σ U) :=
  {j : V →ₗ[K] U // ∀ x y,A (j x) (j y)=B x y}

/-- Actual isometry restrictions inject into the actual rectangular Gram fiber. -/
noncomputable def orbitToGram (σ : K ≃+* K)
    (B : Form σ V) (C : Form σ W) (A : Form σ U)
    (e : (V×W) ≃ₗ[K] U) (he : ∀ x y,A (e x) (e y)=sumForm σ B C x y)
    (p : EmbeddingOrbit σ B C) : GramMaps σ B A :=
  ⟨e.toLinearMap.comp p.val,by
    intro x y
    obtain ⟨Q,hQ⟩ := p.property
    change A (e (p.val x)) (e (p.val y))=B x y
    rw [← hQ]
    change A (e (Q.val (x,0))) (e (Q.val (y,0)))=B x y
    rw [he,Q.property]
    simp [sumForm_apply]⟩

theorem orbitToGram_injective (σ : K ≃+* K)
    (B : Form σ V) (C : Form σ W) (A : Form σ U)
    (e : (V×W) ≃ₗ[K] U) (he : ∀ x y,A (e x) (e y)=sumForm σ B C x y) :
    Function.Injective (orbitToGram σ B C A e he) := by
  intro p q hpq
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  apply e.injective
  exact LinearMap.congr_fun (congrArg Subtype.val hpq) x

/-- A genuine ambient orbit supplies a lower bound for each actual Gram fiber.
This does not assume that the Gram fiber is a single orbit (notably in characteristic two). -/
theorem gram_maps_mul_complement_card_lower (σ : K ≃+* K)
    (B : Form σ V) (C : Form σ W) (A : Form σ U) (hB : B.SeparatingRight)
    (e : (V×W) ≃ₗ[K] U) (he : ∀ x y,A (e x) (e y)=sumForm σ B C x y) :
    Nat.card (Isometries σ A) ≤ Nat.card (GramMaps σ B A)*Nat.card (Isometries σ C) := by
  letI : Finite (V →ₗ[K] U) := Finite.of_injective (fun j : V →ₗ[K] U => (j : V → U)) DFunLike.coe_injective
  have hi := Nat.card_le_card_of_injective (orbitToGram σ B C A e he)
    (orbitToGram_injective σ B C A e he)
  have hh := Nat.mul_le_mul_right (Nat.card (Isometries σ C)) hi
  rw [embeddingOrbit_mul_complement_card σ B C hB] at hh
  rw [← isometry_card_eq σ (sumForm σ B C) A e he]
  exact hh

/-- Disjoint actual Gram fibers turn operator/form counts into counts of actual inputs. -/
theorem gram_family_count_lower {ι : Type*} [Fintype ι]
    (σ : K ≃+* K) (B : ι → Form σ V) (C : Form σ W) (A : Form σ U)
    (hB : ∀ i,(B i).SeparatingRight) (hinj : Function.Injective B)
    (e : ∀ i,(V×W) ≃ₗ[K] U)
    (he : ∀ i x y,A (e i x) (e i y)=sumForm σ (B i) C x y)
    (P : (V →ₗ[K] U) → Prop) (hP : ∀ i j, (∀ x y,A (j x) (j y)=B i x y) → P j) :
    Nat.card ι*Nat.card (Isometries σ A) ≤
      Nat.card {j : V →ₗ[K] U // P j}*Nat.card (Isometries σ C) := by
  classical
  letI : Finite (V →ₗ[K] U) := Finite.of_injective (fun j : V →ₗ[K] U => (j : V → U)) DFunLike.coe_injective
  let f : (Σ i,GramMaps σ (B i) A) → {j : V →ₗ[K] U // P j} :=
    fun z => ⟨z.2.val,hP z.1 z.2.val z.2.property⟩
  have hf : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    have hj : j.val=l.val := congrArg Subtype.val h
    have hik : i=k := by
      apply hinj
      apply LinearMap.ext
      intro x
      apply LinearMap.ext
      intro y
      exact (j.property x y).symm.trans ((congrArg (fun t : V →ₗ[K] U => A (t x) (t y)) hj).trans (l.property x y))
    subst k
    exact congrArg (Sigma.mk i) (Subtype.ext hj)
  have hcard := Nat.card_le_card_of_injective f hf
  have hh := Nat.mul_le_mul_right (Nat.card (Isometries σ C)) hcard
  rw [Nat.card_sigma,Finset.sum_mul] at hh
  have hl := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    gram_maps_mul_complement_card_lower σ (B i) C A (hB i) (e i) (he i))
  have ht := hl.trans hh
  simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card] using ht

/-- The actual Gram form attached to a self-adjoint operator. -/
def operatorForm (B : LinearMap.BilinForm K V) (S : Module.End K V) : LinearMap.BilinForm K V :=
  B.comp S LinearMap.id

@[simp] theorem operatorForm_apply (B : LinearMap.BilinForm K V) (S : Module.End K V) (x y : V) :
    operatorForm B S x y=B (S x) y := rfl

theorem operatorForm_injective (B : LinearMap.BilinForm K V) (hn : B.Nondegenerate) :
    Function.Injective (operatorForm B) := by
  intro S R h
  apply LinearMap.ext
  intro x
  apply sub_eq_zero.mp
  apply hn.1
  intro y
  rw [map_sub,LinearMap.sub_apply]
  exact sub_eq_zero.mpr (LinearMap.congr_fun (LinearMap.congr_fun h x) y)

theorem operatorForm_symmetric (B : LinearMap.BilinForm K V) (hB : B.IsSymm)
    (S : Module.End K V) (hS : B.IsSelfAdjoint S) : (operatorForm B S).IsSymm := by
  constructor
  intro x y
  change B (S x) y=B (S y) x
  exact (hS x y).trans (hB.eq _ _)

theorem operatorForm_nondegenerate (B : LinearMap.BilinForm K V) (hn : B.Nondegenerate)
    (S : Module.End K V) (hS : Function.Bijective S) : (operatorForm B S).Nondegenerate := by
  constructor
  · intro x hx
    apply hS.injective
    rw [map_zero]
    exact hn.1 (S x) hx
  · intro y hy
    apply hn.2
    intro x
    obtain ⟨x,rfl⟩ := hS.surjective x
    exact hy x

theorem operatorForm_selfAdjoint (B : LinearMap.BilinForm K V) (S : Module.End K V)
    (hS : B.IsSelfAdjoint S) : (operatorForm B S).IsSelfAdjoint S := by
  intro x y
  exact hS (S x) y

section Representable

variable [Fintype K]

/-- An actual squarefree self-adjoint operator forces every regular balanced form to be
nonalternating in characteristic two; otherwise its zero canonical vector would be cyclic. -/
theorem squarefree_balanced_not_alternating [CharP K 2] [Nontrivial V] [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V) (hB : B.IsSymm) (hnB : B.Nondegenerate)
    (S : Module.End K V) (hS : Mathproof.Meta.Problem18SpectralBlocks20260930.IsSelfAdjointFor B S)
    (hs : Squarefree S.charpoly) : ¬B.IsAlt := by
  intro ha
  have hz : Mathproof.Problem18CyclicPrimaryVectors20260930.PolynomiallyCyclic S (0:V) :=
    Mathproof.Problem18CharTwoCanonicalCyclic20260930.canonical_polynomiallyCyclic
      S B hB.isRefl hnB hS hs (0:V) (by intro x; simp [ha.self_eq_zero])
  obtain ⟨x,hx⟩ := exists_ne (0:V)
  obtain ⟨p,hp⟩ := hz x
  exact hx (by simpa only [map_zero] using hp.symm)

/-- Actual odd-field Gram representability in standard coordinates follows from its determinant. -/
theorem odd_standard_representation {n : ℕ} (hodd : ringChar K≠2)
    (B : LinearMap.BilinForm K (Fin n→K)) (hB : B.IsSymm) (hnB : B.Nondegenerate)
    (hdet : IsSquare (B.toMatrix (Pi.basisFun K (Fin n))).det) :
    ∃ e : (Fin n→K) ≃ₗ[K] (Fin n→K),∀ x y,
      Mathproof.Problem18FinalFactor20260930.standardForm n (e x) (e y)=B x y := by
  apply (Mathproof.Problem18OddFormDeterminantIsometry20260930.isometry_iff_square_determinant_ratio
    hodd B (Mathproof.Problem18FinalFactor20260930.standardForm n)
    (Pi.basisFun K (Fin n)) (Pi.basisFun K (Fin n)) hB
    (Mathproof.Problem18FinalFactor20260930.standardForm_symm n) hnB
    (Mathproof.Problem18FinalFactor20260930.standardForm_nondegenerate n)).mpr
  simpa [Mathproof.Problem18FinalFactor20260930.standardForm,LinearMap.BilinForm.toMatrix_basisFun] using hdet

/-- Actual standard representability of every positive-dimensional characteristic-two
regular form admitting the given squarefree self-adjoint operator. -/
theorem charTwo_standard_representation [CharP K 2] {n : ℕ} (hn : 0<n)
    (B : LinearMap.BilinForm K (Fin n→K)) (hB : B.IsSymm) (hnB : B.Nondegenerate)
    (S : Module.End K (Fin n→K))
    (hS : Mathproof.Meta.Problem18SpectralBlocks20260930.IsSelfAdjointFor B S)
    (hs : Squarefree S.charpoly) :
    ∃ e : (Fin n→K) ≃ₗ[K] (Fin n→K),∀ x y,
      Mathproof.Problem18FinalFactor20260930.standardForm n (e x) (e y)=B x y := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have haB := squarefree_balanced_not_alternating B hB hnB S hS hs
  have haI : ¬(Mathproof.Problem18FinalFactor20260930.standardForm (K:=K) n).IsAlt := by
    intro ha
    have hh := ha.self_eq_zero (Pi.single (⟨0,hn⟩:Fin n) 1)
    simpa [Mathproof.Problem18FinalFactor20260930.standardForm,Matrix.toBilin'_apply'] using hh
  exact Mathproof.Problem18CharTwoNonalternating20260930.nonalternating_isometry_of_finrank_eq
    B (Mathproof.Problem18FinalFactor20260930.standardForm n) hB
    (Mathproof.Problem18FinalFactor20260930.standardForm_symm n) hnB
    (Mathproof.Problem18FinalFactor20260930.standardForm_nondegenerate n) haB haI rfl

/-- Explicit coordinate concatenation used for the actual ambient standard form. -/
def appendCoordinates (n m : ℕ) : ((Fin n→K)×(Fin m→K)) ≃ₗ[K] (Fin (n+m)→K) where
  toFun z := Fin.append z.1 z.2
  invFun x := (fun i => x (Fin.castAdd m i),fun j => x (Fin.natAdd n j))
  left_inv z := by
    apply Prod.ext <;> funext i <;> simp
  right_inv x := Fin.append_castAdd_natAdd
  map_add' x y := by
    funext i
    cases i using Fin.addCases <;> simp
  map_smul' a x := by
    funext i
    cases i using Fin.addCases <;> simp

theorem append_standard_pairing (n m : ℕ) (x y : (Fin n→K)×(Fin m→K)) :
    Mathproof.Problem18FinalFactor20260930.standardForm (n+m)
      (appendCoordinates n m x) (appendCoordinates n m y)=
    sumForm (RingEquiv.refl K) (Mathproof.Problem18FinalFactor20260930.standardForm n)
      (Mathproof.Problem18FinalFactor20260930.standardForm m) x y := by
  change Mathproof.Problem18FinalFactor20260930.standardForm (n+m)
    (appendCoordinates n m x) (appendCoordinates n m y)=
    Mathproof.Problem18FinalFactor20260930.standardForm n x.1 y.1+
      Mathproof.Problem18FinalFactor20260930.standardForm m x.2 y.2
  simp only [Mathproof.Problem18FinalFactor20260930.standardForm,Matrix.toBilin'_apply',
    Matrix.one_mulVec,dotProduct]
  change (∑ i,Fin.append x.1 x.2 i*Fin.append y.1 y.2 i)=
    (∑ i,x.1 i*y.1 i)+(∑ i,x.2 i*y.2 i)
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right]

/-- Concrete standard ambient Gram sampling inherits the actual orbit lower bound after
normalizing each selected domain form; the complement is the literal remaining coordinates. -/
theorem standard_gram_family_count_lower {ι : Type*} [Fintype ι] {n m : ℕ}
    (B : ι → LinearMap.BilinForm K (Fin n→K))
    (hB : ∀ i,(B i).Nondegenerate) (hinj : Function.Injective B)
    (e : ∀ i,(Fin n→K) ≃ₗ[K] (Fin n→K))
    (he : ∀ i x y,Mathproof.Problem18FinalFactor20260930.standardForm n (e i x) (e i y)=B i x y)
    (P : ((Fin n→K) →ₗ[K] (Fin (n+m)→K)) → Prop)
    (hP : ∀ i j,(∀ x y,Mathproof.Problem18FinalFactor20260930.standardForm (n+m) (j x) (j y)=B i x y) → P j) :
    Nat.card ι*Nat.card (Isometries (RingEquiv.refl K) (Mathproof.Problem18FinalFactor20260930.standardForm (K:=K) (n+m))) ≤
      Nat.card {j : (Fin n→K) →ₗ[K] (Fin (n+m)→K) // P j}*
        Nat.card (Isometries (RingEquiv.refl K) (Mathproof.Problem18FinalFactor20260930.standardForm (K:=K) m)) := by
  let E (i : ι) := ((e i).prodCongr (LinearEquiv.refl K (Fin m→K))).trans (appendCoordinates (K:=K) n m)
  apply gram_family_count_lower (RingEquiv.refl K) B
    (Mathproof.Problem18FinalFactor20260930.standardForm m)
    (Mathproof.Problem18FinalFactor20260930.standardForm (n+m))
    (fun i => (hB i).2) hinj E ?_ P hP
  intro i x y
  change Mathproof.Problem18FinalFactor20260930.standardForm (n+m)
    (appendCoordinates n m (e i x.1,x.2)) (appendCoordinates n m (e i y.1,y.2))=_
  rw [append_standard_pairing,sumForm_apply,sumForm_apply,he]

section Unitary
variable [StarRing K]

theorem append_hermitian_pairing (n m : ℕ) (x y : (Fin n→K)×(Fin m→K)) :
    Mathproof.Problem18UnitaryFinalFactor20260930.standardHermitian (n+m)
      (appendCoordinates n m x) (appendCoordinates n m y)=
    sumForm (starRingAut : K ≃+* K)
      (Mathproof.Problem18UnitaryFinalFactor20260930.standardHermitian n)
      (Mathproof.Problem18UnitaryFinalFactor20260930.standardHermitian m) x y := by
  change Mathproof.Problem18UnitaryFinalFactor20260930.standardHermitian (n+m)
    (appendCoordinates n m x) (appendCoordinates n m y)=
    Mathproof.Problem18UnitaryFinalFactor20260930.standardHermitian n x.1 y.1+
      Mathproof.Problem18UnitaryFinalFactor20260930.standardHermitian m x.2 y.2
  rw [Mathproof.Problem18UnitaryFinalFactor20260930.standardHermitian_apply,
    Mathproof.Problem18UnitaryFinalFactor20260930.standardHermitian_apply,
    Mathproof.Problem18UnitaryFinalFactor20260930.standardHermitian_apply]
  unfold dotProduct
  change (∑ i,star (Fin.append x.1 x.2 i)*Fin.append y.1 y.2 i)=
    (∑ i,star (x.1 i)*y.1 i)+(∑ i,star (x.2 i)*y.2 i)
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right]

/-- The corresponding actual input-count transfer for the standard unitary ambient form. -/
theorem unitary_gram_family_count_lower {ι : Type*} [Fintype ι] {n m : ℕ}
    (B : ι → Form (starRingAut : K ≃+* K) (Fin n→K))
    (hB : ∀ i,(B i).SeparatingRight) (hinj : Function.Injective B)
    (e : ∀ i,(Fin n→K) ≃ₗ[K] (Fin n→K))
    (he : ∀ i x y,Mathproof.Problem18UnitaryFinalFactor20260930.standardHermitian n (e i x) (e i y)=B i x y)
    (P : ((Fin n→K) →ₗ[K] (Fin (n+m)→K)) → Prop)
    (hP : ∀ i j,(∀ x y,Mathproof.Problem18UnitaryFinalFactor20260930.standardHermitian (n+m) (j x) (j y)=B i x y) → P j) :
    Nat.card ι*Nat.card (Isometries (starRingAut : K ≃+* K)
      (Mathproof.Problem18UnitaryFinalFactor20260930.standardHermitian (K:=K) (n+m))) ≤
      Nat.card {j : (Fin n→K) →ₗ[K] (Fin (n+m)→K) // P j}*
        Nat.card (Isometries (starRingAut : K ≃+* K)
          (Mathproof.Problem18UnitaryFinalFactor20260930.standardHermitian (K:=K) m)) := by
  let E (i : ι) := ((e i).prodCongr (LinearEquiv.refl K (Fin m→K))).trans (appendCoordinates (K:=K) n m)
  apply gram_family_count_lower (starRingAut : K ≃+* K) B
    (Mathproof.Problem18UnitaryFinalFactor20260930.standardHermitian m)
    (Mathproof.Problem18UnitaryFinalFactor20260930.standardHermitian (n+m)) hB hinj E ?_ P hP
  intro i x y
  change Mathproof.Problem18UnitaryFinalFactor20260930.standardHermitian (n+m)
    (appendCoordinates n m (e i x.1,x.2)) (appendCoordinates n m (e i y.1,y.2))=_
  rw [append_hermitian_pairing,sumForm_apply,sumForm_apply,he]

end Unitary

end Representable

end Mathproof.Problem18GramEmbeddingCard20260930
end
end

-- Module 192/1686: Mathproof.Meta.Problem18UnitaryColumnCount20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
noncomputable section
namespace Mathproof.Problem18UnitaryColumnCount20260930
open Matrix
open Problem18Assembly
open Mathproof.Problem18UnitaryFinalFactor20260930
variable {K : Type*} [Field K] [StarRing K]

abbrev UnitSphere (n : ℕ) := {v : Fin n → K // star v ⬝ᵥ v=1}

def blockOne {n : ℕ} (V : Matrix (Fin n) (Fin n) K) : Matrix (Fin (n+1)) (Fin (n+1)) K :=
  fun i j => Fin.cases (Fin.cases 1 (fun _ => 0) j)
    (fun a => Fin.cases 0 (fun b => V a b) j) i

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
theorem blockOne_unitary_iff {n : ℕ} (V : Matrix (Fin n) (Fin n) K) :
    IsUnitary (blockOne V) ↔ IsUnitary V := by
  constructor
  · intro h
    ext i j
    have hh := congrFun (congrFun h i.succ) j.succ
    simpa [blockOne,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply,Fin.succ_inj] using hh
  · intro h
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;>
      refine Fin.cases ?_ (fun j => ?_) j
    · simp [blockOne,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply,Fin.succ_inj]
    · simp [blockOne,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply,Ne.symm (Fin.succ_ne_zero j)]
    · simp [blockOne,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply,Fin.succ_inj]
    · have hh := congrFun (congrFun h i) j
      simpa [blockOne,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply,Fin.succ_inj] using hh

theorem unitary_fix_column_block {n : ℕ} (U : Matrix (Fin (n+1)) (Fin (n+1)) K)
    (hU : IsUnitary U) (hc : ∀ i,U i 0=if i=0 then 1 else 0) :
    U=blockOne (fun i j => U i.succ j.succ) := by
  have hr (j : Fin (n+1)) : U 0 j=if 0=j then 1 else 0 := by
    have h := congrFun (congrFun hU 0) j
    simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,hc,Fin.sum_univ_succ,
      Matrix.one_apply] using h
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;>
    refine Fin.cases ?_ (fun j => ?_) j
  · simp [blockOne,hc]
  · simp [blockOne,hr,Ne.symm (Fin.succ_ne_zero j)]
  · simp [blockOne,hc]
  · rfl

noncomputable def unitaryColumn {n : ℕ} (U : Matrix.unitaryGroup (Fin (n+1)) K) :
    UnitSphere (K := K) (n+1) :=
  ⟨fun i => (U : Matrix (Fin (n+1)) (Fin (n+1)) K) i 0,by
    have h := congrFun (congrFun U.property.1 0) 0
    simpa [dotProduct,Matrix.mul_apply,Matrix.conjTranspose_apply] using h⟩

noncomputable def firstVector (n : ℕ) : UnitSphere (K := K) (n+1) :=
  ⟨Pi.single 0 1,by simp⟩

/-- The point stabilizer of the first unit vector is exactly the smaller unitary group. -/
noncomputable def firstColumnFiberEquiv (n : ℕ) :
    {U : Matrix.unitaryGroup (Fin (n+1)) K // unitaryColumn U=firstVector n} ≃
      Matrix.unitaryGroup (Fin n) K where
  toFun U :=
    ⟨fun i j => (U.val : Matrix (Fin (n+1)) (Fin (n+1)) K) i.succ j.succ,by
      apply Matrix.mem_unitaryGroup_iff'.mpr
      apply (blockOne_unitary_iff _).mp
      have hc (i : Fin (n+1)) : (U.val : Matrix (Fin (n+1)) (Fin (n+1)) K) i 0=if i=0 then 1 else 0 := by
        have h := congrFun (congrArg Subtype.val U.property) i
        simpa [unitaryColumn,firstVector,Pi.single_apply] using h
      rw [← unitary_fix_column_block _ U.val.property.1 hc]
      exact U.val.property.1⟩
  invFun V :=
    ⟨⟨blockOne V.val,Matrix.mem_unitaryGroup_iff'.mpr ((blockOne_unitary_iff _).mpr V.property.1)⟩,by
      apply Subtype.ext
      funext i
      refine Fin.cases ?_ (fun i => ?_) i <;> simp [unitaryColumn,firstVector,blockOne]⟩
  left_inv U := by
    apply Subtype.ext
    apply Subtype.ext
    symm
    apply unitary_fix_column_block _ U.val.property.1
    intro i
    have h := congrFun (congrArg Subtype.val U.property) i
    simpa [unitaryColumn,firstVector,Pi.single_apply] using h
  right_inv V := by
    apply Subtype.ext
    rfl

theorem column_kernel_eq_bot {n : ℕ} (v : Fin n → K) (hv : v≠0) :
    LinearMap.ker (Matrix.toLin' (fun i (_ : Fin 1) => v i))=⊥ := by
  apply LinearMap.ker_eq_bot.mpr
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨i,hi⟩ : ∃ i,v i≠0 := Function.ne_iff.mp hv
  have h := congrFun hx i
  change (∑ j : Fin 1,v i*x j)=0 at h
  simp only [Fin.sum_univ_one] at h
  have hx0 : x 0=0 := (mul_eq_zero.mp h).resolve_left hi
  funext j
  have hj : j=0 := Subsingleton.elim _ _
  simpa [hj] using hx0

variable {F : Type*} [Field F] [Fintype F] [Fintype K] [Algebra F K]

/-- Every unit vector is an actual first column of a unitary matrix. -/
theorem unitaryColumn_surjective
    (hcard : Nat.card K=Nat.card F^2)
    (hstar : ∀ x : K,star x=x^Nat.card F) (n : ℕ) :
    Function.Surjective (unitaryColumn (K := K) (n := n)) := by
  intro v
  let C : Matrix (Fin (n+1)) (Fin 1) K := fun i _ => (firstVector (K := K) n).val i
  let D : Matrix (Fin (n+1)) (Fin 1) K := fun i _ => v.val i
  have hnonzero (w : UnitSphere (K := K) (n+1)) : w.val≠0 := by
    intro h
    have hw := w.property
    simp [h] at hw
  have hk : LinearMap.ker C.toLin'=LinearMap.ker D.toLin' := by
    rw [column_kernel_eq_bot _ (hnonzero (firstVector n)),column_kernel_eq_bot _ (hnonzero v)]
  have hg : Cᴴ*C=Dᴴ*D := by
    ext i j
    change (star (firstVector (K := K) n).val ⬝ᵥ (firstVector n).val)=star v.val ⬝ᵥ v.val
    rw [(firstVector n).property,v.property]
  obtain ⟨U,hU,hUD⟩ := (final_unitary_factor_iff hcard hstar C D).mpr ⟨hk,hg⟩
  refine ⟨⟨U,Matrix.mem_unitaryGroup_iff'.mpr hU⟩,?_⟩
  apply Subtype.ext
  funext i
  have h := congrFun (congrFun hUD i) 0
  change (∑ k,U i k*(firstVector (K := K) n).val k)=v.val i at h
  simpa [unitaryColumn,firstVector,Fin.sum_univ_succ] using h

theorem unitaryColumn_mul {n : ℕ} (P Q : Matrix.unitaryGroup (Fin (n+1)) K) :
    (unitaryColumn (P*Q)).val=P.val *ᵥ (unitaryColumn Q).val := by
  funext i
  rfl

theorem unitaryColumn_one (n : ℕ) :
    unitaryColumn (1 : Matrix.unitaryGroup (Fin (n+1)) K)=firstVector n := by
  apply Subtype.ext
  funext i
  simp [unitaryColumn,firstVector,Matrix.one_apply,Pi.single_apply,eq_comm]

theorem unitaryColumn_mul_eq_iff {n : ℕ}
    (P Q : Matrix.unitaryGroup (Fin (n+1)) K) :
    unitaryColumn (P*Q)=unitaryColumn P ↔ unitaryColumn Q=firstVector n := by
  constructor
  · intro h
    apply Subtype.ext
    apply (unitaryEquiv P.val P.property.1).injective
    change P.val *ᵥ (unitaryColumn Q).val=P.val *ᵥ (firstVector n).val
    rw [← unitaryColumn_mul,← unitaryColumn_one,← unitaryColumn_mul,mul_one,h]
  · intro h
    apply Subtype.ext
    rw [unitaryColumn_mul,h,← unitaryColumn_one,← unitaryColumn_mul,mul_one]

/-- Every first-column fiber, at its actual unit vector, has the smaller unitary group cardinal. -/
noncomputable def columnFiberEquiv
    (hcard : Nat.card K=Nat.card F^2)
    (hstar : ∀ x : K,star x=x^Nat.card F) (n : ℕ)
    (v : UnitSphere (K := K) (n+1)) :
    {U : Matrix.unitaryGroup (Fin (n+1)) K // unitaryColumn U=v} ≃
      Matrix.unitaryGroup (Fin n) K := by
  let P := Classical.choose (unitaryColumn_surjective hcard hstar n v)
  have hP : unitaryColumn P=v := Classical.choose_spec (unitaryColumn_surjective hcard hstar n v)
  let e : {U : Matrix.unitaryGroup (Fin (n+1)) K // unitaryColumn U=firstVector n} ≃
      {U : Matrix.unitaryGroup (Fin (n+1)) K // unitaryColumn U=v} :=
    (Equiv.mulLeft P).subtypeEquiv (fun U => by
      change unitaryColumn U=firstVector n ↔ unitaryColumn (P*U)=v
      rw [← hP,unitaryColumn_mul_eq_iff])
  exact e.symm.trans (firstColumnFiberEquiv n)

/-- Exact unitary group recurrence from the true matrix fibers. -/
theorem unitary_card_recurrence
    (hcard : Nat.card K=Nat.card F^2)
    (hstar : ∀ x : K,star x=x^Nat.card F) (n : ℕ) :
    Nat.card (Matrix.unitaryGroup (Fin (n+1)) K)=
      Nat.card (UnitSphere (K := K) (n+1))*Nat.card (Matrix.unitaryGroup (Fin n) K) := by
  classical
  letI : Fintype (UnitSphere (K := K) (n+1)) := Fintype.ofFinite _
  have h := Nat.card_congr (Equiv.sigmaFiberEquiv (unitaryColumn (K := K) (n := n)))
  rw [Nat.card_sigma] at h
  have hc (v : UnitSphere (K := K) (n+1)) :
      Nat.card {U : Matrix.unitaryGroup (Fin (n+1)) K // unitaryColumn U=v}=
        Nat.card (Matrix.unitaryGroup (Fin n) K) :=
    Nat.card_congr (columnFiberEquiv hcard hstar n v)
  simp_rw [hc] at h
  simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card] using h.symm

end Mathproof.Problem18UnitaryColumnCount20260930
end
end

-- Module 193/1686: Mathproof.Meta.Problem18PrimaryNormCard20260930
section
namespace Mathproof.Problem18PrimaryNormCard20260930
open Classical

variable {F E : Type*} [Field F] [Field E] [Fintype F] [Fintype E]
  [Algebra F E] [StarRing E]

end Mathproof.Problem18PrimaryNormCard20260930
end

-- Module 194/1686: Mathproof.Meta.Problem18NormVectorCard20260930
section
namespace Mathproof.Problem18NormVectorCard20260930
noncomputable section
open Classical
open scoped BigOperators
variable {F E : Type*} [Field F] [Field E] [Fintype F] [Fintype E] [Algebra F E]

noncomputable def nonzeroNormFiberEquiv (y : F) (hy : y ≠ 0) :
    {z : E // Algebra.norm F z=y} ≃
      {z : Eˣ // Units.map (Algebra.norm F (S := E)) z=Units.mk0 y hy} where
  toFun z := ⟨Units.mk0 z.val (by
      intro hz; apply hy; simpa [hz] using z.property.symm),by
    apply Units.ext; exact z.property⟩
  invFun z := ⟨z.val.val,congrArg Units.val z.property⟩
  left_inv z := by apply Subtype.ext; rfl
  right_inv z := by apply Subtype.ext; apply Units.ext; rfl

theorem scalar_norm_fiber_card
    (hcard : Nat.card E=Nat.card F^2) (y : F) :
    Nat.card {z : E // Algebra.norm F z=y}=if y=0 then 1 else Nat.card F+1 := by
  by_cases hy : y=0
  · subst y
    simp only [Algebra.norm_eq_zero_iff,if_true,Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_eq 0
  · rw [if_neg hy,Nat.card_congr (nonzeroNormFiberEquiv y hy),Nat.card_eq_fintype_card,
      Fintype.card_subtype,Nat.card_eq_fintype_card]
    exact FiniteFieldOrthogonalUnitaryTI.norm_units_fiber_card
      (by simpa only [Nat.card_eq_fintype_card] using hcard) (Units.mk0 y hy)

noncomputable def normSum {n : ℕ} (v : Fin n → E) : F := ∑ i,Algebra.norm F (v i)

noncomputable def normVectorCount (n : ℕ) (y : F) : ℤ :=
  Nat.card {v : Fin n → E // normSum v=y}

noncomputable def normVectorSuccEquiv (n : ℕ) (y : F) :
    {v : Fin (n+1) → E // normSum v=y} ≃
      Σ v : Fin n → E,{z : E // Algebra.norm F z=y-normSum v} where
  toFun v := ⟨Fin.tail v.val,⟨v.val 0,by
    have h:=v.property
    simp only [normSum,Fin.sum_univ_succ] at h
    exact eq_sub_iff_add_eq.mpr h⟩⟩
  invFun v := ⟨Fin.cons v.2.val v.1,by
    simp only [normSum,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
    exact (eq_sub_iff_add_eq.mp v.2.property)⟩
  left_inv v := by apply Subtype.ext; exact Fin.cons_self_tail v.val
  right_inv v := by cases v; rfl

/-- Exact recurrence from the genuine scalar norm fibers. -/
theorem normVectorCount_succ (hcard : Nat.card E=Nat.card F^2) (n : ℕ) (y : F) :
    normVectorCount (E := E) (n+1) y =
      (Nat.card F+1 : ℤ)*(Nat.card F : ℤ)^(2*n) -
        Nat.card F*normVectorCount (E := E) n y := by
  unfold normVectorCount
  rw [Nat.card_congr (normVectorSuccEquiv n y),Nat.card_sigma,Nat.cast_sum]
  simp_rw [scalar_norm_fiber_card hcard]
  have he (v : Fin n → E) :
      ((if y-normSum v=0 then 1 else Nat.card F+1 : ℕ) : ℤ) =
        (Nat.card F+1 : ℤ) - Nat.card F*(if normSum v=y then 1 else 0) := by
    by_cases hv : normSum v=y
    · simp [hv]
    · have hz : y-normSum v ≠ 0 := by intro h; exact hv (sub_eq_zero.mp h).symm
      simp [hv,hz]
  simp_rw [he]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum]
  have hs : (∑ v : Fin n → E,if normSum v=y then (1:ℤ) else 0) =
      Nat.card {v : Fin n → E // normSum v=y} := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    simp only [Finset.sum_boole]
  rw [hs]
  congr 1
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin]
  rw [← Nat.card_eq_fintype_card (α := E),hcard]
  push_cast
  ring

@[simp] theorem normVectorCount_zero_one : normVectorCount (E := E) 0 (1:F)=0 := by
  unfold normVectorCount normSum
  simp

/-- Exact norm-one vector count without natural subtraction ambiguities. -/
theorem norm_one_count_scaled (hcard : Nat.card E=Nat.card F^2) (n : ℕ) :
    (Nat.card F : ℤ)*normVectorCount (E := E) n (1:F) =
      (Nat.card F : ℤ)^(2*n) - (-(Nat.card F : ℤ))^n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [normVectorCount_succ hcard]
      have hp : (Nat.card F : ℤ)^(2*(n+1)) =
          (Nat.card F : ℤ)^(2*n)*(Nat.card F : ℤ)^2 := by rw [show 2*(n+1)=2*n+2 by omega,pow_add]
      rw [hp,pow_succ]
      linear_combination -(Nat.card F : ℤ)*ih

/-- Positive-dimensional form of the exact unit-vector count. -/
theorem norm_one_count (hcard : Nat.card E=Nat.card F^2) (n : ℕ) :
    normVectorCount (E := E) (n+1) (1:F) =
      (Nat.card F : ℤ)^(2*n+1) - (-1:ℤ)^(n+1)*(Nat.card F : ℤ)^n := by
  have h:=norm_one_count_scaled hcard (n+1)
  have hq : (Nat.card F : ℤ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := F)).ne'
  apply mul_left_cancel₀ hq
  rw [h]
  rw [neg_pow]
  rw [show 2*(n+1)=(2*n+1)+1 by omega,pow_succ,pow_succ]
  ring

/-- Actual Hermitian unit vectors are exactly the norm-sum fiber over one. -/
noncomputable def normStarVectorEquiv [StarRing E]
    (hcard : Nat.card E=Nat.card F^2) (hstar : ∀ z : E,star z=z^Nat.card F) (n : ℕ) :
    {v : Fin n → E // normSum v=(1:F)} ≃
      {v : Fin n → E // ∑ i,star (v i)*v i=1} :=
  Equiv.subtypeEquivRight fun v => by
    constructor
    · intro h
      have he:=congrArg (algebraMap F E) h
      simpa only [normSum,map_sum,FiniteFieldOrthogonalUnitaryTI.quadratic_norm hcard hstar,map_one] using he
    · intro h
      apply (algebraMap F E).injective
      simpa only [normSum,map_sum,FiniteFieldOrthogonalUnitaryTI.quadratic_norm hcard hstar,map_one] using h

/-- Exact count for the genuine first-column unitary-group event. -/
theorem star_unit_vector_card [StarRing E]
    (hcard : Nat.card E=Nat.card F^2) (hstar : ∀ z : E,star z=z^Nat.card F) (n : ℕ) :
    (Nat.card {v : Fin (n+1) → E // ∑ i,star (v i)*v i=1} : ℤ) =
      (Nat.card F : ℤ)^(2*n+1) - (-1:ℤ)^(n+1)*(Nat.card F : ℤ)^n := by
  rw [← Nat.card_congr (normStarVectorEquiv hcard hstar (n+1))]
  exact norm_one_count hcard n

end
end Mathproof.Problem18NormVectorCard20260930
end

-- Module 195/1686: Mathproof.Meta.Problem18UnitaryOrder20260930
section
namespace Mathproof.Problem18UnitaryOrder20260930

open scoped BigOperators
open Problem18UnitaryColumnCount20260930 Problem18NormVectorCard20260930

variable {F K : Type*} [Field F] [Field K] [Fintype F] [Fintype K]
  [Algebra F K] [StarRing K]

/-- The zero-dimensional unitary group consists of its identity. -/
theorem unitary_card_zero : Nat.card (Matrix.unitaryGroup (Fin 0) K)=1 := by
  exact Nat.card_unique

/-- Exact order as a product of the actual first-column orbit sizes. -/
theorem unitary_order_product
    (hcard : Nat.card K=Nat.card F^2)
    (hstar : ∀ x : K,star x=x^Nat.card F) (n : ℕ) :
    (Nat.card (Matrix.unitaryGroup (Fin n) K) : ℤ)=
      ∏ k ∈ Finset.range n,
        ((Nat.card F : ℤ)^(2*k+1)-(-1:ℤ)^(k+1)*(Nat.card F : ℤ)^k) := by
  induction n with
  | zero => simp [unitary_card_zero]
  | succ n ih =>
      rw [unitary_card_recurrence hcard hstar,Nat.cast_mul,ih,Finset.prod_range_succ]
      have hs := star_unit_vector_card (E := K) hcard hstar n
      change (Nat.card (UnitSphere (K := K) (n+1)) : ℤ)=_ at hs
      rw [hs,mul_comm]

/-- The usual factored unitary order, with no assumed transitivity or group cardinal. -/
theorem unitary_order_factored_product
    (hcard : Nat.card K=Nat.card F^2)
    (hstar : ∀ x : K,star x=x^Nat.card F) (n : ℕ) :
    (Nat.card (Matrix.unitaryGroup (Fin n) K) : ℤ)=
      ∏ k ∈ Finset.range n,
        ((Nat.card F : ℤ)^k*((Nat.card F : ℤ)^(k+1)-(-1:ℤ)^(k+1))) := by
  rw [unitary_order_product hcard hstar]
  apply Finset.prod_congr rfl
  intro k hk
  rw [show 2*k+1=k+(k+1) by omega,pow_add]
  ring

end Mathproof.Problem18UnitaryOrder20260930
end

-- Module 196/1686: Mathproof.Meta.Problem18ClassicalOrderRatios20260930
section
namespace Mathproof.Problem18ClassicalOrderRatios20260930
noncomputable section
open scoped BigOperators

/-- Normalized unitary-order factor. -/
def unitaryFactor (q : ℝ) (k : ℕ) : ℝ := 1-(-1:ℝ)^(k+1)/q^(k+1)

private theorem factored_product_normalization (q : ℝ) (hq : q ≠ 0) (n : ℕ) :
    (∏ k ∈ Finset.range n,q^k*(q^(k+1)-(-1:ℝ)^(k+1))) =
      q^(n^2)*∏ k ∈ Finset.range n,unitaryFactor q k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ,Finset.prod_range_succ,ih]
    have hf : q^n*(q^(n+1)-(-1:ℝ)^(n+1))=q^(2*n+1)*unitaryFactor q n := by
      rw [show 2*n+1=n+(n+1) by omega,pow_add,unitaryFactor]
      field_simp
      <;> ring
    rw [hf,show (n+1)^2=n^2+(2*n+1) by ring,pow_add]
    ring

/-- Exact normalized product for the actual finite unitary matrix group. -/
theorem unitary_order_normalized {F K : Type*} [Field F] [Field K]
    [Fintype F] [Fintype K] [Algebra F K] [StarRing K]
    (hcard : Nat.card K=Nat.card F^2)
    (hstar : ∀ x : K,star x=x^Nat.card F) (n : ℕ) :
    (Nat.card (Matrix.unitaryGroup (Fin n) K) : ℝ)=
      (Nat.card F : ℝ)^(n^2)*∏ k ∈ Finset.range n,unitaryFactor (Nat.card F) k := by
  have h := Problem18UnitaryOrder20260930.unitary_order_factored_product hcard hstar n
  have hr : (Nat.card (Matrix.unitaryGroup (Fin n) K) : ℝ)=
      ∏ k ∈ Finset.range n,(Nat.card F : ℝ)^k*((Nat.card F : ℝ)^(k+1)-(-1:ℝ)^(k+1)) := by
    exact_mod_cast h
  rw [hr,factored_product_normalization]
  exact_mod_cast (Nat.card_pos (α := F)).ne'

/-- Jev round24 selected exponential majorization of the actual finite product. -/
theorem finite_product_error {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδhalf : δ ≤ 1/2)
    (hs : ∑ i ∈ s,|f i| ≤ δ) : |∏ i ∈ s,(1+f i)-1| ≤ 2*δ := by
  have he : |∏ i ∈ s,(1+f i)-1| ≤ Real.exp (∑ i ∈ s,|f i|)-1 := by
    simpa only [Real.norm_eq_abs] using s.norm_prod_one_add_sub_one_le f
  calc
    _ ≤ Real.exp δ-1 := he.trans (sub_le_sub_right (Real.exp_le_exp.mpr hs) 1)
    _ ≤ 1/(1-δ)-1 := sub_le_sub_right
      (Real.exp_bound_div_one_sub_of_interval hδ (by linarith)) 1
    _ ≤ 2*δ := by
      apply sub_le_iff_le_add.mpr
      apply (div_le_iff₀ (by linarith : 0 < 1-δ)).mpr
      nlinarith

private theorem shifted_geometric_sum_le (r : ℝ) (hr : 0 ≤ r) (hrhalf : r ≤ 1/2)
    (n m : ℕ) : ∑ k ∈ Finset.range m,r^(n+k+1) ≤ r^n := by
  have hs : 0 ≤ ∑ k ∈ Finset.range m,r^k := Finset.sum_nonneg fun k hk => pow_nonneg hr k
  have hg := geom_sum_mul_neg r m
  have hm : r*(∑ k ∈ Finset.range m,r^k) ≤
      (1-r)*(∑ k ∈ Finset.range m,r^k) :=
    mul_le_mul_of_nonneg_right (by linarith) hs
  have hb : r*(∑ k ∈ Finset.range m,r^k) ≤ 1 := by
    nlinarith [pow_nonneg hr m]
  have he : (∑ k ∈ Finset.range m,r^(n+k+1))=
      r^n*(r*∑ k ∈ Finset.range m,r^k) := by
    simp_rw [show ∀ k : ℕ,n+k+1=n+(k+1) by omega,pow_add,pow_succ]
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [he]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hb (pow_nonneg hr n)

/-- Uniform near-one bound for a signed geometric product tail. -/
theorem signed_tail_product_le (r : ℝ) (hr : 0 ≤ r) (hrhalf : r ≤ 1/2)
    (n m : ℕ) (hn : 1 ≤ n) :
    |∏ k ∈ Finset.range m,(1-(-1:ℝ)^(n+k+1)*r^(n+k+1))-1| ≤ 2*r^n := by
  have hpow : r^n ≤ 1/2 := by
    calc r^n ≤ r^1 := pow_le_pow_of_le_one hr (by linarith) hn
         _ ≤ 1/2 := by simpa using hrhalf
  have hs : (∑ k ∈ Finset.range m,|-((-1:ℝ)^(n+k+1)*r^(n+k+1))|) ≤ r^n := by
    simpa only [abs_neg,abs_mul,abs_pow,abs_one,one_pow,one_mul,abs_of_nonneg hr]
      using shifted_geometric_sum_le r hr hrhalf n m
  simpa only [sub_eq_add_neg] using
    finite_product_error (Finset.range m) (fun k => -((-1:ℝ)^(n+k+1)*r^(n+k+1)))
      (r^n) (pow_nonneg hr n) hpow hs

/-- The actual unitary order factors have a tail error at most 2 q^(-n). -/
theorem unitary_tail_product_le (q : ℝ) (hq : 2 ≤ q) (n m : ℕ) (hn : 1 ≤ n) :
    |∏ k ∈ Finset.range m,unitaryFactor q (n+k)-1| ≤ 2*(q^n)⁻¹ := by
  have hq0 : 0 < q := by linarith
  have hr : q⁻¹ ≤ (1/2:ℝ) := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ hq0).mpr
    linarith
  simpa only [unitaryFactor,div_eq_mul_inv,inv_pow] using
    signed_tail_product_le q⁻¹ (inv_nonneg.mpr hq0.le) hr n m hn

/-- Exact ratio of actual unitary group orders after removing a primary block. -/
theorem unitary_order_ratio_tail {F K : Type*} [Field F] [Field K]
    [Fintype F] [Fintype K] [Algebra F K] [StarRing K]
    (hcard : Nat.card K=Nat.card F^2)
    (hstar : ∀ x : K,star x=x^Nat.card F) (n m : ℕ) :
    (Nat.card (Matrix.unitaryGroup (Fin (n+m)) K) : ℝ) /
      ((Nat.card (Matrix.unitaryGroup (Fin n) K) : ℝ)*(Nat.card F : ℝ)^((n+m)^2-n^2)) =
        ∏ k ∈ Finset.range m,unitaryFactor (Nat.card F) (n+k) := by
  have hq : (Nat.card F : ℝ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := F)).ne'
  have hg : (Nat.card (Matrix.unitaryGroup (Fin n) K) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := Matrix.unitaryGroup (Fin n) K)).ne'
  apply (div_eq_iff (mul_ne_zero hg (pow_ne_zero _ hq))).mpr
  rw [unitary_order_normalized hcard hstar,unitary_order_normalized hcard hstar,
    Finset.prod_range_add]
  have hle : n^2 ≤ (n+m)^2 := Nat.pow_le_pow_left (by omega) 2
  have hp : (Nat.card F : ℝ)^((n+m)^2)=
      (Nat.card F : ℝ)^(n^2)*(Nat.card F : ℝ)^((n+m)^2-n^2) := by
    rw [← pow_add,Nat.add_sub_of_le hle]
  rw [hp]
  ring

/-- Uniform relative error for the actual finite unitary-group order quotient. -/
theorem unitary_order_ratio_error {F K : Type*} [Field F] [Field K]
    [Fintype F] [Fintype K] [Algebra F K] [StarRing K]
    (hcard : Nat.card K=Nat.card F^2)
    (hstar : ∀ x : K,star x=x^Nat.card F) (n m : ℕ) (hn : 1 ≤ n) :
    |(Nat.card (Matrix.unitaryGroup (Fin (n+m)) K) : ℝ) /
      ((Nat.card (Matrix.unitaryGroup (Fin n) K) : ℝ)*(Nat.card F : ℝ)^((n+m)^2-n^2))-1| ≤
        2*((Nat.card F : ℝ)^n)⁻¹ := by
  rw [unitary_order_ratio_tail hcard hstar]
  exact unitary_tail_product_le _ (by
    have h := Fintype.one_lt_card (α := F)
    rw [← Nat.card_eq_fintype_card] at h
    exact_mod_cast h) n m hn

end
end Mathproof.Problem18ClassicalOrderRatios20260930
end

-- Module 197/1686: Mathproof.Meta.Problem18ClassicalOrbitBoundary20260930
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18ClassicalOrbitBoundary20260930
open Matrix
open Mathproof.Problem18UnitaryFinalFactor20260930
open Problem18Assembly
variable {K : Type*} [Field K] [Fintype K] [StarRing K]

noncomputable def matrixHermitian {n : ℕ} (H : Matrix (Fin n) (Fin n) K) :
    (Fin n → K) →ₛₗ[starRingEnd K] (Fin n → K) →ₗ[K] K :=
  H.toLinearMap₂'Aux (starRingEnd K) (RingHom.id K)

theorem matrixHermitian_apply {n : ℕ} (H : Matrix (Fin n) (Fin n) K)
    (x y : Fin n → K) : matrixHermitian H x y = star x ⬝ᵥ (H *ᵥ y) := by
  simp only [matrixHermitian, Matrix.toLinearMap₂'Aux, LinearMap.mk₂'ₛₗ_apply,
    RingHom.id_apply, starRingEnd_apply, smul_eq_mul, dotProduct, mulVec,
    Pi.star_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem matrixHermitian_symm {n : ℕ} {H : Matrix (Fin n) (Fin n) K}
    (hH : H.IsHermitian) : (matrixHermitian H).IsSymm := by
  constructor
  intro x y
  simp only [matrixHermitian_apply, dotProduct, mulVec, Pi.star_apply,
    Finset.mul_sum, starRingEnd_apply, star_sum, star_mul, star_star]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hh : star (H j i) = H i j := congrFun (congrFun hH i) j
  rw [hh]
  ring

theorem matrixHermitian_separating {n : ℕ} {H : Matrix (Fin n) (Fin n) K}
    (hH : H.det ≠ 0) : (matrixHermitian H).SeparatingLeft := by
  classical
  letI : Invertible H := Matrix.invertibleOfIsUnitDet H (isUnit_iff_ne_zero.mpr hH)
  intro x hx
  funext i
  have h := hx (⅟H *ᵥ Pi.single i 1)
  rw [matrixHermitian_apply, Matrix.mulVec_mulVec, mul_invOf_self,
    Matrix.one_mulVec] at h
  simpa using h

variable {F : Type*} [Field F] [Fintype F] [Algebra F K]

theorem exists_gram_factor
    (hcard : Nat.card K = Nat.card F ^ 2)
    (hstar : ∀ x : K, star x = x ^ Nat.card F)
    {n : ℕ} (H : Matrix (Fin n) (Fin n) K)
    (hH : H.IsHermitian) (hd : H.det ≠ 0) :
    ∃ P : Matrix (Fin n) (Fin n) K, P.det ≠ 0 ∧ Pᴴ * P = H := by
  classical
  obtain ⟨e, he⟩ := Problem18HermitianRegularWitt20260929.exists_isometry_equiv_of_finrank_eq
    hcard hstar (matrixHermitian H) (standardHermitian n)
    (matrixHermitian_symm hH) (standardHermitian_symm n)
    (matrixHermitian_separating hd) (standardHermitian_separating n) rfl
  let P := e.toLinearMap.toMatrix'
  have hP (x : Fin n → K) : P *ᵥ x = e x := by
    change (Matrix.toLin' e.toLinearMap.toMatrix') x = e x
    rw [Matrix.toLin'_toMatrix']
    rfl
  have hg : Pᴴ * P = H := by
    ext i j
    have h := he (Pi.single i 1) (Pi.single j 1)
    rw [← hP, ← hP, standardHermitian_pullback, matrixHermitian_apply] at h
    simpa using h
  refine ⟨P, ?_, hg⟩
  intro hz
  have h := congrArg Matrix.det hg
  simp [Matrix.det_mul, hz] at h
  exact hd h.symm

open FiniteFieldOrthogonalUnitaryTI (hermitianReindexEquiv
  hermitian_nonsingular_fraction_lower_bound card_hermitian rectangular_matrix_card)

/-- Uniform upper bound at the natural unitary group scale, in every characteristic. -/
theorem unitary_card_upper_bound
    (hcard : Nat.card K = Nat.card F ^ 2)
    (hstar : ∀ x : K, star x = x ^ Nat.card F) (n : ℕ) :
    (Nat.card {U : Matrix (Fin n) (Fin n) K // IsUnitary U} : ℝ) ≤
      3*(Fintype.card F : ℝ)^(n^2) := by
  classical
  have he : {U : Matrix (Fin n) (Fin n) K // IsUnitary U} ≃ Matrix.unitaryGroup (Fin n) K :=
    { toFun := fun U => ⟨U.val,Matrix.mem_unitaryGroup_iff'.mpr U.property⟩
      invFun := fun U => ⟨U.val,Matrix.mem_unitaryGroup_iff'.mp U.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr he,Mathproof.Problem18ClassicalOrderRatios20260930.unitary_order_normalized hcard hstar]
  let q : ℝ := Nat.card F
  have hq : 2≤q := by
    have hh : 2≤Nat.card F := by simpa only [Nat.card_eq_fintype_card] using Nat.succ_le_of_lt (Fintype.one_lt_card (α:=F))
    change (2:ℝ) ≤ (Nat.card F:ℝ)
    exact_mod_cast hh
  have hq0 : 0<q := by linarith
  have hinv : q⁻¹≤(1/2:ℝ) := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ hq0).mpr
    linarith
  have hp : (∏ k ∈ Finset.range n,Mathproof.Problem18ClassicalOrderRatios20260930.unitaryFactor q k)≤3 := by
    cases n with
    | zero => norm_num
    | succ n =>
      rw [Finset.prod_range_succ']
      have ht := (abs_le.mp (Mathproof.Problem18ClassicalOrderRatios20260930.unitary_tail_product_le q hq 1 n (by omega))).2
      simp only [pow_one] at ht
      have ht' : (∏ k ∈ Finset.range n,Mathproof.Problem18ClassicalOrderRatios20260930.unitaryFactor q (k+1))≤2 := by
        simpa only [Nat.add_comm,pow_one] using (show
          (∏ k ∈ Finset.range n,Mathproof.Problem18ClassicalOrderRatios20260930.unitaryFactor q (1+k))≤2 by linarith)
      have h0 : Mathproof.Problem18ClassicalOrderRatios20260930.unitaryFactor q 0=1+q⁻¹ := by
        simp [Mathproof.Problem18ClassicalOrderRatios20260930.unitaryFactor,div_eq_mul_inv]
      rw [h0]
      have h := mul_le_mul_of_nonneg_left ht' (by positivity : 0≤1+q⁻¹)
      nlinarith
  have hh := mul_le_mul_of_nonneg_left hp (pow_nonneg hq0.le (n^2))
  simpa only [q,Nat.card_eq_fintype_card,mul_comm] using hh

end Mathproof.Problem18ClassicalOrbitBoundary20260930
end
end

-- Module 198/1686: Mathproof.Meta.Problem18UnitaryGramDensity20260930
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18UnitaryGramDensity20260930
open Matrix
open Mathproof.Problem18GramEmbeddingCard20260930
open Mathproof.Problem18ClassicalOrbitBoundary20260930
open Mathproof.Problem18FormEmbeddingFiber20260930
open Mathproof.Problem18UnitaryFinalFactor20260930
open Mathproof.Problem18DimensionOneBoundary20260930
variable {K : Type} [Field K] [Fintype K] [StarRing K] {n m : ℕ}

abbrev GoodGram (n : ℕ) :=
  {H : Matrix (Fin n) (Fin n) K // H.IsHermitian ∧ H.det≠0 ∧ Squarefree H.charpoly}

theorem matrixHermitian_injective : Function.Injective (matrixHermitian (K:=K) (n:=n)) := by
  intro M N h
  ext i j
  have hh := LinearMap.congr_fun (LinearMap.congr_fun h (Pi.single i 1)) (Pi.single j 1)
  simpa [matrixHermitian_apply] using hh

theorem matrixHermitian_separatingRight (H : Matrix (Fin n) (Fin n) K) (hH : H.det≠0) :
    (matrixHermitian H).SeparatingRight := by
  intro y hy
  have hi : Function.Injective (fun x => H*ᵥx) := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hH))
  apply hi
  change H*ᵥy=H*ᵥ0
  rw [Matrix.mulVec_zero]
  funext i
  have hh := hy (Pi.single i 1)
  simpa [matrixHermitian_apply] using hh

/-- Literal coordinate equivalence between standard form isometries and unitary matrices. -/
def standardIsometryEquiv (n : ℕ) :
    Isometries (starRingAut : K ≃+* K) (standardHermitian (K:=K) n) ≃
      {U : Matrix (Fin n) (Fin n) K // Problem18Assembly.IsUnitary U} where
  toFun e := ⟨e.val.toLinearMap.toMatrix',by
    have he (x : Fin n→K) : e.val.toLinearMap.toMatrix'*ᵥx=e.val x := by
      change (Matrix.toLin' e.val.toLinearMap.toMatrix') x=e.val x
      rw [Matrix.toLin'_toMatrix']
      rfl
    have h := (gram_eq_iff_pairing_eq e.val.toLinearMap.toMatrix' (1:Matrix (Fin n) (Fin n) K)).mp
      (fun x y => by simpa only [he,Matrix.one_mulVec] using e.property x y)
    simpa only [Problem18Assembly.IsUnitary,Matrix.conjTranspose_one,Matrix.one_mul] using h⟩
  invFun U := ⟨unitaryEquiv U.val U.property,unitaryEquiv_preserves U.val U.property⟩
  left_inv e := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    change (Matrix.toLin' e.val.toLinearMap.toMatrix') x=e.val x
    rw [Matrix.toLin'_toMatrix']
    rfl
  right_inv U := by
    apply Subtype.ext
    exact LinearMap.toMatrix'_toLin' U.val

variable {F : Type*} [Field F] [Fintype F] [Algebra F K]

/-- Every actual regular squarefree Hermitian Gram matrix contributes an actual ambient
unitary orbit of rectangular inputs, with the literal coordinate complement. -/
theorem unitary_good_gram_count
    (hcard : Nat.card K=Nat.card F^2) (hstar : ∀ x : K,star x=x^Nat.card F) :
    Nat.card (GoodGram (K:=K) n)*
      Nat.card (Isometries (starRingAut : K ≃+* K) (standardHermitian (K:=K) (n+m))) ≤
      Nat.card {A : Matrix (Fin (n+m)) (Fin n) K // UnitaryGood A}*
        Nat.card (Isometries (starRingAut : K ≃+* K) (standardHermitian (K:=K) m)) := by
  classical
  let I := GoodGram (K:=K) n
  letI : Fintype I := Fintype.ofFinite I
  let B (i : I) : Form (starRingAut : K ≃+* K) (Fin n→K) := matrixHermitian i.val
  have hex (i : I) : ∃ e : (Fin n→K) ≃ₗ[K] (Fin n→K),∀ x y,
      standardHermitian n (e x) (e y)=B i x y :=
    Problem18HermitianRegularWitt20260929.exists_isometry_equiv_of_finrank_eq hcard hstar
      (matrixHermitian i.val) (standardHermitian n) (matrixHermitian_symm i.property.1)
      (standardHermitian_symm n) (matrixHermitian_separating i.property.2.1)
      (standardHermitian_separating n) rfl
  choose e he using hex
  let P (j : (Fin n→K) →ₗ[K] (Fin (n+m)→K)) := UnitaryGood j.toMatrix'
  have hB : Function.Injective B := by
    intro i j h
    exact Subtype.ext (matrixHermitian_injective h)
  have hc := unitary_gram_family_count_lower (K:=K) (n:=n) (m:=m) B
    (fun i => matrixHermitian_separatingRight i.val i.property.2.1) hB e he P
  have hh : Nat.card I*
      Nat.card (Isometries (starRingAut : K ≃+* K) (standardHermitian (K:=K) (n+m))) ≤
      Nat.card {j : (Fin n→K) →ₗ[K] (Fin (n+m)→K) // P j}*
        Nat.card (Isometries (starRingAut : K ≃+* K) (standardHermitian (K:=K) m)) := by
    apply hc
    intro i j hj
    have hJx (x : Fin n→K) : j.toMatrix'*ᵥx=j x := by
      change (Matrix.toLin' j.toMatrix') x=j x
      rw [Matrix.toLin'_toMatrix']
    have hg : j.toMatrix'ᴴ*j.toMatrix'=i.val := by
      ext a b
      have h := hj (Pi.single a 1) (Pi.single b 1)
      change standardHermitian (n+m) (j (Pi.single a 1)) (j (Pi.single b 1))=
        matrixHermitian i.val (Pi.single a 1) (Pi.single b 1) at h
      rw [← hJx,← hJx,standardHermitian_pullback,matrixHermitian_apply] at h
      simpa using h
    change UnitaryGood j.toMatrix'
    exact ⟨by rw [hg]; exact i.property.2.1,by rw [hg]; exact i.property.2.2⟩
  have E : {j : (Fin n→K) →ₗ[K] (Fin (n+m)→K) // P j} ≃
      {A : Matrix (Fin (n+m)) (Fin n) K // UnitaryGood A} :=
    { toFun := fun j => ⟨j.val.toMatrix',j.property⟩
      invFun := fun A => ⟨A.val.toLin',by simpa only [P,LinearMap.toMatrix'_toLin'] using A.property⟩
      left_inv := by intro j; apply Subtype.ext; exact Matrix.toLin'_toMatrix' j.val
      right_inv := by intro A; apply Subtype.ext; exact LinearMap.toMatrix'_toLin' A.val }
  rwa [Nat.card_congr E] at hh

end Mathproof.Problem18UnitaryGramDensity20260930
end
end

-- Module 199/1686: Mathproof.Meta.Problem18UnitaryOperatorDensity20260930
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18UnitaryOperatorDensity20260930
open Matrix Polynomial
open scoped BigOperators
open Mathproof.Problem18MonicDivisibilityBoundary20260930
open Mathproof.Problem18SquarefreeSieveBoundary20260930
open Mathproof.Problem18PolynomialWeightBoundary20260930
open Mathproof.Problem18UnitaryPolynomialOperatorLower20260930
open Mathproof.Problem18UnitaryGramDensity20260930
open Mathproof.Problem18UnitaryFinalFactor20260930
open Mathproof.Problem18PrimaryOperatorOrbit20260930
variable {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K]
  [Algebra F K] [StarRing K]

/-- Standard-Hermitian self-adjointness is the literal matrix Hermitian condition. -/
theorem standard_selfAdjoint_matrix {n : ℕ} (S : Module.End K (Fin n→K))
    (hS : ∀ x y,standardHermitian n (S x) y=standardHermitian n x (S y)) :
    S.toMatrix'.IsHermitian := by
  ext i j
  have h := hS (Pi.single i 1) (Pi.single j 1)
  simpa [standardHermitian_apply,Matrix.conjTranspose_apply,LinearMap.toMatrix'_apply] using h

theorem matrix_charpoly {n : ℕ} (S : Module.End K (Fin n→K)) :
    S.toMatrix'.charpoly=S.charpoly := by
  rw [← Matrix.charpoly_toLin',Matrix.toLin'_toMatrix']

/-- Sum the actual disjoint characteristic-polynomial fibers, then convert operators to
literal Hermitian matrices. No uniform characteristic-polynomial distribution is assumed. -/
theorem goodGram_mass_lower (hcard : Nat.card K=Nat.card F^2)
    (hstar : ∀ x : K,star x=x^Nat.card F) (n : ℕ) (hn : 2≤n) :
    Real.exp (-72)/48*
      (Nat.card (isometrySubgroup (fun x y => standardHermitian (K:=K) n x y)):ℝ) ≤
        Nat.card (GoodGram (K:=K) n) := by
  classical
  let I := {f : MonicDegree (K:=F) n // Good f ∧ weight f≤36}
  letI : Fintype I := Fintype.ofFinite I
  let O (f : I) := {S : Module.End K (Fin n→K) //
    S.charpoly=f.val.val.map (algebraMap F K) ∧
      ∀ x y,standardHermitian n (S x) y=standardHermitian n x (S y)}
  letI : Finite (Module.End K (Fin n→K)) :=
    Finite.of_injective LinearMap.toMatrix' LinearMap.toMatrix'.injective
  letI (f : I) : Fintype (O f) := Fintype.ofFinite (O f)
  have hmap (f : I) : Squarefree (f.val.val.map (algebraMap F K)) :=
    ((PerfectField.separable_iff_squarefree.mpr f.property.1.1).map).squarefree
  have hzero (f : I) : (f.val.val.map (algebraMap F K)).coeff 0≠0 := by
    rw [Polynomial.coeff_map,_root_.map_ne_zero]
    exact fun h => f.property.1.2 (Polynomial.X_dvd_iff.mpr h)
  let J : (Σ f : I,O f)→GoodGram (K:=K) n := fun z =>
    ⟨z.2.val.toMatrix',standard_selfAdjoint_matrix _ z.2.property.2,
      by
        rw [Matrix.det_eq_sign_charpoly_coeff,matrix_charpoly,z.2.property.1]
        exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (hzero z.1),
      by rw [matrix_charpoly,z.2.property.1]; exact hmap z.1⟩
  have hi : Function.Injective J := by
    rintro ⟨f,S⟩ ⟨g,T⟩ h
    have hST : S.val=T.val := LinearMap.toMatrix'.injective (congrArg Subtype.val h)
    have hfg : f=g := by
      apply Subtype.ext
      apply Subtype.ext
      apply Polynomial.map_injective (algebraMap F K) (algebraMap F K).injective
      exact S.property.1.symm.trans ((congrArg (fun U : Module.End K (Fin n→K) => U.charpoly) hST).trans T.property.1)
    subst g
    exact congrArg (Sigma.mk f) (Subtype.ext hST)
  have hc : (∑ f : I,(Nat.card (O f):ℝ))≤Nat.card (GoodGram (K:=K) n) := by
    have hh := Nat.card_le_card_of_injective J hi
    rw [Nat.card_sigma] at hh
    exact_mod_cast hh
  let U : ℝ := Nat.card (isometrySubgroup (fun x y => standardHermitian (K:=K) n x y))
  let q : ℝ := Nat.card F
  have hp (f : I) : Real.exp (-72)*U≤(Nat.card (O f):ℝ)*q^n :=
    bounded_weight_operator_mass hcard hstar f.val f.property.1.1 f.property.2
      (standardHermitian n) (standardHermitian_symm n) (standardHermitian_separating n) (by simp)
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun f _ => hp f)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,
    ← Finset.sum_mul] at hs
  have hq0 : 0<q := by dsimp [q]; exact_mod_cast Nat.card_pos (α:=F)
  have hq : 0<q^n := pow_pos hq0 n
  have hf := (le_div_iff₀ hq).mp (bounded_weight_good_density_ge (K:=F) n hn)
  change (1/48:ℝ)*q^n≤Nat.card I at hf
  have hL := mul_le_mul_of_nonneg_right hf (show 0≤Real.exp (-72)*U by dsimp [U]; positivity)
  have hR := mul_le_mul_of_nonneg_right hc hq.le
  apply (mul_le_mul_iff_left₀ hq).mp
  change (Real.exp (-72)/48*U)*q^n≤_
  nlinarith

end Mathproof.Problem18UnitaryOperatorDensity20260930
end
end

-- Module 200/1686: Mathproof.Meta.Problem18UnitaryBoundaryDensity20260930
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18UnitaryBoundaryDensity20260930
open Mathproof.Problem18UnitaryOperatorDensity20260930
open Mathproof.Problem18UnitaryGramDensity20260930
open Mathproof.Problem18FormEmbeddingFiber20260930
open Mathproof.Problem18UnitaryFinalFactor20260930
open Mathproof.Problem18DimensionOneBoundary20260930
variable {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K]
  [Algebra F K] [StarRing K]

def order (n : ℕ) : ℝ := Nat.card
  (Isometries (starRingAut : K ≃+* K) (standardHermitian (K:=K) n))
def goodCount (n m : ℕ) : ℝ := Nat.card
  {A : Matrix (Fin (n+m)) (Fin n) K // UnitaryGood A}

theorem order_bounds (hcard : Nat.card K=Nat.card F^2)
    (hstar : ∀ x : K,star x=x^Nat.card F) (n : ℕ) :
    (2/3:ℝ)*(Nat.card F:ℝ)^(n^2)≤order (K:=K) n ∧
      order (K:=K) n≤3*(Nat.card F:ℝ)^(n^2) := by
  have hc := Nat.card_congr (standardIsometryEquiv (K:=K) n)
  unfold order
  rw [hc]
  exact ⟨by simpa only [Nat.card_eq_fintype_card,FiniteFieldOrthogonalUnitaryTI.IsUnitary,Problem18Assembly.IsUnitary] using
      FiniteFieldOrthogonalUnitaryTI.unitary_card_lower_bound hcard hstar n,
    by simpa only [Nat.card_eq_fintype_card] using
      Mathproof.Problem18ClassicalOrbitBoundary20260930.unitary_card_upper_bound hcard hstar n⟩

/-- Actual rectangular unitary-good inputs have uniform positive density. -/
theorem unitary_good_density (hcard : Nat.card K=Nat.card F^2)
    (hstar : ∀ x : K,star x=x^Nat.card F) (n m : ℕ) (hn : 2≤n) :
    Real.exp (-72)/324≤
      goodCount (K:=K) n m/(Nat.card F:ℝ)^(2*(n*(n+m))) := by
  let q : ℝ := Nat.card F
  have hq : 0<q := by dsimp [q]; exact_mod_cast Nat.card_pos (α:=F)
  have ho (r : ℕ) : 0≤order (K:=K) r := by unfold order; positivity
  have hG : 0≤goodCount (K:=K) n m := by unfold goodCount; positivity
  have hnO := order_bounds hcard hstar n
  have haO := order_bounds hcard hstar (n+m)
  have hmO := order_bounds hcard hstar m
  have hg := goodGram_mass_lower hcard hstar n hn
  change Real.exp (-72)/48*order (K:=K) n≤(Nat.card (GoodGram (K:=K) n):ℝ) at hg
  have he : (Nat.card (GoodGram (K:=K) n):ℝ)*order (K:=K) (n+m)≤
      goodCount (K:=K) n m*order (K:=K) m := by
    dsimp only [order,goodCount]
    exact_mod_cast unitary_good_gram_count (n:=n) (m:=m) hcard hstar
  have hl := mul_le_mul (mul_le_mul_of_nonneg_left hnO.1
      (show 0≤Real.exp (-72)/48 by positivity)) haO.1 (by positivity) (mul_nonneg (by positivity) (ho n))
  have hmiddle := mul_le_mul_of_nonneg_right hg (ho (n+m))
  have hh := mul_le_mul_of_nonneg_left hmO.2 hG
  have h := hl.trans (hmiddle.trans (he.trans hh))
  change Real.exp (-72)/48*((2/3)*q^(n^2))*((2/3)*q^((n+m)^2))≤
    goodCount (K:=K) n m*(3*q^(m^2)) at h
  have hp : q^(n^2)*q^((n+m)^2)=q^(2*(n*(n+m)))*q^(m^2) := by
    rw [← pow_add,← pow_add]
    congr 1
    ring
  have hc : (Real.exp (-72)/324*q^(2*(n*(n+m))))*q^(m^2)≤
      goodCount (K:=K) n m*q^(m^2) := by
    linear_combination h/3 - (Real.exp (-72)/324)*hp
  have hh := (mul_le_mul_iff_left₀ (pow_pos hq (m^2))).mp hc
  exact (le_div_iff₀ (pow_pos hq _)).mpr hh

theorem unitary_good_density_card (hcard : Nat.card K=Nat.card F^2)
    (hstar : ∀ x : K,star x=x^Nat.card F) (n m : ℕ) (hn : 2≤n) :
    Real.exp (-72)/324≤
      (Nat.card {A : Matrix (Fin (n+m)) (Fin n) K // UnitaryGood A}:ℝ)/
        Nat.card (Matrix (Fin (n+m)) (Fin n) K) := by
  have hc : Nat.card (Matrix (Fin (n+m)) (Fin n) K)=Nat.card F^(2*(n*(n+m))) := by
    simp only [Matrix,Nat.card_fun,Nat.card_fin,← pow_mul,hcard]
    congr 1
    ring
  rw [hc,Nat.cast_pow]
  exact unitary_good_density hcard hstar n m hn

end Mathproof.Problem18UnitaryBoundaryDensity20260930
end
end

-- Module 201/1686: Mathproof.Meta.Problem18SquarefreeFrames20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
namespace Mathproof.Problem18SquarefreeFrames20260930
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical Polynomial
open scoped BigOperators
open Mathproof.Problem18SquarefreeModelAlgebra20260930
open Mathproof.Problem18PrimaryAssemblyBoundary20260930
variable {K V ι : Type*} [Field K] [Fintype K] [Fintype ι]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable (g : ι → K[X]) [∀ i, Fact (Irreducible (g i))]

abbrev Frames (S : Module.End K V) :=
  {e : (∀ i,AdjoinRoot (g i)) ≃ₗ[K] V //
    ∀ x,e (fun i => AdjoinRoot.root (g i)*x i)=S (e x)}

/-- All simultaneous primary frames form an actual torsor under the full model centralizer. -/
noncomputable def framesEquivCentralizer (S : Module.End K V) (e : Frames g S) :
    Frames g S ≃ ModelCentralizer g where
  toFun f := ⟨f.val.trans e.val.symm,by
    intro x
    apply e.val.injective
    change e.val (e.val.symm (f.val (fun i => AdjoinRoot.root (g i)*x i)))=
      e.val (fun i => AdjoinRoot.root (g i)*(e.val.symm (f.val x)) i)
    rw [e.val.apply_symm_apply,f.property,e.property,e.val.apply_symm_apply]⟩
  invFun T := ⟨T.val.trans e.val,by
    intro x
    change e.val (T.val (fun i => AdjoinRoot.root (g i)*x i))=S (e.val (T.val x))
    rw [T.property,e.property]⟩
  left_inv f := by
    apply Subtype.ext
    ext x
    exact e.val.apply_symm_apply (f.val x)
  right_inv T := by
    apply Subtype.ext
    ext x i
    exact congrFun (e.val.symm_apply_apply (T.val x)) i

/-- Exact frame cardinal for every actual squarefree operator, with no supplied coordinates. -/
theorem frames_card (hm : ∀ i,(g i).Monic)
    (hcop : Pairwise (fun i j => IsCoprime (g i) (g j)))
    (S : Module.End K V) (hf : S.charpoly=∏ i,g i) :
    Nat.card (Frames g S)=∏ i,(Nat.card K^(g i).natDegree-1) := by
  letI : DecidableEq ι := Classical.decEq _
  have hsq : Squarefree S.charpoly := by
    rw [hf]
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro i hi j hj hij
      exact (hcop hij).isRelPrime
    · intro i _
      exact (Fact.out : Irreducible (g i)).squarefree
  obtain ⟨e,E,hE,hact⟩ := exists_simultaneous_primary_coordinates S g hm (fun i => Fact.out) hf hsq
  rw [Nat.card_congr (framesEquivCentralizer g S ⟨E,hact⟩),model_centralizer_card g hcop]

end
end Mathproof.Problem18SquarefreeFrames20260930
end

-- Module 202/1686: Mathproof.Meta.Problem18PrimaryNonalternating20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false

namespace Mathproof.Problem18PrimaryNonalternating20260930
open Classical
open Mathproof.Problem18PrimaryTraceCount20260930
open Mathproof.Problem18PrimaryTraceBoundary20260930
variable {K E : Type*} [Field K] [Field E] [Algebra K E]
  [FiniteDimensional K E] [Algebra.IsSeparable K E] [Finite E] [CharP E 2]

theorem square_surjective : Function.Surjective (fun x : E => x^2) := by
  apply Finite.surjective_of_injective
  intro x y h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
  · exact h
  · simpa only [CharTwo.neg_eq] using h

/-- A nonzero trace primary form is never alternating, even in characteristic two. -/
theorem scalarTraceForm_not_alternating (c : E) (hc : c ≠ 0) :
    ¬(scalarTraceForm (K := K) c).IsAlt := by
  intro h
  apply hc
  apply (traceForm_nondegenerate K E).1
  intro z
  obtain ⟨x,rfl⟩ := square_surjective (E := E) z
  change Algebra.trace K E (c*x^2)=0
  simpa only [scalarTraceForm_apply,pow_two,mul_assoc] using h x

end Mathproof.Problem18PrimaryNonalternating20260930
end

-- Module 203/1686: Mathproof.Meta.Problem18SquarefreeTraceCoordinates20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
namespace Mathproof.Problem18SquarefreeTraceCoordinates20260930
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical Polynomial
open scoped BigOperators
open Mathproof.Problem18SquarefreeModelAlgebra20260930
open Mathproof.Problem18SquarefreeFrames20260930
open Mathproof.Problem18PrimaryAssemblyBoundary20260930
open Mathproof.Problem18PrimaryTraceBoundary20260930
open Mathproof.Problem18PrimaryTraceCount20260930
variable {K V ι : Type*} [Field K] [Fintype K] [Fintype ι]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable (g : ι → K[X]) [∀ i, Fact (Irreducible (g i))]
noncomputable local instance (i : ι) : FiniteDimensional K (AdjoinRoot (g i)) :=
  (AdjoinRoot.powerBasis (Fact.out : Irreducible (g i)).ne_zero).finite

/-- The actual squarefree model form associated to a tuple of trace coefficients. -/
noncomputable def modelTraceForm (c : ∀ i,AdjoinRoot (g i)) :
    LinearMap.BilinForm K (∀ i,AdjoinRoot (g i)) :=
  ∑ i,(scalarTraceForm (K:=K) (c i)).comp (LinearMap.proj i) (LinearMap.proj i)

@[simp] theorem modelTraceForm_apply (c x y : ∀ i,AdjoinRoot (g i)) :
    modelTraceForm g c x y=∑ i,Algebra.trace K (AdjoinRoot (g i)) (c i*x i*y i) := by
  simp only [modelTraceForm,LinearMap.sum_apply,LinearMap.BilinForm.comp_apply,
    LinearMap.proj_apply,scalarTraceForm_apply]

theorem modelTraceForm_single_right (c x : ∀ i,AdjoinRoot (g i))
    (i : ι) (y : AdjoinRoot (g i)) :
    modelTraceForm g c x (Pi.single i y)=Algebra.trace K (AdjoinRoot (g i)) (c i*x i*y) := by
  classical
  rw [modelTraceForm_apply,Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j hj hji
    rw [Pi.single_eq_of_ne hji]
    simp
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))
/-- Every actual frame of a squarefree self-adjoint operator has actual nonzero trace coefficients. -/
theorem frame_trace_representation (hm : ∀ i,(g i).Monic)
    (hcop : Pairwise (fun i j => IsCoprime (g i) (g j)))
    (B : LinearMap.BilinForm K V) (hB : B.IsSymm) (hnB : B.Nondegenerate)
    (S : Module.End K V) (hf : S.charpoly=∏ i,g i)
    (hS : ∀ x y,B (S x) y=B x (S y)) (e : Frames g S) :
    ∃ c : ∀ i,AdjoinRoot (g i),(∀ i,c i≠0) ∧
      ∀ x y,B (e.val x) (e.val y)=modelTraceForm g c x y := by
  letI : DecidableEq ι := Classical.decEq _
  have hsq : Squarefree S.charpoly := by
    rw [hf]
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro i hi j hj hij
      exact (hcop hij).isRelPrime
    · intro i _
      exact (Fact.out : Irreducible (g i)).squarefree
  obtain ⟨E,c,hc,hact,hform⟩ := exists_simultaneous_primary_trace_form S g B hB.isRefl hnB hS
    hm (fun i => Fact.out) hf hsq
  let T : ModelCentralizer g := framesEquivCentralizer g S ⟨E,hact⟩ e
  let z := modelCentralizerEquivUnits g hcop T
  have hsc (x : ∀ i,AdjoinRoot (g i)) (i : ι) : T.val x i=(z i).val*x i :=
    model_intertwiner_scalar g hcop T.val.toLinearMap T.property x i
  refine ⟨fun i => c i*(z i).val^2,fun i => mul_ne_zero (hc i) (pow_ne_zero _ (z i).ne_zero),?_⟩
  intro x y
  have he (x : ∀ i,AdjoinRoot (g i)) : E (T.val x)=e.val x := E.apply_symm_apply (e.val x)
  rw [← he x,← he y,hform,modelTraceForm_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [hsc,hsc]
  congr 1
  ring

/-- Trace duality makes the simultaneous coefficient tuple unique in every characteristic. -/
theorem modelTraceForm_injective : Function.Injective (modelTraceForm g) := by
  classical
  intro c d h
  funext i
  apply trace_coefficient_ext (K:=K)
  intro x
  have hh := congrArg (fun B : LinearMap.BilinForm K (∀ i,AdjoinRoot (g i)) =>
    B (Pi.single i x) (Pi.single i 1)) h
  rw [modelTraceForm_single_right,modelTraceForm_single_right] at hh
  simpa only [Pi.single_eq_same,mul_one] using hh

theorem modelTraceForm_symmetric (c : ∀ i,AdjoinRoot (g i)) :
    (modelTraceForm g c).IsSymm := by
  constructor
  intro x y
  simp only [modelTraceForm_apply]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  ring

theorem modelTraceForm_nondegenerate (c : ∀ i,AdjoinRoot (g i)) (hc : ∀ i,c i≠0) :
    (modelTraceForm g c).Nondegenerate := by
  classical
  have hl : (modelTraceForm g c).SeparatingLeft := by
    intro x hx
    funext i
    have hz : c i*x i=0 := (traceForm_nondegenerate K (AdjoinRoot (g i))).1 _ (by
      intro y
      have hh := hx (Pi.single i y)
      simpa only [modelTraceForm_single_right,Algebra.traceForm_apply] using hh)
    exact (mul_eq_zero.mp hz).resolve_left (hc i)
  refine ⟨hl,?_⟩
  intro y hy
  apply hl
  intro x
  rw [(modelTraceForm_symmetric g c).eq]
  exact hy x
/-- A nonempty sum of actual nonzero trace primary blocks is nonalternating in characteristic two. -/
theorem modelTraceForm_nonalternating [CharP K 2] [Nonempty ι]
    (c : ∀ i,AdjoinRoot (g i)) (hc : ∀ i,c i≠0) : ¬(modelTraceForm g c).IsAlt := by
  classical
  let i : ι := Classical.choice inferInstance
  letI : Finite (AdjoinRoot (g i)) := Finite.of_injective
    (Module.finBasis K (AdjoinRoot (g i))).equivFun
    (Module.finBasis K (AdjoinRoot (g i))).equivFun.injective
  letI : CharP (AdjoinRoot (g i)) 2 :=
    charP_of_injective_algebraMap (algebraMap K (AdjoinRoot (g i))).injective 2
  intro ha
  apply Mathproof.Problem18PrimaryNonalternating20260930.scalarTraceForm_not_alternating (K:=K) (c i) (hc i)
  intro x
  have hh := ha (Pi.single i x)
  simpa only [modelTraceForm_single_right,Pi.single_eq_same,scalarTraceForm_apply] using hh
theorem modelTraceForm_selfAdjoint (c : ∀ i,AdjoinRoot (g i))
    (x y : ∀ i,AdjoinRoot (g i)) :
    modelTraceForm g c (modelOperator g x) y=modelTraceForm g c x (modelOperator g y) := by
  simp only [modelTraceForm_apply]
  apply Finset.sum_congr rfl
  intro i _
  change Algebra.trace K (AdjoinRoot (g i)) (c i*(AdjoinRoot.root (g i)*x i)*y i)=
    Algebra.trace K (AdjoinRoot (g i)) (c i*x i*(AdjoinRoot.root (g i)*y i))
  congr 1
  ring
end
end Mathproof.Problem18SquarefreeTraceCoordinates20260930
end

-- Module 204/1686: Mathproof.Meta.Problem18SquarefreeOperatorCount20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
namespace Mathproof.Problem18SquarefreeOperatorCount20260930
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical Polynomial
open scoped BigOperators
open Mathproof.Problem18SquarefreeModelAlgebra20260930
open Mathproof.Problem18SquarefreeFrames20260930
open Mathproof.Problem18SquarefreeTraceCoordinates20260930
open Mathproof.Problem18PrimaryOperatorOrbit20260930
variable {K V ι : Type*} [Field K] [Fintype K] [Fintype ι]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable (g : ι → K[X]) [∀ i, Fact (Irreducible (g i))]
noncomputable local instance (i : ι) : FiniteDimensional K (AdjoinRoot (g i)) :=
  (AdjoinRoot.powerBasis (Fact.out : Irreducible (g i)).ne_zero).finite
local instance (i : ι) : Finite (AdjoinRoot (g i)) := Finite.of_injective
  (Module.finBasis K (AdjoinRoot (g i))).equivFun
  (Module.finBasis K (AdjoinRoot (g i))).equivFun.injective

abbrev Coefficients := ∀ i,{z : AdjoinRoot (g i) // z≠0}
abbrev Operators (B : LinearMap.BilinForm K V) :=
  {S : Module.End K V // S.charpoly=(∏ i,g i) ∧ ∀ x y,B (S x) y=B x (S y)}
abbrev TraceIsometries (B : LinearMap.BilinForm K V) (c : Coefficients g) :=
  {e : (∀ i,AdjoinRoot (g i)) ≃ₗ[K] V //
    ∀ x y,B (e x) (e y)=modelTraceForm g (fun i => (c i).val) x y}

variable (hm : ∀ i,(g i).Monic) (hcop : Pairwise (fun i j => IsCoprime (g i) (g j)))
variable (B : LinearMap.BilinForm K V) (hB : B.IsSymm) (hnB : B.Nondegenerate)

noncomputable def frameCoefficients (S : Operators g B) (e : Frames g S.val) : Coefficients g :=
  let h := frame_trace_representation g hm hcop B hB hnB S.val S.property.1 S.property.2 e
  fun i => ⟨Classical.choose h i,(Classical.choose_spec h).1 i⟩

theorem frame_trace (S : Operators g B) (e : Frames g S.val)
    (x y : ∀ i,AdjoinRoot (g i)) :
    B (e.val x) (e.val y)=modelTraceForm g (fun i => (frameCoefficients g hm hcop B hB hnB S e i).val) x y :=
  (Classical.choose_spec (frame_trace_representation g hm hcop B hB hnB
    S.val S.property.1 S.property.2 e)).2 x y

noncomputable def traceOperator (c : Coefficients g) (e : TraceIsometries g B c) : Operators g B :=
  ⟨e.val.conj (modelOperator g),by
    constructor
    · rw [LinearEquiv.charpoly_conj,modelOperator_charpoly g hm hcop]
    · intro x y
      obtain ⟨x,rfl⟩ := e.val.surjective x
      obtain ⟨y,rfl⟩ := e.val.surjective y
      simp only [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]
      rw [e.property,e.property]
      exact modelTraceForm_selfAdjoint g _ x y⟩

noncomputable def traceFrame (c : Coefficients g) (e : TraceIsometries g B c) :
    Frames g (traceOperator g hm hcop B c e).val :=
  ⟨e.val,by intro x; simp [traceOperator,modelOperator]⟩

/-- The two finite descriptions use exactly the same actual operators and coordinate maps. -/
noncomputable def framedTraceEquiv :
    (Σ S : Operators g B,Frames g S.val) ≃ (Σ c : Coefficients g,TraceIsometries g B c) where
  toFun s := ⟨frameCoefficients g hm hcop B hB hnB s.1 s.2,
    ⟨s.2.val,frame_trace g hm hcop B hB hnB s.1 s.2⟩⟩
  invFun ce := ⟨traceOperator g hm hcop B ce.1 ce.2,traceFrame g hm hcop B ce.1 ce.2⟩
  left_inv s := by
    have he : traceOperator g hm hcop B (frameCoefficients g hm hcop B hB hnB s.1 s.2)
        ⟨s.2.val,frame_trace g hm hcop B hB hnB s.1 s.2⟩=s.1 := by
      apply Subtype.ext
      apply LinearMap.ext
      intro x
      change s.2.val (fun i => AdjoinRoot.root (g i)*(s.2.val.symm x) i)=s.1.val x
      rw [s.2.property,s.2.val.apply_symm_apply]
    apply Sigma.ext he
    exact (Subtype.heq_iff_coe_eq (by intro e; simp only [he])).mpr rfl
  right_inv ce := by
    have hc : frameCoefficients g hm hcop B hB hnB (traceOperator g hm hcop B ce.1 ce.2)
        (traceFrame g hm hcop B ce.1 ce.2)=ce.1 := by
      have hform : modelTraceForm g (fun i =>
          (frameCoefficients g hm hcop B hB hnB (traceOperator g hm hcop B ce.1 ce.2)
            (traceFrame g hm hcop B ce.1 ce.2) i).val)=
          modelTraceForm g (fun i => (ce.1 i).val) := by
        apply LinearMap.ext
        intro x
        apply LinearMap.ext
        intro y
        have hh := frame_trace g hm hcop B hB hnB (traceOperator g hm hcop B ce.1 ce.2)
          (traceFrame g hm hcop B ce.1 ce.2) x y
        exact hh.symm.trans (ce.2.property x y)
      have hh := modelTraceForm_injective g hform
      funext i
      apply Subtype.ext
      exact congrFun hh i
    apply Sigma.ext hc
    exact (Subtype.heq_iff_coe_eq (by intro e; simp only [hc])).mpr rfl

noncomputable def traceIsometriesEquiv (c : Coefficients g) (e : TraceIsometries g B c) :
    TraceIsometries g B c ≃ isometrySubgroup (fun x y => B x y) where
  toFun f := ⟨e.val.symm.trans f.val,by
    intro x y
    change B (f.val (e.val.symm x)) (f.val (e.val.symm y))=B x y
    rw [f.property]
    simpa only [LinearEquiv.apply_symm_apply] using
      (e.property (e.val.symm x) (e.val.symm y)).symm⟩
  invFun Q := ⟨e.val.trans Q.val,by
    intro x y
    change B (Q.val (e.val x)) (Q.val (e.val y))=_
    exact (Q.property (e.val x) (e.val y)).trans (e.property x y)⟩
  left_inv f := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    exact congrArg f.val (e.val.symm_apply_apply x)
  right_inv Q := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    exact congrArg Q.val (e.val.apply_symm_apply x)

theorem trace_isometry_card (c : Coefficients g) :
    Nat.card (TraceIsometries g B c)=if Nonempty (TraceIsometries g B c)
      then Nat.card (isometrySubgroup (fun x y => B x y)) else 0 := by
  split_ifs with he
  · exact Nat.card_congr (traceIsometriesEquiv g B c (Classical.choice he))
  · haveI : IsEmpty (TraceIsometries g B c) := not_nonempty_iff.mp he
    exact Nat.card_of_isEmpty

include hm hcop hB hnB in
/-- Exact squarefree operator enumeration from actual frame and trace-isometry fibers. -/
theorem squarefree_selfAdjoint_card_coefficients :
    Nat.card {S : Module.End K V // S.charpoly=(∏ i,g i) ∧ ∀ x y,B (S x) y=B x (S y)} *
      (∏ i,(Nat.card K^(g i).natDegree-1)) =
    Nat.card {c : (∀ i,{z : AdjoinRoot (g i) // z≠0}) //
      ∃ e : (∀ i,AdjoinRoot (g i)) ≃ₗ[K] V,∀ x y,B (e x) (e y)=
        ∑ i,Algebra.trace K (AdjoinRoot (g i)) ((c i).val*x i*y i)} *
      Nat.card (isometrySubgroup (fun x y => B x y)) := by
  letI : Finite V := Finite.of_injective (Module.finBasis K V).equivFun
    (Module.finBasis K V).equivFun.injective
  letI : Finite (Module.End K V) := Finite.of_injective
    (fun S : Module.End K V => (S : V → V)) DFunLike.coe_injective
  letI : Finite ((∀ i,AdjoinRoot (g i)) ≃ₗ[K] V) := Finite.of_injective
    (fun e : (∀ i,AdjoinRoot (g i)) ≃ₗ[K] V => (e : _ → _)) DFunLike.coe_injective
  letI : Fintype (Operators g B) := Fintype.ofFinite _
  letI : Fintype (Coefficients g) := Fintype.ofFinite _
  have hf (S : Operators g B) : Nat.card (Frames g S.val)=∏ i,(Nat.card K^(g i).natDegree-1) :=
    frames_card g hm hcop S.val S.property.1
  have he := Nat.card_congr (framedTraceEquiv g hm hcop B hB hnB)
  rw [Nat.card_sigma,Nat.card_sigma] at he
  simp_rw [hf] at he
  have he' : Nat.card (Operators g B)*(∏ i,(Nat.card K^(g i).natDegree-1))=
      ∑ c : Coefficients g,Nat.card (TraceIsometries g B c) := by
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Nat.card_eq_fintype_card] using he
  rw [he']
  simp_rw [trace_isometry_card g B]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,
    Nat.card_eq_fintype_card,Fintype.card_subtype,nonempty_subtype,TraceIsometries,modelTraceForm_apply]

end
end Mathproof.Problem18SquarefreeOperatorCount20260930
end

-- Module 205/1686: Mathproof.Meta.Problem18PrimaryTraceDeterminant20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
namespace Mathproof.Problem18PrimaryTraceDeterminant20260930
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical
open Mathproof.Problem18PrimaryTraceCount20260930
variable {K E : Type*} [Field K] [Field E] [Algebra K E]
  [FiniteDimensional K E] [Algebra.IsSeparable K E]

section Finite
variable [Finite K] [Finite E]

/-- All fibers of the actual norm on nonzero coefficients have the same exact size. -/
theorem norm_units_fiber_card (u : Kˣ) :
    Nat.card {z : Eˣ // Units.map (Algebra.norm K) z=u} * (Nat.card K-1)=Nat.card E-1 := by
  let f : Eˣ →* Kˣ := Units.map (Algebra.norm K)
  have hf : Function.Surjective f := FiniteField.unitsMap_norm_surjective K E
  letI : Fintype Kˣ := Fintype.ofFinite _
  have hc (v : Kˣ) : Nat.card {z : Eˣ // f z=v}=Nat.card f.ker := by
    obtain ⟨z,rfl⟩ := hf v
    exact Nat.card_congr (MonoidHom.fiberEquivKer f z)
  have hs := Nat.card_congr (Equiv.sigmaFiberEquiv f)
  rw [Nat.card_sigma] at hs
  simp_rw [hc] at hs
  change Nat.card {z : Eˣ // f z=u}*(Nat.card K-1)=Nat.card E-1
  rw [hc]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← Nat.card_eq_fintype_card,Nat.card_units,Nat.cast_id,mul_comm] using hs

end Finite
end
end Mathproof.Problem18PrimaryTraceDeterminant20260930
end

-- Module 206/1686: Mathproof.Meta.Problem18SquarefreeNormCount20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
namespace Mathproof.Problem18SquarefreeNormCount20260930
noncomputable section
open Classical
open scoped BigOperators

/-- A surjective actual homomorphism to field units splits either determinant squareclass equally. -/
theorem squareclass_preimage_card {K G : Type*} [Field K] [Fintype K] [Group G] [Finite G]
    (f : G →* Kˣ) (hf : Function.Surjective f) (hodd : ringChar K≠2) (a : Kˣ) :
    Nat.card {z : G // quadraticChar K (a.val*(f z).val)=1}*2=Nat.card G := by
  obtain ⟨u,hu⟩ := quadraticChar_exists_neg_one' hodd
  obtain ⟨w,hw⟩ := hf u
  have hwc : quadraticChar K (f w).val = -1 := by rw [hw,hu]
  let p : G → Prop := fun z => quadraticChar K (a.val*(f z).val)=1
  have hp (z : G) : p z ↔ ¬p (z*w) := by
    change quadraticChar K (a.val*(f z).val)=1 ↔ ¬quadraticChar K (a.val*(f (z*w)).val)=1
    rw [f.map_mul,Units.val_mul,← mul_assoc,
      map_mul (quadraticChar K) (a.val*(f z).val) (f w).val,hwc]
    rcases quadraticChar_dichotomy (mul_ne_zero a.ne_zero (f z).ne_zero) with hz | hz <;>
      rw [hz] <;> norm_num
  let e : {z : G // p z} ≃ {z : G // ¬p z} := (Equiv.mulRight w).subtypeEquiv hp
  have he := Nat.card_congr e
  have hs := Nat.card_congr (Equiv.sumCompl p)
  rw [Nat.card_sum,← he] at hs
  change Nat.card {z : G // p z}*2=Nat.card G
  omega

variable {K ι : Type*} [Field K] [Fintype K] [Fintype ι]
variable (E : ι → Type*) [∀ i, Field (E i)] [∀ i, Algebra K (E i)] [∀ i, Finite (E i)]

/-- The actual product of the primary norm maps, on actual nonzero coefficient tuples. -/
noncomputable def productNormUnits : (∀ i,(E i)ˣ) →* Kˣ where
  toFun z := ∏ i,Units.map (Algebra.norm K) (z i)
  map_one' := by simp
  map_mul' x y := by simp [Finset.prod_mul_distrib]

theorem productNormUnits_surjective [Nonempty ι] : Function.Surjective (productNormUnits (K:=K) E) := by
  classical
  let j : ι := Classical.choice inferInstance
  intro u
  obtain ⟨v,hv⟩ := FiniteField.unitsMap_norm_surjective K (E j) u
  refine ⟨Function.update (fun i => (1:(E i)ˣ)) j v,?_⟩
  change (∏ i,Units.map (Algebra.norm K) ((Function.update (fun i => (1:(E i)ˣ)) j v) i))=u
  rw [Finset.prod_eq_single j]
  · simpa using hv
  · intro i hi hij
    simp [Function.update_of_ne hij]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

/-- Half of the actual nonzero squarefree primary coefficient tuples have the required determinant class. -/
theorem product_norm_squareclass_card [Nonempty ι] (hodd : ringChar K≠2) (a : Kˣ) :
    Nat.card {z : (∀ i,(E i)ˣ) // quadraticChar K (a.val*(productNormUnits E z).val)=1}*2=
      ∏ i,(Nat.card (E i)-1) := by
  rw [squareclass_preimage_card (productNormUnits E) (productNormUnits_surjective E) hodd a,
    Nat.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  exact Nat.card_units (E i)

end
end Mathproof.Problem18SquarefreeNormCount20260930
end

-- Module 207/1686: Mathproof.Meta.Problem18SquarefreeTraceDeterminant20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
namespace Mathproof.Problem18SquarefreeTraceDeterminant20260930
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical Polynomial
open scoped BigOperators
open Mathproof.Problem18SquarefreeTraceCoordinates20260930
open Mathproof.Problem18DependentProductDeterminant20260930
open Mathproof.Problem18SquarefreeNormCount20260930
open Mathproof.Problem18OddFormDeterminantIsometry20260930
variable {K V ι : Type*} [Field K] [Fintype K] [Fintype ι]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable (g : ι → K[X]) [∀ i, Fact (Irreducible (g i))]
noncomputable local instance (i : ι) : FiniteDimensional K (AdjoinRoot (g i)) :=
  (AdjoinRoot.powerBasis (Fact.out : Irreducible (g i)).ne_zero).finite
local instance (i : ι) : Finite (AdjoinRoot (g i)) := Finite.of_injective
  (Module.finBasis K (AdjoinRoot (g i))).equivFun
  (Module.finBasis K (AdjoinRoot (g i))).equivFun.injective

/-- Actual squarefree trace determinants vary by the product of the actual primary norms. -/
theorem modelTraceForm_det {η : Type*} [Fintype η] [DecidableEq η]
    (b : Module.Basis η K (∀ i,AdjoinRoot (g i))) (c : ∀ i,AdjoinRoot (g i)) :
    ((modelTraceForm g c).toMatrix b).det =
      (∏ i,Algebra.norm K (c i))*((modelTraceForm g 1).toMatrix b).det := by
  have he : modelTraceForm g c=(modelTraceForm g 1).comp (LinearMap.mulLeft K c) LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    simp only [modelTraceForm_apply,LinearMap.BilinForm.comp_apply,LinearMap.id_apply,
      LinearMap.mulLeft_apply,Pi.mul_apply,Pi.one_apply,one_mul]
  rw [he,LinearMap.BilinForm.toMatrix_comp (b:=b) (c:=b),LinearMap.toMatrix_id,
    Matrix.mul_one,Matrix.det_mul,Matrix.det_transpose,LinearMap.det_toMatrix]
  change Algebra.norm K c*((modelTraceForm g 1).toMatrix b).det=_
  rw [norm_pi]

/-- Exactly half of all actual nonzero squarefree coefficient tuples represent any prescribed odd-field form. -/
theorem representable_coefficients_card [Nonempty ι] (hodd : ringChar K≠2)
    (B : LinearMap.BilinForm K V) (hB : B.IsSymm) (hnB : B.Nondegenerate)
    (hdim : Module.finrank K V=∑ i,(g i).natDegree) :
    Nat.card {c : (∀ i,{z : AdjoinRoot (g i) // z≠0}) //
      ∃ e : (∀ i,AdjoinRoot (g i)) ≃ₗ[K] V,∀ x y,B (e x) (e y)=
        modelTraceForm g (fun i => (c i).val) x y}*2=
      ∏ i,(Nat.card K^(g i).natDegree-1) := by
  let E := ∀ i,AdjoinRoot (g i)
  have hd : Module.finrank K V=Module.finrank K E := by
    rw [Module.finrank_pi_fintype]
    have hgi (i : ι) : Module.finrank K (AdjoinRoot (g i))=(g i).natDegree := finrank_quotient_span_eq_natDegree
    simp_rw [hgi]
    exact hdim
  let bE := Module.finBasis K E
  let bV := (Module.finBasis K V).reindex (finCongr hd)
  let δ := ((modelTraceForm g 1).toMatrix bE).det
  let β := (B.toMatrix bV).det
  have hδ : δ≠0 := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero bE).mp
    (modelTraceForm_nondegenerate g 1 (fun _ => one_ne_zero))
  have hβ : β≠0 := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero bV).mp hnB
  let a : K := δ/β
  have ha : a≠0 := div_ne_zero hδ hβ
  let E₀ := fun i => AdjoinRoot (g i)
  let e₀ : (∀ i,(E₀ i)ˣ) ≃ (∀ i,{z : E₀ i // z≠0}) :=
    Equiv.piCongrRight fun i => unitsEquivNeZero (G₀:=E₀ i)
  have hi (z : ∀ i,(E₀ i)ˣ) :
      (∃ e : E ≃ₗ[K] V,∀ x y,B (e x) (e y)=modelTraceForm g (fun i => (e₀ z i).val) x y) ↔
      quadraticChar K (a*(productNormUnits E₀ z).val)=1 := by
    rw [isometry_iff_square_determinant_ratio hodd _ B bE bV
      (modelTraceForm_symmetric g _) hB
      (modelTraceForm_nondegenerate g _ (fun i => (e₀ z i).property)) hnB,modelTraceForm_det]
    have hn : (productNormUnits E₀ z).val=∏ i,Algebra.norm K (z i).val := by
      simp [productNormUnits]
    have he : (∏ i,Algebra.norm K (e₀ z i).val)*δ/β=a*(productNormUnits E₀ z).val := by
      rw [hn]
      change (∏ i,Algebra.norm K (z i).val)*δ/β=_
      dsimp [a]
      ring
    change IsSquare ((∏ i,Algebra.norm K (e₀ z i).val)*δ/β) ↔ _
    rw [he]
    exact (quadraticChar_one_iff_isSquare (mul_ne_zero ha (productNormUnits E₀ z).ne_zero)).symm
  let e : {z : (∀ i,(E₀ i)ˣ) // quadraticChar K (a*(productNormUnits E₀ z).val)=1} ≃
      {c : (∀ i,{z : E₀ i // z≠0}) // ∃ e : E ≃ₗ[K] V,∀ x y,
        B (e x) (e y)=modelTraceForm g (fun i => (c i).val) x y} :=
    e₀.subtypeEquiv (fun z => (hi z).symm)
  have hc := product_norm_squareclass_card E₀ hodd (Units.mk0 a ha)
  simp only [Units.val_mk0] at hc
  rw [Nat.card_congr e] at hc
  convert hc using 1
  apply Finset.prod_congr rfl
  intro i _
  rw [Mathproof.Problem18DistinctDegreeSquare20260930.adjoinRoot_card]

end
end Mathproof.Problem18SquarefreeTraceDeterminant20260930
end

-- Module 208/1686: Mathproof.Meta.Problem18SquarefreeClassicalCount20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
namespace Mathproof.Problem18SquarefreeClassicalCount20260930
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical Polynomial
open scoped BigOperators
open Mathproof.Problem18SquarefreeOperatorCount20260930
open Mathproof.Problem18SquarefreeTraceCoordinates20260930
open Mathproof.Problem18CharTwoNonalternating20260930
variable {K V ι : Type*} [Field K] [Fintype K] [Fintype ι] [Nonempty ι]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable (g : ι → K[X]) [∀ i, Fact (Irreducible (g i))]
noncomputable local instance (i : ι) : FiniteDimensional K (AdjoinRoot (g i)) :=
  (AdjoinRoot.powerBasis (Fact.out : Irreducible (g i)).ne_zero).finite
local instance (i : ι) : Finite (AdjoinRoot (g i)) := Finite.of_injective
  (Module.finBasis K (AdjoinRoot (g i))).equivFun
  (Module.finBasis K (AdjoinRoot (g i))).equivFun.injective

private theorem product_positive : 0<∏ i,(Nat.card K^(g i).natDegree-1) := by
  apply Finset.prod_pos
  intro i _
  rw [← Mathproof.Problem18DistinctDegreeSquare20260930.adjoinRoot_card (g i)]
  exact Nat.sub_pos_of_lt Finite.one_lt_card

/-- The complete actual squarefree symmetric operator count over every finite odd field. -/
theorem odd_squarefree_operator_card (hodd : ringChar K≠2)
    (hm : ∀ i,(g i).Monic) (hcop : Pairwise (fun i j => IsCoprime (g i) (g j)))
    (B : LinearMap.BilinForm K V) (hB : B.IsSymm) (hnB : B.Nondegenerate)
    (hdim : Module.finrank K V=∑ i,(g i).natDegree) :
    Nat.card (Operators g B)*2=
      Nat.card (Mathproof.Problem18PrimaryOperatorOrbit20260930.isometrySubgroup (fun x y => B x y)) := by
  have hcount := squarefree_selfAdjoint_card_coefficients g hm hcop B hB hnB
  have hc := Mathproof.Problem18SquarefreeTraceDeterminant20260930.representable_coefficients_card
    g hodd B hB hnB hdim
  simp only [modelTraceForm_apply] at hc
  apply Nat.eq_of_mul_eq_mul_right (product_positive g)
  calc
    (Nat.card (Operators g B)*2)*(∏ i,(Nat.card K^(g i).natDegree-1))=
      2*(Nat.card (Operators g B)*(∏ i,(Nat.card K^(g i).natDegree-1))) := by ring
    _ = _ := by rw [hcount,← hc]; ring

/-- Actual characteristic-two representability of every nonzero squarefree trace tuple. -/
theorem charTwo_coefficients_representable [CharP K 2]
    (B : LinearMap.BilinForm K V) (hB : B.IsSymm) (hnB : B.Nondegenerate) (haB : ¬B.IsAlt)
    (hdim : Module.finrank K V=∑ i,(g i).natDegree) (c : Coefficients g) :
    ∃ e : (∀ i,AdjoinRoot (g i)) ≃ₗ[K] V,∀ x y,B (e x) (e y)=
      modelTraceForm g (fun i => (c i).val) x y := by
  letI : Finite V := Finite.of_injective (Module.finBasis K V).equivFun
    (Module.finBasis K V).equivFun.injective
  have hd : Module.finrank K (∀ i,AdjoinRoot (g i))=Module.finrank K V := by
    rw [Module.finrank_pi_fintype]
    have hgi (i : ι) : Module.finrank K (AdjoinRoot (g i))=(g i).natDegree := finrank_quotient_span_eq_natDegree
    simp_rw [hgi]
    exact hdim.symm
  exact nonalternating_isometry_of_finrank_eq (modelTraceForm g (fun i => (c i).val)) B
    (modelTraceForm_symmetric g _) hB (modelTraceForm_nondegenerate g _ (fun i => (c i).property)) hnB
    (modelTraceForm_nonalternating g _ (fun i => (c i).property)) haB hd

/-- The complete actual squarefree symmetric operator count in nonalternating characteristic two. -/
theorem charTwo_squarefree_operator_card [CharP K 2]
    (hm : ∀ i,(g i).Monic) (hcop : Pairwise (fun i j => IsCoprime (g i) (g j)))
    (B : LinearMap.BilinForm K V) (hB : B.IsSymm) (hnB : B.Nondegenerate) (haB : ¬B.IsAlt)
    (hdim : Module.finrank K V=∑ i,(g i).natDegree) :
    Nat.card (Operators g B)=
      Nat.card (Mathproof.Problem18PrimaryOperatorOrbit20260930.isometrySubgroup (fun x y => B x y)) := by
  have hcount := squarefree_selfAdjoint_card_coefficients g hm hcop B hB hnB
  have hall (c : Coefficients g) : ∃ e : (∀ i,AdjoinRoot (g i)) ≃ₗ[K] V,
      ∀ x y,B (e x) (e y)=∑ i,Algebra.trace K (AdjoinRoot (g i)) ((c i).val*x i*y i) := by
    simpa only [modelTraceForm_apply] using charTwo_coefficients_representable g B hB hnB haB hdim c
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv hall),Nat.card_pi] at hcount
  have hc (i : ι) : Nat.card {z : AdjoinRoot (g i) // z≠0}=Nat.card K^(g i).natDegree-1 := by
    letI : Fintype (AdjoinRoot (g i)) := Fintype.ofFinite _
    rw [← Mathproof.Problem18DistinctDegreeSquare20260930.adjoinRoot_card (g i)]
    simp only [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,Fintype.card_subtype_eq]
  simp_rw [hc] at hcount
  rw [mul_comm (∏ i,(Nat.card K^(g i).natDegree-1))] at hcount
  exact Nat.eq_of_mul_eq_mul_right (product_positive g) hcount

end
end Mathproof.Problem18SquarefreeClassicalCount20260930
end

-- Module 209/1686: Mathproof.Meta.Problem18FixedConstantMonic20260930
section
noncomputable section
namespace Mathproof.Problem18FixedConstantMonic20260930
open Polynomial
open Mathproof.Problem18MonicDivisibilityBoundary20260930
variable {K : Type*} [Field K]

abbrev FixedConstant (n : ℕ) (c : K) := {f : MonicDegree (K:=K) n // f.val.coeff 0=c}

theorem monicCoefficients_zero (n : ℕ) (f : MonicDegree (K:=K) (n+1)) :
    FiniteFieldOrthogonalUnitaryTI.monicCoefficients (n+1) f 0=f.val.coeff 0 := by
  change f.val.eraseLead.coeff 0=f.val.coeff 0
  simp [eraseLead_coeff,f.property.2]

noncomputable def fixedConstantEquiv (n : ℕ) (c : K) :
    FixedConstant (K:=K) (n+1) c ≃ (Fin n → K) := by
  let e : FixedConstant (K:=K) (n+1) c ≃ {v : Fin (n+1) → K // v 0=c} :=
    (FiniteFieldOrthogonalUnitaryTI.monicCoefficients (K:=K) (n+1)).subtypeEquiv
      (fun f => by rw [monicCoefficients_zero])
  let t : {v : Fin (n+1) → K // v 0=c} ≃ (Fin n → K) :=
    { toFun := fun v => Fin.tail v.val
      invFun := fun v => ⟨Fin.cons c v,by simp⟩
      left_inv := by
        intro v
        apply Subtype.ext
        change Fin.cons c (Fin.tail v.val)=v.val
        simpa only [v.property] using Fin.cons_self_tail v.val
      right_inv := by intro v; rfl }
  exact e.trans t

theorem fixedConstant_card [Finite K] (n : ℕ) (c : K) :
    Nat.card (FixedConstant (K:=K) (n+1) c)=Nat.card K^n := by
  rw [Nat.card_congr (fixedConstantEquiv n c),Nat.card_fun,Nat.card_fin]

/-- Restricting the exact monic divisor bijection retains the constant coefficient equation. -/
noncomputable def fixedConstantDivisorEquiv {n : ℕ} (g : K[X]) (hg : g.Monic)
    (hgn : g.natDegree≤n) (hg0 : g.coeff 0≠0) (c : K) :
    {f : {f : MonicDegree (K:=K) n // g ∣ f.val} // f.val.val.coeff 0=c} ≃
      FixedConstant (K:=K) (n-g.natDegree) (c/g.coeff 0) := by
  apply (monicDivisibleEquiv g hg hgn).subtypeEquiv
  intro f
  have he := modByMonic_add_div f.val.val g
  rw [(modByMonic_eq_zero_iff_dvd hg).mpr f.property,zero_add] at he
  have hc := congrArg (fun p : K[X] => p.coeff 0) he
  rw [mul_coeff_zero] at hc
  change f.val.val.coeff 0=c ↔ (f.val.val /ₘ g).coeff 0=c/g.coeff 0
  rw [eq_div_iff hg0,← hc]
  constructor <;> intro hh <;> simpa only [mul_comm] using hh

theorem fixedConstant_divisor_card [Finite K] {n : ℕ} (g : K[X]) (hg : g.Monic)
    (hgn : g.natDegree<n) (hg0 : g.coeff 0≠0) (c : K) :
    Nat.card {f : {f : MonicDegree (K:=K) n // g ∣ f.val} // f.val.val.coeff 0=c}=
      Nat.card K^(n-g.natDegree-1) := by
  rw [Nat.card_congr (fixedConstantDivisorEquiv g hg hgn.le hg0 c)]
  have he : n-g.natDegree=(n-g.natDegree-1)+1 := by omega
  rw [he,fixedConstant_card]
  simp only [Nat.add_sub_cancel]

end Mathproof.Problem18FixedConstantMonic20260930
end
end

-- Module 210/1686: Mathproof.Meta.Problem18FixedConstantSieve20260930
section
noncomputable section
namespace Mathproof.Problem18FixedConstantSieve20260930
open Polynomial
open scoped BigOperators
open Mathproof.Problem18MonicDivisibilityBoundary20260930
open Mathproof.Problem18SquarefreeSieveBoundary20260930
open Mathproof.Problem18FixedConstantMonic20260930
variable {K : Type*} [Field K] [Finite K]

noncomputable instance fixedFintype (n : ℕ) (c : K) : Fintype (FixedConstant (K:=K) n c) :=
  Fintype.ofFinite _

noncomputable def fixedDivisorSwap {n : ℕ} (c : K) (g : K[X]) :
    {f : FixedConstant (K:=K) n c // g ∣ f.val.val} ≃
      {f : {f : MonicDegree (K:=K) n // g ∣ f.val} // f.val.val.coeff 0=c} where
  toFun f := ⟨⟨f.val.val,f.property⟩,f.val.property⟩
  invFun f := ⟨⟨f.val.val,f.property⟩,f.val.property⟩
  left_inv f := rfl
  right_inv f := rfl

/-- Exact repeated-factor fiber in the interior of a fixed nonzero constant slice. -/
theorem fixed_repeat_card {n d : ℕ} (c : K)
    (g : NonzeroIrreducibleDegree (K:=K) d) (hgn : 2*d<n) :
    Nat.card {f : FixedConstant (K:=K) n c // g.val.val.val^2 ∣ f.val.val}=
      Nat.card K^(n-2*d-1) := by
  have hg0 : g.val.val.val.coeff 0≠0 := by
    intro hh
    have hx : (X:K[X]) ∣ g.val.val.val := (X_dvd_iff).mpr hh
    have he := irreducible_X.dvd_irreducible_iff_associated g.val.property |>.mp hx
    exact g.property (Polynomial.eq_of_monic_of_associated g.val.val.property.1 monic_X he.symm)
  rw [Nat.card_congr (fixedDivisorSwap c (g.val.val.val^2))]
  have hd : (g.val.val.val^2).natDegree=2*d := by
    rw [natDegree_pow,g.val.val.property.2]
  simpa only [hd] using fixedConstant_divisor_card (g.val.val.val^2)
    (g.val.val.property.1.pow 2) (by simpa only [hd] using hgn) (by rw [pow_two,mul_coeff_zero]; exact mul_ne_zero hg0 hg0) c

noncomputable def fixedRepeatBound (n d : ℕ) : ℕ :=
  if 2*d<n then Nat.card K^(n-2*d-1) else if 2*d=n then 1 else 0

/-- A boundary square divisor determines the entire monic polynomial; larger divisors never occur. -/
theorem fixed_repeat_card_le {n d : ℕ} (c : K)
    (g : NonzeroIrreducibleDegree (K:=K) d) :
    Nat.card {f : FixedConstant (K:=K) n c // g.val.val.val^2 ∣ f.val.val}≤
      fixedRepeatBound (K:=K) n d := by
  classical
  unfold fixedRepeatBound
  split_ifs with hl he
  · exact le_of_eq (fixed_repeat_card c g hl)
  · have hi : Function.Injective (fun f : {f : FixedConstant (K:=K) n c // g.val.val.val^2 ∣ f.val.val} =>
        (⟨f.val.val,f.property⟩ : {f : MonicDegree (K:=K) n // g.val.val.val^2 ∣ f.val})) := by
      intro f h hh
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : {f : MonicDegree (K:=K) n // g.val.val.val^2 ∣ f.val} => z.val) hh
    have hh := Nat.card_le_card_of_injective _ hi
    have hcount := card_monic_square_divisible (n:=n) g.val.val.val g.val.val.property.1
      (by rw [g.val.val.property.2,he])
    rw [g.val.val.property.2,he,Nat.sub_self,pow_zero] at hcount
    exact hh.trans_eq hcount
  · apply le_of_eq
    apply Nat.card_eq_zero.mpr
    left
    refine ⟨fun f => ?_⟩
    have hd := natDegree_le_of_dvd f.property f.val.val.property.1.ne_zero
    rw [natDegree_pow,g.val.val.property.2,f.val.val.property.2] at hd
    omega

/-- Nonzero constant term removes the X-event from the actual squarefree sieve. -/
theorem fixed_bad_covered {n : ℕ} (c : K) (hc : c≠0)
    (f : FixedConstant (K:=K) n c) (hf : ¬Squarefree f.val.val) :
    ∃ (d : Fin (n+1)) (g : NonzeroIrreducibleDegree (K:=K) d),
      g.val.val.val^2 ∣ f.val.val := by
  have hn : ¬Good f.val := fun h => hf h.1
  rcases bad_covered f.val hn with hx | h
  · have hz := X_dvd_iff.mp hx
    exact (hc (f.property.symm.trans hz)).elim
  · exact h

/-- Actual finite union bound on a fixed nonzero constant slice. -/
theorem fixed_squarefree_sieve (n : ℕ) (c : K) (hc : c≠0) :
    Nat.card (FixedConstant (K:=K) n c)≤
      Nat.card {f : FixedConstant (K:=K) n c // Squarefree f.val.val}+
      ∑ d : Fin (n+1),∑ g : NonzeroIrreducibleDegree (K:=K) d,
        Nat.card {f : FixedConstant (K:=K) n c // g.val.val.val^2 ∣ f.val.val} := by
  let I := Σ d : Fin (n+1),NonzeroIrreducibleDegree (K:=K) d
  have h := card_le_good_add_sum_bad
    (fun f : FixedConstant (K:=K) n c => Squarefree f.val.val)
    (fun i : I => fun f : FixedConstant (K:=K) n c => i.2.val.val.val^2 ∣ f.val.val)
    (by intro f hf; obtain ⟨d,g,hg⟩ := fixed_bad_covered c hc f hf; exact ⟨⟨d,g⟩,hg⟩)
  simpa only [I,Fintype.sum_sigma] using h

/-- An explicit degree-indexed sieve retaining the exceptional equal-degree divisor layer. -/
theorem fixed_squarefree_degree_sieve (n : ℕ) (c : K) (hc : c≠0) :
    Nat.card (FixedConstant (K:=K) n c)≤
      Nat.card {f : FixedConstant (K:=K) n c // Squarefree f.val.val}+
      ∑ d : Fin (n+1),Nat.card (NonzeroIrreducibleDegree (K:=K) d)*fixedRepeatBound (K:=K) n d := by
  classical
  apply (fixed_squarefree_sieve n c hc).trans
  apply Nat.add_le_add_left
  apply Finset.sum_le_sum
  intro d _
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun (g : NonzeroIrreducibleDegree (K:=K) d) _ =>
    fixed_repeat_card_le (n:=n) c g)
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card,Nat.cast_id] using hh

end Mathproof.Problem18FixedConstantSieve20260930
end
end

-- Module 211/1686: Mathproof.Meta.Problem18FixedConstantDensity20260930
section
noncomputable section
namespace Mathproof.Problem18FixedConstantDensity20260930
open scoped BigOperators
open Mathproof.Problem18FixedConstantMonic20260930
open Mathproof.Problem18FixedConstantSieve20260930
open Mathproof.Problem18SquarefreeSieveBoundary20260930
variable {K : Type*} [Field K] [Fintype K]

def fixedContribution (n d : ℕ) : ℝ :=
  (Nat.card (NonzeroIrreducibleDegree (K:=K) d)*fixedRepeatBound (K:=K) n d : ℕ)/
    (Nat.card K : ℝ)^(n-1)

theorem fixedContribution_zero (n : ℕ) : fixedContribution (K:=K) n 0=0 := by
  simp only [fixedContribution,nonzero_irreducible_card_zero,zero_mul,Nat.cast_zero,zero_div]

theorem fixedContribution_le (n d : ℕ) (hn : 4≤n) (hd : 0<d)
    (hq3 : (3:ℝ)≤Nat.card K) :
    fixedContribution (K:=K) n d≤(1/3:ℝ)^d+if 2*d=n then 1/3 else 0 := by
  have hq : (0:ℝ)<Nat.card K := by linarith
  have hq1 : (1:ℝ)≤Nat.card K := by linarith
  have hc : (Nat.card (NonzeroIrreducibleDegree (K:=K) d):ℝ)≤(Nat.card K:ℝ)^d := by
    have hh := nonzero_irreducible_card_mul_degree_le (K:=K) d hd
    have : Nat.card (NonzeroIrreducibleDegree (K:=K) d)≤Nat.card K^d := by
      nlinarith
    exact_mod_cast this
  have hi : (Nat.card K:ℝ)⁻¹≤1/3 := by
    rw [inv_eq_one_div]
    exact (div_le_iff₀ hq).mpr (by linarith)
  unfold fixedContribution fixedRepeatBound
  by_cases hl : 2*d<n
  · have hne : ¬2*d=n := by omega
    rw [if_pos hl,if_neg hne,add_zero]
    push_cast
    have heq : (Nat.card K:ℝ)^(n-1)=
        (Nat.card K:ℝ)^(n-2*d-1)*(Nat.card K:ℝ)^d*(Nat.card K:ℝ)^d := by
      rw [← pow_add,← pow_add]
      congr 1
      omega
    have hb : (Nat.card K:ℝ)^d*(Nat.card K:ℝ)^(n-2*d-1)/(Nat.card K:ℝ)^(n-1)=
        ((Nat.card K:ℝ)⁻¹)^d := by
      rw [heq,inv_pow]
      field_simp
    have hbound := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (by positivity : (0:ℝ)≤(Nat.card K:ℝ)^(n-2*d-1)))
      (by positivity : (0:ℝ)≤(Nat.card K:ℝ)^(n-1))
    rw [hb] at hbound
    have hp := pow_le_pow_left₀ (by positivity : (0:ℝ)≤(Nat.card K:ℝ)⁻¹) hi d
    exact hbound.trans hp
  · rw [if_neg hl]
    by_cases he : 2*d=n
    · rw [if_pos he,if_pos he]
      simp only [mul_one]
      have hp : (Nat.card K:ℝ)^d*(Nat.card K:ℝ)≤(Nat.card K:ℝ)^(n-1) := by
        rw [← pow_succ]
        exact pow_le_pow_right₀ hq1 (by omega)
      have hh : (Nat.card (NonzeroIrreducibleDegree (K:=K) d):ℝ)/(Nat.card K:ℝ)^(n-1)≤1/3 := by
        apply le_trans (div_le_div_of_nonneg_right hc (by positivity))
        apply le_trans _ (by simpa only [inv_eq_one_div] using hi)
        apply (div_le_div_iff₀ (pow_pos hq _) hq).mpr
        simpa only [one_mul] using hp
      exact hh.trans (le_add_of_nonneg_left (by positivity))
    · rw [if_neg he,if_neg he]
      simp only [mul_zero,Nat.cast_zero,zero_div,add_zero]
      positivity

theorem boundary_layer_le (n m : ℕ) :
    (∑ d : Fin m,if 2*(d.val+1)=n then (1/3:ℝ) else 0)≤1/3 := by
  classical
  by_cases hh : ∃ d : Fin m,2*(d.val+1)=n
  · obtain ⟨d,hd⟩ := hh
    rw [Finset.sum_eq_single d]
    · simp only [if_pos hd,le_refl]
    · intro j hj hne
      have hnj : 2*(j.val+1)≠n := by
        intro he
        apply hne
        apply Fin.ext
        omega
      simp only [if_neg hnj]
    · intro h
      exact (h (Finset.mem_univ d)).elim
  · have hz : ∀ d : Fin m,2*(d.val+1)≠n := by simpa only [not_exists] using hh
    simp only [hz,if_false,Finset.sum_const_zero]
    norm_num

theorem geometric_layer_le (m : ℕ) :
    (∑ d : Fin m,(1/3:ℝ)^(d.val+1))≤1/2 := by
  rw [Fin.sum_univ_eq_sum_range (fun d : ℕ => (1/3:ℝ)^(d+1)) m]
  have hg := geom_sum_mul_neg (1/3:ℝ) m
  have hp := pow_nonneg (by norm_num : (0:ℝ)≤1/3) m
  have he : (∑ d∈Finset.range m,(1/3:ℝ)^(d+1))=
      (∑ d∈Finset.range m,(1/3:ℝ)^d)*(1/3) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => pow_succ _ _)
  rw [he]
  linarith

theorem fixed_total_contribution_le (n : ℕ) (hn : 4≤n) (hq3 : (3:ℝ)≤Nat.card K) :
    (∑ d : Fin (n+1),fixedContribution (K:=K) n d)≤5/6 := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,Fin.val_succ,fixedContribution_zero,zero_add]
  have hb := Finset.sum_le_sum (s:=Finset.univ)
    (fun (d : Fin n) _ => fixedContribution_le (K:=K) n (d.val+1) hn (by omega) hq3)
  rw [Finset.sum_add_distrib] at hb
  have hg := geometric_layer_le n
  have hh := boundary_layer_le n n
  simpa only [Fin.val_succ] using (show (∑ d : Fin n,fixedContribution (K:=K) n (d.val+1))≤5/6 by linarith)

/-- Uniform positive squarefree density inside every nonzero prescribed constant slice. -/
theorem fixed_constant_squarefree_density (hodd : ringChar K≠2) (n : ℕ) (hn : 4≤n)
    (c : K) (hc : c≠0) :
    (1/6:ℝ)≤(Nat.card {f : FixedConstant (K:=K) n c // Squarefree f.val.val}:ℝ)/
      (Nat.card K:ℝ)^(n-1) := by
  have hq3 : (3:ℝ)≤Nat.card K := by
    have ho := FiniteField.odd_card_of_char_ne_two hodd
    have hp := Fintype.one_lt_card (α:=K)
    have : 3≤Fintype.card K := by omega
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast this
  have hq : (0:ℝ)<Nat.card K := by linarith
  have hcard : Nat.card (FixedConstant (K:=K) n c)=Nat.card K^(n-1) := by
    simpa only [Nat.sub_add_cancel (by omega : 1≤n)] using fixedConstant_card (K:=K) (n-1) c
  have hs := fixed_squarefree_degree_sieve n c hc
  rw [hcard] at hs
  have hsR : (Nat.card K:ℝ)^(n-1)≤
      (Nat.card {f : FixedConstant (K:=K) n c // Squarefree f.val.val}:ℝ)+
      ∑ d : Fin (n+1),(Nat.card (NonzeroIrreducibleDegree (K:=K) d)*fixedRepeatBound (K:=K) n d:ℕ) := by
    exact_mod_cast hs
  have hh := div_le_div_of_nonneg_right hsR (le_of_lt (pow_pos hq (n-1)))
  rw [div_self (ne_of_gt (pow_pos hq _)),add_div,Nat.cast_sum,Finset.sum_div] at hh
  have ht := fixed_total_contribution_le (K:=K) n hn hq3
  change (∑ d : Fin (n+1),
    (Nat.card (NonzeroIrreducibleDegree (K:=K) d)*fixedRepeatBound (K:=K) n d:ℕ)/
      (Nat.card K:ℝ)^(n-1))≤5/6 at ht
  linarith

end Mathproof.Problem18FixedConstantDensity20260930
end
end

-- Module 212/1686: Mathproof.Meta.Problem18BoundaryOperatorDensity20260930
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18BoundaryOperatorDensity20260930
open Polynomial UniqueFactorizationMonoid
open scoped BigOperators
open Mathproof.Problem18BoundaryNormalizedFactors20260930
open Mathproof.Problem18FixedConstantMonic20260930
open Mathproof.Problem18FixedConstantDensity20260930
open Mathproof.Problem18SquarefreeClassicalCount20260930
variable {K V : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

local instance : Finite (Module.End K V) := by
  letI : Finite V := Finite.of_injective (Module.finBasis K V).equivFun
    (Module.finBasis K V).equivFun.injective
  exact Finite.of_injective (fun S : Module.End K V => (S : V → V)) DFunLike.coe_injective

abbrev OperatorsOf (B : LinearMap.BilinForm K V) (f : K[X]) :=
  {S : Module.End K V // S.charpoly=f ∧ B.IsSelfAdjoint S}

/-- The exact ordinary squarefree count, now indexed by the actual polynomial rather than
a supplied factorization tuple. -/
theorem odd_polynomial_operator_card (hodd : ringChar K≠2) (f : K[X])
    (hm : f.Monic) (hs : Squarefree f) (hp : 0<f.natDegree)
    (B : LinearMap.BilinForm K V) (hB : B.IsSymm) (hnB : B.Nondegenerate)
    (hdim : Module.finrank K V=f.natDegree) :
    Nat.card (OperatorsOf B f)*2=
      Nat.card (Mathproof.Problem18PrimaryOperatorOrbit20260930.isometrySubgroup (fun x y => B x y)) := by
  classical
  let I := FactorIndex f
  let g (i : I) := i.val
  letI (i : I) : Fact (Irreducible (g i)) := ⟨factor_irreducible f i⟩
  letI : Nonempty I := by
    by_contra h
    letI : IsEmpty I := ⟨fun i => h ⟨i⟩⟩
    have hh := congrArg Polynomial.natDegree (factor_product f hm hs)
    simp only [Finset.univ_eq_empty,Finset.prod_empty,natDegree_one] at hh
    omega
  have hc : Pairwise (fun i j : I => IsCoprime (g i) (g j)) := by
    intro i j hij
    apply (factor_irreducible f i).coprime_iff_not_dvd.mpr
    intro hd
    have he := Polynomial.eq_of_monic_of_associated (factor_monic f i) (factor_monic f j)
      (((factor_irreducible f i).dvd_irreducible_iff_associated (factor_irreducible f j)).mp hd)
    exact hij (Subtype.ext he)
  have hd : Module.finrank K V=∑ i,(g i).natDegree := by
    have hh := congrArg Polynomial.natDegree (factor_product f hm hs)
    rw [Polynomial.natDegree_prod_of_monic Finset.univ g (fun i _ => factor_monic f i)] at hh
    exact hdim.trans hh
  have he : OperatorsOf B f ≃ Mathproof.Problem18SquarefreeOperatorCount20260930.Operators g B :=
    Equiv.subtypeEquivRight (fun S => by rw [← factor_product f hm hs]; rfl)
  rw [Nat.card_congr he]
  exact odd_squarefree_operator_card g hodd (factor_monic f) hc B hB hnB hd

abbrev FixedSquarefree (n : ℕ) (c : K) :=
  {f : FixedConstant (K:=K) n c // Squarefree f.val.val}

abbrev FixedGoodOperators (B : LinearMap.BilinForm K V) (c : K) :=
  {S : Module.End K V // B.IsSelfAdjoint S ∧ Squarefree S.charpoly ∧ S.charpoly.coeff 0=c}

/-- Actual operators from distinct characteristic-polynomial fibers are distinct inputs. -/
theorem fixed_operator_family_count (hodd : ringChar K≠2) (n : ℕ) (hn : 0<n) (c : K)
    (B : LinearMap.BilinForm K V) (hB : B.IsSymm) (hnB : B.Nondegenerate)
    (hdim : Module.finrank K V=n) :
    Nat.card (FixedSquarefree (K:=K) n c)*
      Nat.card (Mathproof.Problem18PrimaryOperatorOrbit20260930.isometrySubgroup (fun x y => B x y)) ≤
        Nat.card (FixedGoodOperators B c)*2 := by
  classical
  let I := FixedSquarefree (K:=K) n c
  let f : (Σ p : I,OperatorsOf B p.val.val.val) → FixedGoodOperators B c :=
    fun z => ⟨z.2.val,z.2.property.2,
      z.2.property.1.symm ▸ z.1.property,
      z.2.property.1.symm ▸ z.1.val.property⟩
  have hf : Function.Injective f := by
    rintro ⟨p,S⟩ ⟨q,T⟩ h
    have hST : S.val=T.val := congrArg Subtype.val h
    have hpq : p=q := by
      apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      exact S.property.1.symm.trans ((congrArg (fun R : Module.End K V => R.charpoly) hST).trans T.property.1)
    subst q
    exact congrArg (Sigma.mk p) (Subtype.ext hST)
  have hc := Nat.card_le_card_of_injective f hf
  have hh := Nat.mul_le_mul_right 2 hc
  rw [Nat.card_sigma,Finset.sum_mul] at hh
  have hp (p : I) : Nat.card (OperatorsOf B p.val.val.val)*2=
      Nat.card (Mathproof.Problem18PrimaryOperatorOrbit20260930.isometrySubgroup (fun x y => B x y)) :=
    odd_polynomial_operator_card hodd p.val.val.val p.val.val.property.1 p.property
      (by simpa only [p.val.val.property.2] using hn) B hB hnB (hdim.trans p.val.val.property.2.symm)
  simp_rw [hp] at hh
  simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card] using hh

/-- Genuine operator mass in the prescribed nonzero constant slice.
Combined with GramEmbeddingCard this supplies rectangular input density, not merely polynomial density. -/
theorem fixed_operator_mass_lower (hodd : ringChar K≠2) (n : ℕ) (hn : 4≤n)
    (c : K) (hc : c≠0) (B : LinearMap.BilinForm K V) (hB : B.IsSymm)
    (hnB : B.Nondegenerate) (hdim : Module.finrank K V=n) :
    (Nat.card K:ℝ)^(n-1)*
      Nat.card (Mathproof.Problem18PrimaryOperatorOrbit20260930.isometrySubgroup (fun x y => B x y))/12 ≤
        Nat.card (FixedGoodOperators B c) := by
  have hq : (0:ℝ)<Nat.card K := by exact_mod_cast Nat.card_pos (α:=K)
  have hp := (le_div_iff₀ (pow_pos hq (n-1))).mp
    (fixed_constant_squarefree_density hodd n hn c hc)
  have hg : (0:ℝ)≤Nat.card (Mathproof.Problem18PrimaryOperatorOrbit20260930.isometrySubgroup (fun x y => B x y)) := by positivity
  have hm := mul_le_mul_of_nonneg_right hp hg
  have hs := fixed_operator_family_count hodd n (by omega) c B hB hnB hdim
  have hsR : (Nat.card (FixedSquarefree (K:=K) n c):ℝ)*
      Nat.card (Mathproof.Problem18PrimaryOperatorOrbit20260930.isometrySubgroup (fun x y => B x y)) ≤
        (Nat.card (FixedGoodOperators B c):ℝ)*2 := by exact_mod_cast hs
  change (1/6:ℝ)*(Nat.card K:ℝ)^(n-1)*
    Nat.card (Mathproof.Problem18PrimaryOperatorOrbit20260930.isometrySubgroup (fun x y => B x y)) ≤ _ at hm
  nlinarith

theorem charTwo_polynomial_operator_card [CharP K 2] (f : K[X])
    (hm : f.Monic) (hs : Squarefree f) (hp : 0<f.natDegree)
    (B : LinearMap.BilinForm K V) (hB : B.IsSymm) (hnB : B.Nondegenerate) (haB : ¬B.IsAlt)
    (hdim : Module.finrank K V=f.natDegree) :
    Nat.card (OperatorsOf B f)=
      Nat.card (Mathproof.Problem18PrimaryOperatorOrbit20260930.isometrySubgroup (fun x y => B x y)) := by
  classical
  let I := FactorIndex f
  let g (i : I) := i.val
  letI (i : I) : Fact (Irreducible (g i)) := ⟨factor_irreducible f i⟩
  letI : Nonempty I := by
    by_contra h
    letI : IsEmpty I := ⟨fun i => h ⟨i⟩⟩
    have hh := congrArg Polynomial.natDegree (factor_product f hm hs)
    simp only [Finset.univ_eq_empty,Finset.prod_empty,natDegree_one] at hh
    omega
  have hc : Pairwise (fun i j : I => IsCoprime (g i) (g j)) := by
    intro i j hij
    apply (factor_irreducible f i).coprime_iff_not_dvd.mpr
    intro hd
    have he := Polynomial.eq_of_monic_of_associated (factor_monic f i) (factor_monic f j)
      (((factor_irreducible f i).dvd_irreducible_iff_associated (factor_irreducible f j)).mp hd)
    exact hij (Subtype.ext he)
  have hd : Module.finrank K V=∑ i,(g i).natDegree := by
    have hh := congrArg Polynomial.natDegree (factor_product f hm hs)
    rw [Polynomial.natDegree_prod_of_monic Finset.univ g (fun i _ => factor_monic f i)] at hh
    exact hdim.trans hh
  have he : OperatorsOf B f ≃ Mathproof.Problem18SquarefreeOperatorCount20260930.Operators g B :=
    Equiv.subtypeEquivRight (fun S => by rw [← factor_product f hm hs]; rfl)
  rw [Nat.card_congr he]
  exact charTwo_squarefree_operator_card g (factor_monic f) hc B hB hnB haB hd

abbrev GoodPolynomials (n : ℕ) :=
  {f : Mathproof.Problem18MonicDivisibilityBoundary20260930.MonicDegree (K:=K) n //
    Squarefree f.val ∧ f.val.coeff 0≠0}
abbrev GoodOperators (B : LinearMap.BilinForm K V) :=
  {S : Module.End K V // B.IsSelfAdjoint S ∧ Squarefree S.charpoly ∧ S.charpoly.coeff 0≠0}

/-- Actual full squarefree invertible-constant operator mass in characteristic two. -/
theorem charTwo_operator_mass_lower [CharP K 2] (n : ℕ) (hn : 2≤n)
    (B : LinearMap.BilinForm K V) (hB : B.IsSymm) (hnB : B.Nondegenerate) (haB : ¬B.IsAlt)
    (hdim : Module.finrank K V=n) :
    (Nat.card K:ℝ)^n*
      Nat.card (Mathproof.Problem18PrimaryOperatorOrbit20260930.isometrySubgroup (fun x y => B x y))/24 ≤
        Nat.card (GoodOperators B) := by
  classical
  let I := GoodPolynomials (K:=K) n
  let f : (Σ p : I,OperatorsOf B p.val.val) → GoodOperators B :=
    fun z => ⟨z.2.val,z.2.property.2,
      z.2.property.1.symm ▸ z.1.property.1,
      z.2.property.1.symm ▸ z.1.property.2⟩
  have hf : Function.Injective f := by
    rintro ⟨p,S⟩ ⟨q,T⟩ h
    have hST : S.val=T.val := congrArg Subtype.val h
    have hpq : p=q := by
      apply Subtype.ext
      apply Subtype.ext
      exact S.property.1.symm.trans ((congrArg (fun R : Module.End K V => R.charpoly) hST).trans T.property.1)
    subst q
    exact congrArg (Sigma.mk p) (Subtype.ext hST)
  have hh := Nat.card_le_card_of_injective f hf
  rw [Nat.card_sigma] at hh
  have hp (p : I) : Nat.card (OperatorsOf B p.val.val)=
      Nat.card (Mathproof.Problem18PrimaryOperatorOrbit20260930.isometrySubgroup (fun x y => B x y)) :=
    charTwo_polynomial_operator_card p.val.val p.val.property.1 p.property.1
      (by rw [p.val.property.2]; omega) B hB hnB haB (hdim.trans p.val.property.2.symm)
  simp_rw [hp] at hh
  have hcount : Nat.card I*
      Nat.card (Mathproof.Problem18PrimaryOperatorOrbit20260930.isometrySubgroup (fun x y => B x y)) ≤
        Nat.card (GoodOperators B) := by
    simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card] using hh
  have hq : (0:ℝ)<Nat.card K := by exact_mod_cast Nat.card_pos (α:=K)
  have hpoly := (le_div_iff₀ (pow_pos hq n)).mp
    (Mathproof.Problem18SquarefreeDensityBoundary20260930.squarefree_nonzero_constant_density_ge (K:=K) n hn)
  have hmult := mul_le_mul_of_nonneg_right hpoly
    (show (0:ℝ)≤Nat.card (Mathproof.Problem18PrimaryOperatorOrbit20260930.isometrySubgroup (fun x y => B x y)) by positivity)
  have hcountR : (Nat.card I:ℝ)*
      Nat.card (Mathproof.Problem18PrimaryOperatorOrbit20260930.isometrySubgroup (fun x y => B x y)) ≤
        Nat.card (GoodOperators B) := by exact_mod_cast hcount
  change (1/24:ℝ)*(Nat.card K:ℝ)^n*
    Nat.card (Mathproof.Problem18PrimaryOperatorOrbit20260930.isometrySubgroup (fun x y => B x y)) ≤ _ at hmult
  nlinarith

end Mathproof.Problem18BoundaryOperatorDensity20260930
end
end

