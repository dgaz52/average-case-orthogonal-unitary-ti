/-
Copyright (c) 2026 David Ganz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported to the module system in 2026. For third-party work see NOTICE.
-/
module
public import TI.M0263
public import TI.M0322

@[expose] public section
set_option linter.all false

-- Module 683/1686: Mathproof.Meta.Problem18FieldPresentation20260930
section
/-! Every finite field has the actual power-basis presentation required by the root. -/
namespace Mathproof.Problem18FieldPresentation20260930
open scoped BigOperators
open Mathproof.Problem18AllFormatRoot20260930

noncomputable def zmodFin (p : ℕ) [NeZero p] : ZMod p ≃ Fin p where
  toFun x := ⟨x.val, x.val_lt⟩
  invFun i := (i.val : ZMod p)
  left_inv x := ZMod.natCast_zmod_val x
  right_inv i := by
    apply Fin.ext
    exact ZMod.val_cast_of_lt i.isLt

noncomputable def fromPowerBasis {K : Type} [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] [Algebra (ZMod p) K] (B : PowerBasis (ZMod p) K) : FieldPresentation K := by
  let co : K ≃ (Fin B.dim → Fin p) :=
    B.basis.equivFun.toEquiv.trans (Equiv.piCongrRight fun _ => zmodFin p)
  have hco (x : K) : x = ∑ i : Fin B.dim, ((co x i).val : K) * B.gen ^ i.val := by
    calc
      x = ∑ i : Fin B.dim, (B.basis.repr x i) • B.basis i := (B.basis.sum_repr x).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        change (B.basis.repr x i) • B.basis i =
          (((B.basis.repr x i).val : ℕ) : K) * B.gen ^ i.val
        rw [B.basis_eq_pow, Algebra.smul_def]
        congr 1
        calc
          algebraMap (ZMod p) K (B.basis.repr x i) =
              algebraMap (ZMod p) K ((B.basis.repr x i).val : ZMod p) :=
            congrArg (algebraMap (ZMod p) K) (ZMod.natCast_zmod_val (B.basis.repr x i)).symm
          _ = ((B.basis.repr x i).val : K) := map_natCast (algebraMap (ZMod p) K) _
  exact {
    p := p
    e := B.dim
    prime := Fact.out
    degree_pos := B.dim_pos
    characteristic := inferInstance
    generator := B.gen
    modulus := co (-(B.gen ^ B.dim))
    coordinate := co
    coordinate_spec := hco
    modulus_spec := by rw [← hco]; exact add_neg_cancel _ }

theorem exists_fieldPresentation (K : Type) [Field K] [Fintype K] :
    Nonempty (FieldPresentation K) := by
  let p := ringChar K
  have hp : p.Prime := CharP.char_is_prime K p
  letI : Fact p.Prime := ⟨hp⟩
  letI : Algebra (ZMod p) K := ZMod.algebra K p
  exact ⟨fromPowerBasis p (Field.powerBasisOfFiniteOfSeparable (ZMod p) K)⟩

end Mathproof.Problem18FieldPresentation20260930
end

-- Module 711/1686: Mathproof.Meta.Problem18DenseMonomialEnumeration20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Computable canonical exponent enumeration, without choice or an
unspecified ordering of a finite set. -/
namespace Mathproof.Problem18DenseMonomialEnumeration20260930
open MvPolynomial
open Mathproof.Meta.Problem18BoundedControlledDicksonEnumeration20260930

def boundedFunctions : (N B : Nat) → List (Fin N → Nat)
  | 0, _ => [Fin.elim0]
  | N+1, B => (List.finRange (B+1)).flatMap fun a =>
      (boundedFunctions N B).map (fun f => Fin.cases a.val f)

theorem mem_boundedFunctions_iff {N B : Nat} (f : Fin N → Nat) :
    f ∈ boundedFunctions N B ↔ ∀ i, f i ≤ B := by
  induction N with
  | zero =>
      have hf : f = Fin.elim0 := by funext i; exact Fin.elim0 i
      simp [boundedFunctions,hf]
  | succ N ih =>
      constructor
      · intro h
        obtain ⟨a,ha,hrest⟩ := List.mem_flatMap.mp h
        obtain ⟨g,hg,hfg⟩ := List.mem_map.mp hrest
        subst f
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using Nat.le_of_lt_succ a.isLt
        · exact (ih g).mp hg j
      · intro hf
        apply List.mem_flatMap.mpr
        refine ⟨⟨f 0,Nat.lt_succ_of_le (hf 0)⟩,by simp,?_⟩
        apply List.mem_map.mpr
        refine ⟨fun i => f i.succ,(ih _).mpr (fun i => hf i.succ),?_⟩
        funext i
        exact Fin.cases rfl (fun _ => rfl) i

theorem boundedFunctions_length (N B : Nat) :
    (boundedFunctions N B).length = (B+1)^N := by
  induction N with
  | zero => simp [boundedFunctions]
  | succ N ih =>
      simp [boundedFunctions,List.length_flatMap,ih,pow_succ,Nat.mul_comm]

def boundedExponents (N B : Nat) : List (FinExponent N) :=
  (boundedFunctions N B).map functionToExponent

theorem mem_boundedExponents_iff {N B : Nat} (a : FinExponent N) :
    a ∈ boundedExponents N B ↔ ∀ i, a i ≤ B := by
  constructor
  · intro h
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
    exact (mem_boundedFunctions_iff f).mp hf
  · intro ha
    exact List.mem_map.mpr ⟨a,(mem_boundedFunctions_iff a).mpr ha,by ext i; rfl⟩

theorem boundedExponents_length (N B : Nat) :
    (boundedExponents N B).length = (B+1)^N := by
  simp [boundedExponents,boundedFunctions_length]

theorem bounded_support_mem {N B : Nat} {K : Type*} [CommSemiring K]
    (f : MvPolynomial (Fin N) K) (hf : f.totalDegree ≤ B)
    {a : FinExponent N} (ha : a ∈ f.support) :
    a ∈ boundedExponents N B := by
  apply (mem_boundedExponents_iff a).mpr
  intro i
  exact (Finsupp.le_degree i a).trans ((le_totalDegree ha).trans hf)

theorem coefficients_determine_bounded_polynomial
    {N B : Nat} {K : Type*} [CommSemiring K]
    (f g : MvPolynomial (Fin N) K) (hf : f.totalDegree ≤ B) (hg : g.totalDegree ≤ B)
    (heq : ∀ a ∈ boundedExponents N B, f.coeff a = g.coeff a) : f = g := by
  ext a
  by_cases ha : a ∈ boundedExponents N B
  · exact heq a ha
  · have hf0 : f.coeff a = 0 := by
      by_contra h
      exact ha (bounded_support_mem f hf (mem_support_iff.mpr h))
    have hg0 : g.coeff a = 0 := by
      by_contra h
      exact ha (bounded_support_mem g hg (mem_support_iff.mpr h))
    rw [hf0,hg0]

end Mathproof.Problem18DenseMonomialEnumeration20260930
end

-- Module 715/1686: Mathproof.Meta.Problem18BoundedCompletionDegree20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! A coefficient-independent computable degree bound for finite Groebner bases.
The bound comes from the existing executable controlled Dickson enumeration.
Existential polynomial choices are kept separate from executable arithmetic. -/
noncomputable section
open scoped BigOperators
namespace Mathproof.Problem18BoundedCompletionDegree20260930
open MvPolynomial MonomialOrder
open Mathproof.LibraryBridges.Claude.GroebnerNormalForms_20260908
open Mathproof.Problem18GeneralBuchberger20260930
open Mathproof.Problem18BuchbergerRepresentation20260930
open Mathproof.Meta.Problem18BoundedControlledDickson20260930
open Mathproof.Meta.Problem18BoundedControlledDicksonEnumeration20260930
variable {N : Nat} {K : Type*} [Field K]

abbrev Reducer (G : Set (MvPolynomial (Fin N) K)) := {g // g ∈ G ∧ g ≠ 0}

theorem division_remainder_degree_bound (m : MonomialOrder (Fin N))
    (b : ι → MvPolynomial (Fin N) K) (q : ι →₀ MvPolynomial (Fin N) K)
    (f r : MvPolynomial (Fin N) K)
    (heq : f = Finsupp.linearCombination _ b q + r)
    (hq : ∀ i, m.toSyn (m.degree (b i * q i)) ≤ m.toSyn (m.degree f)) :
    m.toSyn (m.degree r) ≤ m.toSyn (m.degree f) := by
  have hr : r = f - Finsupp.linearCombination _ b q := by rw [heq]; ring
  rw [hr]
  apply m.degree_sub_le.trans
  apply sup_le le_rfl
  apply (degree_linearCombination_le_representationDegree m b q).trans
  exact Finset.sup_le (fun i _ => hq i)

theorem sPolynomial_totalDegree_le (f g : MvPolynomial (Fin N) K) :
    (degLex.sPolynomial f g).totalDegree ≤ f.totalDegree + g.totalDegree := by
  rw [← degree_degLexDegree]
  calc
    _ ≤ (degLex.degree f ⊔ degLex.degree g).degree :=
      Finsupp.DegLex.monotone_degree (degLex.degree_sPolynomial_le f g)
    _ ≤ (degLex.degree f + degLex.degree g).degree :=
      Finsupp.degree_mono (sup_le (self_le_add_right _ _) (self_le_add_left _ _))
    _ = _ := by rw [map_add, degree_degLexDegree, degree_degLexDegree]

theorem sPolynomial_mem_span (m : MonomialOrder (Fin N))
    (G : Set (MvPolynomial (Fin N) K)) {f g : MvPolynomial (Fin N) K}
    (hf : f ∈ G) (hg : g ∈ G) : m.sPolynomial f g ∈ generatedIdeal G := by
  rw [MonomialOrder.sPolynomial_def]
  exact (generatedIdeal G).sub_mem
    (Ideal.mul_mem_left _ _ (Ideal.subset_span hf))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span hg))

/-- A non-Groebner family bounded in degree has an actual nonzero reduced
ideal element of at most twice that degree. This is produced by division of
one of its critical pairs, using the general Buchberger correctness proof. -/
theorem non_groebner_small_obstruction
    (G : Set (MvPolynomial (Fin N) K)) (D : Nat)
    (hdegree : ∀ g ∈ G, g.totalDegree ≤ D)
    (hnot : ¬ IsGroebner degLex G) :
    ∃ r : MvPolynomial (Fin N) K, r ≠ 0 ∧ r ∈ generatedIdeal G ∧
      IsReduced degLex G r ∧ r.totalDegree ≤ 2*D := by
  classical
  by_contra hnone
  push_neg at hnone
  let b : Reducer G → MvPolynomial (Fin N) K := fun g => g.val
  have hb : ∀ i, b i ≠ 0 := fun i => i.property.2
  have hu : ∀ i, IsUnit (degLex.leadingCoeff (b i)) := fun i =>
    isUnit_iff_ne_zero.mpr (degLex.leadingCoeff_ne_zero_iff.mpr (hb i))
  have hcert : ∀ i j : Reducer G, ∃ q : Reducer G →₀ MvPolynomial (Fin N) K,
      Finsupp.linearCombination _ b q = degLex.sPolynomial (b i) (b j) ∧
      ∀ k, q k ≠ 0 → degLex.toSyn (degLex.degree (b k*q k)) <
        degLex.toSyn (degLex.degree (b i) ⊔ degLex.degree (b j)) := by
    intro i j
    by_cases hz : degLex.sPolynomial (b i) (b j) = 0
    · exact ⟨0, by simp [hz], by simp⟩
    obtain ⟨q,r,heq,hq,hr⟩ := degLex.div hu (degLex.sPolynomial (b i) (b j))
    have hrepI : Finsupp.linearCombination _ b q ∈ generatedIdeal G := by
      rw [Finsupp.linearCombination_apply]
      exact Ideal.sum_mem _ (fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span k.property.1))
    have hrI : r ∈ generatedIdeal G := by
      have hs := sPolynomial_mem_span degLex G i.property.1 j.property.1
      rw [heq] at hs
      simpa using (generatedIdeal G).sub_mem hs hrepI
    have hred : IsReduced degLex G r := by
      intro d hd g hg hg0
      exact hr d hd ⟨g,hg,hg0⟩
    have hrd : r.totalDegree ≤ 2*D := by
      apply (degLex_totalDegree_monotone
        (division_remainder_degree_bound degLex b q _ r heq hq)).trans
      exact (sPolynomial_totalDegree_le _ _).trans
        (by have hi := hdegree (b i) i.property.1; have hj := hdegree (b j) j.property.1; omega)
    have hr0 : r = 0 := by
      by_contra hr0
      exact (Nat.not_le_of_gt (hnone r hr0 hrI hred)) hrd
    refine ⟨q, by simpa [hr0] using heq.symm, ?_⟩
    intro k hk
    exact (hq k).trans_lt (degLex.degree_sPolynomial_lt_sup_degree hz)
  choose pairs hpairs hsmall using hcert
  apply hnot
  intro f hf hf0
  have hspan : generatedIdeal G = Ideal.span (Set.range b) := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      intro f hf
      by_cases hf0 : f = 0
      · simp [hf0]
      · exact Ideal.subset_span ⟨⟨f,hf,hf0⟩,rfl⟩
    · apply Ideal.span_le.mpr
      rintro f ⟨i,rfl⟩
      exact Ideal.subset_span i.property.1
  rw [hspan] at hf
  obtain ⟨q,hq⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.mp hf
  have hrep : ∃ q, Finsupp.linearCombination (MvPolynomial (Fin N) K) b q = f := by
    refine ⟨q,?_⟩
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul] using hq
  obtain ⟨i,hi⟩ := leading_divisibility_of_small_pairs degLex b hb pairs hpairs hsmall f hf0 hrep
  exact ⟨b i,i.property.1,hb i,hi⟩

end Mathproof.Problem18BoundedCompletionDegree20260930
end
end

-- Module 716/1686: Mathproof.Meta.Problem18BoundedMacaulay20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Bounded Macaulay spans retain actual original-generator representation
bounds, needed to turn uniform completion bounds into finite linear algebra. -/
noncomputable section
open scoped BigOperators
namespace Mathproof.Problem18BoundedMacaulay20260930
open MvPolynomial MonomialOrder
open Mathproof.LibraryBridges.Claude.GroebnerNormalForms_20260908
open Mathproof.Problem18BoundedCompletionDegree20260930
open Mathproof.Problem18GeneralBuchberger20260930
variable {N : Nat} {K : Type*} [Field K]

/-- Span of original generators multiplied by polynomials of degree at most E. -/
def macaulaySpan (F : Set (MvPolynomial (Fin N) K)) (E : Nat) :
    Submodule K (MvPolynomial (Fin N) K) :=
  Submodule.span K {z | ∃ f ∈ F, ∃ p : MvPolynomial (Fin N) K,
    p.totalDegree ≤ E ∧ z = p*f}

theorem macaulaySpan_mono {F : Set (MvPolynomial (Fin N) K)} {E D : Nat}
    (h : E ≤ D) : macaulaySpan F E ≤ macaulaySpan F D := by
  apply Submodule.span_mono
  rintro z ⟨f,hf,p,hp,rfl⟩
  exact ⟨f,hf,p,hp.trans h,rfl⟩

theorem generator_mem_macaulaySpan (F : Set (MvPolynomial (Fin N) K))
    (E : Nat) {f : MvPolynomial (Fin N) K} (hf : f ∈ F) :
    f ∈ macaulaySpan F E := by
  exact Submodule.subset_span ⟨f,hf,1,by simp,by simp⟩

theorem macaulaySpan_le_ideal (F : Set (MvPolynomial (Fin N) K)) (E : Nat) :
    macaulaySpan F E ≤ (generatedIdeal F).restrictScalars K := by
  apply Submodule.span_le.mpr
  rintro z ⟨f,hf,p,hp,rfl⟩
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span hf)

theorem mul_mem_macaulaySpan (F : Set (MvPolynomial (Fin N) K))
    (E D : Nat) (p z : MvPolynomial (Fin N) K)
    (hp : p.totalDegree ≤ D) (hz : z ∈ macaulaySpan F E) :
    p*z ∈ macaulaySpan F (E+D) := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨f,hf,q,hq,rfl⟩ := hx
      apply Submodule.subset_span
      refine ⟨f,hf,p*q,?_,by ring⟩
      exact (totalDegree_mul p q).trans (by omega)
  | zero => simp
  | add x y hx hy ihx ihy =>
      rw [mul_add]
      exact Submodule.add_mem _ ihx ihy
  | smul a x hx ih =>
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ _ ih

/-- Multiplication has additive total degree over the coefficient field. -/
theorem totalDegree_mul_eq_of_ne_zero (p q : MvPolynomial (Fin N) K)
    (hp : p ≠ 0) (hq : q ≠ 0) :
    (p*q).totalDegree = p.totalDegree + q.totalDegree := by
  rw [← degree_degLexDegree, degLex.degree_mul hp hq, map_add,
    degree_degLexDegree, degree_degLexDegree]

theorem multiplier_totalDegree_le (p q : MvPolynomial (Fin N) K)
    (hp : p ≠ 0) : q.totalDegree ≤ (p*q).totalDegree := by
  by_cases hq : q = 0
  · simp [hq]
  · rw [totalDegree_mul_eq_of_ne_zero p q hp hq]
    omega

/-- Macaulay spans are finite explicit monomial-row spans; polynomial
multipliers in the definition do not add hidden unbounded search. -/
theorem macaulaySpan_eq_monomial_span (F : Set (MvPolynomial (Fin N) K)) (E : Nat) :
    macaulaySpan F E = Submodule.span K {z | ∃ f ∈ F, ∃ a : Fin N →₀ Nat,
      a.degree ≤ E ∧ z = monomial a (1 : K)*f} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro z ⟨f,hf,p,hp,rfl⟩
    rw [MvPolynomial.as_sum p, Finset.sum_mul]
    apply Submodule.sum_mem
    intro a ha
    have hdeg : a.degree ≤ E := (le_totalDegree ha).trans hp
    have hm : monomial a (p.coeff a) * f = p.coeff a • (monomial a (1 : K)*f) := by
      rw [← smul_mul_assoc, MvPolynomial.smul_monomial]
      simp
    rw [hm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨f,hf,a,hdeg,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro z ⟨f,hf,a,ha,rfl⟩
    apply Submodule.subset_span
    exact ⟨f,hf,monomial a (1 : K),(totalDegree_monomial_le a (1 : K)).trans ha,rfl⟩

end Mathproof.Problem18BoundedMacaulay20260930
end
end

-- Module 717/1686: Mathproof.Meta.Problem18BoundedMacaulayCompletion20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Critical-pair division retains a uniform bound on actual coefficients
of representations in the original input family. -/
noncomputable section
open scoped BigOperators
namespace Mathproof.Problem18BoundedMacaulayCompletion20260930
open MvPolynomial MonomialOrder
open Mathproof.LibraryBridges.Claude.GroebnerNormalForms_20260908
open Mathproof.Problem18BoundedCompletionDegree20260930
open Mathproof.Problem18BoundedMacaulay20260930
open Mathproof.Problem18GeneralBuchberger20260930
variable {N : Nat} {K : Type*} [Field K]

theorem difference_monomial_totalDegree_le
    (f g : MvPolynomial (Fin N) K) (c : K) :
    (monomial (degLex.degree f-degLex.degree g) c).totalDegree ≤ f.totalDegree := by
  calc
    _ ≤ (degLex.degree f-degLex.degree g).degree := totalDegree_monomial_le _ _
    _ ≤ (degLex.degree f).degree := Finsupp.degree_mono tsub_le_self
    _ = _ := degree_degLexDegree

theorem sPolynomial_mem_macaulaySpan
    (F : Set (MvPolynomial (Fin N) K)) (E D : Nat)
    (f g : MvPolynomial (Fin N) K)
    (hf : f ∈ macaulaySpan F E) (hg : g ∈ macaulaySpan F E)
    (hfd : f.totalDegree ≤ D) (hgd : g.totalDegree ≤ D) :
    degLex.sPolynomial f g ∈ macaulaySpan F (E+2*D) := by
  rw [MonomialOrder.sPolynomial]
  apply Submodule.sub_mem
  · exact mul_mem_macaulaySpan F E (2*D) _ f
      ((difference_monomial_totalDegree_le g f _).trans (by omega)) hf
  · exact mul_mem_macaulaySpan F E (2*D) _ g
      ((difference_monomial_totalDegree_le f g _).trans (by omega)) hg

theorem non_groebner_macaulay_obstruction
    (F G : Set (MvPolynomial (Fin N) K)) (E D : Nat)
    (hGmem : ∀ g ∈ G, g ∈ macaulaySpan F E)
    (hdegree : ∀ g ∈ G, g.totalDegree ≤ D)
    (hnot : ¬ IsGroebner degLex G) :
    ∃ r : MvPolynomial (Fin N) K, r ≠ 0 ∧ r ∈ generatedIdeal G ∧
      IsReduced degLex G r ∧ r.totalDegree ≤ 2*D ∧
      r ∈ macaulaySpan F (E+2*D) := by
  classical
  by_contra hnone
  push Not at hnone
  let b : Reducer G → MvPolynomial (Fin N) K := fun g => g.val
  have hb : ∀ i, b i ≠ 0 := fun i => i.property.2
  have hu : ∀ i, IsUnit (degLex.leadingCoeff (b i)) := fun i =>
    isUnit_iff_ne_zero.mpr (degLex.leadingCoeff_ne_zero_iff.mpr (hb i))
  have hcert : ∀ i j : Reducer G, ∃ q : Reducer G →₀ MvPolynomial (Fin N) K,
      Finsupp.linearCombination _ b q = degLex.sPolynomial (b i) (b j) ∧
      ∀ k, q k ≠ 0 → degLex.toSyn (degLex.degree (b k*q k)) <
        degLex.toSyn (degLex.degree (b i) ⊔ degLex.degree (b j)) := by
    intro i j
    by_cases hz : degLex.sPolynomial (b i) (b j) = 0
    · exact ⟨0, by simp [hz], by simp⟩
    obtain ⟨q,r,heq,hq,hr⟩ := degLex.div hu (degLex.sPolynomial (b i) (b j))
    have hrepI : Finsupp.linearCombination _ b q ∈ generatedIdeal G := by
      rw [Finsupp.linearCombination_apply]
      exact Ideal.sum_mem _ (fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span k.property.1))
    have hrI : r ∈ generatedIdeal G := by
      have hs := sPolynomial_mem_span degLex G i.property.1 j.property.1
      rw [heq] at hs
      simpa using (generatedIdeal G).sub_mem hs hrepI
    have hred : IsReduced degLex G r := by
      intro d hd g hg hg0
      exact hr d hd ⟨g,hg,hg0⟩
    have hrd : r.totalDegree ≤ 2*D := by
      apply (degLex_totalDegree_monotone
        (division_remainder_degree_bound degLex b q _ r heq hq)).trans
      exact (sPolynomial_totalDegree_le _ _).trans
        (by have hi := hdegree (b i) i.property.1; have hj := hdegree (b j) j.property.1; omega)
    have hsbound : (degLex.sPolynomial (b i) (b j)).totalDegree ≤ 2*D :=
      (sPolynomial_totalDegree_le _ _).trans
        (by have hi := hdegree (b i) i.property.1; have hj := hdegree (b j) j.property.1; omega)
    have hmac : r ∈ macaulaySpan F (E+2*D) := by
      have hsmac := sPolynomial_mem_macaulaySpan F E D (b i) (b j)
        (hGmem _ i.property.1) (hGmem _ j.property.1)
        (hdegree _ i.property.1) (hdegree _ j.property.1)
      have hqmac : Finsupp.linearCombination _ b q ∈ macaulaySpan F (E+2*D) := by
        rw [Finsupp.linearCombination_apply]
        apply Submodule.sum_mem
        intro k hk
        have hqdeg : (q k).totalDegree ≤ 2*D :=
          (multiplier_totalDegree_le (b k) (q k) (hb k)).trans
            ((degLex_totalDegree_monotone (hq k)).trans hsbound)
        exact mul_mem_macaulaySpan F E (2*D) (q k) (b k) hqdeg (hGmem _ k.property.1)
      rw [heq] at hsmac
      simpa using (macaulaySpan F (E+2*D)).sub_mem hsmac hqmac
    have hr0 : r = 0 := by
      by_contra hr0
      exact hnone r hr0 hrI hred hrd hmac
    refine ⟨q, by simpa [hr0] using heq.symm, ?_⟩
    intro k hk
    exact (hq k).trans_lt (degLex.degree_sPolynomial_lt_sup_degree hz)
  choose pairs hpairs hsmall using hcert
  apply hnot
  intro f hf hf0
  have hspan : generatedIdeal G = Ideal.span (Set.range b) := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      intro f hf
      by_cases hf0 : f = 0
      · simp [hf0]
      · exact Ideal.subset_span ⟨⟨f,hf,hf0⟩,rfl⟩
    · apply Ideal.span_le.mpr
      rintro f ⟨i,rfl⟩
      exact Ideal.subset_span i.property.1
  rw [hspan] at hf
  obtain ⟨q,hq⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.mp hf
  have hrep : ∃ q, Finsupp.linearCombination (MvPolynomial (Fin N) K) b q = f := by
    refine ⟨q,?_⟩
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul] using hq
  obtain ⟨i,hi⟩ := leading_divisibility_of_small_pairs degLex b hb pairs hpairs hsmall f hf0 hrep
  exact ⟨b i,i.property.1,hb i,hi⟩

end Mathproof.Problem18BoundedMacaulayCompletion20260930
end
end

-- Module 718/1686: Mathproof.Meta.Problem18UniformIdealCertificate20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Uniform finite Groebner basis degree bounds, with a computable bound
obtained by finite enumeration of controlled Dickson histories. -/
noncomputable section
namespace Mathproof.Problem18UniformIdealCertificate20260930
open MvPolynomial MonomialOrder
open Mathproof.LibraryBridges.Claude.GroebnerNormalForms_20260908
open Mathproof.Problem18BoundedCompletionDegree20260930
open Mathproof.Problem18BoundedMacaulay20260930
open Mathproof.Problem18BoundedMacaulayCompletion20260930
open Mathproof.Meta.Problem18BoundedControlledDickson20260930
open Mathproof.Meta.Problem18BoundedControlledDicksonEnumeration20260930
variable {N : Nat} {K : Type*} [Field K]

/-- After n potential appends, either a basis has already been reached or
there is an actual controlled exponent history of length n. -/
theorem macaulay_completion_alternative
    (F : Finset (MvPolynomial (Fin N) K)) (d : Nat)
    (hF : ∀ f ∈ F, f.totalDegree ≤ d) (n : Nat) :
    (∃ G : Finset (MvPolynomial (Fin N) K),
      IsBasisFor degLex (generatedIdeal (F : Set (MvPolynomial (Fin N) K))) (G : Set (MvPolynomial (Fin N) K)) ∧
      (∀ g ∈ G, g.totalDegree ≤ d*2^n) ∧
      ∀ g ∈ G, g ∈ macaulaySpan (F : Set (MvPolynomial (Fin N) K)) (2*d*2^n)) ∨
    (∃ G : Finset (MvPolynomial (Fin N) K), ∃ l : List (FinExponent N),
      l.length = n ∧ Relation.ReflTransGen (ControlledExtension d) l [] ∧
      generatedIdeal (G : Set (MvPolynomial (Fin N) K)) = generatedIdeal (F : Set (MvPolynomial (Fin N) K)) ∧
      (∀ g ∈ G, g.totalDegree ≤ d*2^n) ∧
      (∀ g ∈ G, g ∈ macaulaySpan (F : Set (MvPolynomial (Fin N) K)) (2*d*2^n)) ∧
      ∀ a ∈ l, ∃ g ∈ G, g ≠ 0 ∧ degLex.degree g = a) := by
  classical
  induction n with
  | zero =>
      right
      refine ⟨F,[],rfl,Relation.ReflTransGen.refl,rfl,?_,?_,by simp⟩
      · simpa using hF
      · intro g hg
        exact generator_mem_macaulaySpan _ _ hg
  | succ n ih =>
      have hmono : d*2^n ≤ d*2^(n+1) := by
        exact Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by omega) (by omega))
      have hEmono : 2*d*2^n ≤ 2*d*2^(n+1) := by
        exact Nat.mul_le_mul_left (2*d) (Nat.pow_le_pow_right (by omega) (by omega))
      rcases ih with ⟨G,hGB,hdeg,hmac⟩ | ⟨G,l,hlen,hreach,hspan,hdeg,hmac,hcover⟩
      · exact Or.inl ⟨G,hGB,(fun g hg => (hdeg g hg).trans hmono),
          fun g hg => macaulaySpan_mono hEmono (hmac g hg)⟩
      · by_cases hGB : IsGroebner degLex (G : Set (MvPolynomial (Fin N) K))
        · exact Or.inl ⟨G,⟨hGB,hspan⟩,(fun g hg => (hdeg g hg).trans hmono),
            fun g hg => macaulaySpan_mono hEmono (hmac g hg)⟩
        · right
          obtain ⟨r,hr0,hrI,hred,hrdeg,hrmac⟩ :=
            non_groebner_macaulay_obstruction (F : Set (MvPolynomial (Fin N) K))
              (G : Set (MvPolynomial (Fin N) K)) (2*d*2^n) (d*2^n) hmac hdeg hGB
          have hrbound : r.totalDegree ≤ d*2^(n+1) := by
            calc r.totalDegree ≤ 2*(d*2^n) := hrdeg
                 _ = d*2^(n+1) := by rw [pow_succ]; ring
          have hfresh : ∀ a ∈ l, ¬ ExponentDivides a (degLex.degree r) := by
            intro a ha
            obtain ⟨g,hg,hg0,hga⟩ := hcover a ha
            rw [← hga]
            exact hred (degLex.degree r) (degLex.degree_mem_support hr0) g hg hg0
          have hcoord : ∀ i, degLex.degree r i ≤ d*2^(l.length+1) := by
            intro i
            rw [hlen]
            exact (Finsupp.le_degree i (degLex.degree r)).trans
              (by simpa only [degree_degLexDegree] using hrbound)
          have hnewspan : generatedIdeal (insert r (G : Set (MvPolynomial (Fin N) K))) = generatedIdeal (G : Set (MvPolynomial (Fin N) K)) := by
            apply le_antisymm
            · apply Ideal.span_le.mpr
              intro f hf
              rcases Set.mem_insert_iff.mp hf with rfl | hf
              · exact hrI
              · exact Ideal.subset_span hf
            · exact Ideal.span_mono (Set.subset_insert _ _)
          refine ⟨insert r G,degLex.degree r :: l,by simp [hlen],
            Relation.ReflTransGen.head ⟨degLex.degree r,rfl,hfresh,hcoord⟩ hreach,
            ?_,?_,?_,?_⟩
          · simpa only [Finset.coe_insert] using hnewspan.trans hspan
          · intro g hg
            rcases Finset.mem_insert.mp hg with rfl | hg
            · exact hrbound
            · exact (hdeg g hg).trans hmono
          · intro g hg
            rcases Finset.mem_insert.mp hg with rfl | hg
            · convert hrmac using 1 <;> congr 1 <;> rw [pow_succ] <;> ring
            · exact macaulaySpan_mono hEmono (hmac g hg)
          · intro a ha
            rcases List.mem_cons.mp ha with rfl | ha
            · exact ⟨r,Finset.mem_insert_self _ _,hr0,rfl⟩
            · obtain ⟨g,hg,hg0,hga⟩ := hcover a ha
              exact ⟨g,Finset.mem_insert_of_mem hg,hg0,hga⟩

/-- Every finite family in N variables of total degree at most d admits an
actual finite Groebner basis whose degree is bounded by a computable function
of N and d alone. No coefficient data enters the bound. -/
theorem exists_uniform_macaulay_groebner
    (F : Finset (MvPolynomial (Fin N) K)) (d : Nat)
    (hF : ∀ f ∈ F, f.totalDegree ≤ d) :
    ∃ G : Finset (MvPolynomial (Fin N) K),
      IsBasisFor degLex (generatedIdeal (F : Set (MvPolynomial (Fin N) K))) (G : Set (MvPolynomial (Fin N) K)) ∧
      (∀ g ∈ G, g.totalDegree ≤ d*2^(controlledDepth N d)) ∧
      ∀ g ∈ G, g ∈ macaulaySpan (F : Set (MvPolynomial (Fin N) K))
        (2*d*2^(controlledDepth N d)) := by
  rcases macaulay_completion_alternative F d hF (controlledDepth N d) with h | h
  · exact h
  · obtain ⟨G,l,hlen,hreach,_⟩ := h
    have hlt := controlled_history_length_lt_depth hreach
    omega

/-- Uniform original-generator certificate bound for the unit ideal. -/
theorem one_mem_ideal_iff_uniform_macaulay
    (F : Finset (MvPolynomial (Fin N) K)) (d : Nat)
    (hF : ∀ f ∈ F, f.totalDegree ≤ d) :
    (1 : MvPolynomial (Fin N) K) ∈ generatedIdeal (F : Set (MvPolynomial (Fin N) K)) ↔
      (1 : MvPolynomial (Fin N) K) ∈ macaulaySpan (F : Set (MvPolynomial (Fin N) K))
        (2*d*2^(controlledDepth N d)) := by
  classical
  constructor
  · intro h1
    obtain ⟨G,hG,hdeg,hmac⟩ := exists_uniform_macaulay_groebner F d hF
    obtain ⟨g,hg,hg0,hdiv⟩ := hG.1 1 (hG.2.symm ▸ h1) one_ne_zero
    have hgdegree : degLex.degree g = 0 := by
      apply le_antisymm
      · intro i
        simpa only [degLex.degree_one] using hdiv i
      · exact bot_le
    have hgeq := degLex.eq_C_of_degree_eq_zero hgdegree
    have hlc : degLex.leadingCoeff g ≠ 0 := degLex.leadingCoeff_ne_zero_iff.mpr hg0
    have hmul := (macaulaySpan (F : Set (MvPolynomial (Fin N) K))
      (2*d*2^(controlledDepth N d))).smul_mem (degLex.leadingCoeff g)⁻¹ (hmac g hg)
    rw [hgeq, degLex.leadingCoeff_C, smul_eq_C_mul, ← map_mul, inv_mul_cancel₀ hlc, map_one] at hmul
    exact hmul
  · intro h
    exact macaulaySpan_le_ideal _ _ h

end Mathproof.Problem18UniformIdealCertificate20260930
end
end

-- Module 719/1686: Mathproof.Meta.Problem18MacaulayAlgorithm20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! The Macaulay primitive operates on coefficient vectors: polynomial objects
occur only in its correctness theorem, not in the executable row builder. -/
namespace Mathproof.Problem18MacaulayAlgorithm20260930
open scoped BigOperators
open MvPolynomial
open Mathproof.Problem18DenseMonomialEnumeration20260930
open Mathproof.Meta.Problem18BoundedControlledDicksonEnumeration20260930
open Problem18ArrayElimination20260929 Problem18Elimination20260929
variable {N : Nat} {K : Type*} [Field K]

abbrev DenseInput (N d : Nat) (K : Type*) := Vector K (boundedExponents N d).length

def inputCoefficient (d : Nat) (v : DenseInput N d K) (a : FinExponent N) : K :=
  let i := (boundedExponents N d).idxOf a
  if h : i < (boundedExponents N d).length then v[i] else 0

def exponentWeight (a : FinExponent N) : Nat := ∑ i : Fin N, a i

def subtractExponent (a b : FinExponent N) : FinExponent N :=
  functionToExponent (fun i => a i-b i)

@[simp] theorem exponentWeight_eq_degree (a : FinExponent N) :
    exponentWeight a = a.degree := (Finsupp.degree_eq_sum a).symm

@[simp] theorem subtractExponent_eq (a b : FinExponent N) :
    subtractExponent a b = a-b := by ext i; rfl
def multiplierExponents (N E : Nat) : List (FinExponent N) :=
  (boundedExponents N E).filter (fun a => decide (exponentWeight a ≤ E))

def shiftedRow (d B : Nat) (v : DenseInput N d K) (a : FinExponent N) :
    Vector K (boundedExponents N B).length :=
  Vector.ofFn fun i =>
    let b := (boundedExponents N B)[i.val]
    if a ≤ b then inputCoefficient d v (subtractExponent b a) else 0

def macaulayRows (d E : Nat) (vs : List (DenseInput N d K)) :
    List (Vector K (boundedExponents N (d+E)).length) :=
  vs.flatMap fun v => (multiplierExponents N E).map (shiftedRow d (d+E) v)

def constantRow (N B : Nat) : Vector K (boundedExponents N B).length :=
  Vector.ofFn fun i => if (boundedExponents N B)[i.val] = 0 then 1 else 0

/-- The bit reports membership of one in the bounded Macaulay row space. -/
def unitIdealCheck [DecidableEq K] (d : Nat) (vs : List (DenseInput N d K)) : Bool × Nat :=
  let E := 2*d*2^(controlledDepth N d)
  spanCheck (macaulayRows d E vs) (constantRow N (d+E))

def ValidDenseInput (d : Nat) (v : DenseInput N d K)
    (f : MvPolynomial (Fin N) K) : Prop :=
  f.totalDegree ≤ d ∧ ∀ i : Fin (boundedExponents N d).length,
    v[i.val] = f.coeff ((boundedExponents N d)[i.val])

theorem inputCoefficient_correct (d : Nat) (v : DenseInput N d K)
    (f : MvPolynomial (Fin N) K) (hv : ValidDenseInput d v f) (a : FinExponent N) :
    inputCoefficient d v a = f.coeff a := by
  dsimp only [inputCoefficient]
  split_ifs with h
  · simpa only [List.getElem_idxOf h] using hv.2 ⟨_,h⟩
  · have ha : a ∉ boundedExponents N d := by
      intro ha
      exact h (List.idxOf_lt_length_of_mem ha)
    symm
    by_contra hcoeff
    exact ha (bounded_support_mem f hv.1 (mem_support_iff.mpr hcoeff))

theorem mem_multiplierExponents_iff (E : Nat) (a : FinExponent N) :
    a ∈ multiplierExponents N E ↔ a.degree ≤ E := by
  simp only [multiplierExponents,List.mem_filter,decide_eq_true_eq,exponentWeight_eq_degree]
  constructor
  · exact And.right
  · intro ha
    exact ⟨(mem_boundedExponents_iff a).mpr (fun i => (Finsupp.le_degree i a).trans ha),ha⟩

theorem shiftedRow_correct (d B : Nat) (v : DenseInput N d K)
    (f : MvPolynomial (Fin N) K) (hv : ValidDenseInput d v f) (a : FinExponent N) :
    read (shiftedRow d B v a) =
      fun i => (monomial a (1 : K)*f).coeff ((boundedExponents N B)[i.val]) := by
  classical
  rw [shiftedRow,read_ofFn]
  funext i
  simp only [coeff_monomial_mul',one_mul,subtractExponent_eq,inputCoefficient_correct d v f hv]

theorem macaulayRows_length (d E : Nat) (vs : List (DenseInput N d K)) :
    (macaulayRows d E vs).length = vs.length*(multiplierExponents N E).length := by
  simp [macaulayRows,List.length_flatMap]

theorem multiplierExponents_length_le (E : Nat) :
    (multiplierExponents N E).length ≤ (E+1)^N := by
  exact (List.length_filter_le _ _).trans_eq (boundedExponents_length N E)

theorem unitIdealCheck_cost [DecidableEq K] (d : Nat) (vs : List (DenseInput N d K)) :
    (unitIdealCheck d vs).2 ≤
      let E := 2*d*2^(controlledDepth N d)
      let r := vs.length*(multiplierExponents N E).length
      let c := (d+E+1)^N
      r*c+(2*c+1)*r^2+c := by
  unfold unitIdealCheck
  have h := spanCheck_cost_le (macaulayRows d (2*d*2^(controlledDepth N d)) vs)
    (constantRow N (d+2*d*2^(controlledDepth N d)) : Vector K _)
  simpa only [macaulayRows_length,boundedExponents_length] using h

end Mathproof.Problem18MacaulayAlgorithm20260930
end

-- Module 720/1686: Mathproof.Meta.Problem18PolynomialCompression20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Gaussian compression of formal coefficient rows. This does not identify polynomial
functions over a finite field: equality is in the formal monomial coefficient space. -/
namespace Mathproof.Problem18PolynomialCompression20261001
open scoped BigOperators
open Problem18Elimination20260929 Problem18ArrayElimination20260929
  Problem18MacaulayAlgorithm20260930 Problem18DenseMonomialEnumeration20260930
variable {K : Type*} [Field K] [DecidableEq K] {N : Nat}

def selectRows (chosen : List (Vector K N)) : List (Vector K N)→List (Vector K N)×Nat
  | [] => (chosen,0)
  | v::vs =>
    let h:=spanCheck chosen v
    let r:=selectRows (if h.1 then chosen else v::chosen) vs
    (r.1,r.2+h.2)

theorem rowSpan_cons_eq (v : Fin N→K) (vs : List (Fin N→K)) :
    rowSpan (K:=K) (v::vs)=Submodule.span K {v} ⊔ rowSpan (K:=K) vs := by
  have he : {w | w∈v::vs}=insert v {w | w∈vs} := by ext w; simp
  rw [rowSpan,he,Submodule.span_insert]
  rfl

theorem selectedRows_span (chosen candidates : List (Vector K N)) :
    rowSpan (K:=K) (((selectRows chosen candidates).1).map read)=
      rowSpan (K:=K) (chosen.map read) ⊔ rowSpan (K:=K) (candidates.map read) := by
  induction candidates generalizing chosen with
  | nil => simp [selectRows,rowSpan]
  | cons v vs ih =>
    simp only [selectRows,List.map_cons]
    rw [ih,rowSpan_cons_eq]
    split_ifs with h
    · have hv: read v∈rowSpan (K:=K) (chosen.map read):=(spanCheck_iff chosen v).mp h
      have hs:Submodule.span K {read v}≤ rowSpan (K:=K) (chosen.map read):=
        (Submodule.span_singleton_le_iff_mem _ _).mpr hv
      exact (sup_assoc _ _ _).symm.trans (congrArg (fun W=>W⊔rowSpan (K:=K) (vs.map read))
        (sup_eq_left.mpr hs)) |>.symm
    · rw [List.map_cons,rowSpan_cons_eq]
      simp only [sup_assoc,sup_left_comm,sup_comm]

theorem selectedRows_independent (chosen candidates : List (Vector K N))
    (hc : LinearIndepOn K read {v | v∈chosen}) :
    LinearIndepOn K read {v | v∈(selectRows chosen candidates).1} := by
  induction candidates generalizing chosen with
  | nil => exact hc
  | cons v vs ih =>
    simp only [selectRows]
    apply ih
    split_ifs with h
    · exact hc
    · have hv:read v∉rowSpan (K:=K) (chosen.map read):=fun hv=>h ((spanCheck_iff chosen v).mpr hv)
      have he : {w | w∈v::chosen}=insert v {w | w∈chosen} := by ext w; simp
      rw [he]
      apply hc.insert
      have hm : read '' {w | w∈chosen}={z | z∈chosen.map read} := by ext z; simp
      rw [hm]
      exact hv

theorem selectedRows_nodup (chosen candidates : List (Vector K N)) (hc : chosen.Nodup) :
    (selectRows chosen candidates).1.Nodup := by
  induction candidates generalizing chosen with
  | nil => exact hc
  | cons v vs ih =>
    simp only [selectRows]
    apply ih
    split_ifs with h
    · exact hc
    · apply List.nodup_cons.mpr
      refine ⟨?_,hc⟩
      intro hv
      exact h ((spanCheck_iff chosen v).mpr (mem_rowSpan _ _ (List.mem_map.mpr ⟨v,hv,rfl⟩)))

theorem independent_rows_length (chosen : List (Vector K N))
    (hi : LinearIndepOn K read {v | v∈chosen}) (hn : chosen.Nodup) : chosen.length≤N := by
  classical
  letI : Fintype {v // v∈chosen}:=Fintype.ofFinset (p := {v | v ∈ chosen}) chosen.toFinset (by intro v; change v∈chosen.toFinset ↔ v∈chosen; simp)
  have hc:Fintype.card {v // v∈chosen}=chosen.length := by
    rw [Fintype.card_of_subtype chosen.toFinset (by intro v; simp)]
    exact List.toFinset_card_of_nodup hn
  have hl:LinearIndependent K (fun v : {v // v∈chosen}=>read v.val):=hi
  have h:=hl.fintype_card_le_finrank
  rw [hc] at h
  simpa using h

theorem selectedRows_mem (chosen candidates : List (Vector K N)) (v : Vector K N)
    (hv : v∈(selectRows chosen candidates).1) : v∈chosen ∨ v∈candidates := by
  induction candidates generalizing chosen with
  | nil => exact Or.inl hv
  | cons w ws ih =>
    simp only [selectRows] at hv
    rcases ih _ hv with hc | ht
    · split_ifs at hc with h
      · exact Or.inl hc
      · rcases List.mem_cons.mp hc with rfl | hc
        · exact Or.inr (by simp)
        · exact Or.inl hc
    · exact Or.inr (List.mem_cons_of_mem w ht)

def compress (vs : List (Vector K N)) : List (Vector K N)×Nat := selectRows [] vs

theorem compress_span (vs : List (Vector K N)) :
    rowSpan (K:=K) ((compress vs).1.map read)=rowSpan (K:=K) (vs.map read) := by
  simpa [compress,rowSpan] using selectedRows_span ([]:List (Vector K N)) vs

theorem compress_length (vs : List (Vector K N)) : (compress vs).1.length≤N :=
  independent_rows_length _ (selectedRows_independent [] vs (by simp))
    (selectedRows_nodup [] vs (by simp))

theorem independent_rows_finrank (chosen : List (Vector K N))
    (hi : LinearIndepOn K read {v | v∈chosen}) (hn : chosen.Nodup) :
    Module.finrank K (rowSpan (K:=K) (chosen.map read))=chosen.length := by
  classical
  letI : Fintype {v // v∈chosen}:=Fintype.ofFinset (p := {v | v ∈ chosen}) chosen.toFinset (by intro v; change v∈chosen.toFinset ↔ v∈chosen; simp)
  have hc:Fintype.card {v // v∈chosen}=chosen.length := by
    rw [Fintype.card_of_subtype chosen.toFinset (by intro v; simp)]
    exact List.toFinset_card_of_nodup hn
  have hl:LinearIndependent K (fun v : {v // v∈chosen}=>read v.val):=hi
  have he:Set.range (fun v : {v // v∈chosen}=>read v.val)={x | x∈chosen.map read} := by
    ext x
    simp
  have h:=finrank_span_eq_card (b:=fun v : {v // v∈chosen}=>read v.val) hl
  rw [he,hc] at h
  exact h

theorem compress_finrank (vs : List (Vector K N)) :
    (compress vs).1.length=Module.finrank K (rowSpan (K:=K) (vs.map read)) := by
  rw [←compress_span vs]
  exact (independent_rows_finrank _ (selectedRows_independent [] vs (by simp))
    (selectedRows_nodup [] vs (by simp))).symm

/-- Actual rank, useful for the assignment-independent augmented rank check. -/
def matrixRank {r c : Nat} (A : Matrix (Fin r) (Fin c) K) : Nat :=
  (compress ((List.finRange c).map (fun j=>Vector.ofFn (fun i=>A i j)))).1.length

theorem matrixRank_correct {r c : Nat} (A : Matrix (Fin r) (Fin c) K) : matrixRank A=A.rank := by
  rw [matrixRank,compress_finrank,Matrix.rank_eq_finrank_span_cols]
  have he : {v | v∈((List.finRange c).map (fun j=>Vector.ofFn (fun i=>A i j))).map read}=
      Set.range A.col := by
    ext v
    simp [List.map_map,read_ofFn,Matrix.col,Matrix.transpose,Function.comp_def,Set.mem_range]
    rfl
  rw [rowSpan,he]

def testBudget (N : Nat) : Nat := N*N+(2*N+1)*N^2+N

theorem selectedRows_cost (chosen candidates : List (Vector K N))
    (hi : LinearIndepOn K read {v | v∈chosen}) (hn : chosen.Nodup) :
    (selectRows chosen candidates).2≤ candidates.length*testBudget N := by
  induction candidates generalizing chosen with
  | nil => simp [selectRows]
  | cons v vs ih =>
    have hsize:=independent_rows_length chosen hi hn
    have hc:(spanCheck chosen v).2≤testBudget N :=
      (spanCheck_cost_le chosen v).trans (by unfold testBudget; gcongr)
    have hnextI:LinearIndepOn K read {w | w∈if (spanCheck chosen v).1 then chosen else v::chosen} := by
      simpa [selectRows] using selectedRows_independent chosen [v] hi
    have hnextN:(if (spanCheck chosen v).1 then chosen else v::chosen).Nodup := by
      simpa [selectRows] using selectedRows_nodup chosen [v] hn
    have hh:=ih _ hnextI hnextN
    simp only [selectRows,List.length_cons]
    nlinarith

theorem compress_cost (vs : List (Vector K N)) :
    (compress vs).2≤vs.length*testBudget N := selectedRows_cost [] vs (by simp) (by simp)

/-- Every linear test has exactly the same common zero set after coefficient compression. -/
theorem compress_linear_zeros (vs : List (Vector K N)) (e : (Fin N→K)→ₗ[K]K) :
    (∀v∈(compress vs).1,e (read v)=0) ↔ ∀v∈vs,e (read v)=0 := by
  have hh (ws : List (Vector K N)) :
      (∀v∈ws,e (read v)=0) ↔ rowSpan (K:=K) (ws.map read)≤LinearMap.ker e := by
    rw [rowSpan,Submodule.span_le]
    simp only [Set.subset_def,Set.mem_setOf_eq,List.mem_map,forall_exists_index,and_imp,
      forall_apply_eq_imp_iff₂]
    rfl
  rw [hh,compress_span,←hh]

/-- Formal coefficient compression preserves degree because every retained row was present. -/
theorem compress_sublist_values (vs : List (Vector K N)) (v : Vector K N)
    (hv : v∈(compress vs).1) : v∈vs := by
  simpa using selectedRows_mem [] vs v hv

/-- Actual dense polynomial evaluation, linear in formal coefficients. -/
def denseEval {n d : Nat} (x : Fin n→K) : (Fin (boundedExponents n d).length→K)→ₗ[K]K :=
  ∑i, (∏j:Fin n,x j^((boundedExponents n d)[i.val]) j) • LinearMap.proj i

theorem formal_polynomial_compression {n d : Nat} (vs : List (DenseInput n d K)) :
    (compress vs).1.length≤(d+1)^n ∧
    (compress vs).2≤vs.length*testBudget ((d+1)^n) ∧
    ∀x:Fin n→K,
      (∀v∈(compress vs).1,denseEval x (read v)=0) ↔ ∀v∈vs,denseEval x (read v)=0 := by
  refine ⟨?_,?_,fun x=>compress_linear_zeros vs (denseEval x)⟩
  · simpa only [boundedExponents_length] using compress_length vs
  · simpa only [boundedExponents_length] using compress_cost vs

end Mathproof.Problem18PolynomialCompression20261001
end

-- Module 722/1686: Mathproof.Meta.Problem18EliminationCoordinates20260929
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Problem18EliminationCoordinates20260929
open Problem18Elimination20260929 Problem18ArrayElimination20260929
variable {K : Type*} [Field K] [DecidableEq K] {n m : ℕ}

def synthesis (v : Fin m → Fin n → K) : (Fin m → K) →ₗ[K] (Fin n → K) :=
  ∑ j, (LinearMap.proj j).smulRight (v j)
@[simp] theorem synthesis_apply (v : Fin m → Fin n → K) (c : Fin m → K) :
    synthesis v c = ∑ j, c j • v j := by simp [synthesis]

def augmented (v : Fin m → Fin n → K) (j : Fin m) : Vector K (n + m) :=
  Vector.ofFn (Fin.addCases (v j) (Pi.single j 1))
def query (x : Fin n → K) : Vector K (n + m) := Vector.ofFn (Fin.addCases x 0)
def rows (v : Fin m → Fin n → K) : List (Vector K (n + m)) :=
  (List.finRange m).map (augmented v)

@[simp] theorem augmented_prefix (v : Fin m → Fin n → K) (j : Fin m) :
    observe (Fin.castAdd m) (read (augmented v j)) = v j := by
  ext i
  simp [augmented]
@[simp] theorem augmented_suffix (v : Fin m → Fin n → K) (j : Fin m) :
    observe (Fin.natAdd n) (read (augmented v j)) = Pi.single j 1 := by
  ext i
  simp [augmented]
@[simp] theorem query_prefix (x : Fin n → K) :
    observe (Fin.castAdd m) (read (query (m := m) x)) = x := by
  ext i
  simp [query]
@[simp] theorem query_suffix (x : Fin n → K) :
    observe (Fin.natAdd n) (read (query (m := m) x)) = 0 := by
  ext i
  simp [query]

lemma observed_rowSpan (v : Fin m → Fin n → K) :
    (rowSpan (K := K) ((rows v).map read)).map (observe (Fin.castAdd m)) =
      Submodule.span K (Set.range v) := by
  rw [rowSpan, Submodule.map_span]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_setOf_eq, List.mem_map, rows, List.mem_finRange,
    true_and, Set.mem_range]
  constructor
  · rintro ⟨z, ⟨w, ⟨j, rfl⟩, rfl⟩, rfl⟩
    exact ⟨j, (augmented_prefix v j).symm⟩
  · rintro ⟨j, rfl⟩
    exact ⟨read (augmented v j), ⟨augmented v j, ⟨j, rfl⟩, rfl⟩, augmented_prefix v j⟩

/-- Coordinates obtained by eager elimination on the augmented row graph. -/
def coordinates (v : Fin m → Fin n → K) (x : Fin n → K) : Vector K m :=
  let r := reduceArray (List.finRange n) (Fin.castAdd m) (rows v) (query x)
  Vector.ofFn (fun j => -read r.1 (j.natAdd n))

/-- Every representable vector receives an actual representation, including
when the supplied family is dependent. No field enumeration is performed. -/
theorem coordinates_solution (v : Fin m → Fin n → K) (x : Fin n → K)
    (hx : x ∈ Submodule.span K (Set.range v)) :
    ∑ j, read (coordinates v x) j • v j = x := by
  let p : (Fin (n + m) → K) →ₗ[K] (Fin n → K) := observe (Fin.castAdd m)
  let s : (Fin (n + m) → K) →ₗ[K] (Fin m → K) := observe (Fin.natAdd n)
  let R := reduce (List.finRange n) p ((rows v).map read)
  let z := R (read (query (m := m) x))
  have hz : p z = 0 := by
    apply (reduce_eq_zero_iff (List.finRange n) (by simp) p
      ((rows v).map read) (read (query x))).mpr
    simpa only [p, query_prefix, observed_rowSpan] using hx
  let g : (Fin (n + m) → K) →ₗ[K] (Fin n → K) := p - (synthesis v).comp s
  have hg : rowSpan (K := K) ((rows v).map read) ≤ LinearMap.ker g := by
    apply Submodule.span_le.mpr
    intro w hw
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hw
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
    change p (read (augmented v j)) - synthesis v (s (read (augmented v j))) = 0
    simp [p, s, synthesis_apply, Pi.single_apply]
  have hd := (reduce_spec (List.finRange n) (by simp) p ((rows v).map read)).1
    (read (query (m := m) x))
  have heq := hg hd
  change p (read (query (m := m) x) - z) -
    synthesis v (s (read (query (m := m) x) - z)) = 0 at heq
  have hpq : p (read (query (m := m) x)) = x := query_prefix x
  have hsq : s (read (query (m := m) x)) = 0 := query_suffix x
  rw [map_sub, hpq, hz, sub_zero, map_sub, hsq, zero_sub] at heq
  have hc : read (coordinates v x) = -(s z) := by
    ext j
    simp only [coordinates, read_ofFn, reduceArray_read, Pi.neg_apply, s, observe_apply]
    rfl
  rw [hc, ← synthesis_apply]
  exact (sub_eq_zero.mp heq).symm

/-- On an actual basis these are exactly its abstract coordinates. -/
theorem coordinates_eq_basis_repr (b : Module.Basis (Fin m) K (Fin n → K)) (x : Fin n → K) :
    read (coordinates (fun j => b j) x) = fun j => b.repr x j := by
  have hx : x ∈ Submodule.span K (Set.range (fun j => b j)) := by
    rw [b.span_eq]
    trivial
  have h := coordinates_solution (fun j => b j) x hx
  funext j
  have hj := congrArg (fun y => b.repr y j) h
  simpa only [b.repr_sum_self] using hj

end Problem18EliminationCoordinates20260929
end

-- Module 730/1686: Mathproof.Meta.Problem18IMPFieldPowerLoop20261001
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Mathproof.Problem18IMPFieldPowerLoop20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18IMPFieldLayout20261001 Problem18IMPFieldAddition20261001
open Problem18IMPFieldMultiplication20261001 Problem18IMPFieldMultiplicationLoop20261001
open Problem18IMPFieldPower20261001 Problem18IMPModularArithmetic20261001
open Problem18AllFormatRoot20260930

variable {K : Type} [Field K] {F : FieldPresentation K}
variable {r : FieldNames} {B : Nat} {σ : Env}

theorem BufferInput.setExponent (h : BufferInput F r B σ) (n : Nat) (hn : n<B) :
    BufferInput F r B (σ.setVar r.exponent n) := by
  have hh:=h.outer_names
  simp only [scalarNames,List.nodup_cons,List.mem_cons,not_or] at hh
  have he:r.e≠r.exponent:=by tauto
  have hp:r.p≠r.exponent:=by tauto
  have hm:r.modBase≠r.exponent:=by tauto
  refine {
    degree:=?_,prime:=?_,separate:=h.separate,outer_names:=h.outer_names,
    inner_names:=h.inner_names,private_names:=h.private_names,arithmetic_word:=h.arithmetic_word,
    memory_word:=h.memory_word,scratch_word:=h.scratch_word,scratch_fit:=h.scratch_fit,
    modulus_fit:=?_,modulus_value:=?_,buffer_canonical:=h.buffer_canonical,exponent_word:=?_ }
  · simpa [he] using h.degree
  · simpa [hp] using h.prime
  · simpa [hm] using h.modulus_fit
  · intro i; simpa [sourceCoeff,hm] using h.modulus_value i
  · simpa using hn

def optionalState (r : FieldNames) (σ : Env) : Env :=
  if σ.vars r.exponent%2=1 then copyResult r (callResult r σ 3 2 4) 4 3 else σ

def squaredState (r : FieldNames) (σ : Env) : Env :=
  copyResult r (callResult r (optionalState r σ) 2 2 4) 4 2

def powerNext (r : FieldNames) (σ : Env) : Env :=
  (squaredState r σ).setVar r.exponent (σ.vars r.exponent/2)

theorem optional_preserves (h : BufferInput F r B σ) :
    BufferInput F r B (optionalState r σ) := by
  unfold optionalState
  split_ifs
  · exact (h.multiply_preserves (by simp) (by simp) (by simp)).copy_preserves
      (by simp) (by simp) (by decide)
  · exact h

theorem optional_vars (h : BufferInput F r B σ) (x : String) (hx : x∈scalarNames r) :
    (optionalState r σ).vars x=σ.vars x := by
  unfold optionalState
  split_ifs
  · rw [copyResult_vars r _ _ _ x (h.private_names x hx),
      callResult_vars r _ _ _ _ x (h.private_names x hx)]
  · rfl

theorem optional_memory (h : BufferInput F r B σ) :
    (optionalState r σ).arrs r.mem=σ.arrs r.mem := by
  unfold optionalState
  split_ifs
  · rw [(h.multiply_preserves (by simp) (by simp) (by simp)).copy_memory,
      h.multiply_memory (by simp) (by simp) (by simp)]
  · rfl

theorem optional_values (h : BufferInput F r B σ) :
    bufferValue F r (optionalState r σ) 2=bufferValue F r σ 2 ∧
    bufferValue F r (optionalState r σ) 3=
      if σ.vars r.exponent%2=1 then bufferValue F r σ 3*bufferValue F r σ 2
      else bufferValue F r σ 3 := by
  by_cases he:σ.vars r.exponent%2=1
  · simp only [optionalState,he,ite_true]
    have hm:=h.multiply_preserves (a:=3) (b:=2) (out:=4) (by simp) (by simp) (by simp)
    constructor
    · unfold bufferValue
      rw [hm.copy_other (src:=4) (out:=3) (by simp) (by decide),
        h.multiply_other (by simp) (by simp) (by simp) (by simp) (by decide)]
    · exact (hm.copy_value (by simp) (by simp) (by decide)).1.trans
        (h.multiply_value (by simp) (by simp) (by simp)).1
  · simp [optionalState,he]

theorem optional_run (h : BufferInput F r B σ) :
    Run B (.ite (.eq (modExpr (.var r.exponent) (.lit 2)) (.lit 1))
      (.seq (multiplyInto r 3 2 4) (copyInto r 4 3)) .skip)
      σ (optionalState r σ) (13000*(F.e+1)^2) := by
  have h2:2<B:=by have hf:=h.scratch_fit; have hw:=h.scratch_word; have he:=F.degree_pos; omega
  have ht:=evalB_condEq (modExpr_evalB (evalB_var h.exponent_word) (evalB_lit h2))
    (evalB_lit (by omega : 1<B))
  by_cases he:σ.vars r.exponent%2=1
  · have htrue: (Cond.eq (modExpr (.var r.exponent) (.lit 2)) (.lit 1)).evalB B σ=some true:=by
      simpa [he] using ht
    have hm:=h.multiply_run (a:=3) (b:=2) (out:=4) (by simp) (by simp) (by simp)
    have hc:=(h.multiply_preserves (a:=3) (b:=2) (out:=4) (by simp) (by simp) (by simp)).copy_run
      (src:=4) (out:=3) (by simp) (by simp) (by decide)
    have hr:=Run.ite_true (d:=.skip) htrue (hm.seq hc)
    simp only [optionalState,he,ite_true]
    apply hr.mono
    simp [modExpr,Cond.size,Expr.size]
    have hsq:0<(F.e+1)^2:=by positivity
    nlinarith
  · have hfalse: (Cond.eq (modExpr (.var r.exponent) (.lit 2)) (.lit 1)).evalB B σ=some false:=by
      simpa [he] using ht
    have hr:=Run.ite_false (c:=.seq (multiplyInto r 3 2 4) (copyInto r 4 3)) hfalse Run.skip
    simp only [optionalState,he,ite_false]
    apply hr.mono
    simp [modExpr,Cond.size,Expr.size]
    have hsq:0<(F.e+1)^2:=by positivity
    nlinarith

theorem squared_preserves (h : BufferInput F r B σ) :
    BufferInput F r B (squaredState r σ) :=
  ((optional_preserves h).multiply_preserves (by simp) (by simp) (by simp)).copy_preserves
    (by simp) (by simp) (by decide)

theorem squared_vars (h : BufferInput F r B σ) (x : String) (hx : x∈scalarNames r) :
    (squaredState r σ).vars x=σ.vars x := by
  unfold squaredState
  rw [copyResult_vars r _ _ _ x (h.private_names x hx),
    callResult_vars r _ _ _ _ x (h.private_names x hx)]
  exact optional_vars h x hx

theorem squared_memory (h : BufferInput F r B σ) :
    (squaredState r σ).arrs r.mem=σ.arrs r.mem := by
  unfold squaredState
  rw [((optional_preserves h).multiply_preserves (by simp) (by simp) (by simp)).copy_memory,
    (optional_preserves h).multiply_memory (by simp) (by simp) (by simp)]
  exact optional_memory h

theorem squared_values (h : BufferInput F r B σ) :
    bufferValue F r (squaredState r σ) 2=bufferValue F r σ 2*bufferValue F r σ 2 ∧
    bufferValue F r (squaredState r σ) 3=
      if σ.vars r.exponent%2=1 then bufferValue F r σ 3*bufferValue F r σ 2
      else bufferValue F r σ 3 := by
  have ho:=optional_preserves h
  have hm:=ho.multiply_preserves (a:=2) (b:=2) (out:=4) (by simp) (by simp) (by simp)
  constructor
  · have hh:bufferValue F r (squaredState r σ) 2=
        bufferValue F r (optionalState r σ) 2*bufferValue F r (optionalState r σ) 2 :=
      (hm.copy_value (by simp) (by simp) (by decide)).1.trans
        (ho.multiply_value (by simp) (by simp) (by simp)).1
    simpa only [(optional_values h).1] using hh
  · have hh:bufferCoeffs F r (squaredState r σ) 3=bufferCoeffs F r (optionalState r σ) 3 := by
      unfold squaredState
      rw [hm.copy_other (src:=4) (out:=2) (by simp) (by decide),
        ho.multiply_other (by simp) (by simp) (by simp) (by simp) (by decide)]
    unfold bufferValue
    rw [hh]
    exact (optional_values h).2

theorem powerNext_preserves (h : BufferInput F r B σ) :
    BufferInput F r B (powerNext r σ) :=
  BufferInput.setExponent (squared_preserves h) _ ((Nat.div_le_self _ _).trans_lt h.exponent_word)

theorem powerNext_exponent (r : FieldNames) (σ : Env) :
    (powerNext r σ).vars r.exponent=σ.vars r.exponent/2 := by simp [powerNext]

theorem powerNext_memory (h : BufferInput F r B σ) :
    (powerNext r σ).arrs r.mem=σ.arrs r.mem := squared_memory h

theorem powerNext_vars (h : BufferInput F r B σ) (x : String)
    (hx : x∈scalarNames r) (he : x≠r.exponent) :
    (powerNext r σ).vars x=σ.vars x := by
  simpa [powerNext,he] using squared_vars h x hx

theorem powerBody_invariant (h : BufferInput F r B σ) :
    bufferValue F r (powerNext r σ) 3 *
        bufferValue F r (powerNext r σ) 2 ^ (powerNext r σ).vars r.exponent =
      bufferValue F r σ 3 * bufferValue F r σ 2 ^ σ.vars r.exponent := by
  have hv:=squared_values h
  change bufferValue F r (squaredState r σ) 3 *
      bufferValue F r (squaredState r σ) 2 ^ (powerNext r σ).vars r.exponent = _
  rw [powerNext_exponent,hv.1,hv.2]
  exact binary_step_invariant _ _ _

/-- One actual binary-power iteration invokes only the concrete array macros. -/
theorem powerBody_run (h : BufferInput F r B σ) :
    Run B (powerBody r) σ (powerNext r σ) (30000*(F.e+1)^2) := by
  have ho:=optional_preserves h
  have hm:=ho.multiply_preserves (a:=2) (b:=2) (out:=4) (by simp) (by simp) (by simp)
  have hfirst:=optional_run h
  have hsecond:=ho.multiply_run (a:=2) (b:=2) (out:=4) (by simp) (by simp) (by simp)
  have hthird:=hm.copy_run (src:=4) (out:=2) (by simp) (by simp) (by decide)
  have heq:(squaredState r σ).vars r.exponent=σ.vars r.exponent:=
    squared_vars h r.exponent (by simp [scalarNames])
  have h2:2<B:=by have hf:=h.scratch_fit; have hw:=h.scratch_word; have he:=F.degree_pos; omega
  have hdiv:(Expr.div (.var r.exponent) (.lit 2)).evalB B (squaredState r σ)=
      some (σ.vars r.exponent/2) := by
    have hh:=evalB_bin (op:=Bop.div)
      (evalB_var (σ:=squaredState r σ) (x:=r.exponent) (by rw [heq]; exact h.exponent_word))
      (evalB_lit h2) (by
        change (squaredState r σ).vars r.exponent/2<B
        rw [heq]
        exact (Nat.div_le_self _ _).trans_lt h.exponent_word)
    simpa only [heq,Bop.apply] using hh
  have hr:=hfirst.seq (hsecond.seq (hthird.seq (Run.assign (x:=r.exponent) hdiv)))
  apply hr.mono
  simp only [Expr.size]
  nlinarith

/-- The materialized binary loop terminates in logarithmically many concrete iterations. -/
theorem powerLoop_run (h : BufferInput F r B σ) :
    ∃τ,Run B (.while (.lt (.lit 0) (.var r.exponent)) (powerBody r)) σ τ
        ((30000*(F.e+1)^2+4)*(σ.vars r.exponent).size+4) ∧
      BufferInput F r B τ ∧ τ.vars r.exponent=0 ∧
      bufferValue F r τ 3=bufferValue F r σ 3*bufferValue F r σ 2^σ.vars r.exponent ∧
      τ.arrs r.mem=σ.arrs r.mem ∧
      (∀x∈scalarNames r,x≠r.exponent → τ.vars x=σ.vars x) := by
  let I : Env→Prop:=fun τ=>BufferInput F r B τ ∧ τ.vars r.exponent≤σ.vars r.exponent ∧
    bufferValue F r τ 3*bufferValue F r τ 2^τ.vars r.exponent=
      bufferValue F r σ 3*bufferValue F r σ 2^σ.vars r.exponent ∧
    τ.arrs r.mem=σ.arrs r.mem ∧
    (∀x∈scalarNames r,x≠r.exponent → τ.vars x=σ.vars x)
  have h0:0<B:=by have he:=F.degree_pos; have hf:=h.scratch_fit; have hw:=h.scratch_word; omega
  have hdef:∀τ,I τ → ∃v,(Cond.lt (.lit 0) (.var r.exponent)).evalB B τ=some v := by
    intro τ hτ
    exact ⟨_,evalB_condLt (evalB_lit h0) (evalB_var hτ.1.exponent_word)⟩
  have hstep:∀τ,I τ → (Cond.lt (.lit 0) (.var r.exponent)).evalB B τ=some true →
      ∃τ',Run B (powerBody r) τ τ' (30000*(F.e+1)^2) ∧ I τ' ∧
        (τ'.vars r.exponent).size<(τ.vars r.exponent).size := by
    intro τ hτ ht
    have he:0<τ.vars r.exponent:=by
      have hv:=evalB_condLt (evalB_lit h0) (evalB_var hτ.1.exponent_word)
      rw [ht] at hv
      simpa using hv.symm
    refine ⟨powerNext r τ,powerBody_run hτ.1,?_,?_⟩
    · refine ⟨powerNext_preserves hτ.1,?_,(powerBody_invariant hτ.1).trans hτ.2.2.1,
        (powerNext_memory hτ.1).trans hτ.2.2.2.1,?_⟩
      · rw [powerNext_exponent]
        exact (Nat.div_le_self _ _).trans hτ.2.1
      · intro x hx hxe
        exact (powerNext_vars hτ.1 x hx hxe).trans (hτ.2.2.2.2 x hx hxe)
    · rw [powerNext_exponent]
      exact Problem18IMPModularPower20261001.size_half_lt he
  obtain ⟨τ,hr,hI,hfalse⟩:=Run.while_count I (fun τ=>(τ.vars r.exponent).size)
    (30000*(F.e+1)^2) hdef hstep (σ:=σ) ⟨h,le_rfl,rfl,rfl,by intros; rfl⟩
  have he:τ.vars r.exponent=0:=by
    have hv:=evalB_condLt (evalB_lit h0) (evalB_var hI.1.exponent_word)
    rw [hfalse] at hv
    have hh:¬0<τ.vars r.exponent:=by simpa using hv.symm
    omega
  refine ⟨τ,?_,hI.1,he,?_,hI.2.2.2.1,hI.2.2.2.2⟩
  · apply hr.mono
    apply le_of_eq
    simp only [Cond.size,Expr.size]
    ring
  · simpa only [he,pow_zero,mul_one] using hI.2.2.1

end Mathproof.Problem18IMPFieldPowerLoop20261001
end

-- Module 731/1686: Mathproof.Meta.Problem18IMPFieldPowerInitialization20261001
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
namespace Mathproof.Problem18IMPFieldPowerInitialization20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18IMPFieldLayout20261001 Problem18IMPFieldAddition20261001
open Problem18IMPFieldMultiplication20261001 Problem18IMPFieldMultiplicationLoop20261001
open Problem18IMPFieldPower20261001 Problem18IMPFieldPowerLoop20261001
open Problem18IMPModularArithmetic20261001 Problem18AllFormatRoot20260930

def storedBuffer (r : FieldNames) (σ : Env) (n : Nat) (f : Nat→Nat) : Env :=
  pointState (σ.setVar r.k (n*σ.vars r.e)) (workNames r) f (σ.vars r.e)

theorem storedBuffer_vars (r : FieldNames) (σ : Env) (n : Nat) (f : Nat→Nat)
    (x : String) (hk : x≠r.k) (hj : x≠r.j) :
    (storedBuffer r σ n f).vars x=σ.vars x := by simp [storedBuffer,pointState,workNames,hk,hj]

theorem storedBuffer_lengths (r : FieldNames) (σ : Env) (n : Nat) (f : Nat→Nat) (arr : String) :
    ((storedBuffer r σ n f).arrs arr).length=(σ.arrs arr).length :=
  pointState_array_length _ _ _ _ _

theorem storedBuffer_memory (r : FieldNames) (σ : Env) (n : Nat) (f : Nat→Nat)
    (hsep : r.mem≠r.scratch) : (storedBuffer r σ n f).arrs r.mem=σ.arrs r.mem := by
  simp [storedBuffer,pointState,workNames,hsep]

theorem storedBuffer_output (r : FieldNames) (σ : Env) (n : Nat) (f : Nat→Nat)
    (hfit : n*σ.vars r.e+σ.vars r.e ≤ (σ.arrs r.scratch).length) {j : Nat}
    (hj : j<σ.vars r.e) :
    ((storedBuffer r σ n f).arrs r.scratch).getD (n*σ.vars r.e+j) 0=f j := by
  simpa [storedBuffer,pointState,workNames] using
    writeValues_inside (σ.arrs r.scratch) (n*σ.vars r.e) (σ.vars r.e) j f hfit hj

theorem storedBuffer_read (r : FieldNames) (σ : Env) (n : Nat) (f : Nat→Nat)
    (arr : String) (j : Nat) (hj : j<(σ.arrs arr).length)
    (hsep : arr≠r.scratch ∨ j<n*σ.vars r.e ∨ n*σ.vars r.e+σ.vars r.e ≤ j) :
    ((storedBuffer r σ n f).arrs arr).getD j 0=(σ.arrs arr).getD j 0 := by
  apply pointState_read_preserved (workNames r) (σ.setVar r.k (n*σ.vars r.e)) f _ j arr hj
  simpa [workNames] using hsep

theorem bufferStore_run (r : FieldNames) {B : Nat} (σ : Env) (n : Nat) (rhs : Expr) (f : Nat→Nat)
    (he : r.e≠r.k) (hej : r.e≠r.j) (hkj : r.k≠r.j)
    (hew : σ.vars r.e<B) (hn : n<B) (hprod : n*σ.vars r.e<B)
    (hsw : (σ.arrs r.scratch).length<B)
    (hfit : n*σ.vars r.e+σ.vars r.e ≤ (σ.arrs r.scratch).length)
    (hval : ∀j<σ.vars r.e,rhs.evalB B
      (pointState (σ.setVar r.k (n*σ.vars r.e)) (workNames r) f j)=some (f j)) :
    Run B (bufferStore r n rhs) σ (storedBuffer r σ n f)
      ((rhs.size+20)*(σ.vars r.e+1)) := by
  have ha:=Run.assign (x:=r.k) (σ:=σ)
    (evalB_bin (op:=Bop.mul) (evalB_lit hn) (evalB_var hew) hprod)
  have heq:(σ.setVar r.k (n*σ.vars r.e)).vars (workNames r).e=σ.vars r.e:=by
    simp [workNames,he]
  have hr:=storeLoop_run (workNames r) rhs (B:=B) (σ.setVar r.k (n*σ.vars r.e)) f
    hkj hej (by simpa only [heq] using hew) hsw
    (by simpa [workNames,he] using hfit)
    (by simpa only [heq] using hval)
  rw [heq] at hr
  apply (ha.seq hr).mono
  simp only [Expr.size]
  nlinarith

/-- Initial arguments are actual root-presentation coefficient slices and bounded addresses. -/
structure PowerInput {K : Type} [Field K] (F : FieldPresentation K)
    (r : FieldNames) (B : Nat) (σ : Env) : Prop where
  degree : σ.vars r.e=F.e
  prime : σ.vars r.p=F.p
  separate : r.mem≠r.scratch
  outer_names : (scalarNames r).Nodup
  inner_names : (scalarNames (innerNames r)).Nodup
  private_names : PrivateNames r
  arithmetic_word : (F.p+1)^2<B
  memory_word : (σ.arrs r.mem).length<B
  scratch_word : (σ.arrs r.scratch).length<B
  scratch_fit : 5*F.e ≤ (σ.arrs r.scratch).length
  modulus_fit : σ.vars r.modBase+F.e ≤ (σ.arrs r.mem).length
  modulus_value : ∀i:Fin F.e,sourceCoeff σ r.mem r.modBase i.val=(F.modulus i).val
  first_fit : σ.vars r.aBase+F.e ≤ (σ.arrs r.mem).length
  first_canonical : ∀i:Fin F.e,sourceCoeff σ r.mem r.aBase i.val<F.p
  output_fit : σ.vars r.outBase+F.e ≤ (σ.arrs r.mem).length

variable {K : Type} [Field K] {F : FieldPresentation K}
variable {r : FieldNames} {B : Nat} {σ : Env}

theorem PowerInput.buffer_preserves (h : PowerInput F r B σ) (n : Nat) (f : Nat→Nat) :
    PowerInput F r B (storedBuffer r σ n f) := by
  have hh:=h.outer_names
  simp only [scalarNames,List.nodup_cons,List.mem_cons,not_or] at hh
  have hv (x : String) (hx : x∈[r.p,r.e,r.modBase,r.aBase,r.outBase]):
      (storedBuffer r σ n f).vars x=σ.vars x := by
    apply storedBuffer_vars
    all_goals simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hx
    all_goals rcases hx with rfl|rfl|rfl|rfl|rfl <;> tauto
  have hm:=storedBuffer_memory r σ n f h.separate
  refine {
    degree:=(hv r.e (by simp)).trans h.degree,
    prime:=(hv r.p (by simp)).trans h.prime,separate:=h.separate,
    outer_names:=h.outer_names,inner_names:=h.inner_names,private_names:=h.private_names,
    arithmetic_word:=h.arithmetic_word,memory_word:=?_,scratch_word:=?_,scratch_fit:=?_,
    modulus_fit:=?_,modulus_value:=?_,first_fit:=?_,first_canonical:=?_,output_fit:=?_ }
  · rw [storedBuffer_lengths]; exact h.memory_word
  · rw [storedBuffer_lengths]; exact h.scratch_word
  · rw [storedBuffer_lengths]; exact h.scratch_fit
  · rw [hv r.modBase (by simp),hm]; exact h.modulus_fit
  · intro i; unfold sourceCoeff; rw [hv r.modBase (by simp),hm]; exact h.modulus_value i
  · rw [hv r.aBase (by simp),hm]; exact h.first_fit
  · intro i; unfold sourceCoeff; rw [hv r.aBase (by simp),hm]; exact h.first_canonical i
  · rw [hv r.outBase (by simp),hm]; exact h.output_fit

theorem PowerInput.setExponent (h : PowerInput F r B σ) (n : Nat) :
    PowerInput F r B (σ.setVar r.exponent n) := by
  have hh:=h.outer_names
  simp only [scalarNames,List.nodup_cons,List.mem_cons,not_or] at hh
  have he:r.e≠r.exponent:=by tauto
  have hp:r.p≠r.exponent:=by tauto
  have hm:r.modBase≠r.exponent:=by tauto
  have ha:r.aBase≠r.exponent:=by tauto
  have ho:r.outBase≠r.exponent:=by tauto
  refine {
    degree:=?_,prime:=?_,separate:=h.separate,outer_names:=h.outer_names,
    inner_names:=h.inner_names,private_names:=h.private_names,arithmetic_word:=h.arithmetic_word,
    memory_word:=h.memory_word,scratch_word:=h.scratch_word,scratch_fit:=h.scratch_fit,
    modulus_fit:=?_,modulus_value:=?_,first_fit:=?_,first_canonical:=?_,output_fit:=?_ }
  · simpa [he] using h.degree
  · simpa [hp] using h.prime
  · simpa [hm] using h.modulus_fit
  · intro i; simpa [sourceCoeff,hm] using h.modulus_value i
  · simpa [ha] using h.first_fit
  · intro i; simpa [sourceCoeff,ha] using h.first_canonical i
  · simpa [ho] using h.output_fit

theorem PowerInput.inputBuffer_run (h : PowerInput F r B σ) :
    Run B (bufferStore r 2 (.get r.mem (address r.aBase r.j))) σ
      (storedBuffer r σ 2 (sourceCoeff σ r.mem r.aBase)) (100*(F.e+1)) := by
  have hh:=h.outer_names
  simp only [scalarNames,List.nodup_cons,List.mem_cons,not_or] at hh
  have hek:r.e≠r.k:=by tauto
  have hej:r.e≠r.j:=by tauto
  have hkj:r.k≠r.j:=by tauto
  have hak:r.aBase≠r.k:=by tauto
  have haj:r.aBase≠r.j:=by tauto
  have hf:=h.scratch_fit
  have hw:=h.scratch_word
  have he:=F.degree_pos
  have hp:F.p<B:=by have hh:=h.arithmetic_word; nlinarith
  have hr:=bufferStore_run r (B:=B) σ 2 (.get r.mem (address r.aBase r.j))
    (sourceCoeff σ r.mem r.aBase) hek hej hkj
    (by rw [h.degree]; omega) (by omega) (by rw [h.degree]; omega) h.scratch_word
    (by rw [h.degree]; omega) (by
      intro j hj
      let ξ:=σ.setVar r.k (2*σ.vars r.e)
      let f:=sourceCoeff σ r.mem r.aBase
      let τ:=pointState ξ (workNames r) f j
      have hav:τ.vars r.aBase=σ.vars r.aBase:=by simp [τ,ξ,pointState,workNames,hak,haj]
      have hjv:τ.vars r.j=j:=by simp [τ,pointState,workNames]
      have hidx:σ.vars r.aBase+j<(σ.arrs r.mem).length:=by
        have hfit:=h.first_fit; rw [h.degree] at hj; omega
      have hidxB:σ.vars r.aBase+j<B:=hidx.trans h.memory_word
      have hi:(address r.aBase r.j).evalB B τ=some (σ.vars r.aBase+j):=by
        have hleft:(Expr.var r.aBase).evalB B τ=some (σ.vars r.aBase):=by
          simpa only [hav] using evalB_var (σ:=τ) (x:=r.aBase) (by rw [hav]; omega)
        have hright:(Expr.var r.j).evalB B τ=some j:=by
          simpa only [hjv] using evalB_var (σ:=τ) (x:=r.j) (by rw [hjv]; omega)
        exact evalB_bin (op:=Bop.add) hleft hright hidxB
      have hv:(σ.arrs r.mem).getD (σ.vars r.aBase+j) 0<B:=
        (h.first_canonical ⟨j,by simpa only [h.degree] using hj⟩).trans hp
      have ht:=pointState_get_evalB (workNames r) ξ f r.mem (address r.aBase r.j) hi hidx
        (Or.inl h.separate) hv
      simpa only [sourceCoeff, ξ, f, arrs_setVar] using ht)
  apply hr.mono
  simp only [address,Expr.size,h.degree]
  omega

def fillExpr (r : FieldNames) (identity : Bool) : Expr :=
  if identity then .sub (.lit 1) (.var r.j) else .lit 0

def fillValue (identity : Bool) (j : Nat) : Nat := if identity then 1-j else 0

theorem PowerInput.fillBuffer_run (h : PowerInput F r B σ) {n : Nat}
    (hn : n∈[3,4]) (identity : Bool) :
    Run B (bufferStore r n (fillExpr r identity)) σ
      (storedBuffer r σ n (fillValue identity)) (100*(F.e+1)) := by
  have hh:=h.outer_names
  simp only [scalarNames,List.nodup_cons,List.mem_cons,not_or] at hh
  have hek:r.e≠r.k:=by tauto
  have hej:r.e≠r.j:=by tauto
  have hkj:r.k≠r.j:=by tauto
  have hnb:3≤n ∧ n≤4:=by simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hn; omega
  have hf:=h.scratch_fit
  have hw:=h.scratch_word
  have he:=F.degree_pos
  have h1:1<B:=by omega
  have hr:=bufferStore_run r (B:=B) σ n (fillExpr r identity) (fillValue identity) hek hej hkj
    (by rw [h.degree]; omega) (by omega) (by rw [h.degree]; nlinarith) h.scratch_word
    (by rw [h.degree]; nlinarith) (by
      intro j hj
      let τ:=pointState (σ.setVar r.k (n*σ.vars r.e)) (workNames r) (fillValue identity) j
      have hjv:τ.vars r.j=j:=by simp [τ,pointState,workNames]
      have hjB:j<B:=by rw [h.degree] at hj; omega
      cases identity
      · exact evalB_lit (by omega)
      · have hright:(Expr.var r.j).evalB B τ=some j:=by
          simpa only [hjv] using evalB_var (σ:=τ) (x:=r.j) (by rw [hjv]; exact hjB)
        exact evalB_bin (op:=Bop.sub) (evalB_lit h1) hright (by change 1-j<B; omega))
  apply hr.mono
  cases identity <;> simp [fillExpr,Expr.size,h.degree] <;> omega

theorem PowerInput.stored_same (h : PowerInput F r B σ) {n : Nat}
    (hn : n∈[2,3,4]) (f : Nat→Nat) :
    bufferCoeffs F r (storedBuffer r σ n f) n=fun i=>f i.val := by
  have hnb:2≤n ∧ n≤4:=by simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hn; omega
  funext i
  have hh:=storedBuffer_output r σ n f
    (by rw [h.degree]; have hf:=h.scratch_fit; nlinarith)
    (j:=i.val) (by simpa only [h.degree] using i.isLt)
  simpa only [bufferCoeffs,h.degree] using hh

theorem PowerInput.stored_other (h : PowerInput F r B σ) {n k : Nat}
    (hn : n∈[2,3,4]) (hk : k≠n) (f : Nat→Nat) :
    bufferCoeffs F r (storedBuffer r σ k f) n=bufferCoeffs F r σ n := by
  have hnb:2≤n ∧ n≤4:=by simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hn; omega
  funext i
  apply storedBuffer_read r σ k f r.scratch (n*F.e+i.val)
  · have hf:=h.scratch_fit; have hi:=i.isLt; nlinarith
  · right
    rw [h.degree]
    have hi:=i.isLt
    rcases lt_or_gt_of_ne hk with hl|hl
    · right; nlinarith
    · left; nlinarith

def expState (r : FieldNames) (σ : Env) (n : Nat) : Env := σ.setVar r.exponent n

def baseState (r : FieldNames) (σ : Env) (n : Nat) : Env :=
  storedBuffer r (expState r σ n) 2 (sourceCoeff (expState r σ n) r.mem r.aBase)

def oneState (r : FieldNames) (σ : Env) (n : Nat) : Env :=
  storedBuffer r (baseState r σ n) 3 (fillValue true)

def initialState (r : FieldNames) (σ : Env) (n : Nat) : Env :=
  storedBuffer r (oneState r σ n) 4 (fillValue false)

theorem PowerInput.expState (h : PowerInput F r B σ) (n : Nat) :
    PowerInput F r B (expState r σ n) := h.setExponent n

theorem PowerInput.baseState (h : PowerInput F r B σ) (n : Nat) :
    PowerInput F r B (baseState r σ n) := (h.expState n).buffer_preserves _ _

theorem PowerInput.oneState (h : PowerInput F r B σ) (n : Nat) :
    PowerInput F r B (oneState r σ n) := (h.baseState n).buffer_preserves _ _

theorem PowerInput.initialState (h : PowerInput F r B σ) (n : Nat) :
    PowerInput F r B (initialState r σ n) := (h.oneState n).buffer_preserves _ _

theorem initialState_vars (r : FieldNames) (σ : Env) (n : Nat) (x : String)
    (hk : x≠r.k) (hj : x≠r.j) (he : x≠r.exponent) :
    (initialState r σ n).vars x=σ.vars x := by
  simp only [initialState,oneState,baseState,storedBuffer_vars r _ _ _ x hk hj]
  simp [expState,he]

theorem initialState_exponent (h : PowerInput F r B σ) (n : Nat) :
    (initialState r σ n).vars r.exponent=n := by
  have hh:=h.outer_names
  simp only [scalarNames,List.nodup_cons,List.mem_cons,not_or] at hh
  have hk:r.exponent≠r.k:=by tauto
  have hj:r.exponent≠r.j:=by tauto
  simp only [initialState,oneState,baseState,storedBuffer_vars r _ _ _ r.exponent hk hj]
  simp [expState]

theorem initialState_memory (h : PowerInput F r B σ) (n : Nat) :
    (initialState r σ n).arrs r.mem=σ.arrs r.mem := by
  simp only [initialState,oneState,baseState,storedBuffer_memory r _ _ _ h.separate]
  rfl

theorem initializePower_run (h : PowerInput F r B σ) (exponent : Expr) (n : Nat)
    (hex : exponent.evalB B σ=some n) :
    Run B (initializePower r exponent) σ (initialState r σ n)
      (300*(F.e+1)+exponent.size+1) := by
  have ha:=Run.assign (x:=r.exponent) hex
  have hb:=(h.expState n).inputBuffer_run
  have hc:=(h.baseState n).fillBuffer_run (n:=3) (by simp) true
  have hd:=(h.oneState n).fillBuffer_run (n:=4) (by simp) false
  exact (ha.seq (hb.seq (hc.seq hd))).mono (by omega)

theorem initialState_coefficients (h : PowerInput F r B σ) (n : Nat) :
    bufferCoeffs F r (initialState r σ n) 2=
      Problem18IMPFieldPresentation20261001.slice F σ r (σ.vars r.aBase) ∧
    bufferCoeffs F r (initialState r σ n) 3=(fun i=>1-i.val) ∧
    bufferCoeffs F r (initialState r σ n) 4=(fun _=>0) := by
  have hh:=h.outer_names
  simp only [scalarNames,List.nodup_cons,List.mem_cons,not_or] at hh
  have hae:r.aBase≠r.exponent:=by tauto
  constructor
  · unfold initialState
    rw [(h.oneState n).stored_other (by simp) (by decide)]
    unfold oneState
    rw [(h.baseState n).stored_other (by simp) (by decide)]
    unfold baseState
    rw [(h.expState n).stored_same (by simp)]
    funext i
    simp [sourceCoeff,expState,hae,Problem18IMPFieldPresentation20261001.slice]
  · constructor
    · unfold initialState
      rw [(h.oneState n).stored_other (by simp) (by decide)]
      unfold oneState
      rw [(h.baseState n).stored_same (by simp)]
      rfl
    · unfold initialState
      rw [(h.oneState n).stored_same (by simp)]
      rfl

theorem initialState_bufferInput (h : PowerInput F r B σ) (n : Nat) (hn : n<B) :
    BufferInput F r B (initialState r σ n) := by
  have hi:=h.initialState n
  refine {
    degree:=hi.degree,prime:=hi.prime,separate:=hi.separate,outer_names:=hi.outer_names,
    inner_names:=hi.inner_names,private_names:=hi.private_names,arithmetic_word:=hi.arithmetic_word,
    memory_word:=hi.memory_word,scratch_word:=hi.scratch_word,scratch_fit:=hi.scratch_fit,
    modulus_fit:=hi.modulus_fit,modulus_value:=hi.modulus_value,
    buffer_canonical:=?_,exponent_word:=?_ }
  · intro k hk j hj
    have hc:=initialState_coefficients h n
    simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl
    · have he:=congrFun hc.1 ⟨j,hj⟩
      exact he.trans_lt (h.first_canonical ⟨j,hj⟩)
    · have he:=congrFun hc.2.1 ⟨j,hj⟩
      change (bufferCoeffs F r (initialState r σ n) 3 ⟨j,hj⟩)<F.p
      rw [he]
      have hp:=F.prime.two_le; omega
    · have he:=congrFun hc.2.2 ⟨j,hj⟩
      exact he.trans_lt F.prime.pos
  · rw [initialState_exponent h]; exact hn

theorem decode_identity (F : FieldPresentation K) :
    Problem18IMPFieldPresentation20261001.decode F (fun i=>1-i.val)=1 := by
  unfold Problem18IMPFieldPresentation20261001.decode
  let z:Fin F.e:=⟨0,F.degree_pos⟩
  rw [Finset.sum_eq_single z]
  · simp [z]
  · intro i hi hiz
    have hv : 0 < i.val:=by
      by_contra hh
      have hi0:i.val=0:=by omega
      exact hiz (Fin.ext hi0)
    simp [show 1-i.val=0 by omega]
  · simp

theorem initialState_values (h : PowerInput F r B σ) (n : Nat) :
    bufferValue F r (initialState r σ n) 2=
      Problem18IMPFieldPresentation20261001.decode F
        (Problem18IMPFieldPresentation20261001.slice F σ r (σ.vars r.aBase)) ∧
      bufferValue F r (initialState r σ n) 3=1 := by
  have hc:=initialState_coefficients h n
  unfold bufferValue
  rw [hc.1,hc.2.1,decode_identity]
  exact ⟨rfl,rfl⟩

def finalState (r : FieldNames) (σ : Env) : Env :=
  pointState σ (finishNames r)
    (fun j=>(σ.arrs r.scratch).getD (3*σ.vars r.e+j) 0) (σ.vars r.e)

theorem finishPower_run (h : BufferInput F r B σ)
    (hout : σ.vars r.outBase+F.e ≤ (σ.arrs r.mem).length) :
    Run B (storeLoop (finishNames r) (.get r.scratch (.add (buffer r 3) (.var r.j)))) σ
      (finalState r σ) (100*(F.e+1)) := by
  have hh:=h.outer_names
  simp only [scalarNames,List.nodup_cons,List.mem_cons,not_or] at hh
  have hej:r.e≠r.j:=by tauto
  have hoj:r.outBase≠r.j:=by tauto
  have hf:=h.scratch_fit
  have hw:=h.scratch_word
  have he:=F.degree_pos
  have hp:F.p<B:=by have hh:=h.arithmetic_word; nlinarith
  let f:Nat→Nat:=fun j=>(σ.arrs r.scratch).getD (3*σ.vars r.e+j) 0
  have hr:=storeLoop_run (finishNames r) (.get r.scratch (.add (buffer r 3) (.var r.j)))
    (B:=B) σ f hoj hej (by change σ.vars r.e<B; rw [h.degree]; omega) h.memory_word
    (by change σ.vars r.outBase+σ.vars r.e ≤ (σ.arrs r.mem).length; rw [h.degree]; exact hout)
    (by
      intro j hj
      change j<σ.vars r.e at hj
      let τ:=pointState σ (finishNames r) f j
      have hev:τ.vars r.e=σ.vars r.e:=by simp [τ,pointState,finishNames,hej]
      have hjv:τ.vars r.j=j:=by simp [τ,pointState,finishNames]
      have h3:3<B:=by omega
      have heB:σ.vars r.e<B:=by rw [h.degree]; omega
      have hprod:3*σ.vars r.e<B:=by rw [h.degree]; omega
      have hidx:3*σ.vars r.e+j<(σ.arrs r.scratch).length:=by rw [h.degree] at *; omega
      have hidxB:3*σ.vars r.e+j<B:=hidx.trans h.scratch_word
      have hb:(buffer r 3).evalB B τ=some (3*σ.vars r.e):=by
        have hx:(Expr.var r.e).evalB B τ=some (σ.vars r.e):=by
          simpa only [hev] using evalB_var (σ:=τ) (x:=r.e) (by rw [hev]; exact heB)
        exact evalB_bin (op:=Bop.mul) (evalB_lit h3) hx hprod
      have hjx:(Expr.var r.j).evalB B τ=some j:=by
        simpa only [hjv] using evalB_var (σ:=τ) (x:=r.j) (by rw [hjv]; omega)
      have hi:=evalB_bin (op:=Bop.add) hb hjx hidxB
      have hv:(σ.arrs r.scratch).getD (3*σ.vars r.e+j) 0<B:=by
        rw [h.degree]
        exact (h.buffer_canonical 3 (by simp) j (by simpa only [h.degree] using hj)).trans hp
      exact pointState_get_evalB (finishNames r) σ f r.scratch _ hi hidx (Or.inl h.separate.symm) hv)
  apply hr.mono
  simp only [finishNames,buffer,Expr.size,h.degree]
  omega

theorem finalState_coefficients (h : BufferInput F r B σ)
    (hout : σ.vars r.outBase+F.e ≤ (σ.arrs r.mem).length) :
    Problem18IMPFieldPresentation20261001.slice F (finalState r σ) r (σ.vars r.outBase)=
      bufferCoeffs F r σ 3 := by
  funext i
  have hh:=writeValues_inside (σ.arrs r.mem) (σ.vars r.outBase) (σ.vars r.e) i.val
    (fun j=>(σ.arrs r.scratch).getD (3*σ.vars r.e+j) 0)
    (by rw [h.degree]; exact hout) (by simpa only [h.degree] using i.isLt)
  simpa [finalState,pointState,finishNames,Problem18IMPFieldPresentation20261001.slice,
    bufferCoeffs,h.degree] using hh

def MemoryFrame (e : Nat) (r : FieldNames) (σ τ : Env) : Prop :=
  ∀j<(σ.arrs r.mem).length,
    j<σ.vars r.outBase ∨ σ.vars r.outBase+e ≤ j →
      (τ.arrs r.mem).getD j 0=(σ.arrs r.mem).getD j 0

/-- The full finite command executes field powering, including initialization and output extraction. -/
theorem powerCore_correct (h : PowerInput F r B σ) (exponent : Expr) (n : Nat)
    (hn : n<B) (hex : exponent.evalB B σ=some n) :
    ∃τ,Run B (powerCore r exponent) σ τ (50000*(F.e+1)^2*(n.size+1)+exponent.size+1) ∧
      Problem18IMPFieldPresentation20261001.decode F
        (Problem18IMPFieldPresentation20261001.slice F τ r (σ.vars r.outBase))=
      Problem18IMPFieldPresentation20261001.decode F
        (Problem18IMPFieldPresentation20261001.slice F σ r (σ.vars r.aBase)) ^ n ∧
      Problem18IMPFieldPresentation20261001.Canonical F
        (Problem18IMPFieldPresentation20261001.slice F τ r (σ.vars r.outBase)) ∧
      MemoryFrame F.e r σ τ := by
  have hi:=initializePower_run h exponent n hex
  obtain ⟨τ,hl,hτ,hzero,hvalue,hmem,hvars⟩:=powerLoop_run (initialState_bufferInput h n hn)
  rw [initialState_exponent h] at hl hvalue
  have hh:=h.outer_names
  simp only [scalarNames,List.nodup_cons,List.mem_cons,not_or] at hh
  have hok:r.outBase≠r.k:=by tauto
  have hoj:r.outBase≠r.j:=by tauto
  have hoe:r.outBase≠r.exponent:=by tauto
  have hov:τ.vars r.outBase=σ.vars r.outBase:=
    (hvars r.outBase (by simp [scalarNames]) hoe).trans (initialState_vars r σ n r.outBase hok hoj hoe)
  have hmv:τ.arrs r.mem=σ.arrs r.mem:=hmem.trans (initialState_memory h n)
  have hfit:τ.vars r.outBase+F.e ≤ (τ.arrs r.mem).length:=by rw [hov,hmv]; exact h.output_fit
  have hf:=finishPower_run hτ hfit
  refine ⟨finalState r τ,?_,?_,?_,?_⟩
  · apply (hi.seq (hl.seq hf)).mono
    have hs : F.e+1 ≤ (F.e+1)^2 := by nlinarith
    have hp : 1 ≤ (F.e+1)^2 := by nlinarith only [hs]
    have hm := Nat.mul_le_mul_right n.size hp
    nlinarith only [hs,hp,hm]
  · have hs:=finalState_coefficients hτ hfit
    rw [hov] at hs
    rw [hs]
    have hv:=initialState_values h n
    change bufferValue F r τ 3 = _
    rw [hv.1,hv.2,one_mul] at hvalue
    exact hvalue
  · have hs:=finalState_coefficients hτ hfit
    rw [hov] at hs
    rw [hs]
    intro i
    exact hτ.buffer_canonical 3 (by simp) i.val i.isLt
  · intro j hj hsep
    have ht:=pointState_read_preserved (finishNames r) τ
      (fun j=>(τ.arrs r.scratch).getD (3*τ.vars r.e+j) 0) (τ.vars r.e) j r.mem
      (by rw [hmv]; exact hj) (by
        right
        change j<τ.vars r.outBase ∨ τ.vars r.outBase+τ.vars r.e ≤ j
        rw [hov,hτ.degree]
        exact hsep)
    simpa only [finalState,hmv] using ht

/-- Literal q-power/ordinary exponentiation macro, with no abstract field-operation callback. -/
theorem powRoutine_correct (h : PowerInput F r B σ) (hex : σ.vars r.exp<B) :
    ∃τ,Run B (powRoutine r) σ τ (100000*(F.e+1)^2*((σ.vars r.exp).size+1)) ∧
      Problem18IMPFieldPresentation20261001.decode F
        (Problem18IMPFieldPresentation20261001.slice F τ r (σ.vars r.outBase))=
      Problem18IMPFieldPresentation20261001.decode F
        (Problem18IMPFieldPresentation20261001.slice F σ r (σ.vars r.aBase)) ^ σ.vars r.exp ∧
      Problem18IMPFieldPresentation20261001.Canonical F
        (Problem18IMPFieldPresentation20261001.slice F τ r (σ.vars r.outBase)) ∧
      MemoryFrame F.e r σ τ := by
  obtain ⟨τ,hr,ho,hc,hframe⟩:=powerCore_correct h (.var r.exp) (σ.vars r.exp) hex (evalB_var hex)
  refine ⟨τ,hr.mono ?_,ho,hc,hframe⟩
  simp only [Expr.size]
  have hp : 0 < (F.e+1)^2*((σ.vars r.exp).size+1) := by positivity
  nlinarith only [hp]

def CardPrivate (r : FieldNames) : Prop :=
  ∀x∈scalarNames r,x≠(cardNames r).out ∧ x≠(cardNames r).index

theorem canonical_cardPrivate : CardPrivate canonical := by
  unfold CardPrivate scalarNames canonical cardNames
  decide

theorem canonical_cardNames_distinct : (cardNames canonical).out≠(cardNames canonical).index := by
  decide

def cardState (r : FieldNames) (σ : Env) : Env :=
  Problem18IMPNaturalPower20261001.state (cardNames r) σ (σ.vars r.e)

theorem cardState_vars (r : FieldNames) (σ : Env) (h : CardPrivate r)
    (x : String) (hx : x∈scalarNames r) : (cardState r σ).vars x=σ.vars x := by
  simp [cardState,Problem18IMPNaturalPower20261001.state,(h x hx).1,(h x hx).2]

theorem PowerInput.cardState_input (h : PowerInput F r B σ) (hn : CardPrivate r) :
    PowerInput F r B (cardState r σ) := by
  have hv (x : String) (hx : x∈scalarNames r):
      (cardState r σ).vars x=σ.vars x:=cardState_vars r σ hn x hx
  refine {
    degree:=(hv r.e (by simp [scalarNames])).trans h.degree,
    prime:=(hv r.p (by simp [scalarNames])).trans h.prime,separate:=h.separate,
    outer_names:=h.outer_names,inner_names:=h.inner_names,private_names:=h.private_names,
    arithmetic_word:=h.arithmetic_word,memory_word:=h.memory_word,
    scratch_word:=h.scratch_word,scratch_fit:=h.scratch_fit,
    modulus_fit:=?_,modulus_value:=?_,first_fit:=?_,first_canonical:=?_,output_fit:=?_ }
  · rw [hv r.modBase (by simp [scalarNames])]; exact h.modulus_fit
  · intro i; unfold sourceCoeff; rw [hv r.modBase (by simp [scalarNames])]; exact h.modulus_value i
  · rw [hv r.aBase (by simp [scalarNames])]; exact h.first_fit
  · intro i; unfold sourceCoeff; rw [hv r.aBase (by simp [scalarNames])]; exact h.first_canonical i
  · rw [hv r.outBase (by simp [scalarNames])]; exact h.output_fit

theorem inverse_exponent_size (p e : Nat) (he : 0<e) :
    (2*p^e-3).size ≤ e*(p.size+1) := by
  have hp:=Nat.lt_size_self p
  have hpow:=Nat.pow_lt_pow_left hp (Nat.ne_of_gt he)
  rw [←pow_mul] at hpow
  have h2:2*p^e<2^(p.size*e+1):=by rw [pow_succ]; omega
  have hs:(2*p^e-3).size ≤ p.size*e+1:=Nat.size_le.mpr (by omega)
  nlinarith

/-- The actual inverse command constructs the field cardinality and uses a positive inverse exponent. -/
theorem invRoutine_correct (h : PowerInput F r B σ) (hc : CardPrivate r)
    (hnames : (cardNames r).out≠(cardNames r).index)
    (hcap : (F.p+1)^(F.e+1)<B) :
    ∃τ,Run B (invRoutine r) σ τ
        (1000000*(F.e+1)^2*(F.e*(F.p.size+1)+1)) ∧
      Problem18IMPFieldPresentation20261001.decode F
        (Problem18IMPFieldPresentation20261001.slice F τ r (σ.vars r.outBase))=
      (Problem18IMPFieldPresentation20261001.decode F
        (Problem18IMPFieldPresentation20261001.slice F σ r (σ.vars r.aBase)))⁻¹ ∧
      Problem18IMPFieldPresentation20261001.Canonical F
        (Problem18IMPFieldPresentation20261001.slice F τ r (σ.vars r.outBase)) ∧
      MemoryFrame F.e r σ τ := by
  have heB:σ.vars r.e<B:=by rw [h.degree]; have hf:=h.scratch_fit; have hw:=h.scratch_word; omega
  have hnat:=Problem18IMPNaturalPower20261001.naturalPower_run_bounded (cardNames r) (B:=B) σ
    hnames (hc r.p (by simp [scalarNames])) (hc r.e (by simp [scalarNames])) heB
    (by simpa only [cardNames,h.degree,h.prime] using hcap)
  have hcv:(cardState r σ).vars (cardNames r).out=F.p^F.e:=by
    change ((σ.setVar (cardNames r).out (σ.vars r.p^σ.vars r.e)).setVar
      (cardNames r).index (σ.vars r.e)).vars (cardNames r).out=F.p^F.e
    simp [hnames,h.prime,h.degree]
  have hp:=F.prime.two_le
  have hpow: F.p^F.e ≤ (F.p+1)^F.e:=Nat.pow_le_pow_left (by omega) F.e
  have htwo:2*F.p^F.e<B:=by rw [pow_succ] at hcap; nlinarith
  have hq:2≤F.p^F.e:=by
    have hh:F.p^1≤F.p^F.e:=Nat.pow_le_pow_right (by omega) F.degree_pos
    simp only [pow_one] at hh
    exact hp.trans hh
  have h3:3<B:=by omega
  let ex:Expr:=.sub (.mul (.lit 2) (.var (cardNames r).out)) (.lit 3)
  have heval:ex.evalB B (cardState r σ)=some (2*F.p^F.e-3):=by
    have hv:(Expr.var (cardNames r).out).evalB B (cardState r σ)=some (F.p^F.e):=by
      simpa only [hcv] using evalB_var (σ:=cardState r σ) (x:=(cardNames r).out) (by rw [hcv]; omega)
    have hm:=evalB_bin (op:=Bop.mul) (evalB_lit (by omega : 2<B)) hv htwo
    exact evalB_bin (op:=Bop.sub) hm (evalB_lit h3) (by change 2*F.p^F.e-3<B; omega)
  obtain ⟨τ,hr,ho,hcanonical,hframe⟩:=powerCore_correct (h.cardState_input hc) ex (2*F.p^F.e-3)
    (by omega) heval
  have hov: (cardState r σ).vars r.outBase=σ.vars r.outBase:=
    cardState_vars r σ hc r.outBase (by simp [scalarNames])
  have hav: (cardState r σ).vars r.aBase=σ.vars r.aBase:=
    cardState_vars r σ hc r.aBase (by simp [scalarNames])
  rw [hov] at ho hcanonical
  have hframe' : MemoryFrame F.e r σ τ := by
    unfold MemoryFrame at hframe ⊢
    rw [hov] at hframe
    exact hframe
  refine ⟨τ,?_,?_,hcanonical,hframe'⟩
  · apply (hnat.seq hr).mono
    change 20*(σ.vars r.e+1)+(50000*(F.e+1)^2*((2*F.p^F.e-3).size+1)+ex.size+1) ≤ _
    rw [h.degree]
    have hs:=inverse_exponent_size F.p F.e F.degree_pos
    have hm:=Nat.mul_le_mul_left (50000*(F.e+1)^2) (Nat.succ_le_succ hs)
    dsimp [ex,Expr.size]
    have hsquare : F.e+1 ≤ (F.e+1)^2 := by nlinarith only [Nat.zero_le F.e]
    have hlarge : F.e+1 ≤ (F.e+1)^2*(F.e*(F.p.size+1)+1) :=
      hsquare.trans (Nat.le_mul_of_pos_right _ (by omega))
    nlinarith only [hm,hlarge]
  · rw [hav] at ho
    change Problem18IMPFieldPresentation20261001.decode F
      (Problem18IMPFieldPresentation20261001.slice F τ r (σ.vars r.outBase))=
      Problem18IMPFieldPresentation20261001.decode F
      (Problem18IMPFieldPresentation20261001.slice F σ r (σ.vars r.aBase))^(2*F.p^F.e-3) at ho
    rw [ho]
    letI:Fintype K:=Fintype.ofEquiv (Fin F.e→Fin F.p) F.coordinate.symm
    have hcard:Fintype.card K=F.p^F.e:=by
      rw [Fintype.card_congr F.coordinate]
      simp
    simpa only [hcard] using finiteField_inverse_power
      (Problem18IMPFieldPresentation20261001.decode F
        (Problem18IMPFieldPresentation20261001.slice F σ r (σ.vars r.aBase)))

/-- A concrete polynomial bit width accommodates every arithmetic intermediate and address. -/
def fieldWordWidth (p e memory exponent : Nat) : Nat :=
  (e+1)*(p.size+1)+memory.size+exponent.size+4

def fieldWordBound (p e memory exponent : Nat) : Nat :=
  2^fieldWordWidth p e memory exponent

theorem fieldWord_conditions (p e memory exponent : Nat) (he : 0<e) :
    memory<fieldWordBound p e memory exponent ∧ exponent<fieldWordBound p e memory exponent ∧
    (p+1)^2<fieldWordBound p e memory exponent ∧
    (p+1)^(e+1)<fieldWordBound p e memory exponent := by
  have hp:p+1≤2^(p.size+1):=by
    have ht:=Nat.lt_size_self p
    have hh:2^p.size≤2^(p.size+1):=Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hh:(p+1)^(e+1)≤2^((e+1)*(p.size+1)):=by
    have hpow:=Nat.pow_le_pow_left hp (e+1)
    rw [←pow_mul,Nat.mul_comm (p.size+1) (e+1)] at hpow
    exact hpow
  have hcap:(p+1)^(e+1)<fieldWordBound p e memory exponent:=
    hh.trans_lt (Nat.pow_lt_pow_right (by omega) (by unfold fieldWordWidth; omega))
  refine ⟨?_,?_,?_,hcap⟩
  · exact (Nat.lt_size_self memory).trans_le
      (Nat.pow_le_pow_right (by omega) (by unfold fieldWordWidth; omega))
  · exact (Nat.lt_size_self exponent).trans_le
      (Nat.pow_le_pow_right (by omega) (by unfold fieldWordWidth; omega))
  · exact (Nat.pow_le_pow_right (by omega : 1≤p+1) (by omega : 2≤e+1)).trans_lt hcap

def clobberedRegisters (r : FieldNames) (inverse : Bool) : List String :=
  callWrites r ++ [r.exponent,r.k,r.j] ++
    if inverse then [(cardNames r).out,(cardNames r).index] else []

/-- Exact finite register/array footprint of both static macros, including tapes and lengths. -/
theorem power_inverse_frame (r : FieldNames) (inverse : Bool) {B cost : Nat} {σ τ : Env}
    (hr : Run B (if inverse then invRoutine r else powRoutine r) σ τ cost) :
    (∀x,x∉clobberedRegisters r inverse → τ.vars x=σ.vars x) ∧
    (∀arr,arr≠r.mem → arr≠r.scratch → τ.arrs arr=σ.arrs arr) ∧
    (∀arr,(τ.arrs arr).length=(σ.arrs arr).length) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hf:=run_frame hr
  refine ⟨?_,?_,hf.2.2.1,?_,?_⟩
  · intro x hx
    apply hf.1 x
    cases inverse <;>
      simp_all [clobberedRegisters,callWrites,scalarWrites,invRoutine,powRoutine,powerCore,
        initializePower,bufferStore,powerBody,multiplyInto,copyInto,callSetup,mulCore,
        initAccumulator,hornerIteration,storeLoop,storeBody,copyRoutine,pointRoutine,pointBody,
        workNames,finishNames,Problem18IMPNaturalPower20261001.naturalPowerRoutine,
        Problem18IMPNaturalPower20261001.body]
  · intro arr hm hs
    apply hf.2.1 arr
    cases inverse <;>
      simp [arrayWrites,invRoutine,powRoutine,powerCore,initializePower,bufferStore,powerBody,
        multiplyInto,copyInto,callSetup,mulCore,initAccumulator,hornerIteration,storeLoop,storeBody,
        copyRoutine,pointRoutine,pointBody,workNames,finishNames,innerNames,hm,hs,
        Problem18IMPNaturalPower20261001.naturalPowerRoutine,Problem18IMPNaturalPower20261001.body]
  · apply hf.2.2.2.1
    cases inverse <;>
      simp [noRead,invRoutine,powRoutine,powerCore,initializePower,bufferStore,powerBody,
        multiplyInto,copyInto,callSetup,mulCore,initAccumulator,hornerIteration,storeLoop,storeBody,
        copyRoutine,pointRoutine,pointBody,
        Problem18IMPNaturalPower20261001.naturalPowerRoutine,Problem18IMPNaturalPower20261001.body]
  · apply hf.2.2.2.2
    cases inverse <;>
      simp [Com.NoWrite,invRoutine,powRoutine,powerCore,initializePower,bufferStore,powerBody,
        multiplyInto,copyInto,callSetup,mulCore,initAccumulator,hornerIteration,storeLoop,storeBody,
        copyRoutine,pointRoutine,pointBody,
        Problem18IMPNaturalPower20261001.naturalPowerRoutine,Problem18IMPNaturalPower20261001.body]

end Mathproof.Problem18IMPFieldPowerInitialization20261001
end

-- Module 732/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeFieldMacros20261001
section
/-! # The field-macro interface (operational ABI v1.1)

One hypothesis shape for every field macro the geometric solver programs call.  A macro is a
finite concrete `Com` acting on the array `mem`: a field element occupies `e` consecutive cells
holding canonical coefficients below `p`; the arguments are the registers `aBase`, `bBase`,
`outBase` (and `exp` for powering); the output slice is disjoint from the inputs and the modulus.
Each spec says: under the caller obligations `MacroInput`, the macro runs within its cost bound,
writes the canonical coefficients of the intended field value into the output slice, and
disturbs nothing else except the temporaries, the scratch array and (for equality) the flag.

The structure `FieldMacros` packages the eight macros with their specs and their layout
well-formedness.  Generators (agent A's `fixedTestCom`/`childCom`, the lead's control layer) take a
`FieldMacros` as a parameter; an instance is built from the implementing lane's `Run` theorems once
they are released, so nothing here assumes the unproved v1.1 cost ceilings.  Lead module (Claude),
2026-10-02. -/

set_option autoImplicit false

namespace Mathproof.Problem18ClaudeFieldMacros20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning Lax13Proofs.Compile
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18IMPFieldPresentation20261001
open Mathproof.Problem18AllFormatRoot20260930

variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

/-! ## Caller obligations -/

/-- The implementing lane's derived temporaries (inner multiplication names and the cardinality
registers of inversion), all derived from `r.i`. -/
def extraNames (r : FieldNames) : List String :=
  Mathproof.Problem18IMPFieldPower20261001.callWrites r ++
    [(Mathproof.Problem18IMPFieldPower20261001.cardNames r).out,
      (Mathproof.Problem18IMPFieldPower20261001.cardNames r).index]

/-- The scalar temporaries a macro may clobber: the six temporaries of the field names and the
implementing lane's derived temporaries. -/
def clobbered (r : FieldNames) : List String :=
  [r.i, r.j, r.k, r.value, r.exponent, r.flag] ++ extraNames r

theorem clobbered_eq (r : FieldNames) :
    clobbered r = [r.i, r.j, r.k, r.value, r.exponent, r.flag] ++ extraNames r := rfl

theorem mem_clobbered_iff (r : FieldNames) (x : String) :
    x ∈ clobbered r ↔ x ∈ [r.i, r.j, r.k, r.value, r.exponent, r.flag] ∨ x ∈ extraNames r := by
  simp only [clobbered, List.mem_append]

/-- What a caller guarantees before invoking a field macro. -/
structure MacroInput (r : FieldNames) (B : Nat) (σ : Env) : Prop where
  names : ValidNames r
  degree : σ.vars r.e = F.e
  prime : σ.vars r.p = F.p
  arithmetic_word : (F.p + 1) ^ 2 < B
  inverse_word : (F.p + 1) ^ (F.e + 1) < B
  memory_word : (σ.arrs r.mem).length < B
  scratch_word : (σ.arrs r.scratch).length < B
  scratch_fit : 16 * (F.e + 1) ≤ (σ.arrs r.scratch).length
  modulus_fit : σ.vars r.modBase + F.e + 1 ≤ (σ.arrs r.mem).length
  modulus_value : ∀ i : Fin F.e, (σ.arrs r.mem).getD (σ.vars r.modBase + i.val) 0 = (F.modulus i).val
  first_fit : σ.vars r.aBase + F.e ≤ (σ.arrs r.mem).length
  second_fit : σ.vars r.bBase + F.e ≤ (σ.arrs r.mem).length
  output_fit : σ.vars r.outBase + F.e ≤ (σ.arrs r.mem).length
  first_disjoint : σ.vars r.outBase + F.e ≤ σ.vars r.aBase ∨ σ.vars r.aBase + F.e ≤ σ.vars r.outBase
  second_disjoint : σ.vars r.outBase + F.e ≤ σ.vars r.bBase ∨ σ.vars r.bBase + F.e ≤ σ.vars r.outBase
  modulus_disjoint : σ.vars r.outBase + F.e ≤ σ.vars r.modBase ∨
    σ.vars r.modBase + F.e + 1 ≤ σ.vars r.outBase
  first_canonical : Canonical F (slice F σ r (σ.vars r.aBase))
  second_canonical : Canonical F (slice F σ r (σ.vars r.bBase))
  exp_word : σ.vars r.exp < B

/-! ## Frames -/

/-- Everything a macro leaves untouched: scalars outside the temporaries, every array other than
`mem` and `scratch`, the lengths of those two, the cells of `mem` outside the output slice, and
both tapes. -/
structure MacroFrame (r : FieldNames) (σ τ : Env) : Prop where
  vars : ∀ x, x ∉ clobbered r → τ.vars x = σ.vars x
  arrays : ∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a
  mem_length : (τ.arrs r.mem).length = (σ.arrs r.mem).length
  scratch_length : (τ.arrs r.scratch).length = (σ.arrs r.scratch).length
  mem_outside : ∀ j < (σ.arrs r.mem).length,
    j < σ.vars r.outBase ∨ σ.vars r.outBase + F.e ≤ j →
      (τ.arrs r.mem).getD j 0 = (σ.arrs r.mem).getD j 0
  inp : τ.inp = σ.inp
  out : τ.out = σ.out

/-- The frame of a read-only macro (equality): no array changes at all. -/
structure ReadFrame (r : FieldNames) (σ τ : Env) : Prop where
  vars : ∀ x, x ∉ clobbered r → τ.vars x = σ.vars x
  arrays : τ.arrs = σ.arrs
  inp : τ.inp = σ.inp
  out : τ.out = σ.out

/-! ## Specifications -/

/-- A macro computing `f a b` into the output slice (unary macros ignore `b`). -/
def BinarySpec (r : FieldNames) (c : Com) (f : K → K → K) (cost : Nat) : Prop :=
  ∀ (B : Nat) (σ : Env), MacroInput F r B σ → ∃ τ : Env, Run B c σ τ cost ∧
    decode F (slice F τ r (σ.vars r.outBase)) =
      f (decode F (slice F σ r (σ.vars r.aBase))) (decode F (slice F σ r (σ.vars r.bBase))) ∧
    Canonical F (slice F τ r (σ.vars r.outBase)) ∧ MacroFrame F r σ τ

/-- Powering by the register `exp`; the cost may depend on the exponent. -/
def PowSpec (r : FieldNames) (c : Com) (cost : Nat → Nat) : Prop :=
  ∀ (B : Nat) (σ : Env), MacroInput F r B σ → ∃ τ : Env, Run B c σ τ (cost (σ.vars r.exp)) ∧
    decode F (slice F τ r (σ.vars r.outBase)) =
      decode F (slice F σ r (σ.vars r.aBase)) ^ σ.vars r.exp ∧
    Canonical F (slice F τ r (σ.vars r.outBase)) ∧ MacroFrame F r σ τ

open Classical in
/-- Equality test writing `flag`. -/
def EqSpec (r : FieldNames) (c : Com) (cost : Nat) : Prop :=
  ∀ (B : Nat) (σ : Env), MacroInput F r B σ → ∃ τ : Env, Run B c σ τ cost ∧
    τ.vars r.flag = (if decode F (slice F σ r (σ.vars r.aBase)) =
      decode F (slice F σ r (σ.vars r.bBase)) then 1 else 0) ∧
    ReadFrame r σ τ

/-! ## The package -/

/-- The eight field macros with their specs and layout well-formedness. -/
structure FieldMacros (r : FieldNames) where
  layout : Layout
  copy : Com
  add : Com
  neg : Com
  sub : Com
  mul : Com
  inv : Com
  pow : Com
  eq : Com
  costPoint : Nat
  costMul : Nat
  costInv : Nat
  costPow : Nat → Nat
  costEq : Nat
  copy_spec : BinarySpec F r copy (fun x _ => x) costPoint
  add_spec : BinarySpec F r add (fun x y => x + y) costPoint
  neg_spec : BinarySpec F r neg (fun x _ => -x) costPoint
  sub_spec : BinarySpec F r sub (fun x y => x - y) costPoint
  mul_spec : BinarySpec F r mul (fun x y => x * y) costMul
  inv_spec : BinarySpec F r inv (fun x _ => x⁻¹) costInv
  pow_spec : PowSpec F r pow costPow
  eq_spec : EqSpec F r eq costEq
  copy_ok : Com.Ok layout copy
  add_ok : Com.Ok layout add
  neg_ok : Com.Ok layout neg
  sub_ok : Com.Ok layout sub
  mul_ok : Com.Ok layout mul
  inv_ok : Com.Ok layout inv
  pow_ok : Com.Ok layout pow
  eq_ok : Com.Ok layout eq
  costPow_mono : ∀ m m', m ≤ m' → costPow m ≤ costPow m'

/-! ## Calling convention -/

/-- Install the three argument registers, then run the body. -/
def call (r : FieldNames) (a b o : Expr) (body : Com) : Com :=
  .seq (.assign r.aBase a) (.seq (.assign r.bBase b) (.seq (.assign r.outBase o) body))

/-- The environment after installing the arguments. -/
def withArgs (r : FieldNames) (σ : Env) (a b o : Nat) : Env :=
  ((σ.setVar r.aBase a).setVar r.bBase b).setVar r.outBase o

theorem withArgs_arrs (r : FieldNames) (σ : Env) (a b o : Nat) :
    (withArgs r σ a b o).arrs = σ.arrs := rfl

theorem withArgs_inp (r : FieldNames) (σ : Env) (a b o : Nat) :
    (withArgs r σ a b o).inp = σ.inp := rfl

theorem withArgs_out (r : FieldNames) (σ : Env) (a b o : Nat) :
    (withArgs r σ a b o).out = σ.out := rfl

theorem slice_withArgs (r : FieldNames) (σ : Env) (a b o base : Nat) :
    slice F (withArgs r σ a b o) r base = slice F σ r base := rfl

theorem call_run (r : FieldNames) (a b o : Expr) (body : Com)
    {B av bv ov cost : Nat} {σ τ : Env}
    (ha : a.evalB B σ = some av)
    (hb : b.evalB B (σ.setVar r.aBase av) = some bv)
    (ho : o.evalB B ((σ.setVar r.aBase av).setVar r.bBase bv) = some ov)
    (hbody : Run B body (withArgs r σ av bv ov) τ cost) :
    Run B (call r a b o body) σ τ (3 + a.size + b.size + o.size + cost) := by
  have hh := (Run.assign (x := r.aBase) ha).seq
    ((Run.assign (x := r.bBase) hb).seq ((Run.assign (x := r.outBase) ho).seq hbody))
  exact hh.mono (by omega)

/-- A binary macro, called with argument expressions: the whole call runs within the macro cost
plus the argument installation, and computes `f` of the decoded input slices. -/
theorem BinarySpec.call (r : FieldNames) {c : Com} {f : K → K → K} {cost : Nat}
    (hspec : BinarySpec F r c f cost) (a b o : Expr) {B av bv ov : Nat} {σ : Env}
    (ha : a.evalB B σ = some av)
    (hb : b.evalB B (σ.setVar r.aBase av) = some bv)
    (ho : o.evalB B ((σ.setVar r.aBase av).setVar r.bBase bv) = some ov)
    (hin : MacroInput F r B (withArgs r σ av bv ov)) :
    ∃ τ : Env, Run B (call r a b o c) σ τ (3 + a.size + b.size + o.size + cost) ∧
      decode F (slice F τ r ov) = f (decode F (slice F σ r av)) (decode F (slice F σ r bv)) ∧
      Canonical F (slice F τ r ov) ∧ MacroFrame F r (withArgs r σ av bv ov) τ := by
  obtain ⟨τ, hrun, hval, hcan, hframe⟩ := hspec B (withArgs r σ av bv ov) hin
  have hsub : [r.aBase, r.bBase, r.outBase].Sublist (scalarNames r) := by
    simp only [scalarNames]
    exact List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.cons _
      (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))))))
  have hnd := hin.names.1.sublist hsub
  simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or, List.not_mem_nil,
    List.nodup_nil, and_true, not_false_eq_true] at hnd
  have h1 : (withArgs r σ av bv ov).vars r.outBase = ov := by simp [withArgs, Env.setVar]
  have h2 : (withArgs r σ av bv ov).vars r.bBase = bv := by simp [withArgs, Env.setVar, hnd.2]
  have h3 : (withArgs r σ av bv ov).vars r.aBase = av := by
    simp [withArgs, Env.setVar, hnd.1.1, hnd.1.2]
  rw [h1, h2, h3] at hval
  rw [h1] at hcan
  exact ⟨τ, call_run r a b o c ha hb ho hrun, hval, hcan, hframe⟩

end Mathproof.Problem18ClaudeFieldMacros20261001
end

-- Module 733/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeIMPSlots20261001
section
/-!
# A slot workspace over the field-macro interface

Field elements of a routine live in a workspace of slots: slot `s` occupies the `e` cells of
`mem` starting at `WS + s * e`.  Every slot is canonical, the workspace fits in `mem` and avoids
the modulus.  `slot_call` runs a binary macro on three slots given by expressions and reports the
value written, that every other slot is untouched, and that the workspace invariant survives;
`slot_eq` does the same for the equality macro.  Routines are then proved against the decoded
slot values `val`.
-/

set_option autoImplicit false

namespace Mathproof.Problem18ClaudeIMPSlots20261001

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18IMPFieldPresentation20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeFieldMacros20261001

/-- The names a caller register must avoid: the field names and the macros' derived temporaries. -/
def regNames (r : FieldNames) : List String := scalarNames r ++ extraNames r

theorem clobbered_reg (r : FieldNames) (x : String) (hx : x ∈ clobbered r) : x ∈ regNames r := by
  rw [mem_clobbered_iff] at hx
  unfold regNames
  rcases hx with hx | hx
  · apply List.mem_append_left
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    simp only [scalarNames, List.mem_cons, List.not_mem_nil, or_false]
    tauto
  · exact List.mem_append_right _ hx

/-! ### Expressions avoiding a register -/

/-- The expression does not mention the scalar `x`. -/
def NoVar (x : String) : Expr → Prop
  | .lit _ => True
  | .var y => y ≠ x
  | .get _ i => NoVar x i
  | .bin _ e f => NoVar x e ∧ NoVar x f

theorem evalB_setVar_noVar {B : ℕ} {x : String} {v : ℕ} :
    ∀ (e : Expr), NoVar x e → ∀ σ : Env, e.evalB B (σ.setVar x v) = e.evalB B σ
  | .lit _, _, _ => rfl
  | .var y, h, σ => by
    simp only [Expr.evalB, vars_setVar]
    rw [if_neg h]
  | .get a i, h, σ => by
    simp only [Expr.evalB, arrs_setVar]
    rw [evalB_setVar_noVar i h σ]
  | .bin op e f, h, σ => by
    simp only [Expr.evalB]
    rw [evalB_setVar_noVar e h.1 σ, evalB_setVar_noVar f h.2 σ]

variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K) (r : FieldNames)

/-! ### Static obligations -/

/-- The caller obligations of `MacroInput` that do not involve the argument registers. -/
structure Base (B : ℕ) (σ : Env) : Prop where
  names : ValidNames r
  degree : σ.vars r.e = F.e
  prime : σ.vars r.p = F.p
  arithmetic_word : (F.p + 1) ^ 2 < B
  inverse_word : (F.p + 1) ^ (F.e + 1) < B
  memory_word : (σ.arrs r.mem).length < B
  scratch_word : (σ.arrs r.scratch).length < B
  scratch_fit : 16 * (F.e + 1) ≤ (σ.arrs r.scratch).length
  modulus_fit : σ.vars r.modBase + F.e + 1 ≤ (σ.arrs r.mem).length
  modulus_value : ∀ i : Fin F.e,
    (σ.arrs r.mem).getD (σ.vars r.modBase + i.val) 0 = (F.modulus i).val
  exp_word : σ.vars r.exp < B
  priv : ∀ x ∈ scalarNames r, x ∉ extraNames r

/-- The address of slot expression `s`. -/
def addr (WS : String) (s : Expr) : Expr :=
  .bin .add (.var WS) (.bin .mul s (.var r.e))

theorem addr_size (WS : String) (s : Expr) : (addr r WS s).size = s.size + 4 := by
  simp only [addr, Expr.size]
  omega

/-- The workspace invariant. -/
structure Slots (WS : String) (S : ℕ) (B : ℕ) (σ : Env) : Prop where
  base : Base F r B σ
  ws_reg : WS ∉ regNames r
  fit : σ.vars WS + S * F.e ≤ (σ.arrs r.mem).length
  modulus_apart : σ.vars r.modBase + F.e + 1 ≤ σ.vars WS ∨
    σ.vars WS + S * F.e ≤ σ.vars r.modBase
  canon : ∀ s < S, Canonical F (slice F σ r (σ.vars WS + s * F.e))
  slots_word : S < B

/-- The decoded value of slot `s`. -/
noncomputable def val (WS : String) (σ : Env) (s : ℕ) : K :=
  decode F (slice F σ r (σ.vars WS + s * F.e))

/-! ### Small facts about the names -/

theorem names_ne (h : ValidNames r) (hpv : ∀ x ∈ scalarNames r, x ∉ extraNames r) :
    r.e ≠ r.aBase ∧ r.e ≠ r.bBase ∧ r.e ≠ r.outBase ∧
    r.p ≠ r.aBase ∧ r.p ≠ r.bBase ∧ r.p ≠ r.outBase ∧
    r.modBase ≠ r.aBase ∧ r.modBase ≠ r.bBase ∧ r.modBase ≠ r.outBase ∧
    r.exp ≠ r.aBase ∧ r.exp ≠ r.bBase ∧ r.exp ≠ r.outBase ∧
    r.aBase ≠ r.bBase ∧ r.aBase ≠ r.outBase ∧ r.bBase ≠ r.outBase ∧
    r.e ∉ clobbered r ∧ r.p ∉ clobbered r ∧ r.modBase ∉ clobbered r ∧ r.exp ∉ clobbered r := by
  have hn := h.1
  have x1 : r.e ∉ extraNames r := hpv _ (by simp [scalarNames])
  have x2 : r.p ∉ extraNames r := hpv _ (by simp [scalarNames])
  have x3 : r.modBase ∉ extraNames r := hpv _ (by simp [scalarNames])
  have x4 : r.exp ∉ extraNames r := hpv _ (by simp [scalarNames])
  clear hpv
  simp only [scalarNames, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hn
  simp only [clobbered, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | (intro heq; simp_all)
    | (refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> first | assumption | (intro heq; simp_all))

theorem e_lt {B : ℕ} {σ : Env} (hb : Base F r B σ) : F.e < B := by
  have h1 : F.e + 1 < (F.p + 1) ^ (F.e + 1) := by
    calc F.e + 1 < 2 ^ (F.e + 1) := Nat.lt_two_pow_self
      _ ≤ (F.p + 1) ^ (F.e + 1) := Nat.pow_le_pow_left (by have := F.prime.two_le; omega) _
  have := hb.inverse_word
  omega

/-! ### Addresses -/

theorem evalB_addr {WS : String} {S B : ℕ} {σ : Env} (hS : Slots F r WS S B σ) {s : Expr}
    {sv : ℕ} (hs : s.evalB B σ = some sv) (hlt : sv < S) :
    (addr r WS s).evalB B σ = some (σ.vars WS + sv * F.e) := by
  have hfit := hS.fit
  have hmw := hS.base.memory_word
  have hle : sv * F.e + F.e ≤ S * F.e := by
    have := Nat.mul_le_mul_right F.e (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul] at this
    exact this
  have hlen : σ.vars WS + sv * F.e < B := by omega
  have he : σ.vars r.e = F.e := hS.base.degree
  unfold addr
  have h1 : (Expr.var r.e).evalB B σ = some F.e := by
    rw [← he]; exact evalB_var (by rw [he]; exact e_lt F r hS.base)
  have h2 : (Expr.bin .mul s (.var r.e)).evalB B σ = some (sv * F.e) :=
    evalB_bin hs h1 (by change sv * F.e < B; omega)
  exact evalB_bin (evalB_var (by omega)) h2 (by change σ.vars WS + sv * F.e < B; omega)

/-! ### Calls -/

/-- What a binary macro call does to the workspace. -/
structure CallResult (WS : String) (S B : ℕ) (σ τ : Env) (so : ℕ) : Prop where
  slots : Slots F r WS S B τ
  others : ∀ s < S, s ≠ so → slice F τ r (τ.vars WS + s * F.e) = slice F σ r (σ.vars WS + s * F.e)
  vars : ∀ x, x ∉ clobbered r → x ≠ r.aBase → x ≠ r.bBase → x ≠ r.outBase →
    τ.vars x = σ.vars x
  arrays : ∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a
  inp : τ.inp = σ.inp
  out : τ.out = σ.out

theorem slot_disjoint {e a b : ℕ} (h : a ≠ b) (W : ℕ) :
    W + a * e + e ≤ W + b * e ∨ W + b * e + e ≤ W + a * e := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · left
    have := Nat.mul_le_mul_right e (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at this
    omega
  · right
    have := Nat.mul_le_mul_right e (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at this
    omega

/-- **One binary macro call on three slots.** -/
theorem slot_call {c : Com} {f : K → K → K} {cost : ℕ} (hspec : BinarySpec F r c f cost)
    {WS : String} {S B : ℕ} {σ : Env} (hS : Slots F r WS S B σ)
    (a b o : Expr) {sa sb so : ℕ}
    (ha : a.evalB B σ = some sa) (hb : b.evalB B σ = some sb) (ho : o.evalB B σ = some so)
    (hba : NoVar r.aBase b) (hoa : NoVar r.aBase o) (hob : NoVar r.bBase o)
    (hsa : sa < S) (hsb : sb < S) (hso : so < S) (hne1 : so ≠ sa) (hne2 : so ≠ sb) :
    ∃ τ, Run B (call r (addr r WS a) (addr r WS b) (addr r WS o) c) σ τ
        (15 + a.size + b.size + o.size + cost) ∧
      val F r WS τ so = f (val F r WS σ sa) (val F r WS σ sb) ∧
      CallResult F r WS S B σ τ so := by
  obtain ⟨heA, heB, heO, hpA, hpB, hpO, hmA, hmB, hmO, hxA, hxB, hxO, hAB, hAO, hBO, heC, hpC,
    hmC, hxC⟩ := names_ne r hS.base.names hS.base.priv
  have hws := hS.ws_reg
  have hwsA : WS ≠ r.aBase := by
    intro h; apply hws; rw [h]; simp [regNames, scalarNames]
  have hwsB : WS ≠ r.bBase := by
    intro h; apply hws; rw [h]; simp [regNames, scalarNames]
  have hwsO : WS ≠ r.outBase := by
    intro h; apply hws; rw [h]; simp [regNames, scalarNames]
  have hwsC : WS ∉ clobbered r := fun h => hws (clobbered_reg r WS h)
  set av := σ.vars WS + sa * F.e
  set bv := σ.vars WS + sb * F.e
  set ov := σ.vars WS + so * F.e
  have hA := evalB_addr F r hS ha hsa
  have hnoAb : NoVar r.aBase (addr r WS b) := ⟨hwsA, hba, heA⟩
  have hnoAo : NoVar r.aBase (addr r WS o) := ⟨hwsA, hoa, heA⟩
  have hnoBo : NoVar r.bBase (addr r WS o) := ⟨hwsB, hob, heB⟩
  have hB : (addr r WS b).evalB B (σ.setVar r.aBase av) = some bv := by
    rw [evalB_setVar_noVar _ hnoAb σ]; exact evalB_addr F r hS hb hsb
  have hO : (addr r WS o).evalB B ((σ.setVar r.aBase av).setVar r.bBase bv) = some ov := by
    rw [evalB_setVar_noVar _ hnoBo, evalB_setVar_noVar _ hnoAo σ]; exact evalB_addr F r hS ho hso
  have hw : ∀ x, x ≠ r.aBase → x ≠ r.bBase → x ≠ r.outBase →
      (withArgs r σ av bv ov).vars x = σ.vars x := by
    intro x h1 h2 h3
    simp only [withArgs, vars_setVar, if_neg h1, if_neg h2, if_neg h3]
  have hwA : (withArgs r σ av bv ov).vars r.aBase = av := by
    simp only [withArgs, vars_setVar, if_neg hAO, if_neg hAB,
      if_true]
  have hwB : (withArgs r σ av bv ov).vars r.bBase = bv := by
    simp only [withArgs, vars_setVar, if_neg hBO, if_true]
  have hwO : (withArgs r σ av bv ov).vars r.outBase = ov := by
    simp only [withArgs, vars_setVar, if_true]
  have hsa' : sa * F.e + F.e ≤ S * F.e := by
    have := Nat.mul_le_mul_right F.e (Nat.succ_le_of_lt hsa); rw [Nat.succ_mul] at this; exact this
  have hsb' : sb * F.e + F.e ≤ S * F.e := by
    have := Nat.mul_le_mul_right F.e (Nat.succ_le_of_lt hsb); rw [Nat.succ_mul] at this; exact this
  have hso' : so * F.e + F.e ≤ S * F.e := by
    have := Nat.mul_le_mul_right F.e (Nat.succ_le_of_lt hso); rw [Nat.succ_mul] at this; exact this
  have hfit := hS.fit
  have hmod : ov + F.e ≤ σ.vars r.modBase ∨ σ.vars r.modBase + F.e + 1 ≤ ov := by
    rcases hS.modulus_apart with h | h
    · right; omega
    · left; omega
  have hin : MacroInput F r B (withArgs r σ av bv ov) := by
    refine ⟨hS.base.names, ?_, ?_, hS.base.arithmetic_word, hS.base.inverse_word,
      hS.base.memory_word, hS.base.scratch_word, hS.base.scratch_fit, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · rw [hw _ heA heB heO]; exact hS.base.degree
    · rw [hw _ hpA hpB hpO]; exact hS.base.prime
    · rw [withArgs_arrs, hw _ hmA hmB hmO]
      exact hS.base.modulus_fit
    · intro i
      rw [withArgs_arrs, hw _ hmA hmB hmO]
      exact hS.base.modulus_value i
    · rw [withArgs_arrs, hwA]; omega
    · rw [withArgs_arrs, hwB]; omega
    · rw [withArgs_arrs, hwO]; omega
    · rw [hwO, hwA]; exact slot_disjoint hne1 _
    · rw [hwO, hwB]; exact slot_disjoint hne2 _
    · rw [hwO, hw _ hmA hmB hmO]; exact hmod
    · rw [hwA, slice_withArgs]; exact hS.canon sa hsa
    · rw [hwB, slice_withArgs]; exact hS.canon sb hsb
    · rw [hw _ hxA hxB hxO]
      exact hS.base.exp_word
  obtain ⟨τ, hrun, hval, hcan, hfr⟩ := BinarySpec.call F r hspec (addr r WS a) (addr r WS b)
    (addr r WS o) hA hB hO hin
  have hvar : ∀ x, x ∉ clobbered r → x ≠ r.aBase → x ≠ r.bBase → x ≠ r.outBase →
      τ.vars x = σ.vars x := fun x h0 h1 h2 h3 => (hfr.vars x h0).trans (hw x h1 h2 h3)
  have hWS : τ.vars WS = σ.vars WS := hvar WS hwsC hwsA hwsB hwsO
  have hlen : (τ.arrs r.mem).length = (σ.arrs r.mem).length := by
    rw [hfr.mem_length, withArgs_arrs]
  have hcell : ∀ j, j < (σ.arrs r.mem).length → (j < ov ∨ ov + F.e ≤ j) →
      (τ.arrs r.mem).getD j 0 = (σ.arrs r.mem).getD j 0 := by
    intro j hj hsep
    have := hfr.mem_outside j (by rw [withArgs_arrs]; exact hj) (by rw [hwO]; exact hsep)
    rw [withArgs_arrs] at this
    exact this
  have hothers : ∀ s < S, s ≠ so →
      slice F τ r (τ.vars WS + s * F.e) = slice F σ r (σ.vars WS + s * F.e) := by
    intro s hs hne
    have hs' : s * F.e + F.e ≤ S * F.e := by
      have := Nat.mul_le_mul_right F.e (Nat.succ_le_of_lt hs); rw [Nat.succ_mul] at this; exact this
    funext i
    simp only [slice, hWS]
    apply hcell
    · have := i.isLt; omega
    · have := i.isLt
      rcases slot_disjoint hne (σ.vars WS) (e := F.e) with h | h <;> [left; right] <;> omega
  refine ⟨τ, ?_, ?_, ?_⟩
  · have hsz := addr_size r WS a; have hsz2 := addr_size r WS b; have hsz3 := addr_size r WS o
    exact hrun.mono (by omega)
  · unfold val; rw [hWS]; exact hval
  · refine ⟨⟨⟨hS.base.names, ?_, ?_, hS.base.arithmetic_word, hS.base.inverse_word, ?_, ?_, ?_,
      ?_, ?_, ?_, hS.base.priv⟩, hS.ws_reg, ?_, ?_, ?_, hS.slots_word⟩, hothers, hvar, ?_, ?_, ?_⟩
    · rw [hvar _ heC heA heB heO]; exact hS.base.degree
    · rw [hvar _ hpC hpA hpB hpO]
      exact hS.base.prime
    · rw [hlen]; exact hS.base.memory_word
    · rw [hfr.scratch_length, withArgs_arrs]; exact hS.base.scratch_word
    · rw [hfr.scratch_length, withArgs_arrs]; exact hS.base.scratch_fit
    · rw [hlen, hvar _ hmC hmA hmB
        hmO]
      exact hS.base.modulus_fit
    · intro i
      rw [hvar _ hmC hmA hmB
        hmO]
      rw [hcell]
      · exact hS.base.modulus_value i
      · have := hS.base.modulus_fit; have := i.isLt; omega
      · have := i.isLt
        rcases hmod with h | h
        · right; omega
        · left; omega
    · rw [hvar _ hxC hxA hxB
        hxO]
      exact hS.base.exp_word
    · rw [hWS, hlen]; exact hfit
    · rw [hWS, hvar _ hmC hmA hmB
        hmO]
      exact hS.modulus_apart
    · intro s hs
      by_cases hss : s = so
      · subst hss; rw [hWS]; exact hcan
      · rw [hothers s hs hss]; exact hS.canon s hs
    · intro arr h1 h2; rw [hfr.arrays arr h1 h2, withArgs_arrs]
    · rw [hfr.inp, withArgs_inp]
    · rw [hfr.out, withArgs_out]

/-! ### Scalar updates of other registers -/

theorem Slots.setVar {WS : String} {S B : ℕ} {σ : Env} (hS : Slots F r WS S B σ) {x : String}
    (hx : x ∉ regNames r) (hxw : x ≠ WS) (v : ℕ) : Slots F r WS S B (σ.setVar x v) := by
  have hne : ∀ y ∈ regNames r, y ≠ x := fun y hy h => hx (h ▸ hy)
  have he : r.e ≠ x := hne _ (by simp [regNames, scalarNames])
  have hp : r.p ≠ x := hne _ (by simp [regNames, scalarNames])
  have hm : r.modBase ≠ x := hne _ (by simp [regNames, scalarNames])
  have hx' : r.exp ≠ x := hne _ (by simp [regNames, scalarNames])
  have hw : WS ≠ x := fun h => hxw h.symm
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩, hws, hfit, hmod, hcan, hsw⟩ := hS
  refine ⟨⟨h1, ?_, ?_, h4, h5, h6, h7, h8, ?_, ?_, ?_, h12⟩, hws, ?_, ?_, ?_, hsw⟩ <;>
    simp only [vars_setVar, arrs_setVar, if_neg he, if_neg hp, if_neg hm, if_neg hx', if_neg hw] <;>
    first | assumption | (intro i; exact h10 i) | (intro s hs; exact hcan s hs)

theorem val_setVar {WS x : String} (hxw : x ≠ WS) (σ : Env) (v s : ℕ) :
    val F r WS (σ.setVar x v) s = val F r WS σ s := by
  unfold val slice
  simp only [vars_setVar, arrs_setVar, if_neg (Ne.symm hxw)]

/-! ### The equality macro on slots -/

/-- What an equality call does: only scalars change. -/
structure EqResult (WS : String) (S B : ℕ) (σ τ : Env) : Prop where
  slots : Slots F r WS S B τ
  vals : ∀ s, val F r WS τ s = val F r WS σ s
  vars : ∀ x, x ∉ clobbered r → x ≠ r.aBase → x ≠ r.bBase → x ≠ r.outBase →
    τ.vars x = σ.vars x
  arrays : τ.arrs = σ.arrs
  inp : τ.inp = σ.inp
  out : τ.out = σ.out

open Classical in
/-- **One equality test on two slots** (a third slot serves as the unused output). -/
theorem slot_eq {c : Com} {cost : ℕ} (hspec : EqSpec F r c cost)
    {WS : String} {S B : ℕ} {σ : Env} (hS : Slots F r WS S B σ)
    (a b o : Expr) {sa sb so : ℕ}
    (ha : a.evalB B σ = some sa) (hb : b.evalB B σ = some sb) (ho : o.evalB B σ = some so)
    (hba : NoVar r.aBase b) (hoa : NoVar r.aBase o) (hob : NoVar r.bBase o)
    (hsa : sa < S) (hsb : sb < S) (hso : so < S) (hne1 : so ≠ sa) (hne2 : so ≠ sb) :
    ∃ τ, Run B (call r (addr r WS a) (addr r WS b) (addr r WS o) c) σ τ
        (15 + a.size + b.size + o.size + cost) ∧
      τ.vars r.flag = (if val F r WS σ sa = val F r WS σ sb then 1 else 0) ∧
      EqResult F r WS S B σ τ := by
  obtain ⟨heA, heB, heO, hpA, hpB, hpO, hmA, hmB, hmO, hxA, hxB, hxO, hAB, hAO, hBO, heC, hpC,
    hmC, hxC⟩ := names_ne r hS.base.names hS.base.priv
  have hws := hS.ws_reg
  have hwsA : WS ≠ r.aBase := by
    intro h; apply hws; rw [h]; simp [regNames, scalarNames]
  have hwsB : WS ≠ r.bBase := by
    intro h; apply hws; rw [h]; simp [regNames, scalarNames]
  have hwsO : WS ≠ r.outBase := by
    intro h; apply hws; rw [h]; simp [regNames, scalarNames]
  have hwsC : WS ∉ clobbered r := fun h => hws (clobbered_reg r WS h)
  set av := σ.vars WS + sa * F.e
  set bv := σ.vars WS + sb * F.e
  set ov := σ.vars WS + so * F.e
  have hA := evalB_addr F r hS ha hsa
  have hnoAb : NoVar r.aBase (addr r WS b) := ⟨hwsA, hba, heA⟩
  have hnoAo : NoVar r.aBase (addr r WS o) := ⟨hwsA, hoa, heA⟩
  have hnoBo : NoVar r.bBase (addr r WS o) := ⟨hwsB, hob, heB⟩
  have hB : (addr r WS b).evalB B (σ.setVar r.aBase av) = some bv := by
    rw [evalB_setVar_noVar _ hnoAb σ]; exact evalB_addr F r hS hb hsb
  have hO : (addr r WS o).evalB B ((σ.setVar r.aBase av).setVar r.bBase bv) = some ov := by
    rw [evalB_setVar_noVar _ hnoBo, evalB_setVar_noVar _ hnoAo σ]; exact evalB_addr F r hS ho hso
  have hw : ∀ x, x ≠ r.aBase → x ≠ r.bBase → x ≠ r.outBase →
      (withArgs r σ av bv ov).vars x = σ.vars x := by
    intro x h1 h2 h3
    simp only [withArgs, vars_setVar, if_neg h1, if_neg h2, if_neg h3]
  have hwA : (withArgs r σ av bv ov).vars r.aBase = av := by
    simp only [withArgs, vars_setVar, if_neg hAO, if_neg hAB, if_true]
  have hwB : (withArgs r σ av bv ov).vars r.bBase = bv := by
    simp only [withArgs, vars_setVar, if_neg hBO, if_true]
  have hwO : (withArgs r σ av bv ov).vars r.outBase = ov := by
    simp only [withArgs, vars_setVar, if_true]
  have hsa' : sa * F.e + F.e ≤ S * F.e := by
    have := Nat.mul_le_mul_right F.e (Nat.succ_le_of_lt hsa); rw [Nat.succ_mul] at this; exact this
  have hsb' : sb * F.e + F.e ≤ S * F.e := by
    have := Nat.mul_le_mul_right F.e (Nat.succ_le_of_lt hsb); rw [Nat.succ_mul] at this; exact this
  have hso' : so * F.e + F.e ≤ S * F.e := by
    have := Nat.mul_le_mul_right F.e (Nat.succ_le_of_lt hso); rw [Nat.succ_mul] at this; exact this
  have hfit := hS.fit
  have hmod : ov + F.e ≤ σ.vars r.modBase ∨ σ.vars r.modBase + F.e + 1 ≤ ov := by
    rcases hS.modulus_apart with h | h
    · right; omega
    · left; omega
  have hin : MacroInput F r B (withArgs r σ av bv ov) := by
    refine ⟨hS.base.names, ?_, ?_, hS.base.arithmetic_word, hS.base.inverse_word,
      hS.base.memory_word, hS.base.scratch_word, hS.base.scratch_fit, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · rw [hw _ heA heB heO]; exact hS.base.degree
    · rw [hw _ hpA hpB hpO]; exact hS.base.prime
    · rw [withArgs_arrs, hw _ hmA hmB hmO]
      exact hS.base.modulus_fit
    · intro i
      rw [withArgs_arrs, hw _ hmA hmB hmO]
      exact hS.base.modulus_value i
    · rw [withArgs_arrs, hwA]; omega
    · rw [withArgs_arrs, hwB]; omega
    · rw [withArgs_arrs, hwO]; omega
    · rw [hwO, hwA]; exact slot_disjoint hne1 _
    · rw [hwO, hwB]; exact slot_disjoint hne2 _
    · rw [hwO, hw _ hmA hmB hmO]; exact hmod
    · rw [hwA, slice_withArgs]; exact hS.canon sa hsa
    · rw [hwB, slice_withArgs]; exact hS.canon sb hsb
    · rw [hw _ hxA hxB hxO]
      exact hS.base.exp_word
  obtain ⟨τ, hrun, hflag, hfr⟩ := hspec B (withArgs r σ av bv ov) hin
  have hvar : ∀ x, x ∉ clobbered r → x ≠ r.aBase → x ≠ r.bBase → x ≠ r.outBase →
      τ.vars x = σ.vars x := fun x h0 h1 h2 h3 => (hfr.vars x h0).trans (hw x h1 h2 h3)
  have hWS : τ.vars WS = σ.vars WS := hvar WS hwsC hwsA hwsB hwsO
  have harr : τ.arrs = σ.arrs := by rw [hfr.arrays, withArgs_arrs]
  have hvals : ∀ s, val F r WS τ s = val F r WS σ s := by
    intro s; unfold val slice; rw [hWS, harr]
  refine ⟨τ, ?_, ?_, ?_⟩
  · have hsz := addr_size r WS a; have hsz2 := addr_size r WS b; have hsz3 := addr_size r WS o
    exact (call_run r _ _ _ c hA hB hO hrun).mono (by omega)
  · rw [hflag, hwA, hwB, slice_withArgs, slice_withArgs]; rfl
  · refine ⟨⟨⟨hS.base.names, ?_, ?_, hS.base.arithmetic_word, hS.base.inverse_word, ?_, ?_, ?_,
      ?_, ?_, ?_, hS.base.priv⟩, hS.ws_reg, ?_, ?_, ?_, hS.slots_word⟩, hvals, hvar, harr, ?_, ?_⟩
    · rw [hvar _ heC heA heB heO]; exact hS.base.degree
    · rw [hvar _ hpC hpA hpB hpO]; exact hS.base.prime
    · rw [harr]; exact hS.base.memory_word
    · rw [harr]; exact hS.base.scratch_word
    · rw [harr]; exact hS.base.scratch_fit
    · rw [harr, hvar _ hmC hmA hmB hmO]; exact hS.base.modulus_fit
    · intro i; rw [harr, hvar _ hmC hmA hmB hmO]; exact hS.base.modulus_value i
    · rw [hvar _ hxC hxA hxB hxO]; exact hS.base.exp_word
    · rw [hWS, harr]; exact hfit
    · rw [hWS, hvar _ hmC hmA hmB hmO]; exact hS.modulus_apart
    · intro s hs; unfold slice; rw [hWS, harr]; exact hS.canon s hs
    · rw [hfr.inp, withArgs_inp]
    · rw [hfr.out, withArgs_out]

end Mathproof.Problem18ClaudeIMPSlots20261001
end

-- Module 734/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeIMPAxpy20261001
section
/-!
# Row updates on the slot workspace

`axpyLoop`: for `j < N`, `dst[j] := dst[j] - t * src[j]`, with `t` in slot `2` and slots `3`, `4`
as temporaries.  The rows `dst` and `src` are slot ranges `[dv, dv + N)` and `[sv, sv + N)`.
-/

set_option autoImplicit false

namespace Mathproof.Problem18ClaudeIMPAxpy20261001

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18IMPFieldPresentation20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeFieldMacros20261001
open Mathproof.Problem18ClaudeIMPSlots20261001

/-! ### Register names of the routines -/

/-- Control registers of the elimination routines. -/
structure RNames where
  WS : String
  N : String
  c : String
  n : String
  u : String
  w : String
  j : String
  i : String
  pv : String
  f : String

def RNames.list (q : RNames) : List String := [q.WS, q.N, q.c, q.n, q.u, q.w, q.j, q.i, q.pv, q.f]

/-- Control registers are distinct and avoid every field-macro register. -/
structure RNames.Valid (r : FieldNames) (q : RNames) : Prop where
  nodup : q.list.Nodup
  avoid : ∀ x ∈ q.list, x ∉ regNames r

/-- The expression mentions only the listed scalars. -/
def VarsIn (l : List String) : Expr → Prop
  | .lit _ => True
  | .var y => y ∈ l
  | .get _ _ => False
  | .bin _ e f => VarsIn l e ∧ VarsIn l f

theorem noVar_of_varsIn {l : List String} {x : String} (hx : x ∉ l) :
    ∀ e : Expr, VarsIn l e → NoVar x e
  | .lit _, _ => trivial
  | .var y, h => fun hy => hx (hy ▸ h)
  | .get _ _, h => h.elim
  | .bin _ e f, h => ⟨noVar_of_varsIn hx e h.1, noVar_of_varsIn hx f h.2⟩

theorem evalB_congr_varsIn {B : ℕ} {l : List String} {σ τ : Env}
    (hv : ∀ x ∈ l, τ.vars x = σ.vars x) :
    ∀ e : Expr, VarsIn l e → e.evalB B τ = e.evalB B σ
  | .lit _, _ => rfl
  | .var y, h => by simp only [Expr.evalB]; rw [hv y h]
  | .get _ _, h => h.elim
  | .bin _ e f, h => by
    simp only [Expr.evalB]; rw [evalB_congr_varsIn hv e h.1, evalB_congr_varsIn hv f h.2]

theorem varsIn_mono {l l' : List String} (hl : ∀ x ∈ l, x ∈ l') :
    ∀ e : Expr, VarsIn l e → VarsIn l' e
  | .lit _, _ => trivial
  | .var _, h => hl _ h
  | .get _ _, h => h.elim
  | .bin _ e f, h => ⟨varsIn_mono hl e h.1, varsIn_mono hl f h.2⟩

variable {K : Type} [Field K] [Fintype K] {F : FieldPresentation K} {r : FieldNames}

theorem clobbered_scalar (x : String) (hx : x ∈ clobbered r) : x ∈ regNames r :=
  clobbered_reg r x hx

theorem RNames.Valid.reg_ok {q : RNames} (hq : q.Valid r) {x : String} (hx : x ∈ q.list) :
    x ∉ clobbered r ∧ x ≠ r.aBase ∧ x ≠ r.bBase ∧ x ≠ r.outBase := by
  have h := hq.2 x hx
  refine ⟨fun hc => h (clobbered_scalar x hc), ?_, ?_, ?_⟩ <;>
    (intro he; apply h; rw [he]; simp [regNames, scalarNames])

theorem RNames.Valid.not_aBase {q : RNames} (hq : q.Valid r) : r.aBase ∉ q.list := fun h =>
  (hq.reg_ok h).2.1 rfl

theorem RNames.Valid.not_bBase {q : RNames} (hq : q.Valid r) : r.bBase ∉ q.list := fun h =>
  (hq.reg_ok h).2.2.1 rfl

/-! ### Macro calls on slot expressions -/

/-- A field-macro call with slot arguments. -/
def mcall (r : FieldNames) (q : RNames) (c : Com) (a b o : Expr) : Com :=
  call r (addr r q.WS a) (addr r q.WS b) (addr r q.WS o) c

def plus (a b : Expr) : Expr := .bin .add a b

/-- One update step. -/
def axpyBody (M : FieldMacros F r) (q : RNames) (D S : Expr) : Com :=
  .seq (mcall r q M.mul (.lit 2) (plus S (.var q.j)) (.lit 3))
    (.seq (mcall r q M.sub (plus D (.var q.j)) (.lit 3) (.lit 4))
      (.seq (mcall r q M.copy (.lit 4) (.lit 4) (plus D (.var q.j)))
        (.assign q.j (plus (.var q.j) (.lit 1)))))

/-- `dst[j] := dst[j] - t * src[j]` for all `j < N`. -/
def axpyLoop (M : FieldMacros F r) (q : RNames) (D S : Expr) : Com :=
  .seq (.assign q.j (.lit 0)) (.while (.lt (.var q.j) (.var q.N)) (axpyBody M q D S))

/-- The cost of one iteration. -/
def axpyStep (M : FieldMacros F r) (D S : Expr) : ℕ :=
  70 + 2 * (D.size + S.size) + M.costMul + 2 * M.costPoint

/-- The cost of the loop. -/
def axpyCost (M : FieldMacros F r) (D S : Expr) (N : ℕ) : ℕ :=
  2 + (4 + axpyStep M D S) * N + 4

/-- Frame of a routine on the workspace. -/
structure RFrame (WS : String) (q : RNames) (keep : List String) (σ τ : Env) : Prop where
  vars : ∀ x ∈ keep, τ.vars x = σ.vars x
  arrays : ∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a
  inp : τ.inp = σ.inp
  out : τ.out = σ.out

theorem val_eq_of_slice {WS : String} {σ τ : Env} {s : ℕ}
    (h : slice F τ r (τ.vars WS + s * F.e) = slice F σ r (σ.vars WS + s * F.e)) :
    val F r WS τ s = val F r WS σ s := by
  unfold val; rw [h]

/-- The registers a reduction changes. -/
def RNames.moving (q : RNames) : List String := [q.u, q.w, q.j, q.i, q.pv, q.f]

/-- All registers except `j`. -/
def RNames.fixed (q : RNames) : List String := [q.WS, q.N, q.c, q.n, q.u, q.w, q.i, q.pv, q.f]

theorem RNames.fixed_sub (q : RNames) : ∀ x ∈ q.fixed, x ∈ q.list := by
  intro x hx
  simp only [RNames.fixed, RNames.list, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
  tauto

theorem RNames.j_mem (q : RNames) : q.j ∈ q.list := by simp [RNames.list]

theorem RNames.WS_mem (q : RNames) : q.WS ∈ q.list := by simp [RNames.list]

theorem RNames.N_mem (q : RNames) : q.N ∈ q.list := by simp [RNames.list]

theorem RNames.Valid.j_not_fixed {q : RNames} (hq : q.Valid r) : q.j ∉ q.fixed := by
  have hn := hq.1
  simp only [RNames.list, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hn
  simp only [RNames.fixed, List.mem_cons, List.not_mem_nil, or_false, not_or]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> simp_all

theorem RNames.Valid.ne_of {q : RNames} (hq : q.Valid r) {x y : String}
    (h : x = y → ¬ q.list.Nodup) : x ≠ y := fun e => h e hq.1

theorem RNames.Valid.WS_ne_j {q : RNames} (hq : q.Valid r) : q.WS ≠ q.j := by
  intro h; exact hq.j_not_fixed (h ▸ by simp [RNames.fixed])

/-- Facts preserved by a call for the control registers. -/
theorem call_regs {q : RNames} (hq : q.Valid r) {WS : String} {S B : ℕ} {σ τ : Env} {so : ℕ}
    (h : CallResult F r WS S B σ τ so) : ∀ x ∈ q.list, τ.vars x = σ.vars x := by
  intro x hx
  obtain ⟨h1, h2, h3, h4⟩ := hq.reg_ok hx
  exact h.vars x h1 h2 h3 h4

/-- Every register outside the field-macro registers survives a call. -/
theorem call_regs_all {WS : String} {S B : ℕ} {σ τ : Env} {so : ℕ}
    (h : CallResult F r WS S B σ τ so) : ∀ x, x ∉ regNames r → τ.vars x = σ.vars x := by
  intro x hx
  refine h.vars x (fun hc => hx (clobbered_scalar x hc)) ?_ ?_ ?_ <;>
    (intro he; apply hx; rw [he]; simp [regNames, scalarNames])

theorem eq_regs_all {WS : String} {S B : ℕ} {σ τ : Env}
    (h : EqResult F r WS S B σ τ) : ∀ x, x ∉ regNames r → τ.vars x = σ.vars x := by
  intro x hx
  refine h.vars x (fun hc => hx (clobbered_scalar x hc)) ?_ ?_ ?_ <;>
    (intro he; apply hx; rw [he]; simp [regNames, scalarNames])

theorem call_val {WS : String} {S B : ℕ} {σ τ : Env} {so : ℕ}
    (h : CallResult F r WS S B σ τ so) {s : ℕ} (hs : s < S) (hne : s ≠ so) :
    val F r WS τ s = val F r WS σ s := val_eq_of_slice (h.others s hs hne)

theorem evalB_plus_var {B : ℕ} {σ : Env} {D : Expr} {x : String} {dv k : ℕ}
    (hD : D.evalB B σ = some dv) (hx : σ.vars x = k) (hlt : dv + k < B) :
    (plus D (.var x)).evalB B σ = some (dv + k) := by
  unfold plus
  have h1 : (Expr.var x).evalB B σ = some k := by rw [← hx]; exact evalB_var (by omega)
  exact evalB_bin hD h1 hlt

/-- **The row update.** -/
theorem axpy_run (M : FieldMacros F r) (q : RNames) (hq : q.Valid r) (D S : Expr)
    (hDp : VarsIn q.fixed D) (hSp : VarsIn q.fixed S)
    {B Sn : ℕ} {σ : Env} (hS : Slots F r q.WS Sn B σ)
    {dv sv Nv : ℕ} (hDv : D.evalB B σ = some dv) (hSv : S.evalB B σ = some sv)
    (hN : σ.vars q.N = Nv) (hdfit : dv + Nv ≤ Sn) (hsfit : sv + Nv ≤ Sn) (hd5 : 5 ≤ dv)
    (hs5 : 5 ≤ sv) (hds : dv + Nv ≤ sv ∨ sv + Nv ≤ dv) :
    ∃ τ, Run B (axpyLoop M q D S) σ τ (axpyCost M D S Nv) ∧ Slots F r q.WS Sn B τ ∧
      (∀ k < Nv, val F r q.WS τ (dv + k) =
        val F r q.WS σ (dv + k) - val F r q.WS σ 2 * val F r q.WS σ (sv + k)) ∧
      (∀ s < Sn, (s < dv ∨ dv + Nv ≤ s) → s ≠ 3 → s ≠ 4 → val F r q.WS τ s = val F r q.WS σ s) ∧
      (∀ x, x ∉ regNames r → x ≠ q.j → τ.vars x = σ.vars x) ∧ τ.vars q.j = Nv ∧
      (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hSB := hS.slots_word
  have hjfix := hq.j_not_fixed
  have hnoA : ∀ e, VarsIn q.fixed e → NoVar r.aBase e := fun e he =>
    noVar_of_varsIn (fun h => hq.not_aBase (q.fixed_sub _ h)) e he
  have hnoB : ∀ e, VarsIn q.fixed e → NoVar r.bBase e := fun e he =>
    noVar_of_varsIn (fun h => hq.not_bBase (q.fixed_sub _ h)) e he
  have hjA : q.j ≠ r.aBase := (hq.reg_ok q.j_mem).2.1
  have hjB : q.j ≠ r.bBase := (hq.reg_ok q.j_mem).2.2.1
  have hjS : q.j ∉ regNames r := hq.2 _ q.j_mem
  have hjW : q.j ≠ q.WS := fun h => hq.WS_ne_j h.symm
  have hNB : Nv < B := by omega
  have hNfix : q.N ∈ q.fixed := by simp [RNames.fixed]
  have toFix : ∀ τ : Env, (∀ x, x ∉ regNames r → x ≠ q.j → τ.vars x = σ.vars x) →
      ∀ x ∈ q.fixed, τ.vars x = σ.vars x := fun τ h x hx =>
    h x (hq.2 x (q.fixed_sub x hx)) (fun e => hjfix (e ▸ hx))
  let I : Env → Prop := fun τ =>
    Slots F r q.WS Sn B τ ∧ τ.vars q.j ≤ Nv ∧
    (∀ x, x ∉ regNames r → x ≠ q.j → τ.vars x = σ.vars x) ∧
    (∀ k < Nv, val F r q.WS τ (dv + k) = if k < τ.vars q.j then
        val F r q.WS σ (dv + k) - val F r q.WS σ 2 * val F r q.WS σ (sv + k)
      else val F r q.WS σ (dv + k)) ∧
    (∀ s < Sn, (s < dv ∨ dv + Nv ≤ s) → s ≠ 3 → s ≠ 4 → val F r q.WS τ s = val F r q.WS σ s) ∧
    (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧ τ.out = σ.out
  have hI0 : I (σ.setVar q.j 0) := by
    refine ⟨Slots.setVar F r hS hjS hjW 0, by simp, ?_, ?_, ?_, ?_, rfl, rfl⟩
    · intro x _ hxj
      simp only [vars_setVar, if_neg hxj]
    · intro k _
      simp only [vars_setVar, if_true, Nat.not_lt_zero, if_false]
      exact val_setVar F r hjW σ 0 _
    · intro s _ _ _ _; exact val_setVar F r hjW σ 0 s
    · intro a _ _; rfl
  have hdef : ∀ τ, I τ → ∃ v, (Cond.lt (.var q.j) (.var q.N)).evalB B τ = some v := by
    intro τ hτ
    have hNτ : τ.vars q.N = Nv := by rw [toFix τ hτ.2.2.1 q.N hNfix, hN]
    exact evalB_condLt_vars (by have := hτ.2.1; omega) (by rw [hNτ]; omega)
  have hstep : ∀ τ, I τ → (Cond.lt (.var q.j) (.var q.N)).evalB B τ = some true →
      ∃ τ', Run B (axpyBody M q D S) τ τ' (axpyStep M D S) ∧ I τ' ∧
        Nv - τ'.vars q.j < Nv - τ.vars q.j := by
    intro τ hτ hc
    obtain ⟨hSτ, hjle, hfix, hdst, hfr, harr, hinp, hout⟩ := hτ
    have hNτ : τ.vars q.N = Nv := by rw [toFix τ hfix q.N hNfix, hN]
    have hkN : τ.vars q.j < Nv := by
      rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by rw [hNτ]; omega))] at hc
      simp only [Option.some.injEq, decide_eq_true_eq] at hc
      rw [hNτ] at hc; exact hc
    have hDτ : D.evalB B τ = some dv := by
      rw [evalB_congr_varsIn (toFix τ hfix) D hDp]; exact hDv
    have hSτv : S.evalB B τ = some sv := by
      rw [evalB_congr_varsIn (toFix τ hfix) S hSp]; exact hSv
    have hsrc : sv + τ.vars q.j < dv ∨ dv + Nv ≤ sv + τ.vars q.j := by omega
    -- multiply
    obtain ⟨τ1, hr1, hv1, hc1⟩ := slot_call F r M.mul_spec hSτ (.lit 2) (plus S (.var q.j))
      (.lit 3) (evalB_lit (by omega)) (evalB_plus_var hSτv rfl (by omega)) (evalB_lit (by omega))
      ⟨hnoA S hSp, hjA⟩ trivial trivial (by omega) (by omega) (by omega) (by omega) (by omega)
    have hfix1 : ∀ x ∈ q.list, τ1.vars x = τ.vars x := call_regs hq hc1
    have hD1 : D.evalB B τ1 = some dv := by
      rw [evalB_congr_varsIn (fun x hx => hfix1 x (q.fixed_sub x hx)) D hDp]; exact hDτ
    -- subtract
    obtain ⟨τ2, hr2, hv2, hc2⟩ := slot_call F r M.sub_spec hc1.slots (plus D (.var q.j))
      (.lit 3) (.lit 4) (evalB_plus_var hD1 (hfix1 q.j q.j_mem) (by omega)) (evalB_lit (by omega))
      (evalB_lit (by omega)) trivial trivial trivial (by omega) (by omega) (by omega) (by omega)
      (by omega)
    have hfix2 : ∀ x ∈ q.list, τ2.vars x = τ1.vars x := call_regs hq hc2
    have hD2 : D.evalB B τ2 = some dv := by
      rw [evalB_congr_varsIn (fun x hx => (hfix2 x (q.fixed_sub x hx)).trans
        (hfix1 x (q.fixed_sub x hx))) D hDp]
      exact hDτ
    -- store back
    obtain ⟨τ3, hr3, hv3, hc3⟩ := slot_call F r M.copy_spec hc2.slots (.lit 4) (.lit 4)
      (plus D (.var q.j)) (evalB_lit (by omega)) (evalB_lit (by omega))
      (evalB_plus_var hD2 ((hfix2 q.j q.j_mem).trans (hfix1 q.j q.j_mem)) (by omega))
      trivial ⟨hnoA D hDp, hjA⟩ ⟨hnoB D hDp, hjB⟩ (by omega) (by omega) (by omega) (by omega)
      (by omega)
    have hfix3 : ∀ x ∈ q.list, τ3.vars x = τ2.vars x := call_regs hq hc3
    have hj3 : τ3.vars q.j = τ.vars q.j := by
      rw [hfix3 _ q.j_mem, hfix2 _ q.j_mem, hfix1 _ q.j_mem]
    have hinc : (plus (.var q.j) (.lit 1)).evalB B τ3 = some (τ.vars q.j + 1) := by
      unfold plus
      exact evalB_bin (by rw [← hj3]; exact evalB_var (by rw [hj3]; omega)) (evalB_lit (by omega))
        (by change τ.vars q.j + 1 < B; omega)
    have hr4 := Run.assign (x := q.j) hinc
    refine ⟨τ3.setVar q.j (τ.vars q.j + 1), ?_, ⟨Slots.setVar F r hc3.slots hjS hjW _, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · refine (hr1.seq (hr2.seq (hr3.seq hr4))).mono ?_
      have e1 : (plus S (Expr.var q.j)).size = S.size + 2 := rfl
      have e2 : (plus D (Expr.var q.j)).size = D.size + 2 := rfl
      have e3 : (plus (Expr.var q.j) (Expr.lit 1)).size = 3 := rfl
      have e4 : (Expr.lit 2).size = 1 := rfl
      have e5 : (Expr.lit 3).size = 1 := rfl
      have e6 : (Expr.lit 4).size = 1 := rfl
      rw [e1, e2, e3, e4, e5, e6]
      unfold axpyStep
      omega
    · simp only [vars_setVar, if_true]; omega
    · intro x hx hxj
      simp only [vars_setVar, if_neg hxj]
      rw [call_regs_all hc3 x hx, call_regs_all hc2 x hx, call_regs_all hc1 x hx]
      exact hfix x hx hxj
    · intro m hm
      rw [val_setVar F r hjW]
      simp only [vars_setVar, if_true]
      by_cases hmk : m = τ.vars q.j
      · rw [hmk, if_pos (Nat.lt_succ_self _), hv3, hv2, hv1,
          call_val hc1 (by omega) (by omega : dv + τ.vars q.j ≠ 3), hdst _ hkN,
          if_neg (lt_irrefl _), hfr 2 (by omega) (Or.inl (by omega)) (by decide) (by decide),
          hfr _ (by omega) hsrc (by omega) (by omega)]
      · rw [call_val hc3 (by omega) (by omega : dv + m ≠ dv + τ.vars q.j),
          call_val hc2 (by omega) (by omega : dv + m ≠ 4),
          call_val hc1 (by omega) (by omega : dv + m ≠ 3), hdst m hm]
        by_cases hlt : m < τ.vars q.j
        · rw [if_pos hlt, if_pos (by omega)]
        · rw [if_neg hlt, if_neg (by omega)]
    · intro s hs hout' h3 h4
      have hsk : s ≠ dv + τ.vars q.j := by omega
      rw [val_setVar F r hjW, call_val hc3 hs hsk, call_val hc2 hs h4, call_val hc1 hs h3]
      exact hfr s hs hout' h3 h4
    · intro a h1 h2
      simp only [arrs_setVar]
      rw [hc3.arrays a h1 h2, hc2.arrays a h1 h2, hc1.arrays a h1 h2]
      exact harr a h1 h2
    · simp only [inp_setVar]; rw [hc3.inp, hc2.inp, hc1.inp]; exact hinp
    · simp only [out_setVar]; rw [hc3.out, hc2.out, hc1.out]; exact hout
    · simp only [vars_setVar, if_true]; omega
  obtain ⟨τf, hrf, hIf, hcf⟩ := Run.while_count I (fun τ => Nv - τ.vars q.j) (axpyStep M D S)
    hdef hstep hI0
  obtain ⟨hSf, hjf, hfixf, hdstf, hfrf, harrf, hinpf, houtf⟩ := hIf
  have hNf : τf.vars q.N = Nv := by rw [toFix τf hfixf q.N hNfix, hN]
  have hjeq : τf.vars q.j = Nv := by
    rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by rw [hNf]; omega))] at hcf
    simp only [Option.some.injEq, decide_eq_false_iff_not, not_lt] at hcf
    rw [hNf] at hcf; omega
  refine ⟨τf, ?_, hSf, ?_, hfrf, ?_, hjeq, harrf, hinpf, houtf⟩
  · have h0 : (Expr.lit 0).evalB B σ = some 0 := evalB_lit (by omega)
    refine ((Run.assign (x := q.j) h0).seq hrf).mono ?_
    simp only [vars_setVar, eq_self_iff_true, if_true, ite_true, Nat.sub_zero]
    have e1 : (Expr.lit 0).size = 1 := rfl
    have e2 : (Cond.lt (Expr.var q.j) (Expr.var q.N)).size = 3 := rfl
    rw [e1, e2]
    unfold axpyCost
    ring_nf; try omega
  · intro k hk; rw [hdstf k hk, if_pos (by omega)]
  · exact hfixf

end Mathproof.Problem18ClaudeIMPAxpy20261001
end

-- Module 735/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeIMPPivot20261001
section
/-!
# Pivot search on the slot workspace

Rows of length `N` sit at slots `rowStart N u + j = 5 + N + u * N + j`; slot `0` holds zero.
`pivotLoop` scans columns `i < n` of row `u` with the equality macro and stops at the first
nonzero entry, setting `f = 1` and `pv`; otherwise `f = 0`.  Its result agrees with
`Problem18Elimination20260929.pivot` on the first `n` columns (`pivot_run`, `pivot_of_scan`).
-/

set_option autoImplicit false

namespace Mathproof.Problem18ClaudeIMPPivot20261001

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18IMPFieldPresentation20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeFieldMacros20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ClaudeIMPAxpy20261001

/-! ### `find?` on `finRange` -/

theorem find_finRange_some : ∀ (n : ℕ) (p : Fin n → Bool) (i : Fin n), p i = true →
    (∀ k : Fin n, k.val < i.val → p k = false) → (List.finRange n).find? p = some i
  | 0, _, i, _, _ => i.elim0
  | n + 1, p, i, hi, hlt => by
    rw [List.finRange_succ, List.find?_cons]
    by_cases h0 : i.val = 0
    · have hi0 : i = 0 := Fin.ext h0
      subst hi0
      simp [hi]
    · have hp0 : p 0 = false := hlt 0 (by simp only [Fin.val_zero]; omega)
      rw [hp0, List.find?_map]
      have hrec := find_finRange_some n (p ∘ Fin.succ) (i.pred (fun h => h0 (by rw [h]; rfl)))
        (by simp [hi]) (by
          intro k hk
          apply hlt
          simp only [Fin.val_succ, Fin.coe_pred] at hk ⊢
          omega)
      rw [hrec]
      simp

theorem find_finRange_none (n : ℕ) (p : Fin n → Bool) (h : ∀ k : Fin n, p k = false) :
    (List.finRange n).find? p = none := by
  rw [List.find?_eq_none]
  intro k _
  simp [h k]

/-! ### Row addresses -/

def rowStart (N u : ℕ) : ℕ := 5 + N + u * N

def rowBase (q : RNames) (ue : Expr) : Expr :=
  plus (plus (.lit 5) (.var q.N)) (.bin .mul ue (.var q.N))

theorem evalB_rowBase {B : ℕ} {σ : Env} (q : RNames) {ue : Expr} {uv Nv : ℕ}
    (hu : ue.evalB B σ = some uv) (hN : σ.vars q.N = Nv) (hlt : rowStart Nv uv < B) :
    (rowBase q ue).evalB B σ = some (rowStart Nv uv) := by
  unfold rowBase plus rowStart at *
  have hNv : (Expr.var q.N).evalB B σ = some Nv := by
    rw [← hN]; exact evalB_var (by rw [hN]; omega)
  have h1 : (Expr.bin .add (.lit 5) (.var q.N)).evalB B σ = some (5 + Nv) :=
    evalB_bin (evalB_lit (by omega)) hNv (by change 5 + Nv < B; omega)
  have h2 : (Expr.bin .mul ue (.var q.N)).evalB B σ = some (uv * Nv) :=
    evalB_bin hu hNv (by change uv * Nv < B; omega)
  exact evalB_bin h1 h2 (by change 5 + Nv + uv * Nv < B; omega)

theorem varsIn_rowBase (q : RNames) {ue : Expr} (hu : VarsIn q.fixed ue) :
    VarsIn q.fixed (rowBase q ue) := by
  have hN : q.N ∈ q.fixed := by simp [RNames.fixed]
  exact ⟨⟨trivial, hN⟩, hu, hN⟩

/-! ### The scan -/

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {F : FieldPresentation K} {r : FieldNames}

def pivotBody (M : FieldMacros F r) (q : RNames) : Com :=
  .seq (mcall r q M.eq (plus (rowBase q (.var q.u)) (.var q.i)) (.lit 0) (.lit 1))
    (.ite (.eq (.var r.flag) (.lit 1))
      (.assign q.i (plus (.var q.i) (.lit 1)))
      (.seq (.assign q.pv (.var q.i)) (.seq (.assign q.f (.lit 1)) (.assign q.i (.var q.n)))))

def pivotLoop (M : FieldMacros F r) (q : RNames) : Com :=
  .seq (.assign q.i (.lit 0))
    (.seq (.assign q.f (.lit 0)) (.while (.lt (.var q.i) (.var q.n)) (pivotBody M q)))

def pivotCost (M : FieldMacros F r) (n : ℕ) : ℕ := 8 + (44 + M.costEq) * n

/-- The scan result. -/
def ScanResult (val : ℕ → K) (rs nv : ℕ) (fv pvv : ℕ) : Prop :=
  (fv = 1 ∧ pvv < nv ∧ val (rs + pvv) ≠ 0 ∧ ∀ k < pvv, val (rs + k) = 0) ∨
  (fv = 0 ∧ ∀ k < nv, val (rs + k) = 0)

/-- The row as a vector. -/
noncomputable def rowVec (g : ℕ → K) (rs Nv : ℕ) : Fin Nv → K := fun j => g (rs + j.val)

open Problem18Elimination20260929 Problem18ArrayElimination20260929 in
/-- **The scan computes the pivot** of the first `nv` columns. -/
theorem pivot_of_scan {nv Nv : ℕ} (hnN : nv ≤ Nv) (g : ℕ → K) (rs fv pvv : ℕ)
    (h : ScanResult g rs nv fv pvv) :
    (fv = 1 → ∃ hp : pvv < nv,
      pivot (List.finRange nv) (observe (Fin.castLE hnN)) (rowVec g rs Nv) = some ⟨pvv, hp⟩) ∧
    (fv ≠ 1 → pivot (List.finRange nv) (observe (Fin.castLE hnN)) (rowVec g rs Nv) = none) := by
  rcases h with ⟨h1, hp, hne, hz⟩ | ⟨h0, hz⟩
  · refine ⟨fun _ => ⟨hp, ?_⟩, fun h => absurd h1 h⟩
    unfold pivot
    apply find_finRange_some
    · exact decide_eq_true (by simpa [rowVec, observe_apply] using hne)
    · intro k hk
      exact decide_eq_false (by simpa [rowVec, observe_apply] using hz k.val hk)
  · refine ⟨fun h => absurd (h0.symm.trans h) (by decide), fun _ => ?_⟩
    unfold pivot
    apply find_finRange_none
    intro k
    exact decide_eq_false (by simpa [rowVec, observe_apply] using hz k.val k.isLt)

/-- **The scan.** -/
theorem pivot_run (M : FieldMacros F r) (q : RNames) (hq : q.Valid r) {B Sn : ℕ} {σ : Env}
    (hS : Slots F r q.WS Sn B σ) {uv Nv nv : ℕ} (hu : σ.vars q.u = uv) (hN : σ.vars q.N = Nv)
    (hn : σ.vars q.n = nv) (hnN : nv ≤ Nv) (hfit : rowStart Nv uv + Nv ≤ Sn)
    (hz : val F r q.WS σ 0 = 0) (huB : uv < B) :
    ∃ τ, Run B (pivotLoop M q) σ τ (pivotCost M nv) ∧ Slots F r q.WS Sn B τ ∧
      (∀ s, val F r q.WS τ s = val F r q.WS σ s) ∧
      (∀ x, x ∉ regNames r → x ≠ q.i → x ≠ q.f → x ≠ q.pv → τ.vars x = σ.vars x) ∧
      ScanResult (val F r q.WS σ) (rowStart Nv uv) nv (τ.vars q.f) (τ.vars q.pv) ∧
      (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧
      τ.out = σ.out := by
  have hSB := hS.slots_word
  have hrs5 : 5 ≤ rowStart Nv uv := by unfold rowStart; omega
  have hiS : q.i ∉ regNames r := hq.2 _ (by simp [RNames.list])
  have hfS : q.f ∉ regNames r := hq.2 _ (by simp [RNames.list])
  have hpS : q.pv ∉ regNames r := hq.2 _ (by simp [RNames.list])
  have hiW : q.i ≠ q.WS := hq.ne_of (by intro h; simp [RNames.list, h])
  have hfW : q.f ≠ q.WS := hq.ne_of (by intro h; simp [RNames.list, h])
  have hpW : q.pv ≠ q.WS := hq.ne_of (by intro h; simp [RNames.list, h])
  have hif : q.i ≠ q.f := hq.ne_of (by intro h; simp [RNames.list, h])
  have hip : q.i ≠ q.pv := hq.ne_of (by intro h; simp [RNames.list, h])
  have hfp : q.f ≠ q.pv := hq.ne_of (by intro h; simp [RNames.list, h])
  have hiu : q.i ≠ q.u := hq.ne_of (by intro h; simp [RNames.list, h])
  have hin : q.i ≠ q.n := hq.ne_of (by intro h; simp [RNames.list, h])
  have hfu : q.f ≠ q.u := hq.ne_of (by intro h; simp [RNames.list, h])
  have hfn : q.f ≠ q.n := hq.ne_of (by intro h; simp [RNames.list, h])
  have hpu : q.pv ≠ q.u := hq.ne_of (by intro h; simp [RNames.list, h])
  have hpn : q.pv ≠ q.n := hq.ne_of (by intro h; simp [RNames.list, h])
  have hiN : q.i ≠ q.N := hq.ne_of (by intro h; simp [RNames.list, h])
  have hfN : q.f ≠ q.N := hq.ne_of (by intro h; simp [RNames.list, h])
  have hpN : q.pv ≠ q.N := hq.ne_of (by intro h; simp [RNames.list, h])
  have hiA : q.i ≠ r.aBase := (hq.reg_ok (by simp [RNames.list])).2.1
  have hnB : nv < B := by unfold rowStart at hfit; omega
  set rs := rowStart Nv uv with hrs
  let I : Env → Prop := fun τ =>
    Slots F r q.WS Sn B τ ∧ (∀ s, val F r q.WS τ s = val F r q.WS σ s) ∧
    (∀ x, x ∉ regNames r → x ≠ q.i → x ≠ q.f → x ≠ q.pv → τ.vars x = σ.vars x) ∧ τ.vars q.i ≤ nv ∧
    ((τ.vars q.f = 0 ∧ ∀ k < τ.vars q.i, val F r q.WS σ (rs + k) = 0) ∨
      (τ.vars q.f = 1 ∧ τ.vars q.i = nv ∧ τ.vars q.pv < nv ∧
        val F r q.WS σ (rs + τ.vars q.pv) ≠ 0 ∧ ∀ k < τ.vars q.pv, val F r q.WS σ (rs + k) = 0)) ∧
    (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧ τ.out = σ.out
  have hI0 : I ((σ.setVar q.i 0).setVar q.f 0) := by
    refine ⟨Slots.setVar F r (Slots.setVar F r hS hiS hiW 0) hfS hfW 0, ?_, ?_, ?_, ?_,
      fun _ _ _ => rfl, rfl, rfl⟩
    · intro s; rw [val_setVar F r hfW, val_setVar F r hiW]
    · intro x _ h1 h2 _
      simp only [vars_setVar, if_neg h1, if_neg h2]
    · simp only [vars_setVar, if_neg hif, if_true]; omega
    · left
      refine ⟨by simp, fun k hk => ?_⟩
      simp [hif] at hk
  have hnfix : ∀ τ, I τ → τ.vars q.n = nv := fun τ hτ => by
    rw [hτ.2.2.1 q.n (hq.2 _ (by simp [RNames.list])) hin.symm hfn.symm hpn.symm, hn]
  have hdef : ∀ τ, I τ → ∃ v, (Cond.lt (.var q.i) (.var q.n)).evalB B τ = some v := by
    intro τ hτ
    exact evalB_condLt_vars (by have := hτ.2.2.2.1; omega) (by rw [hnfix τ hτ]; omega)
  have hstep : ∀ τ, I τ → (Cond.lt (.var q.i) (.var q.n)).evalB B τ = some true →
      ∃ τ', Run B (pivotBody M q) τ τ' (40 + M.costEq) ∧ I τ' ∧
        nv - τ'.vars q.i < nv - τ.vars q.i := by
    intro τ hτ hc
    have hnτ := hnfix τ hτ
    obtain ⟨hSτ, hval, hregs, hile, hcase, harr, hinp, hout⟩ := hτ
    have hk : τ.vars q.i < nv := by
      rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by rw [hnτ]; omega))] at hc
      simp only [Option.some.injEq, decide_eq_true_eq] at hc
      rw [hnτ] at hc; exact hc
    have hf0 : τ.vars q.f = 0 ∧ ∀ k < τ.vars q.i, val F r q.WS σ (rs + k) = 0 := by
      rcases hcase with h | h
      · exact h
      · omega
    have huτ : τ.vars q.u = uv := by
      rw [hregs q.u (hq.2 _ (by simp [RNames.list])) hiu.symm hfu.symm hpu.symm, hu]
    have hNτ : τ.vars q.N = Nv := by
      rw [hregs q.N (hq.2 _ (by simp [RNames.list])) hiN.symm hfN.symm hpN.symm, hN]
    have hvu : (Expr.var q.u).evalB B τ = some uv := by
      rw [← huτ]; exact evalB_var (by rw [huτ]; exact huB)
    have hrow : (plus (rowBase q (.var q.u)) (.var q.i)).evalB B τ = some (rs + τ.vars q.i) :=
      evalB_plus_var (evalB_rowBase q hvu hNτ (by omega)) rfl (by omega)
    obtain ⟨τ1, hr1, hflag, he1⟩ := slot_eq F r M.eq_spec hSτ
      (plus (rowBase q (.var q.u)) (.var q.i)) (.lit 0) (.lit 1)
      hrow (evalB_lit (by omega)) (evalB_lit (by omega))
      trivial trivial trivial (by omega) (by omega) (by omega) (by omega) (by omega)
    have hregs1 : ∀ x ∈ q.list, τ1.vars x = τ.vars x := by
      intro x hx
      obtain ⟨h1, h2, h3, h4⟩ := hq.reg_ok hx
      exact he1.vars x h1 h2 h3 h4
    have hz1 : val F r q.WS τ 0 = 0 := by rw [hval 0]; exact hz
    have hcost1 : (plus (rowBase q (Expr.var q.u)) (Expr.var q.i)).size = 9 := by
      simp only [plus, rowBase, Expr.size]
    by_cases hzero : val F r q.WS σ (rs + τ.vars q.i) = 0
    · -- zero entry: advance
      have hfl : τ1.vars r.flag = 1 := by
        rw [hflag, if_pos (by rw [hval, hval, hz]; exact hzero)]
      have hcond : (Cond.eq (.var r.flag) (.lit 1)).evalB B τ1 = some true := by
        rw [evalB_condEq (evalB_var (by rw [hfl]; omega)) (evalB_lit (by omega)), hfl]; rfl
      have hinc : (plus (.var q.i) (.lit 1)).evalB B τ1 = some (τ.vars q.i + 1) := by
        unfold plus
        rw [← hregs1 q.i (by simp [RNames.list])]
        exact evalB_bin (evalB_var (by rw [hregs1 q.i (by simp [RNames.list])]; omega))
          (evalB_lit (by omega)) (by change τ1.vars q.i + 1 < B; rw [hregs1 q.i (by simp [RNames.list])]; omega)
      refine ⟨τ1.setVar q.i (τ.vars q.i + 1), ?_, ⟨Slots.setVar F r he1.slots hiS hiW _, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_⟩, ?_⟩
      · refine (hr1.seq (Run.ite_true hcond (Run.assign hinc))).mono ?_
        have e1 : (Cond.eq (Expr.var r.flag) (Expr.lit 1)).size = 3 := rfl
        have e2 : (plus (Expr.var q.i) (Expr.lit 1)).size = 3 := rfl
        rw [hcost1, e1, e2]
        have : (Expr.lit 0).size = 1 := rfl
        have : (Expr.lit 1).size = 1 := rfl
        simp only [Expr.size]
        omega
      · intro s; rw [val_setVar F r hiW, he1.vals, hval]
      · intro x hx h1 h2 h3
        simp only [vars_setVar, if_neg h1]
        rw [eq_regs_all he1 x hx]; exact hregs x hx h1 h2 h3
      · simp only [vars_setVar, if_true]; omega
      · left
        simp only [vars_setVar, if_neg hif.symm, if_true]
        refine ⟨by rw [hregs1 q.f (by simp [RNames.list])]; exact hf0.1, fun k hk => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
        · exact hf0.2 k hk
        · rw [hk]; exact hzero
      · intro a h1 h2; simp only [arrs_setVar]; rw [he1.arrays]; exact harr a h1 h2
      · simp only [inp_setVar]; rw [he1.inp]; exact hinp
      · simp only [out_setVar]; rw [he1.out]; exact hout
      · simp only [vars_setVar, if_true]; omega
    · -- nonzero entry: record the pivot and stop
      have hfl : τ1.vars r.flag = 0 := by
        rw [hflag, if_neg (by rw [hval, hval, hz]; exact hzero)]
      have hcond : (Cond.eq (.var r.flag) (.lit 1)).evalB B τ1 = some false := by
        rw [evalB_condEq (evalB_var (by rw [hfl]; omega)) (evalB_lit (by omega)), hfl]; rfl
      have hiτ1 : τ1.vars q.i = τ.vars q.i := hregs1 q.i (by simp [RNames.list])
      have hnτ1 : τ1.vars q.n = nv := by rw [hregs1 q.n (by simp [RNames.list]), hnτ]
      set τa := τ1.setVar q.pv (τ.vars q.i)
      set τb := τa.setVar q.f 1
      set τc := τb.setVar q.i nv
      have h1 : Run B (.assign q.pv (.var q.i)) τ1 τa 2 := by
        have := Run.assign (x := q.pv) (evalB_var (σ := τ1) (x := q.i) (B := B) (by rw [hiτ1]; omega))
        rw [hiτ1] at this; exact this
      have h2 : Run B (.assign q.f (.lit 1)) τa τb 2 := Run.assign (evalB_lit (by omega))
      have hnτb : τb.vars q.n = nv := by
        simp only [τb, τa, vars_setVar, if_neg hfn.symm, if_neg hpn.symm]; exact hnτ1
      have h3 : Run B (.assign q.i (.var q.n)) τb τc 2 := by
        have := Run.assign (x := q.i) (evalB_var (σ := τb) (x := q.n) (B := B) (by rw [hnτb]; omega))
        rw [hnτb] at this; exact this
      refine ⟨τc, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · refine (hr1.seq (Run.ite_false hcond (h1.seq (h2.seq h3)))).mono ?_
        have e1 : (Cond.eq (Expr.var r.flag) (Expr.lit 1)).size = 3 := rfl
        rw [hcost1, e1]
        simp only [Expr.size]
        omega
      · exact Slots.setVar F r (Slots.setVar F r (Slots.setVar F r he1.slots hpS hpW _) hfS hfW _)
          hiS hiW _
      · intro s
        simp only [τc, τb, τa]
        rw [val_setVar F r hiW, val_setVar F r hfW, val_setVar F r hpW, he1.vals, hval]
      · intro x hx h1 h2 h3
        simp only [τc, τb, τa, vars_setVar, if_neg h1, if_neg h2, if_neg h3]
        rw [eq_regs_all he1 x hx]; exact hregs x hx h1 h2 h3
      · simp only [τc, vars_setVar, if_true]; exact le_refl _
      · right
        have hcf : τc.vars q.f = 1 := by simp [τc, τb, hif.symm]
        have hci : τc.vars q.i = nv := by simp [τc]
        have hcp : τc.vars q.pv = τ.vars q.i := by simp [τc, τb, τa, hip.symm, hfp.symm]
        rw [hcf, hci, hcp]
        exact ⟨rfl, rfl, hk, hzero, hf0.2⟩
      · intro a h1 h2; simp only [τc, τb, τa, arrs_setVar]; rw [he1.arrays]; exact harr a h1 h2
      · simp only [τc, τb, τa, inp_setVar]; rw [he1.inp]; exact hinp
      · simp only [τc, τb, τa, out_setVar]; rw [he1.out]; exact hout
      · simp only [τc, vars_setVar, if_true]; omega
  obtain ⟨τf, hrf, hIf, hcf⟩ := Run.while_count I (fun τ => nv - τ.vars q.i) (40 + M.costEq)
    hdef hstep hI0
  have hnf := hnfix τf hIf
  obtain ⟨hSf, hvalf, hregsf, hilef, hcasef, harrf, hinpf, houtf⟩ := hIf
  have hieq : τf.vars q.i = nv := by
    rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by rw [hnf]; omega))] at hcf
    simp only [Option.some.injEq, decide_eq_false_iff_not, not_lt] at hcf
    rw [hnf] at hcf; omega
  refine ⟨τf, ?_, hSf, hvalf, hregsf, ?_, harrf, hinpf, houtf⟩
  · have h0 : (Expr.lit 0).evalB B σ = some 0 := evalB_lit (by omega)
    have h0' : (Expr.lit 0).evalB B (σ.setVar q.i 0) = some 0 := evalB_lit (by omega)
    refine ((Run.assign (x := q.i) h0).seq ((Run.assign (x := q.f) h0').seq hrf)).mono ?_
    simp only [vars_setVar, if_neg hif, eq_self_iff_true, if_true, ite_true, Nat.sub_zero]
    have e2 : (Cond.lt (Expr.var q.i) (Expr.var q.n)).size = 3 := rfl
    rw [e2]
    simp only [Expr.size]
    unfold pivotCost
    ring_nf; try omega
  · rcases hcasef with ⟨hf, hz'⟩ | ⟨hf, _, hp, hne, hz'⟩
    · right; exact ⟨hf, fun k hk => hz' k (by omega)⟩
    · left; exact ⟨hf, hp, hne, hz'⟩

end Mathproof.Problem18ClaudeIMPPivot20261001
end

-- Module 749/1686: Mathproof.Meta.Problem18FiniteAlgebraSolver20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Frobenius rational-point decision for finite commutative algebras.
This is the finite-algebra step of the fixed-variable solver dependency. -/
namespace Mathproof.Problem18FiniteAlgebraSolver20260930
open scoped BigOperators
open Module
variable {K A : Type*} [Field K] [Fintype K] [CommRing A] [Algebra K A]

def frobeniusDefect : A →ₗ[K] A :=
  (FiniteField.frobeniusAlgHom K A).toLinearMap - LinearMap.id

@[simp] theorem frobeniusDefect_apply (x : A) :
    frobeniusDefect (K := K) x = x ^ Fintype.card K - x := rfl

theorem finite_field_fixed_descends
    {L : Type*} [Field L] [Finite L] [Algebra K L]
    (x : L) (hx : x ^ Fintype.card K = x) :
    ∃ c : K, algebraMap K L c = x := by
  apply (IsGalois.mem_range_algebraMap_iff_fixed x).mpr
  intro σ
  obtain ⟨j, rfl⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K L).2 σ
  have hf : FiniteField.frobeniusAlgEquivOfAlgebraic K L x = x := hx
  have hp : ∀ m : ℕ, (FiniteField.frobeniusAlgEquivOfAlgebraic K L ^ m) x = x := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ, AlgEquiv.mul_apply, hf, ih]
  exact hp j.val

end Mathproof.Problem18FiniteAlgebraSolver20260930
end

-- Module 750/1686: Mathproof.Meta.Problem18FiniteAlgebraAlgorithm20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18FiniteAlgebraAlgorithm20260930
open scoped BigOperators
open Module
open Mathproof.Problem18FiniteAlgebraSolver20260930
open Mathproof.Problem18BinaryPower20260930
open Problem18ArrayElimination20260929 Problem18Elimination20260929
variable {K A : Type*} [Field K] [CommRing A] [Algebra K A] {n : ℕ}

def basisVector (e : A ≃ₗ[K] (Fin n → K)) (i : Fin n) : A :=
  e.symm (Pi.single i 1)

def packed (e : A ≃ₗ[K] (Fin n → K)) (x : A) : Vector K n :=
  Vector.ofFn (e x)

end Mathproof.Problem18FiniteAlgebraAlgorithm20260930
end

-- Module 751/1686: Mathproof.Meta.Problem18BoundedEncoding20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18BoundedEncoding20260930
open MvPolynomial

abbrev OuterVar (a b : ℕ) := (Fin a × Fin a) ⊕ (Fin b × Fin b)
abbrev OuterCoordVar (a b : ℕ) := Fin 2 × OuterVar a b

inductive PolyExpr (σ K : Type*) where
  | const : K → PolyExpr σ K
  | var : σ → PolyExpr σ K
  | add : PolyExpr σ K → PolyExpr σ K → PolyExpr σ K
  | mul : PolyExpr σ K → PolyExpr σ K → PolyExpr σ K

namespace PolyExpr
variable {σ K : Type*}

def zero [Zero K] : PolyExpr σ K := .const 0
def neg [Ring K] (f : PolyExpr σ K) : PolyExpr σ K := .mul (.const (-1)) f
def sub [Ring K] (f g : PolyExpr σ K) : PolyExpr σ K := .add f (neg g)

def sum [Zero K] : List (PolyExpr σ K) → PolyExpr σ K
  | [] => zero
  | f :: fs => .add f (sum fs)

def degree : PolyExpr σ K → ℕ
  | .const _ => 0
  | .var _ => 1
  | .add f g => max f.degree g.degree
  | .mul f g => f.degree + g.degree

def eval [Semiring K] (x : σ → K) : PolyExpr σ K → K
  | .const c => c
  | .var i => x i
  | .add f g => f.eval x + g.eval x
  | .mul f g => f.eval x * g.eval x

end PolyExpr
open PolyExpr
variable {σ K : Type*}

theorem degree_neg [Ring K] (f : PolyExpr σ K) : (neg f).degree = f.degree := by
  simp [neg, degree]

theorem degree_sub [Ring K] (f g : PolyExpr σ K) :
    (sub f g).degree = max f.degree g.degree := by
  simp [sub, degree, degree_neg]

theorem degree_sum_le [Zero K] (fs : List (PolyExpr σ K)) (d : ℕ)
    (h : ∀ f ∈ fs, f.degree ≤ d) : (sum fs).degree ≤ d := by
  induction fs with
  | nil => simp [sum, zero, degree]
  | cons f fs ih =>
      simp only [sum, degree, max_le_iff]
      exact ⟨h f (by simp), ih (fun g hg => h g (by simp [hg]))⟩

@[simp] theorem eval_sum [Semiring K] (x : σ → K) (fs : List (PolyExpr σ K)) :
    (sum fs).eval x = (fs.map (eval x)).sum := by
  induction fs with
  | nil => simp [sum, zero, PolyExpr.eval]
  | cons f fs ih => simp [sum, PolyExpr.eval, ih]

def PolyExpr.sumFin [Zero K] (n : ℕ) (f : Fin n → PolyExpr σ K) : PolyExpr σ K :=
  sum ((List.finRange n).map f)

theorem degree_sumFin_le [Zero K] (n d : ℕ) (f : Fin n → PolyExpr σ K)
    (h : ∀ i, (f i).degree ≤ d) : (sumFin n f).degree ≤ d := by
  apply degree_sum_le
  intro g hg
  simp only [sumFin, List.mem_map, List.mem_finRange, true_and] at hg
  obtain ⟨i, rfl⟩ := hg
  exact h i

@[simp] theorem eval_sumFin [Semiring K] (x : σ → K) (n : ℕ)
    (f : Fin n → PolyExpr σ K) :
    (sumFin n f).eval x =
      ((List.finRange n).map fun i => (f i).eval x).sum := by
  rw [sumFin, eval_sum, List.map_map]
  rfl

variable {K : Type*}

def pEntry {a b : ℕ} (i j : Fin a) : PolyExpr (OuterVar a b) K :=
  .var (.inl (i,j))

def rEntry {a b : ℕ} (i j : Fin b) : PolyExpr (OuterVar a b) K :=
  .var (.inr (i,j))

def tensorEntry {a b : ℕ} (ij uv : Fin a × Fin b) :
    PolyExpr (OuterVar a b) K :=
  .mul (pEntry ij.1 uv.1) (rEntry ij.2 uv.2)

theorem tensorEntry_degree {a b : ℕ} (ij uv : Fin a × Fin b) :
    (tensorEntry (K := K) ij uv).degree = 2 := rfl

@[simp] theorem eval_tensorEntry [Semiring K] {a b : ℕ}
    (x : OuterVar a b → K) (ij uv : Fin a × Fin b) :
    (tensorEntry ij uv).eval x = x (.inl (ij.1,uv.1)) * x (.inr (ij.2,uv.2)) := rfl

def transformedEntry [Semiring K] {a b c : ℕ}
    (F : Fin c → (Fin a × Fin b) → K) (s : Fin c) (ij : Fin a × Fin b) :
    PolyExpr (OuterVar a b) K :=
  sumFin a fun u => sumFin b fun v =>
    PolyExpr.mul (.const (F s (u,v))) (tensorEntry ij (u,v))

theorem transformedEntry_degree_le [Semiring K] {a b c : ℕ}
    (F : Fin c → (Fin a × Fin b) → K) (s : Fin c) (ij : Fin a × Fin b) :
    (transformedEntry F s ij).degree ≤ 2 := by
  apply degree_sumFin_le
  intro u
  apply degree_sumFin_le
  intro v
  simp [degree, tensorEntry_degree]

def preservesPEntry [Ring K] {a b : ℕ} (J : Fin a → Fin a → K) (i j : Fin a) :
    PolyExpr (OuterVar a b) K :=
  sub (sumFin a fun u => sumFin a fun v =>
    .mul (.mul (pEntry u i) (.const (J u v))) (pEntry v j))
    (.const (J i j))

def preservesREntry [Ring K] {a b : ℕ} (J : Fin b → Fin b → K) (i j : Fin b) :
    PolyExpr (OuterVar a b) K :=
  sub (sumFin b fun u => sumFin b fun v =>
    .mul (.mul (rEntry u i) (.const (J u v))) (rEntry v j))
    (.const (J i j))

theorem preservesPEntry_degree_le [Ring K] {a b : ℕ}
    (J : Fin a → Fin a → K) (i j : Fin a) :
    (preservesPEntry (b := b) J i j).degree ≤ 2 := by
  simp only [preservesPEntry, degree_sub, degree]
  apply max_le
  · apply degree_sumFin_le
    intro u
    apply degree_sumFin_le
    intro v
    simp [degree, pEntry]
  · omega

theorem preservesREntry_degree_le [Ring K] {a b : ℕ}
    (J : Fin b → Fin b → K) (i j : Fin b) :
    (preservesREntry (a := a) J i j).degree ≤ 2 := by
  simp only [preservesREntry, degree_sub, degree]
  apply max_le
  · apply degree_sumFin_le
    intro u
    apply degree_sumFin_le
    intro v
    simp [degree, rEntry]
  · omega

def kernelEntry [Ring K] {a b c k : ℕ}
    (F : Fin c → (Fin a × Fin b) → K)
    (ker : Fin k → (Fin a × Fin b) → K) (s : Fin c) (t : Fin k) :
    PolyExpr (OuterVar a b) K :=
  sumFin a fun i => sumFin b fun j =>
    .mul (transformedEntry F s (i,j)) (.const (ker t (i,j)))

def pulledBackEntry [Ring K] {a b c : ℕ}
    (F G : Fin c → (Fin a × Fin b) → K) (J : Fin c → Fin c → K)
    (i j : Fin a × Fin b) : PolyExpr (OuterVar a b) K :=
  sub (sumFin c fun s => sumFin c fun t =>
      .mul (.mul (transformedEntry F s i) (.const (J s t)))
        (transformedEntry F t j))
    (.const (∑ s, ∑ t, G s i * J s t * G t j))

abbrev AugmentedColumn (a b : ℕ) := (Fin a × Fin b) ⊕ Unit

def augmentedScalar [Zero K] {a b c : ℕ} (F : Fin c → (Fin a × Fin b) → K)
    (e : Fin c → K) (s : Fin c) : AugmentedColumn a b → K
  | .inl (i,j) => F s (i,j)
  | .inr _ => e s

/-- An entry of [C|e] K, the augmented kernel equation. -/
def augmentedKernelEntry [Ring K] {a b c k : ℕ}
    (F : Fin c → (Fin a × Fin b) → K) (e : Fin c → K)
    (ker : Fin k → AugmentedColumn a b → K) (s : Fin c) (t : Fin k) :
    PolyExpr (OuterVar a b) K :=
  add (sumFin a fun i => sumFin b fun j =>
      .mul (transformedEntry F s (i,j)) (.const (ker t (.inl (i,j)))))
    (.mul (.const (e s)) (.const (ker t (.inr ()))))

theorem augmentedKernelEntry_degree_le [Ring K] {a b c k : ℕ}
    (F : Fin c → (Fin a × Fin b) → K) (e : Fin c → K)
    (ker : Fin k → AugmentedColumn a b → K) (s : Fin c) (t : Fin k) :
    (augmentedKernelEntry F e ker s t).degree ≤ 2 := by
  simp only [augmentedKernelEntry, degree, max_le_iff]
  constructor
  · apply degree_sumFin_le
    intro i
    apply degree_sumFin_le
    intro j
    simpa only [degree, Nat.add_zero] using transformedEntry_degree_le F s (i,j)
  · omega

/-- Rank equality turns the encoded inclusion of kernels into equality. -/
theorem ker_eq_of_le_of_finrank_range_eq {𝕜 V W : Type*} [Field 𝕜]
    [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]
    [FiniteDimensional 𝕜 V] (C G : V →ₗ[𝕜] W)
    (hle : LinearMap.ker G ≤ LinearMap.ker C)
    (hrank : Module.finrank 𝕜 (LinearMap.range C) =
      Module.finrank 𝕜 (LinearMap.range G)) :
    LinearMap.ker G = LinearMap.ker C := by
  apply Submodule.eq_of_le_of_finrank_eq hle
  have hC := LinearMap.finrank_range_add_finrank_ker C
  have hG := LinearMap.finrank_range_add_finrank_ker G
  omega

end Mathproof.Problem18BoundedEncoding20260930
end

-- Module 791/1686: Mathproof.Meta.Problem18BoundedUniformGroebner20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Uniform finite Groebner basis degree bounds, with a computable bound
obtained by finite enumeration of controlled Dickson histories. -/
noncomputable section
namespace Mathproof.Problem18BoundedUniformGroebner20260930
open MvPolynomial MonomialOrder
open Mathproof.LibraryBridges.Claude.GroebnerNormalForms_20260908
open Mathproof.Problem18BoundedCompletionDegree20260930
open Mathproof.Meta.Problem18BoundedControlledDickson20260930
open Mathproof.Meta.Problem18BoundedControlledDicksonEnumeration20260930
variable {N : Nat} {K : Type*} [Field K]

/-- After n potential appends, either a basis has already been reached or
there is an actual controlled exponent history of length n. -/
theorem bounded_completion_alternative
    (F : Finset (MvPolynomial (Fin N) K)) (d : Nat)
    (hF : ∀ f ∈ F, f.totalDegree ≤ d) (n : Nat) :
    (∃ G : Finset (MvPolynomial (Fin N) K),
      IsBasisFor degLex (generatedIdeal (F : Set (MvPolynomial (Fin N) K))) (G : Set (MvPolynomial (Fin N) K)) ∧
      ∀ g ∈ G, g.totalDegree ≤ d*2^n) ∨
    (∃ G : Finset (MvPolynomial (Fin N) K), ∃ l : List (FinExponent N),
      l.length = n ∧ Relation.ReflTransGen (ControlledExtension d) l [] ∧
      generatedIdeal (G : Set (MvPolynomial (Fin N) K)) = generatedIdeal (F : Set (MvPolynomial (Fin N) K)) ∧
      (∀ g ∈ G, g.totalDegree ≤ d*2^n) ∧
      ∀ a ∈ l, ∃ g ∈ G, g ≠ 0 ∧ degLex.degree g = a) := by
  classical
  induction n with
  | zero =>
      right
      refine ⟨F,[],rfl,Relation.ReflTransGen.refl,rfl,?_,by simp⟩
      simpa using hF
  | succ n ih =>
      have hmono : d*2^n ≤ d*2^(n+1) := by
        exact Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by omega) (by omega))
      rcases ih with ⟨G,hGB,hdeg⟩ | ⟨G,l,hlen,hreach,hspan,hdeg,hcover⟩
      · exact Or.inl ⟨G,hGB,fun g hg => (hdeg g hg).trans hmono⟩
      · by_cases hGB : IsGroebner degLex (G : Set (MvPolynomial (Fin N) K))
        · exact Or.inl ⟨G,⟨hGB,hspan⟩,fun g hg => (hdeg g hg).trans hmono⟩
        · right
          obtain ⟨r,hr0,hrI,hred,hrdeg⟩ :=
            non_groebner_small_obstruction (G : Set (MvPolynomial (Fin N) K)) (d*2^n) hdeg hGB
          have hrbound : r.totalDegree ≤ d*2^(n+1) := by
            calc r.totalDegree ≤ 2*(d*2^n) := hrdeg
                 _ = d*2^(n+1) := by rw [pow_succ]; ring
          have hfresh : ∀ a ∈ l, ¬ ExponentDivides a (degLex.degree r) := by
            intro a ha
            obtain ⟨g,hg,hg0,hga⟩ := hcover a ha
            rw [← hga]
            exact hred (degLex.degree r) (degLex.degree_mem_support hr0) g hg hg0
          have hcoord : ∀ i, degLex.degree r i ≤ d*2^(l.length+1) := by
            intro i
            rw [hlen]
            exact (Finsupp.le_degree i (degLex.degree r)).trans
              (by simpa only [degree_degLexDegree] using hrbound)
          have hnewspan : generatedIdeal (insert r (G : Set (MvPolynomial (Fin N) K))) = generatedIdeal (G : Set (MvPolynomial (Fin N) K)) := by
            apply le_antisymm
            · apply Ideal.span_le.mpr
              intro f hf
              rcases Set.mem_insert_iff.mp hf with rfl | hf
              · exact hrI
              · exact Ideal.subset_span hf
            · exact Ideal.span_mono (Set.subset_insert _ _)
          refine ⟨insert r G,degLex.degree r :: l,by simp [hlen],
            Relation.ReflTransGen.head ⟨degLex.degree r,rfl,hfresh,hcoord⟩ hreach,
            ?_,?_,?_⟩
          · simpa only [Finset.coe_insert] using hnewspan.trans hspan
          · intro g hg
            rcases Finset.mem_insert.mp hg with rfl | hg
            · exact hrbound
            · exact (hdeg g hg).trans hmono
          · intro a ha
            rcases List.mem_cons.mp ha with rfl | ha
            · exact ⟨r,Finset.mem_insert_self _ _,hr0,rfl⟩
            · obtain ⟨g,hg,hg0,hga⟩ := hcover a ha
              exact ⟨g,Finset.mem_insert_of_mem hg,hg0,hga⟩

/-- Every finite family in N variables of total degree at most d admits an
actual finite Groebner basis whose degree is bounded by a computable function
of N and d alone. No coefficient data enters the bound. -/
theorem exists_uniform_bounded_groebner
    (F : Finset (MvPolynomial (Fin N) K)) (d : Nat)
    (hF : ∀ f ∈ F, f.totalDegree ≤ d) :
    ∃ G : Finset (MvPolynomial (Fin N) K),
      IsBasisFor degLex (generatedIdeal (F : Set (MvPolynomial (Fin N) K))) (G : Set (MvPolynomial (Fin N) K)) ∧
      ∀ g ∈ G, g.totalDegree ≤ d*2^(controlledDepth N d) := by
  rcases bounded_completion_alternative F d hF (controlledDepth N d) with h | h
  · exact h
  · obtain ⟨G,l,hlen,hreach,_⟩ := h
    have hlt := controlled_history_length_lt_depth hreach
    omega

end Mathproof.Problem18BoundedUniformGroebner20260930
end
end

-- Module 792/1686: Mathproof.Meta.Problem18BoundedGeometricDescent20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Finiteness of the geometric solution set implies finite-dimensionality of
the actual ground-field coordinate algebra. The proof includes nilpotents and
does not assume a Groebner extension theorem or an oracle coordinate system. -/
namespace Mathproof.Problem18BoundedGeometricDescent20260930
open MvPolynomial

/-- A finite product of integral algebras is integral. -/
theorem integral_finite_pi {K L ι : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsIntegral K L] [Fintype ι] : Algebra.IsIntegral K (ι → L) := by
  classical
  constructor
  intro x
  have hx : ∀ i, IsIntegral K (x i) := fun i => Algebra.IsIntegral.isIntegral (x i)
  choose p hp hz using hx
  refine ⟨∏ i, p i, Polynomial.monic_prod_of_monic _ p (fun i _ => hp i), ?_⟩
  ext i
  change Polynomial.aeval x (∏ j, p j) i = 0
  rw [Polynomial.aeval_pi_apply₂]
  simp only [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hz i)

variable {K L σ : Type*} [Field K] [Field L] [Algebra K L]
  [IsAlgClosed L] [Algebra.IsAlgebraic K L] [Finite σ]

/-- Evaluation at the geometric locus embeds the reduced coordinate algebra
in the algebra of geometric-point functions. -/
noncomputable def reducedEvaluation (I : Ideal (MvPolynomial σ K)) :
    ((MvPolynomial σ K) ⧸ I.radical) →ₐ[K] (zeroLocus L I → L) :=
  Ideal.Quotient.liftₐ I.radical (AlgHom.pi fun x : zeroLocus L I => aeval x.val)
    (fun p hp => by
      ext x
      exact (radical_le_vanishingIdeal_zeroLocus (K := L) I hp) x.val x.property)

theorem reducedEvaluation_injective (I : Ideal (MvPolynomial σ K)) :
    Function.Injective (reducedEvaluation (L := L) I) := by
  intro a b hab
  apply sub_eq_zero.mp
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (a-b)
  have hz : reducedEvaluation (L := L) I (Ideal.Quotient.mk I.radical p) = 0 := by
    rw [hp, map_sub, hab, sub_self]
  rw [← hp, Ideal.Quotient.eq_zero_iff_mem,
    ← vanishingIdeal_zeroLocus_eq_radical (K := L) I]
  intro x hx
  have he := congrFun hz ⟨x,hx⟩
  exact he

/-- The reduced quotient is finite over the original coefficient field when
the geometric locus is finite. All geometric coordinates are algebraic. -/
theorem reduced_finiteDimensional_of_finite_geometric_locus
    (I : Ideal (MvPolynomial σ K)) (hf : (zeroLocus L I).Finite) :
    FiniteDimensional K ((MvPolynomial σ K) ⧸ I.radical) := by
  letI : Finite (zeroLocus L I) := hf
  letI : Fintype (zeroLocus L I) := Fintype.ofFinite _
  letI : Algebra.IsIntegral K L := Algebra.isAlgebraic_iff_isIntegral.mp inferInstance
  letI : Algebra.IsIntegral K (zeroLocus L I → L) := integral_finite_pi
  letI : Algebra.IsIntegral K ((MvPolynomial σ K) ⧸ I.radical) :=
    Algebra.IsIntegral.of_injective (reducedEvaluation (L := L) I) (reducedEvaluation_injective (L := L) I)
  exact Algebra.IsIntegral.finite

/-- The actual ground-field quotient is finite-dimensional whenever its
geometric locus is finite, without any radical or reducedness assumption. -/
theorem finiteDimensional_of_finite_geometric_locus
    (I : Ideal (MvPolynomial σ K)) (hf : (zeroLocus L I).Finite) :
    FiniteDimensional K ((MvPolynomial σ K) ⧸ I) := by
  letI := reduced_finiteDimensional_of_finite_geometric_locus I hf
  let f : ((MvPolynomial σ K) ⧸ I) →ₐ[K] ((MvPolynomial σ K) ⧸ I.radical) :=
    Ideal.Quotient.factorₐ K I.le_radical
  apply Module.finite_of_surjective_of_ker_le_nilradical f
    (Ideal.Quotient.factor_surjective I.le_radical)
  · intro y hy
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective y
    have hzero : Ideal.Quotient.mk I.radical p = 0 := hy
    have hrad := (Ideal.Quotient.eq_zero_iff_mem).mp hzero
    obtain ⟨n, hn⟩ := (Ideal.mem_radical_iff).mp hrad
    rw [mem_nilradical]
    refine ⟨n, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact hn
  · exact IsNoetherian.noetherian _

/-- Finite-dimensionality conversely makes the locus in any field extension
finite: geometric evaluations inject into the finite set of algebra maps. -/
theorem finite_geometric_locus_of_finiteDimensional
    (I : Ideal (MvPolynomial σ K))
    [FiniteDimensional K ((MvPolynomial σ K) ⧸ I)] : (zeroLocus L I).Finite := by
  let ev : zeroLocus L I → ((MvPolynomial σ K) ⧸ I →ₐ[K] L) :=
    fun x => Ideal.Quotient.liftₐ I (aeval x.val) x.property
  apply Finite.of_injective ev
  intro x y h
  apply Subtype.ext
  funext i
  have hi := congrArg (fun f : (MvPolynomial σ K) ⧸ I →ₐ[K] L =>
    f (Ideal.Quotient.mk I (X i))) h
  change aeval x.val (X i) = aeval y.val (X i) at hi
  simpa only [aeval_X] using hi

end Mathproof.Problem18BoundedGeometricDescent20260930
end

-- Module 793/1686: Mathproof.Meta.Problem18BoundedQuotientCoordinates20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Finite monomial coordinates from a zero-dimensional division certificate

Target hypothesis eliminated: the finite-algebra point checker need not be
given an unexplained finite-dimensional quotient equivalence.  Contribution:
if the divisor family has a pure-power leading monomial in every variable,
Mathlib's certified monomial-order division shows that the explicit finite
box of residue monomials spans the actual ideal quotient.  Falsifier: a
quotient class whose every division remainder contains a monomial outside
the pure-power box.
-/

namespace Mathproof.Problem18BoundedQuotientCoordinates20260930

open Module MvPolynomial

variable {K σ : Type*} [Field K] [Fintype σ] [DecidableEq σ]

/-- Exponent vector represented by a point of the finite pure-power box. -/
noncomputable def boxExponent (d : σ → ℕ) (a : ∀ i, Fin (d i)) : σ →₀ ℕ :=
  (Finsupp.linearEquivFunOnFinite ℕ ℕ σ).symm (fun i => a i)

@[simp]
theorem boxExponent_apply (d : σ → ℕ) (a : ∀ i, Fin (d i)) (i : σ) :
    boxExponent d a i = a i := by
  simp [boxExponent]

/-- The explicit finite family of standard residue monomials. -/
noncomputable def boxResidue (I : Ideal (MvPolynomial σ K)) (d : σ → ℕ)
    (a : ∀ i, Fin (d i)) : (MvPolynomial σ K) ⧸ I :=
  Ideal.Quotient.mk I (monomial (boxExponent d a) 1)

/-- Pure-power leading monomials force the finite residue box to span the
whole quotient.  This uses the actual division theorem, not a supplied
finite coordinate equivalence. -/
theorem span_boxResidue_eq_top
    (m : MonomialOrder σ) (g : σ → MvPolynomial σ K)
    (I : Ideal (MvPolynomial σ K)) (d : σ → ℕ)
    (hunit : ∀ i, IsUnit (m.leadingCoeff (g i)))
    (hpure : ∀ i, m.degree (g i) = Finsupp.single i (d i))
    (hgI : ∀ i, g i ∈ I) :
    Submodule.span K (Set.range (boxResidue I d)) = ⊤ := by
  classical
  rw [Submodule.eq_top_iff']
  intro y
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨q, r, hfr, _hdegree, hreduced⟩ := m.div hunit f
  have hspan : Ideal.span (Set.range g) ≤ I :=
    Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hgI i)
  have hcomb : Finsupp.linearCombination (MvPolynomial σ K) g q ∈ I := by
    apply hspan
    rw [Finsupp.mem_ideal_span_range_iff_exists_finsupp]
    refine ⟨q, ?_⟩
    change (q.sum fun i a => a • g i) =
      Finsupp.linearCombination (MvPolynomial σ K) g q
    exact (Finsupp.linearCombination_apply (R := MvPolynomial σ K) q).symm
  have hdiff : f - r ∈ I := by
    rw [hfr, add_sub_cancel_right]
    exact hcomb
  have hmk : Ideal.Quotient.mk I f = Ideal.Quotient.mk I r := by
    apply sub_eq_zero.mp
    rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact hdiff
  rw [hmk, MvPolynomial.as_sum r, map_sum]
  apply Submodule.sum_mem
  intro c hc
  have hlt : ∀ i, c i < d i := by
    intro i
    have hnot := hreduced c hc i
    rw [hpure i] at hnot
    simpa only [Finsupp.single_le_iff, not_le] using hnot
  let a : ∀ i, Fin (d i) := fun i => ⟨c i, hlt i⟩
  have ha : boxExponent d a = c := by
    ext i
    simp [a]
  have hbase : boxResidue I d a ∈
      Submodule.span K (Set.range (boxResidue I d)) :=
    Submodule.subset_span ⟨a, rfl⟩
  have hmono : monomial c (r.coeff c) = r.coeff c • monomial c (1 : K) := by
    rw [MvPolynomial.smul_monomial]
    simp
  change (Ideal.Quotient.mkₐ K I) (monomial c (r.coeff c)) ∈
    Submodule.span K (Set.range (boxResidue I d))
  rw [hmono, map_smul, ← ha]
  exact Submodule.smul_mem _ _ hbase

/-- The concrete coordinate map from the finite monomial box onto the
quotient. -/
noncomputable def boxCoordinateMap (I : Ideal (MvPolynomial σ K)) (d : σ → ℕ) :
    ((∀ i, Fin (d i)) → K) →ₗ[K] ((MvPolynomial σ K) ⧸ I) :=
  Fintype.linearCombination K (boxResidue I d)

/-- The coordinate map is onto under the pure-power division certificate. -/
theorem boxCoordinateMap_surjective
    (m : MonomialOrder σ) (g : σ → MvPolynomial σ K)
    (I : Ideal (MvPolynomial σ K)) (d : σ → ℕ)
    (hunit : ∀ i, IsUnit (m.leadingCoeff (g i)))
    (hpure : ∀ i, m.degree (g i) = Finsupp.single i (d i))
    (hgI : ∀ i, g i ∈ I) :
    Function.Surjective (boxCoordinateMap I d) := by
  exact (span_range_eq_top_iff_surjective_fintypeLinearCombination
    (R := K) (v := boxResidue I d)).mp
      (span_boxResidue_eq_top m g I d hunit hpure hgI)

/-- The quotient dimension is bounded by the size of the explicit standard
monomial box. -/
theorem quotient_finrank_le_box
    (m : MonomialOrder σ) (g : σ → MvPolynomial σ K)
    (I : Ideal (MvPolynomial σ K)) (d : σ → ℕ)
    (hunit : ∀ i, IsUnit (m.leadingCoeff (g i)))
    (hpure : ∀ i, m.degree (g i) = Finsupp.single i (d i))
    (hgI : ∀ i, g i ∈ I) :
    Module.finrank K ((MvPolynomial σ K) ⧸ I) ≤ ∏ i, d i := by
  have hs := boxCoordinateMap_surjective m g I d hunit hpure hgI
  have hdim := LinearMap.finrank_le_finrank_of_surjective hs
  simpa only [boxCoordinateMap, Module.finrank_fintype_fun_eq_card,
    Fintype.card_pi, Fintype.card_fin] using hdim

end Mathproof.Problem18BoundedQuotientCoordinates20260930
end

-- Module 794/1686: Mathproof.Meta.Problem18BoundedGroundGroebner20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Standard-monomial independence and the exact finite-locus test over the
original coefficient field, without an assumed Groebner extension theorem. -/
namespace Mathproof.Problem18BoundedGroundGroebner20260930
open MvPolynomial
open Mathproof.LibraryBridges.Claude.GroebnerNormalForms_20260908
open Mathproof.Problem18BoundedGroebnerFoundations20260930
open Mathproof.Problem18BoundedGeometricDescent20260930
open Mathproof.Problem18BoundedQuotientCoordinates20260930
variable {K σ : Type*} [Field K]

noncomputable def standardResidue (m : MonomialOrder σ)
    (I : Ideal (MvPolynomial σ K)) (G : Set (MvPolynomial σ K))
    (d : standardMonomials m G) : (MvPolynomial σ K) ⧸ I :=
  Ideal.Quotient.mk I (monomial d.val 1)

/-- Standard monomial residue classes are linearly independent in the actual
quotient of any ideal represented by a Groebner basis. -/
theorem standardResidue_linearIndependent (m : MonomialOrder σ)
    (I : Ideal (MvPolynomial σ K)) (G : Set (MvPolynomial σ K))
    (hG : IsBasisFor m I G) : LinearIndependent K (standardResidue m I G) := by
  classical
  rw [linearIndependent_iff']
  intro s c hzero a ha
  let f : MvPolynomial σ K := ∑ d ∈ s, monomial d.val (c d)
  have hq : Ideal.Quotient.mk I f = 0 := by
    change (Ideal.Quotient.mkₐ K I) f = 0
    rw [show f = ∑ d ∈ s, c d • monomial d.val (1 : K) by simp [f, smul_monomial]]
    simp only [map_sum, map_smul]
    exact hzero
  have hmem : f ∈ generatedIdeal G := by
    rw [hG.2]
    exact (Ideal.Quotient.eq_zero_iff_mem).mp hq
  have hred : IsReduced m G f := by
    intro d hd
    by_contra hns
    have hc : f.coeff d = 0 := by
      simp only [f, coeff_sum]
      apply Finset.sum_eq_zero
      intro b hb
      have hne : b.val ≠ d := by
        intro h
        exact hns (h ▸ b.property)
      simp [coeff_monomial, hne]
    exact (MvPolynomial.mem_support_iff.mp hd) hc
  have hf0 := reduced_mem_eq_zero_checked m G hG.1 f hred hmem
  have hc := congrArg (fun q : MvPolynomial σ K => q.coeff a.val) hf0
  have heq : ∀ b : standardMonomials m G, (b.val = a.val) ↔ b = a := fun b =>
    ⟨Subtype.ext, congrArg Subtype.val⟩
  simpa [f, coeff_sum, coeff_monomial, heq, ha] using hc

/-- Finite-dimensionality forces a pure-power leading monomial for every
variable in any Groebner basis over the original coefficient field. -/
theorem pure_power_leaders_of_finiteDimensional
    (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ K))
    (G : Set (MvPolynomial σ K)) (hG : IsBasisFor m I G)
    [FiniteDimensional K ((MvPolynomial σ K) ⧸ I)] :
    ∀ i : σ, ∃ g ∈ G, g ≠ 0 ∧ ∃ d : ℕ, m.degree g = Finsupp.single i d := by
  classical
  have hs : (standardMonomials m G).Finite := (standardResidue_linearIndependent m I G hG).finite
  intro i
  let N := hs.toFinset.sup (fun d => d i) + 1
  have hnot : Finsupp.single i N ∉ standardMonomials m G := by
    intro h
    have hle := Finset.le_sup (f := fun d : σ →₀ ℕ => d i) (hs.mem_toFinset.mpr h)
    simp only [Finsupp.single_eq_same] at hle
    exact Nat.not_succ_le_self _ hle
  change ¬ (∀ g ∈ G, g ≠ 0 → ¬ ExponentDivides (m.degree g) (Finsupp.single i N)) at hnot
  push Not at hnot
  obtain ⟨g,hg,hg0,hdiv⟩ := hnot
  refine ⟨g,hg,hg0,m.degree g i,?_⟩
  ext j
  by_cases hij : i = j
  · subst j
    simp
  · have hj := hdiv j
    rw [Finsupp.single_eq_of_ne (Ne.symm hij)] at hj
    have hz := Nat.eq_zero_of_le_zero hj
    simp [hij,hz]

variable {L : Type*} [Field L] [Algebra K L] [IsAlgClosed L]
  [Algebra.IsAlgebraic K L] [Fintype σ] [DecidableEq σ]

end Mathproof.Problem18BoundedGroundGroebner20260930
end

-- Module 795/1686: Mathproof.Meta.Problem18BoundedGeometricDimension20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Uniform bounds on the ground-field coordinate algebra of a finite
geometric locus, including nonreduced coordinate rings. -/
noncomputable section
open scoped BigOperators
namespace Mathproof.Problem18BoundedGeometricDimension20260930
open MvPolynomial MonomialOrder
open Mathproof.LibraryBridges.Claude.GroebnerNormalForms_20260908
open Mathproof.Problem18BoundedUniformGroebner20260930
open Mathproof.Problem18BoundedGroundGroebner20260930
open Mathproof.Problem18BoundedGeometricDescent20260930
open Mathproof.Problem18BoundedQuotientCoordinates20260930
open Mathproof.Meta.Problem18BoundedControlledDicksonEnumeration20260930
variable {N : Nat} {K L : Type*} [Field K] [Field L] [Algebra K L]
  [IsAlgClosed L] [Algebra.IsAlgebraic K L]

/-- A coefficient-independent bound on the actual ground-coordinate algebra,
not just its reduced quotient or the number of geometric points. -/
theorem finite_geometric_quotient_uniform_finrank
    (F : Finset (MvPolynomial (Fin N) K)) (d : Nat)
    (hF : ∀ f ∈ F, f.totalDegree ≤ d)
    (hfinite : (zeroLocus L (generatedIdeal (F : Set (MvPolynomial (Fin N) K)))).Finite) :
    Module.finrank K ((MvPolynomial (Fin N) K) ⧸ generatedIdeal (F : Set (MvPolynomial (Fin N) K))) ≤
      (d*2^(controlledDepth N d))^N := by
  classical
  obtain ⟨G,hG,hdeg⟩ := exists_uniform_bounded_groebner F d hF
  letI := finiteDimensional_of_finite_geometric_locus (generatedIdeal (F : Set (MvPolynomial (Fin N) K))) hfinite
  have hpure := pure_power_leaders_of_finiteDimensional degLex
    (generatedIdeal (F : Set (MvPolynomial (Fin N) K))) (G : Set (MvPolynomial (Fin N) K)) hG
  choose g hg hg0 e he using hpure
  have heBound : ∀ i, e i ≤ d*2^(controlledDepth N d) := by
    intro i
    have heq : e i = (g i).totalDegree := by
      rw [← degree_degLexDegree, he i, Finsupp.degree_single]
    rw [heq]
    exact hdeg (g i) (hg i)
  have hmem : ∀ i, g i ∈ generatedIdeal (F : Set (MvPolynomial (Fin N) K)) := by
    intro i
    rw [← hG.2]
    exact Ideal.subset_span (hg i)
  have hu : ∀ i, IsUnit (degLex.leadingCoeff (g i)) := fun i =>
    isUnit_iff_ne_zero.mpr (degLex.leadingCoeff_ne_zero_iff.mpr (hg0 i))
  calc
    _ ≤ ∏ i, e i := quotient_finrank_le_box degLex g _ e hu he hmem
    _ ≤ ∏ i : Fin N, d*2^(controlledDepth N d) :=
      Finset.prod_le_prod (fun i _ => heBound i)
    _ = _ := by simp

end Mathproof.Problem18BoundedGeometricDimension20260930
end
end

-- Module 796/1686: Mathproof.Meta.Problem18MacaulayCorrectness20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Correctness of the executable coefficient-vector Macaulay primitive. -/
noncomputable section
set_option maxHeartbeats 800000
open scoped BigOperators
namespace Mathproof.Problem18MacaulayCorrectness20260930
open MvPolynomial
open Mathproof.LibraryBridges.Claude.GroebnerNormalForms_20260908
open Mathproof.Problem18DenseMonomialEnumeration20260930
open Mathproof.Problem18MacaulayAlgorithm20260930
open Mathproof.Problem18BoundedMacaulay20260930
open Mathproof.Problem18UniformIdealCertificate20260930
open Mathproof.Meta.Problem18BoundedControlledDicksonEnumeration20260930
open Problem18ArrayElimination20260929 Problem18Elimination20260929
variable {N : Nat} {K : Type*} [Field K]

def observePolynomial (B : Nat) : MvPolynomial (Fin N) K →ₗ[K]
    (Fin (boundedExponents N B).length → K) where
  toFun f i := f.coeff ((boundedExponents N B)[i.val])
  map_add' f g := by funext i; rfl
  map_smul' c f := by funext i; rfl

theorem observePolynomial_injective_bounded (B : Nat)
    (f g : MvPolynomial (Fin N) K) (hf : f.totalDegree ≤ B) (hg : g.totalDegree ≤ B)
    (heq : observePolynomial B f = observePolynomial B g) : f = g := by
  apply coefficients_determine_bounded_polynomial f g hf hg
  intro a ha
  have hpos := List.idxOf_lt_length_of_mem ha
  have h := congrFun heq ⟨(boundedExponents N B).idxOf a,hpos⟩
  simpa only [observePolynomial,LinearMap.coe_mk,AddHom.coe_mk,List.getElem_idxOf hpos] using h

def polynomialRows (E : Nat) (fs : List (MvPolynomial (Fin N) K)) :
    List (MvPolynomial (Fin N) K) :=
  fs.flatMap fun f => (multiplierExponents N E).map (fun a => monomial a (1 : K)*f)

theorem polynomialRows_span [DecidableEq K] (E : Nat) (fs : List (MvPolynomial (Fin N) K)) :
    rowSpan (K := K) (polynomialRows E fs) = macaulaySpan (fs.toFinset : Set _) E := by
  classical
  rw [rowSpan,macaulaySpan_eq_monomial_span]
  congr 1
  ext z
  simp only [polynomialRows,List.mem_flatMap,List.mem_map,Finset.mem_coe,List.mem_toFinset,
    mem_multiplierExponents_iff,Set.mem_setOf_eq]
  constructor
  · rintro ⟨f,hf,a,ha,rfl⟩
    exact ⟨f,hf,a,ha,rfl⟩
  · rintro ⟨f,hf,a,ha,rfl⟩
    exact ⟨f,hf,a,ha,rfl⟩

theorem macaulayRows_read (d E : Nat)
    (vs : List (DenseInput N d K)) (fs : List (MvPolynomial (Fin N) K))
    (hvalid : List.Forall₂ (ValidDenseInput d) vs fs) :
    (macaulayRows d E vs).map read =
      (polynomialRows E fs).map (observePolynomial (d+E)) := by
  induction hvalid with
  | nil => simp [macaulayRows,polynomialRows]
  | @cons v f vs fs hv hvalid ih =>
      simp only [macaulayRows,polynomialRows,List.flatMap_cons,List.map_append,List.map_map] at *
      rw [ih]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact shiftedRow_correct d (d+E) v f hv a

theorem macaulay_span_degree (d E : Nat)
    (F : Set (MvPolynomial (Fin N) K)) (hF : ∀ f ∈ F, f.totalDegree ≤ d)
    {p : MvPolynomial (Fin N) K} (hp : p ∈ macaulaySpan F E) :
    p.totalDegree ≤ d+E := by
  induction hp using Submodule.span_induction with
  | mem z hz =>
      obtain ⟨f,hf,q,hq,rfl⟩ := hz
      exact (totalDegree_mul q f).trans (by have h := hF f hf; omega)
  | zero => simp
  | add x y hx hy ihx ihy =>
      exact (totalDegree_add x y).trans (max_le ihx ihy)
  | smul c x hx ih => exact (totalDegree_smul_le c x).trans ih

theorem unitIdealCheck_correct [DecidableEq K] (d : Nat)
    (vs : List (DenseInput N d K)) (fs : List (MvPolynomial (Fin N) K))
    (hvalid : List.Forall₂ (ValidDenseInput d) vs fs) :
    (unitIdealCheck d vs).1 = true ↔
      (1 : MvPolynomial (Fin N) K) ∈ generatedIdeal (fs.toFinset : Set _) := by
  classical
  let E := 2*d*2^(controlledDepth N d)
  have hall : ∀ g ∈ fs, g.totalDegree ≤ d := by
    induction hvalid with
    | nil => simp
    | @cons v g vs fs hv hvalid ih =>
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hv.1
        · exact ih p hp
  have hF : ∀ f ∈ fs.toFinset, f.totalDegree ≤ d :=
    fun f hf => hall f (List.mem_toFinset.mp hf)
  have htarget : read (constantRow N (d+E) : Vector K _) = observePolynomial (d+E) 1 := by
    rw [constantRow,read_ofFn]
    funext i
    simp [observePolynomial,coeff_one,eq_comm]
  have hrowspan : rowSpan (K := K) ((macaulayRows d E vs).map read) =
      (macaulaySpan (fs.toFinset : Set _) E).map (observePolynomial (d+E)) := by
    rw [macaulayRows_read d E vs fs hvalid,← polynomialRows_span E fs]
    simp only [rowSpan,Submodule.map_span]
    congr 1
    ext x
    simp
  change (spanCheck (macaulayRows d E vs) (constantRow N (d+E))).1 = true ↔ _
  rw [spanCheck_iff,htarget,hrowspan,one_mem_ideal_iff_uniform_macaulay fs.toFinset d hF]
  constructor
  · rintro ⟨p,hp,heq⟩
    have hpdeg : p.totalDegree ≤ d+E :=
      macaulay_span_degree (N := N) (K := K) d E (fs.toFinset : Set (MvPolynomial (Fin N) K)) hF (p := p) hp
    have hp1 : p = 1 := observePolynomial_injective_bounded (d+E) p 1 hpdeg (by simp) heq
    simpa [hp1] using hp
  · intro h
    exact ⟨1,h,rfl⟩

end Mathproof.Problem18MacaulayCorrectness20260930
end
end

-- Module 797/1686: Mathproof.Meta.Problem18UniformMembershipCertificate20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Uniform Macaulay certificates for arbitrary ideal membership, obtained
from actual bounded completion and division, not an assumed membership oracle. -/
noncomputable section
open scoped BigOperators
namespace Mathproof.Problem18UniformMembershipCertificate20260930
open MvPolynomial MonomialOrder
open Mathproof.LibraryBridges.Claude.GroebnerNormalForms_20260908
open Mathproof.Problem18UniformIdealCertificate20260930
open Mathproof.Problem18BoundedGroebnerFoundations20260930
open Mathproof.Problem18BoundedMacaulay20260930
open Mathproof.Problem18BoundedCompletionDegree20260930
open Mathproof.Meta.Problem18BoundedControlledDicksonEnumeration20260930
variable {N : Nat} {K : Type*} [Field K]

theorem mem_ideal_iff_uniform_macaulay
    (F : Finset (MvPolynomial (Fin N) K)) (d : Nat)
    (hF : ∀ f ∈ F, f.totalDegree ≤ d) (p : MvPolynomial (Fin N) K) :
    p ∈ generatedIdeal (F : Set (MvPolynomial (Fin N) K)) ↔
      p ∈ macaulaySpan (F : Set (MvPolynomial (Fin N) K))
        (2*d*2^(controlledDepth N d)+p.totalDegree) := by
  classical
  constructor
  · intro hp
    obtain ⟨G,hG,hdeg,hmac⟩ := exists_uniform_macaulay_groebner F d hF
    let b : Reducer (G : Set (MvPolynomial (Fin N) K)) → MvPolynomial (Fin N) K := fun g => g.val
    have hb : ∀ i, b i ≠ 0 := fun i => i.property.2
    have hu : ∀ i, IsUnit (degLex.leadingCoeff (b i)) := fun i =>
      isUnit_iff_ne_zero.mpr (degLex.leadingCoeff_ne_zero_iff.mpr (hb i))
    obtain ⟨q,r,heq,hq,hr⟩ := degLex.div hu p
    have hrepI : Finsupp.linearCombination _ b q ∈ generatedIdeal (G : Set (MvPolynomial (Fin N) K)) := by
      rw [Finsupp.linearCombination_apply]
      exact Ideal.sum_mem _ (fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span k.property.1))
    have hrI : r ∈ generatedIdeal (G : Set (MvPolynomial (Fin N) K)) := by
      rw [← hG.2,heq] at hp
      simpa using (generatedIdeal (G : Set (MvPolynomial (Fin N) K))).sub_mem hp hrepI
    have hred : IsReduced degLex (G : Set (MvPolynomial (Fin N) K)) r := by
      intro a ha g hg hg0
      exact hr a ha ⟨g,hg,hg0⟩
    have hr0 := reduced_mem_eq_zero_checked degLex (G : Set (MvPolynomial (Fin N) K)) hG.1 r hred hrI
    rw [hr0,add_zero] at heq
    have hcomb : Finsupp.linearCombination _ b q ∈
        macaulaySpan (F : Set (MvPolynomial (Fin N) K))
          (2*d*2^(controlledDepth N d)+p.totalDegree) := by
      rw [Finsupp.linearCombination_apply]
      apply Submodule.sum_mem
      intro k hk
      have hqdeg : (q k).totalDegree ≤ p.totalDegree :=
        (multiplier_totalDegree_le (b k) (q k) (hb k)).trans (degLex_totalDegree_monotone (hq k))
      exact mul_mem_macaulaySpan (F : Set (MvPolynomial (Fin N) K))
        (2*d*2^(controlledDepth N d)) p.totalDegree (q k) (b k) hqdeg (hmac _ k.property.1)
    simpa only [← heq] using hcomb

  · intro hp
    exact macaulaySpan_le_ideal _ _ hp

end Mathproof.Problem18UniformMembershipCertificate20260930
end
end

-- Module 799/1686: Mathproof.Meta.Problem18GeometricEmptinessAlgorithm20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! An executable algebraic-closure feasibility primitive with a uniform
Macaulay bound. Finite-field feasibility is a separate theorem. -/
namespace Mathproof.Problem18GeometricEmptinessAlgorithm20260930
open MvPolynomial
open Mathproof.LibraryBridges.Claude.GroebnerNormalForms_20260908
open Mathproof.Problem18MacaulayAlgorithm20260930
open Mathproof.Problem18MacaulayCorrectness20260930
open Mathproof.Meta.Problem18BoundedControlledDicksonEnumeration20260930
variable {N : Nat} {K : Type*} [Field K]

def geometricFeasible [DecidableEq K] (d : Nat) (vs : List (DenseInput N d K)) : Bool × Nat :=
  let r := unitIdealCheck d vs
  (!r.1,r.2+1)

theorem one_mem_ideal_iff_no_geometric_root
    {L : Type*} [Field L] [Algebra K L] [IsAlgClosed L]
    [DecidableEq K] (fs : List (MvPolynomial (Fin N) K)) :
    (1 : MvPolynomial (Fin N) K) ∈ generatedIdeal (fs.toFinset : Set (MvPolynomial (Fin N) K)) ↔
      ¬ ∃ x : Fin N → L, ∀ f ∈ fs, aeval x f = 0 := by
  classical
  constructor
  · intro h1 ⟨x,hx⟩
    have hxI : x ∈ zeroLocus L (generatedIdeal (fs.toFinset : Set (MvPolynomial (Fin N) K))) := by
      rw [generatedIdeal,zeroLocus_span]
      intro f hf
      exact hx f (List.mem_toFinset.mp hf)
    have hz := hxI 1 h1
    simpa using hz
  · intro hnone
    by_contra h1
    have hne : generatedIdeal (fs.toFinset : Set (MvPolynomial (Fin N) K)) ≠ ⊤ := by
      intro htop
      exact h1 (htop ▸ Submodule.mem_top)
    obtain ⟨M,hmax,hIM⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨x,hMx⟩ := eq_vanishingIdeal_singleton_of_isMaximal L hmax
    apply hnone
    refine ⟨x,?_⟩
    intro f hf
    have hfM := hIM (Ideal.subset_span (List.mem_toFinset.mpr hf))
    rw [hMx] at hfM
    exact (mem_vanishingIdeal_singleton_iff x f).mp hfM

theorem geometricFeasible_correct
    {L : Type*} [Field L] [Algebra K L] [IsAlgClosed L]
    [DecidableEq K] (d : Nat) (vs : List (DenseInput N d K))
    (fs : List (MvPolynomial (Fin N) K))
    (hvalid : List.Forall₂ (ValidDenseInput d) vs fs) :
    (geometricFeasible d vs).1 = true ↔
      ∃ x : Fin N → L, ∀ f ∈ fs, aeval x f = 0 := by
  classical
  change (!(unitIdealCheck d vs).1) = true ↔ _
  rw [Bool.not_eq_true',← Bool.eq_false_eq_not_eq_true,unitIdealCheck_correct d vs fs hvalid,
    one_mem_ideal_iff_no_geometric_root (L := L) fs]
  exact not_not

theorem geometricFeasible_elimination_cost [DecidableEq K]
    (d : Nat) (vs : List (DenseInput N d K)) :
    (geometricFeasible d vs).2 ≤
      let E := 2*d*2^(controlledDepth N d)
      let r := vs.length*(multiplierExponents N E).length
      let c := (d+E+1)^N
      r*c+(2*c+1)*r^2+c+1 := by
  exact Nat.add_le_add_right (unitIdealCheck_cost d vs) 1

end Mathproof.Problem18GeometricEmptinessAlgorithm20260930
end

-- Module 800/1686: Mathproof.Meta.Problem18EffectiveEliminationBackend20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! The effective elimination backend returns actual row certificates. Its execution uses only
finite coefficient arrays and Gaussian elimination; bounded Groebner bases occur in the
completeness proof, not as chosen runtime data. -/
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18EffectiveEliminationBackend20261001
open MvPolynomial MonomialOrder
open Mathproof.LibraryBridges.Claude.GroebnerNormalForms_20260908
open Problem18ArrayElimination20260929 Problem18Elimination20260929
  Problem18EliminationCoordinates20260929
open Problem18MacaulayAlgorithm20260930 Problem18MacaulayCorrectness20260930
  Problem18UniformMembershipCertificate20260930 Problem18BoundedMacaulay20260930
  Problem18DenseMonomialEnumeration20260930 Problem18UniformIdealCertificate20260930
open Mathproof.Meta.Problem18BoundedControlledDicksonEnumeration20260930
open scoped BigOperators
variable {K : Type*} [Field K] [DecidableEq K]

structure CertificateResult (K : Type*) (r : Nat) where
  member : Bool
  coefficients : Vector K r
  fieldOps : Nat

def rowFamily {c : Nat} (rs : List (Vector K c)) : Fin rs.length → Fin c → K :=
  fun i => read rs[i.val]

/-- An actual Boolean test and actual coordinates, with the executed arithmetic counter. -/
def arrayCertificate {c : Nat} (rs : List (Vector K c)) (x : Vector K c) :
    CertificateResult K rs.length :=
  let v := rowFamily rs
  let a := reduceArray (List.finRange c) (Fin.castAdd rs.length) (rows v) (query (read x))
  let s := spanCheck rs x
  ⟨s.1,Vector.ofFn (fun j => -read a.1 (j.natAdd c)),s.2+a.2+rs.length⟩

theorem rowFamily_range {c : Nat} (rs : List (Vector K c)) :
    Set.range (rowFamily rs) = {v | v ∈ rs.map read} := by
  ext v
  simp only [Set.mem_range,Set.mem_setOf_eq,List.mem_map,rowFamily]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨rs[i.val],List.getElem_mem i.isLt,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
    exact ⟨⟨i,hi⟩,rfl⟩

theorem arrayCertificate_member {c : Nat} (rs : List (Vector K c)) (x : Vector K c) :
    (arrayCertificate rs x).member=true ↔ read x∈rowSpan (K:=K) (rs.map read) :=
  spanCheck_iff rs x

theorem arrayCertificate_coefficients {c : Nat} (rs : List (Vector K c)) (x : Vector K c)
    (h : (arrayCertificate rs x).member=true) :
    ∑ j : Fin rs.length, read (arrayCertificate rs x).coefficients j • rowFamily rs j = read x := by
  have hx := (arrayCertificate_member rs x).mp h
  have hc := coordinates_solution (rowFamily rs) (read x) (by
    simpa only [rowFamily_range,rowSpan] using hx)
  exact hc

theorem arrayCertificate_cost {c : Nat} (rs : List (Vector K c)) (x : Vector K c) :
    (arrayCertificate rs x).fieldOps ≤
      2*rs.length*c+(4*c+2*rs.length+2)*rs.length^2+c+rs.length := by
  have hs := spanCheck_cost_le rs x
  have ha := reduceArray_cost_le (List.finRange c) (Fin.castAdd rs.length)
    (rows (rowFamily rs)) (query (read x))
  simp only [rows,List.length_map,List.length_finRange] at ha
  change (spanCheck rs x).2+_+rs.length≤_
  dsimp only [rows]
  nlinarith

/-- All numbers below are computable functions of format alone. -/
def completionDepth (N d : Nat) : Nat := controlledDepth N d

def certificateDegree (N d t : Nat) : Nat := 2*d*2^(completionDepth N d)+t

def targetRow {N : Nat} (t B : Nat) (v : DenseInput N t K) : DenseInput N B K :=
  Vector.ofFn fun i => inputCoefficient t v ((boundedExponents N B)[i.val])

def membershipCertificate {N : Nat} (d t : Nat) (vs : List (DenseInput N d K))
    (p : DenseInput N t K) :
    CertificateResult K (macaulayRows d (certificateDegree N d t) vs).length :=
  arrayCertificate (macaulayRows d (certificateDegree N d t) vs)
    (targetRow t (d+certificateDegree N d t) p)

theorem targetRow_correct {N : Nat} (t B : Nat) (v : DenseInput N t K)
    (p : MvPolynomial (Fin N) K) (hv : ValidDenseInput t v p) :
    read (targetRow t B v) = observePolynomial B p := by
  ext i
  simpa only [targetRow,read_ofFn,observePolynomial,LinearMap.coe_mk,AddHom.coe_mk] using
    inputCoefficient_correct t v p hv ((boundedExponents N B)[i.val])

theorem valid_family_degrees {N : Nat} (d : Nat) (vs : List (DenseInput N d K))
    (fs : List (MvPolynomial (Fin N) K)) (hv : List.Forall₂ (ValidDenseInput d) vs fs) :
    ∀ f∈fs.toFinset, f.totalDegree≤d := by
  have h : ∀ f∈fs, f.totalDegree≤d := by
    induction hv with
    | nil => simp
    | @cons v f vs fs hv hs ih =>
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact hv.1
      · exact ih g hg
  exact fun f hf => h f (List.mem_toFinset.mp hf)

theorem membershipCertificate_correct {N : Nat} (d t : Nat)
    (vs : List (DenseInput N d K)) (fs : List (MvPolynomial (Fin N) K))
    (hv : List.Forall₂ (ValidDenseInput d) vs fs)
    (v : DenseInput N t K) (p : MvPolynomial (Fin N) K) (hp : ValidDenseInput t v p) :
    (membershipCertificate d t vs v).member=true ↔
      p∈generatedIdeal (fs.toFinset : Set _) := by
  classical
  let E := certificateDegree N d t
  have hF := valid_family_degrees d vs fs hv
  have hspan : rowSpan (K:=K) ((macaulayRows d E vs).map read)=
      (macaulaySpan (fs.toFinset : Set _) E).map (observePolynomial (d+E)) := by
    rw [macaulayRows_read d E vs fs hv,← polynomialRows_span E fs]
    simp only [rowSpan,Submodule.map_span]
    congr 1
    ext x
    simp
  have ht : p.totalDegree≤d+E := by
    have hpt:=hp.1
    dsimp [E,certificateDegree]
    omega
  change (arrayCertificate _ _).member=true ↔ _
  rw [arrayCertificate_member,targetRow_correct t (d+E) v p hp,hspan]
  constructor
  · rintro ⟨q,hq,heq⟩
    have hqdeg : q.totalDegree≤d+E :=
      macaulay_span_degree (N:=N) (K:=K) d E
        (fs.toFinset : Set (MvPolynomial (Fin N) K)) hF (p:=q) hq
    have hqp := observePolynomial_injective_bounded (d+E) q p hqdeg ht heq
    exact hqp ▸ macaulaySpan_le_ideal (N:=N) (K:=K)
      (fs.toFinset : Set (MvPolynomial (Fin N) K)) E hq
  · intro h
    have hc := (mem_ideal_iff_uniform_macaulay fs.toFinset d hF p).mp h
    have hEt : 2*d*2^(controlledDepth N d)+p.totalDegree≤E := by
      have hpt:=hp.1
      dsimp [E,certificateDegree,completionDepth]
      omega
    exact ⟨p,macaulaySpan_mono hEt hc,rfl⟩

theorem polynomialRow_mem {N : Nat} (E : Nat)
    (fs : List (MvPolynomial (Fin N) K)) (i : Nat) :
    (polynomialRows E fs).getD i 0 ∈ macaulaySpan (fs.toFinset : Set _) E := by
  by_cases hi : i<(polynomialRows E fs).length
  · rw [List.getD_eq_getElem _ _ hi,← polynomialRows_span]
    exact mem_rowSpan _ _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi)]
    exact Submodule.zero_mem _

theorem polynomialRows_observation {N : Nat} (d E : Nat)
    (vs : List (DenseInput N d K)) (fs : List (MvPolynomial (Fin N) K))
    (hv : List.Forall₂ (ValidDenseInput d) vs fs)
    (i : Fin (macaulayRows d E vs).length) :
    rowFamily (macaulayRows d E vs) i =
      observePolynomial (d+E) ((polynomialRows E fs).getD i.val 0) := by
  have h := congrArg (fun l : List (Fin (boundedExponents N (d+E)).length → K) =>
    l.getD i.val 0) (macaulayRows_read d E vs fs hv)
  rw [List.getD_eq_getElem _ _ (by simpa using i.isLt),List.getElem_map] at h
  have hz : observePolynomial (d+E) (0 : MvPolynomial (Fin N) K)=0 := map_zero _
  rw [← hz,List.getD_map] at h
  exact h

/-- A unit target is encoded directly, with no polynomial object in execution. -/
def unitTarget (N : Nat) : DenseInput N 0 K := constantRow N 0

theorem unitTarget_valid (N : Nat) :
    ValidDenseInput 0 (unitTarget N : DenseInput N 0 K) 1 := by
  constructor
  · simp
  · intro i
    simp [unitTarget,constantRow,coeff_one,eq_comm]

/-- Concrete Nullstellensatz certificate search for arbitrary input systems. -/
def nullstellensatzCertificate {N : Nat} (d : Nat) (vs : List (DenseInput N d K)) :=
  membershipCertificate d 0 vs (unitTarget N)

theorem nullstellensatzCertificate_correct {N : Nat} (d : Nat)
    (vs : List (DenseInput N d K)) (fs : List (MvPolynomial (Fin N) K))
    (hv : List.Forall₂ (ValidDenseInput d) vs fs)
    {L : Type*} [Field L] [Algebra K L] [IsAlgClosed L] :
    (nullstellensatzCertificate d vs).member=true ↔
      ¬∃ x : Fin N→L, ∀ f∈fs, aeval x f=0 := by
  rw [nullstellensatzCertificate,membershipCertificate_correct d 0 vs fs hv
    (unitTarget N) 1 (unitTarget_valid N)]
  exact Problem18GeometricEmptinessAlgorithm20260930.one_mem_ideal_iff_no_geometric_root fs

end Mathproof.Problem18EffectiveEliminationBackend20261001
end

-- Module 813/1686: Mathproof.Meta.Problem18Claude.Problem18ComponentBounds20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Item 5, Theorem A: the function-field Groebner degree bound

Let `A` be a domain (in the application `A = L[u]`, the coordinate ring of a linear
projection) and let `G` be a finite family in `A[x_1, ..., x_m]` of `x`-degree at most `e`.
Suppose that every minimal prime `P` over `G` with `P ∩ A = 0` is algebraic over `A`.
Then the sizes of `A`-linearly independent families in the quotients `A[x]/P`, summed over
any finite set of such minimal primes, are at most the coefficient-independent constant
`fiberBound m e` of `finite_geometric_quotient_uniform_finrank`.

The proof extends coefficients to `K = Frac A`. The extended system is zero-dimensional;
the certified uniform Groebner bound applies to it over the field `K`, and the Chinese
remainder theorem distributes the bound over its maximal ideals.
-/

namespace Mathproof.Problem18ComponentBounds20261001

open MvPolynomial

/-- The coefficient-independent constant of the certified uniform finite-quotient bound. -/
def fiberBound (m e : Nat) : Nat :=
  (e * 2 ^ Mathproof.Meta.Problem18BoundedControlledDicksonEnumeration20260930.controlledDepth m e) ^ m

/-- A quotient whose primes over the ideal are maximal has Krull dimension zero. -/
theorem krullDimLE_zero_quotient {R : Type*} [CommRing R] (J : Ideal R)
    (hdim : ∀ Q : Ideal R, Q.IsPrime → J ≤ Q → Q.IsMaximal) : Ring.KrullDimLE 0 (R ⧸ J) := by
  refine Ring.KrullDimLE.mk₀ fun I hI => ?_
  haveI := hI
  have hc : (I.comap (Ideal.Quotient.mk J)).IsMaximal := by
    apply hdim _ inferInstance
    intro x hx
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact I.zero_mem
  have hmap := Ideal.map_comap_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective I
  rcases Ideal.map_eq_top_or_isMaximal_of_surjective (Ideal.Quotient.mk J)
      Ideal.Quotient.mk_surjective hc with h | h
  · rw [hmap] at h
    exact absurd h hI.ne_top
  · rwa [hmap] at h

/-- The certified uniform bound, for a system over a field all of whose primes are maximal. -/
theorem finite_and_finrank_le {K : Type*} [Field K] {m : Nat}
    (G : Finset (MvPolynomial (Fin m) K)) (e : Nat) (hG : ∀ g ∈ G, g.totalDegree ≤ e)
    (hdim : ∀ Q : Ideal (MvPolynomial (Fin m) K), Q.IsPrime →
      Ideal.span (G : Set (MvPolynomial (Fin m) K)) ≤ Q → Q.IsMaximal) :
    Module.Finite K (MvPolynomial (Fin m) K ⧸ Ideal.span (G : Set (MvPolynomial (Fin m) K))) ∧
    Module.finrank K (MvPolynomial (Fin m) K ⧸ Ideal.span (G : Set (MvPolynomial (Fin m) K)))
      ≤ fiberBound m e := by
  classical
  have key : Module.Finite K (MvPolynomial (Fin m) K ⧸
        Mathproof.LibraryBridges.Claude.GroebnerNormalForms_20260908.generatedIdeal
          (G : Set (MvPolynomial (Fin m) K))) ∧
      Module.finrank K (MvPolynomial (Fin m) K ⧸
        Mathproof.LibraryBridges.Claude.GroebnerNormalForms_20260908.generatedIdeal
          (G : Set (MvPolynomial (Fin m) K))) ≤ fiberBound m e := by
    haveI : Ring.KrullDimLE 0 (MvPolynomial (Fin m) K ⧸
        Mathproof.LibraryBridges.Claude.GroebnerNormalForms_20260908.generatedIdeal
          (G : Set (MvPolynomial (Fin m) K))) :=
      krullDimLE_zero_quotient _ hdim
    haveI : Algebra.FiniteType K (MvPolynomial (Fin m) K ⧸
        Mathproof.LibraryBridges.Claude.GroebnerNormalForms_20260908.generatedIdeal
          (G : Set (MvPolynomial (Fin m) K))) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K _) (Ideal.Quotient.mkₐ_surjective K _)
    haveI hfin : Module.Finite K (MvPolynomial (Fin m) K ⧸
        Mathproof.LibraryBridges.Claude.GroebnerNormalForms_20260908.generatedIdeal
          (G : Set (MvPolynomial (Fin m) K))) :=
      (Module.finite_iff_krullDimLE_zero K _).mpr inferInstance
    refine ⟨hfin, ?_⟩
    have hloc :=
      Mathproof.Problem18BoundedGeometricDescent20260930.finite_geometric_locus_of_finiteDimensional
        (K := K) (L := AlgebraicClosure K) (σ := Fin m)
        (Mathproof.LibraryBridges.Claude.GroebnerNormalForms_20260908.generatedIdeal
          (G : Set (MvPolynomial (Fin m) K)))
    exact Mathproof.Problem18BoundedGeometricDimension20260930.finite_geometric_quotient_uniform_finrank
      (L := AlgebraicClosure K) G e hG hloc
  exact key

/-- Chinese remainder: distinct maximal ideals over `J` share the dimension of `R ⧸ J`. -/
theorem sum_finrank_le_of_maximal {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    (J : Ideal R) [Module.Finite K (R ⧸ J)] (T : Finset (Ideal R))
    (hT : ∀ Q ∈ T, Q.IsMaximal ∧ J ≤ Q) :
    (∀ Q ∈ T, Module.Finite K (R ⧸ Q)) ∧
    ∑ Q ∈ T, Module.finrank K (R ⧸ Q) ≤ Module.finrank K (R ⧸ J) := by
  classical
  have hfinQ : ∀ Q ∈ T, Module.Finite K (R ⧸ Q) := fun Q hQ =>
    Module.Finite.of_surjective (Ideal.Quotient.factorₐ K (hT Q hQ).2).toLinearMap
      (Ideal.Quotient.factor_surjective (hT Q hQ).2)
  refine ⟨hfinQ, ?_⟩
  let I : T → Ideal R := fun Q => Q.1
  have hcop : Pairwise fun a b => IsCoprime (I a) (I b) := by
    intro a b hab
    haveI := (hT a.1 a.2).1
    haveI := (hT b.1 b.2).1
    exact Ideal.isCoprime_of_isMaximal (fun h => hab (Subtype.ext h))
  let g : (R ⧸ J) →ₗ[K] ((Q : T) → R ⧸ I Q) :=
    LinearMap.pi fun Q => (Ideal.Quotient.factorₐ K (hT Q.1 Q.2).2).toLinearMap
  have hg : Function.Surjective g := by
    intro x
    obtain ⟨r, hr⟩ := Ideal.pi_quotient_surjective hcop x
    refine ⟨Ideal.Quotient.mk J r, ?_⟩
    funext Q
    exact (Ideal.Quotient.factor_mk (hT Q.1 Q.2).2 r).trans (hr Q)
  haveI : ∀ Q : T, Module.Finite K (R ⧸ I Q) := fun Q => hfinQ Q.1 Q.2
  have h1 := LinearMap.finrank_le_finrank_of_surjective hg
  rw [Module.finrank_pi_fintype] at h1
  rw [← Finset.sum_coe_sort T]
  exact h1

/-- An algebra quotient of a polynomial ring is integral once the variables are. -/
theorem quotient_isIntegral_of_X {K : Type*} [Field K] {m : Nat}
    (Q : Ideal (MvPolynomial (Fin m) K))
    (hX : ∀ i, IsIntegral K (Ideal.Quotient.mk Q (X i : MvPolynomial (Fin m) K))) :
    Algebra.IsIntegral K (MvPolynomial (Fin m) K ⧸ Q) := by
  constructor
  intro y
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
  induction f using MvPolynomial.induction_on with
  | C a =>
    show IsIntegral K (algebraMap K (MvPolynomial (Fin m) K ⧸ Q) a)
    exact isIntegral_algebraMap
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    rw [map_mul]
    exact hp.mul (hX i)

/-- Independence of a finite family over `A`, written with `algebraMap` multiplication. -/
def AlgIndep (A : Type*) {S : Type*} [CommRing A] [CommRing S] [Algebra A S] {t : ℕ}
    (f : Fin t → S) : Prop :=
  ∀ c : Fin t → A, ∑ i, algebraMap A S (c i) * f i = 0 → ∀ i, c i = 0

/-- Independence transfers along injective algebra maps. -/
theorem AlgIndep.map {A S T : Type*} [CommRing A] [CommRing S] [CommRing T] [Algebra A S]
    [Algebra A T] (φ : S →ₐ[A] T) (hφ : Function.Injective φ) {t : ℕ} {f : Fin t → S}
    (hf : AlgIndep A f) : AlgIndep A (fun k => φ (f k)) := by
  intro c hc
  apply hf c
  apply hφ
  rw [map_sum, map_zero]
  simpa only [map_mul, AlgHom.commutes] using hc

section Domain

variable {A : Type*} [CommRing A] [IsDomain A] {m : Nat}

/-- A prime of the extended ring meets the constants of `A` trivially. -/
theorem comap_C_comap_eq_bot (Q : Ideal (MvPolynomial (Fin m) (FractionRing A))) (hQ : Q ≠ ⊤) :
    (Q.comap (MvPolynomial.map (algebraMap A (FractionRing A)))).comap
      (C : A →+* MvPolynomial (Fin m) A) = ⊥ := by
  rw [eq_bot_iff]
  intro a ha
  rw [Ideal.mem_comap, Ideal.mem_comap, MvPolynomial.map_C] at ha
  rw [Ideal.mem_bot]
  by_contra hne
  have hu : IsUnit (C (algebraMap A (FractionRing A) a) : MvPolynomial (Fin m) (FractionRing A)) :=
    (isUnit_iff_ne_zero.mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).mpr hne)).map C
  exact hQ (Ideal.eq_top_of_isUnit_mem (I := Q) ha hu)

/-- Algebraicity of a variable over `A` modulo `P` gives algebraicity over `Frac A`
modulo any prime of the extended ring lying over `P`. -/
theorem isAlgebraic_X_of_le (P : Ideal (MvPolynomial (Fin m) A))
    (Q : Ideal (MvPolynomial (Fin m) (FractionRing A)))
    (hPQ : P ≤ Q.comap (MvPolynomial.map (algebraMap A (FractionRing A)))) (i : Fin m)
    (hi : IsAlgebraic A (Ideal.Quotient.mk P (X i : MvPolynomial (Fin m) A))) :
    IsAlgebraic (FractionRing A)
      (Ideal.Quotient.mk Q (X i : MvPolynomial (Fin m) (FractionRing A))) := by
  obtain ⟨p, hp0, hp⟩ := hi
  refine ⟨p.map (algebraMap A (FractionRing A)),
    (Polynomial.map_ne_zero_iff (IsFractionRing.injective A (FractionRing A))).mpr hp0, ?_⟩
  have hcomp : (Ideal.quotientMap Q (MvPolynomial.map (algebraMap A (FractionRing A))) hPQ).comp
      (algebraMap A (MvPolynomial (Fin m) A ⧸ P)) =
      (algebraMap (FractionRing A) (MvPolynomial (Fin m) (FractionRing A) ⧸ Q)).comp
        (algebraMap A (FractionRing A)) := by
    ext a
    rw [RingHom.comp_apply, RingHom.comp_apply, Ideal.quotientMap_algebraMap,
      MvPolynomial.algebraMap_eq, MvPolynomial.map_C]
    rfl
  have hX : Ideal.quotientMap Q (MvPolynomial.map (algebraMap A (FractionRing A))) hPQ
      (Ideal.Quotient.mk P (X i)) = Ideal.Quotient.mk Q (X i) := by
    rw [Ideal.quotientMap_mk, MvPolynomial.map_X]
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← hcomp, ← hX, ← Polynomial.hom_eval₂,
    ← Polynomial.aeval_def, hp, map_zero]

set_option backward.isDefEq.respectTransparency false in
/-- Independence over `A` in `A[x]/P` survives extension to `Frac A` when the extended
prime lies exactly over `P`. -/
theorem linearIndependent_quotientMap (P : Ideal (MvPolynomial (Fin m) A))
    (Q : Ideal (MvPolynomial (Fin m) (FractionRing A)))
    (hPQ : P ≤ Q.comap (MvPolynomial.map (algebraMap A (FractionRing A))))
    (hQP : Q.comap (MvPolynomial.map (algebraMap A (FractionRing A))) ≤ P)
    {t : ℕ} (f : Fin t → MvPolynomial (Fin m) A ⧸ P) (hf : AlgIndep A f) :
    LinearIndependent (FractionRing A)
      (fun i => Ideal.quotientMap Q (MvPolynomial.map (algebraMap A (FractionRing A))) hPQ (f i)) := by
  set ρ := Ideal.quotientMap Q (MvPolynomial.map (algebraMap A (FractionRing A))) hPQ with hρ
  have hρinj : Function.Injective ρ := Ideal.quotientMap_injective' hQP
  have hcomp : ∀ a : A, ρ (algebraMap A (MvPolynomial (Fin m) A ⧸ P) a) =
      algebraMap (FractionRing A) (MvPolynomial (Fin m) (FractionRing A) ⧸ Q)
        (algebraMap A (FractionRing A) a) := by
    intro a
    rw [hρ, Ideal.quotientMap_algebraMap, MvPolynomial.algebraMap_eq, MvPolynomial.map_C]
    rfl
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  try dsimp only at hc
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A) c
  have hb' : ∀ j, ∃ y : A, algebraMap A (FractionRing A) y = (b : A) • c j :=
    fun j => RingHom.mem_rangeS.mp (hb j)
  choose a ha using hb'
  have hterm : ∀ j, ρ (algebraMap A (MvPolynomial (Fin m) A ⧸ P) (a j) * f j) =
      algebraMap (FractionRing A) (MvPolynomial (Fin m) (FractionRing A) ⧸ Q)
        (algebraMap A (FractionRing A) (b : A)) * (c j • ρ (f j)) := by
    intro j
    have e2 : c j • ρ (f j) =
        algebraMap (FractionRing A) (MvPolynomial (Fin m) (FractionRing A) ⧸ Q) (c j) * ρ (f j) := by
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (ρ (f j))
      rw [← hy]
      have h1 : c j • Ideal.Quotient.mk Q y = Ideal.Quotient.mk Q (c j • y) :=
        (Submodule.Quotient.mk_smul Q (c j) y).symm
      rw [h1, MvPolynomial.smul_eq_C_mul, map_mul]
      rfl
    have e3 : (b : A) • c j = algebraMap A (FractionRing A) (b : A) * c j :=
      Algebra.smul_def _ _
    rw [e2, map_mul, hcomp, ha j, e3, map_mul, mul_assoc]
  have hsum : ρ (∑ j, algebraMap A (MvPolynomial (Fin m) A ⧸ P) (a j) * f j) = 0 := by
    set_option synthInstance.maxHeartbeats 160000 in
      rw [map_sum, Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.mul_sum, hc, mul_zero]
  have hsum0 : ∑ j, algebraMap A (MvPolynomial (Fin m) A ⧸ P) (a j) * f j = 0 :=
    hρinj (by rw [hsum, map_zero])
  have hai : a i = 0 := hf a hsum0 i
  have hzero : (b : A) • c i = 0 := by rw [← ha i, hai, map_zero]
  have hzero' : algebraMap A (FractionRing A) (b : A) * c i = 0 :=
    (Algebra.smul_def (b : A) (c i)).symm.trans hzero
  exact (mul_eq_zero.mp hzero').resolve_left
    ((map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).mpr
      (nonZeroDivisors.ne_zero b.2))

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- **Theorem A (function-field Groebner degree).** Let `G ⊆ A[x_1..x_m]` have `x`-degree at
most `e`, and let every minimal prime `P` of `⟨G⟩` with `P ∩ A = 0` be algebraic over `A`.
For any finite set `S` of such minimal primes, and any sizes `t P` of `A`-linearly independent
families in `A[x]/P`, the total is at most `fiberBound m e`. -/
theorem rank_sum_le_fiberBound
    (G : Finset (MvPolynomial (Fin m) A)) (e : Nat) (hG : ∀ g ∈ G, g.totalDegree ≤ e)
    (halg : ∀ P ∈ (Ideal.span (G : Set (MvPolynomial (Fin m) A))).minimalPrimes,
      P.comap (C : A →+* MvPolynomial (Fin m) A) = ⊥ →
        ∀ i : Fin m, IsAlgebraic A (Ideal.Quotient.mk P (X i : MvPolynomial (Fin m) A)))
    (S : Finset (Ideal (MvPolynomial (Fin m) A)))
    (hS : ∀ P ∈ S, P ∈ (Ideal.span (G : Set (MvPolynomial (Fin m) A))).minimalPrimes ∧
      P.comap (C : A →+* MvPolynomial (Fin m) A) = ⊥)
    (t : Ideal (MvPolynomial (Fin m) A) → ℕ)
    (ht : ∀ P ∈ S, ∃ f : Fin (t P) → MvPolynomial (Fin m) A ⧸ P, AlgIndep A f) :
    ∑ P ∈ S, t P ≤ fiberBound m e := by
  classical
  set φ : MvPolynomial (Fin m) A →+* MvPolynomial (Fin m) (FractionRing A) :=
    MvPolynomial.map (algebraMap A (FractionRing A)) with hφ
  have hJ' : Ideal.span ((G.image φ : Finset _) : Set (MvPolynomial (Fin m) (FractionRing A))) =
      (Ideal.span (G : Set (MvPolynomial (Fin m) A))).map φ := by
    rw [Ideal.map_span, Finset.coe_image]
  have hdeg : ∀ g ∈ G.image φ, g.totalDegree ≤ e := by
    intro g hg
    rw [Finset.mem_image] at hg
    obtain ⟨g0, hg0, rfl⟩ := hg
    have hsame : (φ g0).totalDegree = g0.totalDegree := by
      rw [hφ]
      unfold MvPolynomial.totalDegree
      rw [MvPolynomial.support_map_of_injective _ (IsFractionRing.injective A (FractionRing A))]
    rw [hsame]
    exact hG g0 hg0
  have hdim : ∀ Q : Ideal (MvPolynomial (Fin m) (FractionRing A)), Q.IsPrime →
      Ideal.span ((G.image φ : Finset _) : Set (MvPolynomial (Fin m) (FractionRing A))) ≤ Q →
        Q.IsMaximal := by
    intro Q hQ hJQ
    haveI := hQ
    rw [hJ', Ideal.map_le_iff_le_comap] at hJQ
    obtain ⟨P, hPmin, hPle⟩ := Ideal.exists_minimalPrimes_le hJQ
    have hbot : P.comap (C : A →+* MvPolynomial (Fin m) A) = ⊥ :=
      le_bot_iff.mp ((Ideal.comap_mono hPle).trans (comap_C_comap_eq_bot Q hQ.ne_top).le)
    haveI : Algebra.IsIntegral (FractionRing A) (MvPolynomial (Fin m) (FractionRing A) ⧸ Q) :=
      quotient_isIntegral_of_X Q fun i =>
        isAlgebraic_iff_isIntegral.mp (isAlgebraic_X_of_le P Q hPle i (halg P hPmin hbot i))
    exact Ideal.Quotient.maximal_of_isField Q
      (isField_of_isIntegral_of_isField' (R := FractionRing A)
        (S := MvPolynomial (Fin m) (FractionRing A) ⧸ Q) (Field.toIsField _))
  obtain ⟨hfinJ, hbound⟩ := finite_and_finrank_le (G.image φ) e hdeg hdim
  haveI : IsLocalization (Submonoid.map (C : A →+* MvPolynomial (Fin m) A) (nonZeroDivisors A))
      (MvPolynomial (Fin m) (FractionRing A)) :=
    MvPolynomial.isLocalization (σ := Fin m) (nonZeroDivisors A) (FractionRing A)
  have hQP : ∀ P ∈ S, (P.map φ).IsPrime ∧ (P.map φ).comap φ = P := by
    intro P hP
    obtain ⟨hPmin, hbot⟩ := hS P hP
    have hPprime : P.IsPrime := hPmin.1.1
    have hdisj : Disjoint ((Submonoid.map (C : A →+* MvPolynomial (Fin m) A) (nonZeroDivisors A) :
        Submonoid (MvPolynomial (Fin m) A)) : Set (MvPolynomial (Fin m) A))
        (P : Set (MvPolynomial (Fin m) A)) := by
      rw [Set.disjoint_left]
      rintro x ⟨a, ha, rfl⟩ hx
      have ha' : a ∈ P.comap (C : A →+* MvPolynomial (Fin m) A) := hx
      rw [hbot, Ideal.mem_bot] at ha'
      exact nonZeroDivisors.ne_zero ha ha'
    exact ⟨IsLocalization.isPrime_of_isPrime_disjoint
        (Submonoid.map (C : A →+* MvPolynomial (Fin m) A) (nonZeroDivisors A))
        (MvPolynomial (Fin m) (FractionRing A)) P hPprime hdisj,
      IsLocalization.under_map_of_isPrime_disjoint
        (Submonoid.map (C : A →+* MvPolynomial (Fin m) A) (nonZeroDivisors A))
        (MvPolynomial (Fin m) (FractionRing A)) hPprime hdisj⟩
  have hle : ∀ P ∈ S, Ideal.span ((G.image φ : Finset _) :
      Set (MvPolynomial (Fin m) (FractionRing A))) ≤ P.map φ := by
    intro P hP
    rw [hJ']
    exact Ideal.map_mono (hS P hP).1.1.2
  have hmax : ∀ P ∈ S, (P.map φ).IsMaximal := fun P hP =>
    hdim _ (hQP P hP).1 (hle P hP)
  haveI := hfinJ
  obtain ⟨hfinQ, hcrt⟩ := sum_finrank_le_of_maximal (K := FractionRing A)
    (Ideal.span ((G.image φ : Finset _) : Set (MvPolynomial (Fin m) (FractionRing A))))
    (S.image fun P => P.map φ) (by
      intro Q hQ
      rw [Finset.mem_image] at hQ
      obtain ⟨P, hP, rfl⟩ := hQ
      exact ⟨hmax P hP, hle P hP⟩)
  have hinj : ∀ P ∈ S, ∀ P' ∈ S, P.map φ = P'.map φ → P = P' := by
    intro P hP P' hP' h
    rw [← (hQP P hP).2, ← (hQP P' hP').2, h]
  rw [Finset.sum_image hinj] at hcrt
  refine le_trans ?_ (hcrt.trans hbound)
  apply Finset.sum_le_sum
  intro P hP
  obtain ⟨f, hf⟩ := ht P hP
  haveI := hfinQ (P.map φ) (Finset.mem_image_of_mem _ hP)
  have hli := linearIndependent_quotientMap P (P.map φ) Ideal.le_comap_map (hQP P hP).2.le f hf
  simpa using hli.fintype_card_le_finrank

end Domain

section Rabinowitsch

variable {A : Type*} [CommRing A] [IsDomain A] {m : Nat}

/-- The Rabinowitsch equation `z * h - 1`, with the new variable `z = X 0`. -/
noncomputable def rabEq (h : MvPolynomial (Fin m) A) : MvPolynomial (Fin (m+1)) A :=
  X 0 * rename Fin.succ h - 1

/-- Modulo `z h - 1`, a power of `h` clears `z` from every polynomial. -/
theorem rab_normal_form (h : MvPolynomial (Fin m) A) (f : MvPolynomial (Fin (m+1)) A) :
    ∃ (k : ℕ) (g : MvPolynomial (Fin m) A),
      rename Fin.succ h ^ k * f - rename Fin.succ g ∈ Ideal.span {rabEq h} := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, by simp⟩
  | add p q hp hq =>
    obtain ⟨k1, g1, h1⟩ := hp
    obtain ⟨k2, g2, h2⟩ := hq
    refine ⟨k1 + k2, h ^ k2 * g1 + h ^ k1 * g2, ?_⟩
    have hid : rename Fin.succ h ^ (k1 + k2) * (p + q) -
          rename Fin.succ (h ^ k2 * g1 + h ^ k1 * g2) =
        rename Fin.succ h ^ k2 * (rename Fin.succ h ^ k1 * p - rename Fin.succ g1) +
        rename Fin.succ h ^ k1 * (rename Fin.succ h ^ k2 * q - rename Fin.succ g2) := by
      simp only [map_add, map_mul, map_pow]
      ring
    rw [hid]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h2)
  | mul_X p i hp =>
    obtain ⟨k, g, hg⟩ := hp
    cases i using Fin.cases with
    | zero =>
      refine ⟨k + 1, g, ?_⟩
      have hid : rename Fin.succ h ^ (k + 1) * (p * X 0) - rename Fin.succ g =
          rename Fin.succ h ^ k * p * rabEq h +
            (rename Fin.succ h ^ k * p - rename Fin.succ g) := by
        simp only [rabEq]
        ring
      rw [hid]
      exact Ideal.add_mem _
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))) hg
    | succ j =>
      refine ⟨k, g * X j, ?_⟩
      have hid : rename Fin.succ h ^ k * (p * X j.succ) - rename Fin.succ (g * X j) =
          (rename Fin.succ h ^ k * p - rename Fin.succ g) * X j.succ := by
        rw [map_mul, rename_X]
        ring
      rw [hid]
      exact Ideal.mul_mem_right _ _ hg

theorem rename_h_not_mem {h : MvPolynomial (Fin m) A} {Q : Ideal (MvPolynomial (Fin (m+1)) A)}
    (hQ : Q.IsPrime) (hrab : rabEq h ∈ Q) : rename Fin.succ h ∉ Q := by
  intro hmem
  apply hQ.ne_top
  rw [Ideal.eq_top_iff_one]
  have h1 : X 0 * rename Fin.succ h ∈ Q := Q.mul_mem_left _ hmem
  have h2 : (1 : MvPolynomial (Fin (m+1)) A) = X 0 * rename Fin.succ h - rabEq h := by
    simp [rabEq]
  rw [h2]
  exact Q.sub_mem h1 hrab

/-- Primes containing `z h - 1` are ordered by their contractions. -/
theorem rab_le_of_comap_le {h : MvPolynomial (Fin m) A}
    {Q Q' : Ideal (MvPolynomial (Fin (m+1)) A)}
    (hQ' : Q'.IsPrime) (hrab : rabEq h ∈ Q) (hrab' : rabEq h ∈ Q')
    (hle : Q.comap (rename Fin.succ : MvPolynomial (Fin m) A →ₐ[A] _) ≤
      Q'.comap (rename Fin.succ : MvPolynomial (Fin m) A →ₐ[A] _)) : Q ≤ Q' := by
  intro f hf
  obtain ⟨k, g, hg⟩ := rab_normal_form h f
  have hspanQ : Ideal.span {rabEq h} ≤ Q := (Ideal.span_singleton_le_iff_mem _).mpr hrab
  have hspanQ' : Ideal.span {rabEq h} ≤ Q' := (Ideal.span_singleton_le_iff_mem _).mpr hrab'
  have hgQ : rename Fin.succ g ∈ Q := by
    have hx := Q.sub_mem (Q.mul_mem_left (rename Fin.succ h ^ k) hf) (hspanQ hg)
    rwa [sub_sub_cancel] at hx
  have hgQ' : rename Fin.succ g ∈ Q' := @hle g hgQ
  have hfQ' : rename Fin.succ h ^ k * f ∈ Q' := by
    have hx := Q'.add_mem (hspanQ' hg) hgQ'
    rwa [sub_add_cancel] at hx
  rcases hQ'.mem_or_mem hfQ' with hpow | hf'
  · exact absurd (hQ'.mem_of_pow_mem k hpow) (rename_h_not_mem hQ' hrab')
  · exact hf'

/-- Every prime avoiding `h` lifts to a prime containing `z h - 1`. -/
theorem exists_rab_prime (h : MvPolynomial (Fin m) A) (P : Ideal (MvPolynomial (Fin m) A))
    (hP : P.IsPrime) (hh : h ∉ P) :
    ∃ Q : Ideal (MvPolynomial (Fin (m+1)) A), Q.IsPrime ∧ rabEq h ∈ Q ∧
      Q.comap (rename Fin.succ : MvPolynomial (Fin m) A →ₐ[A] _) = P := by
  haveI := hP
  set hb : FractionRing (MvPolynomial (Fin m) A ⧸ P) :=
    algebraMap (MvPolynomial (Fin m) A ⧸ P) (FractionRing (MvPolynomial (Fin m) A ⧸ P))
      (Ideal.Quotient.mk P h) with hhb
  set ψ : MvPolynomial (Fin (m+1)) A →+* FractionRing (MvPolynomial (Fin m) A ⧸ P) :=
    MvPolynomial.eval₂Hom
      (((algebraMap (MvPolynomial (Fin m) A ⧸ P) (FractionRing (MvPolynomial (Fin m) A ⧸ P))).comp
        (Ideal.Quotient.mk P)).comp C)
      (Fin.cons hb⁻¹ fun j => algebraMap (MvPolynomial (Fin m) A ⧸ P)
        (FractionRing (MvPolynomial (Fin m) A ⧸ P)) (Ideal.Quotient.mk P (X j))) with hψ
  have hcomp : ∀ f : MvPolynomial (Fin m) A, ψ (rename Fin.succ f) =
      algebraMap (MvPolynomial (Fin m) A ⧸ P) (FractionRing (MvPolynomial (Fin m) A ⧸ P))
        (Ideal.Quotient.mk P f) := by
    intro f
    have hext : ψ.comp (rename Fin.succ : MvPolynomial (Fin m) A →ₐ[A] _).toRingHom =
        (algebraMap (MvPolynomial (Fin m) A ⧸ P) (FractionRing (MvPolynomial (Fin m) A ⧸ P))).comp
          (Ideal.Quotient.mk P) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [hψ]
      · intro j
        simp [hψ]
    exact RingHom.congr_fun hext f
  have hb0 : hb ≠ 0 := by
    intro h0
    apply hh
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact (map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp h0
  refine ⟨RingHom.ker ψ, RingHom.ker_isPrime ψ, ?_, ?_⟩
  · rw [RingHom.mem_ker, rabEq, map_sub, map_mul, hcomp, map_one, ← hhb]
    have hX0 : ψ (X 0) = hb⁻¹ := by simp [hψ]
    rw [hX0, inv_mul_cancel₀ hb0, sub_self]
  · ext f
    rw [Ideal.mem_comap, RingHom.mem_ker, hcomp,
      map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]

/-- Membership of the Rabinowitsch system in an ideal. -/
theorem span_rab_le_iff (G : Set (MvPolynomial (Fin m) A)) (h : MvPolynomial (Fin m) A)
    (Q : Ideal (MvPolynomial (Fin (m+1)) A)) :
    Ideal.span (insert (rabEq h) ((rename Fin.succ :
        MvPolynomial (Fin m) A →ₐ[A] MvPolynomial (Fin (m+1)) A) '' G)) ≤ Q ↔
      rabEq h ∈ Q ∧ Ideal.span G ≤
        Q.comap (rename Fin.succ : MvPolynomial (Fin m) A →ₐ[A] _) := by
  rw [Ideal.span_le, Set.insert_subset_iff, Set.image_subset_iff, Ideal.span_le]
  rfl

/-- The contraction of a prime over the Rabinowitsch system meets `A` like the prime does. -/
theorem comap_C_rab (Q : Ideal (MvPolynomial (Fin (m+1)) A)) :
    Q.comap (C : A →+* MvPolynomial (Fin (m+1)) A) =
      (Q.comap (rename Fin.succ : MvPolynomial (Fin m) A →ₐ[A] _)).comap
        (C : A →+* MvPolynomial (Fin m) A) := by
  ext a
  simp only [Ideal.mem_comap, MvPolynomial.rename_C]

/-- Algebraic elements of a domain quotient are closed under polynomial expressions. -/
theorem quotient_mem_algebraicClosure (P : Ideal (MvPolynomial (Fin m) A))
    (hX : ∀ j, IsAlgebraic A (Ideal.Quotient.mk P (X j : MvPolynomial (Fin m) A)))
    (f : MvPolynomial (Fin m) A) :
    Ideal.Quotient.mk P f ∈ Subalgebra.algebraicClosure A (MvPolynomial (Fin m) A ⧸ P) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    show algebraMap A (MvPolynomial (Fin m) A ⧸ P) a ∈ _
    exact Subalgebra.algebraMap_mem _ a
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | mul_X p j hp =>
    rw [map_mul]
    exact mul_mem hp (hX j)

/-- **Theorem A with one inverse variable.** The minimal primes of `G` avoiding `h`, meeting
`A` trivially and algebraic over `A`, have total `A`-rank at most
`fiberBound (m+1) (max d (e+1))`. -/
theorem rank_sum_le_fiberBound_away
    (G : Finset (MvPolynomial (Fin m) A)) (h : MvPolynomial (Fin m) A) (d e : Nat)
    (hG : ∀ g ∈ G, g.totalDegree ≤ d) (hh : h.totalDegree ≤ e)
    (halg : ∀ P ∈ (Ideal.span (G : Set (MvPolynomial (Fin m) A))).minimalPrimes, h ∉ P →
      P.comap (C : A →+* MvPolynomial (Fin m) A) = ⊥ →
        ∀ i : Fin m, IsAlgebraic A (Ideal.Quotient.mk P (X i : MvPolynomial (Fin m) A)))
    (S : Finset (Ideal (MvPolynomial (Fin m) A)))
    (hS : ∀ P ∈ S, P ∈ (Ideal.span (G : Set (MvPolynomial (Fin m) A))).minimalPrimes ∧ h ∉ P ∧
      P.comap (C : A →+* MvPolynomial (Fin m) A) = ⊥)
    (t : Ideal (MvPolynomial (Fin m) A) → ℕ)
    (ht : ∀ P ∈ S, ∃ f : Fin (t P) → MvPolynomial (Fin m) A ⧸ P, AlgIndep A f) :
    ∑ P ∈ S, t P ≤ fiberBound (m+1) (max d (e+1)) := by
  classical
  set ι : MvPolynomial (Fin m) A →ₐ[A] MvPolynomial (Fin (m+1)) A := rename Fin.succ with hι
  set G1 : Finset (MvPolynomial (Fin (m+1)) A) := insert (rabEq h) (G.image ι) with hG1
  have hspan : ∀ Q : Ideal (MvPolynomial (Fin (m+1)) A),
      Ideal.span (G1 : Set (MvPolynomial (Fin (m+1)) A)) ≤ Q ↔
        rabEq h ∈ Q ∧ Ideal.span (G : Set (MvPolynomial (Fin m) A)) ≤ Q.comap ι := by
    intro Q
    rw [hG1, Finset.coe_insert, Finset.coe_image]
    exact span_rab_le_iff (G : Set (MvPolynomial (Fin m) A)) h Q
  -- degrees
  have hdeg : ∀ g ∈ G1, g.totalDegree ≤ max d (e+1) := by
    intro g hg
    rw [hG1, Finset.mem_insert, Finset.mem_image] at hg
    rcases hg with rfl | ⟨g0, hg0, rfl⟩
    · show (X 0 * rename Fin.succ h - 1 : MvPolynomial (Fin (m+1)) A).totalDegree ≤ _
      refine (totalDegree_sub _ _).trans (max_le ?_ (by simp))
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X]
      have hr := (totalDegree_rename_le Fin.succ h).trans hh
      exact le_trans (by omega) (le_max_right d (e+1))
    · exact ((totalDegree_rename_le Fin.succ g0).trans (hG g0 hg0)).trans (le_max_left _ _)
  -- minimal primes of the Rabinowitsch system contract to minimal primes avoiding `h`
  have hcontract : ∀ Q ∈ (Ideal.span (G1 : Set (MvPolynomial (Fin (m+1)) A))).minimalPrimes,
      Q.comap ι ∈ (Ideal.span (G : Set (MvPolynomial (Fin m) A))).minimalPrimes ∧
        rabEq h ∈ Q ∧ h ∉ Q.comap ι := by
    intro Q hQ
    have hQprime : Q.IsPrime := hQ.1.1
    obtain ⟨hrab, hI0⟩ := (hspan Q).mp hQ.1.2
    have hnot : h ∉ Q.comap ι := rename_h_not_mem hQprime hrab
    refine ⟨⟨⟨Ideal.IsPrime.comap ι (hK := hQprime), hI0⟩, ?_⟩, hrab, hnot⟩
    intro P' hP' hle
    have hhP' : h ∉ P' := fun hm => hnot (hle hm)
    obtain ⟨Q', hQ'prime, hrab', hcomap'⟩ := exists_rab_prime h P' hP'.1 hhP'
    have hQ'le : Q' ≤ Q := rab_le_of_comap_le hQprime hrab' hrab (by rw [hcomap']; exact hle)
    have hQ'I : Ideal.span (G1 : Set (MvPolynomial (Fin (m+1)) A)) ≤ Q' :=
      (hspan Q').mpr ⟨hrab', by rw [hcomap']; exact hP'.2⟩
    have hQQ' : Q ≤ Q' := hQ.2 ⟨hQ'prime, hQ'I⟩ hQ'le
    rw [← hcomap']
    exact Ideal.comap_mono hQQ'
  -- Theorem A hypotheses for the Rabinowitsch system
  have halg1 : ∀ Q ∈ (Ideal.span (G1 : Set (MvPolynomial (Fin (m+1)) A))).minimalPrimes,
      Q.comap (C : A →+* MvPolynomial (Fin (m+1)) A) = ⊥ →
        ∀ i : Fin (m+1), IsAlgebraic A (Ideal.Quotient.mk Q (X i)) := by
    intro Q hQ hbot
    haveI : Q.IsPrime := hQ.1.1
    obtain ⟨hPmin, hrab, hnot⟩ := hcontract Q hQ
    have hbot0 : (Q.comap ι).comap (C : A →+* MvPolynomial (Fin m) A) = ⊥ := by
      rw [← comap_C_rab]
      exact hbot
    have hX := halg _ hPmin hnot hbot0
    let ρ := Ideal.quotientMapₐ Q ι (le_refl (Q.comap ι))
    have hρ : ∀ f : MvPolynomial (Fin m) A,
        ρ (Ideal.Quotient.mk (Q.comap ι) f) = Ideal.Quotient.mk Q (ι f) := fun f => rfl
    intro i
    cases i using Fin.cases with
    | zero =>
      have hhalg : IsAlgebraic A (Ideal.Quotient.mk Q (ι h)) := by
        rw [← hρ]
        have hmem : IsAlgebraic A (Ideal.Quotient.mk (Q.comap ι) h) :=
          quotient_mem_algebraicClosure _ hX h
        exact hmem.algHom ρ
      have hprod : Ideal.Quotient.mk Q (ι h) * Ideal.Quotient.mk Q (X 0) = 1 := by
        have hz : Ideal.Quotient.mk Q (rabEq h) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hrab
        rw [rabEq, map_sub, map_mul, map_one, sub_eq_zero] at hz
        rw [mul_comm]
        exact hz
      have hne : Ideal.Quotient.mk Q (ι h) ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hprod
        exact zero_ne_one hprod
      refine IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hne) hhalg ?_
      rw [hprod]
      exact isAlgebraic_one
    | succ j =>
      have hj : Ideal.Quotient.mk Q (X j.succ : MvPolynomial (Fin (m+1)) A) =
          ρ (Ideal.Quotient.mk (Q.comap ι) (X j)) := by
        rw [hρ, hι, rename_X]
      rw [hj]
      exact (hX j).algHom ρ
  -- lift the chosen primes
  have hlift : ∀ P ∈ S, ∃ Q : Ideal (MvPolynomial (Fin (m+1)) A), Q.IsPrime ∧ rabEq h ∈ Q ∧
      Q.comap ι = P := fun P hP =>
    exists_rab_prime h P (hS P hP).1.1.1 (hS P hP).2.1
  choose! Qf hQf using hlift
  have hQfmin : ∀ P ∈ S,
      Qf P ∈ (Ideal.span (G1 : Set (MvPolynomial (Fin (m+1)) A))).minimalPrimes := by
    intro P hP
    obtain ⟨hQprime, hrab, hcomap⟩ := hQf P hP
    obtain ⟨hPmin, _, _⟩ := hS P hP
    refine ⟨⟨hQprime, (hspan _).mpr ⟨hrab, by rw [hcomap]; exact hPmin.1.2⟩⟩, ?_⟩
    intro Q' hQ' hle
    obtain ⟨hrab', hI0'⟩ := (hspan Q').mp hQ'.2
    have hcle : Q'.comap ι ≤ P := by
      rw [← hcomap]
      exact Ideal.comap_mono hle
    have hPle : P ≤ Q'.comap ι :=
      hPmin.2 ⟨Ideal.IsPrime.comap ι (hK := hQ'.1), hI0'⟩ hcle
    exact rab_le_of_comap_le hQ'.1 hrab hrab' (by rw [hcomap]; exact hPle)
  have hinj : ∀ P ∈ S, ∀ P' ∈ S, Qf P = Qf P' → P = P' := by
    intro P hP P' hP' heq
    rw [← (hQf P hP).2.2, ← (hQf P' hP').2.2, heq]
  have hmain := rank_sum_le_fiberBound G1 (max d (e+1)) hdeg halg1 (S.image Qf)
    (by
      intro Q hQ
      rw [Finset.mem_image] at hQ
      obtain ⟨P, hP, rfl⟩ := hQ
      refine ⟨hQfmin P hP, ?_⟩
      rw [comap_C_rab, (hQf P hP).2.2]
      exact (hS P hP).2.2)
    (fun Q => t (Q.comap ι))
    (by
      intro Q hQ
      rw [Finset.mem_image] at hQ
      obtain ⟨P, hP, rfl⟩ := hQ
      obtain ⟨_, _, hcomap⟩ := hQf P hP
      obtain ⟨f, hf⟩ := ht P hP
      have hle : P ≤ (Qf P).comap ι := hcomap.ge
      have hρinj : Function.Injective (Ideal.quotientMapₐ (Qf P) ι hle) :=
        Ideal.quotientMap_injective' (H := hle) hcomap.le
      show ∃ f' : Fin (t ((Qf P).comap ι)) → MvPolynomial (Fin (m+1)) A ⧸ Qf P, AlgIndep A f'
      rw [hcomap]
      exact ⟨_, hf.map (Ideal.quotientMapₐ (Qf P) ι hle) hρinj⟩)
  rw [Finset.sum_image hinj] at hmain
  calc ∑ P ∈ S, t P = ∑ P ∈ S, t ((Qf P).comap ι) :=
        Finset.sum_congr rfl (fun P hP => by rw [(hQf P hP).2.2])
    _ ≤ fiberBound (m+1) (max d (e+1)) := hmain

end Rabinowitsch

section Corollaries

variable {A : Type*} [CommRing A] [IsDomain A] {m : Nat}

/-- The standing hypothesis of Theorem A with one inverse variable: every minimal prime of `G`
avoiding `h` and meeting `A` trivially is algebraic over `A`. -/
def AwayAlgebraic (G : Finset (MvPolynomial (Fin m) A)) (h : MvPolynomial (Fin m) A) : Prop :=
  ∀ P ∈ (Ideal.span (G : Set (MvPolynomial (Fin m) A))).minimalPrimes, h ∉ P →
    P.comap (C : A →+* MvPolynomial (Fin m) A) = ⊥ →
      ∀ i : Fin m, IsAlgebraic A (Ideal.Quotient.mk P (X i : MvPolynomial (Fin m) A))

/-- **Component count.** At most `fiberBound (m+1) (max d (e+1))` minimal primes of `G` avoid `h`
and meet `A` trivially. -/
theorem card_components_le
    (G : Finset (MvPolynomial (Fin m) A)) (h : MvPolynomial (Fin m) A) (d e : Nat)
    (hG : ∀ g ∈ G, g.totalDegree ≤ d) (hh : h.totalDegree ≤ e) (halg : AwayAlgebraic G h)
    (S : Finset (Ideal (MvPolynomial (Fin m) A)))
    (hS : ∀ P ∈ S, P ∈ (Ideal.span (G : Set (MvPolynomial (Fin m) A))).minimalPrimes ∧ h ∉ P ∧
      P.comap (C : A →+* MvPolynomial (Fin m) A) = ⊥) :
    S.card ≤ fiberBound (m+1) (max d (e+1)) := by
  have hmain := rank_sum_le_fiberBound_away G h d e hG hh halg S hS (fun _ => 1) (by
    intro P hP
    refine ⟨fun _ => 1, ?_⟩
    intro c hc i
    rw [Fin.sum_univ_one, mul_one] at hc
    have hc' : Ideal.Quotient.mk P (C (c 0) : MvPolynomial (Fin m) A) = 0 := hc
    rw [Ideal.Quotient.eq_zero_iff_mem] at hc'
    have hmem : c 0 ∈ P.comap (C : A →+* MvPolynomial (Fin m) A) := hc'
    rw [(hS P hP).2.2, Ideal.mem_bot] at hmem
    rw [Fin.fin_one_eq_zero i]
    exact hmem)
  simpa using hmain

/-- **Component degree.** Every element of `A[x]/P` that is algebraic over `A` satisfies a
nonzero polynomial over `A` of degree at most `fiberBound (m+1) (max d (e+1))`. -/
theorem exists_relation_natDegree_le
    (G : Finset (MvPolynomial (Fin m) A)) (h : MvPolynomial (Fin m) A) (d e : Nat)
    (hG : ∀ g ∈ G, g.totalDegree ≤ d) (hh : h.totalDegree ≤ e) (halg : AwayAlgebraic G h)
    (P : Ideal (MvPolynomial (Fin m) A))
    (hP : P ∈ (Ideal.span (G : Set (MvPolynomial (Fin m) A))).minimalPrimes ∧ h ∉ P ∧
      P.comap (C : A →+* MvPolynomial (Fin m) A) = ⊥)
    (y : MvPolynomial (Fin m) A ⧸ P) (hy : IsAlgebraic A y) :
    ∃ q : Polynomial A, q ≠ 0 ∧ q.natDegree ≤ fiberBound (m+1) (max d (e+1)) ∧
      Polynomial.aeval y q = 0 := by
  classical
  have hex : ∃ k : ℕ, ∃ q : Polynomial A, q ≠ 0 ∧ q.natDegree ≤ k ∧ Polynomial.aeval y q = 0 := by
    obtain ⟨q, hq0, hq⟩ := hy
    exact ⟨q.natDegree, q, hq0, le_rfl, hq⟩
  obtain ⟨q, hq0, hqdeg, hq⟩ := Nat.find_spec hex
  have hli : AlgIndep A (fun i : Fin (Nat.find hex) => y ^ (i : ℕ)) := by
    intro c hc
    by_contra hne
    push_neg at hne
    obtain ⟨i0, hi0⟩ := hne
    set q' : Polynomial A := ∑ i : Fin (Nat.find hex), Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
      with hq'
    have hq'coeff : q'.coeff i0 = c i0 := by
      rw [hq', Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single i0]
      · simp
      · intro j _ hj
        rw [if_neg]
        intro hji
        exact hj (Fin.ext hji.symm)
      · simp
    have hq'0 : q' ≠ 0 := by
      intro h0
      rw [h0, Polynomial.coeff_zero] at hq'coeff
      exact hi0 hq'coeff.symm
    have hq'deg : q'.natDegree ≤ Nat.find hex - 1 := by
      rw [hq']
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro i _
      refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
      have := i.isLt
      omega
    have hq'ev : Polynomial.aeval y q' = 0 := by
      rw [hq', map_sum]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans hc
      rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow]
    have hpos : 0 < Nat.find hex := by
      have := i0.isLt
      omega
    exact Nat.find_min hex (by omega : Nat.find hex - 1 < Nat.find hex) ⟨q', hq'0, hq'deg, hq'ev⟩
  have hbound := rank_sum_le_fiberBound_away G h d e hG hh halg {P}
    (by intro P' hP'; rw [Finset.mem_singleton] at hP'; subst hP'; exact hP)
    (fun _ => Nat.find hex)
    (by intro P' hP'; rw [Finset.mem_singleton] at hP'; subst hP'; exact ⟨_, hli⟩)
  rw [Finset.sum_singleton] at hbound
  exact ⟨q, hq0, hqdeg.trans hbound, hq⟩

end Corollaries

end Mathproof.Problem18ComponentBounds20261001
end

