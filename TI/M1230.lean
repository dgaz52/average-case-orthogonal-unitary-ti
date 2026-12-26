/-
Copyright (c) 2026 David Ganz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported to the module system in 2026. For third-party work see NOTICE.
-/
module
public import TI.M1170
public import TI.M1185

@[expose] public section
set_option linter.all false

-- Module 1194/1686: Mathproof.Meta.Problem18Claude.Problem18ComponentDescent20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Item 6: descent of a Frobenius-fixed component to equations over `K`

A geometric component of a system over a finite field `K` that is individually fixed by
Frobenius is the unique component of an explicit system over `K` whose polynomials have total
degree at most `n * componentSep n d`; its rational solutions solve the original system.
-/

namespace Mathproof.Problem18ComponentDescent20261001

open MvPolynomial
open Mathproof.Problem18DenseMonomialEnumeration20260930
open Mathproof.Problem18ProjectionDegree20261001
open Mathproof.Problem18ComponentParameters20261001
open Mathproof.Problem18ComponentParametersGeom20261001
open Mathproof.Problem18FixedComponentTest20261001
open Mathproof.Problem18FrobeniusComponentCollision20260930

variable {K : Type*} [Field K] [Fintype K]
variable {L : Type*} [Field L] [Algebra K L] [IsAlgClosed L] [Algebra.IsAlgebraic K L]

/-- Degree of the descended equations. -/
def descentDegree (n d : ℕ) : ℕ := n * cpE n d

/-- **Descent.** -/
theorem descent {n d : ℕ} (fs : List (MvPolynomial (Fin n) K))
    (hfs : ∀ f ∈ fs, f.totalDegree ≤ d) (P : Ideal (MvPolynomial (Fin n) L))
    (hP : P ∈ (geometricIdeal (L := L) {f | f ∈ fs}).minimalPrimes)
    (hfix : P.comap (coefficientAutomorphism (FiniteField.frobeniusAlgEquivOfAlgebraic K L)) = P) :
    ∃ gs : List (MvPolynomial (Fin n) K),
      (∀ g ∈ gs, g.totalDegree ≤ descentDegree n d) ∧
      (geometricIdeal (L := L) {g | g ∈ gs}).minimalPrimes = {P} ∧
      ∀ x : Fin n → K, (∀ g ∈ gs, eval x g = 0) → ∀ f ∈ fs, eval x f = 0 := by
  classical
  -- box data of the input
  let F : Fin fs.length → Fin (boxSize n d) → K := fun r => vecOf n d (fs.get r)
  have hFpoly : ∀ r, boxPoly n d (F r) = fs.get r := fun r =>
    boxPoly_of_totalDegree n d _ (hfs _ (List.get_mem fs r))
  have hrange : {f | f ∈ fs} = Set.range fun r => boxPoly n d (F r) := by
    ext f
    simp only [Set.mem_setOf_eq, Set.mem_range, hFpoly, List.mem_iff_get]
  have hF : ∀ r, (boxPoly n d (fun j => algebraMap K L (F r j))).totalDegree ≤ d := by
    intro r
    rw [← boxPoly_map, hFpoly]
    exact (Finset.sup_mono (support_map_subset _ _)).trans (hfs _ (List.get_mem fs r))
  rw [hrange] at hP
  -- the rational parameter of the fixed component
  have hex : ∃ (k : ℕ) (S : Fin k → Fin (boxSize n (cpE n d)))
      (U : Fin k → Fin (boxSize n (cpE n d)) → K),
      IsP n d (fun r j => algebraMap K L (F r j)) S (fun i j => algebraMap K L (U i j)) ∧
      (Ideal.span (rowSys n (cpE n d) (fun i j => algebraMap K L (U i j)) :
        Set (MvPolynomial (Fin n) L))).radical = P := by
    rw [geometricIdeal_rowSys] at hP
    obtain ⟨k, S, U, hU, hrad, hUP, hred⟩ := component_param n d _ hF P hP
    set σ := coefficientAutomorphism (N := n) (FiniteField.frobeniusAlgEquivOfAlgebraic K L)
      with hσ
    have hσP : ∀ f, σ f ∈ P ↔ f ∈ P := by
      intro f
      conv_rhs => rw [← hfix]
      rfl
    have hfixU : ∀ i j, (FiniteField.frobeniusAlgEquivOfAlgebraic K L) (U i j) = U i j := by
      intro i j
      have hmem : boxPoly n (cpE n d)
          (fun t => (FiniteField.frobeniusAlgEquivOfAlgebraic K L) (U i t)) ∈ P := by
        rw [← coefficientAutomorphism_boxPoly, ← hσ, hσP]
        exact hUP i
      rw [hred _ hmem j]
      have hS : ∀ t, (FiniteField.frobeniusAlgEquivOfAlgebraic K L) (U i (S t)) =
          if i = t then 1 else 0 := by
        intro t
        rw [hU.1 i t]
        split_ifs <;> simp
      simp only [hS, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have hrat : ∀ i j, ∃ c : K, algebraMap K L c = U i j := by
      intro i j
      apply Mathproof.Problem18ZeroDimFixedComponent20261001.pow_card_fixed_mem_range
      have := hfixU i j
      rwa [FiniteField.coe_frobeniusAlgEquivOfAlgebraic] at this
    choose UK hUK using hrat
    have hfun : (fun i j => algebraMap K L (UK i j)) = U := by
      funext i j
      exact hUK i j
    exact ⟨k, S, UK, hfun ▸ hU, hfun ▸ hrad⟩
  obtain ⟨k, S, UK, hU, hrad⟩ := hex
  refine ⟨List.ofFn fun i => boxPoly n (cpE n d) (UK i), ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
    exact totalDegree_boxPoly_le n _ (UK i)
  · have hgeo : geometricIdeal (L := L) {g | g ∈ List.ofFn fun i => boxPoly n (cpE n d) (UK i)} =
        Ideal.span (rowSys n (cpE n d) (fun i j => algebraMap K L (UK i j)) :
          Set (MvPolynomial (Fin n) L)) := by
      rw [← geometricIdeal_rowSys]
      congr 1
      ext g
      simp only [Set.mem_setOf_eq, List.mem_ofFn, Set.mem_range]
    rw [hgeo, ← Ideal.radical_minimalPrimes, hrad]
    haveI : P.IsPrime := hrad ▸ (isParam_component n d _ S _ hU).1.1
    exact Ideal.minimalPrimes_eq_subsingleton_self
  · intro x hx f hf
    have key : ∀ p : MvPolynomial (Fin n) K,
        eval (fun i => algebraMap K L (x i)) (MvPolynomial.map (algebraMap K L) p) =
          algebraMap K L (eval x p) := by
      intro p
      show _ = algebraMap K L (eval₂Hom (RingHom.id K) x p)
      rw [map_eval₂Hom, eval_map, RingHom.comp_id, coe_eval₂Hom]
    -- the lifted point lies on the component
    have hxP : (fun i => algebraMap K L (x i)) ∈ zeroLocus L P := by
      rw [← hrad, mem_zeroLocus_eval]
      intro g hg
      rw [mem_radical_iff_vanish] at hg
      apply hg
      rw [mem_zeroLocus_rowSys]
      intro i
      rw [← eval_boxPoly, ← boxPoly_map, key, hx _ (List.mem_ofFn.mpr ⟨i, rfl⟩), map_zero]
    -- the component lies on the input zero set
    have hfmem : MvPolynomial.map (algebraMap K L) f ∈ P := by
      apply hP.1.2
      apply Ideal.subset_span
      refine ⟨f, ?_, rfl⟩
      rw [← hrange]
      exact hf
    have h0 := (mem_zeroLocus_eval P _).mp hxP _ hfmem
    rw [key] at h0
    exact (map_eq_zero_iff _ (algebraMap K L).injective).mp h0

end Mathproof.Problem18ComponentDescent20261001
end

-- Module 1195/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeBridgeGlue20261001
section
/-! # Glue for the trdeg point bridge

Two services of `PointBridgeT` derived from verified inputs:

* `descent_bridge`: agent A's `descent` (Frobenius-fixed component ⇒ equations over `K` with that
  component as unique minimal prime) gives the `descent` field with `dDesc := descentDegree n d`.
* `exists_trdeg_lt_of_section`: from (BC) and (Gen) in the form delivered by agent C (the extended
  prime stays prime, the section has a unique minimal prime strictly above it) the section's
  transcendence degree is a natural number strictly below the component's.

Lead module (Claude), 2026-10-02. -/

set_option autoImplicit false

namespace Mathproof.Problem18ClaudeBridgeGlue20261001
open MvPolynomial
open Mathproof.Problem18FrobeniusComponentCollision20260930
open Mathproof.Problem18ClaudeSolverAssembly20261001
open Mathproof.Problem18ClaudePointBridge20261001
open Mathproof.Problem18ClaudePointBridgeT20261001
open Mathproof.Problem18ClaudeDimensionTrdeg20261001

open Mathproof.Problem18ComponentDescent20261001

/-! ## Finite type of quotients of polynomial rings -/

theorem finiteType_quotient {n : Nat} (E : Type) [Field E] (I : Ideal (MvPolynomial (Fin n) E)) :
    Algebra.FiniteType E (MvPolynomial (Fin n) E ⧸ I) :=
  Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ E I) (Ideal.Quotient.mkₐ_surjective E I)

theorem trdeg_quotient_eq_nat {n : Nat} (E : Type) [Field E] (I : Ideal (MvPolynomial (Fin n) E)) :
    ∃ t : Nat, Algebra.trdeg E (MvPolynomial (Fin n) E ⧸ I) = (t : Cardinal) := by
  have := finiteType_quotient E I
  exact Cardinal.lt_aleph0.mp
    (trdeg_lt_aleph0_of_finiteType (R := E) (S := MvPolynomial (Fin n) E ⧸ I))

/-! ## The descent field -/

section Descent
variable {K : Type} [Field K] [DecidableEq K] [Fintype K]
variable (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] [Algebra.IsAlgebraic K L]

theorem descent_bridge {n d : Nat} (fs : List (MvPolynomial (Fin n) K)) (hb : Bounded d fs)
    (hfix : HasFixedComponent L fs) :
    ∃ (gs : List (MvPolynomial (Fin n) K)) (t : Nat), Bounded (descentDegree n d) gs ∧
      IrredDimT L gs t ∧ ∀ x : Fin n → K, (∀ g ∈ gs, eval x g = 0) → ∀ f ∈ fs, eval x f = 0 := by
  obtain ⟨P, hP, hfixP⟩ := hfix
  obtain ⟨gs, hdeg, hmin, hsub⟩ := descent fs hb P hP hfixP
  obtain ⟨t, ht⟩ := trdeg_quotient_eq_nat L P
  exact ⟨gs, t, hdeg, ⟨P, hmin, ht⟩, hsub⟩

end Descent

/-! ## The transcendence-degree drop across a pencil section -/

section Drop
variable {L : Type} [Field L] {E : Type} [Field E] [Algebra L E] {n : Nat}

end Drop

end Mathproof.Problem18ClaudeBridgeGlue20261001
end

-- Module 1196/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeGenericPair20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! A generic pair `u, u₀` over a field `L` (and over any subfield `K`): two algebraically
independent elements of an algebraically closed field, in the four transcendence forms used by
the section step (`K`-forms) and by the unique-minimal-prime section (`L`-forms). -/

namespace Mathproof.Problem18ClaudeGenericPair20261001

open Polynomial

universe u

/-- An algebraically closed field over `L` (hence over `K`) with two elements `u, u₀` that are
transcendental in the four forms below. -/
structure GenericPair (K L : Type u) [Field K] [Field L] [Algebra K L] where
  /-- The ambient algebraically closed field. -/
  Ω : Type u
  [instField : Field Ω]
  [instAlgClosed : IsAlgClosed Ω]
  [instAlgL : Algebra L Ω]
  [instAlgK : Algebra K Ω]
  [instTower : IsScalarTower K L Ω]
  /-- The first generic coordinate. -/
  u : Ω
  /-- The second generic coordinate. -/
  u₀ : Ω
  trans_L : Transcendental L u
  trans_L₀ : Transcendental (Polynomial.aeval u : L[X] →ₐ[L] Ω).range u₀
  trans_K : Transcendental K u
  trans_K₀ : Transcendental (Polynomial.aeval u : K[X] →ₐ[K] Ω).range u₀

attribute [instance] GenericPair.instField GenericPair.instAlgClosed GenericPair.instAlgL
  GenericPair.instAlgK GenericPair.instTower

section Construction

variable (K L : Type u) [Field K] [Field L] [Algebra K L]

/-- The rational function field in two variables over `L`. -/
abbrev TwoVar : Type u := FractionRing (MvPolynomial (Fin 2) L)

/-- The ambient field: an algebraic closure of `L(X₀, X₁)`. -/
abbrev Ambient : Type u := AlgebraicClosure (TwoVar L)

/-- The two coordinates, as elements of the ambient field. -/
noncomputable def coords : Fin 2 → Ambient L :=
  (IsScalarTower.toAlgHom L (MvPolynomial (Fin 2) L) (Ambient L)) ∘ MvPolynomial.X

theorem coords_injective_map :
    Function.Injective (IsScalarTower.toAlgHom L (MvPolynomial (Fin 2) L) (Ambient L)) := by
  change Function.Injective (algebraMap (MvPolynomial (Fin 2) L) (Ambient L))
  rw [IsScalarTower.algebraMap_eq (MvPolynomial (Fin 2) L) (TwoVar L) (Ambient L)]
  exact (algebraMap (TwoVar L) (Ambient L)).injective.comp
    (IsFractionRing.injective (MvPolynomial (Fin 2) L) (TwoVar L))

theorem coords_indep_L : AlgebraicIndependent L (coords L) :=
  (MvPolynomial.algebraicIndependent_X (Fin 2) L).map' (coords_injective_map L)

theorem coords_indep_K : AlgebraicIndependent K (coords L) :=
  (coords_indep_L L).restrictScalars (algebraMap K L).injective

/-- From algebraic independence of `![a, b]`-shaped coordinates: the second is transcendental
over the polynomial range of the first. -/
theorem trans_range {R : Type u} [Field R] [Algebra R (Ambient L)]
    (h : AlgebraicIndependent R (coords L)) :
    Transcendental (Polynomial.aeval (coords L 0) : R[X] →ₐ[R] Ambient L).range (coords L 1) := by
  have hs : (Polynomial.aeval (coords L 0) : R[X] →ₐ[R] Ambient L).range =
      Algebra.adjoin R (coords L '' {0}) := by
    rw [Set.image_singleton, Algebra.adjoin_singleton_eq_range_aeval]
  rw [hs]
  exact h.transcendental_adjoin (s := {0}) (i := 1) (by simp)

/-- The generic pair over `L`, with its `K`-forms. -/
noncomputable def genericPair : GenericPair K L where
  Ω := Ambient L
  u := coords L 0
  u₀ := coords L 1
  trans_L := (coords_indep_L L).transcendental 0
  trans_L₀ := trans_range L (coords_indep_L L)
  trans_K := (coords_indep_K K L).transcendental 0
  trans_K₀ := trans_range L (coords_indep_K K L)

end Construction

end Mathproof.Problem18ClaudeGenericPair20261001
end

-- Module 1197/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeBridgeAssembly20261001
section
/-! # Assembling the point bridge and discharging point existence

Inputs, all as hypothesis shapes matching the agents' deliverables:

* `SectionTemplateT` (agent A, item 6), one per format degree;
* `BertiniOutput` (agent C): for an irreducible `K`-system and two coordinates algebraically
  independent on its component, the generic pencil section over `Ω` has one minimal prime strictly
  above the extended component prime, and the extended prime stays prime;
* `CurvePoint` (agent B): an irreducible curve of bounded degree has a rational point once the
  field is large;
* a generic pair `u, u₀ ∈ Ω` (transcendental over `K`, resp. over `K(u)`).

Output: `PointExistence`, the one hypothesis of the verified backend. Lead module (Claude),
2026-10-02. -/

set_option autoImplicit false

namespace Mathproof.Problem18ClaudeBridgeAssembly20261001
open MvPolynomial
open Mathproof.Problem18ClaudeSolverAssembly20261001
open Mathproof.Problem18ClaudePointBridge20261001
open Mathproof.Problem18ClaudePointBridgeT20261001
open Mathproof.Problem18ClaudeSectionStep20261001
open Mathproof.Problem18ClaudeSectionStepT20261001
open Mathproof.Problem18ClaudeDimensionTrdeg20261001
open Mathproof.Problem18ClaudeBridgeGlue20261001
open Mathproof.Problem18ClaudeBackendInstance20261001
open Mathproof.Problem18ComponentDescent20261001
open Mathproof.Problem18FrobeniusComponentCollision20260930
open Mathproof.Problem18MacaulayAlgorithm20260930
open Mathproof.Problem18ClaudeUnrestrictedSolver20261001
open Problem18ArrayElimination20260929
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18PolynomialCompression20261001
open Mathproof.Problem18SmallFieldEnumeration20261001

variable {K : Type} [Field K] [DecidableEq K] [Fintype K]

/-! ## Bookkeeping -/

section Bookkeeping
variable {n : Nat}

/-- The section ideal in the span form used by agent C. -/
theorem geometricIdeal_section_eq (Ω : Type) [Field Ω] [Algebra K Ω]
    (fs : List (MvPolynomial (Fin n) K)) (i j : Fin n) (u u₀ : Ω) :
    geometricIdeal (K := Ω) (L := Ω) (systemSet (sectionSystem
        (fs.map (MvPolynomial.map (algebraMap K Ω))) i j u u₀))
      = Ideal.span (MvPolynomial.map (algebraMap K Ω) '' systemSet fs) ⊔
        Ideal.span {X i + MvPolynomial.C u * X j - MvPolynomial.C u₀} := by
  rw [geometricIdeal_self, ← Ideal.span_union]
  congr 1
  ext g
  simp only [systemSet, Set.mem_setOf_eq, Set.mem_union, Set.mem_image, Set.mem_singleton_iff,
    List.mem_append, List.mem_map, List.mem_singleton]

/-- The coordinate images generate a quotient of the polynomial ring. -/
theorem adjoin_range_mk_X_eq_top {E : Type} [Field E] (I : Ideal (MvPolynomial (Fin n) E)) :
    Algebra.adjoin E (Set.range fun m : Fin n => Ideal.Quotient.mk I (X m)) = ⊤ := by
  rw [eq_top_iff]
  rintro a -
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap]
    exact Subalgebra.algebraMap_mem _ c
  | add p q hp hq =>
    rw [map_add]; exact Subalgebra.add_mem _ hp hq
  | mul_X p m hp =>
    rw [map_mul]; exact Subalgebra.mul_mem _ hp (Algebra.subset_adjoin ⟨m, rfl⟩)

theorem bounded_of_represents {d : Nat} (rows : List (DenseInput n d K))
    (fs : List (MvPolynomial (Fin n) K)) (h : Represents rows fs) : Bounded d fs := by
  intro f hf
  induction h with
  | nil => simp at hf
  | cons hvf _ ih =>
    rcases List.mem_cons.mp hf with rfl | hf'
    · exact hvf.1
    · exact ih hf'

end Bookkeeping

/-! ## The agents' deliverables as hypothesis shapes -/

variable (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] [Algebra.IsAlgebraic K L]

/-- Agent C: Bertini output over `Ω` at the generic pencil member `x_i + u x_j = u₀`. -/
def BertiniOutput (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra L Ω] (n : Nat) (u u₀ : Ω) : Prop :=
  ∀ (fs : List (MvPolynomial (Fin n) K)) (P : Ideal (MvPolynomial (Fin n) L)),
    (geometricIdeal (L := L) (systemSet fs)).minimalPrimes = {P} →
    ∀ i j : Fin n,
      AlgebraicIndependent L ![Ideal.Quotient.mk P (X i), Ideal.Quotient.mk P (X j)] →
      (Ideal.map (MvPolynomial.map (algebraMap L Ω)) P).IsPrime ∧
      ∃ Q : Ideal (MvPolynomial (Fin n) Ω),
        (Ideal.span (MvPolynomial.map (algebraMap K Ω) '' systemSet fs) ⊔
          Ideal.span {X i + MvPolynomial.C u * X j - MvPolynomial.C u₀}).minimalPrimes = {Q} ∧
        Ideal.map (MvPolynomial.map (algebraMap L Ω)) P < Q

/-- Agent B: rational points on irreducible curves of bounded degree over large fields. -/
def CurvePoint (n dd Qc : Nat) : Prop :=
  ∀ fs : List (MvPolynomial (Fin n) K), Bounded dd fs → IrredDimT L fs 1 →
    Qc < Fintype.card K → ∃ x : Fin n → K, ∀ f ∈ fs, eval x f = 0

/-! ## From the Bertini output to the generic section condition -/

theorem hgen_of_bertiniOutput {n : Nat} (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra L Ω]
    [IsScalarTower K L Ω] [IsAlgClosed Ω] (u u₀ : Ω) (hB : BertiniOutput (K := K) L Ω n u u₀) (d : Nat) :
    ∀ (fs : List (MvPolynomial (Fin n) K)) (t : Nat), Bounded d fs → 2 ≤ t →
      IrredDimT L fs t → ∃ i j : Fin n,
        UniqueComp Ω (fs.map (MvPolynomial.map (algebraMap K Ω))) ∧
        SectionCond Ω (fs.map (MvPolynomial.map (algebraMap K Ω))) i j u u₀ := by
  intro fs t _ ht hirr
  obtain ⟨P, hP, htr⟩ := hirr
  have hPmem : P ∈ (geometricIdeal (L := L) (systemSet fs)).minimalPrimes := by
    rw [hP]; exact Set.mem_singleton P
  haveI : P.IsPrime := hPmem.isPrime
  have h2 : (2 : Cardinal) ≤ Algebra.trdeg L (MvPolynomial (Fin n) L ⧸ P) := by
    rw [htr]; exact_mod_cast ht
  obtain ⟨i, j, -, hind⟩ := exists_independent_pair (k := L)
    (fun m : Fin n => Ideal.Quotient.mk P (X m)) (adjoin_range_mk_X_eq_top P) h2
  obtain ⟨hBC, Q, hQ, hlt⟩ := hB fs P hP i j hind
  refine ⟨i, j, ?_⟩
  rw [← geometricIdeal_section_eq] at hQ
  exact bertini_output L Ω fs P hP i j u u₀ hBC Q hQ hlt

/-! ## The bridge -/

/-- The point bridge for one format degree. -/
noncomputable def bridgeT {n d c₀ : Nat} (T : SectionTemplateT (K := K) n (descentDegree n d) c₀)
    (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] [IsAlgClosed Ω]
    (u u₀ : Ω) (hu : Transcendental K u)
    (hu₀ : Transcendental (Polynomial.aeval u : Polynomial K →ₐ[K] Ω).range u₀)
    (hB : BertiniOutput (K := K) L Ω n u u₀) (Qc : Nat) (hC : CurvePoint (K := K) L n (descentDegree n d) Qc)
    (hd : 1 ≤ descentDegree n d) : PointBridgeT (K := K) L n d where
  Qcurve := Qc
  Qpencil := 2 * (T.clauseBound * T.degreeBound)
  dDesc := descentDegree n d
  one_le_dDesc := hd
  curve_point := fun fs hb hirr hq => hC fs hb hirr hq
  section_step := fun fs t hb ht hirr hq =>
    section_stepT_of_template L T Ω u u₀ hu hu₀ (hgen_of_bertiniOutput L Ω u u₀ hB _) hq fs t hb ht hirr
  descent := fun fs hb hfix => descent_bridge L fs hb hfix

/-- Point existence from a bridge at every format degree. -/
theorem pointExistence_of_bridges {n : Nat} (B : (d : Nat) → PointBridgeT (K := K) L n d) :
    PointExistence (K := K) L n (fun d => max (B d).Qcurve (B d).Qpencil) := by
  intro d rows fs hrep hq hfix
  exact pointExistence_of_bridgeT L (B d) fs (bounded_of_represents rows fs hrep) hq hfix

/-! ## The solver, correct given the agents' parts -/

/-- Everything item 10 needs, per format degree. -/
structure BridgeParts (n : Nat) where
  Ω : Type
  [fieldΩ : Field Ω]
  [algKΩ : Algebra K Ω]
  [algLΩ : Algebra L Ω]
  [towerΩ : IsScalarTower K L Ω]
  [closedΩ : IsAlgClosed Ω]
  u : Ω
  u₀ : Ω
  hu : Transcendental K u
  hu₀ : Transcendental (Polynomial.aeval u : Polynomial K →ₐ[K] Ω).range u₀
  hB : BertiniOutput (K := K) L Ω n u u₀
  c₀ : Nat → Nat
  T : (d : Nat) → SectionTemplateT (K := K) n (descentDegree n d) (c₀ d)
  Qc : Nat → Nat
  hC : ∀ d, CurvePoint (K := K) L n (descentDegree n d) (Qc d)
  hd : ∀ d, 1 ≤ descentDegree n d

attribute [instance] BridgeParts.fieldΩ BridgeParts.algKΩ BridgeParts.algLΩ BridgeParts.towerΩ
  BridgeParts.closedΩ

variable {L}

/-- The threshold the parts determine at each format degree. -/
def BridgeParts.threshold {n : Nat} (P : BridgeParts (K := K) L n) (d : Nat) : Nat :=
  max (P.Qc d) (2 * ((P.T d).clauseBound * (P.T d).degreeBound))

theorem BridgeParts.pointExistence {n : Nat} (P : BridgeParts (K := K) L n) :
    PointExistence (K := K) L n P.threshold :=
  pointExistence_of_bridges L fun d =>
    bridgeT L (P.T d) P.Ω P.u P.u₀ P.hu P.hu₀ P.hB (P.Qc d) (P.hC d) (P.hd d)

/-- The unrestricted solver assembled from the parts. -/
noncomputable def BridgeParts.run {n : Nat} (P : BridgeParts (K := K) L n)
    (F : FieldPresentation K) (d : Nat) (rows : List (DenseInput n d K)) : RunResult :=
  runA L n P.threshold P.pointExistence F d rows

theorem BridgeParts.run_correct {n : Nat} (P : BridgeParts (K := K) L n)
    (F : FieldPresentation K) (d : Nat) (rows : List (DenseInput n d K))
    (hv : ∀ v ∈ rows, ∃ p : MvPolynomial (Fin n) K, ValidDenseInput d v p)
    (hcard : Fintype.card K = F.p ^ F.e) :
    (P.run F d rows).answer = true ↔
      ∃ x : Fin n → K, ∀ v ∈ rows, denseEval x (read v) = 0 :=
  runA_correct L n P.threshold P.pointExistence F d rows hv hcard

/-- Bridge parts from agent B's generic pair plus the remaining inputs. -/
noncomputable def BridgeParts.ofGenericPair {n : Nat}
    (G : Mathproof.Problem18ClaudeGenericPair20261001.GenericPair K L)
    (hB : BertiniOutput (K := K) L G.Ω n G.u G.u₀) (c₀ : Nat → Nat)
    (T : (d : Nat) → SectionTemplateT (K := K) n (descentDegree n d) (c₀ d))
    (Qc : Nat → Nat) (hC : ∀ d, CurvePoint (K := K) L n (descentDegree n d) (Qc d))
    (hd : ∀ d, 1 ≤ descentDegree n d) : BridgeParts (K := K) L n where
  Ω := G.Ω
  u := G.u
  u₀ := G.u₀
  hu := G.trans_K
  hu₀ := G.trans_K₀
  hB := hB
  c₀ := c₀
  T := T
  Qc := Qc
  hC := hC
  hd := hd

end Mathproof.Problem18ClaudeBridgeAssembly20261001
end

-- Module 1200/1686: Mathproof.Meta.Problem18Claude.Problem18BertiniSection20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! # Bertini section (item 10, B2-e)

Dictionary from the field-theoretic Bertini lemma B2 (`bertini_two_variable`: `E = k(u, x + u y)`
is algebraically closed in `F(u)`) to the minimal-prime statement consumed by the point bridge.

Chain: Core ⇐ Core' ⇐ B2 (see `Problem18BertiniTwoVariable20261001`); here B2 ⇒ B2-e:

* (T2, T′) in `Problem18AlgClosedTensorDomain20261001`: over an algebraically closed field the
  tensor product of domains is a domain; if `E` is algebraically closed in `F` and `Ω ⊇ E` is
  algebraically closed, `Ω ⊗_E F` has prime nilradical, i.e. a unique minimal prime (this is the
  consumer's "E separably closed in F(u) ⇒ base change has a unique minimal prime").
* (Gen) `radical_section_isPrime`: for `P` prime in `k[x]` (`k` algebraically closed) with
  `x_i, x_j` independent mod `P`, and `u, u₀` independent over `k`, the ring map
  `Ω[x] → Ω ⊗_{k(a,b)} Frac(k[x]/P)(X)` through the generic fibre has kernel exactly
  `P·Ω[x] + (x_i + u x_j − u₀)`, so that ideal has prime radical.
* (BC + assembly) `section_unique_minimalPrime`: the `hgenT` field of the bridge, in ideal form. -/

namespace Mathproof.Problem18BertiniSection20261001

open scoped TensorProduct

section GCore

variable {R0 : Type*} [CommRing R0]

/-- The pencil polynomial `X₁ − (a + X₀ b)` in the two parameter variables. -/
noncomputable def ellM (a b : R0) : MvPolynomial (Fin 2) R0 :=
  MvPolynomial.X 1 - (MvPolynomial.C a + MvPolynomial.X 0 * MvPolynomial.C b)

/-- Substitution `X₀ ↦ X`, `X₁ ↦ a + X b`. -/
noncomputable def sigmaP (a b : R0) : MvPolynomial (Fin 2) R0 →ₐ[R0] Polynomial R0 :=
  MvPolynomial.aeval ![Polynomial.X, Polynomial.C a + Polynomial.X * Polynomial.C b]

theorem sub_mem_span_ellM (a b : R0) (p : MvPolynomial (Fin 2) R0) :
    p - Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) R0) (sigmaP a b p) ∈
      Ideal.span {ellM a b} := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    have h : Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) R0)
        (sigmaP a b (MvPolynomial.C r)) = MvPolynomial.C r := by
      simp [sigmaP, MvPolynomial.algebraMap_eq]
    rw [h, sub_self]
    exact zero_mem _
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]
    exact add_mem hp hq
  | mul_X p m hp =>
    have h : p * MvPolynomial.X m - Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) R0)
        (sigmaP a b (p * MvPolynomial.X m)) =
        (p - Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) R0) (sigmaP a b p)) *
          MvPolynomial.X m +
        Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) R0) (sigmaP a b p) *
          (MvPolynomial.X m - Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) R0)
            (sigmaP a b (MvPolynomial.X m))) := by
      rw [map_mul, map_mul]
      ring
    rw [h]
    refine add_mem (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ ?_)
    fin_cases m
    · have h0 : Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) R0)
          (sigmaP a b (MvPolynomial.X 0)) = MvPolynomial.X 0 := by
        rw [sigmaP, MvPolynomial.aeval_X]
        simp
      simp only [Fin.zero_eta]
      rw [h0, sub_self]
      exact zero_mem _
    · have h1 : Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) R0)
          (sigmaP a b (MvPolynomial.X 1)) =
          MvPolynomial.C a + MvPolynomial.X 0 * MvPolynomial.C b := by
        rw [sigmaP, MvPolynomial.aeval_X]
        simp [MvPolynomial.algebraMap_eq]
        ring
      simp only [Fin.mk_one]
      rw [h1]
      exact Ideal.subset_span (Set.mem_singleton _)

theorem mem_span_ellM_of_sigmaP_eq_zero (a b : R0) (p : MvPolynomial (Fin 2) R0)
    (hp : sigmaP a b p = 0) : p ∈ Ideal.span {ellM a b} := by
  have h := sub_mem_span_ellM a b p
  rwa [hp, map_zero, sub_zero] at h

end GCore

section Rho

variable {k : Type*} [Field k] {R0 : Type*} [CommRing R0] [IsDomain R0] [Algebra k R0]

/-- `R0[X] → Frac(R0)(X)`. -/
noncomputable def kappa : Polynomial R0 →+* RatFunc (FractionRing R0) :=
  (algebraMap (Polynomial (FractionRing R0)) (RatFunc (FractionRing R0))).comp
    (Polynomial.mapRingHom (algebraMap R0 (FractionRing R0)))

theorem kappa_injective : Function.Injective (kappa (R0 := R0)) :=
  (RatFunc.algebraMap_injective (FractionRing R0)).comp
    (Polynomial.map_injective _ (IsFractionRing.injective R0 (FractionRing R0)))

/-- The generic pencil parameters `(X, a + X b)` in `Frac(R0)(X)`. -/
noncomputable def genV (a b : R0) : Fin 2 → RatFunc (FractionRing R0) :=
  ![RatFunc.X, RatFunc.C (algebraMap R0 (FractionRing R0) a) +
    RatFunc.X * RatFunc.C (algebraMap R0 (FractionRing R0) b)]

variable (k) in
/-- The embedding `R0 → Frac(R0)(X)`. -/
noncomputable def fR : R0 →ₐ[k] RatFunc (FractionRing R0) :=
  IsScalarTower.toAlgHom k R0 (RatFunc (FractionRing R0))

theorem fR_apply (r : R0) : fR k r = kappa (Polynomial.C r) := by
  simp [fR, kappa, IsScalarTower.algebraMap_apply R0 (Polynomial (FractionRing R0))
    (RatFunc (FractionRing R0)), Polynomial.algebraMap_apply]

/-- The embedding of the parameter field `k(a, b) → Frac(R0)(X)`. -/
noncomputable def fE (a b : R0) (hv : AlgebraicIndependent k (genV a b)) :
    FractionRing (MvPolynomial (Fin 2) k) →ₐ[k] RatFunc (FractionRing R0) :=
  (IntermediateField.adjoin k (Set.range (genV a b))).val.comp hv.aevalEquivField

theorem fE_algebraMap (a b : R0) (hv : AlgebraicIndependent k (genV a b))
    (p : MvPolynomial (Fin 2) k) :
    fE a b hv (algebraMap _ _ p) = MvPolynomial.aeval (genV a b) p := by
  simp [fE]

/-- `k(a,b) ⊗ R0 → Frac(R0)(X)`. -/
noncomputable def rho (a b : R0) (hv : AlgebraicIndependent k (genV a b)) :
    FractionRing (MvPolynomial (Fin 2) k) ⊗[k] R0 →ₐ[k] RatFunc (FractionRing R0) :=
  Algebra.TensorProduct.lift (fE a b hv) (fR k) (fun _ _ => Commute.all _ _)

variable (k) in
/-- `R0[a, b] → k(a,b) ⊗ R0`. -/
noncomputable def jj : MvPolynomial (Fin 2) R0 →+* FractionRing (MvPolynomial (Fin 2) k) ⊗[k] R0 :=
  MvPolynomial.eval₂Hom
    (Algebra.TensorProduct.includeRight : R0 →ₐ[k] FractionRing (MvPolynomial (Fin 2) k) ⊗[k] R0)
    (fun m => algebraMap (MvPolynomial (Fin 2) k) (FractionRing (MvPolynomial (Fin 2) k))
      (MvPolynomial.X m) ⊗ₜ[k] (1 : R0))

theorem rho_jj (a b : R0) (hv : AlgebraicIndependent k (genV a b)) (w : MvPolynomial (Fin 2) R0) :
    rho a b hv (jj k w) = kappa (sigmaP a b w) := by
  have h : (rho a b hv : _ →+* RatFunc (FractionRing R0)).comp (jj k) =
      (kappa (R0 := R0)).comp (sigmaP a b : MvPolynomial (Fin 2) R0 →+* Polynomial R0) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, jj, MvPolynomial.eval₂Hom_C, RingHom.coe_coe]
      rw [Algebra.TensorProduct.includeRight_apply,
        rho, Algebra.TensorProduct.lift_tmul, map_one, one_mul, fR_apply, sigmaP,
        MvPolynomial.aeval_C]
      rfl
    · intro m
      simp only [RingHom.comp_apply, jj, MvPolynomial.eval₂Hom_X', RingHom.coe_coe]
      rw [rho, Algebra.TensorProduct.lift_tmul, map_one, mul_one, fE_algebraMap,
        MvPolynomial.aeval_X, sigmaP, MvPolynomial.aeval_X]
      fin_cases m
      · simp [genV, kappa, RatFunc.algebraMap_X]
      · simp [genV, kappa, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
        ring
  exact congrArg (fun f => f w) h

theorem jj_map (p : MvPolynomial (Fin 2) k) :
    jj k (MvPolynomial.map (algebraMap k R0) p) =
      (Algebra.TensorProduct.includeLeft : FractionRing (MvPolynomial (Fin 2) k) →ₐ[k]
        FractionRing (MvPolynomial (Fin 2) k) ⊗[k] R0)
        (algebraMap (MvPolynomial (Fin 2) k) (FractionRing (MvPolynomial (Fin 2) k)) p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.map_C, jj, MvPolynomial.eval₂Hom_C]
    have hL : algebraMap (MvPolynomial (Fin 2) k) (FractionRing (MvPolynomial (Fin 2) k))
        (MvPolynomial.C c) = algebraMap k (FractionRing (MvPolynomial (Fin 2) k)) c := by
      rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin 2) k)
        (FractionRing (MvPolynomial (Fin 2) k)), MvPolynomial.algebraMap_eq]
    rw [hL, AlgHom.commutes]
    exact (Algebra.TensorProduct.includeRight : R0 →ₐ[k] FractionRing (MvPolynomial (Fin 2) k) ⊗[k] R0).commutes c
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p m hp =>
    rw [map_mul, MvPolynomial.map_X, map_mul, hp, map_mul, map_mul]
    congr 1
    rw [jj, MvPolynomial.eval₂Hom_X']
    rfl

end Rho

section Kernel

variable {k : Type*} [Field k] {R0 : Type*} [CommRing R0] [IsDomain R0] [Algebra k R0]

local notation "Ek" => FractionRing (MvPolynomial (Fin 2) k)

/-- Every element of `k(a,b) ⊗ R0` is a polynomial over `R0` divided by a nonzero element of
`k[a,b]`. -/
theorem exists_denom (z : Ek ⊗[k] R0) :
    ∃ s : MvPolynomial (Fin 2) k, s ≠ 0 ∧ ∃ w : MvPolynomial (Fin 2) R0,
      z = (Algebra.TensorProduct.includeLeft : Ek →ₐ[k] Ek ⊗[k] R0) ((algebraMap _ Ek s)⁻¹) *
        jj k w := by
  classical
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin 2) k) Ek) :=
    IsFractionRing.injective _ _
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨1, one_ne_zero, 0, by rw [map_zero, mul_zero]⟩
  | tmul e r =>
    obtain ⟨p, s, hs, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin 2) k) e
    refine ⟨s, nonZeroDivisors.ne_zero hs,
      MvPolynomial.map (algebraMap k R0) p * MvPolynomial.C r, ?_⟩
    rw [map_mul, jj_map]
    have hC : jj k (MvPolynomial.C r) = (1 : Ek) ⊗ₜ[k] r := by
      rw [jj, MvPolynomial.eval₂Hom_C]
      rfl
    rw [hC, Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      div_eq_inv_mul, one_mul]
  | add x y hx hy =>
    obtain ⟨s1, hs1, w1, rfl⟩ := hx
    obtain ⟨s2, hs2, w2, rfl⟩ := hy
    have h1 : algebraMap _ Ek s1 ≠ 0 := fun h => hs1 (hinj (h.trans (map_zero _).symm))
    have h2 : algebraMap _ Ek s2 ≠ 0 := fun h => hs2 (hinj (h.trans (map_zero _).symm))
    refine ⟨s1 * s2, mul_ne_zero hs1 hs2,
      w1 * MvPolynomial.map (algebraMap k R0) s2 + w2 * MvPolynomial.map (algebraMap k R0) s1, ?_⟩
    simp only [map_add, map_mul, jj_map]
    have e1 : (algebraMap _ Ek s1 * algebraMap _ Ek s2)⁻¹ * algebraMap _ Ek s2 =
        (algebraMap _ Ek s1)⁻¹ := by
      field_simp
    have e2 : (algebraMap _ Ek s1 * algebraMap _ Ek s2)⁻¹ * algebraMap _ Ek s1 =
        (algebraMap _ Ek s2)⁻¹ := by
      field_simp
    have g1 := congrArg (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := Ek) (B := R0)) e1
    have g2 := congrArg (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := Ek) (B := R0)) e2
    rw [map_mul] at g1 g2
    rw [← g1, ← g2]
    ring

/-- **G-core.** The kernel of `k(a,b) ⊗ R0 → Frac(R0)(X)` is generated by the pencil
polynomial. -/
theorem mem_span_of_rho_eq_zero (a b : R0) (hv : AlgebraicIndependent k (genV a b))
    (z : Ek ⊗[k] R0) (hz : rho a b hv z = 0) : z ∈ Ideal.span {jj k (ellM a b)} := by
  obtain ⟨s, hs, w, rfl⟩ := exists_denom z
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin 2) k) Ek) :=
    IsFractionRing.injective _ _
  have hs' : (algebraMap _ Ek s)⁻¹ ≠ 0 :=
    inv_ne_zero (fun h => hs (hinj (h.trans (map_zero _).symm)))
  rw [map_mul] at hz
  have hw : rho a b hv (jj k w) = 0 := by
    rcases mul_eq_zero.mp hz with h | h
    · exfalso
      apply hs'
      have h' : fE a b hv ((algebraMap _ Ek s)⁻¹) = 0 := by
        rw [← h, rho, Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.lift_tmul,
          map_one, mul_one]
      exact (map_eq_zero_iff _ (fE a b hv).toRingHom.injective).mp h'
    · exact h
  rw [rho_jj] at hw
  have hσ : sigmaP a b w = 0 := kappa_injective (hw.trans (map_zero _).symm)
  have hmem := mem_span_ellM_of_sigmaP_eq_zero a b w hσ
  have hmap : jj k w ∈ Ideal.span {jj k (ellM a b)} := by
    have := Ideal.mem_map_of_mem (jj k) hmem
    rwa [Ideal.map_span, Set.image_singleton] at this
  exact Ideal.mul_mem_left _ _ hmap

end Kernel

section Indep

open Mathproof.Problem18BertiniTwoVariable20261001

variable {k : Type*} [Field k]

/-- `X` and `x + X y` are algebraically independent in `F(X)` when `x, y` are. -/
theorem ratFunc_indep {F : Type*} [Field F] [Algebra k F] {x y : F}
    (hxy : AlgebraicIndependent k ![x, y]) :
    AlgebraicIndependent k ![(RatFunc.X : RatFunc F), RatFunc.C x + RatFunc.X * RatFunc.C y] := by
  classical
  let c : F →ₐ[k] RatFunc F := IsScalarTower.toAlgHom k F (RatFunc F)
  have hc : ∀ z : F, c z = RatFunc.C z := fun z => by
    rw [← RatFunc.algebraMap_eq_C]
    rfl
  have hcinj : Function.Injective c := c.toRingHom.injective
  have h2 : AlgebraicIndependent k ![RatFunc.C x, RatFunc.C y] := by
    have h := hxy.map' (f := c) hcinj
    convert h using 1
    funext m
    fin_cases m <;> simp [hc]
  have hne' : x ≠ y := by
    have := hxy.injective.ne (show (0 : Fin 2) ≠ 1 by decide)
    simpa using this
  have hne : (RatFunc.C x : RatFunc F) ≠ RatFunc.C y := fun h => hne' (by
    rw [← hc, ← hc] at h
    exact hcinj h)
  have h2' : AlgebraicIndepOn k id ({RatFunc.C x, RatFunc.C y} : Set (RatFunc F)) := by
    refine h2.to_subtype_range' ?_
    ext a
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩
  have hXF : Transcendental F (RatFunc.X : RatFunc F) := RatFunc.transcendental_X
  have hrange : ∀ z : RatFunc F, z ∈ c.fieldRange → IsAlgebraic F z := by
    rintro z ⟨w, rfl⟩
    exact isAlgebraic_algebraMap w
  have hle : IntermediateField.adjoin k ({RatFunc.C x, RatFunc.C y} : Set (RatFunc F)) ≤
      c.fieldRange := by
    rw [IntermediateField.adjoin_le_iff]
    intro z hz
    rcases hz with rfl | rfl
    · exact ⟨x, hc x⟩
    · exact ⟨y, hc y⟩
  have hFeq : ∀ z : RatFunc F, IsAlgebraic c.fieldRange z → IsAlgebraic F z := by
    intro z hz
    let e : F ≃+* c.fieldRange := (AlgEquiv.ofInjectiveField c).toRingEquiv
    exact (isAlgebraic_ringHom_iff_of_comp_eq e (RingHom.id (RatFunc F)) Function.injective_id
      (RingHom.ext fun _ => rfl)).mp hz
  have htr : Transcendental (IntermediateField.adjoin k
      ({RatFunc.C x, RatFunc.C y} : Set (RatFunc F))) (RatFunc.X : RatFunc F) := fun h =>
    hXF (hFeq _ (isAlgebraic_of_le hle h))
  have h3 := algebraicIndepOn_insert_of_transcendental h2' htr
  have hux : (RatFunc.X : RatFunc F) ∉ ({RatFunc.C x, RatFunc.C y} : Set (RatFunc F)) := by
    rintro (h | h)
    · exact hXF (by rw [h, ← hc]; exact isAlgebraic_algebraMap x)
    · exact hXF (by rw [h, ← hc]; exact isAlgebraic_algebraMap y)
  exact indep_u_t h3 hux hne

end Indep

section Chain

open MvPolynomial

variable {k : Type*} [Field k] {n : ℕ} (P : Ideal (MvPolynomial (Fin n) k)) [P.IsPrime]

/-- The coordinate functions on `k[x]/P`. -/
noncomputable def xi (m : Fin n) : MvPolynomial (Fin n) k ⧸ P := Ideal.Quotient.mk P (X m)

variable {Ω : Type*} [Field Ω] [Algebra k Ω]

/-- `k(a, b) → Ω`, `a ↦ u`, `b ↦ u₀`. -/
noncomputable def fOm (u u₀ : Ω) (huu : AlgebraicIndependent k ![u, u₀]) :
    FractionRing (MvPolynomial (Fin 2) k) →ₐ[k] Ω :=
  (IntermediateField.adjoin k (Set.range ![u, u₀])).val.comp huu.aevalEquivField

theorem fOm_algebraMap (u u₀ : Ω) (huu : AlgebraicIndependent k ![u, u₀])
    (p : MvPolynomial (Fin 2) k) : fOm u u₀ huu (algebraMap _ _ p) = aeval ![u, u₀] p := by
  simp [fOm]

/-- The linear-map form of `id ⊗ f`, used for flatness. -/
theorem map_id_eq_lTensor {R A B C : Type*} [Field R]
    [CommRing A] [Algebra R A] [Ring B] [Algebra R B] [CommRing C] [Algebra R C]
    (f : B →ₐ[R] C) :
    (Algebra.TensorProduct.map (AlgHom.id R A) f : A ⊗[R] B → A ⊗[R] C) =
      (f.toLinearMap.lTensor A : A ⊗[R] B → A ⊗[R] C) := by
  funext z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [Algebra.TensorProduct.map_tmul]
  | add z w hz hw => rw [map_add, map_add, hz, hw]

theorem map_id_injective {R A B C : Type*} [Field R]
    [CommRing A] [Algebra R A] [Ring B] [Algebra R B] [CommRing C] [Algebra R C]
    (f : B →ₐ[R] C) (hf : Function.Injective f) :
    Function.Injective (Algebra.TensorProduct.map (AlgHom.id R A) f) := by
  rw [map_id_eq_lTensor]
  exact Module.Flat.lTensor_preserves_injective_linearMap (M := A) f.toLinearMap hf

theorem sigmaP_ellM {R0 : Type*} [CommRing R0] (a b : R0) : sigmaP a b (ellM a b) = 0 := by
  simp [sigmaP, ellM]

/-- `Ω[x] → Ω ⊗_k (k[x]/P)`. -/
noncomputable def bc : MvPolynomial (Fin n) Ω →ₐ[k] Ω ⊗[k] (MvPolynomial (Fin n) k ⧸ P) :=
  (Algebra.TensorProduct.map (AlgHom.id k Ω) (Ideal.Quotient.mkₐ k P)).comp
    ((MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) k Ω).symm.toAlgHom.restrictScalars k)

theorem bc_apply (f : MvPolynomial (Fin n) Ω) :
    bc (Ω := Ω) P f = Algebra.TensorProduct.map (AlgHom.id k Ω) (Ideal.Quotient.mkₐ k P)
      ((MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) k Ω).symm f) := rfl

theorem bc_map (p : MvPolynomial (Fin n) k) :
    bc (Ω := Ω) P (MvPolynomial.map (algebraMap k Ω) p) =
      (1 : Ω) ⊗ₜ Ideal.Quotient.mk P p := by
  rw [bc_apply, MvPolynomial.algebraTensorAlgEquiv_symm_map, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk]

/-- The kernel of `Ω[x] → Ω ⊗_k (k[x]/P)` is `P·Ω[x]`. -/
theorem bc_eq_zero_iff (f : MvPolynomial (Fin n) Ω) :
    bc (Ω := Ω) P f = 0 ↔ f ∈ Ideal.map (MvPolynomial.map (algebraMap k Ω)) P := by
  constructor
  · intro hf
    have h2 : (MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) k Ω).symm f ∈ RingHom.ker
        (Algebra.TensorProduct.map (AlgHom.id k Ω) (Ideal.Quotient.mkₐ k P)) := by
      rw [RingHom.mem_ker, ← bc_apply]
      exact hf
    rw [Algebra.TensorProduct.lTensor_ker _ (Ideal.Quotient.mkₐ_surjective k P)] at h2
    have hker : RingHom.ker (Ideal.Quotient.mkₐ k P) = P := by
      ext x
      rw [RingHom.mem_ker, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    rw [hker] at h2
    let e0 : Ω ⊗[k] MvPolynomial (Fin n) k ≃+* MvPolynomial (Fin n) Ω :=
      (MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) k Ω).toRingEquiv
    have h2' : _ ∈ Ideal.map
        (Algebra.TensorProduct.includeRight : MvPolynomial (Fin n) k →ₐ[k] _).toRingHom P := h2
    have h3 := Ideal.mem_map_of_mem (e0 : Ω ⊗[k] MvPolynomial (Fin n) k →+* MvPolynomial (Fin n) Ω) h2'
    rw [Ideal.map_map] at h3
    have h4 : (e0 : Ω ⊗[k] MvPolynomial (Fin n) k →+* MvPolynomial (Fin n) Ω)
        ((MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) k Ω).symm f) = f :=
      (MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) k Ω).apply_symm_apply f
    rw [h4] at h3
    have hc : (e0 : Ω ⊗[k] MvPolynomial (Fin n) k →+* MvPolynomial (Fin n) Ω).comp
        (Algebra.TensorProduct.includeRight : MvPolynomial (Fin n) k →ₐ[k] _).toRingHom =
        MvPolynomial.map (algebraMap k Ω) := by
      refine RingHom.ext fun p => ?_
      show MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) k Ω ((1 : Ω) ⊗ₜ p) = _
      rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]
    rwa [hc] at h3
  · intro hf
    have hle : Ideal.map (MvPolynomial.map (algebraMap k Ω)) P ≤ RingHom.ker (bc (Ω := Ω) P) := by
      rw [Ideal.map_le_iff_le_comap]
      intro p hp
      rw [Ideal.mem_comap, RingHom.mem_ker, bc_map, Ideal.Quotient.eq_zero_iff_mem.mpr hp,
        TensorProduct.tmul_zero]
    exact hle hf

/-- **(BC)** For `k` algebraically closed and `P` prime in `k[x]`, `P·Ω[x]` is prime. -/
theorem map_prime_of_isAlgClosed [IsAlgClosed k] :
    (Ideal.map (MvPolynomial.map (algebraMap k Ω)) P).IsPrime := by
  have heq : Ideal.map (MvPolynomial.map (algebraMap k Ω)) P = RingHom.ker (bc (Ω := Ω) P) := by
    ext f
    rw [RingHom.mem_ker, bc_eq_zero_iff]
  haveI : IsDomain (Ω ⊗[k] (MvPolynomial (Fin n) k ⧸ P)) :=
    Problem18AlgClosedTensorDomain20261001.isDomain_tensor (k := k)
  rw [heq]
  exact RingHom.ker_isPrime _

/-- The section polynomial avoids `P·Ω[x]`: evaluate at a `k`-point of `V(P)`. -/
theorem ell_not_mem [IsAlgClosed k] (i j : Fin n) (u u₀ : Ω)
    (huu : AlgebraicIndependent k ![u, u₀]) :
    (X i + C u * X j - C u₀ : MvPolynomial (Fin n) Ω) ∉
      Ideal.map (MvPolynomial.map (algebraMap k Ω)) P := by
  classical
  intro hmem
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (MvPolynomial (Fin n) k ⧸ P)
  haveI : Algebra.FiniteType k (MvPolynomial (Fin n) k ⧸ P) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k P) (Ideal.Quotient.mkₐ_surjective k P)
  obtain ⟨φ0, -⟩ := Problem18AlgClosedTensorDomain20261001.exists_algHom_ker_eq (k := k) m
  let φ1 : MvPolynomial (Fin n) k →ₐ[k] k := φ0.comp (Ideal.Quotient.mkₐ k P)
  let g : Fin n → k := fun l => φ1 (X l)
  have hφ1 : ∀ p, φ1 p = MvPolynomial.eval g p := by
    intro p
    have h := DFunLike.congr_fun (MvPolynomial.aeval_unique φ1) p
    rw [h, MvPolynomial.aeval_def, Algebra.algebraMap_self]
    rfl
  let ε : MvPolynomial (Fin n) Ω →+* Ω := MvPolynomial.eval (fun l => algebraMap k Ω (g l))
  have hεP : ∀ p ∈ P, ε (MvPolynomial.map (algebraMap k Ω) p) = 0 := by
    intro p hp
    have h0 : φ1 p = 0 := by
      show φ0 (Ideal.Quotient.mkₐ k P p) = 0
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]
    have h1 : ε (MvPolynomial.map (algebraMap k Ω) p) = algebraMap k Ω (MvPolynomial.eval g p) := by
      show MvPolynomial.eval (fun l => algebraMap k Ω (g l))
        (MvPolynomial.map (algebraMap k Ω) p) = _
      rw [MvPolynomial.eval_map, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_comp_left, RingHom.comp_id]
      rfl
    rw [h1, ← hφ1, h0, map_zero]
  have hle : Ideal.map (MvPolynomial.map (algebraMap k Ω)) P ≤ RingHom.ker ε := by
    rw [Ideal.map_le_iff_le_comap]
    intro p hp
    exact hεP p hp
  have hε : ε (X i + C u * X j - C u₀) = 0 := hle hmem
  simp only [ε, map_sub, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C] at hε
  have hpoly : MvPolynomial.aeval ![u, u₀]
      (X 1 - C (g i) - C (g j) * X 0 : MvPolynomial (Fin 2) k) = 0 := by
    simp only [map_sub, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons]
    linear_combination -hε
  have hzero : (X 1 - C (g i) - C (g j) * X 0 : MvPolynomial (Fin 2) k) = 0 :=
    (algebraicIndependent_iff_injective_aeval.mp huu) (hpoly.trans (map_zero _).symm)
  have hev := congrArg (MvPolynomial.eval ![(0 : k), g i + 1]) hzero
  simp only [map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, map_zero,
    Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, mul_zero, sub_zero,
    add_sub_cancel_left] at hev
  exact one_ne_zero hev

end Chain

section Main

open MvPolynomial

variable {k : Type*} [Field k] {n : ℕ} (P : Ideal (MvPolynomial (Fin n) k)) [P.IsPrime]
variable {Ω : Type*} [Field Ω] [Algebra k Ω]

/-- B2 in the form needed by (T′): every element of `Frac(R0)(X)` integral over `k(a, b)` comes
from `k(a, b)`. -/
theorem integrallyClosed_fE [IsAlgClosed k] {R0 : Type*} [CommRing R0] [IsDomain R0]
    [Algebra k R0] (a b : R0)
    (hxy : AlgebraicIndependent k ![algebraMap R0 (FractionRing R0) a,
      algebraMap R0 (FractionRing R0) b])
    (hv : AlgebraicIndependent k (genV a b)) (z : RatFunc (FractionRing R0))
    (hz : @IsIntegral (FractionRing (MvPolynomial (Fin 2) k)) (RatFunc (FractionRing R0)) _ _
      (fE a b hv).toRingHom.toAlgebra z) :
    z ∈ Set.range (fE a b hv) := by
  letI : Algebra (FractionRing (MvPolynomial (Fin 2) k)) (RatFunc (FractionRing R0)) :=
    (fE a b hv).toRingHom.toAlgebra
  let e := hv.aevalEquivField
  have halg : IsAlgebraic (IntermediateField.adjoin k (Set.range (genV a b))) z := by
    refine (isAlgebraic_ringHom_iff_of_comp_eq e.toRingEquiv (RingHom.id _)
      Function.injective_id (RingHom.ext fun _ => rfl)).mpr hz.isAlgebraic
  have hrange : Set.range (genV a b) = ({RatFunc.X, (RatFunc.C (algebraMap R0 (FractionRing R0) a) + RatFunc.X * RatFunc.C (algebraMap R0 (FractionRing R0) b))} :
        Set (RatFunc (FractionRing R0))) :=
    Mathproof.Problem18BertiniTwoVariable20261001.range_pair _ _
  have hmem : z ∈ IntermediateField.adjoin k (Set.range (genV a b)) := by
    rw [hrange] at halg ⊢
    exact Mathproof.Problem18BertiniTwoVariable20261001.bertini_two_variable hxy halg
  refine ⟨e.symm ⟨z, hmem⟩, ?_⟩
  simp [fE, e]

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **Generic section.** For `P` prime in `k[x]` with `x_i, x_j` algebraically independent
mod `P`, and `u, u₀` algebraically independent over `k` in an algebraically closed `Ω`, the radical
of `P·Ω[x] + (x_i + u x_j − u₀)` is prime. -/
theorem radical_section_isPrime_aux [IsAlgClosed k] [IsAlgClosed Ω] (i j : Fin n)
    {R0 : Type*} [CommRing R0] [IsDomain R0] [Algebra k R0]
    (eR : (MvPolynomial (Fin n) k ⧸ P) ≃ₐ[k] R0)
    (hxy : AlgebraicIndependent k ![eR (xi P i), eR (xi P j)]) (u u₀ : Ω)
    (huu : AlgebraicIndependent k ![u, u₀]) :
    (Ideal.map (MvPolynomial.map (algebraMap k Ω)) P ⊔
      Ideal.span {(X i + C u * X j - C u₀ : MvPolynomial (Fin n) Ω)}).radical.IsPrime := by
  classical
  -- notation
  set a := eR (xi P i) with ha
  set b := eR (xi P j) with hb
  have hxy' : AlgebraicIndependent k ![algebraMap R0 (FractionRing R0) a,
      algebraMap R0 (FractionRing R0) b] := by
    have h := hxy.map' (f := IsScalarTower.toAlgHom k R0 (FractionRing R0))
      (IsFractionRing.injective R0 (FractionRing R0))
    convert h using 1
    funext m
    fin_cases m <;> rfl
  have hv : AlgebraicIndependent k (genV a b) := ratFunc_indep hxy'
  -- algebra structures over `Ek = k(a, b)`
  letI iΩ : Algebra (FractionRing (MvPolynomial (Fin 2) k)) Ω := (fOm u u₀ huu).toRingHom.toAlgebra
  haveI : IsScalarTower k (FractionRing (MvPolynomial (Fin 2) k)) Ω :=
    IsScalarTower.of_algebraMap_eq (fun c => ((fOm u u₀ huu).commutes c).symm)
  letI iF : Algebra (FractionRing (MvPolynomial (Fin 2) k)) (RatFunc (FractionRing R0)) :=
    (fE a b hv).toRingHom.toAlgebra
  haveI : IsScalarTower k (FractionRing (MvPolynomial (Fin 2) k)) (RatFunc (FractionRing R0)) :=
    IsScalarTower.of_algebraMap_eq (fun c => ((fE a b hv).commutes c).symm)
  have hE : ∀ z : RatFunc (FractionRing R0),
      IsIntegral (FractionRing (MvPolynomial (Fin 2) k)) z →
        z ∈ Set.range (algebraMap (FractionRing (MvPolynomial (Fin 2) k))
          (RatFunc (FractionRing R0))) :=
    fun z hz => integrallyClosed_fE a b hxy' hv z hz
  have hnil : (nilradical (Ω ⊗[FractionRing (MvPolynomial (Fin 2) k)]
      RatFunc (FractionRing R0))).IsPrime :=
    Problem18AlgClosedTensorDomain20261001.nilradical_isPrime_tensor hE
  -- the maps
  let g0 : MvPolynomial (Fin n) Ω ≃ₐ[Ω] Ω ⊗[k] MvPolynomial (Fin n) k :=
    (MvPolynomial.algebraTensorAlgEquiv k Ω).symm
  let eT : Ω ⊗[k] (MvPolynomial (Fin n) k ⧸ P) ≃ₐ[k] Ω ⊗[k] R0 :=
    Algebra.TensorProduct.congr AlgEquiv.refl eR
  let g1 : Ω ⊗[k] MvPolynomial (Fin n) k →ₐ[k] Ω ⊗[k] R0 :=
    eT.toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id k Ω) (Ideal.Quotient.mkₐ k P))
  let g2 : Ω ⊗[k] R0 ≃ₐ[Ω]
      Ω ⊗[FractionRing (MvPolynomial (Fin 2) k)] (FractionRing (MvPolynomial (Fin 2) k) ⊗[k] R0) :=
    (Algebra.TensorProduct.cancelBaseChange k (FractionRing (MvPolynomial (Fin 2) k)) Ω Ω R0).symm
  let rhoE : FractionRing (MvPolynomial (Fin 2) k) ⊗[k] R0 →ₐ[FractionRing (MvPolynomial (Fin 2) k)]
      RatFunc (FractionRing R0) :=
    Algebra.TensorProduct.lift (Algebra.ofId _ _) (fR k) (fun _ _ => Commute.all _ _)
  have hrhoE : ∀ z, rhoE z = rho a b hv z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul e r =>
      rw [Algebra.TensorProduct.lift_tmul, rho, Algebra.TensorProduct.lift_tmul]
      rfl
    | add z w hz hw => rw [map_add, map_add, hz, hw]
  let Iℓ : Ideal (FractionRing (MvPolynomial (Fin 2) k) ⊗[k] R0) := Ideal.span {jj k (ellM a b)}
  have hvan : ∀ z ∈ Iℓ, rhoE z = 0 := by
    intro z hz
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    rw [map_mul, hrhoE (jj k (ellM a b)), rho_jj, sigmaP_ellM, map_zero, mul_zero]
  let rbar := Ideal.Quotient.liftₐ Iℓ rhoE (fun z hz => hvan z hz)
  have hrbar : Function.Injective rbar := by
    have hinj := RingHom.lift_injective_of_ker_le_ideal Iℓ (f := rhoE.toRingHom)
      (fun z hz => hvan z hz)
      (fun z hz => mem_span_of_rho_eq_zero a b hv z ((hrhoE z).symm.trans (RingHom.mem_ker.mp hz)))
    intro x y hxy
    apply hinj
    simpa [rbar, Ideal.Quotient.liftₐ_apply] using hxy
  let q := Ideal.Quotient.mkₐ (FractionRing (MvPolynomial (Fin 2) k)) Iℓ
  let g3 := Algebra.TensorProduct.map (AlgHom.id (FractionRing (MvPolynomial (Fin 2) k)) Ω) rhoE
  have hg3 : ∀ x, g3 x = Algebra.TensorProduct.map (AlgHom.id (FractionRing (MvPolynomial (Fin 2) k)) Ω) rbar
      (Algebra.TensorProduct.map (AlgHom.id (FractionRing (MvPolynomial (Fin 2) k)) Ω) q x) := by
    intro x
    rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_id_comp, Ideal.Quotient.liftₐ_comp]
  -- the composite
  let φ : MvPolynomial (Fin n) Ω →+* Ω ⊗[FractionRing (MvPolynomial (Fin 2) k)]
      (FractionRing (MvPolynomial (Fin 2) k) ⊗[k] R0) :=
    g2.toRingEquiv.toRingHom.comp (g1.toRingHom.comp g0.toRingEquiv.toRingHom)
  let h : MvPolynomial (Fin n) Ω →+* _ := g3.toRingHom.comp φ
  have hφsurj : Function.Surjective φ :=
    g2.surjective.comp ((eT.surjective.comp (Algebra.TensorProduct.map_surjective (AlgHom.id k Ω)
      (Ideal.Quotient.mkₐ k P) Function.surjective_id (Ideal.Quotient.mkₐ_surjective k P))).comp g0.surjective)
  set ℓ : MvPolynomial (Fin n) Ω := X i + C u * X j - C u₀ with hℓ
  -- `φ ℓ` is (minus) the image of the pencil polynomial
  have hφℓ : φ ℓ = -(Algebra.TensorProduct.includeRight (jj k (ellM a b))) := by
    -- moving scalars of `k(a,b)` across the tensor sign
    have key : ∀ (c : FractionRing (MvPolynomial (Fin 2) k))
        (m : FractionRing (MvPolynomial (Fin 2) k) ⊗[k] R0),
        (fOm u u₀ huu c) ⊗ₜ[FractionRing (MvPolynomial (Fin 2) k)] m =
          (1 : Ω) ⊗ₜ (Algebra.TensorProduct.includeLeft (S := k) c * m) := by
      intro c m
      have e1 : fOm u u₀ huu c = c • (1 : Ω) := by
        rw [Algebra.smul_def, mul_one]
        rfl
      rw [e1, TensorProduct.smul_tmul]
      exact congrArg (fun z => (1 : Ω) ⊗ₜ[FractionRing (MvPolynomial (Fin 2) k)] z)
        (Algebra.smul_def c m)
    have hA : fOm u u₀ huu (algebraMap _ _ (X 0 : MvPolynomial (Fin 2) k)) = u := by
      rw [fOm_algebraMap, MvPolynomial.aeval_X]
      rfl
    have hB : fOm u u₀ huu (algebraMap _ _ (X 1 : MvPolynomial (Fin 2) k)) = u₀ := by
      rw [fOm_algebraMap, MvPolynomial.aeval_X]
      rfl
    have hC : ∀ c : Ω, g0 (C c) = c ⊗ₜ[k] (1 : MvPolynomial (Fin n) k) := by
      intro c
      rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, Algebra.TensorProduct.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply]
    have hX : ∀ m : Fin n, g0 (X m) = (1 : Ω) ⊗ₜ[k] (X m : MvPolynomial (Fin n) k) := fun m =>
      MvPolynomial.algebraTensorAlgEquiv_symm_X k Ω m
    have e0 : g0 ℓ = (1 : Ω) ⊗ₜ[k] (X i : MvPolynomial (Fin n) k) +
        u ⊗ₜ[k] (X j : MvPolynomial (Fin n) k) - u₀ ⊗ₜ[k] (1 : MvPolynomial (Fin n) k) := by
      rw [hℓ, map_sub, map_add, map_mul, hC, hC, hX, hX, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, one_mul]
    have e1 : φ ℓ = (1 : Ω) ⊗ₜ ((1 : FractionRing (MvPolynomial (Fin 2) k)) ⊗ₜ[k] a) +
        u ⊗ₜ ((1 : FractionRing (MvPolynomial (Fin 2) k)) ⊗ₜ[k] b) -
        u₀ ⊗ₜ ((1 : FractionRing (MvPolynomial (Fin 2) k)) ⊗ₜ[k] (1 : R0)) := by
      show g2 (g1 (g0 ℓ)) = _
      have hg1 : ∀ (w : Ω) (p : MvPolynomial (Fin n) k),
          g1 (w ⊗ₜ[k] p) = w ⊗ₜ[k] eR (Ideal.Quotient.mk P p) := fun w p => rfl
      rw [e0, map_sub, map_add, map_sub, map_add, hg1, hg1, hg1]
      simp only [map_one, g2, Algebra.TensorProduct.cancelBaseChange_symm_tmul]
      rfl
    rw [e1, Algebra.TensorProduct.includeRight_apply]
    have hjj : jj k (ellM a b) =
        Algebra.TensorProduct.includeLeft (S := k) (algebraMap _ _ (X 1 : MvPolynomial (Fin 2) k)) -
          ((1 : FractionRing (MvPolynomial (Fin 2) k)) ⊗ₜ[k] a +
            Algebra.TensorProduct.includeLeft (S := k) (algebraMap _ _ (X 0 : MvPolynomial (Fin 2) k)) *
              ((1 : FractionRing (MvPolynomial (Fin 2) k)) ⊗ₜ[k] b)) := by
      simp only [ellM, map_sub, map_add, map_mul, jj, MvPolynomial.eval₂Hom_X',
        MvPolynomial.eval₂Hom_C]
      rfl
    have k1 : (1 : Ω) ⊗ₜ[FractionRing (MvPolynomial (Fin 2) k)]
        Algebra.TensorProduct.includeLeft (S := k) (algebraMap (MvPolynomial (Fin 2) k)
          (FractionRing (MvPolynomial (Fin 2) k)) (X 1)) =
        u₀ ⊗ₜ ((1 : FractionRing (MvPolynomial (Fin 2) k)) ⊗ₜ[k] (1 : R0)) := by
      rw [← hB, ← Algebra.TensorProduct.one_def, key, mul_one]
    have k0 : (1 : Ω) ⊗ₜ[FractionRing (MvPolynomial (Fin 2) k)]
        (Algebra.TensorProduct.includeLeft (S := k) (algebraMap (MvPolynomial (Fin 2) k)
          (FractionRing (MvPolynomial (Fin 2) k)) (X 0)) *
          ((1 : FractionRing (MvPolynomial (Fin 2) k)) ⊗ₜ[k] b)) =
        u ⊗ₜ ((1 : FractionRing (MvPolynomial (Fin 2) k)) ⊗ₜ[k] b) := by
      rw [← hA, key]
    rw [hjj, TensorProduct.tmul_sub, TensorProduct.tmul_add, k0, k1]
    abel
  -- kernel of `φ` is `P·Ω[x]`
  have hkerφ : ∀ f, φ f = 0 → f ∈ Ideal.map (MvPolynomial.map (algebraMap k Ω)) P := fun f hf =>
    (bc_eq_zero_iff (Ω := Ω) P f).mp (eT.injective (g2.injective (by rw [map_zero, map_zero]; exact hf)))
  have hφP : ∀ p ∈ P, φ (MvPolynomial.map (algebraMap k Ω) p) = 0 := by
    intro p hp
    show g2 (eT (bc (Ω := Ω) P (MvPolynomial.map (algebraMap k Ω) p))) = 0
    rw [(bc_eq_zero_iff (Ω := Ω) P _).mpr (Ideal.mem_map_of_mem _ hp), map_zero, map_zero]
  -- the kernel of `h` is the section ideal
  have hker : ∀ f, h f = 0 ↔ f ∈ Ideal.map (MvPolynomial.map (algebraMap k Ω)) P ⊔
      Ideal.span {ℓ} := by
    intro f
    constructor
    · intro hf
      have h1 : Algebra.TensorProduct.map (AlgHom.id (FractionRing (MvPolynomial (Fin 2) k)) Ω) q (φ f) = 0 := by
        have hinj2 := map_id_injective (R := FractionRing (MvPolynomial (Fin 2) k)) (A := Ω) rbar hrbar
        apply hinj2
        rw [map_zero, ← hg3]
        exact hf
      have h2 : φ f ∈ RingHom.ker (Algebra.TensorProduct.map (AlgHom.id (FractionRing (MvPolynomial (Fin 2) k)) Ω) q) := h1
      have hkq : RingHom.ker q = Iℓ := by
        ext x
        rw [RingHom.mem_ker, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      rw [Algebra.TensorProduct.lTensor_ker _ (Ideal.Quotient.mkₐ_surjective _ Iℓ)] at h2
      rw [hkq, Ideal.map_span, Set.image_singleton] at h2
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h2
      obtain ⟨c', rfl⟩ := hφsurj c
      have hz : φ (f + c' * ℓ) = 0 := by
        have hφℓ' : φ ℓ + Algebra.TensorProduct.includeRight (jj k (ellM a b)) = 0 := by
          rw [hφℓ]
          exact neg_add_cancel _
        rw [map_add, map_mul, ← hc, ← mul_add, add_comm (Algebra.TensorProduct.includeRight _),
          hφℓ']
        exact mul_zero (φ c')
      have hmem := hkerφ _ hz
      rw [show f = (f + c' * ℓ) - c' * ℓ by ring]
      exact Ideal.sub_mem _ (Ideal.mem_sup_left hmem)
        (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))))
    · intro hf
      have hle : Ideal.map (MvPolynomial.map (algebraMap k Ω)) P ⊔ Ideal.span {ℓ} ≤ RingHom.ker h := by
        refine sup_le ?_ ?_
        · rw [Ideal.map_le_iff_le_comap]
          intro p hp
          show g3 (φ _) = 0
          rw [hφP p hp, map_zero]
        · rw [Ideal.span_le, Set.singleton_subset_iff]
          show g3 (φ ℓ) = 0
          rw [hφℓ, map_neg, Algebra.TensorProduct.includeRight_apply,
            Algebra.TensorProduct.map_tmul, hvan _ (Ideal.subset_span (Set.mem_singleton _)),
            TensorProduct.tmul_zero, neg_zero]
      exact hle hf
  -- the radical is the preimage of the nilradical
  have hrad : (Ideal.map (MvPolynomial.map (algebraMap k Ω)) P ⊔ Ideal.span {ℓ}).radical =
      Ideal.comap h (nilradical _) := by
    ext f
    rw [Ideal.mem_radical_iff, Ideal.mem_comap, mem_nilradical]
    constructor
    · rintro ⟨m, hm⟩
      exact ⟨m, by rw [← map_pow]; exact (hker _).mpr hm⟩
    · rintro ⟨m, hm⟩
      exact ⟨m, (hker _).mp (by rw [map_pow]; exact hm)⟩
  rw [hrad]
  exact Ideal.comap_isPrime h _

/-- **Generic section.** For `P` prime in `k[x]` with `x_i, x_j` algebraically independent
mod `P`, and `u, u₀` algebraically independent over `k` in an algebraically closed `Ω`, the radical
of `P·Ω[x] + (x_i + u x_j − u₀)` is prime. -/
theorem radical_section_isPrime [IsAlgClosed k] [IsAlgClosed Ω] (i j : Fin n)
    (hxy : AlgebraicIndependent k ![xi P i, xi P j]) (u u₀ : Ω)
    (huu : AlgebraicIndependent k ![u, u₀]) :
    (Ideal.map (MvPolynomial.map (algebraMap k Ω)) P ⊔
      Ideal.span {(X i + C u * X j - C u₀ : MvPolynomial (Fin n) Ω)}).radical.IsPrime :=
  radical_section_isPrime_aux P i j AlgEquiv.refl hxy u u₀ huu

end Main

section Assembly

open MvPolynomial

/-- Two elements, the second transcendental over the polynomial ring in the first, are
algebraically independent. -/
theorem indep_pair_of_transcendental {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {u u₀ : Ω}
    (hu : Transcendental K u)
    (hu₀ : Transcendental (Polynomial.aeval u : Polynomial K →ₐ[K] Ω).range u₀) :
    AlgebraicIndependent K ![u, u₀] := by
  classical
  rw [AlgebraicIndependent.iff_transcendental_adjoin_image (1 : Fin 2)]
  have hU : ∀ j : {j : Fin 2 // j ≠ 1}, j = ⟨0, by decide⟩ := by
    rintro ⟨j, hj⟩
    fin_cases j
    · rfl
    · exact absurd rfl hj
  letI : Unique {j : Fin 2 // j ≠ 1} := ⟨⟨⟨0, by decide⟩⟩, hU⟩
  refine ⟨?_, ?_⟩
  · rw [algebraicIndependent_unique_type_iff]
    exact hu
  · have himg : (![u, u₀] '' ({1}ᶜ : Set (Fin 2))) = {u} := by
      ext z
      simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨m, hm, rfl⟩
        fin_cases m
        · rfl
        · exact absurd rfl hm
      · rintro rfl
        exact ⟨0, by decide, rfl⟩
    rw [himg, Algebra.adjoin_singleton_eq_range_aeval]
    exact hu₀

/-- **B2-e (Gen).** `L` algebraically closed over `K`, `P` the unique minimal prime of the ideal of
`S` over `L`, `x_i, x_j` algebraically independent mod `P`, and `E ⊇ L` algebraically closed with
`u` transcendental over `L` and `u₀` transcendental over `L[u]`. Then the pencil section
`S ∪ {x_i + u x_j − u₀}` over `E` has a unique minimal prime `Q`, and `P·E[x] < Q`. -/
theorem section_unique_minimalPrime {K L E : Type*} [Field K] [Field L] [Algebra K L]
    [IsAlgClosed L] [Field E] [Algebra K E] [Algebra L E] [IsScalarTower K L E] [IsAlgClosed E]
    {n : ℕ} (S : Set (MvPolynomial (Fin n) K)) (P : Ideal (MvPolynomial (Fin n) L))
    (hP : (Ideal.span (MvPolynomial.map (algebraMap K L) '' S)).minimalPrimes = {P})
    (i j : Fin n)
    (hind : AlgebraicIndependent L ![Ideal.Quotient.mk P (X i), Ideal.Quotient.mk P (X j)])
    (u u₀ : E) (hu : Transcendental L u)
    (hu₀ : Transcendental (Polynomial.aeval u : Polynomial L →ₐ[L] E).range u₀) :
    ∃ Q : Ideal (MvPolynomial (Fin n) E),
      (Ideal.span (MvPolynomial.map (algebraMap K E) '' S) ⊔
          Ideal.span {(X i + C u * X j - C u₀ : MvPolynomial (Fin n) E)}).minimalPrimes = {Q} ∧
        Ideal.map (MvPolynomial.map (algebraMap L E)) P < Q := by
  classical
  set IL := Ideal.span (MvPolynomial.map (algebraMap K L) '' S) with hIL
  set IE := Ideal.span (MvPolynomial.map (algebraMap K E) '' S) with hIE
  have hradL : IL.radical = P := by
    rw [← Ideal.sInf_minimalPrimes, hP, sInf_singleton]
  haveI hPprime : P.IsPrime := by
    have : P ∈ IL.minimalPrimes := by
      rw [hP]
      exact Set.mem_singleton _
    exact this.1.1
  have huu : AlgebraicIndependent L ![u, u₀] := indep_pair_of_transcendental hu hu₀
  have hprime := radical_section_isPrime P i j hind u u₀ huu
  set ℓ : MvPolynomial (Fin n) E := X i + C u * X j - C u₀ with hℓ
  set PE := Ideal.map (MvPolynomial.map (algebraMap L E)) P with hPE
  set J := IE ⊔ Ideal.span {ℓ} with hJ
  set J' := PE ⊔ Ideal.span {ℓ} with hJ'
  have hIE_eq : IE = Ideal.map (MvPolynomial.map (algebraMap L E)) IL := by
    rw [hIE, hIL, Ideal.map_span, ← Set.image_comp]
    congr 1
    ext q
    simp only [Set.mem_image, Function.comp_apply, MvPolynomial.map_map]
    rw [← IsScalarTower.algebraMap_eq]
  have hILP : IL ≤ P := by
    rw [← hradL]
    exact Ideal.le_radical
  have hIEP : IE ≤ PE := by
    rw [hIE_eq]
    exact Ideal.map_mono hILP
  have hrad : J.radical = J'.radical := by
    apply le_antisymm
    · exact Ideal.radical_mono (sup_le_sup_right hIEP _)
    · rw [Ideal.radical_le_radical_iff]
      refine sup_le ?_ (le_trans le_sup_right Ideal.le_radical)
      obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (le_of_eq hradL.symm)
        (IsNoetherian.noetherian P)
      intro f hf
      rw [Ideal.mem_radical_iff]
      have hpow : PE ^ N ≤ J := by
        rw [hPE, ← Ideal.map_pow]
        refine le_trans (Ideal.map_mono hN) ?_
        rw [← hIE_eq]
        exact le_sup_left
      exact ⟨N, hpow (Ideal.pow_mem_pow hf N)⟩
  refine ⟨J.radical, ?_, ?_⟩
  · apply Problem18AlgClosedTensorDomain20261001.minimalPrimes_eq_radical
    rw [hrad]
    exact hprime
  · rw [SetLike.lt_iff_le_and_exists]
    refine ⟨?_, ℓ, Ideal.le_radical (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))),
      fun hmem => ell_not_mem P i j u u₀ huu hmem⟩
    rw [hrad]
    exact le_trans le_sup_left Ideal.le_radical

end Assembly

end Mathproof.Problem18BertiniSection20261001
end

-- Module 1201/1686: Mathproof.Meta.Problem18Claude.Problem18BertiniSectionWrap20261001
section
/-! # Bertini section, geometric-ideal form (item 10, B2-e wrapper)

Packages (BC) `map_prime_of_isAlgClosed` and (Gen) `section_unique_minimalPrime` in the shape of the
lead's `BertiniOutput` hypothesis (`bertiniOutput`), and restates the section ideal as the geometric
ideal of the `sectionSystem` of the mapped system. -/

namespace Mathproof.Problem18BertiniSectionWrap20261001

open MvPolynomial
open Mathproof.Problem18ClaudeSolverAssembly20261001
open Mathproof.Problem18ClaudeSectionStep20261001
open Mathproof.Problem18FrobeniusComponentCollision20260930

variable {K : Type} [Field K] [DecidableEq K] [Fintype K]

/-- **B2-e packaged for the bridge** (`BertiniOutput` shape, body spelled out): (BC) the extension
of `P` to `Ω[x]` is prime, and (Gen) the pencil section has a unique minimal prime above it. -/
theorem bertiniOutput {L : Type} [Field L] [Algebra K L] [IsAlgClosed L]
    (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] [IsAlgClosed Ω]
    (n : Nat) (u u₀ : Ω) (hu : Transcendental L u)
    (hu₀ : Transcendental (Polynomial.aeval u : Polynomial L →ₐ[L] Ω).range u₀) :
    ∀ (fs : List (MvPolynomial (Fin n) K)) (P : Ideal (MvPolynomial (Fin n) L)),
      (geometricIdeal (L := L) (systemSet fs)).minimalPrimes = {P} →
      ∀ i j : Fin n, AlgebraicIndependent L ![Ideal.Quotient.mk P (X i), Ideal.Quotient.mk P (X j)] →
        (Ideal.map (MvPolynomial.map (algebraMap L Ω)) P).IsPrime ∧
        ∃ Q : Ideal (MvPolynomial (Fin n) Ω),
          (Ideal.span (MvPolynomial.map (algebraMap K Ω) '' systemSet fs) ⊔
            Ideal.span {X i + MvPolynomial.C u * X j - MvPolynomial.C u₀}).minimalPrimes = {Q} ∧
          Ideal.map (MvPolynomial.map (algebraMap L Ω)) P < Q := by
  intro fs P hP i j hind
  haveI hPprime : P.IsPrime := by
    have hmem : P ∈ (geometricIdeal (L := L) (systemSet fs)).minimalPrimes := by
      rw [hP]
      exact Set.mem_singleton _
    exact hmem.1.1
  exact ⟨Mathproof.Problem18BertiniSection20261001.map_prime_of_isAlgClosed (Ω := Ω) P,
    Mathproof.Problem18BertiniSection20261001.section_unique_minimalPrime (K := K) (L := L) (E := Ω)
      (systemSet fs) P hP i j hind u u₀ hu hu₀⟩

end Mathproof.Problem18BertiniSectionWrap20261001
end

-- Module 1203/1686: Mathproof.Meta.Problem18Claude.Problem18SectionTemplateInstance20261001
section
/-!
# The section template as a `SectionTemplateT`

Packs the verified fixed section template (`sectionF`, its encoding, its literal-degree and
clause-length bounds and its semantics over every algebraically closed `E ⊇ K`) into the lead's
`SectionTemplateT` structure.  The unique-component hypothesis of the structure is not needed.
-/

namespace Mathproof.Problem18SectionTemplateInstance20261001

open MvPolynomial
open Mathproof.Problem18SectionTemplate20261001
open Mathproof.Problem18ClaudeSectionStepT20261001

variable {K : Type} [Field K] [DecidableEq K] [Fintype K]

/-- **The section template.** -/
noncomputable def templateT (n d : ℕ) : SectionTemplateT (K := K) n d (secC0 n d) where
  encode := encode n d
  template := sectionF n d
  degreeBound := secDegreeBound n d
  template_degree := section_template_degree n d
  clauseBound := secClauseBound n d
  template_clauses := section_template_clauses n d
  semantics := fun _ _ _ _ fs hb i j a b _ => section_semantics n d fs hb i j a b

theorem templateT_template (n d : ℕ) : (templateT (K := K) n d).template = sectionF n d := rfl

theorem templateT_encode (n d : ℕ) : (templateT (K := K) n d).encode = encode n d := rfl

theorem templateT_degreeBound (n d : ℕ) :
    (templateT (K := K) n d).degreeBound = secDegreeBound n d := rfl

theorem templateT_clauseBound (n d : ℕ) :
    (templateT (K := K) n d).clauseBound = secClauseBound n d := rfl

end Mathproof.Problem18SectionTemplateInstance20261001
end

-- Module 1204/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeDescentDegreePos20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! # Positivity of the descent degree

`descentDegree n d = n * componentSep n d` is at least one as soon as there is a variable, because
the separator degree is at least one.  This discharges the `hd` field of the bridge parts.
Lead module (Claude), 2026-10-02. -/

set_option autoImplicit false

namespace Mathproof.Problem18ClaudeDescentDegreePos20261001
open Mathproof.Problem18ComponentBounds20261001
open Mathproof.Problem18ProjectionDegree20261001
open Mathproof.Problem18ComponentParametersGeom20261001
open Mathproof.Problem18ComponentDescent20261001

theorem one_le_fiberBound (m e : Nat) (he : 1 ≤ e) : 1 ≤ fiberBound m e := by
  unfold fiberBound
  exact Nat.one_le_pow _ _ (Nat.mul_pos he (Nat.two_pow_pos _))

theorem one_le_componentSep (n d : Nat) : 1 ≤ componentSep n d := by
  unfold componentSep
  simp only [peelAcc]
  refine le_max_of_le_right ?_
  rw [Nat.sub_self, zero_add, one_mul]
  exact one_le_fiberBound _ _ (le_max_of_le_right (Nat.succ_pos _))

theorem one_le_descentDegree (n d : Nat) (hn : 1 ≤ n) : 1 ≤ descentDegree n d := by
  unfold descentDegree cpE
  exact Nat.mul_pos hn (one_le_componentSep n d)

end Mathproof.Problem18ClaudeDescentDegreePos20261001
end

-- Module 1205/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudePencilParts20261001
section
/-! # The pencil side of item 10, fully instantiated

Agent A's section template, agent B's generic pair, agent C's Bertini output and the lead's
transcendence-degree bridge are assembled into `BridgeParts`.  The only remaining hypothesis of the
unrestricted solver is the curve theorem `CurvePoint` (a rational point on an irreducible curve of
bounded degree over a large field).  Lead module (Claude), 2026-10-02. -/

set_option autoImplicit false

namespace Mathproof.Problem18ClaudePencilParts20261001
open MvPolynomial
open Mathproof.Problem18ClaudeBridgeAssembly20261001
open Mathproof.Problem18ClaudeBackendInstance20261001
open Mathproof.Problem18ClaudeGenericPair20261001
open Mathproof.Problem18ClaudeDescentDegreePos20261001
open Mathproof.Problem18SectionTemplateInstance20261001
open Mathproof.Problem18SectionTemplate20261001
open Mathproof.Problem18BertiniSectionWrap20261001
open Mathproof.Problem18ComponentDescent20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18MacaulayAlgorithm20260930
open Mathproof.Problem18PolynomialCompression20261001
open Mathproof.Problem18SmallFieldEnumeration20261001
open Mathproof.Problem18ClaudeUnrestrictedSolver20261001
open Problem18ArrayElimination20260929

variable {K : Type} [Field K] [DecidableEq K] [Fintype K]
variable (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] [Algebra.IsAlgebraic K L]

/-- Every pencil-side input instantiated; the curve theorem is the hypothesis `hC`. -/
noncomputable def pencilParts (n : Nat) (hn : 1 ≤ n) (Qc : Nat → Nat)
    (hC : ∀ d, CurvePoint (K := K) L n (descentDegree n d) (Qc d)) : BridgeParts (K := K) L n :=
  BridgeParts.ofGenericPair (genericPair K L)
    (bertiniOutput (K := K) (genericPair K L).Ω n (genericPair K L).u (genericPair K L).u₀
      (genericPair K L).trans_L (genericPair K L).trans_L₀)
    (fun d => secC0 n (descentDegree n d))
    (fun d => templateT (K := K) n (descentDegree n d))
    Qc hC (fun d => one_le_descentDegree n d hn)

end Mathproof.Problem18ClaudePencilParts20261001
end

-- Module 1206/1686: Mathproof.Meta.Problem18PlaneRelationBound20261001
section
/-! A principal-plane-ideal argument converts separately bounded projection
relations into one relation with bounded TOTAL degree. No monic equation or
integrality of the affine projection is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18PlaneRelationBound20261001
open MvPolynomial
open Mathproof.Problem18ClaudeDimensionTrdeg20261001
open Mathproof.Problem18ClaudeSectionStepT20261001
open Mathproof.Problem18ProjectionDegree20261001

variable {K : Type} [Field K]

/-- A nonzero plane prime whose quotient still has a transcendental element is
generated by a single nonzero polynomial. -/
theorem plane_prime_principal (I : Ideal (MvPolynomial (Fin 2) K)) [I.IsPrime]
    (hne : I ≠ ⊥) (hdim : 1 ≤ Algebra.trdeg K (MvPolynomial (Fin 2) K ⧸ I)) :
    ∃ s : MvPolynomial (Fin 2) K, s ≠ 0 ∧ I = Ideal.span {s} := by
  obtain ⟨s, hs, hp⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot ‹I.IsPrime› hne
  let J : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {s}
  haveI : J.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have hJ : J ≠ ⊥ := by
    intro h
    exact hp.ne_zero (Ideal.span_singleton_eq_bot.mp h)
  have hJI : J ≤ I := I.span_singleton_le_iff_mem.mpr hs
  have hlt : Algebra.trdeg K (MvPolynomial (Fin 2) K ⧸ J) < 2 := by
    have h := trdeg_quotient_lt (k := K) J hJ
    simpa [MvPolynomial.trdeg_of_isDomain] using h
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp (hlt.trans (Cardinal.natCast_lt_aleph0 (n := 2)))
  have hm2 : m < 2 := by rw [hm] at hlt; exact_mod_cast hlt
  refine ⟨s, hp.ne_zero, ?_⟩
  by_contra hne'
  have hstrict : J < I := lt_of_le_of_ne hJI (Ne.symm hne')
  obtain ⟨r, hr, he⟩ := exists_trdeg_lt_of_lt J I m hm hstrict
  rw [he] at hdim
  have hr1 : 1 ≤ r := by exact_mod_cast hdim
  omega

/-- A common generator divides each of the separately bounded witnesses, so
its total degree is bounded even when those witnesses have unbounded other degrees. -/
theorem bounded_plane_generator (I : Ideal (MvPolynomial (Fin 2) K)) [I.IsPrime]
    (hdim : 1 ≤ Algebra.trdeg K (MvPolynomial (Fin 2) K ⧸ I)) (B : Nat)
    (hrel : ∀ i : Fin 2, ∃ g : MvPolynomial (Fin 2) K,
      g ≠ 0 ∧ g ∈ I ∧ g.degreeOf i ≤ B) :
    ∃ s : MvPolynomial (Fin 2) K, s ≠ 0 ∧ s ∈ I ∧ s.totalDegree ≤ 2*B := by
  have hne : I ≠ ⊥ := by
    obtain ⟨g, hg, hmem, -⟩ := hrel 0
    intro he
    exact hg (by simpa [he] using hmem)
  obtain ⟨s, hs, he⟩ := plane_prime_principal I hne hdim
  have hdeg : ∀ i : Fin 2, s.degreeOf i ≤ B := by
    intro i
    obtain ⟨g, hg, hmem, hB⟩ := hrel i
    rw [he, Ideal.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hc0 : c ≠ 0 := by intro hz; rw [hz, mul_zero] at hc; exact hg hc
    calc
      s.degreeOf i ≤ s.degreeOf i + c.degreeOf i := Nat.le_add_right _ _
      _ = g.degreeOf i := by rw [hc, degreeOf_mul_eq hs hc0]
      _ ≤ B := hB
  refine ⟨s, hs, he ▸ Ideal.subset_span (Set.mem_singleton s), ?_⟩
  calc
    s.totalDegree ≤ ∑ i : Fin 2, s.degreeOf i := totalDegree_le_sum_degreeOf s
    _ ≤ ∑ _i : Fin 2, B := Finset.sum_le_sum fun i _ => hdeg i
    _ = 2*B := by simp [Nat.mul_comm]

end Mathproof.Problem18PlaneRelationBound20261001
end
end

-- Module 1207/1686: Mathproof.Meta.Problem18BoundedRelationDescent20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Descent preserves the existence of a NONZERO bounded relation, not merely
the zero set of a descended system. -/
noncomputable section
namespace Mathproof.Problem18BoundedRelationDescent20261001
open MvPolynomial
open Mathproof.Problem18FrobeniusIdealDescent20261001
variable {σ K L : Type*} [Finite σ] [Field K] [Fintype K] [Field L]
  [Algebra K L] [Algebra.IsAlgebraic K L]

theorem exists_nonzero_bounded_relation (I : Ideal (MvPolynomial σ L)) (D : Nat)
    (hI : I.comap (MvPolynomial.map
      (FiniteField.frobeniusAlgEquivOfAlgebraic K L).toRingEquiv.toRingHom) = I)
    (f : MvPolynomial σ L) (hf : f ≠ 0) (hfI : f ∈ I) (hfD : f.totalDegree ≤ D) :
    ∃ g : MvPolynomial σ K, g ≠ 0 ∧ g.totalDegree ≤ D ∧
      MvPolynomial.map (algebraMap K L) g ∈ I := by
  classical
  obtain ⟨gs, hgs, hspan⟩ := exists_bounded_equations_of_comap I D hI
  have hex : ∃ g ∈ gs, g ≠ 0 := by
    by_contra hn
    push Not at hn
    have hzero : Ideal.span (MvPolynomial.map (algebraMap K L) ''
        (gs : Set (MvPolynomial σ K))) = ⊥ := by
      apply bot_unique
      apply Ideal.span_le.mpr
      rintro p ⟨g, hg, rfl⟩
      simp [hn g hg]
    have hmem : f ∈ Ideal.span {p | p ∈ I ∧ p.totalDegree ≤ D} :=
      Ideal.subset_span ⟨hfI, hfD⟩
    rw [← hspan, hzero, Ideal.mem_bot] at hmem
    exact hf hmem
  obtain ⟨g, hg, hg0⟩ := hex
  exact ⟨g, hg0, (hgs g hg).1, (hgs g hg).2⟩

end Mathproof.Problem18BoundedRelationDescent20261001
end
end

-- Module 1208/1686: Mathproof.Meta.Problem18CurveProjectionRelation20261001
section
/-! Uniform TOTAL-degree relations for plane coordinate projections of an
irreducible curve, followed by nonzero Frobenius descent. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18CurveProjectionRelation20261001
open MvPolynomial
open Mathproof.Problem18PlaneRelationBound20261001
open Mathproof.Problem18ProjectionDegree20261001
open Mathproof.Problem18ComponentBounds20261001

def planeBound (n d : Nat) : Nat := 2 * fiberBound (n-1+1) (max d 1)

variable {L : Type} [Field L] {n : Nat}

theorem plane_projection_relation (G : Finset (MvPolynomial (Fin n) L)) (d : Nat)
    (hG : ∀ g ∈ G, g.totalDegree ≤ d) (hdim : DimLE G 1 1)
    (P : Ideal (MvPolynomial (Fin n) L))
    (hP : P ∈ (Ideal.span (G : Set (MvPolynomial (Fin n) L))).minimalPrimes)
    (ν : Fin 2 ↪ Fin n)
    (ht : Transcendental L (Ideal.Quotient.mk P (X (ν 1)))) :
    ∃ s : MvPolynomial (Fin 2) L,
      s ≠ 0 ∧ rename ν s ∈ P ∧ s.totalDegree ≤ planeBound n d := by
  haveI : P.IsPrime := hP.isPrime
  let I := P.comap (rename ν : MvPolynomial (Fin 2) L →ₐ[L] _).toRingHom
  haveI : I.IsPrime := Ideal.comap_isPrime _ P
  let φ : (MvPolynomial (Fin 2) L ⧸ I) →ₐ[L] (MvPolynomial (Fin n) L ⧸ P) :=
    Ideal.quotientMapₐ P (rename ν) le_rfl
  have ht' : Transcendental L (Ideal.Quotient.mk I (X (1 : Fin 2))) := by
    intro ha
    apply ht
    simpa [φ] using ha.algHom φ
  have hI : 1 ≤ Algebra.trdeg L (MvPolynomial (Fin 2) L ⧸ I) := by
    have hi := (algebraicIndependent_iff_transcendental.mpr ht').cardinalMk_le_trdeg
    simpa using hi
  have hrel : ∀ i : Fin 2, ∃ g : MvPolynomial (Fin 2) L,
      g ≠ 0 ∧ g ∈ I ∧ g.degreeOf i ≤ fiberBound (n-1+1) (max d 1) := by
    intro i
    obtain ⟨g, hg0, hdeg, hg⟩ := exists_index_relation G 1 d 0 hG (by simp)
      hdim ν P hP P.one_notMem i
    exact ⟨g, hg0, hg, by simpa using hdeg⟩
  obtain ⟨s, hs, hmem, hdeg⟩ := bounded_plane_generator I hI _ hrel
  exact ⟨s, hs, hmem, hdeg⟩

variable {K : Type} [Field K] [Fintype K] [Algebra K L] [Algebra.IsAlgebraic K L]

theorem fixed_plane_projection_relation (G : Finset (MvPolynomial (Fin n) L)) (d : Nat)
    (hG : ∀ g ∈ G, g.totalDegree ≤ d) (hdim : DimLE G 1 1)
    (P : Ideal (MvPolynomial (Fin n) L))
    (hP : P ∈ (Ideal.span (G : Set (MvPolynomial (Fin n) L))).minimalPrimes)
    (hfix : P.comap (MvPolynomial.map
      (FiniteField.frobeniusAlgEquivOfAlgebraic K L).toRingEquiv.toRingHom) = P)
    (ν : Fin 2 ↪ Fin n)
    (ht : Transcendental L (Ideal.Quotient.mk P (X (ν 1)))) :
    ∃ s : MvPolynomial (Fin 2) K, s ≠ 0 ∧ s.totalDegree ≤ planeBound n d ∧
      rename ν (MvPolynomial.map (algebraMap K L) s) ∈ P := by
  obtain ⟨s, hs, hmem, hdeg⟩ := plane_projection_relation G d hG hdim P hP ν ht
  let I := P.comap (rename ν : MvPolynomial (Fin 2) L →ₐ[L] _).toRingHom
  have hI : I.comap (MvPolynomial.map
      (FiniteField.frobeniusAlgEquivOfAlgebraic K L).toRingEquiv.toRingHom) = I := by
    ext g
    change rename ν (MvPolynomial.map _ g) ∈ P ↔ rename ν g ∈ P
    rw [← MvPolynomial.map_rename]
    change rename ν g ∈ P.comap (MvPolynomial.map _) ↔ rename ν g ∈ P
    rw [hfix]
  exact Problem18BoundedRelationDescent20261001.exists_nonzero_bounded_relation
    I (planeBound n d) hI s hs hmem hdeg

end Mathproof.Problem18CurveProjectionRelation20261001
end
end

-- Module 1209/1686: Mathproof.Meta.Problem18ActualCoordinateRelation20261001
section
/-! Bounded plane relations evaluated on the literal coordinate fraction field. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18ActualCoordinateRelation20261001
open MvPolynomial
open Mathproof.Problem18FixedComponentCoordinateField20261001
open Mathproof.Problem18CurveProjectionRelation20261001
open Mathproof.Problem18ProjectionDegree20261001
variable {K L : Type} [Field K] [Fintype K] [Field L] [Algebra K L]
  [Algebra.IsAlgebraic K L] [IsAlgClosed L] {n : Nat}

theorem geometric_coordinate_transcendental
    (P : Ideal (MvPolynomial (Fin n) L)) [P.IsPrime] (i : Fin n)
    (ht : Transcendental K (coordinate (K := K) P i)) :
    Transcendental L (Ideal.Quotient.mk P (X i)) := by
  let φ : CoordinateRing (K := K) P →ₐ[K] (MvPolynomial (Fin n) L ⧸ P) :=
    Ideal.quotientMapₐ P (MvPolynomial.mapAlgHom (Algebra.ofId K L)) le_rfl
  have hφ : Function.Injective φ := Ideal.quotientMap_injective
  have ht0 : Transcendental K (Ideal.Quotient.mk (descendedIdeal (K := K) P) (X i)) := by
    intro ha
    apply ht
    exact ha.algHom (IsScalarTower.toAlgHom K (CoordinateRing (K := K) P)
      (CoordinateField (K := K) P))
  have ht1 : Transcendental K (Ideal.Quotient.mk P (X i)) := by
    have h := (isAlgebraic_algHom_iff φ hφ).not.mpr ht0
    simpa [Transcendental, φ, MvPolynomial.mapAlgHom_apply] using h
  exact ht1.extendScalars L

theorem distinct_coordinate_relation
    (G : Finset (MvPolynomial (Fin n) L)) (d : Nat)
    (hG : ∀ g ∈ G, g.totalDegree ≤ d) (hdim : DimLE G 1 1)
    (P : Ideal (MvPolynomial (Fin n) L)) [P.IsPrime]
    (hP : P ∈ (Ideal.span (G : Set (MvPolynomial (Fin n) L))).minimalPrimes)
    (hfix : P.comap (MvPolynomial.map
      (FiniteField.frobeniusAlgEquivOfAlgebraic K L).toRingEquiv.toRingHom) = P)
    (i j : Fin n) (hji : j ≠ i)
    (ht : Transcendental K (coordinate (K := K) P i)) :
    ∃ s : MvPolynomial (Fin 2) K, s ≠ 0 ∧ s.totalDegree ≤ planeBound n d ∧
      aeval ![coordinate (K := K) P j, coordinate (K := K) P i] s = 0 := by
  classical
  let ν : Fin 2 ↪ Fin n := ⟨![j,i], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all⟩
  have htrans : Transcendental L (Ideal.Quotient.mk P (X (ν 1))) := by
    simpa [ν] using geometric_coordinate_transcendental P i ht
  obtain ⟨s, hs, hdeg, hmem⟩ := fixed_plane_projection_relation
    (K := K) G d hG hdim P hP hfix ν htrans
  refine ⟨s, hs, hdeg, ?_⟩
  have hmem' : MvPolynomial.map (algebraMap K L) (rename ν s) ∈ P := by
    simpa only [map_rename] using hmem
  have hz := coordinate_relation P (rename ν s) hmem'
  rw [aeval_rename] at hz
  have hv : (coordinate (K := K) P) ∘ ν =
      ![coordinate (K := K) P j, coordinate (K := K) P i] := by
    funext k
    fin_cases k <;> rfl
  rwa [hv] at hz

end Mathproof.Problem18ActualCoordinateRelation20261001
end
end

-- Module 1210/1686: Mathproof.Meta.Problem18BivariateCoefficients20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! A bounded nonzero bivariate relation gives bounded univariate coefficients,
without assuming monicity or integrality of the dependent coordinate. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18BivariateCoefficients20261001
open MvPolynomial
variable {K F : Type*} [Field K] [Field F] [Algebra K F]

def asPolynomial : MvPolynomial (Fin 2) K ≃ₐ[K] Polynomial (Polynomial K) :=
  (finSuccEquiv K 1).trans (Polynomial.mapAlgEquiv (uniqueAlgEquiv K (Fin 1)))

theorem unique_degree_le (f : MvPolynomial (Fin 1) K) :
    (uniqueAlgEquiv K (Fin 1) f).natDegree ≤ f.totalDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [coeff_uniqueAlgEquiv]
  apply coeff_eq_zero_of_totalDegree_lt
  change f.totalDegree < (Finsupp.single (0 : Fin 1) k).sum (fun _ m => m)
  rw [Finsupp.sum_single_index]
  · exact hk
  · rfl

theorem coefficient_degree_le (f : MvPolynomial (Fin 2) K) (i : Nat) :
    ((asPolynomial f).coeff i).natDegree ≤ f.totalDegree := by
  change ((Polynomial.map (uniqueAlgEquiv K (Fin 1)).toRingHom
    (finSuccEquiv K 1 f)).coeff i).natDegree ≤ _
  rw [Polynomial.coeff_map]
  apply (unique_degree_le _).trans
  by_cases hi : (finSuccEquiv K 1 f).coeff i = 0
  · simp [hi]
  · exact (Nat.le_add_right _ _).trans (totalDegree_coeff_finSuccEquiv_add_le f i hi)

theorem asPolynomial_degree_le (f : MvPolynomial (Fin 2) K) :
    (asPolynomial f).natDegree ≤ f.totalDegree := by
  change (Polynomial.map (uniqueAlgEquiv K (Fin 1)).toRingHom
    (finSuccEquiv K 1 f)).natDegree ≤ _
  apply Polynomial.natDegree_map_le.trans
  rw [natDegree_finSuccEquiv]
  exact degreeOf_le_totalDegree f 0

theorem asPolynomial_eval (f : MvPolynomial (Fin 2) K) (t y : F) :
    (asPolynomial f).eval₂ (Polynomial.aeval t).toRingHom y =
      aeval ![y,t] f := by
  let φ : MvPolynomial (Fin 2) K →ₐ[K] F :=
    (Polynomial.aevalTower (Polynomial.aeval t) y).comp (asPolynomial.toAlgHom)
  have he : φ = aeval ![y,t] := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [aeval_X]
    fin_cases i
    · change (Polynomial.map (uniqueAlgEquiv K (Fin 1)).toRingHom
        (finSuccEquiv K 1 (X 0))).eval₂ (Polynomial.aeval t).toRingHom y = y
      rw [finSuccEquiv_X_zero, Polynomial.map_X, Polynomial.eval₂_X]
    · change (Polynomial.map (uniqueAlgEquiv K (Fin 1)).toRingHom
        (finSuccEquiv K 1 (X (Fin.succ (0 : Fin 1))))).eval₂
          (Polynomial.aeval t).toRingHom y = t
      rw [finSuccEquiv_X_succ, Polynomial.map_C, Polynomial.eval₂_C]
      simp [uniqueAlgEquiv_apply]
  exact DFunLike.congr_fun he f

/-- Both the exponent and every coefficient degree are bounded by the total
degree of the literal nonzero relation. -/
theorem bounded_coefficients (f : MvPolynomial (Fin 2) K) (hf : f ≠ 0)
    (t y : F) (he : aeval ![y,t] f = 0) (B : Nat) (hB : f.totalDegree ≤ B) :
    ∃ (h : Nat) (c : Fin h → Polynomial K) (a : Polynomial K),
      h ≤ B ∧ a ≠ 0 ∧ a.natDegree ≤ B ∧ (∀ k, (c k).natDegree ≤ B) ∧
      Polynomial.aeval t a * y ^ h +
        ∑ k : Fin h, Polynomial.aeval t (c k) * y ^ k.val = 0 := by
  let q := asPolynomial f
  have hq : q ≠ 0 := by
    intro hq0
    apply hf
    apply (asPolynomial (K := K)).injective
    simpa only [map_zero] using hq0
  refine ⟨q.natDegree, fun k => q.coeff k.val, q.leadingCoeff,
    (asPolynomial_degree_le f).trans hB, Polynomial.leadingCoeff_ne_zero.mpr hq,
    (coefficient_degree_le f q.natDegree).trans hB,
    fun k => (coefficient_degree_le f k.val).trans hB, ?_⟩
  have hev : q.eval₂ (Polynomial.aeval t).toRingHom y = 0 :=
    (asPolynomial_eval f t y).trans he
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ] at hev
  rw [← Fin.sum_univ_eq_sum_range] at hev
  simpa only [Polynomial.leadingCoeff, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, add_comm] using hev

end Mathproof.Problem18BivariateCoefficients20261001
end
end

-- Module 1211/1686: Mathproof.Meta.Problem18FiniteGeneratorDegree20261001
section
/-! A uniform degree bound from bounded equations for a prescribed finite
generating family. No primitive-element or separability assumption is needed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18FiniteGeneratorDegree20261001
open Module
variable {K F ι : Type*} [Field K] [Field F] [Algebra K F]

theorem finrank_adjoin_singleton_le (x : F) (p : Polynomial K) (hp : p ≠ 0)
    (hx : Polynomial.aeval x p = 0) :
    finrank K (Algebra.adjoin K {x}) ≤ p.natDegree := by
  have hi : IsIntegral K x := (show IsAlgebraic K x from ⟨p, hp, hx⟩).isIntegral
  rw [(Algebra.adjoin.powerBasis hi).finrank]
  exact Polynomial.natDegree_le_of_dvd (minpoly.dvd K x hx) hp

theorem finrank_adjoin_image_le (y : ι → F) (s : Finset ι) (B : Nat)
    (hb : ∀ i ∈ s, finrank K (Algebra.adjoin K {y i}) ≤ B) :
    finrank K (Algebra.adjoin K (y '' (s : Set ι))) ≤ B ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Set.image_empty, Algebra.adjoin_empty, Subalgebra.finrank_bot]
    simp
  | @insert a s ha ih =>
    rw [Finset.coe_insert, Set.image_insert_eq, Set.insert_eq, Algebra.adjoin_union]
    apply (Subalgebra.finrank_sup_le_of_free _ _).trans
    calc
      _ ≤ B * B ^ s.card := Nat.mul_le_mul (hb a (by simp))
        (ih fun i hi => hb i (by simp [hi]))
      _ = _ := by rw [Finset.card_insert_of_notMem ha, pow_succ, Nat.mul_comm]

theorem field_degree_le [Fintype ι] (y : ι → F) (B : Nat)
    (hgen : IntermediateField.adjoin K (Set.range y) = ⊤)
    (hrel : ∀ i, ∃ p : Polynomial K, p ≠ 0 ∧
      Polynomial.aeval (y i) p = 0 ∧ p.natDegree ≤ B) :
    finrank K F ≤ B ^ Fintype.card ι := by
  classical
  have halg : ∀ x ∈ Set.range y, IsAlgebraic K x := by
    rintro x ⟨i, rfl⟩
    obtain ⟨p, hp, he, -⟩ := hrel i
    exact ⟨p, hp, he⟩
  have htop : Algebra.adjoin K (Set.range y) = ⊤ := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg, hgen]
    rfl
  have hb : ∀ i ∈ (Finset.univ : Finset ι),
      finrank K (Algebra.adjoin K {y i}) ≤ B := by
    intro i _
    obtain ⟨p, hp, he, hd⟩ := hrel i
    exact (finrank_adjoin_singleton_le (y i) p hp he).trans hd
  have h := finrank_adjoin_image_le y Finset.univ B hb
  rw [Finset.coe_univ, Set.image_univ, htop] at h
  rw [(Subalgebra.topEquiv : (⊤ : Subalgebra K F) ≃ₐ[K] F).toLinearEquiv.finrank_eq] at h
  simpa using h

end Mathproof.Problem18FiniteGeneratorDegree20261001
end
end

-- Module 1212/1686: Mathproof.Meta.Problem18BivariateFieldDegree20261001
section
/-! Nonzero bivariate equations remain nonzero over the actual parameter field.
Consequently a generating tuple with bounded equations has uniformly bounded degree. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18BivariateFieldDegree20261001
open MvPolynomial IntermediateField
open scoped IntermediateField
open Mathproof.Problem18BivariateCoefficients20261001
variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem relation_over_parameter (t y : F) (ht : Transcendental K t)
    (s : MvPolynomial (Fin 2) K) (hs : s ≠ 0)
    (he : aeval ![y,t] s = 0) :
    ∃ p : Polynomial K⟮t⟯, p ≠ 0 ∧ Polynomial.aeval y p = 0 ∧
      p.natDegree ≤ s.totalDegree := by
  let E := K⟮t⟯
  let t₀ : E := ⟨t, mem_adjoin_simple_self K t⟩
  have ht₀ : Transcendental K t₀ := by
    intro ha
    exact ht (ha.algHom E.val)
  let ψ : Polynomial K →+* E := (Polynomial.aeval t₀).toRingHom
  let p := Polynomial.map ψ (asPolynomial s)
  have hp : p ≠ 0 := by
    apply (Polynomial.map_ne_zero_iff (transcendental_iff_injective.mp ht₀)).mpr
    intro hzero
    apply hs
    apply (asPolynomial (K := K)).injective
    simpa only [map_zero] using hzero
  have hc : (algebraMap E F).comp ψ = (Polynomial.aeval t).toRingHom := by
    have h : E.val.comp (Polynomial.aeval t₀) = Polynomial.aeval t := by
      ext
      simp [t₀]
    exact congrArg AlgHom.toRingHom h
  refine ⟨p, hp, ?_, Polynomial.natDegree_map_le.trans (asPolynomial_degree_le s)⟩
  change p.eval₂ (algebraMap E F) y = 0
  rw [Polynomial.eval₂_map, hc]
  exact (asPolynomial_eval s t y).trans he

theorem degree_le_of_bivariate_relations {ι : Type*} [Fintype ι]
    (y : ι → F) (t : F) (ht : Transcendental K t) (B : Nat)
    (hgen : IntermediateField.adjoin K (Set.range y) = ⊤)
    (hrel : ∀ i, ∃ s : MvPolynomial (Fin 2) K, s ≠ 0 ∧
      s.totalDegree ≤ B ∧ aeval ![y i,t] s = 0) :
    Module.finrank K⟮t⟯ F ≤ B ^ Fintype.card ι := by
  apply Problem18FiniteGeneratorDegree20261001.field_degree_le y B
    (IntermediateField.adjoin_eq_top_of_adjoin_eq_top K hgen)
  intro i
  obtain ⟨s, hs, hd, he⟩ := hrel i
  obtain ⟨p, hp, he', hd'⟩ := relation_over_parameter t (y i) ht s hs he
  exact ⟨p, hp, he', hd'.trans hd⟩

end Mathproof.Problem18BivariateFieldDegree20261001
end
end

-- Module 1213/1686: Mathproof.Meta.Problem18CurveUniformRelations20261001
section
/-! Uniform coefficient and extension-degree bounds for the actual coordinate
field of a fixed curve component. No bounded-relation or degree oracle remains. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 40000
namespace Mathproof.Problem18CurveUniformRelations20261001
open MvPolynomial
open scoped IntermediateField
open Mathproof.Problem18FixedComponentCoordinateField20261001
open Mathproof.Problem18ActualCoordinateRelation20261001
open Mathproof.Problem18CurveProjectionRelation20261001
open Mathproof.Problem18ProjectionDegree20261001
variable {K L : Type} [Field K] [Fintype K] [Field L] [Algebra K L]
  [Algebra.IsAlgebraic K L] [IsAlgClosed L] {n : Nat}

-- Keep arithmetic on an abstract field when elaborating these predicates.
-- Applying them to the actual field does not re-elaborate every operation.
def CoefficientRelation {F : Type*} [Field F] [Algebra K F] (B : Nat) (t y : F) : Prop :=
  ∃ (h : Nat) (c : Fin h → Polynomial K) (a : Polynomial K),
    h ≤ B ∧ a ≠ 0 ∧ a.natDegree ≤ B ∧ (∀ k, (c k).natDegree ≤ B) ∧
    Polynomial.aeval t a * y ^ h +
      ∑ k : Fin h, Polynomial.aeval t (c k) * y ^ k.val = 0

def parameterDegree {F : Type*} [Field F] [Algebra K F] (t : F) : Nat :=
  Module.finrank K⟮t⟯ F

private theorem diagonal_relation {F : Type*} [Field F] [Algebra K F] (t : F) :
    aeval ![t,t] (X (0 : Fin 2) - X 1 : MvPolynomial (Fin 2) K) = 0 := by
  simp

def coefficientBound (n d : Nat) := max 1 (planeBound n d)

theorem coordinate_bivariate_relations
    (G : Finset (MvPolynomial (Fin n) L)) (d : Nat)
    (hG : ∀ g ∈ G, g.totalDegree ≤ d) (hdim : DimLE G 1 1)
    (P : Ideal (MvPolynomial (Fin n) L)) [P.IsPrime]
    (hP : P ∈ (Ideal.span (G : Set (MvPolynomial (Fin n) L))).minimalPrimes)
    (hfix : P.comap (MvPolynomial.map
      (FiniteField.frobeniusAlgEquivOfAlgebraic K L).toRingEquiv.toRingHom) = P)
    (i : Fin n) (ht : Transcendental K (coordinate (K := K) P i)) :
    ∀ j, ∃ s : MvPolynomial (Fin 2) K, s ≠ 0 ∧
      s.totalDegree ≤ coefficientBound n d ∧
      aeval ![coordinate (K := K) P j, coordinate (K := K) P i] s = 0 := by
  intro j
  by_cases hji : j = i
  · subst j
    refine ⟨X 0 - X 1, ?_, ?_, diagonal_relation (coordinate (K := K) P i)⟩
    · exact sub_ne_zero.mpr (X_injective.ne (by decide))
    · apply (totalDegree_sub _ _).trans
      rw [totalDegree_X, totalDegree_X, max_self]
      exact le_max_left _ _
  · obtain ⟨s, hs, hd, he⟩ := distinct_coordinate_relation G d hG hdim P hP hfix i j hji ht
    exact ⟨s, hs, hd.trans (le_max_right _ _), he⟩

/-- H2, with the dependent exponent bounded as well as every coefficient. -/
theorem coordinate_coefficients
    (G : Finset (MvPolynomial (Fin n) L)) (d : Nat)
    (hG : ∀ g ∈ G, g.totalDegree ≤ d) (hdim : DimLE G 1 1)
    (P : Ideal (MvPolynomial (Fin n) L)) [P.IsPrime]
    (hP : P ∈ (Ideal.span (G : Set (MvPolynomial (Fin n) L))).minimalPrimes)
    (hfix : P.comap (MvPolynomial.map
      (FiniteField.frobeniusAlgEquivOfAlgebraic K L).toRingEquiv.toRingHom) = P)
    (i : Fin n) (ht : Transcendental K (coordinate (K := K) P i)) :
    ∀ j, CoefficientRelation (K := K) (coefficientBound n d)
      (coordinate (K := K) P i) (coordinate (K := K) P j) := by
  intro j
  obtain ⟨s, hs, hd, he⟩ := coordinate_bivariate_relations G d hG hdim P hP hfix i ht j
  exact Problem18BivariateCoefficients20261001.bounded_coefficients s hs _ _ he _ hd

/-- H3 on the literal coordinate field, uniform in the finite base field. -/
theorem coordinate_field_degree
    (G : Finset (MvPolynomial (Fin n) L)) (d : Nat)
    (hG : ∀ g ∈ G, g.totalDegree ≤ d) (hdim : DimLE G 1 1)
    (P : Ideal (MvPolynomial (Fin n) L)) [P.IsPrime]
    (hP : P ∈ (Ideal.span (G : Set (MvPolynomial (Fin n) L))).minimalPrimes)
    (hfix : P.comap (MvPolynomial.map
      (FiniteField.frobeniusAlgEquivOfAlgebraic K L).toRingEquiv.toRingHom) = P)
    (i : Fin n) (ht : Transcendental K (coordinate (K := K) P i)) :
    parameterDegree (K := K) (coordinate (K := K) P i) ≤
      (coefficientBound n d) ^ n := by
  simpa only [parameterDegree, Fintype.card_fin] using
    Problem18BivariateFieldDegree20261001.degree_le_of_bivariate_relations
    (coordinate (K := K) P) _ ht (coefficientBound n d)
    (Problem18FixedCurveOriginalCoordinate20261001.coordinate_adjoin_eq_top P)
    (coordinate_bivariate_relations G d hG hdim P hP hfix i ht)

end Mathproof.Problem18CurveUniformRelations20261001
end
end

-- Module 1214/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeCurveAssembly20261001
section
/-! # Curve case: from place counts to a rational point

On the coordinate field of a Frobenius-fixed component `P` (ChatGPT's
`Problem18FixedComponentCoordinateField20261001`), the degree-one places split into those regular
at every coordinate and those with a pole at some coordinate.  If the second kind are fewer than
the degree-one places, a regular degree-one place exists and `point_of_regular_place` produces a
rational point of every equation in `P`, hence of the original system.  The numerical inputs
(Weil lower bound, pole count, genus bound) enter only through the single inequality
`Nat.card PolarPlaces < Nat.card DegreeOnePlaces`.  Lead module (Claude), 2026-10-02. -/

set_option autoImplicit false

namespace Mathproof.Problem18ClaudeCurveAssembly20261001
open MvPolynomial FunctionField
open Mathproof.Problem18FixedComponentCoordinateField20261001
open Mathproof.Problem18FrobeniusComponentCollision20260930
open Mathproof.Problem18ClaudeSolverAssembly20261001
open Mathproof.Problem18ClaudePointBridge20261001

variable {σ K L : Type*} [Finite σ] [Field K] [Fintype K] [Field L]
  [Algebra K L] [Algebra.IsAlgebraic K L] [IsAlgClosed L]

/-! ## Three kinds of degree-one places -/

/-! ## The rational point -/

section Ground
variable {K L : Type} [Field K] [Fintype K] [DecidableEq K] [Field L] [Algebra K L]
  [IsAlgClosed L] [Algebra.IsAlgebraic K L]

/-- The unique component is Frobenius-fixed, in the form used by the coordinate-field module. -/
theorem fixed_of_unique {n : Nat} (fs : List (MvPolynomial (Fin n) K))
    (P : Ideal (MvPolynomial (Fin n) L))
    (hP : (geometricIdeal (L := L) (systemSet fs)).minimalPrimes = {P}) :
    P.comap (MvPolynomial.map
      (FiniteField.frobeniusAlgEquivOfAlgebraic K L).toRingEquiv.toRingHom) = P := by
  have h := unique_component_fixed L fs P hP
  first
    | exact h
    | (ext x; exact Ideal.mem_comap.trans (Ideal.mem_comap.trans Iff.rfl).symm |>.trans
        (by rw [← Ideal.ext_iff.mp h x]; rfl))

end Ground

end Mathproof.Problem18ClaudeCurveAssembly20261001
end

-- Module 1215/1686: Mathproof.Meta.Problem18CurveQuantitativeInputs20261001
section
/-! Actual suppliers of H2 and H3 in the shared curve-point contract. Bounds
depend only on the number of variables and input degree, not on the field. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 60000
namespace Mathproof.Problem18CurveQuantitativeInputs20261001
open MvPolynomial
open Mathproof.Problem18CurveUniformRelations20261001
open Mathproof.Problem18FixedComponentCoordinateField20261001
open Mathproof.Problem18ClaudeCurveInputs20261001
open Mathproof.Problem18ClaudeSolverAssembly20261001
open Mathproof.Problem18ClaudePointBridge20261001
open Mathproof.Problem18FrobeniusComponentCollision20260930
open Mathproof.Problem18ProjectionDegree20261001
variable {K L : Type} [Field K] [Fintype K] [Field L] [Algebra K L]
  [Algebra.IsAlgebraic K L] [IsAlgClosed L]

def degreeBound (n d : Nat) := max (coefficientBound n d) ((coefficientBound n d)^n)

theorem geometric_presentation {n d : Nat} (fs : List (MvPolynomial (Fin n) K))
    (hb : Bounded d fs) (P : Ideal (MvPolynomial (Fin n) L))
    (hu : (geometricIdeal (L := L) (systemSet fs)).minimalPrimes = {P})
    (hd : Algebra.trdeg L (MvPolynomial (Fin n) L ⧸ P) = 1) :
    ∃ G : Finset (MvPolynomial (Fin n) L),
      (∀ g ∈ G, g.totalDegree ≤ d) ∧ DimLE G 1 1 ∧
      P ∈ (Ideal.span (G : Set (MvPolynomial (Fin n) L))).minimalPrimes := by
  classical
  let G := fs.toFinset.image (MvPolynomial.map (algebraMap K L))
  have hset : (G : Set (MvPolynomial (Fin n) L)) =
      MvPolynomial.map (algebraMap K L) '' systemSet fs := by
    ext g
    simp [G, systemSet]
  have he : Ideal.span (G : Set (MvPolynomial (Fin n) L)) =
      geometricIdeal (L := L) (systemSet fs) := by rw [hset]; rfl
  refine ⟨G, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hg
    rw [Problem18FrobeniusIdealDescent20261001.totalDegree_map_field]
    exact hb f (List.mem_toFinset.mp hf)
  · intro Q hQ _
    rw [he, hu, Set.mem_singleton_iff] at hQ
    subst Q
    exact hd.le
  · rw [he, hu]
    exact Set.mem_singleton P

/-- The shared H2 contract, including its requested dependent-degree cap. -/
theorem coordRelations (n d : Nat) :
    CoordRelations (K := K) (L := L) n d (coefficientBound n d) (degreeBound n d) := by
  classical
  intro fs hb P _ hu hd i ht j
  obtain ⟨G, hG, hdim, hP⟩ := geometric_presentation fs hb P hu hd
  have hf := Problem18ClaudeCurveAssembly20261001.fixed_of_unique fs P hu
  obtain ⟨h, c, a, hh, ha, haB, hc, he⟩ :=
    coordinate_coefficients G d hG hdim P hP hf i ht j
  exact ⟨h, hh.trans (le_max_left _ _), c, a, ha, haB, hc, he⟩

/-- The shared H3 contract on the literal coordinate field. -/
theorem coordDegree (n d : Nat) :
    CoordDegree (K := K) (L := L) n d (degreeBound n d) := by
  classical
  intro fs hb P _ hu hd i ht
  obtain ⟨G, hG, hdim, hP⟩ := geometric_presentation fs hb P hu hd
  have hf := Problem18ClaudeCurveAssembly20261001.fixed_of_unique fs P hu
  exact (coordinate_field_degree G d hG hdim P hP hf i ht).trans (le_max_right _ _)

end Mathproof.Problem18CurveQuantitativeInputs20261001
end
end

-- Module 1276/1686: Mathproof.Meta.Problem18Claude.Problem18CurvePointLowerBound20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! The Weil bound for degree-one places: Bombieri's cover average applied to the actual
normal closure over every constant field extension, then the zeta radius descent. -/
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18CurvePointLowerBound20261001
open Module FunctionField FunctionField.Chart IntermediateField
open Problem18ConstantFieldDegree20260930 Problem18PlaceRestriction20260930
  Problem18RationalPlaceDescent20260930 Problem18ConstantRationalLift20260930
  Problem18ConstantRationalPointCount20260930 Problem18ConstantExtensionChart20260930
  Problem18ConstantExtensionInside20260930 Problem18ConstantExtensionGenus20260930
  Problem18ConstantExtensionExact20260930 Problem18ConstantExtensionGalois20260930
  Problem18ConstantTensorTwist20260930 Problem18NormalFunctionFieldCover20260930
  Problem18FullConstantField20260930 Problem18ZetaClosedPointPowerSum20260930
  Problem18DegreeOneDivisorDescent20260930 Problem18CurveCoverAverage20261001
open scoped Polynomial RatFunc
attribute [local instance] Polynomial.algebra

/-! ### Charts with a common coordinate form a tower -/

section ChartTower
variable (A B L : Type*) [Field A] [Field B] [Field L] [Algebra A B] [Algebra A L]
  [Algebra B L] [IsScalarTower A B L] [Algebra A⟮X⟯ L] [Algebra B⟮X⟯ L]
  [IsScalarTower A A⟮X⟯ L] [IsScalarTower B B⟮X⟯ L]

theorem chart_tower (hX : algebraMap A⟮X⟯ L RatFunc.X = algebraMap B⟮X⟯ L RatFunc.X) :
    @IsScalarTower A⟮X⟯ B⟮X⟯ L (inferInstance : Algebra A⟮X⟯ B⟮X⟯).toSMul _ _ := by
  apply IsScalarTower.of_algebraMap_eq'
  apply IsFractionRing.ringHom_ext (A:=A[X])
  intro P
  have he : ((algebraMap B⟮X⟯ L).comp (algebraMap A⟮X⟯ B⟮X⟯)).comp
      (algebraMap A[X] A⟮X⟯) = (algebraMap A⟮X⟯ L).comp (algebraMap A[X] A⟮X⟯) := by
    apply Polynomial.ringHom_ext'
    · ext c
      simp only [RingHom.comp_apply]
      rw [← IsScalarTower.algebraMap_apply A[X] A⟮X⟯ B⟮X⟯,
        IsScalarTower.algebraMap_apply A[X] B[X] B⟮X⟯]
      change algebraMap B⟮X⟯ L (algebraMap B[X] B⟮X⟯
        (Polynomial.map (algebraMap A B) (Polynomial.C c))) =
          algebraMap A⟮X⟯ L (algebraMap A[X] A⟮X⟯ (Polynomial.C c))
      rw [Polynomial.map_C, RatFunc.algebraMap_C, RatFunc.algebraMap_C,
        ← RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_eq_C,
        ← IsScalarTower.algebraMap_apply B B⟮X⟯ L, ← IsScalarTower.algebraMap_apply A B L,
        ← IsScalarTower.algebraMap_apply A A⟮X⟯ L]
    · simp only [RingHom.comp_apply]
      rw [← IsScalarTower.algebraMap_apply A[X] A⟮X⟯ B⟮X⟯,
        IsScalarTower.algebraMap_apply A[X] B[X] B⟮X⟯]
      change algebraMap B⟮X⟯ L (algebraMap B[X] B⟮X⟯
        (Polynomial.map (algebraMap A B) Polynomial.X)) =
          algebraMap A⟮X⟯ L (algebraMap A[X] A⟮X⟯ Polynomial.X)
      rw [Polynomial.map_X, RatFunc.algebraMap_X, RatFunc.algebraMap_X, hX]
  exact (RingHom.congr_fun he P).symm

end ChartTower

/-! ### The final count of `level_core`, on abstract fields

Stated before the `RatFunc` instance erasure so that `inferInstance : Algebra K0⟮X⟯ E⟮X⟯` is the
same term as in `cover_two_sided`. Applying `cover_two_sided` and the rational place count here,
where `L` and `C` are variables, keeps the identification of the two `Nat.card` terms cheap. -/

section LevelFinal
variable (k F K0 E L : Type*) [Field k] [Field F] [Field K0] [Field E] [Field L]
  [Fintype k] [Algebra k F] [Algebra k[X] F] [Algebra k⟮X⟯ F] [IsScalarTower k k[X] F]
  [IsScalarTower k[X] k⟮X⟯ F] [_root_.FunctionField k F] [Algebra.IsSeparable k⟮X⟯ F]
  [FunctionField.IsFullConstantField k F] [Algebra k K0]
  [Fintype K0] [Finite E] [Algebra K0 E] [Algebra K0 L] [Algebra E L]
  [IsScalarTower K0 E L] [FunctionField.IsFullConstantField E L]
  [Algebra K0⟮X⟯ L] [IsScalarTower K0 K0⟮X⟯ L] [_root_.FunctionField K0 L]
  [Algebra.IsSeparable K0⟮X⟯ L] [IsGalois K0⟮X⟯ L]
  [Algebra E[X] L] [Algebra E⟮X⟯ L] [IsScalarTower E E[X] L]
  [IsScalarTower E[X] E⟮X⟯ L] [_root_.FunctionField E L]
  [Algebra.IsSeparable E⟮X⟯ L]
  [hRatTower : @IsScalarTower K0⟮X⟯ E⟮X⟯ L
    (inferInstance : Algebra K0⟮X⟯ E⟮X⟯).toSMul _ _]

include hRatTower in
/-- `cover_two_sided` followed by the exact rational place count of the curve `C`. -/
theorem level_final (C : IntermediateField K0⟮X⟯ L)
    [FunctionField.IsFullConstantField K0 C]
    [Algebra k C] [Algebra F C] [IsScalarTower k F C] [IsScalarTower k K0 C]
    [FiniteDimensional F C]
    (hgenC : constantCompositum F K0 C = ⊤)
    (θ : L ≃ₐ[K0] L)
    (hθX : θ (algebraMap K0⟮X⟯ L RatFunc.X) = algebraMap K0⟮X⟯ L RatFunc.X)
    (hθE : ∀ c : E, θ (algebraMap E L c) =
      algebraMap E L (FiniteField.frobeniusAlgEquivOfAlgebraic K0 E c))
    (hθC : ∀ c : C, θ (c : L) = c)
    (hord : ∀ ψ : L ≃ₐ[K0] L,
      ψ (algebraMap K0⟮X⟯ L RatFunc.X) = algebraMap K0⟮X⟯ L RatFunc.X →
      (∀ c : E, ψ (algebraMap E L c) = algebraMap E L c) →
      orderOf (θ.trans ψ) = finrank K0 E)
    (D : ℕ) (hD : finrank (baseField K0 E L) L ≤ D) (hfact : D.factorial ∣ finrank K0 E)
    (hX : algebraMap K0⟮X⟯ L RatFunc.X = XK E L)
    (p : ℕ) [Fact p.Prime] [CharP L p] (a : ℕ) (hq : Fintype.card K0 = p^a)
    (G : ℕ) (hG : genus E L = G) (ht : (G+2)^2 < p^(a/2)) (n : ℕ) (hn : finrank k K0 = n) :
    closedPointSum k F n ≤ p^a + (2*G+3)*p^(a-a/2) ∧
    p^a + 1 ≤ closedPointSum k F n + (D-1)*((2*G+3)*p^(a-a/2)) := by
  subst hn
  have ht' : (genus E L + 2)^2 < p^(a/2) := by rw [hG]; exact ht
  obtain ⟨-, hup, hlow⟩ := cover_two_sided K0 E L C θ hθX hθE hθC hord D hD hfact hX p a hq ht'
  have hcount := constant_rational_place_count k F K0 C hgenC
  rw [hcount, hq, hG] at hup hlow
  exact ⟨hup, hlow⟩

end LevelFinal

/-! `RatFunc.liftAlgebra` (scoped under `RatFunc`) and the three global towers stated through it
are tried before `IntermediateField.algebra'` on every intermediate field; their premise
`FaithfulSMul k[X] ↥S` recurses until the heartbeat limit. Keep them only for `B⟮X⟯` targets.
Mathlib's `FiniteDimensional F E` for algebraic intermediate fields of a function field has the
same premise and is tried on `Module.Finite k (CoverConstants k F)`. -/
attribute [-instance] RatFunc.liftAlgebra RatFunc.isScalarTower_liftAlgebra
  RatFunc.instIsScalarTowerOfPolynomial RatFunc.instIsScalarTowerOfPolynomial_1
  FunctionField.instFiniteDimensionalSubtypeMemIntermediateFieldOfIsAlgebraic

local instance ratRatAlgebra (A B : Type*) [Field A] [Field B] [Algebra A B] :
    Algebra A⟮X⟯ B⟮X⟯ :=
  RatFunc.liftAlgebra A B⟮X⟯

local instance ratRatPolyTower (A B : Type*) [Field A] [Field B] [Algebra A B] :
    IsScalarTower A[X] A⟮X⟯ B⟮X⟯ :=
  RatFunc.isScalarTower_liftAlgebra A B⟮X⟯

local instance ratRatConstTower (R A B : Type*) [CommSemiring R] [Field A] [Field B]
    [Algebra A B] [Algebra R A[X]] [SMul R B⟮X⟯] [IsScalarTower R A[X] B⟮X⟯] :
    IsScalarTower R A⟮X⟯ B⟮X⟯ :=
  RatFunc.instIsScalarTowerOfPolynomial R A B⟮X⟯

/-! ### Galois descent of the compositum (inlined from the unverified draft) -/

theorem compositum_inside_galois (k F E Ω : Type*)
    [Field k] [Field F] [Field E] [Field Ω] [Finite E]
    [Algebra k F] [Algebra k E] [Algebra k Ω] [Algebra F Ω] [Algebra E Ω]
    [IsScalarTower k F Ω] [IsScalarTower k E Ω] :
    IsGalois F (constantCompositum F E Ω) := by
  let C := constantCompositum F E Ω
  letI : IsScalarTower k E C := IsScalarTower.of_algebraMap_eq fun c => by
    apply Subtype.ext
    exact IsScalarTower.algebraMap_apply k E Ω c
  exact constant_compositum_isGalois k F E C (compositum_generated F E Ω)

theorem normal_compositum_base_change (k A M E Ω : Type*)
    [Field k] [Field A] [Field M] [Field E] [Field Ω] [Finite E]
    [Algebra k A] [Algebra k M] [Algebra k E] [Algebra k Ω]
    [Algebra A M] [Algebra A Ω] [Algebra M Ω] [Algebra E Ω]
    [IsScalarTower k A M] [IsScalarTower k A Ω] [IsScalarTower k M Ω]
    [IsScalarTower A M Ω] [IsScalarTower k E Ω] [Normal A M] :
    Normal A (constantCompositum M E Ω) := by
  let f := IsScalarTower.toAlgHom A M Ω
  let i := AlgEquiv.ofInjectiveField f
  have hi : algebraMap M Ω = (algebraMap f.fieldRange Ω) ∘ i := rfl
  have he : (constantCompositum M E Ω).restrictScalars A =
      f.fieldRange ⊔ constantCompositum A E Ω := by
    rw [constantCompositum_def, constantCompositum_def,
      IntermediateField.restrictScalars_adjoin_of_algEquiv (L := M) (L' := f.fieldRange) i hi,
      IntermediateField.restrictScalars_adjoin_eq_sup]
  letI : Normal A f.fieldRange := Normal.of_algEquiv i
  letI : IsGalois A (constantCompositum A E Ω) := compositum_inside_galois k A E Ω
  apply IntermediateField.restrictScalars_normal.mp
  rw [he]
  infer_instance

theorem galois_compositum_base_change (k A M E Ω : Type*)
    [Field k] [Field A] [Field M] [Field E] [Field Ω] [Finite E]
    [Algebra k A] [Algebra k M] [Algebra k E] [Algebra k Ω]
    [Algebra A M] [Algebra A Ω] [Algebra M Ω] [Algebra E Ω]
    [IsScalarTower k A M] [IsScalarTower k A Ω] [IsScalarTower k M Ω]
    [IsScalarTower A M Ω] [IsScalarTower k E Ω] [IsGalois A M] :
    IsGalois A (constantCompositum M E Ω) := by
  letI := compositum_inside_galois k M E Ω
  letI := normal_compositum_base_change k A M E Ω
  letI : Algebra.IsSeparable A (constantCompositum M E Ω) :=
    Algebra.IsSeparable.trans A M (constantCompositum M E Ω)
  exact ⟨⟩

/-! ### The coordinate tower of a function field -/

section RatTower
variable (k F : Type*) [Field k] [Field F]
  [Algebra k F] [Algebra k[X] F] [Algebra k⟮X⟯ F] [IsScalarTower k k[X] F]
  [IsScalarTower k[X] k⟮X⟯ F]

/-- Not a global instance: as one it is tried for every `IsScalarTower k k⟮X⟯ _` goal and its
`Algebra k[X] _` premise times out on intermediate fields. -/
theorem ratFuncTower : IsScalarTower k k⟮X⟯ F :=
  IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k k[X] F, IsScalarTower.algebraMap_apply k[X] k⟮X⟯ F,
      ← IsScalarTower.algebraMap_apply k k[X] k⟮X⟯]

end RatTower

/-! ### Two automorphism facts, kept out of `level_core` so they elaborate on small types -/

section AutFacts

/-- A power of an automorphism whose restriction to a normal subextension is trivial fixes it. -/
theorem pow_fixes_of_restrict {K M L : Type*} [Field K] [Field M] [Field L] [Algebra K M]
    [Algebra K L] [Algebra M L] [IsScalarTower K M L] [Normal K M]
    (σ : L ≃ₐ[K] L) (m : ℕ) (h : (AlgEquiv.restrictNormalHom M σ) ^ m = 1) (x : M) :
    (σ ^ m) (algebraMap M L x) = algebraMap M L x := by
  have h1 : (σ ^ m).restrictNormal M = 1 := by
    change AlgEquiv.restrictNormalHom M (σ ^ m) = 1
    rw [map_pow, h]
  rw [← AlgEquiv.restrictNormal_commutes (σ ^ m) M x, h1, AlgEquiv.one_apply]

/-- An automorphism over `M` fixing every constant of a compositum equal to the whole field is
trivial. -/
theorem eq_one_of_fixes_constants {M E L : Type*} [Field M] [Field E] [Field L] [Algebra M L]
    [Algebra E L] (τ : L ≃ₐ[M] L) (hE : ∀ c : E, τ (algebraMap E L c) = algebraMap E L c)
    (hgen : constantCompositum M E L = ⊤) : τ = 1 := by
  have hle : constantCompositum M E L ≤ fixedPoints τ :=
    (constantCompositum_le_iff M E L).mpr fun c => (mem_fixedPoints τ _).mpr (hE c)
  rw [hgen] at hle
  exact AlgEquiv.ext fun y => (mem_fixedPoints τ y).mp (hle IntermediateField.mem_top)

/-- A power fixing both `M` and the constants `E`, whose compositum is everything, is trivial.
Stated with an abstract exponent so no unifier step inside `level_core` can unfold `m` or the
power. -/
theorem pow_eq_one_of_fixes {K0 M E L : Type*} [Field K0] [Field M] [Field E] [Field L]
    [Algebra K0 L] [Algebra M L] [Algebra E L] (γ : L ≃ₐ[K0] L) (m : ℕ)
    (hM : ∀ x : M, (γ ^ m) (algebraMap M L x) = algebraMap M L x)
    (hE : ∀ c : E, (γ ^ m) (algebraMap E L c) = algebraMap E L c)
    (hgen : constantCompositum M E L = ⊤) : γ ^ m = 1 := by
  let τ : L ≃ₐ[M] L := AlgEquiv.ofRingEquiv (f := (γ ^ m).toRingEquiv) hM
  have h1 : τ = 1 := eq_one_of_fixes_constants (E := E) τ hE hgen
  exact AlgEquiv.ext fun y => DFunLike.congr_fun h1 y

/-- Every twist `θ.trans ψ` of the Frobenius lift by an automorphism fixing `x0` and the constants
has order exactly `[E : K0]`. Stated on abstract fields: `B ⊆ M ⊆ L` is the Galois cover over the
base, `x0` the chart variable, and `hB` says fixing `x0` fixes the base. -/
theorem twist_order {K0 E B M L : Type*} [Field K0] [Field E] [Field B] [Field M] [Field L]
    [Fintype K0] [Finite E] [Algebra K0 E] [Algebra K0 L] [Algebra E L]
    [Algebra B M] [Algebra B L] [Algebra M L] [IsScalarTower B M L] [IsGalois B M]
    [FiniteDimensional B M]
    (x0 : L)
    (hB : ∀ γ : L ≃ₐ[K0] L, γ x0 = x0 → ∀ b : B, γ (algebraMap B L b) = algebraMap B L b)
    (hgen : constantCompositum M E L = ⊤)
    (m : ℕ) (hm0 : 0 < m) (hm : finrank B M ∣ m) (hfrE : finrank K0 E = m)
    (θ : L ≃ₐ[K0] L) (hθX : θ x0 = x0)
    (hθE : ∀ c : E, θ (algebraMap E L c) =
      algebraMap E L (FiniteField.frobeniusAlgEquivOfAlgebraic K0 E c))
    (ψ : L ≃ₐ[K0] L) (hψX : ψ x0 = x0)
    (hψE : ∀ c : E, ψ (algebraMap E L c) = algebraMap E L c) :
    orderOf (θ.trans ψ) = finrank K0 E := by
  let γ := θ.trans ψ
  have hγE1 : ∀ c, γ (algebraMap E L c) =
      algebraMap E L ((FiniteField.frobeniusAlgEquivOfAlgebraic K0 E) c) := by
    intro c
    change ψ (θ _) = _
    rw [hθE, hψE]
  have hγE : ∀ (j : ℕ) c, (γ ^ j) (algebraMap E L c) =
      algebraMap E L (((FiniteField.frobeniusAlgEquivOfAlgebraic K0 E) ^ j) c) := by
    intro j
    induction j with
    | zero => intro c; simp only [pow_zero, AlgEquiv.one_apply]
    | succ j ih =>
      intro c
      rw [pow_succ, pow_succ, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hγE1, ih]
  have hγX : γ x0 = x0 := by
    change ψ (θ _) = _
    rw [hθX, hψX]
  let γK : L ≃ₐ[B] L := AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) (hB γ hγX)
  have hcoe : ∀ j, ⇑(γK ^ j) = ⇑(γ ^ j) := by
    intro j
    rw [AlgEquiv.coe_pow, AlgEquiv.coe_pow]
    rfl
  have hFr : (FiniteField.frobeniusAlgEquivOfAlgebraic K0 E) ^ finrank K0 E = 1 := by
    rw [← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic K0 E]
    exact pow_orderOf_eq_one _
  have hFrm : (FiniteField.frobeniusAlgEquivOfAlgebraic K0 E) ^ m = 1 := by
    rw [hfrE] at hFr
    exact hFr
  have hrestr : (AlgEquiv.restrictNormalHom M γK) ^ m = 1 := by
    apply orderOf_dvd_iff_pow_eq_one.mp
    apply (orderOf_dvd_natCard _).trans
    rw [IsGalois.card_aut_eq_finrank]
    exact hm
  have hfixM : ∀ x : M, (γ ^ m) (algebraMap M L x) = algebraMap M L x := by
    intro x
    rw [← hcoe]
    exact pow_fixes_of_restrict γK m hrestr x
  have hpow : γ ^ m = 1 := pow_eq_one_of_fixes (M := M) (E := E) γ m hfixM
    (fun c => by rw [hγE, hFrm, AlgEquiv.one_apply]) hgen
  rw [hfrE]
  apply (orderOf_eq_iff hm0).mpr
  refine ⟨hpow, fun j hj hj0 hγj => ?_⟩
  have hFj : (FiniteField.frobeniusAlgEquivOfAlgebraic K0 E) ^ j = 1 := by
    ext c
    apply (algebraMap E L).injective
    rw [← hγE, hγj]
    rfl
  have hdvd := orderOf_dvd_of_pow_eq_one hFj
  rw [FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, hfrE] at hdvd
  exact absurd (Nat.le_of_dvd hj0 hdvd) (not_le.mpr hj)

/-- If `L` is the constant compositum of `M` and `E`, and a field `S` acting on `L` contains the
images of `B` and of `E`, then `[L : S] ≤ [M : B]`: a `B`-basis of `M` spans `L` over `S`. -/
theorem finrank_le_of_compositum {k0 B M E L S : Type*} [Field k0] [Field B] [Field M] [Field E]
    [Field L] [Field S]
    [Algebra k0 M] [Algebra k0 E] [Algebra k0 L] [Algebra M L] [Algebra E L]
    [IsScalarTower k0 M L] [IsScalarTower k0 E L]
    [FiniteDimensional k0 E] [Algebra.IsSeparable k0 E] [FunctionField.IsFullConstantField k0 M]
    [Algebra B M] [Algebra B L] [IsScalarTower B M L] [FiniteDimensional B M] [Algebra S L]
    (hB : ∀ r : B, ∃ s : S, algebraMap S L s = algebraMap B L r)
    (hE : ∀ c : E, ∃ s : S, algebraMap S L s = algebraMap E L c)
    (hgen : constantCompositum M E L = ⊤) :
    finrank S L ≤ finrank B M := by
  let bM := Module.finBasis B M
  let v : Fin (finrank B M) → L := fun i => algebraMap M L (bM i)
  have hMspan : ∀ x : M, algebraMap M L x ∈ Submodule.span S (Set.range v) := by
    intro x
    rw [← bM.sum_repr x, map_sum]
    apply Submodule.sum_mem
    intro i _
    obtain ⟨s, hs⟩ := hB (bM.repr x i)
    have he : algebraMap M L (bM.repr x i • bM i) = s • algebraMap M L (bM i) := by
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply B M L, Algebra.smul_def, hs]
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hspan : Submodule.span S (Set.range v) = ⊤ := by
    apply eq_top_iff.mpr
    intro y hy
    clear hy
    obtain ⟨t, rfl⟩ := constantTensorMap_surjective k0 M E L hgen y
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]; exact Submodule.zero_mem _
    | tmul x c =>
      rw [constantTensorMap_tmul, mul_comm]
      obtain ⟨s, hs⟩ := hE c
      have he : algebraMap E L c * algebraMap M L x = s • algebraMap M L x := by
        rw [Algebra.smul_def, hs]
      rw [he]
      exact Submodule.smul_mem _ _ (hMspan x)
    | add s t hs ht =>
      rw [map_add]
      exact Submodule.add_mem _ hs ht
  have h1 := finrank_range_le_card (R := S) v
  rw [Set.finrank, hspan, finrank_top, Fintype.card_fin] at h1
  exact h1

end AutFacts

/-! ### The lift of a constant twist acts on constants by the twist

Stated on abstract fields so that the tower `E → M → L` is fixed by the instance arguments and
no unification against the concrete compositum is needed in `level_core`. -/

theorem liftNormal_constants {C M E L : Type*} [Field C] [Field M] [Field E] [Field L]
    [Algebra C M] [Algebra C L] [Algebra M L] [IsScalarTower C M L] [Normal C L]
    [Algebra E M] [Algebra E L] [IsScalarTower E M L]
    (φ : M ≃ₐ[C] M) (τ : E → E) (hφ : ∀ c, φ (algebraMap E M c) = algebraMap E M (τ c))
    (c : E) : φ.liftNormal L (algebraMap E L c) = algebraMap E L (τ c) := by
  have h1 := IsScalarTower.algebraMap_apply E M L c
  have h2 := IsScalarTower.algebraMap_apply E M L (τ c)
  rw [h1, h2, AlgEquiv.liftNormal_commutes, hφ]

/-! ### The genus of the cover after extending constants, on abstract fields -/

section GenusPiece

/-- `genus_extension_eq` with the auxiliary rational-function chart of `E₀` on `L` built inside,
so that `level_core` only supplies the compositum and the coordinate. -/
theorem genus_of_cover {E₀ M E L : Type*} [Field E₀] [Field M] [Field E] [Field L]
    [Fintype E₀] [Finite E] [Algebra E₀ M] [Algebra E₀ E] [Algebra E₀ L]
    [Algebra M L] [Algebra E L] [IsScalarTower E₀ M L] [IsScalarTower E₀ E L]
    [FiniteDimensional M L] [IsGalois M L] [FunctionField.IsFullConstantField E₀ M]
    [Algebra E₀[X] M] [Algebra E₀⟮X⟯ M] [IsScalarTower E₀ E₀[X] M]
    [IsScalarTower E₀[X] E₀⟮X⟯ M] [IsScalarTower E₀ E₀⟮X⟯ M] [_root_.FunctionField E₀ M]
    [Algebra.IsSeparable E₀⟮X⟯ M]
    [Algebra E[X] L] [Algebra E⟮X⟯ L] [IsScalarTower E E[X] L]
    [IsScalarTower E[X] E⟮X⟯ L] [IsScalarTower E E⟮X⟯ L] [_root_.FunctionField E L]
    [Algebra.IsSeparable E⟮X⟯ L]
    (hgen : constantCompositum M E L = ⊤) (hx : algebraMap M L (XK E₀ M) = XK E L) :
    letI := full_constant_extension_exact E₀ M E L hgen
    genus E L = genus E₀ M := by
  letI : Algebra E₀⟮X⟯ L := ((algebraMap M L).comp (algebraMap E₀⟮X⟯ M)).toAlgebra
  haveI : IsScalarTower E₀⟮X⟯ M L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower E₀ E₀⟮X⟯ L := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap E₀ L c = algebraMap M L (algebraMap E₀⟮X⟯ M (algebraMap E₀ E₀⟮X⟯ c))
    rw [← IsScalarTower.algebraMap_apply E₀ E₀⟮X⟯ M, ← IsScalarTower.algebraMap_apply E₀ M L]
  have hX0 : algebraMap E₀⟮X⟯ L RatFunc.X = algebraMap E⟮X⟯ L RatFunc.X := hx
  haveI := chart_tower E₀ E L hX0
  exact genus_extension_eq E₀ M E L hgen hx

end GenusPiece

/-! ### The curve inside the cover and its Frobenius lift, on abstract fields -/

section CurvePieces
variable (k F K0 E L : Type*) [Field k] [Field F] [Field K0] [Field E] [Field L]
  [Fintype k] [Algebra k F] [Algebra k[X] F] [Algebra k⟮X⟯ F] [IsScalarTower k k[X] F]
  [IsScalarTower k[X] k⟮X⟯ F] [_root_.FunctionField k F] [Algebra.IsSeparable k⟮X⟯ F]
  [FunctionField.IsFullConstantField k F] [Algebra k K0]
  [Fintype K0] [Finite E] [Algebra K0 E] [Algebra K0 L] [Algebra E L]
  [IsScalarTower K0 E L]
  [Algebra K0⟮X⟯ L] [IsScalarTower K0 K0⟮X⟯ L] [IsGalois K0⟮X⟯ L]
  [Algebra F L] [Algebra k L] [IsScalarTower k F L] [IsScalarTower k K0 L] [FiniteDimensional F L]
  [hXC : Fact (algebraMap K0⟮X⟯ L RatFunc.X ∈ constantCompositum F K0 L)]

/-- The curve: the constant compositum of `F` and `K0`, as a field over `K0⟮X⟯`. -/
def curveField : IntermediateField K0⟮X⟯ L :=
  (constantCompositum F K0 L).toSubfield.toIntermediateField
    (ratFunc_mem ((constantCompositum F K0 L).toSubfield.toIntermediateField
      fun c => algebraMap_mem_constantCompositum F K0 L c) hXC.out)

/-- The function field `F` sits in the curve. -/
def curveAlgF : Algebra F (curveField F K0 L) :=
  ((algebraMap F L).codRestrict (curveField F K0 L).toSubring
    (fun x => (constantCompositum F K0 L).algebraMap_mem x)).toAlgebra

attribute [local instance] curveAlgF

theorem curveTowerF : IsScalarTower F (curveField F K0 L) L :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

attribute [local instance] curveTowerF

/-- The base constants act on the curve through `F`. -/
def curveAlgk : Algebra k (curveField F K0 L) :=
  ((algebraMap F (curveField F K0 L)).comp (algebraMap k F)).toAlgebra

attribute [local instance] curveAlgk

theorem curveTowerkF : IsScalarTower k F (curveField F K0 L) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem curveTowerkK0 : IsScalarTower k K0 (curveField F K0 L) :=
  IsScalarTower.of_algebraMap_eq fun c => by
    apply Subtype.ext
    change algebraMap F L (algebraMap k F c) = algebraMap K0 L (algebraMap k K0 c)
    rw [← IsScalarTower.algebraMap_apply k F L, ← IsScalarTower.algebraMap_apply k K0 L]

attribute [local instance] curveTowerkF curveTowerkK0

theorem curveFinite : FiniteDimensional F (curveField F K0 L) :=
  FiniteDimensional.of_injective
    (IsScalarTower.toAlgHom F (curveField F K0 L) L).toLinearMap
    (algebraMap (curveField F K0 L) L).injective

attribute [local instance] curveFinite

/-- The curve is generated by `F` and its constants `K0`. -/
theorem curve_gen : constantCompositum F K0 (curveField F K0 L) = ⊤ := by
  apply top_unique
  intro y _
  let ι : curveField F K0 L →ₐ[F] L := IsScalarTower.toAlgHom F (curveField F K0 L) L
  have hmap : (constantCompositum F K0 (curveField F K0 L)).map ι = constantCompositum F K0 L := by
    rw [constantCompositum_def, IntermediateField.adjoin_map, constantCompositum_def]
    congr 1
    ext x
    constructor
    · rintro ⟨z, ⟨c, rfl⟩, rfl⟩
      exact ⟨c, rfl⟩
    · rintro ⟨c, rfl⟩
      exact ⟨algebraMap K0 (curveField F K0 L) c, ⟨c, rfl⟩, rfl⟩
  have hy : (y : L) ∈ (constantCompositum F K0 (curveField F K0 L)).map ι := by
    rw [hmap]
    exact y.property
  obtain ⟨z, hz, hzy⟩ := (IntermediateField.mem_map _).mp hy
  have hzy' : z = y := Subtype.ext hzy
  rw [← hzy']
  exact hz

include k in
theorem curveFull : FunctionField.IsFullConstantField K0 (curveField F K0 L) :=
  full_constant_extension_exact k F K0 (curveField F K0 L) (curve_gen F K0 L)

theorem curveExtTower :
    IsScalarTower (curveField F K0 L) (curveExt K0 E L (curveField F K0 L)) L :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem curveGalois : IsGalois (curveField F K0 L) L :=
  IsGalois.tower_top_of_isGalois K0⟮X⟯ (curveField F K0 L) L

attribute [local instance] curveExtTower curveGalois

/-- Frobenius on the constants `E`, identity on the curve, on the constant extension of the
curve. -/
def frobFE : curveExt K0 E L (curveField F K0 L) ≃ₐ[curveField F K0 L]
    curveExt K0 E L (curveField F K0 L) :=
  haveI := curveFull k F K0 L
  AlgEquiv.ofRingEquiv
    (f := (tensorTwist K0 (curveField F K0 L) E (curveExt K0 E L (curveField F K0 L))
      (compositum_generated (curveField F K0 L) E L) AlgEquiv.refl
      (FiniteField.frobeniusAlgEquivOfAlgebraic K0 E)).toRingEquiv)
    (fun x => tensorTwist_left K0 (curveField F K0 L) E (curveExt K0 E L (curveField F K0 L))
      (compositum_generated (curveField F K0 L) E L) AlgEquiv.refl
      (FiniteField.frobeniusAlgEquivOfAlgebraic K0 E) x)

theorem frobFE_const (c : E) :
    frobFE k F K0 E L (algebraMap E (curveExt K0 E L (curveField F K0 L)) c) =
      algebraMap E (curveExt K0 E L (curveField F K0 L))
        (FiniteField.frobeniusAlgEquivOfAlgebraic K0 E c) := by
  haveI := curveFull k F K0 L
  exact tensorTwist_right K0 (curveField F K0 L) E (curveExt K0 E L (curveField F K0 L))
    (compositum_generated (curveField F K0 L) E L) AlgEquiv.refl
    (FiniteField.frobeniusAlgEquivOfAlgebraic K0 E) c

/-- The Frobenius lift to the cover, fixing the curve. -/
def frobLiftC : L ≃ₐ[curveField F K0 L] L := (frobFE k F K0 E L).liftNormal L

/-- The Frobenius lift to the cover, as a `K0`-automorphism. -/
def frobLift : L ≃ₐ[K0] L := (frobLiftC k F K0 E L).restrictScalars K0

theorem frobLift_curve (c : curveField F K0 L) : frobLift k F K0 E L (c : L) = c :=
  (frobLiftC k F K0 E L).commutes c

theorem frobLift_X :
    frobLift k F K0 E L (algebraMap K0⟮X⟯ L RatFunc.X) = algebraMap K0⟮X⟯ L RatFunc.X :=
  frobLift_curve k F K0 E L ⟨_, (curveField F K0 L).algebraMap_mem _⟩

theorem frobLift_const (c : E) :
    frobLift k F K0 E L (algebraMap E L c) =
      algebraMap E L (FiniteField.frobeniusAlgEquivOfAlgebraic K0 E c) :=
  liftNormal_constants (M := curveExt K0 E L (curveField F K0 L)) (frobFE k F K0 E L)
    (FiniteField.frobeniusAlgEquivOfAlgebraic K0 E) (frobFE_const k F K0 E L) c

end CurvePieces

/-! ### The fixed normal cover and its chart over its constants -/

section Cover
variable (k F : Type) [Field k] [Field F] [Fintype k]
  [Algebra k F] [Algebra k[X] F] [Algebra k⟮X⟯ F] [IsScalarTower k k[X] F]
  [IsScalarTower k[X] k⟮X⟯ F] [IsScalarTower k k⟮X⟯ F] [_root_.FunctionField k F]
  [Algebra.IsSeparable k⟮X⟯ F] [FunctionField.IsFullConstantField k F]

instance coverPolyAlgebra : Algebra (CoverConstants k F)[X] (NormalCover k F) :=
  constantPolyAlgebra k (CoverConstants k F) (NormalCover k F)

instance coverRatAlgebra : Algebra (CoverConstants k F)⟮X⟯ (NormalCover k F) :=
  constantRatAlgebra k (CoverConstants k F) (NormalCover k F)

instance coverPolyTower :
    IsScalarTower (CoverConstants k F)[X] (CoverConstants k F)⟮X⟯ (NormalCover k F) :=
  constant_chart_poly_tower k (CoverConstants k F) (NormalCover k F)

instance coverConstTower :
    IsScalarTower (CoverConstants k F) (CoverConstants k F)[X] (NormalCover k F) :=
  constant_chart_constants_tower k (CoverConstants k F) (NormalCover k F)

instance coverRatConstTower :
    IsScalarTower (CoverConstants k F) (CoverConstants k F)⟮X⟯ (NormalCover k F) :=
  constant_chart_rat_constants_tower k (CoverConstants k F) (NormalCover k F)

instance coverFunctionField : _root_.FunctionField (CoverConstants k F) (NormalCover k F) :=
  (constant_chart_finite_separable k (CoverConstants k F) (NormalCover k F)).1

instance coverSeparable :
    Algebra.IsSeparable (CoverConstants k F)⟮X⟯ (NormalCover k F) :=
  (constant_chart_finite_separable k (CoverConstants k F) (NormalCover k F)).2

/-- The genus of the fixed normal cover over its own constants. -/
def coverGenus : ℕ := genus (CoverConstants k F) (NormalCover k F)

/-- The degree of the fixed normal cover over the rational function field. -/
def coverDegree : ℕ := finrank k⟮X⟯ (NormalCover k F)

theorem coverDegree_pos : 0 < coverDegree k F := finrank_pos

end Cover

/-! ### One extension degree -/

section Level
variable (k F : Type) [Field k] [Field F] [Fintype k]
  [Algebra k F] [Algebra k[X] F] [Algebra k⟮X⟯ F] [IsScalarTower k k[X] F]
  [IsScalarTower k[X] k⟮X⟯ F] [IsScalarTower k k⟮X⟯ F] [_root_.FunctionField k F]
  [Algebra.IsSeparable k⟮X⟯ F] [FunctionField.IsFullConstantField k F]
variable (p : ℕ) [Fact p.Prime] [CharP k p]
variable (K0 E : Type) [Field K0] [Field E] [Fintype K0] [Finite E]
  [Algebra k K0] [Algebra K0 E] [Algebra k E] [IsScalarTower k K0 E]
  [Algebra (CoverConstants k F) E] [IsScalarTower k (CoverConstants k F) E]

local notation "E₀" => CoverConstants k F
local notation "𝓜" => NormalCover k F
local notation "Ωc" => AlgebraicClosure (NormalCover k F)
local notation "Lc" => ConstantExtension (CoverConstants k F) (NormalCover k F) E

/-! The structure of the constant extension `Lc` of the cover that does not involve `K0`. -/

theorem lc_tower_kE0 : IsScalarTower k E₀ Lc := IsScalarTower.of_algebraMap_eq fun c => by
  apply Subtype.ext
  exact IsScalarTower.algebraMap_apply k E₀ Ωc c

attribute [local instance] lc_tower_kE0

theorem lc_tower_kE : IsScalarTower k E Lc := IsScalarTower.of_algebraMap_eq fun c => by
  rw [IsScalarTower.algebraMap_apply k E₀ E c, ← IsScalarTower.algebraMap_apply E₀ E Lc,
    ← IsScalarTower.algebraMap_apply k E₀ Lc]

theorem lc_tower_kX : IsScalarTower k k⟮X⟯ Lc := IsScalarTower.of_algebraMap_eq fun c => by
  apply Subtype.ext
  exact IsScalarTower.algebraMap_apply k k⟮X⟯ Ωc c

theorem lc_tower_kF : IsScalarTower k F Lc := IsScalarTower.of_algebraMap_eq fun c => by
  apply Subtype.ext
  change algebraMap k Ωc c = algebraMap F Ωc (algebraMap k F c)
  rw [IsScalarTower.algebraMap_apply k k⟮X⟯ Ωc c, IsScalarTower.algebraMap_apply k⟮X⟯ F Ωc,
    ← IsScalarTower.algebraMap_apply k k⟮X⟯ F]

attribute [local instance] lc_tower_kE lc_tower_kX lc_tower_kF

theorem lc_finite : FiniteDimensional k⟮X⟯ Lc := Module.Finite.trans 𝓜 Lc

theorem lc_finite_F : FiniteDimensional F Lc := by
  haveI : FiniteDimensional F 𝓜 := (normalCover_finite_galois k F).1
  exact Module.Finite.trans 𝓜 Lc

theorem lc_sep : Algebra.IsSeparable k⟮X⟯ Lc := Algebra.IsSeparable.trans k⟮X⟯ 𝓜 Lc

attribute [local instance] lc_finite lc_finite_F lc_sep

theorem lc_galois : IsGalois k⟮X⟯ Lc := by
  letI := ambientConstantsAlgebra E₀ 𝓜 E
  letI := ambientConstantsTower E₀ 𝓜 E
  haveI : IsScalarTower k E Ωc := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k E₀ E c, ← IsScalarTower.algebraMap_apply E₀ E Ωc,
      ← IsScalarTower.algebraMap_apply k E₀ Ωc]
  exact galois_compositum_base_change k k⟮X⟯ 𝓜 E Ωc

theorem lc_charP : CharP Lc p := charP_of_injective_algebraMap (algebraMap k Lc).injective p

attribute [local instance] lc_galois lc_charP

set_option maxHeartbeats 1500000 in
/-- The two-sided bound for the closed-point sum in the degree of a given constant field: an
assembly of the named pieces above. -/
theorem level_core (a : ℕ) (hq : Fintype.card k = p^a)
    (hfrE : finrank K0 E = (coverDegree k F).factorial)
    (ht : (coverGenus k F + 2)^2 < p^((a * finrank k K0)/2)) :
    closedPointSum k F (finrank k K0) ≤ p^(a * finrank k K0) +
        (2*coverGenus k F+3)*p^(a * finrank k K0 - a * finrank k K0/2) ∧
    p^(a * finrank k K0) + 1 ≤ closedPointSum k F (finrank k K0) +
      (coverDegree k F - 1)*((2*coverGenus k F+3)*p^(a * finrank k K0 - a * finrank k K0/2)) := by
  classical
  set n := finrank k K0 with hn_def
  let m := (coverDegree k F).factorial
  haveI : CharP K0 p := charP_of_injective_algebraMap (algebraMap k K0).injective p
  letI : Fintype E₀ := Fintype.ofFinite _
  letI : Algebra K0 Lc := ((algebraMap E Lc).comp (algebraMap K0 E)).toAlgebra
  haveI : IsScalarTower K0 E Lc := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower k K0 Lc := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k E Lc, IsScalarTower.algebraMap_apply k K0 E]
    rfl
  -- the K0 chart
  letI : Algebra K0⟮X⟯ Lc := constantRatAlgebra k K0 Lc
  haveI : IsScalarTower K0 K0⟮X⟯ Lc := constant_chart_rat_constants_tower k K0 Lc
  haveI : _root_.FunctionField K0 Lc := (constant_chart_finite_separable k K0 Lc).1
  haveI : Algebra.IsSeparable K0⟮X⟯ Lc := (constant_chart_finite_separable k K0 Lc).2
  haveI : IsScalarTower k⟮X⟯ K0⟮X⟯ Lc := constant_chart_base_tower k K0 Lc
  haveI : IsGalois K0⟮X⟯ Lc := IsGalois.tower_top_of_isGalois k⟮X⟯ K0⟮X⟯ Lc
  -- the E chart
  letI : Algebra E[X] Lc := constantPolyAlgebra k E Lc
  letI : Algebra E⟮X⟯ Lc := constantRatAlgebra k E Lc
  haveI : IsScalarTower E[X] E⟮X⟯ Lc := constant_chart_poly_tower k E Lc
  haveI : IsScalarTower E E[X] Lc := constant_chart_constants_tower k E Lc
  haveI : IsScalarTower E E⟮X⟯ Lc := constant_chart_rat_constants_tower k E Lc
  haveI : _root_.FunctionField E Lc := (constant_chart_finite_separable k E Lc).1
  haveI : Algebra.IsSeparable E⟮X⟯ Lc := (constant_chart_finite_separable k E Lc).2
  have hXK0 : algebraMap K0⟮X⟯ Lc RatFunc.X = algebraMap k⟮X⟯ Lc RatFunc.X :=
    constantRatHom_X k K0 Lc
  have hXEk : algebraMap E⟮X⟯ Lc RatFunc.X = algebraMap k⟮X⟯ Lc RatFunc.X :=
    constantRatHom_X k E Lc
  have hXK0E : algebraMap K0⟮X⟯ Lc RatFunc.X = algebraMap E⟮X⟯ Lc RatFunc.X := hXK0.trans hXEk.symm
  -- the cover and its genus
  have hgenL : constantCompositum 𝓜 E Lc = ⊤ := constantExtension_generated E₀ 𝓜 E
  have hxgen : algebraMap 𝓜 Lc (XK E₀ 𝓜) = XK E Lc := by
    change algebraMap 𝓜 Lc (algebraMap E₀⟮X⟯ 𝓜 RatFunc.X) = algebraMap E⟮X⟯ Lc RatFunc.X
    have hXM : algebraMap E₀⟮X⟯ 𝓜 RatFunc.X = algebraMap k⟮X⟯ 𝓜 RatFunc.X :=
      constantRatHom_X k E₀ 𝓜
    rw [hXM, ← IsScalarTower.algebraMap_apply k⟮X⟯ 𝓜 Lc]
    exact hXEk.symm
  have hgenus : genus E Lc = coverGenus k F := genus_of_cover hgenL hxgen
  -- the curve inside the cover
  have hXF : algebraMap K0⟮X⟯ Lc RatFunc.X = algebraMap F Lc (algebraMap k⟮X⟯ F RatFunc.X) := by
    rw [hXK0]
    apply Subtype.ext
    exact IsScalarTower.algebraMap_apply k⟮X⟯ F Ωc RatFunc.X
  haveI : Fact (algebraMap K0⟮X⟯ Lc RatFunc.X ∈ constantCompositum F K0 Lc) :=
    ⟨by rw [hXF]; exact (constantCompositum F K0 Lc).algebraMap_mem _⟩
  letI := curveAlgF F K0 Lc
  haveI := curveTowerF F K0 Lc
  letI := curveAlgk k F K0 Lc
  haveI := curveTowerkF k F K0 Lc
  haveI := curveTowerkK0 k F K0 Lc
  haveI := curveFinite F K0 Lc
  haveI := curveFull k F K0 Lc
  -- the order of every twisted lift, and the degree over the base constant extension
  have hord : ∀ ψ : Lc ≃ₐ[K0] Lc,
      ψ (algebraMap K0⟮X⟯ Lc RatFunc.X) = algebraMap K0⟮X⟯ Lc RatFunc.X →
      (∀ c : E, ψ (algebraMap E Lc c) = algebraMap E Lc c) →
      orderOf ((frobLift k F K0 E Lc).trans ψ) = finrank K0 E := fun ψ hψX hψE =>
    twist_order (B := k⟮X⟯) (M := 𝓜) (algebraMap K0⟮X⟯ Lc RatFunc.X)
      (fun γ hγX b => by
        rw [IsScalarTower.algebraMap_apply k⟮X⟯ K0⟮X⟯ Lc]
        exact fixes_ratFunc γ hγX _)
      hgenL m (Nat.factorial_pos _) (Nat.dvd_factorial (coverDegree_pos k F) le_rfl) hfrE
      (frobLift k F K0 E Lc) (frobLift_X k F K0 E Lc) (frobLift_const k F K0 E Lc) ψ hψX hψE
  have hkB : ∀ r : k⟮X⟯, algebraMap k⟮X⟯ Lc r ∈ baseField K0 E Lc := by
    intro r
    rw [IsScalarTower.algebraMap_apply k⟮X⟯ K0⟮X⟯ Lc]
    exact (baseField K0 E Lc).algebraMap_mem _
  have hD : finrank (baseField K0 E Lc) Lc ≤ coverDegree k F :=
    finrank_le_of_compositum (k0 := E₀) (B := k⟮X⟯) (M := 𝓜) (E := E)
      (fun r => ⟨⟨_, hkB r⟩, rfl⟩)
      (fun c => ⟨⟨_, algebraMap_mem_constantCompositum K0⟮X⟯ E Lc c⟩, rfl⟩) hgenL
  have hqK0 : Fintype.card K0 = p^(a*n) := by
    rw [Module.card_eq_pow_finrank (K := k) (V := K0), hq, ← pow_mul]
  exact level_final k F K0 E Lc (curveField F K0 Lc) (curve_gen F K0 Lc)
    (hRatTower := chart_tower K0 E Lc hXK0E) (frobLift k F K0 E Lc) (frobLift_X k F K0 E Lc)
    (frobLift_const k F K0 E Lc) (frobLift_curve k F K0 E Lc) hord (coverDegree k F) hD
    (Dvd.intro 1 (by rw [hfrE, mul_one])) hXK0E p (a*n) hqK0 (coverGenus k F) hgenus ht
    n hn_def.symm

end Level

section Wrap
variable (k F : Type) [Field k] [Field F] [Fintype k]
  [Algebra k F] [Algebra k[X] F] [Algebra k⟮X⟯ F] [IsScalarTower k k[X] F]
  [IsScalarTower k[X] k⟮X⟯ F] [IsScalarTower k k⟮X⟯ F] [_root_.FunctionField k F]
  [Algebra.IsSeparable k⟮X⟯ F] [FunctionField.IsFullConstantField k F]

/-- The two-sided bound for the closed-point sum in every positive extension degree. -/
theorem level_bounds (p : ℕ) [Fact p.Prime] [CharP k p] (a : ℕ)
    (hq : Fintype.card k = p^a) (n : ℕ) (hn : 0 < n)
    (ht : (coverGenus k F + 2)^2 < p^((a*n)/2)) :
    closedPointSum k F n ≤ p^(a*n) + (2*coverGenus k F+3)*p^(a*n - a*n/2) ∧
    p^(a*n) + 1 ≤ closedPointSum k F n +
      (coverDegree k F - 1)*((2*coverGenus k F+3)*p^(a*n - a*n/2)) := by
  classical
  haveI : NeZero n := ⟨hn.ne'⟩
  haveI : NeZero (coverDegree k F).factorial := ⟨Nat.factorial_ne_zero _⟩
  letI : Fintype (FiniteField.Extension k p n) := Fintype.ofFinite _
  haveI : CharP (FiniteField.Extension k p n) p :=
    charP_of_injective_algebraMap (algebraMap k (FiniteField.Extension k p n)).injective p
  letI : Algebra k (FiniteField.Extension (FiniteField.Extension k p n) p
      (coverDegree k F).factorial) :=
    ((algebraMap (FiniteField.Extension k p n) (FiniteField.Extension
      (FiniteField.Extension k p n) p (coverDegree k F).factorial)).comp
      (algebraMap k (FiniteField.Extension k p n))).toAlgebra
  haveI : IsScalarTower k (FiniteField.Extension k p n) (FiniteField.Extension
      (FiniteField.Extension k p n) p (coverDegree k F).factorial) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hfrK0 : finrank k (FiniteField.Extension k p n) = n := FiniteField.finrank_extension k p n
  have hfrE : finrank (FiniteField.Extension k p n) (FiniteField.Extension
      (FiniteField.Extension k p n) p (coverDegree k F).factorial) = (coverDegree k F).factorial :=
    FiniteField.finrank_extension _ p _
  have hdvd : finrank k (CoverConstants k F) ∣ finrank k (FiniteField.Extension
      (FiniteField.Extension k p n) p (coverDegree k F).factorial) := by
    rw [← Module.finrank_mul_finrank k (FiniteField.Extension k p n) (FiniteField.Extension
      (FiniteField.Extension k p n) p (coverDegree k F).factorial), hfrE]
    apply Dvd.dvd.mul_left
    exact Nat.dvd_factorial (Module.finrank_pos (R := k) (M := CoverConstants k F))
      (coverConstants_degree_le k F)
  obtain ⟨f0⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := k) (K := CoverConstants k F)
    (L := FiniteField.Extension (FiniteField.Extension k p n) p (coverDegree k F).factorial) hdvd
  letI := f0.toAlgebra
  haveI := IsScalarTower.of_algHom f0
  have h := level_core k F p (FiniteField.Extension k p n) (FiniteField.Extension
      (FiniteField.Extension k p n) p (coverDegree k F).factorial) a hq hfrE (by rw [hfrK0]; exact ht)
  rw [hfrK0] at h
  exact h

end Wrap

/-! ### The eventual two-sided error and the Weil bound -/

section Final
variable (k F : Type) [Field k] [Field F] [Fintype k]
  [Algebra k F] [Algebra k[X] F] [Algebra k⟮X⟯ F] [IsScalarTower k k[X] F]
  [IsScalarTower k[X] k⟮X⟯ F] [_root_.FunctionField k F]
  [Algebra.IsSeparable k⟮X⟯ F] [FunctionField.IsFullConstantField k F]

/-- The extra exponent of the twisted bound is at most half a power plus one half. -/
theorem half_power_le (p a n : ℕ) (hp : 1 ≤ p) :
    ((p : ℝ))^(a*n - a*n/2) ≤ Real.sqrt p * Real.sqrt ((p : ℝ)^a) ^ n := by
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hR : 0 ≤ Real.sqrt p * Real.sqrt ((p : ℝ)^a) ^ n :=
    mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) _)
  apply (pow_le_pow_iff_left₀ (pow_nonneg hp0 _) hR two_ne_zero).mp
  have h1 : Real.sqrt (p : ℝ) ^ 2 = p := Real.sq_sqrt hp0
  have h2 : Real.sqrt ((p : ℝ)^a) ^ 2 = (p : ℝ)^a := Real.sq_sqrt (pow_nonneg hp0 _)
  have hsq : (Real.sqrt p * Real.sqrt ((p : ℝ)^a) ^ n)^2 = (p : ℝ)^(a*n+1) := by
    calc (Real.sqrt p * Real.sqrt ((p : ℝ)^a) ^ n)^2
        = Real.sqrt (p : ℝ) ^ 2 * (Real.sqrt ((p : ℝ)^a) ^ 2) ^ n := by ring
      _ = (p : ℝ) * ((p : ℝ)^a) ^ n := by rw [h1, h2]
      _ = (p : ℝ)^(a*n+1) := by rw [← pow_mul, pow_succ, mul_comm]
  rw [hsq, ← pow_mul]
  apply pow_le_pow_right₀ hp1
  generalize a*n = t
  omega

/-- The eventual two-sided closed-point error at the square-root scale. -/
theorem eventual_two_sided_error :
    ∃ C : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ‖(closedPointSum k F n : ℂ) - ((Nat.card k : ℂ)^n + 1)‖ ≤
        C * Real.sqrt (Nat.card k) ^ n := by
  classical
  haveI := ratFuncTower k F
  obtain ⟨p, hchar⟩ : ∃ p, CharP k p := ⟨ringChar k, inferInstance⟩
  haveI := hchar
  obtain ⟨a', hpr, hcard⟩ := FiniteField.card k p
  haveI : Fact p.Prime := ⟨hpr⟩
  set a : ℕ := (a' : ℕ) with ha_def
  have ha : 1 ≤ a := a'.pos
  have hq : Fintype.card k = p^a := hcard
  have hp1 : 1 < p := hpr.one_lt
  set g := coverGenus k F with hg
  set D := coverDegree k F with hDdef
  have hD1 : 1 ≤ D := coverDegree_pos k F
  refine ⟨(D : ℝ) * (2*g+3) * Real.sqrt p, 2*(g+2)^2 + 1, fun n hn => ?_⟩
  have hn0 : 0 < n := lt_of_lt_of_le (Nat.succ_pos _) hn
  have ht : (g + 2)^2 < p^((a*n)/2) := by
    have hle : n ≤ a*n := Nat.le_mul_of_pos_left n ha
    have h1 : (g + 2)^2 ≤ (a*n)/2 := by
      generalize (g + 2)^2 = G at hn ⊢
      generalize a*n = an at hle ⊢
      omega
    exact lt_of_le_of_lt h1 (Nat.lt_pow_self hp1)
  obtain ⟨hup, hlow⟩ := level_bounds k F p a hq n hn0 ht
  set S := closedPointSum k F n
  set e := a*n - a*n/2
  have hqn : (Nat.card k : ℝ)^n = (p : ℝ)^(a*n) := by
    rw [Nat.card_eq_fintype_card, hq]
    push_cast
    rw [← pow_mul]
  have hupR : (S : ℝ) ≤ (Nat.card k : ℝ)^n + (2*g+3) * (p : ℝ)^e := by
    rw [hqn]
    exact_mod_cast hup
  have hlowR : (Nat.card k : ℝ)^n + 1 ≤ S + (D - 1 : ℝ) * ((2*g+3) * (p : ℝ)^e) := by
    rw [hqn]
    have h := hlow
    have h' : ((p^(a*n) + 1 : ℕ) : ℝ) ≤ ((S + (D - 1)*((2*g+3)*p^e) : ℕ) : ℝ) :=
      by exact_mod_cast h
    push_cast [Nat.cast_sub hD1] at h'
    linarith
  have hpe : (p : ℝ)^e ≤ Real.sqrt p * Real.sqrt (Nat.card k) ^ n := by
    have h := half_power_le p a n hp1.le
    rw [Nat.card_eq_fintype_card, hq]
    push_cast
    exact h
  have hB : 0 ≤ (2*g+3 : ℝ) * (p : ℝ)^e := by positivity
  have hD1R : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hnorm : ‖(S : ℂ) - ((Nat.card k : ℂ)^n + 1)‖ =
      |(S : ℝ) - ((Nat.card k : ℝ)^n + 1)| := by
    have he : (S : ℂ) - ((Nat.card k : ℂ)^n + 1) =
        (((S : ℝ) - ((Nat.card k : ℝ)^n + 1) : ℝ) : ℂ) := by push_cast; ring
    rw [he, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, abs_le]
  have hbig : (2*g+3 : ℝ) * (p : ℝ)^e ≤ (2*g+3) * (Real.sqrt p * Real.sqrt (Nat.card k) ^ n) :=
    mul_le_mul_of_nonneg_left hpe (by positivity)
  have hfin : (D : ℝ) * ((2*g+3) * (p : ℝ)^e) ≤
      (D : ℝ) * (2*g+3) * Real.sqrt p * Real.sqrt (Nat.card k) ^ n := by
    have := mul_le_mul_of_nonneg_left hbig (by positivity : (0 : ℝ) ≤ D)
    linarith
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hD1R) hB, hfin, hupR, hlowR]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hD1R) hB, hfin, hupR, hlowR]

/-- The Weil error for every positive extension degree. -/
theorem weil_closed_point (n : ℕ) (hn : n ≠ 0) :
    ‖(closedPointSum k F n : ℂ) - ((Nat.card k : ℂ)^n + 1)‖ ≤
      (2 * genus k F : ℕ) * Real.sqrt (Nat.card k) ^ n := by
  obtain ⟨C, N, hb⟩ := eventual_two_sided_error k F
  have hq1 : 1 < Nat.card k := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have hR : 0 < Real.sqrt (Nat.card k) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < Nat.card k))
  have hRq : Real.sqrt (Nat.card k) < (Nat.card k : ℝ) :=
    Real.sqrt_lt_self_iff.mpr (by exact_mod_cast hq1)
  exact closed_point_uniform_error_of_eventual k F (Real.sqrt (Nat.card k)) C hR hRq N hb n hn

/-- Degree-one places are counted by the first closed-point sum. -/
theorem degree_one_card_eq :
    Nat.card {P : Place k F // P.degree = 1} = closedPointSum k F 1 := by
  have hgen : constantCompositum F k F = ⊤ :=
    top_unique fun x _ => (constantCompositum F k F).algebraMap_mem x
  rw [constant_rational_place_count k F k F hgen, Module.finrank_self]

/-- The Hasse--Weil bound for degree-one places of a function field over a finite field. -/
theorem weil_degree_one :
    |(Nat.card {P : Place k F // P.degree = 1} : ℝ) - ((Nat.card k : ℝ) + 1)| ≤
      2 * (genus k F : ℝ) * Real.sqrt (Nat.card k) := by
  have h := weil_closed_point k F 1 one_ne_zero
  rw [← degree_one_card_eq k F] at h
  have he : ((Nat.card {P : Place k F // P.degree = 1} : ℕ) : ℂ) - ((Nat.card k : ℂ)^1 + 1) =
      ((((Nat.card {P : Place k F // P.degree = 1} : ℕ) : ℝ) - ((Nat.card k : ℝ) + 1) : ℝ) : ℂ) := by
    push_cast; ring
  rw [he, Complex.norm_real, Real.norm_eq_abs, pow_one] at h
  push_cast at h
  linarith

/-- The lower bound: at least `q + 1 - 2 g sqrt q` places of degree one. -/
theorem degree_one_lower :
    (Nat.card k : ℝ) + 1 - 2 * (genus k F : ℝ) * Real.sqrt (Nat.card k) ≤
      (Nat.card {P : Place k F // P.degree = 1} : ℝ) := by
  have h := weil_degree_one k F
  rw [abs_le] at h
  linarith [h.1]

end Final

end Mathproof.Problem18CurvePointLowerBound20261001
end
end

-- Module 1277/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeCurveFinal20261001
section
/-! # The unrestricted solver is correct given the Weil lower bound

Assembly of item 10 and item 12: `curvePoint_of_coords` (curve case from H1 = `WeilLower K`, with the
shared quantitative inputs H2 = `coordRelations` and H3 = `coordDegree`) instantiated at every descent
degree gives the `CurvePoint` family of `PencilParts`, hence `PointExistence` and the correctness of
the counted solver `run`.  The only remaining mathematical hypothesis is `WeilLower K`.
Lead module (Claude), 2026-10-02. -/

set_option autoImplicit false

namespace Mathproof.Problem18ClaudeCurveFinal20261001
open Mathproof.Problem18ClaudeCurveFromCoords20261001
open Mathproof.Problem18ClaudePencilParts20261001
open Mathproof.Problem18ClaudeBridgeAssembly20261001
open Mathproof.Problem18ClaudeBackendInstance20261001
open Mathproof.Problem18ClaudeCurveInputs20261001
open Mathproof.Problem18ComponentDescent20261001
open Mathproof.Problem18CurveQuantitativeInputs20261001
open Mathproof.Problem18CurveUniformRelations20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18MacaulayAlgorithm20260930
open Mathproof.Problem18PolynomialCompression20261001
open Mathproof.Problem18ClaudeUnrestrictedSolver20261001
open Problem18ArrayElimination20260929

variable {K : Type} [Field K] [DecidableEq K] [Fintype K]
variable (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] [Algebra.IsAlgebraic K L]

/-- The curve threshold at descent degree `d`: the format constant of the curve case. -/
def curveThreshold (n d : ℕ) : ℕ :=
  curveQcCoords n (coefficientBound n (descentDegree n d)) (degreeBound n (descentDegree n d))

/-- The Weil lower bound, from `degree_one_lower`. -/
theorem weilLower : WeilLower K :=
  fun F _ _ _ _ _ _ _ _ _ => Problem18CurvePointLowerBound20261001.degree_one_lower K F

end Mathproof.Problem18ClaudeCurveFinal20261001
end

-- Module 1278/1686: Mathproof.Meta.Problem18P34Control20261002Math
section
set_option autoImplicit false
namespace Mathproof.Problem18P34Control20261002Math
open MvPolynomial
open Problem18AllFormatRoot20260930 Problem18MacaulayAlgorithm20260930
open Problem18ClaudeSolverAssembly20261001 Problem18ClaudeBackendInstance20261001
open Problem18ClaudeInterfaceRun20261001 Problem18ClaudeUnrestrictedSolver20261001
open Problem18PolynomialCompression20261001 Problem18ArrayElimination20260929
open Problem18FixedComponentTest20261001 Problem18CollisionLocus20261001
open Problem18CollisionChild20261001 Problem18FrobeniusComponentCollision20260930
open Problem18ComponentCollisionDepth20260930 Problem18ComponentCollisionRecursion20260930
open Problem18ClaudeCurveFinal20261001
noncomputable section
variable {K : Type} [Field K] [DecidableEq K] [Fintype K]

def value (n : Nat) : (l d : Nat) → List (DenseInput n d K) → Bool
  | 0,_,_ => false
  | l+1,d,rows => if (fixedTest n d rows).1 then true else value n l (collDeg n d) (child n d rows).1

/-- The unit-ideal test is an optional early exit. Dimension descent applies
also to the empty locus, so fixed-component testing and collision descent suffice. -/
theorem correct_of_point (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] [Algebra.IsAlgebraic K L]
    (n : Nat) (T : Nat → Nat) (hpt : PointExistence (K := K) L n T) :
    ∀ (l d : Nat) (rows : List (DenseInput n d K)) fs, Represents rows fs →
      levelThresholdT n T l d < Fintype.card K → geomDim L fs+1 ≤ (l : WithBot ℕ∞) →
      (value n l d rows=true ↔ ∃ x : Fin n → K,∀ f∈fs,eval x f=0) := by
  intro l
  induction l with
  | zero =>
    intro d rows fs hrep hq hdim
    simp only [value,Bool.false_eq_true,false_iff,not_exists]
    exact fun x=>no_rational_of_dim_bot L fs (by simpa using hdim) x
  | succ l ih =>
    intro d rows fs hrep hq hdim
    have hqd : T d<Fintype.card K := (Nat.le_max_left _ _).trans_lt hq
    have hqc : levelThresholdT n T l (collDeg n d)<Fintype.card K := (Nat.le_max_right _ _).trans_lt hq
    let G:=backend L n T hpt
    cases hf : (fixedTest n d rows).1 with
    | true =>
      simp only [value,hf,if_true,true_iff]
      exact G.pointExistence d rows fs hrep hqd ((G.fixedTest_correct d rows fs hrep).mp hf)
    | false =>
      simp only [value,hf,Bool.false_eq_true,if_false]
      have hno : ¬HasFixedComponent L fs := fun h => by
        have hh: (fixedTest n d rows).1=true:=(G.fixedTest_correct d rows fs hrep).mpr h
        rw [hf] at hh; contradiction
      obtain ⟨gs,hgs,hiff,hdim'⟩:=G.child_spec d rows fs hrep hno
      have hd : geomDim L gs+1≤(l:WithBot ℕ∞):=hdim'.trans (le_of_add_one_le_succ hdim)
      rw [ih (collDeg n d) (child n d rows).1 gs hgs hqc hd]
      exact exists_congr fun x=>(hiff x).symm

end
end Mathproof.Problem18P34Control20261002Math
end

-- Module 1279/1686: Mathproof.Meta.Problem18P34Machine20261002IO
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace Mathproof.Problem18P34Machine20261002IO
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeFieldMacros20261001 Problem18ClaudeFieldMacrosInstancePow20261001
open Problem18ClaudeIMPSlots20261001 Problem18DenseMonomialEnumeration20260930
open Mathproof.Meta.Problem18BoundedControlledDicksonEnumeration20260930
open Problem18MacaulayAlgorithm20260930
open Problem18ClaudeIMPAxpy20261001
open Problem18ClaudeIMPCopy20261001
open Problem18ClaudeIMPPivot20261001
open Problem18ClaudeIMPElim20261001
open Problem18ClaudeIMPReduce20261001
open Problem18ClaudeIMPZero20261001
open Problem18ClaudeIMPConst20261001
open Problem18ClaudeIMPCertBuild20261001
open Problem18ClaudeIMPCertRows20261001
open Problem18ClaudeIMPCert20261001
open Problem18ClaudeIMPMacaulay20261001
open Problem18ClaudeIMPMulX20261001
open Problem18ClaudeIMPResidue20261001
open Problem18ClaudeIMPFrobenius20261001
open Problem18ClaudeIMPFrobRow20261001
open Problem18ClaudeIMPRowGather20261001
open Problem18ClaudeIMPGeometric20261001
open Problem18ClaudeIMPGather20261001
open Problem18ClaudeIMPConsts20261001
open Problem18ClaudePolyExprCom20261001
noncomputable section

def TapeSafe (_r : FieldNames) (c : Com) : Prop := noRead c ∧ c.NoWrite
@[simp] theorem io_skip (r : FieldNames) : TapeSafe r .skip := by simp [TapeSafe,noRead,Com.NoWrite] <;> tauto
@[simp] theorem io_assign (r : FieldNames) (x : String) (e : Expr) : TapeSafe r (.assign x e) := by simp [TapeSafe,noRead,Com.NoWrite] <;> tauto
@[simp] theorem io_store (r : FieldNames) (a b : Expr) : TapeSafe r (.store r.mem a b) := by simp [TapeSafe,noRead,Com.NoWrite] <;> tauto
@[simp] theorem io_seq (r : FieldNames) (c d : Com) : TapeSafe r (.seq c d) ↔ TapeSafe r c ∧ TapeSafe r d := by simp [TapeSafe,noRead,Com.NoWrite] <;> tauto
@[simp] theorem io_ite (r : FieldNames) (b : Cond) (c d : Com) : TapeSafe r (.ite b c d) ↔ TapeSafe r c ∧ TapeSafe r d := by simp [TapeSafe,noRead,Com.NoWrite] <;> tauto
@[simp] theorem io_while (r : FieldNames) (b : Cond) (c : Com) : TapeSafe r (.while b c) ↔ TapeSafe r c := Iff.rfl
@[simp] theorem io_call (r : FieldNames) (a b o : Expr) (c : Com) : TapeSafe r (call r a b o c) ↔ TapeSafe r c := by simp [call]
@[simp] theorem io_mcall (r : FieldNames) (q : RNames) (c : Com) (a b o : Expr) : TapeSafe r (mcall r q c a b o) ↔ TapeSafe r c := by simp [mcall]

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {F : FieldPresentation K} {r : FieldNames}
structure TapeSafeMacros (M : FieldMacros F r) : Prop where
  copy : TapeSafe r M.copy
  add : TapeSafe r M.add
  neg : TapeSafe r M.neg
  sub : TapeSafe r M.sub
  mul : TapeSafe r M.mul
  inv : TapeSafe r M.inv
  pow : TapeSafe r M.pow
  eq : TapeSafe r M.eq

theorem field_tapeSafe (F : FieldPresentation K) : TapeSafeMacros (fieldMacros F) := by
  constructor <;> dsimp only [fieldMacros] <;> unfold TapeSafe
  all_goals first
    | exact ⟨pow_noRead,pow_noWrite⟩
    | exact ⟨inv_noRead,inv_noWrite⟩
    | simp [noRead,Com.NoWrite,Problem18IMPFieldAddition20261001.pointRoutine,
        Problem18IMPFieldAddition20261001.pointBody,
        Problem18IMPFieldAddition20261001.eqRoutine,Problem18IMPFieldAddition20261001.eqBody,
        Problem18IMPFieldMultiplication20261001.mulCore,
        Problem18IMPFieldMultiplication20261001.initAccumulator,
        Problem18IMPFieldMultiplication20261001.hornerIteration,
        Problem18IMPFieldMultiplication20261001.storeLoop,
        Problem18IMPFieldMultiplication20261001.storeBody]

@[simp] theorem io_gather (M : FieldMacros F r) (hM : TapeSafeMacros M) (q : RNames)
    (S O : Expr) (tbl : List (Option Nat)) (j : Nat) : TapeSafe r (gatherCom M q S O tbl j) := by
  induction tbl generalizing j with
  | nil => simp [gatherCom]
  | cons a as ih => simp [gatherCom,hM.copy,ih]

@[simp] theorem io_IMPAxpy_axpyBody (M : FieldMacros F r) (q : RNames) (D S : Expr) (hM : TapeSafeMacros M) :
    TapeSafe r (Problem18ClaudeIMPAxpy20261001.axpyBody M q D S) := by
  simp [Problem18ClaudeIMPAxpy20261001.axpyBody,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem io_IMPAxpy_axpyLoop (M : FieldMacros F r) (q : RNames) (D S : Expr) (hM : TapeSafeMacros M) :
    TapeSafe r (Problem18ClaudeIMPAxpy20261001.axpyLoop M q D S) := by
  simp [Problem18ClaudeIMPAxpy20261001.axpyLoop,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem io_IMPCopy_copyBody (M : FieldMacros F r) (q : RNames) (D S : Expr) (hM : TapeSafeMacros M) :
    TapeSafe r (Problem18ClaudeIMPCopy20261001.copyBody M q D S) := by
  simp [Problem18ClaudeIMPCopy20261001.copyBody,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem io_IMPCopy_copyLoop (M : FieldMacros F r) (q : RNames) (D S : Expr) (hM : TapeSafeMacros M) :
    TapeSafe r (Problem18ClaudeIMPCopy20261001.copyLoop M q D S) := by
  simp [Problem18ClaudeIMPCopy20261001.copyLoop,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem io_IMPPivot_pivotBody (M : FieldMacros F r) (q : RNames) (hM : TapeSafeMacros M) :
    TapeSafe r (Problem18ClaudeIMPPivot20261001.pivotBody M q) := by
  simp [Problem18ClaudeIMPPivot20261001.pivotBody,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem io_IMPPivot_pivotLoop (M : FieldMacros F r) (q : RNames) (hM : TapeSafeMacros M) :
    TapeSafe r (Problem18ClaudeIMPPivot20261001.pivotLoop M q) := by
  simp [Problem18ClaudeIMPPivot20261001.pivotLoop,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem io_IMPElim_rowElimBody (M : FieldMacros F r) (q : RNames) (hM : TapeSafeMacros M) :
    TapeSafe r (Problem18ClaudeIMPElim20261001.rowElimBody M q) := by
  simp [Problem18ClaudeIMPElim20261001.rowElimBody,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem io_IMPElim_elimPhase (M : FieldMacros F r) (q : RNames) (hM : TapeSafeMacros M) :
    TapeSafe r (Problem18ClaudeIMPElim20261001.elimPhase M q) := by
  simp [Problem18ClaudeIMPElim20261001.elimPhase,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem io_IMPReduce_stepBody (M : FieldMacros F r) (q : RNames) (hM : TapeSafeMacros M) :
    TapeSafe r (Problem18ClaudeIMPReduce20261001.stepBody M q) := by
  simp [Problem18ClaudeIMPReduce20261001.stepBody,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem io_IMPReduce_reduceLoop (M : FieldMacros F r) (q : RNames) (hM : TapeSafeMacros M) :
    TapeSafe r (Problem18ClaudeIMPReduce20261001.reduceLoop M q) := by
  simp [Problem18ClaudeIMPReduce20261001.reduceLoop,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem io_IMPZero_zeroBody (M : FieldMacros F r) (q : RNames) (z k : String) (hM : TapeSafeMacros M) :
    TapeSafe r (Problem18ClaudeIMPZero20261001.zeroBody M q z k) := by
  simp [Problem18ClaudeIMPZero20261001.zeroBody,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem io_IMPZero_zeroTest (M : FieldMacros F r) (q : RNames) (z k : String) (hM : TapeSafeMacros M) :
    TapeSafe r (Problem18ClaudeIMPZero20261001.zeroTest M q z k) := by
  simp [Problem18ClaudeIMPZero20261001.zeroTest,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem io_IMPConst_constBody (r : FieldNames) (q : RNames) (ci : String) (S : Expr) :
    TapeSafe r (Problem18ClaudeIMPConst20261001.constBody r q ci S) := by
  simp [Problem18ClaudeIMPConst20261001.constBody]

@[simp] theorem io_IMPConst_constLoad (r : FieldNames) (q : RNames) (ci : String) (S : Expr) (v : ℕ) :
    TapeSafe r (Problem18ClaudeIMPConst20261001.constLoad r q ci S v) := by
  simp [Problem18ClaudeIMPConst20261001.constLoad]

@[simp] theorem io_constE (r : FieldNames) (q : RNames) (ci : String) (S V : Expr) :
    TapeSafe r (constLoadE r q ci S V) := by simp [constLoadE]
@[simp] theorem io_consts (r : FieldNames) (q : RNames) (ci : String) (S : Expr)
    (vs : List Nat) (j : Nat) : TapeSafe r (constsCom r q ci S vs j) := by
  induction vs generalizing j with
  | nil => simp [constsCom]
  | cons a as ih => simp [constsCom,ih]

@[simp] theorem io_IMPCertBuild_fillBody (r : FieldNames) (q : RNames) (an : ANames) (base : Expr) :
    TapeSafe r (Problem18ClaudeIMPCertBuild20261001.fillBody r q an base) := by
  simp [Problem18ClaudeIMPCertBuild20261001.fillBody]

@[simp] theorem io_IMPCertBuild_fillLoop (r : FieldNames) (q : RNames) (an : ANames) (base : Expr) :
    TapeSafe r (Problem18ClaudeIMPCertBuild20261001.fillLoop r q an base) := by
  simp [Problem18ClaudeIMPCertBuild20261001.fillLoop]

@[simp] theorem io_IMPCertBuild_mapBody (r : FieldNames) (q : RNames) (c : Com) (D S : Expr) (hc : TapeSafe r c) :
    TapeSafe r (Problem18ClaudeIMPCertBuild20261001.mapBody r q c D S) := by
  simp [Problem18ClaudeIMPCertBuild20261001.mapBody,hc]

@[simp] theorem io_IMPCertBuild_mapLoop (r : FieldNames) (q : RNames) (c : Com) (D S : Expr) (hc : TapeSafe r c) :
    TapeSafe r (Problem18ClaudeIMPCertBuild20261001.mapLoop r q c D S) := by
  simp [Problem18ClaudeIMPCertBuild20261001.mapLoop,hc]

@[simp] theorem io_IMPCertRows_buildBody (M : FieldMacros F r) (q : RNames) (an : ANames) (hM : TapeSafeMacros M) :
    TapeSafe r (Problem18ClaudeIMPCertRows20261001.buildBody M q an) := by
  simp [Problem18ClaudeIMPCertRows20261001.buildBody,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem io_IMPCertRows_buildLoop (M : FieldMacros F r) (q : RNames) (an : ANames) (hM : TapeSafeMacros M) :
    TapeSafe r (Problem18ClaudeIMPCertRows20261001.buildLoop M q an) := by
  simp [Problem18ClaudeIMPCertRows20261001.buildLoop,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem io_IMPCert_certCom (M : FieldMacros F r) (q : RNames) (an : ANames) (hM : TapeSafeMacros M) :
    TapeSafe r (Problem18ClaudeIMPCert20261001.certCom M q an) := by
  simp [Problem18ClaudeIMPCert20261001.certCom,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem io_macGathers (M : FieldMacros F r) (hM : TapeSafeMacros M) (q : RNames)
    (mn : MNames) (n d E : Nat) (as : List (FinExponent n)) (j : Nat) :
    TapeSafe r (macGathers M q mn n d E as j) := by
  induction as generalizing j with
  | nil => simp [macGathers]
  | cons a as ih => simp [macGathers,hM,ih]

@[simp] theorem io_IMPMacaulay_macBody (M : FieldMacros F r) (q : RNames) (mn : MNames) (n d E : Nat) (hM : TapeSafeMacros M) :
    TapeSafe r (Problem18ClaudeIMPMacaulay20261001.macBody M q mn n d E) := by
  simp [Problem18ClaudeIMPMacaulay20261001.macBody,hM]

@[simp] theorem io_IMPMacaulay_macLoop (M : FieldMacros F r) (q : RNames) (mn : MNames) (n d E : ℕ) (hM : TapeSafeMacros M) :
    TapeSafe r (Problem18ClaudeIMPMacaulay20261001.macLoop M q mn n d E) := by
  simp [Problem18ClaudeIMPMacaulay20261001.macLoop,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem io_IMPMulX_mulXBody (M : FieldMacros F r) (q : RNames) (j : String) (C W O : Expr) (D T : ℕ) (hM : TapeSafeMacros M) :
    TapeSafe r (Problem18ClaudeIMPMulX20261001.mulXBody M q j C W O D T) := by
  simp [Problem18ClaudeIMPMulX20261001.mulXBody,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem io_IMPMulX_mulXCom (M : FieldMacros F r) (q : RNames) (j : String) (C W O : Expr) (D T : ℕ) (hM : TapeSafeMacros M) :
    TapeSafe r (Problem18ClaudeIMPMulX20261001.mulXCom M q j C W O D T) := by
  simp [Problem18ClaudeIMPMulX20261001.mulXCom,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem io_IMPResidue_mulModBody (M : FieldMacros F r) (q : RNames) (mj xj : String) (C Qe A X1 X2 : Expr)
    (D : ℕ) (hM : TapeSafeMacros M) :
    TapeSafe r (Problem18ClaudeIMPResidue20261001.mulModBody M q mj xj C Qe A X1 X2 D) := by
  simp [Problem18ClaudeIMPResidue20261001.mulModBody,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem io_IMPResidue_mulModCom (M : FieldMacros F r) (q : RNames) (mj xj : String) (C P Qe A X1 X2 : Expr)
    (D : ℕ) (hM : TapeSafeMacros M) :
    TapeSafe r (Problem18ClaudeIMPResidue20261001.mulModCom M q mj xj C P Qe A X1 X2 D) := by
  simp [Problem18ClaudeIMPResidue20261001.mulModCom,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem io_IMPFrobenius_oneCom (M : FieldMacros F r) (q : RNames) (ci : String) (A : Expr) (D : ℕ) (hM : TapeSafeMacros M) :
    TapeSafe r (Problem18ClaudeIMPFrobenius20261001.oneCom M q ci A D) := by
  simp [Problem18ClaudeIMPFrobenius20261001.oneCom,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem io_IMPFrobenius_sqmulCom (M : FieldMacros F r) (q : RNames) (fn : FNames) (C Xv A S X1 X2 : Expr) (D : ℕ) (hM : TapeSafeMacros M) :
    TapeSafe r (Problem18ClaudeIMPFrobenius20261001.sqmulCom M q fn C Xv A S X1 X2 D) := by
  simp [Problem18ClaudeIMPFrobenius20261001.sqmulCom,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem io_IMPFrobenius_stepBody (M : FieldMacros F r) (q : RNames) (fn : FNames) (qr : String)
    (C Xv A S X1 X2 : Expr) (D : ℕ) (hM : TapeSafeMacros M) :
    TapeSafe r (Problem18ClaudeIMPFrobenius20261001.stepBody M q fn qr C Xv A S X1 X2 D) := by
  simp [Problem18ClaudeIMPFrobenius20261001.stepBody,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem io_IMPFrobenius_loopCom (M : FieldMacros F r) (q : RNames) (fn : FNames) (qr : String)
    (C Xv A S X1 X2 : Expr) (D : ℕ) (hM : TapeSafeMacros M) :
    TapeSafe r (Problem18ClaudeIMPFrobenius20261001.loopCom M q fn qr C Xv A S X1 X2 D) := by
  simp [Problem18ClaudeIMPFrobenius20261001.loopCom,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem io_IMPFrobenius_frobCom (M : FieldMacros F r) (q : RNames) (fn : FNames) (qr : String)
    (C Xv A S X1 X2 : Expr) (D : ℕ) (hM : TapeSafeMacros M) :
    TapeSafe r (Problem18ClaudeIMPFrobenius20261001.frobCom M q fn qr C Xv A S X1 X2 D) := by
  simp [Problem18ClaudeIMPFrobenius20261001.frobCom,Problem18ClaudeIMPHalve20261001.halveCom,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem io_IMPFrobRow_subOneAt (M : FieldMacros F r) (q : RNames) (ci : String) (O T1 T2 : Expr) (p : ℕ) (hM : TapeSafeMacros M) :
    TapeSafe r (Problem18ClaudeIMPFrobRow20261001.subOneAt M q ci O T1 T2 p) := by
  simp [Problem18ClaudeIMPFrobRow20261001.subOneAt,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem io_IMPFrobRow_frobRowCom (M : FieldMacros F r) (q : RNames) (ci : String) (Rr O T1 T2 : Expr)
    {n : ℕ} (Bdeg D : ℕ) (i : Fin n) (hM : TapeSafeMacros M) :
    TapeSafe r (Problem18ClaudeIMPFrobRow20261001.frobRowCom M q ci Rr O T1 T2 Bdeg D i) := by
  simp [Problem18ClaudeIMPFrobRow20261001.frobRowCom,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]
  split_ifs <;> simp [hM]

@[simp] theorem io_IMPFrobRow_negBody (M : FieldMacros F r) (q : RNames) (ci : String) (Src C : Expr) (hM : TapeSafeMacros M) :
    TapeSafe r (Problem18ClaudeIMPFrobRow20261001.negBody M q ci Src C) := by
  simp [Problem18ClaudeIMPFrobRow20261001.negBody,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem io_IMPFrobRow_negLoadCom (M : FieldMacros F r) (q : RNames) (ci : String) (Src C : Expr) (D : ℕ) (hM : TapeSafeMacros M) :
    TapeSafe r (Problem18ClaudeIMPFrobRow20261001.negLoadCom M q ci Src C D) := by
  simp [Problem18ClaudeIMPFrobRow20261001.negLoadCom,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem io_IMPFrobRow_frobRowFullCom (M : FieldMacros F r) (q : RNames) (fn : FNames) (qr : String)
    (Src C Xv A S X1 X2 O T1 T2 : Expr) {n : ℕ} (Bdeg D : ℕ) (i : Fin n) (hM : TapeSafeMacros M) :
    TapeSafe r (Problem18ClaudeIMPFrobRow20261001.frobRowFullCom M q fn qr Src C Xv A S X1 X2 O T1 T2 Bdeg D i) := by
  simp [Problem18ClaudeIMPFrobRow20261001.frobRowFullCom,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem io_IMPRowGather_rgBody (M : FieldMacros F r) (q : RNames) (mn : MNames) (Ls : ℕ) (tbl : List (Option ℕ)) (hM : TapeSafeMacros M) :
    TapeSafe r (Problem18ClaudeIMPRowGather20261001.rgBody M q mn Ls tbl) := by
  simp [Problem18ClaudeIMPRowGather20261001.rgBody,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem io_IMPRowGather_rgLoop (M : FieldMacros F r) (q : RNames) (mn : MNames) (Ls : ℕ) (tbl : List (Option ℕ)) (hM : TapeSafeMacros M) :
    TapeSafe r (Problem18ClaudeIMPRowGather20261001.rgLoop M q mn Ls tbl) := by
  simp [Problem18ClaudeIMPRowGather20261001.rgLoop,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

@[simp] theorem io_IMPGeometric_geoCom (M : FieldMacros F r) (q : RNames) (gn : GNames) (n d : ℕ) (hM : TapeSafeMacros M) :
    TapeSafe r (Problem18ClaudeIMPGeometric20261001.geoCom M q gn n d) := by
  simp [Problem18ClaudeIMPGeometric20261001.geoCom,hM,hM.copy,hM.add,hM.neg,hM.sub,hM.mul,hM.inv,hM.pow,hM.eq]

open Problem18ConcreteSolverCoordinates20261002 Problem18ConcreteSolverNames20261002
open Problem18QuantifierElimination20261001 (Clause)
open Problem18FixedComponentTest20261001
open Problem18BoundedEncoding20260930 (PolyExpr)
@[simp] theorem io_point (q : RNames) (an : ANames) :
    TapeSafe canonical (Problem18ConcreteSolverPoint20261001.coordinateProgram q an) := by
  simp [Problem18ConcreteSolverPoint20261001.coordinateProgram,field_tapeSafe]

@[simp] theorem io_certificate (q : RNames) (mn : MNames) (an : ANames) (n d E R : Nat)
    (v : Vector Nat (R*lenL n d E)) (query : Vector Nat (lenL n d E)) :
    TapeSafe canonical (Problem18ConcreteSolverCertificate20261001.program q mn an n d E R v query) := by
  simp [Problem18ConcreteSolverCertificate20261001.program,field_tapeSafe]

@[simp] theorem io_eliminant (q : RNames) (mn : MNames) (an : ANames) (n d : Nat) (i : Fin n) :
    TapeSafe canonical (Problem18ConcreteSolverEliminant20261002.program q mn an n d i) := by
  simp [Problem18ConcreteSolverEliminant20261002.program]

@[simp] theorem io_frob (q : RNames) (mn : MNames) (an : ANames) (fn : FNames) (qr : String)
    (a : Problem18ConcreteSolverFrobenius20261002.Region) (n d count ov : Nat) (i : Fin n) :
    TapeSafe canonical (Problem18ConcreteSolverFrobenius20261002.program q mn an fn qr a n d count ov i) := by
  simp [Problem18ConcreteSolverFrobenius20261002.program,
    Problem18ConcreteSolverFrobenius20261002.frobProgram,field_tapeSafe]

@[simp] theorem io_step (a : Names) (n d count reserve : Nat) (i : Fin n) :
    TapeSafe canonical (step a n d count reserve i) := by
  simp [step,Problem18ConcreteSolverControl20261002.accumulate]

@[simp] theorem io_loop (a : Names) (n d count reserve k : Nat) :
    TapeSafe canonical (Problem18ConcreteSolverCoordinateLoop20261002.program a n d count reserve k) := by
  induction k with
  | zero => simp [Problem18ConcreteSolverCoordinateLoop20261002.program]
  | succ k ih =>
    simp only [Problem18ConcreteSolverCoordinateLoop20261002.program]
    split_ifs <;> simp [ih]

@[simp] theorem io_system (a : Names) (n d count reserve : Nat) :
    TapeSafe canonical (Problem18ConcreteSolverSystem20261002.copyProgram a n d count reserve) := by
  simp [Problem18ConcreteSolverSystem20261002.copyProgram,field_tapeSafe]

@[simp] theorem io_build (a : Names) (n d count reserve : Nat) :
    TapeSafe canonical (Problem18ConcreteSolverBuild20261002.program a n d count reserve) := by
  simp [Problem18ConcreteSolverBuild20261002.program]

@[simp] theorem io_finish (a : Names) (gn : GNames) (n d count reserve : Nat) :
    TapeSafe canonical (Problem18ConcreteSolverDecision20261002.finish a gn n d count reserve) := by
  simp [Problem18ConcreteSolverDecision20261002.finish,field_tapeSafe]

@[simp] theorem io_decision (a : Names) (gn : GNames) (n d count reserve : Nat) :
    TapeSafe canonical (Problem18ConcreteSolverDecision20261002.program a gn n d count reserve) := by
  simp [Problem18ConcreteSolverDecision20261002.program]

@[simp] theorem io_assignments (r : FieldNames) (xs : List (String × Expr)) :
    TapeSafe r (Problem18IMPAssignments20261002.program xs) := by
  induction xs with
  | nil => simp [Problem18IMPAssignments20261002.program]
  | cons a xs ih => rcases a with ⟨x,e⟩; simp [Problem18IMPAssignments20261002.program,ih]

@[simp] theorem io_setup (n d count reserve : Nat) :
    TapeSafe canonical (Problem18ConcreteSolverSetup20261002.program n d count reserve) := by
  simp [Problem18ConcreteSolverSetup20261002.program]

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {F : FieldPresentation K} {r : FieldNames}

@[simp] theorem io_op {c : Nat} (M : FieldMacros F r) (hM : TapeSafeMacros M) (q : RNames)
    (ci : String) (X T : Expr) (e : PolyExpr (Fin c) Int) (k : Nat) :
    TapeSafe r (opCode M q ci X T e k) := by
  induction e generalizing k with
  | var i => simp [opCode]
  | const z => simp [opCode]
  | add a b ia ib => simp [opCode,ia,ib,hM.add]
  | mul a b ia ib => simp [opCode,ia,ib,hM.mul]

@[simp] theorem io_expr {c : Nat} (M : FieldMacros F r) (hM : TapeSafeMacros M) (q : RNames)
    (ci : String) (X O T : Expr) (e : PolyExpr (Fin c) Int) :
    TapeSafe r (polyExprCom M q ci X O T e) := by simp [polyExprCom,hM,hM.copy]

@[simp] theorem io_vec {c : Nat} (M : FieldMacros F r) (hM : TapeSafeMacros M) (q : RNames)
    (ci : String) (X T O : Expr) (es : List (PolyExpr (Fin c) Int)) :
    TapeSafe r (polyVecCom M q ci X T O es) := by
  induction es generalizing O with
  | nil => simp [polyVecCom]
  | cons e es ih => simp [polyVecCom,hM,ih]

@[simp] theorem io_clauseLoad {c n : Nat} (M : FieldMacros F r) (hM : TapeSafeMacros M)
    (q : RNames) (ci : String) (X T O : Expr) (L d : Nat)
    (ps : List (PolyExpr (Fin c ⊕ Fin n) Int)) (j : Nat) :
    TapeSafe r (Problem18ClaudeIMPClauseLoad20261001.clauseLoadCom M q ci X T O L d ps j) := by
  induction ps generalizing j with
  | nil => simp [Problem18ClaudeIMPClauseLoad20261001.clauseLoadCom]
  | cons p ps ih => simp [Problem18ClaudeIMPClauseLoad20261001.clauseLoadCom,hM,ih]

@[simp] theorem io_clause {c m : Nat} (cl : Clause (Fin (c+m)) Int) (D : Nat) :
    TapeSafe canonical (Problem18ConcreteClauseDecision20261002.program cl D) := by
  simp [Problem18ConcreteClauseDecision20261002.program,field_tapeSafe]

@[simp] theorem io_exists {α : Type} (r : FieldNames) (f : α → Lax13Proofs.Imp.Com)
    (hf : ∀a,TapeSafe r (f a)) (flag found : String) (xs : List α) :
    TapeSafe r (Problem18IndexedSequencers20261002.existsMappedCom f flag found xs) := by
  induction xs with
  | nil => simp [Problem18IndexedSequencers20261002.existsMappedCom]
  | cons a xs ih => simp [Problem18IndexedSequencers20261002.existsMappedCom,hf,ih]

@[simp] theorem io_layout (bank count : String) :
    TapeSafe canonical (Problem18ConcreteLayoutBank20261002.program bank count) := by
  simp [Problem18ConcreteLayoutBank20261002.program]

@[simp] theorem io_arrayCopy (src dst idx count : String) :
    TapeSafe canonical (Problem18ConcreteArrayCopy20261002.program src dst idx count) := by
  simp [TapeSafe,noRead,Com.NoWrite,Problem18ConcreteArrayCopy20261002.program,
    Problem18ConcreteArrayCopy20261002.body]

@[simp] theorem io_prepared {c m : Nat} (cl : Clause (Fin (c+m)) Int) (D : Nat)
    (memoryBank layoutBank idx count : String) :
    TapeSafe canonical (Problem18ConcretePreparedClause20261002.program cl D memoryBank layoutBank idx count) := by
  simp [Problem18ConcretePreparedClause20261002.program,Problem18ConcreteClauseSandbox20261002.program]

@[simp] theorem io_pattern (n d D : Nat) (memoryBank layoutBank idx count clauseFlag patternFlag : String)
    (pat : Σ k : Nat, Fin k → Fin (Problem18ComponentParameters20261001.boxSize n (Problem18ComponentParametersGeom20261001.cpE n d))) :
    TapeSafe canonical (Problem18ConcreteFixedTestProgram20261002.patternProgram n d D
      memoryBank layoutBank idx count clauseFlag patternFlag pat) := by
  simp [Problem18ConcreteFixedTestProgram20261002.patternProgram,
    Problem18ConcretePatternProgram20261002.program,Problem18ConcreteClauseBatch20261002.program,
    Problem18ConcreteClauseBatch20261002.compile]

@[simp] theorem fixed_tapeSafe (n M d : Nat) :
    TapeSafe canonical ((Problem18RecursiveBankRebuild20261002.config n M).program n d) := by
  simp [Problem18ConcreteFixedLevelRoutine20261002.Config.program,
    Problem18ConcreteFixedTestProgram20261002.program]

theorem fixed_noWrite (n M d : Nat) :
    ((Problem18RecursiveBankRebuild20261002.config n M).program n d).NoWrite :=
  (fixed_tapeSafe n M d).2

end
end Mathproof.Problem18P34Machine20261002IO
end

-- Module 1280/1686: Mathproof.Meta.Problem18P34Control20261002Run
section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
namespace Mathproof.Problem18P34Control20261002Run
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18IMPFieldLayout20261001
open Problem18AllFormatRoot20260930 Problem18MacaulayAlgorithm20260930
open Problem18CollisionLocus20261001 Problem18CollisionChild20261001
open Problem18RecursiveBankRebuild20261002 Problem18RecursiveWorkspace20261002
open Problem18RecursiveWorkspaceCost20261002 Problem18P34Control20261002Cost
open Problem18FixedComponentTest20261001 Problem18P34Control20261002Math
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def program (F : FieldPresentation K) (n M : Nat) (answer : String) : Nat → Nat → Com
  | 0,_ => .assign answer (.lit 0)
  | l+1,d => .seq ((config n M).program n d)
      (.ite (.eq (.var (config n M).fixedFlag) (.lit 1)) (.assign answer (.lit 1))
        (.seq (Problem18RecursiveWorkspaceStep20261002.program F n d M)
          (program F n M answer l (collDeg n d))))

def cost (F : FieldPresentation K) (n M : Nat) : Nat → Nat → Nat
  | 0,_ => 2
  | l+1,d => (config n M).fixedCost F n d 0+6+
      Problem18RecursiveWorkspaceStep20261002.cost F n d M+cost F n M l (collDeg n d)

def coefficient (n : Nat) : Nat → Nat → Nat
  | 0,_ => 2
  | l+1,d => fixedCoeff n d+6+stepCoefficient n d+coefficient n l (collDeg n d)

theorem cost_bound (F : FieldPresentation K) (n M l d : Nat) :
    cost F n M l d ≤ coefficient n l d*scale F M := by
  induction l generalizing d with
  | zero => simpa [cost,coefficient] using Nat.mul_le_mul_left 2 (scale_bounds F M).1
  | succ l ih =>
    have hf:=fixed_bound F n d M 0
    have hs:=step_bound F n d M
    have ht:=ih (collDeg n d)
    have h1:1 ≤ scale F M := (scale_bounds F M).1
    simp only [cost,coefficient]
    nlinarith

/-- Executes the entire large-field decision controller, including every physical
child rebuild. The only state premise is the initial checked workspace invariant. -/
theorem run (F : FieldPresentation K) (n l d S B M : Nat) (answer : String)
    (rows : List (DenseInput n d K)) (σ : Env) (h : Loaded F n l d S B M rows σ) :
    ∃τ,Run B (program F n M answer l d) σ τ (cost F n M l d) ∧
      τ.vars answer=(if value n l d rows then 1 else 0) ∧
      (∀ a,(τ.arrs a).length=(σ.arrs a).length) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  induction l generalizing d rows σ with
  | zero =>
    refine ⟨σ.setVar answer 0,Run.assign (evalB_lit (by have hh:=h.seven; omega)),?_,?_,rfl,rfl⟩
    · simp [value,vars_setVar]
    · intro a; rfl
  | succ l ih =>
    obtain ⟨ξ,hf,hflag,hξ,hi⟩:=Problem18P34Control20261002Fixed.run F n (l+1) d S B M rows σ h
    have hout:ξ.out=σ.out:=hf.out_eq (Problem18P34Machine20261002IO.fixed_noWrite n M d)
    have hflagB:ξ.vars (config n M).fixedFlag<B:=by rw [hflag]; split <;> have hh:=h.seven <;> omega
    have he: (Cond.eq (.var (config n M).fixedFlag) (.lit 1)).evalB B ξ =
        some (ξ.vars (config n M).fixedFlag == 1) :=
      evalB_condEq (evalB_var hflagB) (evalB_lit (by have hh:=h.seven; omega))
    cases hv : (fixedTest n d rows).1 with
    | true =>
      have hcond:(Cond.eq (.var (config n M).fixedFlag) (.lit 1)).evalB B ξ=some true := by
        simpa [hflag,hv] using he
      have ha:=Run.assign (B:=B) (σ:=ξ) (x:=answer) (evalB_lit (n:=1) (by have hh:=h.seven; omega))
      refine ⟨ξ.setVar answer 1,(hf.seq (Run.ite_true (d:=_) hcond ha)).mono ?_,?_,?_,hi,hout⟩
      · simp only [cost,Cond.size,Expr.size]
        have hc:(config n M).fixedCost F n d rows.length=(config n M).fixedCost F n d 0:=rfl
        omega
      · simp [value,hv,vars_setVar]
      · intro a; exact (run_frame hf).2.2.1 a
    | false =>
      have hcond:(Cond.eq (.var (config n M).fixedFlag) (.lit 1)).evalB B ξ=some false := by
        simpa [hflag,hv] using he
      obtain ⟨υ,hs,hυ,hi2,ho2⟩:=Problem18RecursiveWorkspaceStep20261002.run F n l d S B M rows ξ hξ
      obtain ⟨τ,ht,hanswer,hlen,hi3,ho3⟩:=ih (collDeg n d) (child n d rows).1 υ hυ
      refine ⟨τ,(hf.seq (Run.ite_false (c:=_) hcond (hs.seq ht))).mono ?_,?_,?_,
        hi3.trans (hi2.trans hi),ho3.trans (ho2.trans hout)⟩
      · simp only [cost,Cond.size,Expr.size]
        have hc:(config n M).fixedCost F n d rows.length=(config n M).fixedCost F n d 0:=rfl
        omega
      · simpa [value,hv] using hanswer
      · intro a; exact (hlen a).trans (((run_frame hs).2.2.1 a).trans ((run_frame hf).2.2.1 a))

theorem run_bounded (F : FieldPresentation K) (n l d S B M : Nat) (answer : String)
    (rows : List (DenseInput n d K)) (σ : Env) (h : Loaded F n l d S B M rows σ) :
    ∃τ,Run B (program F n M answer l d) σ τ (coefficient n l d*scale F M) ∧
      τ.vars answer=(if value n l d rows then 1 else 0) ∧
      (∀ a,(τ.arrs a).length=(σ.arrs a).length) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨τ,hr,rest⟩:=run F n l d S B M answer rows σ h
  exact ⟨τ,hr.mono (cost_bound F n M l d),rest⟩
end
end Mathproof.Problem18P34Control20261002Run
end

-- Module 1281/1686: Mathproof.Meta.Problem18SolverDegreeProfile20261001
section
/-! Degree-indexed finite-depth solver composition.

The numeric profile is fixed before the runtime field. Point existence is needed
only above the threshold for the current degree, not above one constant for all
degrees. The final threshold is the maximum over the finite collision path.
This module does NOT construct the geometric services or close package 12.
-/
namespace Mathproof.Problem18SolverDegreeProfile20261001
open MvPolynomial
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18MacaulayAlgorithm20260930
open Mathproof.Problem18PolynomialCompression20261001
open Mathproof.Problem18GeometricEmptinessAlgorithm20260930
open Mathproof.Problem18SmallFieldEnumeration20261001
open Mathproof.Problem18BinaryPower20260930
open Mathproof.Problem18PresentationSize20260930
open Mathproof.Problem18ClaudeSolverAssembly20261001
open Problem18ArrayElimination20260929

/-- Field-independent numerical data, selected once for the solver family. -/
structure FormatProfile where
  childDegree : Nat → Nat
  pointThreshold : Nat → Nat
  fixedBudget : Nat → Nat → Nat
  childBudget : Nat → Nat → Nat
  childRows : Nat → Nat → Nat
  fixedBudget_mono : ∀ d r r', r ≤ r' → fixedBudget d r ≤ fixedBudget d r'
  childBudget_mono : ∀ d r r', r ≤ r' → childBudget d r ≤ childBudget d r'
  childRows_mono : ∀ d r r', r ≤ r' → childRows d r ≤ childRows d r'

/-- Maximum of the thresholds at the finitely many degrees actually visited. -/
def threshold (P : FormatProfile) : Nat → Nat → Nat
  | 0, _ => 0
  | l + 1, d => max (P.pointThreshold d) (threshold P l (P.childDegree d))

theorem pointThreshold_le (P : FormatProfile) (l d : Nat) :
    P.pointThreshold d ≤ threshold P (l + 1) d := le_max_left _ _

theorem childThreshold_le (P : FormatProfile) (l d : Nat) :
    threshold P l (P.childDegree d) ≤ threshold P (l + 1) d := le_max_right _ _

variable {K : Type} [Field K] [DecidableEq K] [Fintype K]
variable {L : Type} [Field L] [Algebra K L] [IsAlgClosed L] [Algebra.IsAlgebraic K L]

/-- Genuine geometric operations and their contracts. These must still be constructed. -/
structure Services (n : Nat) (P : FormatProfile) where
  fixedTest : (d : Nat) → List (DenseInput n d K) → Bool × Nat
  child : (d : Nat) → List (DenseInput n d K) →
    List (DenseInput n (P.childDegree d) K) × Nat
  fixedTest_correct : ∀ d rows fs, Represents rows fs →
    ((fixedTest d rows).1 = true ↔ HasFixedComponent L fs)
  child_spec : ∀ d rows fs, Represents rows fs → ¬ HasFixedComponent L fs →
    ∃ gs, Represents (child d rows).1 gs ∧
      (∀ x : Fin n → K, (∀ f ∈ fs, eval x f = 0) ↔ ∀ g ∈ gs, eval x g = 0) ∧
      geomDim L gs + 1 ≤ geomDim L fs
  pointExistence : ∀ (d : Nat) (rows : List (DenseInput n d K)) fs, Represents rows fs →
    P.pointThreshold d < Fintype.card K → HasFixedComponent L fs →
      ∃ x : Fin n → K, ∀ f ∈ fs, eval x f = 0
  fixedTest_cost : ∀ d rows,
    (fixedTest d rows).2 ≤ P.fixedBudget d rows.length * (Nat.size (Fintype.card K) + 1)
  child_cost : ∀ d rows, (child d rows).2 ≤
    P.childBudget d rows.length * (Nat.size (Fintype.card K) + 1)
  child_length : ∀ d rows, (child d rows).1.length ≤ P.childRows d rows.length

def solve {n : Nat} {P : FormatProfile} (B : Services (K := K) (L := L) n P) :
    Nat → (d : Nat) → List (DenseInput n d K) → Bool × Nat
  | 0, _, _ => (false, 0)
  | l + 1, d, rows =>
    let g := geometricFeasible d rows
    if g.1 = false then (false, g.2)
    else
      let h := B.fixedTest d rows
      if h.1 = true then (true, g.2 + h.2)
      else
        let c := B.child d rows
        let r := solve B l (P.childDegree d) c.1
        (r.1, g.2 + h.2 + c.2 + r.2)

theorem solve_correct {n : Nat} {P : FormatProfile} (B : Services (K := K) (L := L) n P) :
    ∀ l d rows fs, Represents rows fs →
      threshold P l d < Fintype.card K → geomDim L fs + 1 ≤ (l : WithBot ℕ∞) →
      ((solve B l d rows).1 = true ↔ ∃ x : Fin n → K, ∀ f ∈ fs, eval x f = 0) := by
  intro l
  induction l with
  | zero =>
    intro d rows fs hrep hq hdim
    simp only [solve, Bool.false_eq_true, false_iff, not_exists]
    exact fun x => no_rational_of_dim_bot L fs (by simpa using hdim) x
  | succ l ih =>
    intro d rows fs hrep hq hdim
    cases hg : (geometricFeasible d rows).1 with
    | false =>
      simp only [solve, hg, if_true, Bool.false_eq_true, false_iff, not_exists]
      exact fun x => no_rational_of_infeasible L rows fs hrep hg x
    | true =>
      cases hf : (B.fixedTest d rows).1 with
      | true =>
        simp only [solve, hg, hf, Bool.true_eq_false, if_false, if_true, true_iff]
        exact B.pointExistence d rows fs hrep
          (lt_of_le_of_lt (pointThreshold_le P l d) hq)
          ((B.fixedTest_correct d rows fs hrep).mp hf)
      | false =>
        simp only [solve, hg, hf, Bool.true_eq_false, Bool.false_eq_true, if_false]
        have hno : ¬ HasFixedComponent L fs := fun h => by
          have := (B.fixedTest_correct d rows fs hrep).mpr h
          rw [hf] at this
          exact Bool.false_ne_true this
        obtain ⟨gs, hgs, hiff, hdim'⟩ := B.child_spec d rows fs hrep hno
        have hdim'' : geomDim L gs + 1 ≤ (l : WithBot ℕ∞) :=
          hdim'.trans (le_of_add_one_le_succ hdim)
        rw [ih (P.childDegree d) (B.child d rows).1 gs hgs
          (lt_of_le_of_lt (childThreshold_le P l d) hq) hdim'']
        exact exists_congr fun x => (hiff x).symm

def decideSystem {n : Nat} {P : FormatProfile} (B : Services (K := K) (L := L) n P)
    (F : FieldPresentation K) (d : Nat) (rows : List (DenseInput n d K)) : Bool × Nat :=
  let q := binaryPower F.p F.e
  if q.1 ≤ threshold P (n + 1) d then
    let s := smallFieldDecide F rows
    (s.1, q.2 + s.2)
  else
    let s := solve B (n + 1) d rows
    (s.1, q.2 + s.2)

theorem decideSystem_correct {n : Nat} {P : FormatProfile}
    (B : Services (K := K) (L := L) n P) (F : FieldPresentation K)
    (d : Nat) (rows : List (DenseInput n d K)) fs (hrep : Represents rows fs) :
    (decideSystem B F d rows).1 = true ↔
      ∃ x : Fin n → K, ∀ v ∈ rows, denseEval x (read v) = 0 := by
  simp only [decideSystem, binaryPower_correct]
  split_ifs with hsmall
  · exact smallFieldDecide_correct F rows
  · have hq : threshold P (n + 1) d < Fintype.card K := by
      rw [presentation_card F]
      exact Nat.lt_of_not_le hsmall
    rw [solve_correct B (n + 1) d rows fs hrep hq (geomDim_le L fs)]
    exact exists_congr fun x => (represents_eval_iff hrep x).symm

/-- This recurrence is entirely field independent; s represents the field-size bit factor. -/
def workBound (P : FormatProfile) (n s : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | l + 1, d, r =>
    feasBudget n d r + P.fixedBudget d r * s + P.childBudget d r * s +
      workBound P n s l (P.childDegree d) (P.childRows d r)

end Mathproof.Problem18SolverDegreeProfile20261001
end

-- Module 1282/1686: Mathproof.Meta.Problem18SolverUniformCost20261001
section
/-! Uniform counted-operation bound including the small-field branch.
This does not construct Services or claim a RAM/bit-cost refinement.
-/
namespace Mathproof.Problem18SolverUniformCost20261001
open Mathproof.Problem18SolverDegreeProfile20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18MacaulayAlgorithm20260930
open Mathproof.Problem18SmallFieldEnumeration20261001
open Mathproof.Problem18CountedFairSampling20261001
open Mathproof.Problem18PresentationSize20260930
open Mathproof.Problem18BinaryPower20260930

/-- A computable coefficient depending on format/profile and row bound, never K. -/
def uniformCoefficient (P : FormatProfile) (n d R : Nat) : Nat :=
  2 + enumerationBudget n d (threshold P (n+1) d) (threshold P (n+1) d) R +
    workBound P n 1 (n+1) d R

variable {K L : Type} [Field K] [DecidableEq K] [Fintype K]
variable [Field L] [Algebra K L] [IsAlgClosed L] [Algebra.IsAlgebraic K L]

end Mathproof.Problem18SolverUniformCost20261001
end

-- Module 1283/1686: Mathproof.Meta.Problem18UniformActualGeometry20261001
section
/-! Actual component and collision routines in the uniform degree-profile solver.
Only the explicitly stated large-field point theorem remains a mathematical premise.
Initial coefficient compression makes the operation coefficient independent of the
number of input equations as well as the runtime field. This is not a RAM refinement. -/
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18UniformActualGeometry20261001
open MvPolynomial
open Mathproof.Problem18SolverDegreeProfile20261001
open Mathproof.Problem18SolverUniformCost20261001
open Mathproof.Problem18ClaudeSolverAssembly20261001
open Mathproof.Problem18ClaudeCollisionAdapter20261001
open Mathproof.Problem18ClaudeUnrestrictedSolver20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18MacaulayAlgorithm20260930
open Mathproof.Problem18PolynomialCompression20261001
open Problem18ArrayElimination20260929

/-- All numerical data are selected before the runtime finite field. -/
def profile (n : Nat) (T : Nat → Nat) : FormatProfile where
  childDegree := Problem18CollisionLocus20261001.collDeg n
  pointThreshold := T
  fixedBudget := Problem18FixedComponentTest20261001.fixedBudget n
  childBudget := Problem18CollisionChild20261001.childBudget n
  childRows := fun d _ => Problem18CollisionChild20261001.childBox n d
  fixedBudget_mono := Problem18FixedComponentTest20261001.fixedBudget_mono n
  childBudget_mono := Problem18CollisionChild20261001.childBudget_mono n
  childRows_mono := fun _ _ _ _ => le_rfl

/-- A format-only coefficient, independent of both K and the input row count. -/
def coefficient (n d : Nat) (T : Nat → Nat) : Nat :=
  testBudget ((d+1)^n) + uniformCoefficient (profile n T) n d ((d+1)^n)

variable {K L : Type} [Field K] [DecidableEq K] [Fintype K]
  [Field L] [Algebra K L] [IsAlgClosed L] [Algebra.IsAlgebraic K L]

/-- Degree-indexed large-field input; deliberately explicit and not yet discharged. -/
def PointExistence (L : Type) [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (n : Nat) (T : Nat → Nat) : Prop :=
  ∀ (d : Nat) (rows : List (DenseInput n d K)) (fs : List (MvPolynomial (Fin n) K)),
    Represents rows fs → T d < Fintype.card K → HasFixedComponent L fs →
      ∃ x : Fin n → K, ∀ f ∈ fs, eval x f = 0

/-- Instantiates every algorithmic service with the actual audited routines. -/
noncomputable def services (n : Nat) (T : Nat → Nat)
    (hpt : PointExistence (K := K) L n T) : Services (K := K) (L := L) n (profile n T) where
  fixedTest := Problem18FixedComponentTest20261001.fixedTest n
  child := Problem18CollisionChild20261001.child n
  fixedTest_correct := Problem18FixedComponentTest20261001.fixedTest_correct (L := L) n
  child_spec := fun d rows fs h hno => by
    obtain ⟨gs, hrep, hrad⟩ := Problem18CollisionChild20261001.child_spec (L := L) n d rows fs h
    exact ⟨gs, hrep, child_spec_of_radical_eq L fs gs hno hrad⟩
  pointExistence := hpt
  fixedTest_cost := Problem18FixedComponentTest20261001.fixedTest_cost n
  child_cost := Problem18CollisionChild20261001.child_cost n
  child_length := Problem18CollisionChild20261001.child_length n

/-- Compress the actual input and then execute the certified two-branch solver. -/
noncomputable def run (n : Nat) (T : Nat → Nat) (hpt : PointExistence (K := K) L n T)
    (F : FieldPresentation K) (d : Nat) (rows : List (DenseInput n d K)) : Bool × Nat :=
  let c := compress rows
  let r := decideSystem (services n T hpt) F d c.1
  (r.1, c.2 + r.2)

theorem run_correct (n : Nat) (T : Nat → Nat) (hpt : PointExistence (K := K) L n T)
    (F : FieldPresentation K) (d : Nat) (rows : List (DenseInput n d K))
    (hv : ∀ v ∈ rows, ∃ p : MvPolynomial (Fin n) K, ValidDenseInput d v p) :
    (run n T hpt F d rows).1 = true ↔
      ∃ x : Fin n → K, ∀ v ∈ rows, denseEval x (read v) = 0 := by
  obtain ⟨fs, hfs⟩ := exists_represents (compress rows).1
    (fun v hv' => hv v (compress_sublist_values rows v hv'))
  change (decideSystem (services n T hpt) F d (compress rows).1).1 = true ↔ _
  rw [decideSystem_correct (services n T hpt) F d (compress rows).1 fs hfs]
  exact exists_congr fun x => compress_linear_zeros rows (denseEval x)

end Mathproof.Problem18UniformActualGeometry20261001
end

-- Module 1284/1686: Mathproof.Meta.Problem18EffectivePointExistenceClosed20261001
section
/-! # Effective rational point existence: all geometric inputs discharged

The bound is selected from the number of variables and defining-equation degree,
before the field is supplied.  Claude's independently audited Weil theorem,
primitive-element and section results are combined with the audited uniform
coordinate bounds.  No point-count, curve-point, or backend hypothesis remains.

This is the defining-equation-degree formulation consumed by the actual solver,
not an assertion about an unidentified conventional affine variety degree.
The zero-variable and zero-dimensional cases are included explicitly.
-/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 60000

namespace Mathproof.Problem18EffectivePointExistenceClosed20261001
open MvPolynomial
open Mathproof.Problem18CurveQuantitativeInputs20261001
open Mathproof.Problem18CurveUniformRelations20261001
open Mathproof.Problem18ClaudeCurveInputs20261001
open Mathproof.Problem18ClaudeCurveFromCoords20261001
open Mathproof.Problem18ClaudePencilParts20261001
open Mathproof.Problem18ClaudeBridgeAssembly20261001
open Mathproof.Problem18ClaudePointBridge20261001
open Mathproof.Problem18ClaudePointBridgeT20261001
open Mathproof.Problem18ClaudeSolverAssembly20261001
open Mathproof.Problem18ComponentDescent20261001
open Mathproof.Problem18SectionTemplate20261001
open Mathproof.Problem18FrobeniusComponentCollision20260930

/-- Pure format-only curve threshold, with the primitive-element threshold included. -/
def curveThreshold (n d : Nat) : Nat :=
  curveQcCoords n (coefficientBound n d) (degreeBound n d)

/-- Pure format-only affine threshold.  The second term controls every pencil
specialization; dimension induction does not change the descended degree bound. -/
def pointThreshold (n d : Nat) : Nat :=
  max (curveThreshold n (descentDegree n d))
    (2 * (secClauseBound n (descentDegree n d) * secDegreeBound n (descentDegree n d)))

section Fields
variable {K : Type} [Field K] [DecidableEq K] [Fintype K]
variable (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] [Algebra.IsAlgebraic K L]

/-- H1 is a theorem, not a remaining hypothesis. -/
theorem weilLower : WeilLower K := by
  intro F instF instKF instPF instRF instKP instPR instFF instSep instFull
  exact Mathproof.Problem18CurvePointLowerBound20261001.degree_one_lower K F

/-- All quantitative inputs of the curve case are actual proved suppliers. -/
theorem curve_points (n d : Nat) : CurvePoint (K := K) L n d (curveThreshold n d) :=
  curvePoint_of_coords L n d (coefficientBound n d) (degreeBound n d)
    weilLower (coordRelations n d) (coordDegree n d)

/-- No variables: every input equation is a constant, and a proper geometric
component forces every such constant to be zero. No field-size bound is needed. -/
theorem zero_variable_point (fs : List (MvPolynomial (Fin 0) K))
    (hfix : HasFixedComponent L fs) :
    ∃ x : Fin 0 → K, ∀ f ∈ fs, eval x f = 0 := by
  classical
  obtain ⟨P, hP, -⟩ := hfix
  haveI : P.IsPrime := hP.isPrime
  refine ⟨Fin.elim0, ?_⟩
  intro f hf
  obtain ⟨c, rfl⟩ := C_surjective (Fin 0) f
  have hmem : C (algebraMap K L c) ∈ P := by
    apply hP.1.2
    exact Ideal.subset_span ⟨C c, hf, by simp⟩
  have hc : c = 0 := by
    by_contra h
    have hL : algebraMap K L c ≠ 0 := (map_ne_zero (algebraMap K L)).2 h
    have hu : IsUnit (C (algebraMap K L c) : MvPolynomial (Fin 0) L) :=
      (isUnit_iff_ne_zero.mpr hL).map C
    exact (Ideal.notMem_of_isUnit P hu) hmem
  simp [hc]

/-- Positive ambient dimension: instantiate the complete pencil construction. -/
theorem positive_variable_point (n d : Nat) (hn : 1 ≤ n)
    (fs : List (MvPolynomial (Fin n) K)) (hb : Bounded d fs)
    (hq : pointThreshold n d < Fintype.card K) (hfix : HasFixedComponent L fs) :
    ∃ x : Fin n → K, ∀ f ∈ fs, eval x f = 0 := by
  let P := pencilParts (K := K) L n hn (fun e => curveThreshold n (descentDegree n e))
    (fun e => curve_points L n (descentDegree n e))
  let B := bridgeT L (P.T d) P.Ω P.u P.u₀ P.hu P.hu₀ P.hB (P.Qc d) (P.hC d) (P.hd d)
  exact pointExistence_of_bridgeT L B fs hb hq hfix

/-- Package 10's actual solver-facing point theorem, all ambient and component
dimensions included, with a computable threshold independent of the field. -/
theorem rational_point (n d : Nat) (fs : List (MvPolynomial (Fin n) K))
    (hb : Bounded d fs) (hq : pointThreshold n d < Fintype.card K)
    (hfix : HasFixedComponent L fs) :
    ∃ x : Fin n → K, ∀ f ∈ fs, eval x f = 0 := by
  cases n with
  | zero => exact zero_variable_point L fs hfix
  | succ n => exact positive_variable_point L (n+1) d (by omega) fs hb hq hfix

/-- Exact closed supplier for Claude's unrestricted solver. -/
theorem backend_pointExistence (n : Nat) :
    Mathproof.Problem18ClaudeBackendInstance20261001.PointExistence
      (K := K) L n (pointThreshold n) := by
  intro d rows fs hrep hq hfix
  exact rational_point L n d fs (bounded_of_represents rows fs hrep) hq hfix

end Fields
end Mathproof.Problem18EffectivePointExistenceClosed20261001
end

-- Module 1285/1686: Mathproof.Meta.Problem18P34Control20261002Certificate
section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Mathproof.Problem18P34Control20261002Certificate
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18MacaulayAlgorithm20260930
open Problem18P34Control20261002Run Problem18RecursiveWorkspaceCost20261002
open Problem18P34Control20261002Math Problem18CollisionLocus20261001
open Problem18ClaudeInterfaceRun20261001 Problem18ClaudeUnrestrictedSolver20261001
open Problem18ClaudeSolverAssembly20261001 Problem18PolynomialCompression20261001
open Problem18ArrayElimination20260929
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def threshold (n d : Nat) : Nat :=
  levelThresholdT n (Problem18EffectivePointExistenceClosed20261001.pointThreshold n) (n+1) d

theorem correct (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] [Algebra.IsAlgebraic K L]
    (n d : Nat) (rows : List (DenseInput n d K))
    (hv : ∀v∈rows,∃p:MvPolynomial (Fin n) K,ValidDenseInput d v p)
    (hq : threshold n d < Fintype.card K) :
    value n (n+1) d rows=true ↔ ∃x:Fin n → K,∀v∈rows,denseEval x (read v)=0 := by
  obtain ⟨fs,hfs⟩:=exists_represents rows hv
  rw [correct_of_point L n _ (Problem18EffectivePointExistenceClosed20261001.backend_pointExistence L n)
    (n+1) d rows fs hfs hq (geomDim_le L fs)]
  exact exists_congr fun x=>(represents_eval_iff hfs x).symm

theorem memory_uniform (F : FieldPresentation K) (n M M' l d : Nat) (answer : String) :
    program F n M answer l d=program F n M' answer l d := by
  induction l generalizing d with
  | zero => rfl
  | succ l ih =>
    simp only [program,ih,Problem18RecursiveWorkspaceCertificate20261002.step_memory_uniform F n d M M']
    rfl

theorem field_uniform {L : Type} [Field L] [Fintype L] [DecidableEq L]
    (F : FieldPresentation K) (G : FieldPresentation L) (n M l d : Nat) (answer : String) :
    program F n M answer l d=program G n M answer l d := by
  induction l generalizing d with
  | zero => rfl
  | succ l ih =>
    simp only [program,ih,Problem18RecursiveCodeUniform20261002.step F G]

/-- One fixed program, exact rational feasibility, physical collision reconstruction,
and a format-only coefficient times the actual memory/field operation scale.
The premise is an initialized workspace, NOT a solver, geometry oracle or recursive executor. -/
theorem run_correct (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] [Algebra.IsAlgebraic K L]
    (F : FieldPresentation K) (n d S B M : Nat) (answer : String)
    (rows : List (DenseInput n d K)) (σ : Env)
    (h : Problem18RecursiveWorkspace20261002.Loaded F n (n+1) d S B M rows σ)
    (hv : ∀v∈rows,∃p:MvPolynomial (Fin n) K,ValidDenseInput d v p)
    (hq : threshold n d < Fintype.card K) :
    ∃τ,Run B (program F n 0 answer (n+1) d) σ τ
        (Problem18P34Control20261002Run.coefficient n (n+1) d*scale F M) ∧
      (τ.vars answer=1 ↔ ∃x:Fin n → K,∀v∈rows,denseEval x (read v)=0) ∧
      τ.vars answer ≤ 1 ∧ (∀a,(τ.arrs a).length=(σ.arrs a).length) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨τ,hr,hflag,hlen,hi,ho⟩:=run_bounded F n (n+1) d S B M answer rows σ h
  refine ⟨τ,?_,?_,?_,hlen,hi,ho⟩
  · simpa only [memory_uniform F n M 0 (n+1) d answer] using hr
  · rw [←correct L n d rows hv hq,hflag]
    cases value n (n+1) d rows <;> simp
  · rw [hflag]; split <;> omega
end
end Mathproof.Problem18P34Control20261002Certificate
end

-- Module 1287/1686: Mathproof.Meta.Problem18IMPFieldLoadedMemory20261001
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
namespace Mathproof.Problem18IMPFieldLoadedMemory20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning Lax13Proofs.Compile
open Problem18AllFormatRoot20260930
open Problem18IMPFieldLayout20261001 Problem18IMPFieldAddition20261001
open Problem18IMPFieldMultiplication20261001 Problem18IMPFieldPresentation20261001
open Problem18IMPFieldPowerInitialization20261001 Problem18IMPFieldPrimitives20261001
open Problem18IMPFixedCoordinates20261001 Problem18IMPFieldIO20261001
open Problem18IMPFieldProgram20261001

theorem readState_inside (r : Names) (σ : Env) (xs rest : List Nat)
    (hfit : σ.vars r.base+xs.length ≤ (σ.arrs r.array).length) (i : Nat) (hi : i < xs.length) :
    ((readState r σ xs rest xs.length).arrs r.array).getD (σ.vars r.base+i) 0=xs.getD i 0 := by
  simpa [readState,pointState,Names.point] using
    writeValues_inside (σ.arrs r.array) (σ.vars r.base) xs.length i
      (fun j=>xs.getD j 0) hfit hi

theorem readState_outside (r : Names) (σ : Env) (xs rest : List Nat)
    (i : Nat) (hi : i < (σ.arrs r.array).length)
    (hout : i < σ.vars r.base ∨ σ.vars r.base+xs.length ≤ i) :
    ((readState r σ xs rest xs.length).arrs r.array).getD i 0=(σ.arrs r.array).getD i 0 := by
  simpa [readState,pointState,Names.point] using
    writeValues_outside (σ.arrs r.array) (σ.vars r.base) xs.length i
      (fun j=>xs.getD j 0) hi hout

theorem readState_canonical (r : Names) (σ : Env) (xs rest : List Nat) (p : Nat)
    (hfit : σ.vars r.base+xs.length ≤ (σ.arrs r.array).length)
    (hold : ∀i < (σ.arrs r.array).length,(σ.arrs r.array).getD i 0 < p)
    (hnew : ∀v∈xs,v < p) :
    ∀i < ((readState r σ xs rest xs.length).arrs r.array).length,
      ((readState r σ xs rest xs.length).arrs r.array).getD i 0 < p := by
  intro i hi
  rw [readState_length] at hi
  by_cases hout : i < σ.vars r.base ∨ σ.vars r.base+xs.length ≤ i
  · rw [readState_outside r σ xs rest i hi hout]; exact hold i hi
  · have hj : i-σ.vars r.base < xs.length := by omega
    have hh:=readState_inside r σ xs rest hfit (i-σ.vars r.base) hj
    rw [Nat.add_sub_of_le (by omega)] at hh
    rw [hh,List.getD_eq_getElem xs 0 hj]
    exact hnew _ (List.getElem_mem hj)

theorem loadedState_array_length (σ : Env) (ms as bs : List Nat) (a : String) :
    ((loadedState σ ms as bs).arrs a).length=(σ.arrs a).length := by
  by_cases ha:a=canonical.mem <;>
    simp [loadedState,loadedFirst,loadedMonic,loadedModulus,readState_length,ha]

theorem setArr_canonical (σ : Env) (arr : String) (p j v : Nat)
    (hold : ∀i < (σ.arrs arr).length,(σ.arrs arr).getD i 0 < p) (hv : v < p) :
    ∀i < ((σ.setArr arr j v).arrs arr).length,((σ.setArr arr j v).arrs arr).getD i 0 < p := by
  intro i hi
  simp only [arrs_setArr,ite_true,List.length_set] at hi ⊢
  by_cases hji:j=i
  · subst j
    rw [getD_set_same _ _ _ hi]; exact hv
  · rw [getD_set_other _ _ _ _ hi hji]; exact hold i hi

theorem loadedState_canonical (σ : Env) (ms as bs : List Nat) (e p : Nat)
    (hm : ms.length=e) (ha : as.length=e) (hb : bs.length=e)
    (hmod : σ.vars canonical.modBase=0) (hfirst : σ.vars canonical.aBase=e+1)
    (hsecond : σ.vars canonical.bBase=2*e+1)
    (hfit : 3*e+1 ≤ (σ.arrs canonical.mem).length) (hp : 1 < p)
    (hold : ∀i < (σ.arrs canonical.mem).length,(σ.arrs canonical.mem).getD i 0 < p)
    (hnew : ∀v∈ms++as++bs,v < p) :
    ∀i < ((loadedState σ ms as bs).arrs canonical.mem).length,
      ((loadedState σ ms as bs).arrs canonical.mem).getD i 0 < p := by
  have hmC:=readState_canonical (blockNames canonical.modBase) σ ms (as++bs) p
    (by simp only [blockNames,hmod,hm]; omega) hold
    (fun v hv=>hnew v (by simp [hv]))
  have hsC:=setArr_canonical (loadedModulus σ ms as bs) canonical.mem p ms.length 1 hmC hp
  have haPtr : (loadedMonic σ ms as bs).vars canonical.aBase=e+1 := by
    simp only [loadedMonic,vars_setArr]
    exact (readState_vars _ _ _ _ _ _ (by decide) (by decide)).trans hfirst
  have hbPtr : (loadedFirst σ ms as bs).vars canonical.bBase=2*e+1 := by
    simp only [loadedFirst,loadedMonic,loadedModulus]
    rw [readState_vars _ _ _ _ _ _ (by decide) (by decide),vars_setArr,
      readState_vars _ _ _ _ _ _ (by decide) (by decide)]
    exact hsecond
  have haLen : ((loadedMonic σ ms as bs).arrs canonical.mem).length=
      (σ.arrs canonical.mem).length := by
    simp [loadedMonic,loadedModulus,readState_length]
  have hbLen : ((loadedFirst σ ms as bs).arrs canonical.mem).length=
      (σ.arrs canonical.mem).length := by
    simp [loadedFirst,loadedMonic,loadedModulus,readState_length]
  have haC:=readState_canonical (blockNames canonical.aBase) (loadedMonic σ ms as bs) as bs p
    (by simp only [blockNames,haPtr,ha,haLen]; omega) hsC
    (fun v hv=>hnew v (by simp [hv]))
  exact readState_canonical (blockNames canonical.bBase) (loadedFirst σ ms as bs) bs [] p
    (by simp only [blockNames,hbPtr,hb,hbLen]; omega) haC
    (fun v hv=>hnew v (by simp [hv]))

theorem loadedState_cells (σ : Env) (ms as bs : List Nat) (e : Nat)
    (hm : ms.length=e) (ha : as.length=e) (hb : bs.length=e)
    (hmod : σ.vars canonical.modBase=0) (hfirst : σ.vars canonical.aBase=e+1)
    (hsecond : σ.vars canonical.bBase=2*e+1)
    (hfit : 3*e+1 ≤ (σ.arrs canonical.mem).length) :
    (∀i < e,((loadedState σ ms as bs).arrs canonical.mem).getD i 0=ms.getD i 0) ∧
    (∀i < e,((loadedState σ ms as bs).arrs canonical.mem).getD (e+1+i) 0=as.getD i 0) ∧
    (∀i < e,((loadedState σ ms as bs).arrs canonical.mem).getD (2*e+1+i) 0=bs.getD i 0) := by
  have haPtr : (loadedMonic σ ms as bs).vars canonical.aBase=e+1 := by
    simp only [loadedMonic,vars_setArr]
    exact (readState_vars _ _ _ _ _ _ (by decide) (by decide)).trans hfirst
  have hbPtr : (loadedFirst σ ms as bs).vars canonical.bBase=2*e+1 := by
    simp only [loadedFirst,loadedMonic,loadedModulus]
    rw [readState_vars _ _ _ _ _ _ (by decide) (by decide),vars_setArr,
      readState_vars _ _ _ _ _ _ (by decide) (by decide)]
    exact hsecond
  have hmLen : ((loadedModulus σ ms as bs).arrs canonical.mem).length=
      (σ.arrs canonical.mem).length := readState_length _ _ _ _ _ _
  have haLen : ((loadedMonic σ ms as bs).arrs canonical.mem).length=
      (σ.arrs canonical.mem).length := by simp [loadedMonic,hmLen]
  have hbLen : ((loadedFirst σ ms as bs).arrs canonical.mem).length=
      (σ.arrs canonical.mem).length := (readState_length _ _ _ _ _ _).trans haLen
  constructor
  · intro i hi
    unfold loadedState
    erw [readState_outside (blockNames canonical.bBase) (loadedFirst σ ms as bs) bs [] i (by simpa only [blockNames,hbLen] using (show i < (σ.arrs canonical.mem).length by omega))
      (by simp only [blockNames,hbPtr]; omega)]
    unfold loadedFirst
    erw [readState_outside (blockNames canonical.aBase) (loadedMonic σ ms as bs) as bs i (by simpa only [blockNames,haLen] using (show i < (σ.arrs canonical.mem).length by omega))
      (by simp only [blockNames,haPtr]; omega)]
    simp only [blockNames,loadedMonic,arrs_setArr,ite_true]
    rw [getD_set_other ((loadedModulus σ ms as bs).arrs canonical.mem) ms.length i 1
      (by rw [hmLen]; omega) (by omega)]
    have hh:=readState_inside (blockNames canonical.modBase) σ ms (as++bs)
      (by simp only [blockNames,hmod,hm]; omega) i (by omega)
    simpa [loadedModulus,blockNames,hmod] using hh
  constructor
  · intro i hi
    unfold loadedState
    erw [readState_outside (blockNames canonical.bBase) (loadedFirst σ ms as bs) bs [] (e+1+i) (by simpa only [blockNames,hbLen] using (show e+1+i < (σ.arrs canonical.mem).length by omega))
      (by simp only [blockNames,hbPtr]; omega)]
    have hh:=readState_inside (blockNames canonical.aBase) (loadedMonic σ ms as bs) as bs
      (by simp only [blockNames,haPtr,ha,haLen]; omega) i (by omega)
    simpa only [loadedFirst,blockNames,haPtr] using hh
  · intro i hi
    have hh:=readState_inside (blockNames canonical.bBase) (loadedFirst σ ms as bs) bs []
      (by simp only [blockNames,hbPtr,hb,hbLen]; omega) i (by omega)
    simpa only [loadedState,blockNames,hbPtr] using hh

def initialState {K : Type} [Field K] (F : FieldPresentation K) (a b : K) (q : Nat) : Env :=
  initEnv (extents F.e) ((fieldInput F a b q).length::fieldInput F a b q)

def readyState {K : Type} [Field K] (F : FieldPresentation K) (a b : K) (q : Nat) : Env :=
  pointerState (headerState (initialState F a b q) (fieldInput F a b q).length F.p F.e q
    (modulus F++coefficients F a++coefficients F b)) F.e

def fieldState {K : Type} [Field K] (F : FieldPresentation K) (a b : K) (q : Nat) : Env :=
  loadedState (readyState F a b q) (modulus F) (coefficients F a) (coefficients F b)

theorem readyState_vars {K : Type} [Field K] (F : FieldPresentation K) (a b : K) (q : Nat) :
    (readyState F a b q).vars canonical.p=F.p ∧
    (readyState F a b q).vars canonical.e=F.e ∧
    (readyState F a b q).vars canonical.exp=q ∧
    (readyState F a b q).vars canonical.modBase=0 ∧
    (readyState F a b q).vars canonical.aBase=F.e+1 ∧
    (readyState F a b q).vars canonical.bBase=2*F.e+1 ∧
    (readyState F a b q).vars canonical.outBase=3*F.e+1 ∧
    (readyState F a b q).vars coordinateNames.workBase=5*F.e+1 := by
  simp [readyState,pointerState,headerState,canonical,coordinateNames]

theorem readyState_arrays {K : Type} [Field K] (F : FieldPresentation K) (a b : K) (q : Nat)
    (arr : String) : (readyState F a b q).arrs arr=List.replicate (extents F.e arr) 0 := rfl

theorem fieldState_vars {K : Type} [Field K] (F : FieldPresentation K) (a b : K) (q : Nat) :
    (fieldState F a b q).vars canonical.p=F.p ∧
    (fieldState F a b q).vars canonical.e=F.e ∧
    (fieldState F a b q).vars canonical.exp=q ∧
    (fieldState F a b q).vars canonical.modBase=0 ∧
    (fieldState F a b q).vars canonical.aBase=F.e+1 ∧
    (fieldState F a b q).vars canonical.bBase=2*F.e+1 ∧
    (fieldState F a b q).vars canonical.outBase=3*F.e+1 ∧
    (fieldState F a b q).vars coordinateNames.workBase=5*F.e+1 := by
  simp [fieldState,loadedState,loadedFirst,loadedMonic,loadedModulus,readState,pointState,
    Names.point,blockNames,readyState,pointerState,headerState,canonical,coordinateNames]

theorem fieldState_lengths {K : Type} [Field K] (F : FieldPresentation K) (a b : K) (q : Nat) :
    ((fieldState F a b q).arrs canonical.mem).length=13*F.e+1 ∧
    ((fieldState F a b q).arrs canonical.scratch).length=16*(F.e+1) := by
  simp [fieldState,loadedState_array_length,readyState_arrays,extents,canonical]

/-- The literal parser and three input loops reach the concrete loaded memory. -/
theorem load_run {K : Type} [Field K] (F : FieldPresentation K) (a b : K) (q B : Nat)
    (hmem : 16*(F.e+1) < B) (hp : F.p < B) :
    Run B (.seq readHeader (.seq initializePointers loadCoefficients))
      (initialState F a b q) (fieldState F a b q) (200*(F.e+1)) := by
  have hh:=readHeader_run (B:=B) (length:=(fieldInput F a b q).length)
    (p:=F.p) (e:=F.e) (q:=q) (initialState F a b q)
    (modulus F++coefficients F a++coefficients F b)
    (by simp [initialState,initEnv,fieldInput,List.append_assoc])
  have hpRun:=initializePointers_run (B:=B) (e:=F.e)
    (headerState (initialState F a b q) (fieldInput F a b q).length F.p F.e q
      (modulus F++coefficients F a++coefficients F b))
    (by simp [headerState,canonical]) (by omega)
  have hv:=readyState_vars F a b q
  have hlRun:=loadCoefficients_run (B:=B) (readyState F a b q)
    (modulus F) (coefficients F a) (coefficients F b) hv.2.1
    (by simp [modulus]) (by simp [coefficients]) (by simp [coefficients])
    hv.2.2.2.1 hv.2.2.2.2.1 hv.2.2.2.2.2.1 rfl
    (by simp [readyState_arrays,extents,canonical]; omega)
    (by simp [readyState_arrays,extents,canonical]; omega) F.degree_pos (by
      intro v h
      simp only [List.mem_append] at h
      rcases h with (h|h)|h
      · exact (modulus_bound F v h).trans hp
      · exact (coefficients_bound F a v h).trans hp
      · exact (coefficients_bound F b v h).trans hp)
  exact (hh.seq (hpRun.seq hlRun)).mono (by omega)

theorem coefficients_get {K : Type} [Field K] (F : FieldPresentation K) (x : K) (i : Fin F.e) :
    (coefficients F x).getD i.val 0=(F.coordinate x i).val := by
  rw [List.getD_eq_getElem _ _ (by simpa [coefficients] using i.isLt)]
  simp [coefficients]

theorem modulus_get {K : Type} [Field K] (F : FieldPresentation K) (i : Fin F.e) :
    (modulus F).getD i.val 0=(F.modulus i).val := by
  rw [List.getD_eq_getElem _ _ (by simpa [modulus] using i.isLt)]
  simp [modulus]

theorem fieldState_cells {K : Type} [Field K] (F : FieldPresentation K) (a b : K) (q : Nat) :
    (∀i:Fin F.e,((fieldState F a b q).arrs canonical.mem).getD i.val 0=(F.modulus i).val) ∧
    (∀i:Fin F.e,((fieldState F a b q).arrs canonical.mem).getD (F.e+1+i.val) 0=(F.coordinate a i).val) ∧
    (∀i:Fin F.e,((fieldState F a b q).arrs canonical.mem).getD (2*F.e+1+i.val) 0=(F.coordinate b i).val) := by
  have hv:=readyState_vars F a b q
  have hh:=loadedState_cells (readyState F a b q) (modulus F) (coefficients F a) (coefficients F b)
    F.e (by simp [modulus]) (by simp [coefficients]) (by simp [coefficients])
    hv.2.2.2.1 hv.2.2.2.2.1 hv.2.2.2.2.2.1
    (by simp [readyState_arrays,extents,canonical]; omega)
  exact ⟨fun i=>(hh.1 i.val i.isLt).trans (modulus_get F i),
    fun i=>(hh.2.1 i.val i.isLt).trans (coefficients_get F a i),
    fun i=>(hh.2.2 i.val i.isLt).trans (coefficients_get F b i)⟩

/-- All arithmetic preconditions follow from loading the actual supplied presentation. -/
theorem fieldState_valid {K : Type} [Field K] (F : FieldPresentation K) (a b : K) (q B : Nat)
    (hmem : 16*(F.e+1) < B) (harith : (F.p+1)^2 < B) (hinverse : (F.p+1)^(F.e+1) < B) :
    ValidMemory F B (fieldState F a b q) := by
  have hv:=fieldState_vars F a b q
  have hl:=fieldState_lengths F a b q
  refine {
    degree:=hv.2.1,prime:=hv.1,arithmetic_word:=harith,inverse_word:=hinverse,
    memory_word:=by rw [hl.1]; omega,scratch_word:=by rw [hl.2]; exact hmem,
    scratch_fit:=by rw [hl.2]; omega,
    modulus_fit:=by rw [hv.2.2.2.1,hl.1]; omega,
    modulus_value:=?_,coefficients:=?_ }
  · intro i
    unfold sourceCoeff
    rw [hv.2.2.2.1,Nat.zero_add]
    exact (fieldState_cells F a b q).1 i
  · have hr:=readyState_vars F a b q
    apply loadedState_canonical (readyState F a b q) (modulus F) (coefficients F a)
      (coefficients F b) F.e F.p
      (by simp [modulus]) (by simp [coefficients]) (by simp [coefficients])
      hr.2.2.2.1 hr.2.2.2.2.1 hr.2.2.2.2.2.1
      (by simp [readyState_arrays,extents,canonical]; omega) F.prime.one_lt
    · intro i hi
      simp only [readyState_arrays]
      simpa using F.prime.pos
    · intro v h
      simp only [List.mem_append] at h
      rcases h with (h|h)|h
      · exact modulus_bound F v h
      · exact coefficients_bound F a v h
      · exact coefficients_bound F b v h

theorem fieldState_decodes {K : Type} [Field K] (F : FieldPresentation K) (a b : K) (q : Nat) :
    decode F (slice F (fieldState F a b q) canonical (F.e+1))=a ∧
    decode F (slice F (fieldState F a b q) canonical (2*F.e+1))=b := by
  have hh:=fieldState_cells F a b q
  constructor
  · have heq : slice F (fieldState F a b q) canonical (F.e+1)=fun i=>(F.coordinate a i).val :=
      funext hh.2.1
    rw [heq,decode_coordinates]
  · have heq : slice F (fieldState F a b q) canonical (2*F.e+1)=fun i=>(F.coordinate b i).val :=
      funext hh.2.2
    rw [heq,decode_coordinates]

theorem fieldState_tapes {K : Type} [Field K] (F : FieldPresentation K) (a b : K) (q : Nat) :
    (fieldState F a b q).inp=[] ∧ (fieldState F a b q).out=[] := by
  simp [fieldState,loadedState,loadedFirst,loadedMonic,loadedModulus,readState,pointState,
    readyState,pointerState,headerState,initialState,initEnv]

end Mathproof.Problem18IMPFieldLoadedMemory20261001
end

-- Module 1288/1686: Mathproof.Meta.Problem18P34Input20261002Memory
section
/-! Concrete canonical workspace images. Their extent is linear in presentation
length for each fixed solver profile; no field-dependent advice is stored. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18P34Input20261002Memory
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPresentation20261001 Problem18ClaudeIMPSlots20261001
open Problem18ConcreteSolverNames20261002 Problem18RecursiveBankRebuild20261002
open Problem18ConcreteFixedDataLoader20261002
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def extent (e S : Nat) : Nat := e+1+S*e

def cell (F : FieldPresentation K) (values : Nat→K) (i : Nat) : Nat :=
  if h:i<F.e then (F.modulus ⟨i,h⟩).val else
  if i=F.e then 1 else
  (F.coordinate (values ((i-(F.e+1))/F.e))
    ⟨(i-(F.e+1))%F.e,Nat.mod_lt _ F.degree_pos⟩).val

def memory (F : FieldPresentation K) (S : Nat) (values : Nat→K) : List Nat :=
  List.ofFn (fun i : Fin (extent F.e S)=>cell F values i.val)

@[simp] theorem memory_length (F : FieldPresentation K) (S : Nat) (values : Nat→K) :
    (memory F S values).length=extent F.e S := by simp [memory]

theorem cell_bound (F : FieldPresentation K) (values : Nat→K) (i : Nat) : cell F values i<F.p := by
  unfold cell
  split_ifs
  · exact Fin.isLt _
  · exact F.prime.one_lt
  · exact Fin.isLt _

theorem memory_get (F : FieldPresentation K) (S : Nat) (values : Nat→K) (i : Nat)
    (hi : i<extent F.e S) : (memory F S values).getD i 0=cell F values i := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp [memory]

theorem memory_bound (F : FieldPresentation K) (S : Nat) (values : Nat→K) :
    ∀ v∈memory F S values,v<F.p := by
  intro v hv
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
  exact cell_bound F values _

theorem memory_modulus (F : FieldPresentation K) (S : Nat) (values : Nat→K) (i : Fin F.e) :
    (memory F S values).getD i.val 0=(F.modulus i).val := by
  rw [memory_get F S values i.val (by unfold extent; omega)]
  simp [cell,i.isLt]

theorem memory_slot (F : FieldPresentation K) (S : Nat) (values : Nat→K)
    (s : Nat) (hs : s<S) (i : Fin F.e) :
    (memory F S values).getD (F.e+1+s*F.e+i.val) 0=(F.coordinate (values s) i).val := by
  have he := F.degree_pos
  have ht : s*F.e+i.val<S*F.e := by
    have := Nat.mul_le_mul_right F.e (show s+1≤S by omega)
    have := i.isLt
    nlinarith
  rw [memory_get F S values _ (by unfold extent; omega)]
  have hi := i.isLt
  have hd : (s*F.e+i.val)/F.e=s := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ he, Nat.div_eq_of_lt hi]; omega
  have hm : (s*F.e+i.val)%F.e=i.val := by simp [Nat.add_mod, Nat.mod_eq_of_lt hi]
  simp only [cell,show ¬F.e+1+s*F.e+i.val<F.e by omega,↓reduceDIte,
    show F.e+1+s*F.e+i.val≠F.e by omega,↓reduceIte]
  simp only [show F.e+1+s*F.e+i.val-(F.e+1)=s*F.e+i.val by omega,hd]
  exact congrArg (fun j : Fin F.e => (F.coordinate (values s) j).val) (Fin.ext hm)

end
end Mathproof.Problem18P34Input20261002Memory
end

-- Module 1289/1686: Mathproof.Meta.Problem18P34Input20261002Loader
section
/-! A literal length-prefixed native-workspace loader. Source words contain a
presentation and canonical coefficient memory; the machine performs every read. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Mathproof.Problem18P34Input20261002Loader
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPresentation20261001 Problem18ClaudeIMPSlots20261001
open Problem18ConcreteSolverNames20261002 Problem18RecursiveBankRebuild20261002
open Problem18ConcreteFixedDataLoader20261002 Problem18IMPFieldIO20261001
open Problem18IMPFieldProgram20261001 Problem18IMPFieldAddition20261001
open Problem18P34Input20261002Memory
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def idx : String := "P34.input.index"
def value : String := "P34.input.value"
def io (n : Nat) : Names := ⟨canonical.mem,canonical.modBase,idx,(config n 0).count,value⟩

def setup (n N R S : Nat) : Com :=
  .seq (.assign canonical.modBase (.lit 0)) <|
  .seq (.assign names.q.WS (.bin .add (.var canonical.e) (.lit 1))) <|
  .seq (.assign names.q.N (.lit N)) <|
  .seq (.assign cn.R (.lit R)) <|
  .seq (.assign (config n 0).count (.bin .add (.bin .mul (.lit (S+1)) (.var canonical.e)) (.lit 1))) <|
    .assign names.qr (.var canonical.exp)

def program (n N R S : Nat) : Com :=
  .seq readHeader (.seq (setup n N R S) (readBlock (io n)))

def extents (n e S : Nat) (a : String) : Nat :=
  if a=canonical.scratch then 16*(e+1) else
  if a=(config n 0).layoutBank ∨ a=(rawConfig n 0).layoutBank then 7 else extent e S

def words (F : FieldPresentation K) (S : Nat) (values : Nat→K) : List Nat :=
  [F.p,F.e,Fintype.card K]++memory F S values

def initial (F : FieldPresentation K) (n S : Nat) (values : Nat→K) : Env :=
  initEnv (extents n F.e S) ((words F S values).length::words F S values)

def headers (F : FieldPresentation K) (n S : Nat) (values : Nat→K) : Env :=
  headerState (initial F n S values) (words F S values).length F.p F.e (Fintype.card K)
    (memory F S values)

def prepared (F : FieldPresentation K) (n N R S : Nat) (values : Nat→K) : Env :=
  ((((((headers F n S values).setVar canonical.modBase 0).setVar names.q.WS (F.e+1)).setVar
    names.q.N N).setVar cn.R R).setVar (config n 0).count (extent F.e S)).setVar names.qr (Fintype.card K)

def loaded (F : FieldPresentation K) (n N R S : Nat) (values : Nat→K) : Env :=
  readState (io n) (prepared F n N R S values) (memory F S values) [] (extent F.e S)

theorem setup_run (F : FieldPresentation K) (n N R S B : Nat) (values : Nat→K)
    (hM : extent F.e S<B) (hN : N<B) (hR : R<B) (hS : S+1<B)
    (hQ : Fintype.card K<B) :
    Run B (setup n N R S) (headers F n S values) (prepared F n N R S values) 22 := by
  have he : F.e<B := by unfold extent at hM; omega
  have he1 : F.e+1<B := by unfold extent at hM; omega
  have hmul : (S+1)*F.e<B := by unfold extent at hM; nlinarith
  have hext : (S+1)*F.e+1=extent F.e S := by unfold extent; ring
  have hz := Run.assign (x:=canonical.modBase) (σ:=headers F n S values)
    (evalB_lit (B:=B) (by omega : 0<B))
  have hws := Run.assign (x:=names.q.WS) (σ:=(headers F n S values).setVar canonical.modBase 0)
    (show (Expr.bin .add (.var canonical.e) (.lit 1)).evalB B _=some (F.e+1) by
      simpa [headers,headerState,canonical] using
        evalB_bin (op:=.add) (σ:=(headers F n S values).setVar canonical.modBase 0)
          (evalB_var (x:=canonical.e) (by simpa [headers,headerState,canonical] using he))
          (evalB_lit (by omega : 1<B)) (by simpa [headers,headerState,canonical] using he1))
  have hn := Run.assign (x:=names.q.N) (σ:=((headers F n S values).setVar canonical.modBase 0).setVar names.q.WS (F.e+1)) (evalB_lit (B:=B) hN)
  have hr := Run.assign (x:=cn.R) (σ:=(((headers F n S values).setVar canonical.modBase 0).setVar names.q.WS (F.e+1)).setVar names.q.N N) (evalB_lit (B:=B) hR)
  have hc := Run.assign (x:=(config n 0).count) (σ:=((((headers F n S values).setVar canonical.modBase 0).setVar names.q.WS (F.e+1)).setVar names.q.N N).setVar cn.R R)
    (show (Expr.bin .add (.bin .mul (.lit (S+1)) (.var canonical.e)) (.lit 1)).evalB B _=some (extent F.e S) by
      simp [Expr.evalB,fit,Bop.apply,headers,headerState,canonical,names,cn,he,hS,hmul,hext,hM,show 1<B by omega])
  have hq := Run.assign (x:=names.qr) (σ:=(((((headers F n S values).setVar canonical.modBase 0).setVar names.q.WS (F.e+1)).setVar names.q.N N).setVar cn.R R).setVar (config n 0).count (extent F.e S))
    (show (Expr.var canonical.exp).evalB B _=some (Fintype.card K) by
      simp [Expr.evalB,fit,headers,headerState,canonical,names,cn,config,Problem18ConcreteFixedNames20261002.config,hQ])
  apply (hz.seq (hws.seq (hn.seq (hr.seq (hc.seq hq))))).mono
  simp [Expr.size]

theorem run (F : FieldPresentation K) (n N R S B : Nat) (values : Nat→K)
    (hM : extent F.e S<B) (hN : N<B) (hR : R<B) (hS : S+1<B)
    (hQ : Fintype.card K<B) (hp : F.p<B) :
    Run B (program n N R S) (initial F n S values) (loaded F n N R S values)
      (26+20*(extent F.e S+1)) := by
  have hh:=readHeader_run (B:=B) (initial F n S values) (memory F S values)
    (length:=(words F S values).length) (p:=F.p) (e:=F.e) (q:=Fintype.card K)
    (by simp [initial,initEnv,words])
  have hs:=setup_run F n N R S B values hM hN hR hS hQ
  have hio : (io n).Valid := by dsimp only [io,Names.Valid,config,Problem18ConcreteFixedNames20261002.config]; decide
  have hl:=readBlock_run (io n) hio (B:=B) (prepared F n N R S values)
    (memory F S values) []
    (by simp [prepared,headers,headerState]) (by simpa using hM)
    (by simp [prepared,io,config,Problem18ConcreteFixedNames20261002.config,names])
    (by simp [prepared,headers,headerState,initial,initEnv,io,extents,config,rawConfig,Problem18ConcreteFixedNames20261002.config,canonical,names,cn])
    (by simpa [prepared,headers,headerState,initial,initEnv,io,extents,config,rawConfig,Problem18ConcreteFixedNames20261002.config,canonical,names,cn] using hM)
    (fun v hv=>(memory_bound F S values v hv).trans hp)
  simp only [memory_length] at hl
  apply (hh.seq (hs.seq hl)).mono
  omega
end
end Mathproof.Problem18P34Input20261002Loader
end

-- Module 1290/1686: Mathproof.Meta.Problem18P34Input20261002State
section
/-! The executed loader establishes the physical field/workspace invariant. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
namespace Mathproof.Problem18P34Input20261002State
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPresentation20261001 Problem18ClaudeIMPSlots20261001
open Problem18ConcreteSolverNames20261002 Problem18RecursiveBankRebuild20261002
open Problem18ConcreteFixedDataLoader20261002 Problem18IMPFieldIO20261001
open Problem18IMPFieldProgram20261001 Problem18IMPFieldAddition20261001
open Problem18P34Input20261002Memory Problem18P34Input20261002Loader
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem length (F : FieldPresentation K) (n N R S : Nat) (values : Nat→K) (a : String) :
    ((loaded F n N R S values).arrs a).length=Problem18P34Input20261002Loader.extents n F.e S a := by
  simp only [loaded,readState,arrs_setVar,Problem18IMPFieldMultiplication20261001.pointState_array_length]
  simp [prepared,headers,headerState,initial,initEnv]

theorem loaded_cell (F : FieldPresentation K) (n N R S : Nat) (values : Nat→K)
    (j : Nat) (hj : j<extent F.e S) :
    ((loaded F n N R S values).arrs canonical.mem).getD j 0=(memory F S values).getD j 0 := by
  have hm : (io n).array=canonical.mem := rfl
  have hb : (prepared F n N R S values).vars (io n).base=0 := by
    simp [prepared,headers,headerState,io,config,Problem18ConcreteFixedNames20261002.config,names,cn,canonical]
  have hl : ((prepared F n N R S values).arrs canonical.mem).length=extent F.e S := by
    simp [prepared,headers,headerState,initial,initEnv,Problem18P34Input20261002Loader.extents,config,rawConfig,Problem18ConcreteFixedNames20261002.config,canonical]
  simpa only [loaded,readState,arrs_setVar,pointState,Names.point,hm,hb,Nat.zero_add,↓reduceIte] using
    writeValues_inside ((prepared F n N R S values).arrs canonical.mem) 0 (extent F.e S) j
      (fun k=>(memory F S values).getD k 0) (by omega) hj

theorem decoded (F : FieldPresentation K) (n N R S : Nat) (values : Nat→K)
    (s : Nat) (hs : s<S) : val F canonical names.q.WS (loaded F n N R S values) s=values s := by
  have hws : (loaded F n N R S values).vars names.q.WS=F.e+1 := by
    simp [loaded,readState,pointState,Names.point,prepared,io,idx,value,names,cn,config,Problem18ConcreteFixedNames20261002.config]
  unfold val slice
  rw [hws]
  have hh : (fun i : Fin F.e => ((loaded F n N R S values).arrs canonical.mem).getD
      (F.e+1+s*F.e+i.val) 0)=fun i=>(F.coordinate (values s) i).val := by
    funext i
    have hi : F.e+1+s*F.e+i.val<extent F.e S := by
      have := Nat.mul_le_mul_right F.e (show s+1≤S by omega)
      have := i.isLt
      unfold extent; nlinarith
    rw [loaded_cell F n N R S values _ hi,memory_slot F S values s hs i]
  rw [hh,decode_coordinates]

theorem slots (F : FieldPresentation K) (n N R S B : Nat) (values : Nat→K)
    (hM : extent F.e S<B) (hScratch : 16*(F.e+1)<B) (hS : S<B)
    (hQ : Fintype.card K<B) (hArithmetic : (F.p+1)^2<B)
    (hInverse : (F.p+1)^(F.e+1)<B) :
    Slots F canonical names.q.WS S B (loaded F n N R S values) := by
  have hmem : ((loaded F n N R S values).arrs canonical.mem).length=extent F.e S := by
    rw [length]; simp [Problem18P34Input20261002Loader.extents,config,rawConfig,Problem18ConcreteFixedNames20261002.config,canonical]
  have hscr : ((loaded F n N R S values).arrs canonical.scratch).length=16*(F.e+1) := by
    rw [length]; simp [Problem18P34Input20261002Loader.extents]
  have hvars (x : String) (hxi : x≠idx) (hxv : x≠value) :
      (loaded F n N R S values).vars x=(prepared F n N R S values).vars x := by
    exact readState_vars (io n) _ _ _ _ x hxi hxv
  have he : (loaded F n N R S values).vars canonical.e=F.e := by
    rw [hvars _ (by decide) (by decide)]
    simp [prepared,headers,headerState,names,cn,config,Problem18ConcreteFixedNames20261002.config,canonical]
  have hp : (loaded F n N R S values).vars canonical.p=F.p := by
    rw [hvars _ (by decide) (by decide)]
    simp [prepared,headers,headerState,names,cn,config,Problem18ConcreteFixedNames20261002.config,canonical]
  have hmod : (loaded F n N R S values).vars canonical.modBase=0 := by
    rw [hvars _ (by decide) (by decide)]
    simp [prepared,names,cn,config,Problem18ConcreteFixedNames20261002.config,canonical]
  have hexp : (loaded F n N R S values).vars canonical.exp=Fintype.card K := by
    rw [hvars _ (by decide) (by decide)]
    simp [prepared,headers,headerState,names,cn,config,Problem18ConcreteFixedNames20261002.config,canonical]
  have hws : (loaded F n N R S values).vars names.q.WS=F.e+1 := by
    rw [hvars _ (by decide) (by decide)]
    simp [prepared,names,cn,config,Problem18ConcreteFixedNames20261002.config]
  refine ⟨⟨canonical_valid,he,hp,hArithmetic,hInverse,by rwa [hmem],by rwa [hscr],
    by rw [hscr],by rw [hmod,hmem]; unfold extent; omega,?_,by rwa [hexp],?_⟩,
    by decide,by rw [hws,hmem]; rfl,Or.inl (by rw [hmod,hws]; omega),?_,hS⟩
  · intro i
    rw [hmod,Nat.zero_add,loaded_cell F n N R S values _ (by unfold extent; omega),memory_modulus]
  · decide
  · intro s hs i
    unfold slice
    rw [hws]
    have hfit : F.e+1+s*F.e+i.val<extent F.e S := by
      have := Nat.mul_le_mul_right F.e (show s+1≤S by omega)
      have := i.isLt
      unfold extent; nlinarith
    rw [loaded_cell F n N R S values _ hfit,memory_slot F S values s hs i]
    exact Fin.isLt _
end
end Mathproof.Problem18P34Input20261002State
end

-- Module 1291/1686: Mathproof.Meta.Problem18P34Input20261002Dense
section
/-! Exact dense-row materialization and the executed native solver initializer.
This internal representation is not the original tensor query encoding. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
namespace Mathproof.Problem18P34Input20261002Dense
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPresentation20261001 Problem18ClaudeIMPSlots20261001
open Problem18ConcreteSolverNames20261002 Problem18RecursiveBankRebuild20261002
open Problem18ConcreteFixedDataLoader20261002 Problem18IMPFieldIO20261001
open Problem18IMPFieldProgram20261001 Problem18IMPFieldAddition20261001
open Problem18P34Input20261002Memory Problem18P34Input20261002Loader
open Problem18MacaulayAlgorithm20260930 Problem18ComponentParameters20261001
open Problem18ClaudeIMPLoad20261001 Problem18ClaudeIMPPivot20261001
open Problem18ConcreteDescendantBudget20261002 Problem18RecursiveWorkspace20261002
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem box_pos (n d : Nat) : 0<boxSize n d := by
  simp [boxSize,Problem18DenseMonomialEnumeration20260930.boundedExponents_length]

def values (n d : Nat) (rows : List (DenseInput n d K)) (s : Nat) : K :=
  if inStart (boxSize n d) 0 ≤ s then
    Problem18ArrayElimination20260929.read
      (rows.getD ((s-inStart (boxSize n d) 0)/boxSize n d) (Vector.replicate _ 0))
      ⟨(s-inStart (boxSize n d) 0)%boxSize n d,Nat.mod_lt _ (box_pos n d)⟩
  else 0

theorem values_zero (n d : Nat) (rows : List (DenseInput n d K)) : values n d rows 0=0 := by
  simp [values,inStart,rowStart]

theorem values_row (n d : Nat) (rows : List (DenseInput n d K)) (t : Nat)
    (ht : t< rows.length) (j : Fin (boxSize n d)) :
    values n d rows (inStart (boxSize n d) t+j.val)=Problem18ArrayElimination20260929.read rows[t] j := by
  have hn:=box_pos n d
  have hb : inStart (boxSize n d) 0 ≤ inStart (boxSize n d) t+j.val := by unfold inStart; omega
  have he : inStart (boxSize n d) t+j.val-inStart (boxSize n d) 0=t*boxSize n d+j.val := by unfold inStart; omega
  have hd : (t*boxSize n d+j.val)/boxSize n d=t := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ hn,Nat.div_eq_of_lt j.isLt]; omega
  have hm : (t*boxSize n d+j.val)%boxSize n d=j.val := by simp [Nat.add_mod,Nat.mod_eq_of_lt j.isLt]
  simp only [values,if_pos hb,he,hd,List.getD_eq_getElem _ _ ht]
  exact congrArg (Problem18ArrayElimination20260929.read rows[t]) (Fin.ext hm)

/-- The initialized native row memory is fully determined by the supplied dense
coefficients and format. Every bank is then generated by the executed program. -/
theorem rawInput (F : FieldPresentation K) (n l d S B : Nat) (rows : List (DenseInput n d K))
    (hM : extent F.e S<B) (hScratch : 16*(F.e+1)<B)
    (hS : S+1<B) (hQ : Fintype.card K<B)
    (hArithmetic : (F.p+1)^2<B) (hInverse : (F.p+1)^(F.e+1)<B)
    (hReserve : envelope slotNeed n l d ≤ S) (hWords : envelope wordNeed n l d < B)
    (hFit : inStart (boxSize n d) rows.length≤S) (hR : rows.length<B)
    (hN : boxSize n d<B) (hSeven : 7<B) :
    Problem18P34Input20261002Banks.RawInput F n l d S B (extent F.e S) rows
      (loaded F n (boxSize n d) rows.length S (values n d rows)) := by
  let σ:=loaded F n (boxSize n d) rows.length S (values n d rows)
  have hslots := Problem18P34Input20261002State.slots F n (boxSize n d) rows.length S B
    (values n d rows) hM hScratch (by omega) hQ hArithmetic hInverse
  have hlen (a : String) : (σ.arrs a).length=Problem18P34Input20261002Loader.extents n F.e S a :=
    Problem18P34Input20261002State.length F n _ _ S _ a
  have hv (s : Nat) (hs : s<S) : val F canonical names.q.WS σ s=values n d rows s :=
    Problem18P34Input20261002State.decoded F n _ _ S _ s hs
  have hmem : (σ.arrs canonical.mem).length=extent F.e S := by
    rw [hlen]; simp [Problem18P34Input20261002Loader.extents,config,rawConfig,Problem18ConcreteFixedNames20261002.config,canonical]
  have hp : F.p<B := by nlinarith
  have hw : Problem18RecursiveMemoryWords20261002.Words B canonical.mem σ := by
    intro v hv'
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hv'
    have hcell:=Problem18P34Input20261002State.loaded_cell F n (boxSize n d) rows.length S
      (values n d rows) j (by rwa [hmem] at hj)
    rw [List.getD_eq_getElem _ _ hj] at hcell
    rw [hcell, memory_get F S _ j (by rwa [hmem] at hj)]
    exact (cell_bound F _ j).trans hp
  refine ⟨⟨hslots,?_,?_,?_,hmem,?_,hw⟩,hFit,hR,hN,hReserve,hWords,?_,?_,?_,?_,?_,hSeven,hQ,?_⟩
  · refine ⟨?_,?_,?_⟩
    · simp [σ,loaded,readState,pointState,Names.point,prepared,io,idx,value,names,cn,config,Problem18ConcreteFixedNames20261002.config]
    · simp [σ,loaded,readState,pointState,Names.point,prepared,io,idx,value,names,cn,config,Problem18ConcreteFixedNames20261002.config]
    · intro t ht j
      rw [hv _ (by have := j.isLt; unfold inStart at *; nlinarith),values_row n d rows t ht j]
  · rw [hv 0 (by unfold inStart rowStart at hFit; omega),values_zero]
  · simp [σ,loaded,readState,pointState,Names.point,prepared,io,idx,value,names,cn,config,Problem18ConcreteFixedNames20261002.config]
  · simp [σ,loaded,readState,pointState,Names.point,prepared,io,idx,value,names,cn,config,Problem18ConcreteFixedNames20261002.config]
  · rw [hlen]; simp [Problem18P34Input20261002Loader.extents,config,rawConfig,Problem18ConcreteFixedNames20261002.config,canonical]
  · rw [hlen]; simp [Problem18P34Input20261002Loader.extents,config,rawConfig,Problem18ConcreteFixedNames20261002.config,canonical]
  · rw [hlen]; simp [Problem18P34Input20261002Loader.extents,config,rawConfig,Problem18ConcreteFixedNames20261002.config,canonical]
  · rw [hlen]; simp [Problem18P34Input20261002Loader.extents,config,rawConfig,Problem18ConcreteFixedNames20261002.config,canonical]
  · rw [hlen]; simp [Problem18P34Input20261002Loader.extents,config,rawConfig,Problem18ConcreteFixedNames20261002.config,canonical,Problem18RecursiveRebase20261002.stageBank]
  · have hdrop : (memory F S (values n d rows)).drop (extent F.e S)=[] := List.drop_eq_nil_iff.mpr (by rw [memory_length])
    simp [Env.InpBounded,σ,loaded,readState,hdrop]
end
end Mathproof.Problem18P34Input20261002Dense
end

-- Module 1292/1686: Mathproof.Meta.Problem18P34Input20261002Initialize
section
/-! Executed dense-system initialization, with format-only syntax and cost.
Its input is the explicit internal dense representation, not queryWords. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Mathproof.Problem18P34Input20261002Initialize
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18MacaulayAlgorithm20260930 Problem18ComponentParameters20261001
open Problem18RecursiveWorkspaceCost20261002 Problem18ConcreteDescendantBudget20261002
open Problem18RecursiveWorkspace20261002 Problem18ClaudeIMPLoad20261001
open Problem18P34Input20261002Memory Problem18P34Input20261002Dense
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def program (F : FieldPresentation K) (n d R S : Nat) : Com :=
  .seq (Problem18P34Input20261002Loader.program n (boxSize n d) R S)
    (Problem18P34Input20261002Banks.program F n d R 0)

def coefficient (n d : Nat) : Nat := 105+rebuildCoefficient n d (boxSize n d) (boxSize n d)

theorem rebuildCoefficient_mono (n d R R' c c' : Nat) (hR : R≤R') (hc : c≤ c') :
    rebuildCoefficient n d R c≤ rebuildCoefficient n d R' c' := by
  unfold rebuildCoefficient loaderCoefficient
  gcongr

/-- A concrete loader creates all raw/coefficient banks and recursive capacity
from a zeroed compiler environment. No preloaded matrix or saved bank is assumed. -/
theorem run (F : FieldPresentation K) (n l d S B : Nat) (rows : List (DenseInput n d K))
    (hrows : rows.length≤boxSize n d)
    (hM : extent F.e S<B) (hScratch : 16*(F.e+1)<B) (hS : S+1<B)
    (hQ : Fintype.card K<B) (hArithmetic : (F.p+1)^2<B)
    (hInverse : (F.p+1)^(F.e+1)<B)
    (hReserve : envelope slotNeed n l d≤S) (hWords : envelope wordNeed n l d<B)
    (hN : boxSize n d<B) (hSeven : 7<B) :
    ∃ τ, Run B (program F n d rows.length S)
        (Problem18P34Input20261002Loader.initial F n S (values n d rows)) τ
        (coefficient n d*scale F (extent F.e S)) ∧
      Loaded F n l d S B (extent F.e S) rows τ ∧
      τ.inp=[] ∧ τ.out=[] := by
  have hFit : inStart (boxSize n d) rows.length≤S := by
    have hn : inStart (boxSize n d) (boxSize n d)+5+boxSize n d*boxSize n d≤S :=
      (Nat.le_max_right _ _).trans ((local_le_envelope slotNeed n l d).trans hReserve)
    unfold inStart at *
    have := Nat.mul_le_mul_right (boxSize n d) hrows
    omega
  have hraw := rawInput F n l d S B rows hM hScratch hS hQ hArithmetic hInverse
    hReserve hWords hFit (hrows.trans_lt hN) hN hSeven
  have hl := Problem18P34Input20261002Loader.run F n (boxSize n d) rows.length S B
    (values n d rows) hM hN (hrows.trans_lt hN) hS hQ (by nlinarith)
  obtain ⟨τ,c,hc,hr,hload,ha,hi,ho⟩ := Problem18P34Input20261002Banks.run F n l d S B
    (extent F.e S) rows _ hraw
  have hr' : Run B (Problem18P34Input20261002Banks.program F n d rows.length 0)
      (Problem18P34Input20261002Loader.loaded F n (boxSize n d) rows.length S (values n d rows)) τ
      (12*extent F.e S+27+Problem18RecursiveBankRebuild20261002.cost F n d rows.length (extent F.e S) c) := hr
  refine ⟨τ,(hl.seq hr').mono ?_,hload,?_,?_⟩
  · have hb:=rebuild_bound F n d rows.length (extent F.e S) c
    have hc' := Nat.mul_le_mul_right (scale F (extent F.e S))
      (rebuildCoefficient_mono n d rows.length (boxSize n d) c (boxSize n d) hrows hc)
    obtain ⟨h1,hmem,he,hw⟩:=scale_bounds F (extent F.e S)
    unfold coefficient
    nlinarith
  · rw [hi]
    simp only [Problem18P34Input20261002Loader.loaded,Problem18IMPFieldIO20261001.readState]
    have hd : (memory F S (values n d rows)).drop (extent F.e S)=[] := List.drop_eq_nil_iff.mpr (by rw [memory_length])
    simp [hd]
  · rw [ho]
    rfl

variable {L : Type} [Field L] [Fintype L] [DecidableEq L]
theorem code_uniform (F : FieldPresentation K) (G : FieldPresentation L) (n d R S : Nat) :
    program F n d R S=program G n d R S := by
  simp only [program,Problem18P34Input20261002Banks.program,Problem18RecursiveCodeUniform20261002.banks F G]
end
end Mathproof.Problem18P34Input20261002Initialize
end

-- Module 1293/1686: Mathproof.Meta.Problem18P34Control20261002All
section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
namespace Mathproof.Problem18P34Control20261002All
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18MacaulayAlgorithm20260930 Problem18ComponentParameters20261001
open Problem18ConcreteSolverNames20261002 Problem18ConcreteFixedDataLoader20261002
open Problem18RecursiveWorkspaceCost20261002 Problem18P34Input20261002Banks
open Problem18P34Control20261002Certificate Problem18P34Control20261002Small
open Problem18ClaudeIMPLoad20261001 Problem18PolynomialCompression20261001 Problem18ArrayElimination20260929
open Problem18CFirstChildAssembly20261002
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def large (F : FieldPresentation K) (n d R : Nat) : Com :=
  .seq (Problem18P34Input20261002Banks.program F n d R 0)
    (Problem18P34Control20261002Run.program F n 0 sn.ans (n+1) d)

def largeCoefficient (n d : Nat) : Nat :=
  39+rebuildCoefficient n d (boxSize n d) (boxSize n d)+
    Problem18P34Control20261002Run.coefficient n (n+1) d

def choices (F : FieldPresentation K) (n d : Nat) : List Com :=
  (List.range (boxSize n d+1)).map (large F n d)

def program (F : FieldPresentation K) (n d : Nat) : Com :=
  .ite (.lt (.lit (threshold n d)) (.var names.qr))
    (dispatch (choices F n d) 0 (.var cn.R))
    (Problem18P34Control20261002Small.program F n d)

def coefficient (n d : Nat) : Nat :=
  4+4*(boxSize n d+1)+largeCoefficient n d+
    Problem18P34Control20261002SmallCost.coefficient n d (boxSize n d) ((threshold n d)^n)

theorem large_run (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] [Algebra.IsAlgebraic K L]
    (F : FieldPresentation K) (n d S B M : Nat) (rows : List (DenseInput n d K)) (σ : Env)
    (h : RawInput F n (n+1) d S B M rows σ) (hrows : rows.length ≤ boxSize n d)
    (hv : ∀v∈rows,∃p:MvPolynomial (Fin n) K,ValidDenseInput d v p)
    (hq : threshold n d < Fintype.card K) :
    ∃τ,Run B (large F n d rows.length) σ τ (largeCoefficient n d*scale F M) ∧
      (τ.vars sn.ans=1 ↔ ∃x:Fin n → K,∀v∈rows,denseEval x (read v)=0) ∧
      τ.vars sn.ans ≤ 1 ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨ξ,c,hc,hr1,hξ,ha,hi1,ho1⟩:=Problem18P34Input20261002Banks.run F n (n+1) d S B M rows σ h
  obtain ⟨τ,hr2,hans,hbit,hlen,hi2,ho2⟩:=Problem18P34Control20261002Certificate.run_correct L F n d S B M sn.ans rows ξ hξ hv hq
  have hb:=rebuild_bound F n d rows.length M c
  have hb':=Nat.mul_le_mul_right (scale F M)
    (Problem18P34Input20261002Initialize.rebuildCoefficient_mono n d rows.length (boxSize n d) c (boxSize n d) hrows hc)
  obtain ⟨h1,hM,he,hw⟩:=scale_bounds F M
  have hr1':Run B (Problem18P34Input20261002Banks.program F n d rows.length 0) σ ξ
      (12*M+27+Problem18RecursiveBankRebuild20261002.cost F n d rows.length M c):=hr1
  refine ⟨τ,(hr1'.seq hr2).mono ?_,hans,hbit,hi2.trans hi1,ho2.trans ho1⟩
  unfold largeCoefficient
  nlinarith

/-- Both field-size branches of the actual native decision algorithm. All raw
input rows, allocations and field data are concrete; finite row-count dispatch
keeps the code independent of both input coefficients and runtime row count. -/
theorem run (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] [Algebra.IsAlgebraic K L]
    (F : FieldPresentation K) (n d S B M : Nat) (rows : List (DenseInput n d K)) (σ : Env)
    (h : RawInput F n (n+1) d S B M rows σ) (hrows : rows.length ≤ boxSize n d)
    (hv : ∀v∈rows,∃p:MvPolynomial (Fin n) K,ValidDenseInput d v p)
    (hspace : n+8 ≤ inStart (boxSize n d) 0) (hd : d < B) (hn : n < B)
    (hth : threshold n d < B) (hbox : boxSize n d+1 < B)
    (hpow : (threshold n d)^n < B) :
    ∃τ,Run B (program F n d) σ τ (coefficient n d*scale F M) ∧
      (τ.vars sn.ans=1 ↔ ∃x:Fin n → K,∀v∈rows,denseEval x (read v)=0) ∧
      τ.vars sn.ans ≤ 1 ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  have he:(Cond.lt (.lit (threshold n d)) (.var names.qr)).evalB B σ=
      some (decide (threshold n d < Fintype.card K)) := by
    rw [evalB_condLt (evalB_lit hth) (evalB_var (h.raw.cardinal ▸ h.cardinal)),h.raw.cardinal]
  have h1:1 ≤ scale F M := (scale_bounds F M).1
  by_cases hq:threshold n d < Fintype.card K
  · obtain ⟨τ,hr,hans,hbit,hi,ho⟩:=large_run L F n d S B M rows σ h hrows hv hq
    have hget:(choices F n d)[rows.length]?=some (large F n d rows.length) := by
      simp [choices,List.getElem?_range,show rows.length<boxSize n d+1 by omega]
    have hrow:(Expr.var cn.R).evalB B σ=some (0+rows.length) := by
      simpa only [h.raw.loaded.2.1,Nat.zero_add] using evalB_var (B:=B) (σ:=σ) (x:=cn.R)
        (h.raw.loaded.2.1 ▸ h.rowBound)
    have hdisp:=Problem18ConcreteStaticDispatch20261002.run B (choices F n d) 0 rows.length
      (.var cn.R) _ σ τ _ hrow (by simpa [choices] using hbox) hget hr
    refine ⟨τ,(Run.ite_true (d:=Problem18P34Control20261002Small.program F n d)
      (by simpa [hq] using he) hdisp).mono ?_,hans,hbit,hi,ho⟩
    simp only [Cond.size,Expr.size,choices,List.length_map,List.length_range]
    unfold coefficient
    nlinarith
  · have hq':Fintype.card K ≤ threshold n d:=by omega
    have hpow':(Fintype.card K)^n < B := (Nat.pow_le_pow_left hq' n).trans_lt hpow
    obtain ⟨τ,hr,hans,hbit,hi,ho⟩:=Problem18P34Control20261002Small.run_correct F n (n+1) d S B M rows σ h hspace hd hn hpow'
    have hb:=Problem18P34Control20261002SmallCost.cost_bound F n d rows.length M ((threshold n d)^n) (Nat.pow_le_pow_left hq' n)
    have hm:Problem18P34Control20261002SmallCost.coefficient n d rows.length ((threshold n d)^n) ≤
        Problem18P34Control20261002SmallCost.coefficient n d (boxSize n d) ((threshold n d)^n) := by
      unfold Problem18P34Control20261002SmallCost.coefficient; gcongr
    have hcost:=hb.trans (Nat.mul_le_mul_right (scale F M) hm)
    refine ⟨τ,(Run.ite_false (c:=dispatch (choices F n d) 0 (.var cn.R))
      (by simpa [hq] using he) hr).mono ?_,hans,hbit,hi,ho⟩
    simp only [Cond.size,Expr.size]
    unfold coefficient
    nlinarith
end
end Mathproof.Problem18P34Control20261002All
end

-- Module 1294/1686: Mathproof.Meta.Problem18P34Control20261002Output
section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Mathproof.Problem18P34Control20261002Output
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18MacaulayAlgorithm20260930
open Problem18ComponentParameters20261001 Problem18RecursiveWorkspaceCost20261002
open Problem18P34Input20261002Banks Problem18P34Control20261002Certificate
open Problem18P34Control20261002Small Problem18ClaudeIMPLoad20261001
open Problem18PolynomialCompression20261001 Problem18ArrayElimination20260929
noncomputable section
attribute [local instance] Classical.propDecidable
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def program (F : FieldPresentation K) (n d : Nat) : Com :=
  .seq (Problem18P34Control20261002All.program F n d) (.write (.var sn.ans))

def coefficient (n d : Nat) : Nat := Problem18P34Control20261002All.coefficient n d+2

def feasible (n d : Nat) (rows : List (DenseInput n d K)) : Prop :=
  ∃x:Fin n → K,∀v∈rows,denseEval x (read v)=0

theorem run (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] [Algebra.IsAlgebraic K L]
    (F : FieldPresentation K) (n d S B M : Nat) (rows : List (DenseInput n d K)) (σ : Env)
    (h : RawInput F n (n+1) d S B M rows σ) (hrows : rows.length ≤ boxSize n d)
    (hv : ∀v∈rows,∃p:MvPolynomial (Fin n) K,ValidDenseInput d v p)
    (hspace : n+8 ≤ inStart (boxSize n d) 0) (hd : d < B) (hn : n < B)
    (hth : threshold n d < B) (hbox : boxSize n d+1 < B)
    (hpow : (threshold n d)^n < B) (hout : σ.out=[]) :
    ∃τ,Run B (program F n d) σ τ (coefficient n d*scale F M) ∧
      τ.out=Problem18RAMAnswerCodec20261001.answerWords (some (decide (feasible n d rows))) := by
  classical
  obtain ⟨ξ,hr,hans,hbit,hi,ho⟩:=Problem18P34Control20261002All.run L F n d S B M rows σ h hrows hv hspace hd hn hth hbox hpow
  have hb:ξ.vars sn.ans<B:=by have hh:=h.seven; omega
  have hw:=Run.write (σ:=ξ) (evalB_var hb)
  refine ⟨_,(hr.seq hw).mono ?_,?_⟩
  · have h1:1 ≤ scale F M := (scale_bounds F M).1
    simp only [Expr.size]
    unfold coefficient
    nlinarith
  · simp only [ho,hout,List.nil_append]
    by_cases hf:feasible n d rows
    · have hv:ξ.vars sn.ans=1:=hans.mpr hf
      simp [hf,hv,Problem18RAMAnswerCodec20261001.answerWords]
    · have hv:ξ.vars sn.ans=0:=by
        have hh:ξ.vars sn.ans ≠ 1:=fun hh=>hf (hans.mp hh)
        omega
      simp [hf,hv,Problem18RAMAnswerCodec20261001.answerWords]

theorem space (n d : Nat) (hd : 1 ≤ d) : n+8 ≤ inStart (boxSize n d) 0 := by
  have hp:n+1 ≤ (d+1)^n:=by
    induction n with
    | zero=>simp
    | succ n ih=>rw [pow_succ]; nlinarith
  change n+8 ≤ inStart ((Problem18DenseMonomialEnumeration20260930.boundedExponents n d).length) 0
  rw [Problem18DenseMonomialEnumeration20260930.boundedExponents_length]
  unfold inStart Problem18ClaudeIMPPivot20261001.rowStart
  nlinarith

open Problem18ClaudeMonomialCom20261001 Problem18ClaudeRowCom20261001
open Problem18ClaudeRowsZeroCom20261001 Problem18ClaudeSmallLoop20261001
open Problem18ClaudeSmallCom20261001 Problem18ClaudeFieldMacrosInstancePow20261001
open Problem18ConcreteSolverNames20261002 Problem18DenseMonomialEnumeration20260930
variable {J : Type} [Field J] [Fintype J] [DecidableEq J]

theorem field_uniform (F : FieldPresentation K) (G : FieldPresentation J) (n d : Nat) :
    program F n d=program G n d := by
  have hm (a : Fin n → Nat) (xs : List (Fin n)) (b : Bool) :
      monoSteps (fieldMacros F) names.q.WS rs.toMonoSlots a xs b=
      monoSteps (fieldMacros G) names.q.WS rs.toMonoSlots a xs b := by
    induction xs generalizing b with
    | nil=>rfl
    | cons i is ih=>simp only [monoSteps,ih]; rfl
  have hr (xs : List (Fin (boundedExponents n d).length)) (b : Bool) :
      rowSteps (fieldMacros F) names.q.WS rs d (coeffBase names.q zn) xs b=
      rowSteps (fieldMacros G) names.q.WS rs d (coeffBase names.q zn) xs b := by
    induction xs generalizing b with
    | nil=>rfl
    | cons k ks ih=>simp only [rowSteps,monoCom,hm,ih]; rfl
  have hs:Problem18P34Control20261002Small.program F n d=Problem18P34Control20261002Small.program G n d := by
    simp only [Problem18P34Control20261002Small.program,smallCom,smallLoop,smallBody,rowsZeroCom,rowBody,rowCom,hr]
    rfl
  have hl (R : Nat):Problem18P34Control20261002All.large F n d R=Problem18P34Control20261002All.large G n d R := by
    simp only [Problem18P34Control20261002All.large,Problem18P34Input20261002Banks.program,
      Problem18RecursiveCodeUniform20261002.banks F G,Problem18P34Control20261002Certificate.field_uniform F G]
  simp only [program,Problem18P34Control20261002All.program,hs,Problem18P34Control20261002All.choices]
  congr 3
  apply List.map_congr_left
  intro R hR
  exact hl R
end
end Mathproof.Problem18P34Control20261002Output
end

