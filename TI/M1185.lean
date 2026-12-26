/-
Copyright (c) 2026 David Ganz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported to the module system in 2026. For third-party work see NOTICE.
-/
module
public import TI.M1051

@[expose] public section
set_option linter.all false

-- Module 1202/1686: Mathproof.Meta.Problem18Claude.Problem18SectionTemplate20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Item 6 for the section step: "exactly one component" as a fixed formula

`uniqF n d Fv` holds at data `F` exactly when the rows `F` have a unique minimal prime
(`holds_uniqF`): some item-6 parameter exists, and any two parameters cut out the same zero set.
-/

namespace Mathproof.Problem18SectionTemplate20261001

open MvPolynomial
open Mathproof.Problem18DenseMonomialEnumeration20260930
open Mathproof.Problem18PolynomialCompression20261001
open Mathproof.Problem18BoundedEncoding20260930
open Mathproof.Problem18SpecializationSafeElimination20261001
open Mathproof.Problem18QuantifierElimination20261001
open Mathproof.Problem18QuantifiedFormulaElimination20261001
open Mathproof.Problem18ComponentParameters20261001
open Mathproof.Problem18ComponentParametersGeom20261001
open Mathproof.Problem18FixedComponentTest20261001
open Mathproof.Problem18CollisionLocus20261001
open Mathproof.Problem18CollisionTemplate20261001

/-! ### Formulas -/

section Formulas

variable {L : Type*} [Field L]

def fIff {m : ℕ} (φ ψ : Formula ℤ m) : Formula ℤ m := fAnd (fImp φ ψ) (fImp ψ φ)

theorem holds_iff {m : ℕ} (φ ψ : Formula ℤ m) (x : Fin m → L) :
    (fIff φ ψ).Holds (Int.castRingHom L) x ↔
      (φ.Holds (Int.castRingHom L) x ↔ ψ.Holds (Int.castRingHom L) x) := by
  rw [fIff, holds_and, holds_imp, holds_imp]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

theorem forall_unflat {k c : ℕ} (P : (Fin k → Fin c → L) → Prop) :
    (∀ w : Fin (k * c) → L, P (unflat w)) ↔ ∀ U, P U :=
  ⟨fun h U => by simpa only [unflat_flatData] using h (flatData U), fun h w => h _⟩

/-- Some parameter with pivot pattern `p`. -/
def someParamF {m s : ℕ} (n d : ℕ) (Fv : Fin s → Fin (boxSize n d) → Fin m)
    (p : Σ k : ℕ, Fin k → Fin (boxSize n (cpE n d))) : Formula ℤ m :=
  exBlock _ (paramF n d (fun r j => oldIdx _ (Fv r j))
    (fun i j => newIdx _ (finProdFinEquiv (i, j))) p.2)

theorem holds_someParamF {m s : ℕ} (n d : ℕ) (Fv : Fin s → Fin (boxSize n d) → Fin m)
    (p : Σ k : ℕ, Fin k → Fin (boxSize n (cpE n d))) (env : Fin m → L) :
    (someParamF n d Fv p).Holds (Int.castRingHom L) env ↔
      ∃ U : Fin p.1 → Fin (boxSize n (cpE n d)) → L, IsP n d (fun r j => env (Fv r j)) p.2 U := by
  rw [someParamF, holds_exBlock, ← exists_unflat]
  refine exists_congr fun w => ?_
  rw [holds_paramF]
  simp only [extEnv_oldIdx, extEnv_newIdx]
  rfl

/-- Two parameters with patterns `p1`, `p2` cut out the same zero set. -/
def samePairF {m s : ℕ} (n d : ℕ) (Fv : Fin s → Fin (boxSize n d) → Fin m)
    (p1 p2 : Σ k : ℕ, Fin k → Fin (boxSize n (cpE n d))) : Formula ℤ m :=
  allBlock _ (allBlock _ (fImp
    (fAnd
      (paramF n d (fun r j => oldIdx _ (oldIdx _ (Fv r j)))
        (fun i j => oldIdx _ (newIdx _ (finProdFinEquiv (i, j)))) p1.2)
      (paramF n d (fun r j => oldIdx _ (oldIdx _ (Fv r j)))
        (fun i j => newIdx _ (finProdFinEquiv (i, j))) p2.2))
    (allBlock n (fIff
      (rowsZero n (cpE n d) (fun i j => oldIdx n (oldIdx _ (newIdx _ (finProdFinEquiv (i, j)))))
        (newIdx n))
      (rowsZero n (cpE n d) (fun i j => oldIdx n (newIdx _ (finProdFinEquiv (i, j))))
        (newIdx n))))))

theorem holds_samePairF {m s : ℕ} (n d : ℕ) (Fv : Fin s → Fin (boxSize n d) → Fin m)
    (p1 p2 : Σ k : ℕ, Fin k → Fin (boxSize n (cpE n d))) (env : Fin m → L) :
    (samePairF n d Fv p1 p2).Holds (Int.castRingHom L) env ↔
      ∀ (U1 : Fin p1.1 → Fin (boxSize n (cpE n d)) → L)
        (U2 : Fin p2.1 → Fin (boxSize n (cpE n d)) → L),
        IsP n d (fun r j => env (Fv r j)) p1.2 U1 → IsP n d (fun r j => env (Fv r j)) p2.2 U2 →
          ∀ z : Fin n → L, ((∀ i, denseEval z (U1 i) = 0) ↔ (∀ i, denseEval z (U2 i) = 0)) := by
  rw [samePairF, holds_allBlock, ← forall_unflat]
  refine forall_congr' fun w1 => ?_
  rw [holds_allBlock, ← forall_unflat]
  refine forall_congr' fun w2 => ?_
  rw [holds_imp, holds_and, holds_paramF, holds_paramF, holds_allBlock]
  simp only [holds_iff, holds_rowsZero, extEnv_oldIdx, extEnv_newIdx]
  constructor
  · intro h h1 h2 z
    exact h ⟨h1, h2⟩ z
  · intro h hh z
    exact h hh.1 hh.2 z

/-- Exactly one component. -/
def uniqF {m s : ℕ} (n d : ℕ) (Fv : Fin s → Fin (boxSize n d) → Fin m) : Formula ℤ m :=
  fAnd (fAny ((patterns (boxSize n (cpE n d))).map fun p => someParamF n d Fv p))
    (fConj ((patterns (boxSize n (cpE n d))).flatMap fun p1 =>
      (patterns (boxSize n (cpE n d))).map fun p2 => samePairF n d Fv p1 p2))

theorem pattern_mem {s k : ℕ} (n d : ℕ) (F : Fin s → Fin (boxSize n d) → L)
    (S : Fin k → Fin (boxSize n (cpE n d))) (U : Fin k → Fin (boxSize n (cpE n d)) → L)
    (h : IsP n d F S U) :
    (⟨k, S⟩ : Σ k : ℕ, Fin k → Fin (boxSize n (cpE n d))) ∈ patterns (boxSize n (cpE n d)) := by
  have hk : k ≤ boxSize n (cpE n d) := by
    simpa using Fintype.card_le_of_injective S (pivots_injective _ _ _ _ _ _ _ _ h)
  exact mem_patterns S hk

/-- Semantics of `uniqF` in parameter language. -/
theorem holds_uniqF_param {m s : ℕ} (n d : ℕ) (Fv : Fin s → Fin (boxSize n d) → Fin m)
    (env : Fin m → L) :
    (uniqF n d Fv).Holds (Int.castRingHom L) env ↔
      (∃ (k : ℕ) (S : Fin k → Fin (boxSize n (cpE n d)))
        (U : Fin k → Fin (boxSize n (cpE n d)) → L), IsP n d (fun r j => env (Fv r j)) S U) ∧
      ∀ (k1 : ℕ) (S1 : Fin k1 → Fin (boxSize n (cpE n d)))
        (U1 : Fin k1 → Fin (boxSize n (cpE n d)) → L)
        (k2 : ℕ) (S2 : Fin k2 → Fin (boxSize n (cpE n d)))
        (U2 : Fin k2 → Fin (boxSize n (cpE n d)) → L),
        IsP n d (fun r j => env (Fv r j)) S1 U1 → IsP n d (fun r j => env (Fv r j)) S2 U2 →
          ∀ z : Fin n → L, ((∀ i, denseEval z (U1 i) = 0) ↔ (∀ i, denseEval z (U2 i) = 0)) := by
  rw [uniqF, holds_and, holds_any, holds_conj]
  apply and_congr
  · simp only [List.mem_map]
    constructor
    · rintro ⟨φ, ⟨p, -, rfl⟩, h⟩
      rw [holds_someParamF] at h
      obtain ⟨U, hU⟩ := h
      exact ⟨p.1, p.2, U, hU⟩
    · rintro ⟨k, S, U, hU⟩
      refine ⟨_, ⟨⟨k, S⟩, pattern_mem n d _ S U hU, rfl⟩, ?_⟩
      rw [holds_someParamF]
      exact ⟨U, hU⟩
  · simp only [List.mem_flatMap, List.mem_map]
    constructor
    · intro h k1 S1 U1 k2 S2 U2 h1 h2
      have hp := h _ ⟨⟨k1, S1⟩, pattern_mem n d _ S1 U1 h1, ⟨k2, S2⟩, pattern_mem n d _ S2 U2 h2, rfl⟩
      rw [holds_samePairF] at hp
      exact hp U1 U2 h1 h2
    · rintro h φ ⟨p1, -, p2, -, rfl⟩
      rw [holds_samePairF]
      intro U1 U2 h1 h2
      exact h _ _ U1 _ _ U2 h1 h2

end Formulas

/-! ### Geometry -/

section Geometry

variable {L : Type*} [Field L] [IsAlgClosed L]

theorem zeroLocus_rowSys_radical {n k : ℕ} (E : ℕ) (U : Fin k → Fin (boxSize n E) → L)
    (z : Fin n → L) :
    z ∈ zeroLocus L (Ideal.span (rowSys n E U : Set (MvPolynomial (Fin n) L))).radical ↔
      ∀ i, denseEval z (U i) = 0 := by
  rw [zeroLocus_radical_iff, mem_zeroLocus_rowSys]

/-- **Exactly one component.** -/
theorem holds_uniqF {m s : ℕ} (n d : ℕ) (Fv : Fin s → Fin (boxSize n d) → Fin m)
    (env : Fin m → L) (hF : ∀ r, (boxPoly n d (fun j => env (Fv r j))).totalDegree ≤ d) :
    (uniqF n d Fv).Holds (Int.castRingHom L) env ↔
      ∃ Q, (Ideal.span (rowSys n d (fun r j => env (Fv r j)) :
        Set (MvPolynomial (Fin n) L))).minimalPrimes = {Q} := by
  rw [holds_uniqF_param]
  constructor
  · rintro ⟨⟨k, S, U, hU⟩, hall⟩
    refine ⟨_, Set.eq_singleton_iff_unique_mem.mpr ⟨isParam_component n d _ S U hU, ?_⟩⟩
    intro Q' hQ'
    obtain ⟨k', S', U', hU', hr', -⟩ := component_param n d _ hF Q' hQ'
    rw [← hr', ← vanishingIdeal_zeroLocus_eq_radical (K := L),
      ← vanishingIdeal_zeroLocus_eq_radical (K := L)]
    congr 1
    ext z
    rw [mem_zeroLocus_rowSys, mem_zeroLocus_rowSys]
    exact hall _ _ _ _ _ _ hU' hU z
  · rintro ⟨Q, hQ⟩
    have hQm : Q ∈ (Ideal.span (rowSys n d (fun r j => env (Fv r j)) :
        Set (MvPolynomial (Fin n) L))).minimalPrimes := by
      rw [hQ]
      exact Set.mem_singleton Q
    obtain ⟨k, S, U, hU, -, -, -⟩ := component_param n d _ hF Q hQm
    refine ⟨⟨k, S, U, hU⟩, ?_⟩
    intro k1 S1 U1 k2 S2 U2 h1 h2 z
    have e1 := isParam_component n d _ S1 U1 h1
    have e2 := isParam_component n d _ S2 U2 h2
    rw [hQ, Set.mem_singleton_iff] at e1 e2
    rw [← zeroLocus_rowSys_radical, ← zeroLocus_rowSys_radical, e1, e2]

end Geometry

/-! ### Encoding a bounded system by a fixed number of box rows -/

section Encode

variable {K : Type*} [Field K]

/-- The box degree of the section template (at least `1`, for the pencil member). -/
def secDeg (d : ℕ) : ℕ := max d 1

abbrev secBox (n d : ℕ) : ℕ := boxSize n (secDeg d)

/-- Number of data variables. -/
abbrev secC0 (n d : ℕ) : ℕ := secBox n d * secBox n d

theorem boxPoly_mem_of_span (n E : ℕ) (fs : List (MvPolynomial (Fin n) K)) (e : ℕ)
    (hfs : ∀ f ∈ fs, f.totalDegree ≤ e) (hE : e ≤ E) (v : Fin (boxSize n E) → K)
    (hv : v ∈ Submodule.span K ((vecOf n E) '' {f | f ∈ fs})) :
    boxPoly n E v ∈ Ideal.span {f | f ∈ fs} ∧ (boxPoly n E v).totalDegree ≤ e := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, hf, rfl⟩ := hx
    have hbox : boxPoly n E (vecOf n E f) = f :=
      boxPoly_of_totalDegree n E f ((hfs f hf).trans hE)
    rw [hbox]
    exact ⟨Ideal.subset_span hf, hfs f hf⟩
  | zero =>
    simp only [boxPoly, map_zero, totalDegree_zero]
    exact ⟨Ideal.zero_mem _, Nat.zero_le _⟩
  | add x y _ _ hx hy =>
    simp only [boxPoly, map_add] at hx hy ⊢
    exact ⟨Ideal.add_mem _ hx.1 hy.1, (totalDegree_add _ _).trans (max_le hx.2 hy.2)⟩
  | smul c x _ hx =>
    simp only [boxPoly, map_smul] at hx ⊢
    rw [smul_eq_C_mul]
    exact ⟨Ideal.mul_mem_left _ _ hx.1,
      (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hx.2)⟩

/-- Box rows over `K` generating the same ideal as a bounded system. -/
theorem exists_encRows (n d : ℕ) (fs : List (MvPolynomial (Fin n) K))
    (hfs : ∀ f ∈ fs, f.totalDegree ≤ d) :
    ∃ R : Fin (secBox n d) → Fin (secBox n d) → K,
      Ideal.span (Set.range fun r => boxPoly n (secDeg d) (R r)) = Ideal.span {f | f ∈ fs} ∧
      ∀ r, (boxPoly n (secDeg d) (R r)).totalDegree ≤ d := by
  classical
  obtain ⟨k, S, U, hU, hS, hspan⟩ := exists_reduced_basis _
    (Submodule.span K ((vecOf n (secDeg d)) '' {f | f ∈ fs}))
  have hinj : Function.Injective S := by
    intro j j' hjj
    have h1 := hS j j
    have h2 := hS j j'
    rw [← hjj, h1] at h2
    by_contra hne
    rw [if_neg hne, if_pos rfl] at h2
    exact one_ne_zero h2
  have hk : k ≤ secBox n d := by simpa using Fintype.card_le_of_injective S hinj
  have hdE : d ≤ secDeg d := le_max_left _ _
  refine ⟨fun r => if h : r.val < k then U ⟨r.val, h⟩ else 0, le_antisymm ?_ ?_, ?_⟩
  · rw [Ideal.span_le]
    rintro _ ⟨r, rfl⟩
    by_cases h : r.val < k
    · simp only [dif_pos h]
      exact (boxPoly_mem_of_span n _ fs d hfs hdE _ (hU _)).1
    · simp only [dif_neg h, boxPoly, map_zero]
      exact Ideal.zero_mem _
  · rw [Ideal.span_le]
    intro f hf
    have hvf : vecOf n (secDeg d) f ∈ Submodule.span K ((vecOf n (secDeg d)) '' {f | f ∈ fs}) :=
      Submodule.subset_span ⟨f, hf, rfl⟩
    have hrep : vecOf n (secDeg d) f = ∑ i, vecOf n (secDeg d) f (S i) • U i := by
      funext j
      rw [hspan _ hvf j]
      simp [Finset.sum_apply, smul_eq_mul]
    have hbox : f = boxPoly n (secDeg d) (vecOf n (secDeg d) f) :=
      (boxPoly_of_totalDegree n _ f ((hfs f hf).trans hdE)).symm
    rw [SetLike.mem_coe, hbox, hrep]
    simp only [boxPoly, map_sum, map_smul]
    refine Ideal.sum_mem _ fun i _ => ?_
    rw [smul_eq_C_mul]
    refine Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨i.val, lt_of_lt_of_le i.isLt hk⟩, ?_⟩)
    simp only [dif_pos i.isLt, Fin.eta]
  · intro r
    by_cases h : r.val < k
    · simp only [dif_pos h]
      exact (boxPoly_mem_of_span n _ fs d hfs hdE _ (hU _)).2
    · simp only [dif_neg h, boxPoly, map_zero, totalDegree_zero]
      exact Nat.zero_le _

/-- The encoding rows (zero when the system is not bounded). -/
noncomputable def encRows (n d : ℕ) (fs : List (MvPolynomial (Fin n) K)) :
    Fin (secBox n d) → Fin (secBox n d) → K := by
  classical
  exact if h : ∀ f ∈ fs, f.totalDegree ≤ d then Classical.choose (exists_encRows n d fs h) else 0

theorem encRows_spec (n d : ℕ) (fs : List (MvPolynomial (Fin n) K))
    (h : ∀ f ∈ fs, f.totalDegree ≤ d) :
    Ideal.span (Set.range fun r => boxPoly n (secDeg d) (encRows n d fs r)) =
        Ideal.span {f | f ∈ fs} ∧
      ∀ r, (boxPoly n (secDeg d) (encRows n d fs r)).totalDegree ≤ d := by
  classical
  have he : encRows n d fs = Classical.choose (exists_encRows n d fs h) := by
    unfold encRows
    rw [dif_pos h]
  rw [he]
  exact Classical.choose_spec (exists_encRows n d fs h)

/-- **The encoding** of a system as `secC0 n d` coefficients. -/
noncomputable def encode (n d : ℕ) (fs : List (MvPolynomial (Fin n) K)) : Fin (secC0 n d) → K :=
  flatData (encRows n d fs)

end Encode

/-! ### The section template -/

section Template

/-- Data variable, and the pencil parameters `a`, `b`. -/
def dvar {n d : ℕ} (r j : Fin (secBox n d)) : Fin (secC0 n d + 2) :=
  Fin.castAdd 2 (finProdFinEquiv (r, j))

def avar (n d : ℕ) : Fin (secC0 n d + 2) := Fin.natAdd (secC0 n d) 0

def bvar (n d : ℕ) : Fin (secC0 n d + 2) := Fin.natAdd (secC0 n d) 1

/-- `x_i + a x_j - b` at the point block. -/
def lineExpr (n d : ℕ) (i j : Fin n) : PolyExpr (Fin (secC0 n d + 2 + n)) ℤ :=
  .add (.var (newIdx n i)) (.add (.mul (.var (oldIdx n (avar n d))) (.var (newIdx n j)))
    (.mul (.const (-1)) (.var (oldIdx n (bvar n d)))))

/-- Some zero of the system off the pencil member. -/
def offF (n d : ℕ) (i j : Fin n) : Formula ℤ (secC0 n d + 2) :=
  exBlock n (fAnd (rowsZero n (secDeg d) (fun r jj => oldIdx n (dvar r jj)) (newIdx n))
    (fNe (lineExpr n d i j)))

/-- Computable exponent from a function. -/
abbrev fte {n : ℕ} (f : Fin n → ℕ) : Fin n →₀ ℕ :=
  Mathproof.Meta.Problem18BoundedControlledDicksonEnumeration20260930.functionToExponent f

theorem fte_single {n : ℕ} (i : Fin n) : fte (fun k => if k = i then 1 else 0) = Finsupp.single i 1 := by
  ext k
  change (if k = i then 1 else 0) = (Finsupp.single i 1 : Fin n →₀ ℕ) k
  simp [Finsupp.single_apply, eq_comm]

theorem fte_zero {n : ℕ} : fte (fun _ : Fin n => 0) = 0 := by
  ext k
  rfl

/-- The box coefficient `e` of `x_i + a x_j - b`. -/
def lineCoef (n d : ℕ) (i j : Fin n) (e : Fin (secBox n d)) :
    PolyExpr (Fin (secC0 n d + 2 + secBox n d)) ℤ :=
  .add (.const (if fte (fun k => if k = i then 1 else 0) = (boundedExponents n (secDeg d))[e.val] then 1 else 0))
    (.add (.mul (.var (oldIdx _ (avar n d)))
        (.const (if fte (fun k => if k = j then 1 else 0) = (boundedExponents n (secDeg d))[e.val] then 1 else 0)))
      (.mul (.var (oldIdx _ (bvar n d)))
        (.const (if fte (fun _ => 0) = (boundedExponents n (secDeg d))[e.val] then -1 else 0))))

/-- Section rows: the data rows, then the pencil row held in the block. -/
def secFv (n d : ℕ) (r : Fin (secBox n d + 1)) (jj : Fin (secBox n d)) :
    Fin (secC0 n d + 2 + secBox n d) :=
  if h : r.val < secBox n d then oldIdx _ (dvar ⟨r.val, h⟩ jj) else newIdx _ jj

/-- The section has exactly one component. -/
def oneCompF (n d : ℕ) (i j : Fin n) : Formula ℤ (secC0 n d + 2) :=
  exBlock (secBox n d) (fAnd
    (fConj (List.ofFn fun e => fEq (PolyExpr.sub (.var (newIdx _ e)) (lineCoef n d i j e))))
    (uniqF n (secDeg d) (secFv n d)))

/-- **The section template.** -/
def sectionF (n d : ℕ) (i j : Fin n) : Formula ℤ (secC0 n d + 2) :=
  fAnd (offF n d i j) (oneCompF n d i j)

/-- Literal-degree bound over the finitely many eliminated templates. -/
def secDegreeBound (n d : ℕ) : ℕ :=
  ((List.finRange n).flatMap fun i => (List.finRange n).flatMap fun j =>
    (clauses (qe (sectionF n d i j))).flatMap fun cl => cl.map fun l => l.1.degree).sum

/-- Clause-length bound over the finitely many eliminated templates. -/
def secClauseBound (n d : ℕ) : ℕ :=
  ((List.finRange n).flatMap fun i => (List.finRange n).flatMap fun j =>
    (clauses (qe (sectionF n d i j))).map fun cl => cl.length).sum

theorem section_template_degree (n d : ℕ) (i j : Fin n) :
    ∀ cl ∈ clauses (qe (sectionF n d i j)), ∀ l ∈ cl, l.1.degree ≤ secDegreeBound n d := by
  intro cl hcl l hl
  refine List.single_le_sum (fun _ _ => Nat.zero_le _) _ ?_
  simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  exact ⟨i, j, cl, hcl, l, hl, rfl⟩

theorem section_template_clauses (n d : ℕ) (i j : Fin n) :
    ∀ cl ∈ clauses (qe (sectionF n d i j)), cl.length ≤ secClauseBound n d := by
  intro cl hcl
  refine List.single_le_sum (fun _ _ => Nat.zero_le _) _ ?_
  simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  exact ⟨i, j, cl, hcl, rfl⟩

end Template

/-! ### Semantics -/

section Semantics

variable {K : Type*} [Field K]
variable {E : Type*} [Field E] [Algebra K E] [IsAlgClosed E]

/-- The template environment. -/
noncomputable def secEnv (n d : ℕ) (fs : List (MvPolynomial (Fin n) K)) (a b : E) :
    Fin (secC0 n d + 2) → E :=
  (Sum.elim (algebraMap K E ∘ encode n d fs) ![a, b]) ∘ fun v => finSumFinEquiv.symm v

theorem secEnv_dvar (n d : ℕ) (fs : List (MvPolynomial (Fin n) K)) (a b : E)
    (r j : Fin (secBox n d)) :
    secEnv n d fs a b (dvar r j) = algebraMap K E (encRows n d fs r j) := by
  simp [secEnv, dvar, encode, flatData]

theorem secEnv_avar (n d : ℕ) (fs : List (MvPolynomial (Fin n) K)) (a b : E) :
    secEnv n d fs a b (avar n d) = a := by
  simp [secEnv, avar]

theorem secEnv_bvar (n d : ℕ) (fs : List (MvPolynomial (Fin n) K)) (a b : E) :
    secEnv n d fs a b (bvar n d) = b := by
  simp [secEnv, bvar]

/-- The pencil member. -/
noncomputable def lineP {n : ℕ} (i j : Fin n) (a b : E) : MvPolynomial (Fin n) E :=
  X i + C a * X j - C b

theorem eval_lineP {n : ℕ} (i j : Fin n) (a b : E) (x : Fin n → E) :
    eval x (lineP i j a b) = x i + (a * x j + (-1) * b) := by
  simp [lineP]
  ring

theorem lineP_degree {n : ℕ} (d : ℕ) (i j : Fin n) (a b : E) :
    (lineP i j a b).totalDegree ≤ secDeg d := by
  unfold lineP secDeg
  refine (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · rw [totalDegree_X]; exact le_max_right _ _
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, totalDegree_X]; exact le_max_right _ _
  · rw [totalDegree_C]; exact Nat.zero_le _

theorem coeff_lineP {n : ℕ} (i j : Fin n) (a b : E) (m : Fin n →₀ ℕ) :
    (lineP i j a b).coeff m = (if Finsupp.single i 1 = m then 1 else 0) +
      (a * (if Finsupp.single j 1 = m then 1 else 0) + b * (if 0 = m then -1 else 0)) := by
  simp only [lineP, coeff_sub, MvPolynomial.coeff_add, coeff_C_mul, coeff_X', coeff_C]
  split_ifs <;> ring

/-- The geometric ideal over `E` itself is the span. -/
theorem geometricIdeal_self {n : ℕ} (S : Set (MvPolynomial (Fin n) E)) :
    Mathproof.Problem18FrobeniusComponentCollision20260930.geometricIdeal (K := E) (L := E) S =
      Ideal.span S := by
  unfold Mathproof.Problem18FrobeniusComponentCollision20260930.geometricIdeal
  congr 1
  ext f
  simp [Algebra.algebraMap_self, MvPolynomial.map_id]

theorem span_fsE (n d : ℕ) (fs : List (MvPolynomial (Fin n) K))
    (h : ∀ f ∈ fs, f.totalDegree ≤ d) :
    Ideal.span {g | g ∈ fs.map (MvPolynomial.map (algebraMap K E))} =
      Ideal.span (rowSys n (secDeg d) (fun r jj => algebraMap K E (encRows n d fs r jj)) :
        Set (MvPolynomial (Fin n) E)) := by
  have hK := (encRows_spec n d fs h).1
  have hmap := congrArg (Ideal.map (MvPolynomial.map (algebraMap K E))) hK
  rw [Ideal.map_span, Ideal.map_span] at hmap
  rw [coe_rowSys]
  have h1 : {g | g ∈ fs.map (MvPolynomial.map (algebraMap K E))} =
      (MvPolynomial.map (algebraMap K E)) '' {f | f ∈ fs} := by
    ext g
    simp only [Set.mem_setOf_eq, List.mem_map, Set.mem_image]
  have h2 : (Set.range fun r => boxPoly n (secDeg d) (fun jj => algebraMap K E (encRows n d fs r jj))) =
      (MvPolynomial.map (algebraMap K E)) ''
        (Set.range fun r => boxPoly n (secDeg d) (encRows n d fs r)) := by
    ext g
    simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨_, ⟨r, rfl⟩, boxPoly_map (algebraMap K E) n _ (encRows n d fs r)⟩
    · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
      exact ⟨r, (boxPoly_map (algebraMap K E) n _ (encRows n d fs r)).symm⟩
  rw [h1, h2]
  exact hmap.symm

/-- The section rows over `E`. -/
noncomputable def secRows (n d : ℕ) (fs : List (MvPolynomial (Fin n) K)) (i j : Fin n) (a b : E)
    (r : Fin (secBox n d + 1)) : Fin (secBox n d) → E :=
  if h : r.val < secBox n d then fun jj => algebraMap K E (encRows n d fs ⟨r.val, h⟩ jj)
  else vecOf n (secDeg d) (lineP i j a b)

theorem secRows_degree (n d : ℕ) (fs : List (MvPolynomial (Fin n) K))
    (h : ∀ f ∈ fs, f.totalDegree ≤ d) (i j : Fin n) (a b : E) (r : Fin (secBox n d + 1)) :
    (boxPoly n (secDeg d) (secRows n d fs i j a b r)).totalDegree ≤ secDeg d := by
  unfold secRows
  split_ifs with hr
  · rw [← boxPoly_map]
    refine (Finset.sup_mono (support_map_subset _ _)).trans ?_
    exact ((encRows_spec n d fs h).2 _).trans (le_max_left _ _)
  · unfold vecOf
    rw [boxPoly_of_totalDegree n _ _ (lineP_degree d i j a b)]
    exact lineP_degree d i j a b

theorem span_section (n d : ℕ) (fs : List (MvPolynomial (Fin n) K))
    (h : ∀ f ∈ fs, f.totalDegree ≤ d) (i j : Fin n) (a b : E) :
    Ideal.span {g | g ∈ fs.map (MvPolynomial.map (algebraMap K E)) ++ [lineP i j a b]} =
      Ideal.span (rowSys n (secDeg d) (secRows n d fs i j a b) : Set (MvPolynomial (Fin n) E)) := by
  have hfsE := span_fsE (E := E) n d fs h
  have hline : boxPoly n (secDeg d) (vecOf n (secDeg d) (lineP i j a b)) = lineP i j a b := by
    unfold vecOf
    exact boxPoly_of_totalDegree n _ _ (lineP_degree d i j a b)
  apply le_antisymm
  · rw [Ideal.span_le]
    intro g hg
    simp only [Set.mem_setOf_eq, List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · have hmem : g ∈ Ideal.span (rowSys n (secDeg d)
          (fun r jj => algebraMap K E (encRows n d fs r jj)) : Set (MvPolynomial (Fin n) E)) := by
        rw [← hfsE]
        exact Ideal.subset_span hg
      refine (Ideal.span_le.mpr ?_) hmem
      rw [coe_rowSys]
      rintro _ ⟨r, rfl⟩
      apply Ideal.subset_span
      rw [coe_rowSys]
      refine ⟨Fin.castSucc r, ?_⟩
      simp only [secRows, Fin.coe_castSucc, dif_pos r.isLt, Fin.eta]
    · apply Ideal.subset_span
      rw [coe_rowSys]
      refine ⟨Fin.last _, ?_⟩
      simp only [secRows, Fin.val_last, lt_irrefl, dif_neg, not_false_eq_true]
      exact hline
  · rw [Ideal.span_le, coe_rowSys]
    rintro _ ⟨r, rfl⟩
    by_cases hr : r.val < secBox n d
    · have hmem : boxPoly n (secDeg d) (secRows n d fs i j a b r) ∈
          Ideal.span {g | g ∈ fs.map (MvPolynomial.map (algebraMap K E))} := by
        rw [hfsE]
        apply Ideal.subset_span
        rw [coe_rowSys]
        refine ⟨⟨r.val, hr⟩, ?_⟩
        simp only [secRows, dif_pos hr]
      refine (Ideal.span_mono ?_) hmem
      intro g hg
      simp only [Set.mem_setOf_eq, List.mem_append] at hg ⊢
      exact Or.inl hg
    · simp only [secRows, dif_neg hr]
      rw [hline]
      apply Ideal.subset_span
      simp

theorem holds_offF (n d : ℕ) (fs : List (MvPolynomial (Fin n) K))
    (h : ∀ f ∈ fs, f.totalDegree ≤ d) (i j : Fin n) (a b : E) :
    (offF n d i j).Holds (Int.castRingHom E) (secEnv n d fs a b) ↔
      ∃ x : Fin n → E, (∀ f ∈ fs.map (MvPolynomial.map (algebraMap K E)), eval x f = 0) ∧
        eval x (lineP i j a b) ≠ 0 := by
  rw [offF, holds_exBlock]
  refine exists_congr fun x => ?_
  rw [holds_and, holds_rowsZero, holds_ne]
  simp only [lineExpr, interpret, extEnv_oldIdx, extEnv_newIdx, secEnv_dvar, secEnv_avar,
    secEnv_bvar, eval_lineP, map_neg, map_one, Int.cast_neg, Int.cast_one, eq_intCast]
  apply and_congr _ Iff.rfl
  have hz := congrArg (fun I => x ∈ zeroLocus E I) (span_fsE (E := E) n d fs h)
  simp only [eq_iff_iff] at hz
  rw [mem_zeroLocus_span, mem_zeroLocus_rowSys] at hz
  simpa only [Set.mem_setOf_eq] using hz.symm

theorem holds_oneCompF (n d : ℕ) (fs : List (MvPolynomial (Fin n) K))
    (h : ∀ f ∈ fs, f.totalDegree ≤ d) (i j : Fin n) (a b : E) :
    (oneCompF n d i j).Holds (Int.castRingHom E) (secEnv n d fs a b) ↔
      ∃ Q, (Ideal.span {g | g ∈ fs.map (MvPolynomial.map (algebraMap K E)) ++
        [lineP i j a b]}).minimalPrimes = {Q} := by
  rw [span_section n d fs h i j a b, oneCompF, holds_exBlock]
  have henv : ∀ w : Fin (secBox n d) → E,
      (fun r jj => extEnv (secEnv n d fs a b) (secBox n d) w (secFv n d r jj)) =
        fun r => if hr : r.val < secBox n d then
          (fun jj => algebraMap K E (encRows n d fs ⟨r.val, hr⟩ jj)) else w := by
    intro w
    funext r jj
    unfold secFv
    split_ifs with hr
    · rw [extEnv_oldIdx, secEnv_dvar]
    · rw [extEnv_newIdx]
  have hlow : ∀ w : Fin (secBox n d) → E,
      (fConj (List.ofFn fun e => fEq (PolyExpr.sub (.var (newIdx _ e)) (lineCoef n d i j e)))).Holds
        (Int.castRingHom E) (extEnv (secEnv n d fs a b) (secBox n d) w) ↔
        w = vecOf n (secDeg d) (lineP i j a b) := by
    intro w
    rw [holds_conj_ofFn, funext_iff]
    refine forall_congr' fun e => ?_
    rw [holds_eq, interpret_sub, sub_eq_zero]
    simp only [lineCoef, interpret, extEnv_oldIdx, extEnv_newIdx, secEnv_avar, secEnv_bvar,
      vecOf, coeff_lineP, fte_single, fte_zero]
    split_ifs <;> simp
  constructor
  · rintro ⟨w, hw⟩
    rw [holds_and, hlow] at hw
    obtain ⟨rfl, hu⟩ := hw
    rw [holds_uniqF] at hu
    · rw [henv] at hu
      exact hu
    · intro r
      rw [show (fun jj => extEnv (secEnv n d fs a b) (secBox n d) (vecOf n (secDeg d) (lineP i j a b))
          (secFv n d r jj)) = secRows n d fs i j a b r from congrFun (henv _) r]
      exact secRows_degree n d fs h i j a b r
  · intro hQ
    refine ⟨vecOf n (secDeg d) (lineP i j a b), ?_⟩
    rw [holds_and, hlow, holds_uniqF]
    · rw [henv]
      exact ⟨rfl, hQ⟩
    · intro r
      rw [show (fun jj => extEnv (secEnv n d fs a b) (secBox n d) (vecOf n (secDeg d) (lineP i j a b))
          (secFv n d r jj)) = secRows n d fs i j a b r from congrFun (henv _) r]
      exact secRows_degree n d fs h i j a b r

/-- **Section-template semantics.** Over every algebraically closed `E ⊇ K`, the template
holds at `(encode fs, a, b)` exactly when some zero of `fs` is off the pencil member and the
section has exactly one geometric component. -/
theorem section_semantics (n d : ℕ) (fs : List (MvPolynomial (Fin n) K))
    (h : ∀ f ∈ fs, f.totalDegree ≤ d) (i j : Fin n) (a b : E) :
    (sectionF n d i j).Holds (Int.castRingHom E)
        ((Sum.elim (algebraMap K E ∘ encode n d fs) ![a, b]) ∘ fun v => finSumFinEquiv.symm v) ↔
      (∃ x : Fin n → E, (∀ f ∈ fs.map (MvPolynomial.map (algebraMap K E)), eval x f = 0) ∧
          eval x (X i + C a * X j - C b) ≠ 0) ∧
        ∃ Q, (Mathproof.Problem18FrobeniusComponentCollision20260930.geometricIdeal (K := E) (L := E)
          {g | g ∈ fs.map (MvPolynomial.map (algebraMap K E)) ++ [X i + C a * X j - C b]}).minimalPrimes
            = {Q} := by
  rw [geometricIdeal_self]
  change (sectionF n d i j).Holds (Int.castRingHom E) (secEnv n d fs a b) ↔ _
  rw [sectionF, holds_and, holds_offF n d fs h, holds_oneCompF n d fs h]
  rfl

end Semantics

end Mathproof.Problem18SectionTemplate20261001
end

-- Module 1216/1686: Mathproof.Meta.Problem18SemilinearTensorTwist20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Actual tensor and compositum automorphisms with a simultaneous base-field action. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace Mathproof.Problem18SemilinearTensorTwist20260930
open Problem18ConstantFieldDegree20260930 Problem18ConstantTensorTwist20260930

section Rings
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

variable {B : Type*} [CommRing B] [Algebra R B]

end Rings

variable (k R F E : Type*) [Field k] [Field R] [Field F] [Field E]
  [Algebra k R] [Algebra k F] [Algebra k E] [Algebra R F] [Algebra R E]
  [IsScalarTower k R F] [IsScalarTower k R E]
  (α : R ≃ₐ[k] R) (σ : F ≃ₐ[k] F) (τ : E ≃ₐ[k] E)
  (hσ : ∀ c : R, σ (algebraMap R F c) = algebraMap R F (α c))
  (hτ : ∀ c : R, τ (algebraMap R E c) = algebraMap R E (α c))

variable (L : Type*) [Field L] [Algebra k L] [Algebra R L] [Algebra F L] [Algebra E L]
  [IsScalarTower k R L] [IsScalarTower k F L] [IsScalarTower k E L]
  [IsScalarTower R F L] [IsScalarTower R E L]
  [FiniteDimensional R E] [Algebra.IsSeparable R E] [FunctionField.IsFullConstantField R F]
  (hgen : constantCompositum F E L = ⊤)

end Mathproof.Problem18SemilinearTensorTwist20260930
end
end

-- Module 1217/1686: Mathproof.Meta.Problem18ArithmeticFrobeniusDescent20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Arithmetic Frobenius descent without assuming the covering field is geometrically connected. -/
noncomputable section
namespace Mathproof.Problem18ArithmeticFrobeniusDescent20260930
open Module IntermediateField Problem18ConstantFieldDegree20260930
  Problem18FixedConstantDescent20260930 Problem18FrobeniusTwistField20260930
  Problem18ConstantExtensionExact20260930 Problem18SemilinearTensorTwist20260930

variable (k E L : Type*) [Field k] [Field E] [Field L]
  [Fintype k] [Finite E] [Algebra k E] [Algebra k L] [Algebra E L]
  [IsScalarTower k E L] [FunctionField.IsFullConstantField E L]
  (θ : L ≃ₐ[k] L)

/-- The actual fixed field of the arithmetic Frobenius lift. -/
def arithmeticFixedField : IntermediateField k L :=
  fixedIntermediate k L (Subgroup.zpowers θ)

/-- Its constants are exactly k because the lift restricts to Frobenius on E. -/
theorem arithmeticFixedField_full_constants
    (hθ : ∀ c : E, θ (algebraMap E L c) =
      algebraMap E L (FiniteField.frobeniusAlgEquivOfAlgebraic k E c)) :
    FunctionField.IsFullConstantField k (arithmeticFixedField k L θ) := by
  constructor
  intro x hx
  have hxL : IsAlgebraic k (x : L) :=
    (isAlgebraic_iff_isIntegral.mp hx).map (arithmeticFixedField k L θ).val |>.isAlgebraic
  obtain ⟨c,hc⟩ := FunctionField.IsFullConstantField.algebraic_mem (x : L) (hxL.tower_top E)
  have hfix : θ (x : L) = x := x.property ⟨θ,Subgroup.mem_zpowers θ⟩
  have hcfix : FiniteField.frobeniusAlgEquivOfAlgebraic k E c = c := by
    apply (algebraMap E L).injective
    rw [← hθ, ← hc, hfix]
  obtain ⟨a,ha⟩ := frobenius_fixed_mem_range k E c hcfix
  refine ⟨a,?_⟩
  apply Subtype.ext
  change (x : L) = algebraMap k L a
  rw [hc, ← ha, IsScalarTower.algebraMap_apply k E L]

/-- The finite cyclic descent degree is computed by the actual lift's order. -/
theorem arithmeticFixedField_finrank (ho : orderOf θ = finrank k E) :
    finrank (arithmeticFixedField k L θ) L = finrank k E := by
  have hf : IsOfFinOrder θ := orderOf_pos_iff.mp (ho.symm ▸ finrank_pos)
  letI : Fintype (Subgroup.zpowers θ) := Fintype.ofEquiv _ (finEquivZPowers hf)
  rw [arithmeticFixedField, fixedIntermediate_finrank, ← Nat.card_eq_fintype_card]
  exact (Nat.card_zpowers θ).trans ho

/-- Extending the descended constants reconstructs the given covering field. -/
theorem arithmeticFixedField_compositum
    (hθ : ∀ c : E, θ (algebraMap E L c) =
      algebraMap E L (FiniteField.frobeniusAlgEquivOfAlgebraic k E c))
    (ho : orderOf θ = finrank k E) :
    constantCompositum (arithmeticFixedField k L θ) E L = ⊤ := by
  letI := arithmeticFixedField_full_constants k E L θ hθ
  have hd := arithmeticFixedField_finrank k E L θ ho
  letI : FiniteDimensional (arithmeticFixedField k L θ) L :=
    Module.finite_of_finrank_pos (hd.symm ▸ finrank_pos)
  apply IntermediateField.eq_of_le_of_finrank_eq le_top
  rw [IntermediateField.finrank_top', full_constant_extension_degree k
    (arithmeticFixedField k L θ) E L, hd]

section Semilinear
variable (R F : Type*) [Field R] [Field F] [Finite R]
  [Algebra k R] [Algebra k F] [Algebra R F] [Algebra R E] [Algebra R L] [Algebra F L]
  [IsScalarTower k R F] [IsScalarTower k R E] [IsScalarTower k R L]
  [IsScalarTower k F L] [IsScalarTower R F L] [IsScalarTower R E L]
  [FunctionField.IsFullConstantField R F]
  (α : R ≃ₐ[k] R) (σ : F ≃ₐ[k] F)
  (hσ : ∀ c : R, σ (algebraMap R F c) = algebraMap R F (α c))
  (hτ : ∀ c : R, FiniteField.frobeniusAlgEquivOfAlgebraic k E (algebraMap R E c) =
    algebraMap R E (α c))
  (hgen : constantCompositum F E L = ⊤)

end Semilinear
end Mathproof.Problem18ArithmeticFrobeniusDescent20260930
end
end

-- Module 1223/1686: Mathproof.Meta.Problem18PoleSpaceConstantDescent20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Bounded-pole spaces under actual finite extension of constants. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18PoleSpaceConstantDescent20260930
open FunctionField Module
open Problem18NormalBasisPoleDescent20260930 Problem18TracePoleDescent20260930
  Problem18ConstantFieldDegree20260930 Problem18PlaceRestriction20260930
  Problem18RationalPlaceDescent20260930

variable (k F : Type*) [Field k] [Field F] [Algebra k F]

/-- Intrinsic bounded-pole functions form a genuine vector subspace. -/
def poleSpace (x : F) (r : Nat) : Submodule k F where
  carrier := {f | PoleBound k F x r f}
  zero_mem' := by intro P; simp
  add_mem' hf hg P := (P.valuation.map_add _ _).trans (max_le (hf P) (hg P))
  smul_mem' c f hf P := by
    rw [Algebra.smul_def, map_mul]
    calc
      _ ≤ 1*P.valuation f := mul_le_mul'
        (Valuation.IsTrivialOn.valuation_algebraMap_le_one P.valuation c) le_rfl
      _ = P.valuation f := one_mul _
      _ ≤ _ := hf P

@[simp] theorem mem_poleSpace (x : F) (r : Nat) (f : F) :
    f ∈ poleSpace k F x r ↔ PoleBound k F x r f := Iff.rfl

variable (L : Type*) [Field L] [Algebra k L] [Algebra F L] [IsScalarTower k F L]
  [FiniteDimensional F L]

/-- Pulling back valuations proves pole preservation on actual field extension. -/
theorem poleBound_algebraMap (x f : F) (r : Nat) (hf : PoleBound k F x r f) :
    PoleBound k L (algebraMap F L x) r (algebraMap F L f) := by
  intro Q
  let v := Q.valuation.comap (algebraMap F L)
  letI : v.IsNontrivial := valuation_comap_nontrivial (F := F) Q.valuation
  letI : v.IsTrivialOn k := ⟨fun c hc => by
    change Q.valuation (algebraMap F L (algebraMap k F c)) = 1
    rw [← IsScalarTower.algebraMap_apply k F L]
    exact Valuation.IsTrivialOn.eq_one c hc⟩
  have h := poleBound_valuation hf v
  simpa only [v, Valuation.comap_apply, map_pow] using h

variable (E : Type*) [Field E] [Finite E] [Algebra k E] [Algebra E L]
  [IsScalarTower k E L]

/-- Finite constants do not change the underlying intrinsic pole comparisons. -/
theorem poleBound_constants_iff (x f : L) (r : Nat) :
    PoleBound k L x r f ↔ PoleBound E L x r f := by
  constructor
  · intro h Q
    exact h (forgetConstants k E L Q)
  · intro h Q
    exact poleBound_valuation h Q.valuation

variable [FunctionField.IsFullConstantField k F] [IsGalois F L]

/-- The whole upstairs pole space is the scalar span of the actual downstairs space.
Trace-dual coordinates give the reverse containment, including in modular characteristic. -/
theorem poleSpace_eq_span (hgen : constantCompositum F E L = ⊤) (x : F) (r : Nat) :
    poleSpace E L (algebraMap F L x) r =
      Submodule.span E (Set.range (fun f : poleSpace k F x r => algebraMap F L (f : F))) := by
  classical
  apply le_antisymm
  · intro f hf
    let b := Module.finBasis k E
    let B := extendedConstantBasis k F L E b hgen
    have hf' : PoleBound k L (algebraMap F L x) r f :=
      (poleBound_constants_iff k L E _ _ r).mpr hf
    have hcoef (i : Fin (finrank k E)) : PoleBound k F x r (B.repr f i) :=
      extended_repr_poleBound k F L E b hgen x r f hf' i
    rw [← B.sum_repr f]
    apply Submodule.sum_mem
    intro i hi
    rw [extendedConstantBasis_apply, Algebra.smul_def, mul_comm]
    rw [← Algebra.smul_def]
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨⟨B.repr f i, hcoef i⟩, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨f,rfl⟩
    exact (poleBound_constants_iff k L E _ _ r).mp
      (poleBound_algebraMap k F L x f r f.property)

/-- Actual downstairs basis vectors span the upstairs pole space over enlarged constants. -/
theorem poleSpace_finrank_le (hgen : constantCompositum F E L = ⊤) (x : F) (r : Nat)
    [FiniteDimensional k (poleSpace k F x r)] :
    finrank E (poleSpace E L (algebraMap F L x) r) ≤ finrank k (poleSpace k F x r) := by
  classical
  let W := poleSpace k F x r
  let b := Module.finBasis k W
  let φ : W →ₗ[k] L := (IsScalarTower.toAlgHom k F L).toLinearMap.comp W.subtype
  let U := Submodule.span E (Set.range fun i => φ (b i))
  have hspan : Submodule.span E (Set.range φ) = U := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨w,rfl⟩
      rw [← b.sum_repr w, map_sum]
      apply Submodule.sum_mem
      intro i hi
      rw [map_smul]
      exact (U.restrictScalars k).smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)
    · apply Submodule.span_mono
      rintro _ ⟨i,rfl⟩
      exact ⟨b i,rfl⟩
  rw [poleSpace_eq_span k F L E hgen x r]
  change finrank E (Submodule.span E (Set.range φ)) ≤ finrank k W
  rw [hspan]
  simpa only [U, Set.finrank, Fintype.card_fin] using (finrank_range_le_card (R := E) (fun i => φ (b i)))

end Mathproof.Problem18PoleSpaceConstantDescent20260930
end
end

-- Module 1224/1686: Mathproof.Meta.Problem18ConstantDescentGenus20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Genus comparison for genuine constant-field descent, including semilinear twists. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Polynomial RatFunc
attribute [local instance] Polynomial.algebra
namespace Mathproof.Problem18ConstantDescentGenus20260930
open Module FunctionField FunctionField.Chart
open Problem18PoleSpaceConstantDescent20260930 Problem18TwistGenus20260930
  Problem18ConstantFieldDegree20260930 Problem18ConstantExtensionExact20260930

section PoleModel
variable (k F : Type*) [Field k] [Field F]
  [Algebra k F] [Algebra k[X] F] [Algebra k⟮X⟯ F] [IsScalarTower k k[X] F]
  [IsScalarTower k[X] k⟮X⟯ F] [_root_.FunctionField k F]
  [Algebra.IsSeparable k⟮X⟯ F]

/-- Identification with the actual finite-dimensional Riemann--Roch space. -/
theorem poleSpace_eq_RRspace (x : F) (hx : x ≠ 0) (r : Nat) :
    poleSpace k F x r = RRspace k F (r • polarDivisor k F x) := by
  ext f
  exact (mem_RRspace_poles_iff k F hx r f).symm
end PoleModel

variable (k F E L : Type*) [Field k] [Field F] [Field E] [Field L]
  [Fintype k] [Finite E] [Algebra k F] [Algebra k E] [Algebra k L]
  [Algebra F L] [Algebra E L] [IsScalarTower k F L] [IsScalarTower k E L]
  [FiniteDimensional F L] [IsGalois F L] [FunctionField.IsFullConstantField k F]
  [Algebra k[X] F] [Algebra k⟮X⟯ F] [IsScalarTower k k[X] F]
  [IsScalarTower k[X] k⟮X⟯ F] [_root_.FunctionField k F]
  [Algebra.IsSeparable k⟮X⟯ F]
  [Algebra E[X] L] [Algebra E⟮X⟯ L] [IsScalarTower E E[X] L]
  [IsScalarTower E[X] E⟮X⟯ L] [_root_.FunctionField E L]
  [Algebra.IsSeparable E⟮X⟯ L]
  [Algebra k⟮X⟯ L] [IsScalarTower k⟮X⟯ F L] [hRatTower : @IsScalarTower k⟮X⟯ E⟮X⟯ L
    (inferInstance : Algebra k⟮X⟯ E⟮X⟯).toSMul _ _]

include hRatTower in
/-- The function-field degree survives actual constant extension. -/
theorem functionField_finrank_eq (hgen : constantCompositum F E L = ⊤) :
    finrank E⟮X⟯ L = finrank k⟮X⟯ F := by
  have hF := full_constant_extension_degree k F E L
  rw [hgen, IntermediateField.finrank_top'] at hF
  have hE := RatFunc.finrank_ratFunc_ratFunc k E
  letI : FiniteDimensional k⟮X⟯ E⟮X⟯ := Module.finite_of_finrank_pos (hE.symm ▸ finrank_pos)
  have hf := finrank_mul_finrank k⟮X⟯ F L
  have he := @finrank_mul_finrank k⟮X⟯ E⟮X⟯ L _ _ _ _ _ _ hRatTower _ _ _ _
  rw [hF] at hf
  rw [hE] at he
  apply Nat.eq_of_mul_eq_mul_left (finrank_pos (R := k) (M := E))
  exact he.trans (hf.symm.trans (Nat.mul_comm _ _))

/-- Trace coordinates compare actual Riemann--Roch dimensions across constants. -/
theorem ell_extension_le (hgen : constantCompositum F E L = ⊤) (hx : algebraMap F L (XK k F) = XK E L) (r : Nat) :
    ell E L (r • polarDivisor E L (XK E L)) ≤
      ell k F (r • polarDivisor k F (XK k F)) := by
  letI : FiniteDimensional k (poleSpace k F (XK k F) r) := by
    rw [poleSpace_eq_RRspace k F _ (XK_ne_zero k F) r]
    infer_instance
  have h := poleSpace_finrank_le k F L E hgen (XK k F) r
  rw [hx, poleSpace_eq_RRspace E L _ (XK_ne_zero E L) r,
    poleSpace_eq_RRspace k F _ (XK_ne_zero k F) r] at h
  exact h

include hRatTower in
/-- Actual descent cannot increase genus; no presumed genus-invariance theorem is used. -/
theorem genus_descent_le (hgen : constantCompositum F E L = ⊤) (hx : algebraMap F L (XK k F) = XK E L) :
    letI := full_constant_extension_exact k F E L hgen
    genus k F ≤ genus E L := by
  letI := full_constant_extension_exact k F E L hgen
  have hd := functionField_finrank_eq k F E L hgen
  have hdegF (r : Nat) : deg k F (r • polarDivisor k F (XK k F)) =
      (r : ℤ)*finrank k⟮X⟯ F := by rw [deg_nsmul, deg_polarX_eq_finrank]
  have hdegL (r : Nat) : deg E L (r • polarDivisor E L (XK E L)) =
      (r : ℤ)*finrank k⟮X⟯ F := by rw [deg_nsmul, deg_polarX_eq_finrank, hd]
  have hg : (genus k F : ℤ) ≤ genus E L := by
    apply genus_le_of_family k F (polarDivisor k F (XK k F)) 0
    · intro r
      have he := ell_extension_le k F E L hgen hx r
      have heZ : (ell E L (r • polarDivisor E L (XK E L)) : ℤ) ≤
          ell k F (r • polarDivisor k F (XK k F)) := by exact_mod_cast he
      have hb := riemann_ineq E L (r • polarDivisor E L (XK E L))
      simp only [zero_add, defect]
      rw [hdegF]
      rw [hdegL] at hb
      omega
    · intro m
      let r := (m+genus E L).toNat
      refine ⟨r,?_⟩
      have he := ell_extension_le k F E L hgen hx r
      have heZ : (ell E L (r • polarDivisor E L (XK E L)) : ℤ) ≤
          ell k F (r • polarDivisor k F (XK k F)) := by exact_mod_cast he
      have hb := riemann_ineq E L (r • polarDivisor E L (XK E L))
      rw [hdegL] at hb
      have hn : (1 : ℤ) ≤ finrank k⟮X⟯ F := by exact_mod_cast
        (finrank_pos (R := k⟮X⟯) (M := F))
      have hr : m+genus E L ≤ (r : ℤ) := Int.self_le_toNat _
      have hr0 : (0 : ℤ) ≤ r := Int.natCast_nonneg _
      simp only [zero_add]
      nlinarith
  exact_mod_cast hg

end Mathproof.Problem18ConstantDescentGenus20260930
end
end

-- Module 1225/1686: Mathproof.Meta.Problem18ArithmeticTwistChart20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Separating charts on actual arithmetic Frobenius fixed fields. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18ArithmeticTwistChart20260930
open Module IntermediateField FunctionField FunctionField.Chart
open Problem18ArithmeticFrobeniusDescent20260930 Problem18ConstantDescentGenus20260930
  Problem18ConstantFieldDegree20260930 Problem18ConstantExtensionExact20260930
open scoped Polynomial RatFunc
attribute [local instance] Polynomial.algebra

variable (k E L : Type*) [Field k] [Field E] [Field L]
  [Fintype k] [Finite E] [Algebra k E] [Algebra k L] [Algebra E L]
  [IsScalarTower k E L] [FunctionField.IsFullConstantField E L]
  [Algebra k⟮X⟯ L] [IsScalarTower k k⟮X⟯ L] [_root_.FunctionField k L]
  [Algebra.IsSeparable k⟮X⟯ L]
  (θ : L ≃ₐ[k] L)
  (hx : θ (algebraMap k⟮X⟯ L RatFunc.X) = algebraMap k⟮X⟯ L RatFunc.X)

include E hx in
/-- A lift fixing the separating coordinate fixes the entire rational-function field. -/
theorem rationalFunctions_mem_fixed (b : k⟮X⟯) :
    algebraMap k⟮X⟯ L b ∈ arithmeticFixedField k L θ := by
  let f := IsScalarTower.toAlgHom k k⟮X⟯ L
  have ht : (arithmeticFixedField k L θ).comap f = ⊤ := by
    apply top_unique
    rw [← RatFunc.adjoin_X]
    apply IntermediateField.adjoin_le_iff.mpr
    rintro x (rfl : x=RatFunc.X)
    change ∀ g : Subgroup.zpowers θ, g • (algebraMap k⟮X⟯ L RatFunc.X) =
      algebraMap k⟮X⟯ L RatFunc.X
    intro g
    exact (Subgroup.zpowers_le.mpr (show θ ∈
      MulAction.stabilizer (L ≃ₐ[k] L) (algebraMap k⟮X⟯ L RatFunc.X) from hx)) g.property
  change b ∈ (arithmeticFixedField k L θ).comap f
  rw [ht]
  trivial

/-- The canonical rational-function chart of the fixed field. -/
def arithmeticRatFuncHom : k⟮X⟯ →ₐ[k] arithmeticFixedField k L θ :=
  (IsScalarTower.toAlgHom k k⟮X⟯ L).codRestrict _ (rationalFunctions_mem_fixed k E L θ hx)

def arithmeticRatFuncAlgebra : Algebra k⟮X⟯ (arithmeticFixedField k L θ) :=
  (arithmeticRatFuncHom k E L θ hx).toRingHom.toAlgebra

def arithmeticPolyAlgebra : Algebra k[X] (arithmeticFixedField k L θ) :=
  ((arithmeticRatFuncHom k E L θ hx).comp
    (IsScalarTower.toAlgHom k k[X] k⟮X⟯)).toRingHom.toAlgebra

/-- Finiteness and separability of the chart follow from the actual surrounding field. -/
theorem arithmeticChart_finite_separable :
    letI := arithmeticRatFuncAlgebra k E L θ hx
    _root_.FunctionField k (arithmeticFixedField k L θ) ∧
      Algebra.IsSeparable k⟮X⟯ (arithmeticFixedField k L θ) := by
  letI := arithmeticRatFuncAlgebra k E L θ hx
  letI : IsScalarTower k⟮X⟯ (arithmeticFixedField k L θ) L :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  constructor
  · exact FiniteDimensional.of_injective
      (IsScalarTower.toAlgHom k⟮X⟯ (arithmeticFixedField k L θ) L).toLinearMap
      (algebraMap (arithmeticFixedField k L θ) L).injective
  · exact Algebra.isSeparable_tower_bot_of_isSeparable k⟮X⟯ (arithmeticFixedField k L θ) L

variable (hθ : ∀ c : E, θ (algebraMap E L c) =
  algebraMap E L (FiniteField.frobeniusAlgEquivOfAlgebraic k E c))

/-- Genus in this constructed chart; the full-constants proof is supplied by Frobenius descent. -/
def arithmeticGenus : Nat := by
  letI := arithmeticRatFuncAlgebra k E L θ hx
  letI := arithmeticPolyAlgebra k E L θ hx
  letI : IsScalarTower k k[X] (arithmeticFixedField k L θ) :=
    IsScalarTower.of_algHom ((arithmeticRatFuncHom k E L θ hx).comp
      (IsScalarTower.toAlgHom k k[X] k⟮X⟯))
  letI : IsScalarTower k[X] k⟮X⟯ (arithmeticFixedField k L θ) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI := (arithmeticChart_finite_separable k E L θ hx).1
  letI := (arithmeticChart_finite_separable k E L θ hx).2
  letI := arithmeticFixedField_full_constants k E L θ hθ
  exact genus k (arithmeticFixedField k L θ)

variable [Algebra E[X] L] [Algebra E⟮X⟯ L] [IsScalarTower E E[X] L]
  [IsScalarTower E[X] E⟮X⟯ L] [_root_.FunctionField E L]
  [Algebra.IsSeparable E⟮X⟯ L]
  [hRatTower : @IsScalarTower k⟮X⟯ E⟮X⟯ L
    (inferInstance : Algebra k⟮X⟯ E⟮X⟯).toSMul _ _]

include hRatTower in
/-- The descended genus is bounded by the actual extended cover's genus. -/
theorem arithmeticGenus_le (ho : orderOf θ = finrank k E)
    (hX : algebraMap k⟮X⟯ L RatFunc.X = XK E L) :
    arithmeticGenus k E L θ hx hθ ≤ genus E L := by
  let H := arithmeticFixedField k L θ
  let G := Subgroup.zpowers θ
  have hf : IsOfFinOrder θ := orderOf_pos_iff.mp (ho.symm ▸ finrank_pos)
  letI : Fintype G := Fintype.ofEquiv _ (finEquivZPowers hf)
  letI : IsGalois H L := inferInstanceAs (IsGalois (FixedPoints.subfield G L) L)
  have hd := arithmeticFixedField_finrank k E L θ ho
  letI : FiniteDimensional H L := Module.finite_of_finrank_pos (hd.symm ▸ finrank_pos)
  letI := arithmeticRatFuncAlgebra k E L θ hx
  letI := arithmeticPolyAlgebra k E L θ hx
  letI : IsScalarTower k k[X] H :=
    IsScalarTower.of_algHom ((arithmeticRatFuncHom k E L θ hx).comp
      (IsScalarTower.toAlgHom k k[X] k⟮X⟯))
  letI : IsScalarTower k[X] k⟮X⟯ H := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower k⟮X⟯ H L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI := (arithmeticChart_finite_separable k E L θ hx).1
  letI := (arithmeticChart_finite_separable k E L θ hx).2
  letI := arithmeticFixedField_full_constants k E L θ hθ
  have hgen := arithmeticFixedField_compositum k E L θ hθ ho
  change genus k H ≤ genus E L
  exact genus_descent_le k H E L hgen hX

end Mathproof.Problem18ArithmeticTwistChart20260930
end
end

-- Module 1226/1686: Mathproof.Meta.Problem18TwistChart20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Canonical separating charts on the actual Frobenius twist. -/
noncomputable section
namespace Mathproof.Problem18TwistChart20260930
open FunctionField FunctionField.Chart Module IntermediateField
open Problem18NormalBasisPoleDescent20260930 Problem18FrobeniusTwistField20260930
  Problem18ConstantFieldDegree20260930 Problem18TwistGenus20260930
open scoped Polynomial RatFunc

variable (k E F L : Type*) [Field k] [Field E] [Field F] [Field L]
  [Fintype k] [Finite E] [Algebra k E] [Algebra k F] [Algebra k L]
  [Algebra F L] [Algebra E L] [IsScalarTower k F L] [IsScalarTower k E L]
  [FunctionField.IsFullConstantField k F]
  [Algebra k[X] F] [Algebra k⟮X⟯ F] [IsScalarTower k k[X] F]
  [IsScalarTower k[X] k⟮X⟯ F] [_root_.FunctionField k F]
  [Algebra.IsSeparable k⟮X⟯ F]
  [Algebra k⟮X⟯ L] [IsScalarTower k⟮X⟯ F L]
variable (hgen : constantCompositum F E L = ⊤) (σ : F ≃ₐ[k] F)

end Mathproof.Problem18TwistChart20260930
end
end

-- Module 1230/1686: Mathproof.Meta.Problem18RationalPlaceFrobenius20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Polynomial RatFunc WithZero
namespace Mathproof.Problem18RationalPlaceFrobenius20260930
open IsDedekindDomain

/-- Frobenius vanishes in the actual residue field of a discrete place. -/
theorem residue_frobenius_lt_one {R L : Type*} [CommRing R] [IsDedekindDomain R]
    [Field L] [Algebra R L] [IsFractionRing R L]
    (v : HeightOneSpectrum R) [Fintype v.asIdeal.ResidueField]
    (x : L) (hx : v.valuation L x ≤ 1) :
    v.valuation L (x ^ Fintype.card v.asIdeal.ResidueField - x) < 1 := by
  let z : HeightOneSpectrum.valuationSubringAtPrime L v := ⟨x,by
    rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
    exact hx⟩
  have h : HeightOneSpectrum.residueHom (K := L) v
      (z ^ Fintype.card v.asIdeal.ResidueField-z) = 0 := by
    rw [map_sub,map_pow,FiniteField.pow_card,sub_self]
  exact (HeightOneSpectrum.residueHom_eq_zero_iff v _).mp h

open FunctionField.Chart
variable (k K : Type*) [Field k] [Field K]
variable [Algebra k K] [Algebra k[X] K] [Algebra k⟮X⟯ K] [IsScalarTower k k[X] K]
  [IsScalarTower k[X] k⟮X⟯ K] [_root_.FunctionField k K]
  [Algebra.IsSeparable k⟮X⟯ K]

/-- At every actual coordinate place, its residue degree determines the Frobenius power. -/
theorem place_frobenius_lt_one [Fintype k] (v : PlaceA k K)
    (x : K) (hx : placeValuation k K v x ≤ 1) :
    placeValuation k K v (x ^ (Fintype.card k ^ placeDegree k K v) - x) < 1 := by
  classical
  rcases v with v | v
  · let e := finiteResidueFieldEquiv k K v
    letI : Module.Finite k v.asIdeal.ResidueField := Module.Finite.equiv e
    letI : Finite v.asIdeal.ResidueField :=
      Finite.of_equiv _ (Module.finBasis k v.asIdeal.ResidueField).equivFun.symm.toEquiv
    letI : Fintype v.asIdeal.ResidueField := Fintype.ofFinite _
    have hd : Module.finrank k v.asIdeal.ResidueField = placeDegree k K (Sum.inl v) :=
      e.finrank_eq.symm
    have hc : Fintype.card v.asIdeal.ResidueField = Fintype.card k ^ placeDegree k K (Sum.inl v) := by
      rw [Module.card_eq_pow_finrank (K := k),hd]
    simpa only [hc,placeValuation] using residue_frobenius_lt_one v x hx
  · let e := infiniteResidueFieldEquiv k K v
    letI : Module.Finite k v.asIdeal.ResidueField := Module.Finite.equiv e
    letI : Finite v.asIdeal.ResidueField :=
      Finite.of_equiv _ (Module.finBasis k v.asIdeal.ResidueField).equivFun.symm.toEquiv
    letI : Fintype v.asIdeal.ResidueField := Fintype.ofFinite _
    have hd : Module.finrank k v.asIdeal.ResidueField = placeDegree k K (Sum.inr v) :=
      e.finrank_eq.symm
    have hc : Fintype.card v.asIdeal.ResidueField = Fintype.card k ^ placeDegree k K (Sum.inr v) := by
      rw [Module.card_eq_pow_finrank (K := k),hd]
    simpa only [hc,placeValuation] using residue_frobenius_lt_one v x hx

/-- This uses residue degree one, rather than assuming an evaluation map to the constant field. -/
theorem rational_place_frobenius_lt_one [Fintype k] (v : PlaceA k K)
    (hv : placeDegree k K v = 1) (x : K) (hx : placeValuation k K v x ≤ 1) :
    placeValuation k K v (x ^ Fintype.card k - x) < 1 := by
  simpa only [hv,pow_one] using place_frobenius_lt_one k K v x hx

/-- Product-formula zero counting, with every point represented by its actual place. -/
theorem rational_zero_count_le (v : PlaceA k K) (hv : placeDegree k K v = 1)
    (B t : Nat) (x : K) (hx0 : x ≠ 0)
    (hx : x ∈ RRspace k K (Finsupp.single v (B : ℤ)))
    (T : Finset (PlaceA k K)) (hTv : v ∉ T)
    (hdeg : ∀ w ∈ T, placeDegree k K w = 1)
    (hzero : ∀ w ∈ T, placeValuation k K w x ≤ WithZero.exp (-(t : ℤ))) :
    T.card*t ≤ B := by
  classical
  by_cases ht : t = 0
  · simp [ht]
  let u : Kˣ := Units.mk0 x hx0
  let P := principalDivisorA k K (Additive.ofMul u)
  let D := P + Finsupp.single v (B : ℤ)
  have hval (w : PlaceA k K) : placeValuation k K w x = WithZero.exp (-P w) :=
    placeValuation_eq_exp_neg_principalDivisor k K (Additive.ofMul u) w
  have hD : 0 ≤ D := by
    intro w
    have h := hx w
    rw [hval] at h
    have hh := WithZero.exp_le_exp.mp h
    change 0 ≤ P w + Finsupp.single v (B : ℤ) w
    omega
  have hDt (w : PlaceA k K) (hw : w ∈ T) : (t : ℤ) ≤ D w := by
    have hwv : w ≠ v := fun he => hTv (he ▸ hw)
    have h := hzero w hw
    rw [hval] at h
    have hh := WithZero.exp_le_exp.mp h
    change (t : ℤ) ≤ P w + Finsupp.single v (B : ℤ) w
    rw [Finsupp.single_eq_of_ne hwv,add_zero]
    omega
  have hsub : T ⊆ D.support := by
    intro w hw
    apply Finsupp.mem_support_iff.mpr
    have h := hDt w hw
    have ht0 : (0 : ℤ) < t := by exact_mod_cast Nat.pos_of_ne_zero ht
    omega
  have hsum : (T.card : ℤ)*t ≤ deg k K D := by
    calc
      (T.card : ℤ)*t = ∑ w ∈ T, (t : ℤ) := by simp
      _ ≤ ∑ w ∈ T, D w * placeDegree k K w := by
        apply Finset.sum_le_sum
        intro w hw
        simpa only [hdeg w hw,Nat.cast_one,mul_one] using hDt w hw
      _ ≤ ∑ w ∈ D.support, D w * placeDegree k K w := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro w hw hnot
        exact mul_nonneg (hD w) (Int.natCast_nonneg _)
      _ = deg k K D := rfl
  have hDD : deg k K D = B := by
    rw [deg_add,deg_principalDivisorA_eq_zero,deg_single,hv,Nat.cast_one,mul_one,zero_add]
  rw [hDD] at hsum
  exact_mod_cast hsum

end Mathproof.Problem18RationalPlaceFrobenius20260930
end

-- Module 1231/1686: Mathproof.Meta.Problem18BombieriUpperBound20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Polynomial RatFunc WithZero
namespace Mathproof.Problem18BombieriUpperBound20260930
open FunctionField.Chart
open Mathproof.Problem18RiemannRochFrobenius20260930
open Mathproof.Problem18RationalPlaceFrobenius20260930
variable (k K : Type*) [Field k] [Field K]
variable [Algebra k K] [Algebra k[X] K] [Algebra k⟮X⟯ K] [IsScalarTower k k[X] K]
  [IsScalarTower k[X] k⟮X⟯ K] [_root_.FunctionField k K]
  [Algebra.IsSeparable k⟮X⟯ K] [FunctionField.IsFullConstantField k K]

theorem power_valuation_bound_of_lt_one (v : PlaceA k K) (z : K) (t : Nat)
    (ht : 0 < t) (hz : z^t ≠ 0) (hlt : placeValuation k K v (z^t) < 1) :
    placeValuation k K v (z^t) ≤ WithZero.exp (-(t : ℤ)) := by
  have hz0 : z ≠ 0 := by intro h; apply hz; simp [h,ht.ne']
  let u : Kˣ := Units.mk0 z hz0
  let d : ℤ := -(principalDivisorA k K (Additive.ofMul u)) v
  have he : placeValuation k K v z = WithZero.exp d :=
    placeValuation_eq_exp_neg_principalDivisor k K (Additive.ofMul u) v
  rw [map_pow,he,← WithZero.exp_nsmul,nsmul_eq_mul] at hlt ⊢
  rw [← WithZero.exp_zero] at hlt
  have hd := WithZero.exp_lt_exp.mp hlt
  have ht' : (0 : ℤ) < t := by exact_mod_cast ht
  have hdneg : d ≤ -1 := by nlinarith
  apply WithZero.exp_le_exp.mpr
  nlinarith

theorem graph_valuation_lt_one [Fintype k] {ι : Type*} [Fintype ι]
    (w : PlaceA k K) (hw : placeDegree k K w = 1) (a s : ι → K) (t : Nat)
    (ha : ∀ i, placeValuation k K w (a i) ≤ 1)
    (hs : ∀ i, placeValuation k K w (s i) ≤ 1)
    (hdiag : (∑ i, (a i)^t*s i) = 0) :
    placeValuation k K w (∑ i, (a i)^t*(s i)^Fintype.card k) < 1 := by
  have he : (∑ i, (a i)^t*(s i)^Fintype.card k) =
      ∑ i, (a i)^t*((s i)^Fintype.card k-s i) := by
    simp only [mul_sub,Finset.sum_sub_distrib,hdiag,sub_zero]
  rw [he]
  apply (placeValuation k K w).map_sum_lt' zero_lt_one
  intro i hi
  rw [map_mul,map_pow]
  have hpow : (placeValuation k K w (a i))^t ≤ 1 := by
    simpa using pow_le_pow_left' (ha i) t
  calc
    _ ≤ 1*placeValuation k K w ((s i)^Fintype.card k-s i) :=
      mul_le_mul_of_nonneg_right hpow zero_le
    _ < 1 := by simpa only [one_mul] using rational_place_frobenius_lt_one k K w hw (s i) (hs i)

/-- Explicit parameters satisfying the actual RR dimension inequality. -/
theorem bombieri_dimension_condition (v : PlaceA k K) (hv : placeDegree k K v = 1)
    (t : Nat) (ht : (genus k K+2)^2 < t) :
    ell k K (Finsupp.single v ((t*(t-1)+(t+2*genus k K+2) : Nat) : ℤ)) <
      ell k K (Finsupp.single v ((t-1 : Nat) : ℤ))*
        ell k K (Finsupp.single v ((t+2*genus k K+2 : Nat) : ℤ)) := by
  classical
  have ht1 : 1 ≤ t := by nlinarith
  have h1 := riemann_ineq k K (Finsupp.single v ((t-1 : Nat) : ℤ))
  have h2 := riemann_ineq k K (Finsupp.single v ((t+2*genus k K+2 : Nat) : ℤ))
  have hD : 0 ≤ Finsupp.single v ((t*(t-1)+(t+2*genus k K+2) : Nat) : ℤ) := by
    exact Finsupp.single_nonneg.mpr (Int.natCast_nonneg _)
  have h3 := ell_le_nonneg k K hD
  rw [deg_single,hv,Nat.cast_one,mul_one] at h1 h2 h3
  have hsub : ((t-1 : Nat) : ℤ) = (t : ℤ)-1 := by omega
  rw [hsub] at h1
  push_cast at h2 h3
  rw [hsub] at h3
  have htZ : ((genus k K : ℤ)+2)^2 < (t : ℤ) := by exact_mod_cast ht
  have hl1 : (t : ℤ)-genus k K ≤ ell k K (Finsupp.single v ((t-1 : Nat) : ℤ)) := by rw [hsub]; omega
  have hl2 : (t : ℤ)+genus k K+3 ≤
      ell k K (Finsupp.single v ((t+2*genus k K+2 : Nat) : ℤ)) := by
    push_cast
    omega
  have hp := mul_le_mul hl1 hl2 (by nlinarith : (0 : ℤ) ≤ (t : ℤ)+genus k K+3)
    (Int.natCast_nonneg (ell k K (Finsupp.single v ((t-1 : Nat) : ℤ))))
  have hlt : (ell k K (Finsupp.single v ((t*(t-1)+(t+2*genus k K+2) : Nat) : ℤ)) : ℤ) <
      (ell k K (Finsupp.single v ((t-1 : Nat) : ℤ)) : ℤ)*
        ell k K (Finsupp.single v ((t+2*genus k K+2 : Nat) : ℤ)) := by
    push_cast at hp ⊢
    rw [hsub] at hp ⊢
    nlinarith
  exact_mod_cast hlt

end Mathproof.Problem18BombieriUpperBound20260930
end

-- Module 1232/1686: Mathproof.Meta.Problem18GeneralBombieriUpper20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Bombieri's actual auxiliary bound for arbitrary factorizations q = p^r u. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Polynomial RatFunc WithZero
namespace Mathproof.Problem18GeneralBombieriUpper20260930
open FunctionField.Chart
open Problem18RiemannRochFrobenius20260930 Problem18RationalPlaceFrobenius20260930
open Problem18BombieriUpperBound20260930
variable (k K : Type*) [Field k] [Field K]
  [Algebra k K] [Algebra k[X] K] [Algebra k⟮X⟯ K] [IsScalarTower k k[X] K]
  [IsScalarTower k[X] k⟮X⟯ K] [_root_.FunctionField k K]
  [Algebra.IsSeparable k⟮X⟯ K] [FunctionField.IsFullConstantField k K]

/-- The graph has multiplicity p^r for every factorization q = p^r u. -/
theorem auxiliary_zero_multiplicity_factor [Fintype k]
    (p : Nat) [Fact p.Prime] [CharP K p] (r u : Nat)
    (hq : Fintype.card k = p^r*u)
    {ι : Type*} [Fintype ι] (w : PlaceA k K) (hw : placeDegree k K w = 1)
    (a s : ι → K) (ha : ∀ i, placeValuation k K w (a i) ≤ 1)
    (hs : ∀ i, placeValuation k K w (s i) ≤ 1)
    (hdiag : (∑ i, (a i)^(p^r)*s i) = 0)
    (hg : (∑ i, (a i)^(p^r)*(s i)^Fintype.card k) ≠ 0) :
    placeValuation k K w (∑ i, (a i)^(p^r)*(s i)^Fintype.card k) ≤
      WithZero.exp (-((p^r : Nat) : ℤ)) := by
  let z := ∑ i, a i*(s i)^u
  have he : z^(p^r) = ∑ i, (a i)^(p^r)*(s i)^Fintype.card k := by
    dsimp only [z]
    rw [sum_pow_char_pow]
    simp only [mul_pow, ← pow_mul, hq, Nat.mul_comm u (p^r)]
  have hlt := graph_valuation_lt_one k K w hw a s (p^r) ha hs hdiag
  rw [← he] at hg hlt ⊢
  exact power_valuation_bound_of_lt_one k K w z (p^r)
    (pow_pos (Fact.out : p.Prime).pos _) hg hlt

/-- Pole/zero counting for the actual constructed graph, with unequal factors. -/
theorem rational_place_card_le_of_dimension_factor [Fintype k]
    (p : Nat) [Fact p.Prime] [CharP K p] (r u m n : Nat)
    (hq : Fintype.card k = p^r*u) (hsmall : p^r*n < Fintype.card k)
    (T : Finset (PlaceA k K)) (hT : ∀ w ∈ T, placeDegree k K w = 1)
    (hdim : ∀ v ∈ T,
      ell k K (Finsupp.single v ((p^r*n+m : Nat) : ℤ)) <
        ell k K (Finsupp.single v (n : ℤ))*ell k K (Finsupp.single v (m : ℤ))) :
    T.card ≤ 1+n+u*m := by
  classical
  by_cases hne : T.Nonempty
  · obtain ⟨v,hvT⟩ := hne
    obtain ⟨S,a,hS,hspan,hdiag,hg,hgmem⟩ :=
      exists_frobenius_auxiliary k K p v (hT v hvT) m n r (Fintype.card k) hsmall (hdim v hvT)
    let g := ∑ i : S, (a i : K)^(p^r)*(i : K)^Fintype.card k
    have hzeros : ∀ w ∈ T.erase v, placeValuation k K w g ≤ WithZero.exp (-((p^r : Nat) : ℤ)) := by
      intro w hw
      have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
      apply auxiliary_zero_multiplicity_factor k K p r u hq w (hT w (Finset.mem_erase.mp hw).2)
        (fun i : S => (a i : K)) (fun i : S => (i : K)) ?_ ?_ hdiag hg
      · intro i
        simpa only [Finsupp.single_eq_of_ne hwv,WithZero.exp_zero] using (a i).property w
      · intro i
        have hi : (i : K) ∈ RRspace k K (Finsupp.single v (m : ℤ)) := by
          rw [← hspan]
          exact Submodule.subset_span i.property
        simpa only [Finsupp.single_eq_of_ne hwv,WithZero.exp_zero] using hi w
    have hcount := rational_zero_count_le k K v (hT v hvT)
      (p^r*n+Fintype.card k*m) (p^r) g hg hgmem (T.erase v) (Finset.notMem_erase _ _)
      (fun w hw => hT w (Finset.mem_erase.mp hw).2) hzeros
    rw [hq] at hcount
    have hm : (T.erase v).card ≤ n+u*m := by
      exact Nat.le_of_mul_le_mul_right (c := p^r) (by nlinarith [hcount])
        (pow_pos (Fact.out : p.Prime).pos r)
    have he := Finset.card_erase_add_one hvT
    omega
  · have he : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simp [he]

/-- Explicit upper estimate without a square-field hypothesis or a rational-place premise. -/
theorem rational_place_card_le_factor [Fintype k]
    (p : Nat) [Fact p.Prime] [CharP K p] (r u : Nat)
    (hq : Fintype.card k = p^r*u) (hu : p^r ≤ u)
    (ht : (genus k K+2)^2 < p^r)
    (T : Finset (PlaceA k K)) (hT : ∀ w ∈ T, placeDegree k K w = 1) :
    T.card ≤ Fintype.card k+p^r+(2*genus k K+2)*u := by
  have ht1 : 1 ≤ p^r := by nlinarith
  have hs : p^r*(p^r-1) < Fintype.card k := by
    rw [hq]
    have he := Nat.sub_add_cancel ht1
    nlinarith [pow_pos (Fact.out : p.Prime).pos r]
  have h := rational_place_card_le_of_dimension_factor k K p r u
    (p^r+2*genus k K+2) (p^r-1) hq hs T hT
    (fun v hv => bombieri_dimension_condition k K v (hT v hv) (p^r) ht)
  have he : 1+(p^r-1)+u*(p^r+2*genus k K+2) =
      Fintype.card k+p^r+(2*genus k K+2)*u := by
    rw [hq]
    have he := Nat.sub_add_cancel ht1
    nlinarith
  exact he ▸ h

/-- Choosing adjacent p-powers covers every exponent, including odd ones. -/
theorem rational_place_card_le_prime_power [Fintype k]
    (p : Nat) [Fact p.Prime] [CharP K p] (a : Nat)
    (hq : Fintype.card k = p^a) (ht : (genus k K+2)^2 < p^(a/2))
    (T : Finset (PlaceA k K)) (hT : ∀ w ∈ T, placeDegree k K w = 1) :
    T.card ≤ Fintype.card k+(2*genus k K+3)*p^(a-a/2) := by
  have hsplit : Fintype.card k = p^(a/2)*p^(a-a/2) := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.div_le_self a 2), hq]
  have hpow : p^(a/2) ≤ p^(a-a/2) := by
    apply Nat.pow_le_pow_right (Fact.out : p.Prime).pos
    omega
  have h := rational_place_card_le_factor k K p (a/2) (p^(a-a/2)) hsplit hpow ht T hT
  nlinarith

end Mathproof.Problem18GeneralBombieriUpper20260930
end
end

-- Module 1233/1686: Mathproof.Meta.Problem18IntrinsicBombieriBound20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! The proved Bombieri bound applies to actual intrinsic rational places. -/
noncomputable section
open scoped Polynomial RatFunc
namespace Mathproof.Problem18IntrinsicBombieriBound20260930
open FunctionField.Chart
variable (k K : Type*) [Field k] [Field K]
  [Algebra k K] [Algebra k[X] K] [Algebra k⟮X⟯ K] [IsScalarTower k k[X] K]
  [IsScalarTower k[X] k⟮X⟯ K] [_root_.FunctionField k K]
  [Algebra.IsSeparable k⟮X⟯ K] [FunctionField.IsFullConstantField k K]

end Mathproof.Problem18IntrinsicBombieriBound20260930
end
end

-- Module 1234/1686: Mathproof.Meta.Problem18StablePlaceInjection20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Invariant places inject into places of the actual fixed field, by orbit products. -/
noncomputable section
namespace Mathproof.Problem18StablePlaceInjection20260930
open scoped WithZero
open Problem18PlaceRestriction20260930 Problem18FixedConstantDescent20260930

variable (k L G : Type*) [Field k] [Field L] [Group G] [Fintype G]
  [Algebra k L] [MulSemiringAction G L] [SMulCommClass G k L]

/-- Artin integrality supplies the algebraic extension required for actual restriction. -/
instance fixedIntermediate_isAlgebraic : Algebra.IsAlgebraic (fixedIntermediate k L G) L :=
  inferInstanceAs (Algebra.IsAlgebraic (FixedPoints.subfield G L) L)

/-- The product of all conjugates is an actual element of the fixed field. -/
def orbitNorm (x : L) : fixedIntermediate k L G :=
  ⟨∏ g : G, g • x, fun g => Finset.smul_prod_perm x g⟩

/-- An invariant valuation evaluates the orbit product as the group-cardinality power. -/
theorem orbitNorm_valuation (P : FunctionField.Place k L)
    (hP : ∀ (g : G) (x : L), P.valuation (g • x) = P.valuation x) (x : L) :
    P.valuation (orbitNorm k L G x : L) = (P.valuation x)^Fintype.card G := by
  change P.valuation (∏ g : G, g • x) = _
  simp only [map_prod, hP, Finset.prod_const, Finset.card_univ]

/-- Integrality of an element at an invariant place is completely recovered from its
orbit product at the restricted place. -/
theorem orbitNorm_mem_restriction_iff (P : FunctionField.Place k L)
    (hP : ∀ (g : G) (x : L), P.valuation (g • x) = P.valuation x) (x : L) :
    orbitNorm k L G x ∈ restrictPlace k (fixedIntermediate k L G) L P ↔ x ∈ P := by
  rw [mem_restrictPlace]
  change (orbitNorm k L G x : L) ∈ P.toValuationSubring ↔ x ∈ P.toValuationSubring
  rw [← P.valuationSubring_valuation]
  simp only [Valuation.mem_valuationSubring_iff, orbitNorm_valuation k L G P hP]
  exact pow_le_one_iff_of_nonneg zero_le Fintype.card_ne_zero

/-- Two invariant places with the same restriction are the same actual place. -/
theorem invariant_place_eq_of_restriction_eq (P Q : FunctionField.Place k L)
    (hP : ∀ (g : G) (x : L), P.valuation (g • x) = P.valuation x)
    (hQ : ∀ (g : G) (x : L), Q.valuation (g • x) = Q.valuation x)
    (h : restrictPlace k (fixedIntermediate k L G) L P =
      restrictPlace k (fixedIntermediate k L G) L Q) : P = Q := by
  apply FunctionField.Place.ext
  ext x
  change x ∈ P ↔ x ∈ Q
  rw [← orbitNorm_mem_restriction_iff k L G P hP,
    ← orbitNorm_mem_restriction_iff k L G Q hQ, h]

end Mathproof.Problem18StablePlaceInjection20260930
end
end

-- Module 1235/1686: Mathproof.Meta.Problem18GeneralTwistedPointUpper20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Uniform point bounds for the actual finite Frobenius twists. -/
noncomputable section
namespace Mathproof.Problem18GeneralTwistedPointUpper20260930
open FunctionField FunctionField.Chart Module IntermediateField
open Problem18PlaceRestriction20260930 Problem18FixedConstantDescent20260930
  Problem18FrobeniusTwistField20260930 Problem18ConstantFieldDegree20260930
  Problem18ConstantTensorTwist20260930 Problem18TwistChart20260930
  Problem18TwistGenus20260930 Problem18RationalPlaceDescent20260930
  Problem18StablePlaceInjection20260930 Problem18IntrinsicBombieriBound20260930
open scoped Polynomial RatFunc WithZero

section Intrinsic
variable (k K : Type*) [Field k] [Field K]
  [Algebra k K] [Algebra k[X] K] [Algebra k⟮X⟯ K] [IsScalarTower k k[X] K]
  [IsScalarTower k[X] k⟮X⟯ K] [_root_.FunctionField k K]
  [Algebra.IsSeparable k⟮X⟯ K] [FunctionField.IsFullConstantField k K]

/-- The arbitrary-exponent estimate for actual intrinsic places. -/
theorem intrinsic_rational_place_card_le_prime_power [Fintype k]
    (p : Nat) [Fact p.Prime] [CharP K p] (a : Nat)
    (hq : Fintype.card k = p^a) (ht : (genus k K+2)^2 < p^(a/2))
    (T : Finset (Place k K)) (hT : ∀ P ∈ T, P.degree = 1) :
    T.card ≤ Fintype.card k+(2*genus k K+3)*p^(a-a/2) := by
  classical
  let e := (FunctionField.chartToPlace k K).symm
  have h := Problem18GeneralBombieriUpper20260930.rational_place_card_le_prime_power k K p a
    hq ht (T.map e.toEmbedding) (by
      intro w hw
      obtain ⟨P,hP,rfl⟩ := Finset.mem_map.mp hw
      rw [FunctionField.placeDegree_eq]
      simpa [e] using hT P hP)
  simpa only [Finset.card_map] using h
end Intrinsic

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

/-- The genuine subgroup preserving a specified valuation. -/
def valuationPreservers (v : Valuation L ℤᵐ⁰) : Subgroup (L ≃ₐ[k] L) where
  carrier := {θ | ∀ x, v (θ x) = v x}
  one_mem' := by intro x; rfl
  mul_mem' {φ ψ} hφ hψ := by intro x; change v (φ (ψ x)) = v x; rw [hφ,hψ]
  inv_mem' {θ} hθ := by
    intro x
    have h := hθ (θ.symm x)
    rw [θ.apply_symm_apply] at h
    exact h.symm

theorem valuation_zpowers_invariant (v : Valuation L ℤᵐ⁰) (θ : L ≃ₐ[k] L)
    (hθ : ∀ x, v (θ x) = v x) (g : Subgroup.zpowers θ) (x : L) :
    v (g • x) = v x :=
  (Subgroup.zpowers_le.mpr (show θ ∈ valuationPreservers v from hθ)) g.property x

variable (k E F L : Type*) [Field k] [Field E] [Field F] [Field L]
  [Fintype k] [Finite E] [Algebra k E] [Algebra k F] [Algebra k L]
  [Algebra F L] [Algebra E L] [IsScalarTower k F L] [IsScalarTower k E L]
  [FunctionField.IsFullConstantField k F]
  [Algebra k[X] F] [Algebra k⟮X⟯ F] [IsScalarTower k k[X] F]
  [IsScalarTower k[X] k⟮X⟯ F] [_root_.FunctionField k F]
  [Algebra.IsSeparable k⟮X⟯ F]
  [Algebra k⟮X⟯ L] [IsScalarTower k⟮X⟯ F L]

end Mathproof.Problem18GeneralTwistedPointUpper20260930
end
end

-- Module 1236/1686: Mathproof.Meta.Problem18ArithmeticTwistedPointUpper20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Point upper bounds for actual arithmetic Frobenius coset twists. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18ArithmeticTwistedPointUpper20260930
open Module IntermediateField FunctionField FunctionField.Chart
open Problem18ArithmeticFrobeniusDescent20260930 Problem18ArithmeticTwistChart20260930
  Problem18GeneralTwistedPointUpper20260930 Problem18PlaceRestriction20260930
  Problem18RationalPlaceDescent20260930 Problem18StablePlaceInjection20260930
open scoped Polynomial RatFunc WithZero
attribute [local instance] Polynomial.algebra

variable (k E L : Type*) [Field k] [Field E] [Field L]
  [Fintype k] [Finite E] [Algebra k E] [Algebra k L] [Algebra E L]
  [IsScalarTower k E L] [FunctionField.IsFullConstantField E L]
  [Algebra k⟮X⟯ L] [IsScalarTower k k⟮X⟯ L] [_root_.FunctionField k L]
  [Algebra.IsSeparable k⟮X⟯ L]
  [Algebra E[X] L] [Algebra E⟮X⟯ L] [IsScalarTower E E[X] L]
  [IsScalarTower E[X] E⟮X⟯ L] [_root_.FunctionField E L]
  [Algebra.IsSeparable E⟮X⟯ L]
  [hRatTower : @IsScalarTower k⟮X⟯ E⟮X⟯ L
    (inferInstance : Algebra k⟮X⟯ E⟮X⟯).toSMul _ _]

include hRatTower in
/-- All actual arithmetic coset lifts obey a common upper bound from the extended cover's genus. -/
theorem arithmetic_invariant_rational_place_card_le (θ : L ≃ₐ[k] L)
    (hx : θ (algebraMap k⟮X⟯ L RatFunc.X) = algebraMap k⟮X⟯ L RatFunc.X)
    (hθ : ∀ c : E, θ (algebraMap E L c) =
      algebraMap E L (FiniteField.frobeniusAlgEquivOfAlgebraic k E c))
    (ho : orderOf θ = finrank k E)
    (hX : algebraMap k⟮X⟯ L RatFunc.X = XK E L)
    (p : Nat) [Fact p.Prime] [CharP L p] (a : Nat)
    (hq : Fintype.card k = p^a) (ht : (genus E L+2)^2 < p^(a/2))
    (T : Finset (Place E L))
    (hT : ∀ Q ∈ T, Q.degree=1 ∧ ∀ x, Q.valuation (θ x)=Q.valuation x) :
    T.card ≤ Fintype.card k+(2*genus E L+3)*p^(a-a/2) := by
  classical
  let H := arithmeticFixedField k L θ
  let G := Subgroup.zpowers θ
  have hf : IsOfFinOrder θ := orderOf_pos_iff.mp (ho.symm ▸ finrank_pos)
  letI : Fintype G := Fintype.ofEquiv _ (finEquivZPowers hf)
  letI : Algebra.IsAlgebraic H L :=
    inferInstanceAs (Algebra.IsAlgebraic (FixedPoints.subfield G L) L)
  letI := arithmeticRatFuncAlgebra k E L θ hx
  letI := arithmeticPolyAlgebra k E L θ hx
  letI : IsScalarTower k k[X] H :=
    IsScalarTower.of_algHom ((arithmeticRatFuncHom k E L θ hx).comp
      (IsScalarTower.toAlgHom k k[X] k⟮X⟯))
  letI : IsScalarTower k[X] k⟮X⟯ H := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower k⟮X⟯ H L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI := (arithmeticChart_finite_separable k E L θ hx).1
  letI := (arithmeticChart_finite_separable k E L θ hx).2
  letI := arithmeticFixedField_full_constants k E L θ hθ
  letI : CharP H p := (algebraMap H L).charP (algebraMap H L).injective p
  let ρ : Place E L → Place k H := fun Q => restrictPlace k H L (forgetConstants k E L Q)
  have hrat : ∀ Q ∈ T, (ρ Q).degree=1 := by
    intro Q hQ
    exact rational_restrict_of_frobenius k E L H θ
      (fun x => x.property ⟨θ,Subgroup.mem_zpowers θ⟩) hθ Q (hT Q hQ).1 (hT Q hQ).2
  have hinj : Set.InjOn ρ (↑T) := by
    intro P hP Q hQ heq
    have h := invariant_place_eq_of_restriction_eq k L G
      (forgetConstants k E L P) (forgetConstants k E L Q)
      (fun g x => valuation_zpowers_invariant P.valuation θ (hT P hP).2 g x)
      (fun g x => valuation_zpowers_invariant Q.valuation θ (hT Q hQ).2 g x) heq
    apply Place.ext
    exact congrArg (fun R : Place k L => R.toValuationSubring) h
  have hg : genus k H ≤ genus E L := arithmeticGenus_le k E L θ hx hθ ho hX
  have htH : (genus k H+2)^2 < p^(a/2) := by nlinarith
  have hb := intrinsic_rational_place_card_le_prime_power k H p a hq htH (T.image ρ) (by
    intro P hP
    obtain ⟨Q,hQ,rfl⟩ := Finset.mem_image.mp hP
    exact hrat Q hQ)
  rw [Finset.card_image_iff.mpr hinj] at hb
  apply hb.trans
  gcongr

end Mathproof.Problem18ArithmeticTwistedPointUpper20260930
end
end

-- Module 1237/1686: Mathproof.Meta.Problem18PlaceAutomorphism20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Actual automorphism pullback of intrinsic places and normalized invariance. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18PlaceAutomorphism20260930
open FunctionField Problem18PlaceRestriction20260930 MonoidWithZeroHom
open scoped WithZero
variable (k L : Type*) [Field k] [Field L] [Algebra k L]

/-- The intrinsic normalization is surjective onto the actual discrete value group. -/
theorem place_valuation_surjective (P : Place k L) : Function.Surjective P.valuation := by
  exact P.normalization.surjective.comp
    (ValueGroup₀.restrict₀_surjective (.ofClass P.toValuationSubring.valuation))

/-- Surjective integer-valued valuations have a unique normalization on each valuation ring. -/
theorem valuation_eq_of_surjective_isEquiv (v w : Valuation L ℤᵐ⁰)
    [v.IsNontrivial] [w.IsNontrivial]
    (hv : Function.Surjective v) (hw : Function.Surjective w) (h : v.IsEquiv w) : v=w := by
  let ev := Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt v
  let ew := Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt w
  have he : ev=h.orderMonoidIso₀.trans ew := orderMonoidIso_withZeroMulInt_unique _ _
  ext x
  calc
    v x = ev (v.restrict x) :=
      (Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt_restrict_apply_of_surjective hv x).symm
    _ = ew (w.restrict x) := by rw [he]; exact congrArg ew (h.orderMonoidIso₀_spec x)
    _ = w x :=
      Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt_restrict_apply_of_surjective hw x

/-- Pullback of an intrinsic place by a field automorphism normalizing constants. -/
def pullbackPlace (σ : L ≃+* L) (τ : k ≃+* k)
    (hστ : ∀ c, σ (algebraMap k L c)=algebraMap k L (τ c)) (P : Place k L) : Place k L := by
  let v := P.valuation.comap σ.toRingHom
  letI : v.IsNontrivial := by
    obtain ⟨x,hx,hv⟩ := Valuation.IsNontrivial.exists_lt_one (v:=P.valuation)
    refine ⟨σ.symm x,?_,?_⟩
    · change P.valuation (σ (σ.symm x))≠0
      simpa only [σ.apply_symm_apply] using (Valuation.ne_zero_iff P.valuation).mpr hx
    · change P.valuation (σ (σ.symm x))≠1
      simpa using hv.ne
  exact placeOfValuation k L v fun c => by
    change P.valuation (σ (algebraMap k L c))≤1
    rw [hστ]
    rw [← Valuation.mem_valuationSubring_iff,P.valuationSubring_valuation]
    exact P.triv_on_k (τ c)

@[simp] theorem mem_pullbackPlace (σ : L ≃+* L) (τ : k ≃+* k) (hστ) (P : Place k L) (x : L) :
    x∈pullbackPlace k L σ τ hστ P ↔ σ x∈P := by
  change P.valuation (σ x)≤1 ↔ σ x∈P
  rw [← Valuation.mem_valuationSubring_iff,P.valuationSubring_valuation]
  rfl

/-- Pullback is a genuine permutation, with inverse the actual inverse automorphism. -/
def placePullbackEquiv (σ : L ≃+* L) (τ : k ≃+* k)
    (hστ : ∀ c, σ (algebraMap k L c)=algebraMap k L (τ c)) : Place k L ≃ Place k L := by
  have hinv (c : k) : σ.symm (algebraMap k L c)=algebraMap k L (τ.symm c) := by
    apply σ.injective
    rw [σ.apply_symm_apply,hστ,τ.apply_symm_apply]
  exact
    { toFun := pullbackPlace k L σ τ hστ
      invFun := pullbackPlace k L σ.symm τ.symm hinv
      left_inv := fun P => by
        ext x
        change x∈pullbackPlace k L σ.symm τ.symm hinv (pullbackPlace k L σ τ hστ P) ↔ x∈P
        simp only [mem_pullbackPlace,σ.apply_symm_apply]
      right_inv := fun P => by
        ext x
        change x∈pullbackPlace k L σ τ hστ (pullbackPlace k L σ.symm τ.symm hinv P) ↔ x∈P
        simp only [mem_pullbackPlace,σ.symm_apply_apply] }

/-- A fixed intrinsic place has exactly invariant normalized valuation. -/
theorem pullback_eq_iff_valuation_invariant (σ : L ≃+* L) (τ : k ≃+* k) (hστ)
    (P : Place k L) : pullbackPlace k L σ τ hστ P=P ↔ ∀ x, P.valuation (σ x)=P.valuation x := by
  constructor
  · intro hP
    let v := P.valuation.comap σ.toRingHom
    letI : v.IsNontrivial := by
      obtain ⟨x,hx,hv⟩ := Valuation.IsNontrivial.exists_lt_one (v:=P.valuation)
      refine ⟨σ.symm x,?_,?_⟩
      · change P.valuation (σ (σ.symm x))≠0
        simpa only [σ.apply_symm_apply] using (Valuation.ne_zero_iff P.valuation).mpr hx
      · change P.valuation (σ (σ.symm x))≠1
        simpa using hv.ne
    have he : v.IsEquiv P.valuation := by
      rw [Valuation.isEquiv_iff_valuationSubring,P.valuationSubring_valuation]
      exact congrArg Place.toValuationSubring hP
    have hv : Function.Surjective v := (place_valuation_surjective k L P).comp σ.surjective
    have hh := valuation_eq_of_surjective_isEquiv L v P.valuation hv
      (place_valuation_surjective k L P) he
    exact fun x => congrArg (fun w : Valuation L ℤᵐ⁰ => w x) hh
  · intro hP
    ext x
    change x∈pullbackPlace k L σ τ hστ P ↔ x∈P
    rw [mem_pullbackPlace]
    change σ x∈P.toValuationSubring ↔ x∈P.toValuationSubring
    rw [← P.valuationSubring_valuation]
    exact show P.valuation (σ x)≤1 ↔ P.valuation x≤1 by rw [hP]

end Mathproof.Problem18PlaceAutomorphism20260930
end
end

-- Module 1243/1686: Mathproof.Meta.Problem18ConstantPlaceFiberCount20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Actual place-fiber multiplicities after a finite extension of constants. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Mathproof.Problem18ConstantPlaceFiberCount20260930
open Module FunctionField IsDedekindDomain
open Problem18ModelPlaceEquiv20260930 Problem18ConstantPrimeCount20260930
  Problem18ConstantLocalOrder20260930 Problem18ConstantResidueSplitting20260930
  Problem18ConstantFieldDegree20260930 Problem18PlaceRestriction20260930
  Problem18RationalPlaceDescent20260930 Problem18RationalPlaceConstantExtension20260930
open scoped TensorProduct

/-- All height-one primes above a discrete valuation ring lie over its actual maximal ideal. -/
def heightOnePrimesOverEquiv (A S : Type*) [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [CommRing S] [IsDedekindDomain S]
    [Algebra A S] [FaithfulSMul A S] [Algebra.IsIntegral A S] : HeightOneSpectrum S ≃
      (IsDiscreteValuationRing.maximalIdeal A).asIdeal.primesOver S where
  toFun q := ⟨q.asIdeal,q.isPrime,⟨by
    have h := Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R:=A) q.asIdeal
    exact (IsLocalRing.eq_maximalIdeal h).symm⟩⟩
  invFun q := ⟨q.val,q.property.1,Ideal.ne_bot_of_liesOver_of_ne_bot
    (IsDiscreteValuationRing.maximalIdeal A).ne_bot q.val⟩
  left_inv q := by cases q; rfl
  right_inv q := by cases q; rfl

variable (k F E L : Type*) [Field k] [Field F] [Field E] [Field L]
  [Algebra k F] [Algebra k E] [Algebra k L] [Algebra F L] [Algebra E L]
  [IsScalarTower k F L] [IsScalarTower k E L] [Finite E] [FiniteDimensional F L]
  [FunctionField.IsFullConstantField k F]

/-- A concrete place fiber has exactly the old residue degree many elements. -/
theorem constant_place_fiber_card_and_rational (hgen : constantCompositum F E L=⊤)
    (P : Place k F)
    (hd : P.degree ∣ finrank k E) :
    Nat.card {Q : Place E L // restrictPlace k F L (forgetConstants k E L Q)=P}=P.degree ∧
      ∀ Q : Place E L, restrictPlace k F L (forgetConstants k E L Q)=P → Q.degree=1 := by
  let A := P.toValuationSubring
  letI : Algebra A L := ((algebraMap F L).comp A.subtype).toAlgebra
  letI : IsScalarTower A F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower k A L := IsScalarTower.of_algebraMap_eq fun c => by
    exact IsScalarTower.algebraMap_apply k F L c
  letI : IsScalarTower k A F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let S := constantOrder k A E L
  letI := constantOrder_finite k A E L
  letI := constantOrder_dedekind k A E L
  letI := constantOrder_fractionRing k A E L F hgen
  letI : FaithfulSMul A S := (faithfulSMul_iff_algebraMap_injective A S).mpr (by
    intro a b h
    apply Subtype.ext
    apply (algebraMap F L).injective
    exact congrArg (algebraMap S L) h)
  letI : Algebra E S := (constantsToOrder k A E L).toAlgebra
  letI : IsScalarTower E S L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hiff (Q : Place E L) :
      restrictPlace k F L (forgetConstants k E L Q)=P ↔
        ∀ s : S, algebraMap S L s∈Q.toValuationSubring := by
    constructor
    · intro hQ s
      have hA (a : A) : algebraMap A L a∈Q.toValuationSubring := by
        have h := a.property
        change (a:F)∈P at h
        rw [← hQ,mem_restrictPlace] at h
        exact h
      obtain ⟨t,rfl⟩ := (localTensorMap k A E L).rangeRestrict_surjective s
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero]; exact Q.toValuationSubring.zero_mem
      | tmul a e =>
        change localTensorMap k A E L (a ⊗ₜ[k] e)∈Q.toValuationSubring
        have ht : localTensorMap k A E L (a ⊗ₜ[k] e)=algebraMap A L a*algebraMap E L e := by
          simp [localTensorMap,Algebra.smul_def]
        rw [ht]
        exact Q.toValuationSubring.mul_mem _ _ (hA a) (Q.triv_on_k e)
      | add t u ht hu =>
        simp only [map_add]
        exact Q.toValuationSubring.add_mem _ _ ht hu
    · intro hQ
      apply Place.ext
      symm
      apply ValuationSubring.eq_of_le_of_ne_top
      · intro x hx
        change x∈restrictPlace k F L (forgetConstants k E L Q)
        rw [mem_restrictPlace]
        have h := hQ (algebraMap A S ⟨x,hx⟩)
        change algebraMap S L (algebraMap A S ⟨x,hx⟩)∈Q.toValuationSubring at h
        rwa [← IsScalarTower.algebraMap_apply A S L,
          IsScalarTower.algebraMap_apply A F L] at h
      · exact (restrictPlace k F L (forgetConstants k E L Q)).ne_top
  letI : FiniteDimensional k (A ⧸ (IsDiscreteValuationRing.maximalIdeal A).asIdeal) :=
    Module.finite_of_finrank_pos (Nat.pos_of_dvd_of_pos hd (finrank_pos (R:=k) (M:=E)))
  let e := Equiv.subtypeEquivRight hiff
  constructor
  · rw [Nat.card_congr e,← Nat.card_congr (modelPlaceEquiv E S L),
      Nat.card_congr (heightOnePrimesOverEquiv A S)]
    exact constant_primesOver_card k A F E L hgen (IsDiscreteValuationRing.maximalIdeal A).asIdeal hd
  · intro Q hQ
    obtain ⟨q,hq⟩ := (modelPlaceEquiv E S L).surjective ⟨Q,(hiff Q).mp hQ⟩
    have hplace : modelPlace E S L q=Q := congrArg Subtype.val hq
    letI : q.asIdeal.LiesOver (IsDiscreteValuationRing.maximalIdeal A).asIdeal :=
      (heightOnePrimesOverEquiv A S q).property.2
    have hs : Function.Surjective ((Ideal.Quotient.mk q.asIdeal).comp (constantsToOrder k A E L)) := by
      apply quotient_constants_surjective k A E L q.asIdeal
      change finrank k (A ⧸ q.asIdeal.under A) ∣ finrank k E
      rw [← q.asIdeal.over_def (IsDiscreteValuationRing.maximalIdeal A).asIdeal]
      exact hd
    rw [← hplace]
    exact degree_one_of_split_residue E S L q (modelPlace E S L q) rfl hs

end Mathproof.Problem18ConstantPlaceFiberCount20260930
end
end

-- Module 1244/1686: Mathproof.Meta.Problem18GaloisPlaceTransitivity20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Galois transitivity for actual intrinsic places, via literal integral-closure primes. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Mathproof.Problem18GaloisPlaceTransitivity20260930
open FunctionField IsDedekindDomain
open Problem18ModelPlaceEquiv20260930 Problem18PlaceRestriction20260930
  Problem18ConstantPlaceFiberCount20260930

/-- The valuation attached to a prime is natural under compatible ring and field automorphisms. -/
theorem prime_valuationSubring_comap (S L : Type*) [CommRing S] [IsDedekindDomain S]
    [Field L] [Algebra S L] [IsFractionRing S L]
    (σ : L ≃+* L) (τ : S ≃+* S)
    (hστ : ∀ s, σ (algebraMap S L s)=algebraMap S L (τ s))
    (p q : HeightOneSpectrum S) (hpq : p.asIdeal.comap τ.toRingHom=q.asIdeal) :
    (q.valuation L).valuationSubring =
      (p.valuation L).valuationSubring.comap σ.toRingHom := by
  let V := (p.valuation L).valuationSubring.comap σ.toRingHom
  have hV : V≠⊤ := by
    intro htop
    have ht : (p.valuation L).valuationSubring=⊤ := by
      apply top_unique
      intro x hx
      obtain ⟨y,rfl⟩ := σ.surjective x
      have hy : y∈V := by rw [htop]; trivial
      exact hy
    exact (Valuation.valuationSubring_eq_top_iff _).mp ht inferInstance
  have hS (s : S) : algebraMap S L s∈V := by
    change p.valuation L (σ (algebraMap S L s))≤1
    rw [hστ]
    exact p.valuation_le_one (τ s)
  have hc : Place.centerIdeal V hS=q.asIdeal := by
    ext s
    change (⟨algebraMap S L s,hS s⟩:(p.valuation L).comap σ.toRingHom |>.valuationSubring)∈
      IsLocalRing.maximalIdeal _ ↔ s∈q.asIdeal
    rw [Valuation.mem_maximalIdeal_iff,Valuation.comap_apply]
    change p.valuation L (σ (algebraMap S L s))<1 ↔ s∈q.asIdeal
    rw [hστ,HeightOneSpectrum.valuation_lt_one_iff_mem]
    rw [← hpq]
    rfl
  have hne : Place.centerIdeal V hS≠⊥ := hc ▸ q.ne_bot
  have hq : Place.center V hS hne=q := by
    apply HeightOneSpectrum.ext
    exact hc
  rw [← HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring,← hq]
  exact Place.valuationSubringAtPrime_center V hV hS hne

variable (k F L : Type*) [Field k] [Field F] [Field L]
  [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L]
  [FiniteDimensional F L] [IsGalois F L]

/-- Actual places with equal restriction are conjugate by an actual field automorphism. -/
theorem galois_place_transitive (Q R : Place k L)
    (hQR : restrictPlace k F L Q=restrictPlace k F L R) :
    ∃ σ : L ≃ₐ[F] L, ∀ x : L, σ x∈Q.toValuationSubring ↔ x∈R.toValuationSubring := by
  let P := restrictPlace k F L Q
  let A := P.toValuationSubring
  letI : Algebra A L := ((algebraMap F L).comp A.subtype).toAlgebra
  letI : IsScalarTower A F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let S := integralClosure A L
  letI : IsDedekindDomain S := integralClosure.isDedekindDomain A F L
  letI : IsFractionRing S L := IsIntegralClosure.isFractionRing_of_finite_extension A F L S
  letI : FaithfulSMul A S := (faithfulSMul_iff_algebraMap_injective A S).mpr (by
    intro a b h
    apply Subtype.ext
    apply (algebraMap F L).injective
    exact congrArg (algebraMap S L) h)
  have hcontains (W : Place k L) (hW : restrictPlace k F L W=P) :
      ∀ s : S, algebraMap S L s∈W.toValuationSubring := by
    have hA (a : A) : algebraMap A L a∈W.toValuationSubring := by
      have ha := a.property
      change (a:F)∈P at ha
      rw [← hW,mem_restrictPlace] at ha
      exact ha
    let j : A →+* W.toValuationSubring := (algebraMap A L).codRestrict _ hA
    letI : Algebra A W.toValuationSubring := j.toAlgebra
    letI : IsScalarTower A W.toValuationSubring L := IsScalarTower.of_algebraMap_eq fun _ => rfl
    intro s
    have hi : IsIntegral W.toValuationSubring (algebraMap S L s) :=
      (IsIntegralClosure.isIntegral A L s).algebraMap.tower_top
    obtain ⟨w,hw⟩ := (isIntegrallyClosed_iff L).mp
      (inferInstance : IsIntegrallyClosed W.toValuationSubring) hi
    exact hw ▸ w.property
  have hQ := hcontains Q rfl
  have hR := hcontains R hQR.symm
  let p := Place.center Q.toValuationSubring hQ (center_ne_bot S L _ Q.ne_top hQ)
  let q := Place.center R.toValuationSubring hR (center_ne_bot S L _ R.ne_top hR)
  have hp : (p.valuation L).valuationSubring=Q.toValuationSubring := by
    rw [← HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
    exact Place.valuationSubringAtPrime_center _ Q.ne_top hQ _
  have hq : (q.valuation L).valuationSubring=R.toValuationSubring := by
    rw [← HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
    exact Place.valuationSubringAtPrime_center _ R.ne_top hR _
  obtain ⟨σ,hσ⟩ := Ideal.exists_comap_galRestrict_eq A F L S
    (heightOnePrimesOverEquiv A S p).property (heightOnePrimesOverEquiv A S q).property
  have he := prime_valuationSubring_comap S L σ.toRingEquiv
    (galRestrict A F L S σ).toRingEquiv
    (fun s => (algebraMap_galRestrict_apply A σ s).symm) p q hσ
  rw [hp,hq] at he
  refine ⟨σ,fun x => ?_⟩
  change x∈Q.toValuationSubring.comap σ.toRingHom ↔ x∈R.toValuationSubring
  rw [← he]

end Mathproof.Problem18GaloisPlaceTransitivity20260930
end
end

-- Module 1245/1686: Mathproof.Meta.Problem18GaloisPlaceAction20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! The actual Galois action on intrinsic place fibers. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18GaloisPlaceAction20260930
open FunctionField Problem18PlaceAutomorphism20260930 Problem18PlaceRestriction20260930
  Problem18GaloisPlaceTransitivity20260930 Problem18PlaceExtension20260930
variable (k F L : Type*) [Field k] [Field F] [Field L]
  [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L]

/-- The actual inverse pullback that gives a left action of field automorphisms. -/
def galoisPlace (σ : L ≃ₐ[F] L) (P : Place k L) : Place k L :=
  pullbackPlace k L σ.symm.toRingEquiv (RingEquiv.refl k) (fun c => by
    change σ.symm (algebraMap k L c)=algebraMap k L c
    rw [IsScalarTower.algebraMap_apply k F L,σ.symm.commutes]) P

@[simp] theorem mem_galoisPlace (σ : L ≃ₐ[F] L) (P : Place k L) (x : L) :
    x∈galoisPlace k F L σ P ↔ σ.symm x∈P := mem_pullbackPlace _ _ _ _ _ _ _

/-- The Galois action uses the actual field automorphisms and valuation subrings. -/
instance galoisPlaceMulAction : MulAction (L ≃ₐ[F] L) (Place k L) where
  smul := galoisPlace k F L
  one_smul P := by
    ext x
    change x∈galoisPlace k F L 1 P ↔ x∈P
    rw [mem_galoisPlace]
    rfl
  mul_smul σ τ P := by
    ext x
    change x∈galoisPlace k F L (σ*τ) P ↔ x∈galoisPlace k F L σ (galoisPlace k F L τ P)
    simp only [mem_galoisPlace]
    rfl

variable [Algebra.IsAlgebraic F L]

/-- Restriction is invariant under actual Galois automorphisms. -/
theorem restrict_galoisPlace (σ : L ≃ₐ[F] L) (P : Place k L) :
    restrictPlace k F L (galoisPlace k F L σ P)=restrictPlace k F L P := by
  ext x
  change x∈restrictPlace k F L (galoisPlace k F L σ P) ↔ x∈restrictPlace k F L P
  rw [mem_restrictPlace,mem_galoisPlace,mem_restrictPlace,σ.symm.commutes]

abbrev PlaceFiber (P : Place k F) := {Q : Place k L // restrictPlace k F L Q=P}

/-- The actual action restricts to each literal place fiber. -/
instance placeFiberMulAction (P : Place k F) : MulAction (L ≃ₐ[F] L) (PlaceFiber k F L P) where
  smul σ Q := ⟨galoisPlace k F L σ Q.val,(restrict_galoisPlace k F L σ Q.val).trans Q.property⟩
  one_smul Q := by
    apply Subtype.ext
    change galoisPlace k F L 1 Q.val=Q.val
    exact one_smul (L ≃ₐ[F] L) Q.val
  mul_smul σ τ Q := Subtype.ext (mul_smul σ τ Q.val)

variable [FiniteDimensional F L] [IsGalois F L]

/-- Galois prime conjugacy proves pretransitivity of the actual fiber action. -/
instance placeFiberPretransitive (P : Place k F) :
    MulAction.IsPretransitive (L ≃ₐ[F] L) (PlaceFiber k F L P) where
  exists_smul_eq Q R := by
    obtain ⟨σ,hσ⟩ := galois_place_transitive k F L Q.val R.val (Q.property.trans R.property.symm)
    refine ⟨σ.symm,Subtype.ext ?_⟩
    ext x
    change x∈galoisPlace k F L σ.symm Q.val ↔ x∈R.val
    rw [mem_galoisPlace]
    exact hσ x

/-- Every fiber is nonempty by the actual extension-of-places theorem. -/
instance placeFiberNonempty (P : Place k F) : Nonempty (PlaceFiber k F L P) := by
  obtain ⟨Q,hQ⟩ := restrictPlace_surjective k F L P
  exact ⟨Q,hQ⟩

/-- The actual Galois group is finite, so its transitive place fibers are finite. -/
instance placeFiberFinite (P : Place k F) : Finite (PlaceFiber k F L P) := by
  let Q := Classical.choice (inferInstance : Nonempty (PlaceFiber k F L P))
  exact Finite.of_surjective (fun σ : L ≃ₐ[F] L => σ • Q)
    (fun R => MulAction.exists_smul_eq (L ≃ₐ[F] L) Q R)

end Mathproof.Problem18GaloisPlaceAction20260930
end
end

-- Module 1246/1686: Mathproof.Meta.Problem18TwistedOrbitAverage20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Exact Frobenius-coset averaging on a finite transitive orbit. -/
noncomputable section
namespace Mathproof.Problem18TwistedOrbitAverage20260930
open MulAction
variable (G X : Type*) [Group G] [MulAction G X] [IsPretransitive G X]

/-- A twisted fixed-point fiber is an actual coset of the point stabilizer. -/
def twistedFiberEquiv (τ : X ≃ X) (x : X) :
    {g : G // τ (g • x)=x} ≃ stabilizer G x := by
  let g₀ := (exists_smul_eq G x (τ.symm x)).choose
  have hg₀ : g₀ • x=τ.symm x := (exists_smul_eq G x (τ.symm x)).choose_spec
  refine
    { toFun := fun g => ⟨g₀⁻¹*g.val,?_⟩
      invFun := fun h => ⟨g₀*h.val,?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · change (g₀⁻¹*g.val) • x=x
    have he : g.val • x=g₀ • x := τ.injective (g.property.trans (by rw [hg₀]; simp))
    rw [mul_smul,he,inv_smul_smul]
  · rw [mul_smul,h.property,hg₀,τ.apply_symm_apply]
  · intro g
    apply Subtype.ext
    simp
  · intro h
    apply Subtype.ext
    simp

/-- The total number of twisted fixed points equals the group order on a transitive orbit. -/
theorem twisted_fixed_point_sum [Fintype G] [Fintype X] [Nonempty X] (τ : X ≃ X) :
    ∑ g : G, Nat.card {x : X // τ (g • x)=x}=Nat.card G := by
  classical
  have hf (x : X) : Nat.card {g : G // τ (g • x)=x}*Nat.card X=Nat.card G := by
    rw [Nat.card_congr (twistedFiberEquiv G X τ x)]
    have he := Nat.card_congr (orbitProdStabilizerEquivGroup G x)
    rw [Nat.card_prod,orbit_eq_univ,Nat.card_univ] at he
    exact (Nat.mul_comm _ _).trans he
  let e : (Σ g : G, {x : X // τ (g • x)=x}) ≃
      (Σ x : X, {g : G // τ (g • x)=x}) :=
    { toFun := fun ⟨g,x,h⟩ => ⟨x,g,h⟩
      invFun := fun ⟨x,g,h⟩ => ⟨g,x,h⟩
      left_inv := by rintro ⟨g,x,h⟩; rfl
      right_inv := by rintro ⟨x,g,h⟩; rfl }
  have he := Nat.card_congr e
  rw [Nat.card_sigma,Nat.card_sigma] at he
  rw [he]
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α:=X))
  rw [Finset.sum_mul]
  simp_rw [hf]
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card]
  exact Nat.mul_comm _ _

end Mathproof.Problem18TwistedOrbitAverage20260930
end
end

-- Module 1247/1686: Mathproof.Meta.Problem18SemilinearPlaceFiber20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Exact averaging for actual semilinear automorphisms on intrinsic place fibers. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18SemilinearPlaceFiber20260930
open FunctionField Problem18PlaceAutomorphism20260930 Problem18PlaceRestriction20260930
  Problem18GaloisPlaceAction20260930 Problem18TwistedOrbitAverage20260930
variable (k F L : Type*) [Field k] [Field F] [Field L]
  [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L]
  [Algebra.IsAlgebraic F L]
variable (θ : L ≃+* L) (φ : F ≃+* F) (τ : k ≃+* k)
  (hθ : ∀ c, θ (algebraMap k L c)=algebraMap k L (τ c))
  (hφ : ∀ c, φ (algebraMap k F c)=algebraMap k F (τ c))
  (hcompat : ∀ x, θ (algebraMap F L x)=algebraMap F L (φ x))

include hcompat in
/-- Restriction commutes with the displayed semilinear field maps. -/
theorem restrict_pullback (Q : Place k L) :
    restrictPlace k F L (pullbackPlace k L θ τ hθ Q)=
      pullbackPlace k F φ τ hφ (restrictPlace k F L Q) := by
  ext x
  change x∈restrictPlace k F L (pullbackPlace k L θ τ hθ Q) ↔
    x∈pullbackPlace k F φ τ hφ (restrictPlace k F L Q)
  simp only [mem_restrictPlace,mem_pullbackPlace,hcompat]

/-- A stable base place gives an actual permutation of its literal extension fiber. -/
def semilinearFiberEquiv (P : Place k F) (hP : pullbackPlace k F φ τ hφ P=P) :
    PlaceFiber k F L P ≃ PlaceFiber k F L P :=
  (placePullbackEquiv k L θ τ hθ).subtypeEquiv fun Q => by
    change restrictPlace k F L Q=P ↔
      restrictPlace k F L (pullbackPlace k L θ τ hθ Q)=P
    calc
      _ ↔ pullbackPlace k F φ τ hφ (restrictPlace k F L Q) = pullbackPlace k F φ τ hφ P :=
        (placePullbackEquiv k F φ τ hφ).injective.eq_iff.symm
      _ ↔ _ := by rw [restrict_pullback k F L θ φ τ hθ hφ hcompat,hP]

variable [FiniteDimensional F L] [IsGalois F L]

/-- Actual semilinear fixed places have total mass exactly the Galois group order. -/
theorem semilinear_fiber_fixed_sum (P : Place k F)
    (hP : pullbackPlace k F φ τ hφ P=P) :
    ∑ σ : L ≃ₐ[F] L, Nat.card {Q : PlaceFiber k F L P //
      semilinearFiberEquiv k F L θ φ τ hθ hφ hcompat P hP (σ • Q)=Q}
      =Nat.card (L ≃ₐ[F] L) := by
  letI : Fintype (PlaceFiber k F L P) := Fintype.ofFinite _
  exact twisted_fixed_point_sum (L ≃ₐ[F] L) (PlaceFiber k F L P)
    (semilinearFiberEquiv k F L θ φ τ hθ hφ hcompat P hP)

/-- The fixed-point condition is invariance of the actual normalized place valuation. -/
theorem semilinear_fiber_fixed_iff (P : Place k F)
    (hP : pullbackPlace k F φ τ hφ P=P) (σ : L ≃ₐ[F] L) (Q : PlaceFiber k F L P) :
    semilinearFiberEquiv k F L θ φ τ hθ hφ hcompat P hP (σ • Q)=Q ↔
      ∀ x, Q.val.valuation (σ.symm (θ x))=Q.val.valuation x := by
  let ψ := θ.trans σ.symm.toRingEquiv
  have hψ (c : k) : ψ (algebraMap k L c)=algebraMap k L (τ c) := by
    change σ.symm (θ (algebraMap k L c))=algebraMap k L (τ c)
    rw [hθ,IsScalarTower.algebraMap_apply k F L,σ.symm.commutes]
  have he : (semilinearFiberEquiv k F L θ φ τ hθ hφ hcompat P hP (σ • Q)).val=
      pullbackPlace k L ψ τ hψ Q.val := by
    ext x
    change x∈pullbackPlace k L θ τ hθ (galoisPlace k F L σ Q.val) ↔
      x∈pullbackPlace k L ψ τ hψ Q.val
    simp only [mem_pullbackPlace,mem_galoisPlace]
    rfl
  rw [Subtype.ext_iff,he,pullback_eq_iff_valuation_invariant]
  rfl

end Mathproof.Problem18SemilinearPlaceFiber20260930
end
end

-- Module 1248/1686: Mathproof.Meta.Problem18FiniteCoverAverage20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Exact finite-cover averaging on literal unions of extension-place fibers. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18FiniteCoverAverage20260930
open FunctionField Problem18PlaceAutomorphism20260930 Problem18PlaceRestriction20260930
  Problem18GaloisPlaceAction20260930 Problem18SemilinearPlaceFiber20260930
variable (k F L : Type*) [Field k] [Field F] [Field L]
  [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L]
  [FiniteDimensional F L] [IsGalois F L]
variable (θ : L ≃+* L) (φ : F ≃+* F) (τ : k ≃+* k)
  (hθ : ∀ c, θ (algebraMap k L c)=algebraMap k L (τ c))
  (hφ : ∀ c, φ (algebraMap k F c)=algebraMap k F (τ c))
  (hcompat : ∀ x, θ (algebraMap F L x)=algebraMap F L (φ x))
  (T : Finset (Place k F)) (hT : ∀ P∈T, pullbackPlace k F φ τ hφ P=P)

/-- Actual fixed places split by their actual restricted base place. -/
def fixedCoverFiberEquiv (σ : L ≃ₐ[F] L) :
    {Q : Place k L // restrictPlace k F L Q∈T ∧
      pullbackPlace k L θ τ hθ (galoisPlace k F L σ Q)=Q} ≃
    Σ P : ↥T, {Q : PlaceFiber k F L P.val //
      semilinearFiberEquiv k F L θ φ τ hθ hφ hcompat P.val (hT P.val P.property) (σ • Q)=Q} where
  toFun Q := ⟨⟨restrictPlace k F L Q.val,Q.property.1⟩,⟨Q.val,rfl⟩,
    Subtype.ext Q.property.2⟩
  invFun Q := ⟨Q.2.val.val,by rw [Q.2.val.property]; exact Q.1.property,
    congrArg Subtype.val Q.2.property⟩
  left_inv Q := by cases Q; rfl
  right_inv Q := by
    rcases Q with ⟨⟨P,hP⟩,⟨⟨Q,hQ⟩,hfix⟩⟩
    change restrictPlace k F L Q=P at hQ
    subst P
    rfl

include hcompat hT in
/-- Total actual semilinear fixed-place mass over a finite base set is the cover degree in automorphisms. -/
theorem finite_cover_fixed_sum :
    ∑ σ : L ≃ₐ[F] L, Nat.card {Q : Place k L // restrictPlace k F L Q∈T ∧
      pullbackPlace k L θ τ hθ (galoisPlace k F L σ Q)=Q}
      = T.card*Nat.card (L ≃ₐ[F] L) := by
  classical
  have hf (σ : L ≃ₐ[F] L) := Nat.card_congr
    (fixedCoverFiberEquiv k F L θ φ τ hθ hφ hcompat T hT σ)
  simp_rw [hf,Nat.card_sigma]
  rw [Finset.sum_comm]
  simp_rw [semilinear_fiber_fixed_sum k F L θ φ τ hθ hφ hcompat]
  simp

include hθ hcompat hT in
/-- The same cover identity counts exactly the invariant normalized valuations. -/
theorem finite_cover_invariant_sum :
    ∑ σ : L ≃ₐ[F] L, Nat.card {Q : Place k L // restrictPlace k F L Q∈T ∧
      ∀ x, Q.valuation (σ.symm (θ x))=Q.valuation x}
      = T.card*Nat.card (L ≃ₐ[F] L) := by
  classical
  have he (σ : L ≃ₐ[F] L) :
      Nat.card {Q : Place k L // restrictPlace k F L Q∈T ∧
        ∀ x, Q.valuation (σ.symm (θ x))=Q.valuation x} =
      Nat.card {Q : Place k L // restrictPlace k F L Q∈T ∧
        pullbackPlace k L θ τ hθ (galoisPlace k F L σ Q)=Q} := by
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro Q
    constructor
    · rintro ⟨hQ,hfix⟩
      refine ⟨hQ,?_⟩
      have h := (semilinear_fiber_fixed_iff k F L θ φ τ hθ hφ hcompat
        (restrictPlace k F L Q) (hT _ hQ) σ ⟨Q,rfl⟩).mpr hfix
      exact congrArg Subtype.val h
    · rintro ⟨hQ,hfix⟩
      exact ⟨hQ,(semilinear_fiber_fixed_iff k F L θ φ τ hθ hφ hcompat
        (restrictPlace k F L Q) (hT _ hQ) σ ⟨Q,rfl⟩).mp (Subtype.ext hfix)⟩
  simp_rw [he]
  exact finite_cover_fixed_sum k F L θ φ τ hθ hφ hcompat T hT

end Mathproof.Problem18FiniteCoverAverage20260930
end
end

-- Module 1253/1686: Mathproof.Meta.Problem18RationalFunctionPointCount20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Exact rational-point counting on the projective line from genuine divisor classes. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18RationalFunctionPointCount20260930
open FunctionField FunctionField.Chart Module Problem18DivisorClassFiniteness20260930
  Problem18EffectiveDivisorDegreeCount20260930
open scoped Polynomial RatFunc
variable (k K : Type*) [Field k] [Field K]
  [Algebra k K] [Algebra k[X] K] [Algebra k⟮X⟯ K] [IsScalarTower k k[X] K]
  [IsScalarTower k[X] k⟮X⟯ K] [_root_.FunctionField k K]
  [Algebra.IsSeparable k⟮X⟯ K] [FunctionField.IsFullConstantField k K]

/-- Every actual effective degree-one divisor consists of one rational place. -/
theorem effective_degree_one_single (D : DivisorA k K) (hD : IsEffective k K D)
    (hd : deg k K D=1) : ∃ P : PlaceA k K, placeDegree k K P=1 ∧ D=Finsupp.single P 1 := by
  classical
  have hne : D≠0 := by intro h; rw [h,deg_zero] at hd; contradiction
  have hex : ∃ P, D P≠0 := by
    by_contra h
    apply hne
    ext P
    simpa using not_exists.mp h P
  obtain ⟨P,hP⟩ := hex
  have hc : 1≤D P := by have := hD P; omega
  have hp : (1:ℤ)≤placeDegree k K P := by exact_mod_cast placeDegree_pos k K P
  have hb := coefficient_weight_le_degree k K hD P
  rw [hd] at hb
  have hdeg : placeDegree k K P=1 := by
    have : (placeDegree k K P:ℤ)=1 := by nlinarith
    exact_mod_cast this
  have hle : Finsupp.single P 1≤D := by
    intro Q
    by_cases he : Q=P
    · subst Q; simpa using hc
    · simpa [Finsupp.single_apply,he] using hD Q
  have hz := eq_zero_of_effective_deg_zero k K ((le_iff_sub_effective k K).mp hle)
    (show deg k K (D-Finsupp.single P 1)=0 by rw [deg_sub,hd,deg_single,hdeg]; norm_num)
  exact ⟨P,hdeg,sub_eq_zero.mp hz⟩

/-- Literal rational places and literal effective degree-one divisors are equivalent. -/
def rationalEffectiveEquiv (B : DivisorA k K) (hB : deg k K B=1) :
    {P : PlaceA k K // placeDegree k K P=1} ≃ EffectiveDegree k K B := by
  classical
  let f : {P : PlaceA k K // placeDegree k K P=1} → EffectiveDegree k K B := fun P =>
    ⟨Finsupp.single P.val 1,fun Q => by simp [Finsupp.single_apply]; split_ifs <;> omega,
      by rw [deg_single,P.property,hB]; norm_num⟩
  apply Equiv.ofBijective f
  constructor
  · intro P Q h
    apply Subtype.ext
    have he := congrArg (fun D : EffectiveDegree k K B => D.val P.val) h
    by_contra hn
    simp [f,Finsupp.single_apply,hn] at he
  · intro D
    obtain ⟨P,hP,hD⟩ := effective_degree_one_single k K D.val D.property.1 (D.property.2.trans hB)
    exact ⟨⟨P,hP⟩,Subtype.ext hD.symm⟩

/-- Genus zero forces the genuine degree-zero divisor class group to be trivial. -/
theorem genus_zero_class_number (hg : genus k K=0) : Nat.card (classDegree k K).ker=1 := by
  have hz (c : (classDegree k K).ker) : c=0 := by
    obtain ⟨D,hD⟩ := QuotientAddGroup.mk'_surjective (principalDivisorA k K).range c.val
    change divisorClass k K D=c.val at hD
    have hd : deg k K D=0 := by rw [← classDegree_divisorClass,hD]; exact c.property
    obtain ⟨A,hA,hdeg,hclass⟩ := exists_effective_representative k K D (by rw [hg,hd]; rfl)
    have ha := eq_zero_of_effective_deg_zero k K hA (hdeg.trans hd)
    apply Subtype.ext
    rw [← hD,← hclass,ha,map_zero]
    rfl
  letI : Subsingleton (classDegree k K).ker := ⟨fun c d => (hz c).trans (hz d).symm⟩
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩

/-- A genus-zero function field with a degree-one divisor has exactly q+1 rational places. -/
theorem genus_zero_rational_card [Finite k] (hg : genus k K=0)
    (B : DivisorA k K) (hB : deg k K B=1) :
    Nat.card {P : PlaceA k K // placeDegree k K P=1}=Nat.card k+1 := by
  rw [Nat.card_congr (rationalEffectiveEquiv k K B hB)]
  have h := effective_degree_card k K B (by rw [hg,hB]; norm_num)
  rw [genus_zero_class_number k K hg,hB,hg] at h
  norm_num at h
  have hq : 1<Nat.card k := Finite.one_lt_card (α:=k)
  have he : Nat.card k-1+1=Nat.card k := Nat.sub_add_cancel (by omega)
  change Nat.card (EffectiveDegree k K B)*(Nat.card k-1)+1=(Nat.card k)^2 at h
  apply Nat.eq_of_mul_eq_mul_right (show 0<Nat.card k-1 by omega)
  nlinarith

/-- The degree-one polar divisor of X discharges the hypothesis on the projective line. -/
theorem rational_function_chart_card [Finite k] :
    Nat.card {P : PlaceA k k⟮X⟯ // placeDegree k k⟮X⟯ P=1}=Nat.card k+1 := by
  apply genus_zero_rational_card k k⟮X⟯ (genus_ratFunc k) (polarDivisor k k⟮X⟯ (XK k k⟮X⟯))
  rw [deg_polarX_eq_finrank,Module.finrank_self]
  rfl

end Mathproof.Problem18RationalFunctionPointCount20260930
end
end

-- Module 1254/1686: Mathproof.Meta.Problem18ConstantRationalLift20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Unique rational-place lifts and their actual semilinear stability. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18ConstantRationalLift20260930
open FunctionField Module Problem18ConstantPlaceFiberCount20260930
  Problem18ConstantFieldDegree20260930 Problem18PlaceRestriction20260930
  Problem18RationalPlaceDescent20260930 Problem18PlaceAutomorphism20260930
variable (k F E L : Type*) [Field k] [Field F] [Field E] [Field L]
  [Algebra k F] [Algebra k E] [Algebra k L] [Algebra F L] [Algebra E L]
  [IsScalarTower k F L] [IsScalarTower k E L] [Finite E] [FiniteDimensional F L]
  [FunctionField.IsFullConstantField k F]
  (hgen : constantCompositum F E L=⊤)

include hgen in
/-- A rational place has exactly one actual extension through a constant compositum. -/
theorem exists_unique_rational_lift (P : Place k F) (hP : P.degree=1) :
    ∃ Q : Place E L, Q.degree=1 ∧
      restrictPlace k F L (forgetConstants k E L Q)=P ∧
      ∀ R : Place E L, restrictPlace k F L (forgetConstants k E L R)=P → R=Q := by
  have h := constant_place_fiber_card_and_rational k F E L hgen P (by rw [hP]; exact one_dvd _)
  obtain ⟨Q,hQ⟩ := Nat.card_eq_one_iff_exists.mp (h.1.trans hP)
  refine ⟨Q.val,h.2 Q.val Q.property,Q.property,fun R hR => ?_⟩
  exact congrArg Subtype.val (hQ ⟨R,hR⟩)

/-- The lift is selected from a proved unique actual place, not from an assumed rational point. -/
def rationalConstantLift (P : {P : Place k F // P.degree=1}) : Place E L :=
  (exists_unique_rational_lift k F E L hgen P.val P.property).choose

@[simp] theorem rationalConstantLift_restrict (P : {P : Place k F // P.degree=1}) :
    restrictPlace k F L (forgetConstants k E L (rationalConstantLift k F E L hgen P))=P.val :=
  (exists_unique_rational_lift k F E L hgen P.val P.property).choose_spec.2.1

/-- Distinct original rational places remain distinct after the actual constant extension. -/
theorem rationalConstantLift_injective : Function.Injective (rationalConstantLift k F E L hgen) := by
  intro P Q h
  apply Subtype.ext
  simpa only [rationalConstantLift_restrict] using
    congrArg (fun R => restrictPlace k F L (forgetConstants k E L R)) h

/-- Every displayed semilinear field automorphism fixing F fixes the unique lifted place. -/
theorem rationalConstantLift_stable (θ : L ≃+* L) (τ : E ≃+* E)
    (hθ : ∀ c, θ (algebraMap E L c)=algebraMap E L (τ c))
    (hF : ∀ x : F, θ (algebraMap F L x)=algebraMap F L x)
    (P : {P : Place k F // P.degree=1}) :
    pullbackPlace E L θ τ hθ (rationalConstantLift k F E L hgen P)=
      rationalConstantLift k F E L hgen P := by
  apply (exists_unique_rational_lift k F E L hgen P.val P.property).choose_spec.2.2
  have hr : restrictPlace k F L (forgetConstants k E L
      (pullbackPlace E L θ τ hθ (rationalConstantLift k F E L hgen P)))=
      restrictPlace k F L (forgetConstants k E L (rationalConstantLift k F E L hgen P)) := by
    ext x
    change x∈restrictPlace k F L (forgetConstants k E L
      (pullbackPlace E L θ τ hθ (rationalConstantLift k F E L hgen P))) ↔
      x∈restrictPlace k F L (forgetConstants k E L (rationalConstantLift k F E L hgen P))
    rw [mem_restrictPlace,mem_restrictPlace]
    change algebraMap F L x∈pullbackPlace E L θ τ hθ (rationalConstantLift k F E L hgen P) ↔
      algebraMap F L x∈rationalConstantLift k F E L hgen P
    rw [mem_pullbackPlace,hF]
  exact hr.trans (rationalConstantLift_restrict k F E L hgen P)

open scoped RatFunc

/-- The exact projective-line count for intrinsic valuation-ring places. -/
theorem rational_function_place_card [Finite k] :
    Nat.card {P : Place k k⟮X⟯ // P.degree=1}=Nat.card k+1 := by
  let e : {P : FunctionField.Chart.PlaceA k k⟮X⟯ // FunctionField.Chart.placeDegree k k⟮X⟯ P=1} ≃
      {P : Place k k⟮X⟯ // P.degree=1} := (chartToPlace k k⟮X⟯).subtypeEquiv
    (fun P => show FunctionField.Chart.placeDegree k k⟮X⟯ P=1 ↔
      (chartToPlace k k⟮X⟯ P).degree=1 by rw [placeDegree_eq])
  rw [← Nat.card_congr e]
  exact Problem18RationalFunctionPointCount20260930.rational_function_chart_card k

end Mathproof.Problem18ConstantRationalLift20260930
end
end

-- Module 1255/1686: Mathproof.Meta.Problem18PlaceResidueRestriction20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Actual residue embeddings under restriction of intrinsic places. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18PlaceResidueRestriction20260930
open FunctionField Module Problem18PlaceRestriction20260930 Problem18RationalPlaceDescent20260930
variable (k F L : Type*) [Field k] [Field F] [Field L]
  [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L]
  [Algebra.IsAlgebraic F L]

/-- The literal map of valuation rings under place restriction. -/
def restrictionLocalHom (Q : Place k L) :
    (restrictPlace k F L Q).toValuationSubring →ₐ[k] Q.toValuationSubring where
  toFun x := ⟨algebraMap F L x.val,(mem_restrictPlace k F L Q x.val).mp x.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ _ _)
  commutes' c := Subtype.ext (IsScalarTower.algebraMap_apply k F L c).symm

/-- Nonunits really remain nonunits, because restriction preserves strict valuation inequalities. -/
instance restrictionLocalHom_isLocal (Q : Place k L) : IsLocalHom (restrictionLocalHom k F L Q) where
  map_nonunit x hx := by
    by_contra hn
    have hz : IsLocalRing.residue (restrictPlace k F L Q).toValuationSubring x=0 :=
      (IsLocalRing.residue_eq_zero_iff x).mpr hn
    have hp := (residue_zero_iff (restrictPlace k F L Q) x).mp hz
    have hq : Q.valuation (algebraMap F L x.val)<1 :=
      (restrictPlace_valuation_isEquiv k F L Q).lt_one_iff_lt_one.mp hp
    have hr : IsLocalRing.residue Q.toValuationSubring (restrictionLocalHom k F L Q x)=0 :=
      (residue_zero_iff Q _).mpr hq
    have hu := hx.map (IsLocalRing.residue Q.toValuationSubring)
    rw [hr] at hu
    exact not_isUnit_zero hu

/-- Restriction gives a genuine injective algebra homomorphism on residue fields. -/
def restrictionResidueHom (Q : Place k L) :
    (restrictPlace k F L Q).residueField →ₐ[k] Q.residueField :=
  IsLocalRing.ResidueField.mapAlgHom (restrictionLocalHom k F L Q)

/-- The downstairs residue degree divides the upstairs residue degree over the same constants. -/
theorem restriction_degree_dvd [Finite k] (Q : Place k L) [Finite Q.residueField] :
    (restrictPlace k F L Q).degree ∣ Q.degree := by
  exact FiniteField.nonempty_algHom_iff_finrank_dvd.mp ⟨restrictionResidueHom k F L Q⟩

variable (E : Type*) [Field E] [Finite E] [Algebra k E] [Algebra E L] [IsScalarTower k E L]

/-- An actual rational upstairs place has downstairs degree dividing the constant extension degree. -/
theorem rational_restriction_degree_dvd (Q : Place E L) (hQ : Q.degree=1) :
    (restrictPlace k F L (forgetConstants k E L Q)).degree ∣ finrank k E := by
  letI : Finite k := Finite.of_injective (algebraMap k E) (algebraMap k E).injective
  letI : FiniteDimensional E Q.residueField := Module.finite_of_finrank_pos (by change 0<Q.degree; omega)
  letI : Finite Q.residueField := Module.finite_of_finite E
  letI : Algebra k Q.toValuationSubring := (forgetConstants k E L Q).algebraValuationSubring
  letI : Algebra k Q.residueField := inferInstance
  letI : IsScalarTower k E Q.residueField := IsScalarTower.of_algebraMap_eq fun c => by
    change IsLocalRing.residue Q.toValuationSubring (algebraMap k Q.toValuationSubring c)=
      algebraMap E Q.residueField (algebraMap k E c)
    rw [IsScalarTower.algebraMap_apply E Q.toValuationSubring Q.residueField]
    congr 1
    apply Subtype.ext
    exact IsScalarTower.algebraMap_apply k E L c
  letI : Finite (forgetConstants k E L Q).residueField := by
    change Finite Q.residueField
    infer_instance
  have hd := restriction_degree_dvd k F L (forgetConstants k E L Q)
  have hf : (forgetConstants k E L Q).degree=finrank k E := by
    change finrank k Q.residueField=finrank k E
    rw [← Module.finrank_mul_finrank k E Q.residueField]
    change finrank k E*Q.degree=finrank k E
    rw [hQ,mul_one]
  exact hf ▸ hd

end Mathproof.Problem18PlaceResidueRestriction20260930
end
end

-- Module 1256/1686: Mathproof.Meta.Problem18WeightedDivisorSeries20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Exact finite Euler products for positively weighted effective divisors. -/
noncomputable section
namespace Mathproof.Problem18WeightedDivisorSeries20260930
open Finset PowerSeries
open scoped PowerSeries Classical
variable {ι : Type*} [Fintype ι]

/-- Actual nonnegative multiplicities with prescribed weighted degree. -/
abbrev WeightedTuples (w : ι → Nat) (n : Nat) := {f : ι → Nat // ∑ i, w i*f i=n}

/-- The geometric factor for a closed point of degree d. -/
def geometricWeight (d : Nat) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n => if d∣n then 1 else 0

/-- Multiplying each multiplicity by its weight gives the actual coefficient allocation. -/
def weightedAllocationEquiv (w : ι → Nat) (hw : ∀ i, 0<w i) (n : Nat) :
    WeightedTuples w n ≃
      ↥((Finset.univ.finsuppAntidiag n).filter (fun g : ι →₀ Nat => ∀ i, w i∣g i)) := by
  classical
  refine
    { toFun := fun f => ⟨Finsupp.equivFunOnFinite.symm (fun i => w i*f.val i),?_⟩
      invFun := fun g => ⟨fun i => g.val i/w i,?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_finsuppAntidiag.mpr ⟨?_,Finset.subset_univ _⟩,?_⟩
    · exact f.property
    · intro i; exact dvd_mul_right _ _
  · have hg := Finset.mem_filter.mp g.property
    calc
      ∑ i, w i*(g.val i/w i) = ∑ i, g.val i := by
        apply Finset.sum_congr rfl
        intro i _
        exact Nat.mul_div_cancel' (hg.2 i)
      _ = n := (Finset.mem_finsuppAntidiag.mp hg.1).1
  · intro f
    apply Subtype.ext
    funext i
    exact Nat.mul_div_cancel_left (f.val i) (hw i)
  · intro g
    apply Subtype.ext
    ext i
    exact Nat.mul_div_cancel' ((Finset.mem_filter.mp g.property).2 i)

/-- The actual weighted-divisor count is a coefficient of the finite Euler product. -/
theorem coefficient_weighted_product (w : ι → Nat) (hw : ∀ i, 0<w i) (n : Nat) :
    PowerSeries.coeff n (∏ i, geometricWeight (w i))=(Nat.card (WeightedTuples w n):ℤ) := by
  classical
  rw [PowerSeries.coeff_prod]
  simp only [geometricWeight,PowerSeries.coeff_mk]
  simp_rw [Finset.prod_boole]
  simp only [Finset.mem_univ,true_implies]
  rw [Finset.sum_boole]
  have hc := Nat.card_congr (weightedAllocationEquiv w hw n)
  simp only [Nat.card_eq_finsetCard] at hc
  exact_mod_cast hc.symm

end Mathproof.Problem18WeightedDivisorSeries20260930
end
end

-- Module 1257/1686: Mathproof.Meta.Problem18DivisorZetaRationality20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Rationality of the actual divisor series from an explicit degree-one divisor. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Mathproof.Problem18DivisorZetaRationality20260930
open FunctionField FunctionField.Chart Module Problem18DivisorClassFiniteness20260930
  Problem18EffectiveDivisorDegreeCount20260930
open scoped Polynomial RatFunc WithZero PowerSeries
variable (k K : Type*) [Field k] [Field K] [Finite k]
  [Algebra k K] [Algebra k[X] K] [Algebra k⟮X⟯ K] [IsScalarTower k k[X] K]
  [IsScalarTower k[X] k⟮X⟯ K] [_root_.FunctionField k K]
  [Algebra.IsSeparable k⟮X⟯ K] [FunctionField.IsFullConstantField k K]

/-- The literal count of effective divisors of degree n. -/
def effectiveCount (n : Nat) : Nat :=
  Nat.card {D : DivisorA k K // IsEffective k K D ∧ deg k K D=(n:ℤ)}

/-- The exact high-degree coefficient formula, with the degree-one divisor explicit. -/
theorem effective_count_formula (B : DivisorA k K) (hB : deg k K B=1)
    (n : Nat) (hn : 2*(genus k K:ℤ)-2<(n:ℤ)) :
    (effectiveCount k K n:ℤ)*((Nat.card k:ℤ)-1)+(Nat.card (classDegree k K).ker:ℤ)=
      (Nat.card (classDegree k K).ker:ℤ)*(Nat.card k:ℤ)^(((n:ℤ)+1-genus k K).toNat) := by
  have hd : deg k K (n • B)=(n:ℤ) := by rw [deg_nsmul,hB,mul_one]
  have h := effective_degree_card k K (n • B) (by rw [hd]; exact hn)
  have hc : Nat.card (EffectiveDegree k K (n • B))=effectiveCount k K n := by
    unfold EffectiveDegree effectiveCount
    rw [hd]
  rw [hc,hd] at h
  have hq : 1≤Nat.card k := (Finite.one_lt_card (α:=k)).le
  exact_mod_cast h

/-- The actual effective-divisor coefficients satisfy the order-two eventual recurrence. -/
theorem effective_count_recurrence (B : DivisorA k K) (hB : deg k K B=1)
    (n : Nat) (hn : 2*genus k K<n+2) :
    (effectiveCount k K (n+2):ℤ)-((Nat.card k:ℤ)+1)*(effectiveCount k K (n+1):ℤ)+
      (Nat.card k:ℤ)*(effectiveCount k K n:ℤ)=0 := by
  have h0 := effective_count_formula k K B hB n (by omega)
  have h1 := effective_count_formula k K B hB (n+1) (by push_cast; omega)
  have h2 := effective_count_formula k K B hB (n+2) (by push_cast; omega)
  have he1 : (((n+1:Nat):ℤ)+1-genus k K).toNat = ((n:ℤ)+1-genus k K).toNat+1 := by omega
  have he2 : (((n+2:Nat):ℤ)+1-genus k K).toNat = ((n:ℤ)+1-genus k K).toNat+2 := by omega
  rw [he1,pow_succ] at h1
  rw [he2,pow_add,pow_two] at h2
  have he : ((Nat.card k:ℤ)-1)*
      ((effectiveCount k K (n+2):ℤ)-((Nat.card k:ℤ)+1)*(effectiveCount k K (n+1):ℤ)+
        (Nat.card k:ℤ)*(effectiveCount k K n:ℤ))=0 := by
    linear_combination h2-((Nat.card k:ℤ)+1)*h1+(Nat.card k:ℤ)*h0
  have hq : (Nat.card k:ℤ)-1≠0 := by
    have h := Finite.one_lt_card (α:=k)
    omega
  exact (mul_eq_zero.mp he).resolve_left hq

/-- The actual effective-divisor zeta series over the integers. -/
def divisorZeta : PowerSeries ℤ := PowerSeries.mk fun n => (effectiveCount k K n:ℤ)

/-- Its numerator after multiplying by the explicit two linear factors. -/
def zetaNumeratorSeries : PowerSeries ℤ :=
  (1-PowerSeries.X)*(1-PowerSeries.C (Nat.card k:ℤ)*PowerSeries.X)*divisorZeta k K

/-- Every coefficient above 2g vanishes; this is a formal identity, not analytic convergence. -/
theorem zeta_numerator_coeff_zero (B : DivisorA k K) (hB : deg k K B=1)
    (n : Nat) (hn : 2*genus k K<n) :
    PowerSeries.coeff n (zetaNumeratorSeries k K)=0 := by
  have he : zetaNumeratorSeries k K = divisorZeta k K-
      PowerSeries.C ((Nat.card k:ℤ)+1)*(PowerSeries.X*divisorZeta k K)+
      PowerSeries.C (Nat.card k:ℤ)*(PowerSeries.X*(PowerSeries.X*divisorZeta k K)) := by
    unfold zetaNumeratorSeries
    rw [map_add,map_one]
    ring
  by_cases hn2 : 2≤n
  · obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
    rw [he]
    simpa only [map_add,map_sub,add_mul,one_mul,PowerSeries.coeff_C_mul,PowerSeries.coeff_succ_X_mul,
      divisorZeta,PowerSeries.coeff_mk] using effective_count_recurrence k K B hB m hn
  · have hn1 : n=1 := by omega
    have hg : genus k K=0 := by omega
    subst n
    have h0 := effective_count_formula k K B hB 0 (by rw [hg]; norm_num)
    have h1 := effective_count_formula k K B hB 1 (by rw [hg]; norm_num)
    norm_num only [hg] at h0 h1
    rw [show (1:ℤ).toNat=1 from rfl,pow_one] at h0
    change (effectiveCount k K 0:ℤ)*((Nat.card k:ℤ)-1)+(Nat.card (classDegree k K).ker:ℤ)=
      (Nat.card (classDegree k K).ker:ℤ)*(Nat.card k:ℤ) at h0
    change (effectiveCount k K 1:ℤ)*((Nat.card k:ℤ)-1)+(Nat.card (classDegree k K).ker:ℤ)=
      (Nat.card (classDegree k K).ker:ℤ)*(Nat.card k:ℤ)^2 at h1
    have hq : (Nat.card k:ℤ)-1≠0 := by have h := Finite.one_lt_card (α:=k); omega
    have hh : (Nat.card (classDegree k K).ker:ℤ)=(effectiveCount k K 0:ℤ) := by
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show ((Nat.card k:ℤ)-1)*
        ((Nat.card (classDegree k K).ker:ℤ)-(effectiveCount k K 0:ℤ))=0 by
          linear_combination -h0)).resolve_left hq
    rw [hh] at h1
    have hz : (effectiveCount k K 1:ℤ)-((Nat.card k:ℤ)+1)*(effectiveCount k K 0:ℤ)=0 := by
      apply (mul_eq_zero.mp (show ((Nat.card k:ℤ)-1)*
        ((effectiveCount k K 1:ℤ)-((Nat.card k:ℤ)+1)*(effectiveCount k K 0:ℤ))=0 by
          linear_combination h1)).resolve_left hq
    rw [he]
    simpa only [map_add,map_sub,add_mul,one_mul,PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_zero_X_mul,divisorZeta,
      PowerSeries.coeff_mk,mul_zero,add_zero] using hz

/-- The divisor series has an actual integer polynomial numerator of degree at most 2g. -/
theorem divisor_zeta_rational (B : DivisorA k K) (hB : deg k K B=1) :
    ∃ P : ℤ[X], P.natDegree≤2*genus k K ∧
      (P : PowerSeries ℤ)=(1-PowerSeries.X)*
        (1-PowerSeries.C (Nat.card k:ℤ)*PowerSeries.X)*divisorZeta k K := by
  refine ⟨PowerSeries.trunc (2*genus k K+1) (zetaNumeratorSeries k K),?_,?_⟩
  · exact Nat.le_of_lt_succ (PowerSeries.natDegree_trunc_lt _ _)
  · change (_ : PowerSeries ℤ)=zetaNumeratorSeries k K
    ext n
    rw [Polynomial.coeff_coe,PowerSeries.coeff_trunc]
    split_ifs with hn
    · rfl
    · exact (zeta_numerator_coeff_zero k K B hB n (by omega)).symm

end Mathproof.Problem18DivisorZetaRationality20260930
end
end

-- Module 1258/1686: Mathproof.Meta.Problem18EffectiveDivisorEuler20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Finite Euler coefficients equal the actual effective-divisor counts. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18EffectiveDivisorEuler20260930
open FunctionField FunctionField.Chart Module Problem18DivisorClassFiniteness20260930
  Problem18BoundedPlaceFiniteness20260930 Problem18DivisorZetaRationality20260930
  Problem18WeightedDivisorSeries20260930
open scoped Polynomial RatFunc PowerSeries
variable (k K : Type*) [Field k] [Field K] [Finite k]
  [Algebra k K] [Algebra k[X] K] [Algebra k⟮X⟯ K] [IsScalarTower k k[X] K]
  [IsScalarTower k[X] k⟮X⟯ K] [_root_.FunctionField k K]
  [Algebra.IsSeparable k⟮X⟯ K] [FunctionField.IsFullConstantField k K]

abbrev BoundedPlaces (N : Nat) := {P : PlaceA k K // placeDegree k K P≤N}

instance boundedPlacesFintype (N : Nat) : Fintype (BoundedPlaces k K N) :=
  (finite_chart_places_degree_le k K N).fintype

/-- The actual divisor encoded by its nonnegative bounded-place multiplicities. -/
def boundedDivisor (N : Nat) (f : BoundedPlaces k K N → Nat) : DivisorA k K :=
  ∑ P, Finsupp.single P.val (f P:ℤ)

@[simp] theorem boundedDivisor_apply (N : Nat) (f : BoundedPlaces k K N → Nat)
    (P : PlaceA k K) : boundedDivisor k K N f P=
      if h : placeDegree k K P≤N then (f ⟨P,h⟩:ℤ) else 0 := by
  classical
  rw [boundedDivisor,Finsupp.finsetSum_apply]
  by_cases hP : placeDegree k K P≤N
  · rw [dif_pos hP,Finset.sum_eq_single ⟨P,hP⟩]
    · simp
    · intro Q _ hQ
      have hne : P≠Q.val := by intro h; apply hQ; exact Subtype.ext h.symm
      simp [Finsupp.single_apply,hne]
    · simp
  · rw [dif_neg hP]
    apply Finset.sum_eq_zero
    intro Q _
    have hne : P≠Q.val := by intro h; apply hP; simpa [h] using Q.property
    simp [Finsupp.single_apply,hne]

/-- Weighted degree is preserved by the literal divisor encoding. -/
theorem boundedDivisor_degree (N : Nat) (f : BoundedPlaces k K N → Nat) :
    deg k K (boundedDivisor k K N f)=∑ P, (placeDegree k K P.val:ℤ)*(f P:ℤ) := by
  change divisorDegree k K (∑ P, Finsupp.single P.val (f P:ℤ))=_
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro P _
  change deg k K (Finsupp.single P.val (f P:ℤ))=_
  rw [deg_single,mul_comm]

/-- An effective divisor has no place of degree greater than its own degree. -/
theorem effective_coefficient_zero_of_degree_lt (D : DivisorA k K)
    (hD : IsEffective k K D) (P : PlaceA k K) (hP : deg k K D<placeDegree k K P) : D P=0 := by
  have hb := coefficient_weight_le_degree k K hD P
  have hd := hD P
  have hp : (0:ℤ)<placeDegree k K P := by exact_mod_cast placeDegree_pos k K P
  by_contra hn
  have : 1≤D P := by omega
  nlinarith

/-- All coefficients of a bounded-degree effective divisor are recovered exactly. -/
theorem boundedDivisor_reconstruct (N : Nat) (D : DivisorA k K)
    (hD : IsEffective k K D) (hd : deg k K D≤N) :
    boundedDivisor k K N (fun P => (D P.val).toNat)=D := by
  ext P
  rw [boundedDivisor_apply]
  split_ifs with hP
  · exact Int.toNat_of_nonneg (hD P)
  · symm
    apply effective_coefficient_zero_of_degree_lt k K D hD P
    have hp : (N:ℤ)<placeDegree k K P := by exact_mod_cast Nat.lt_of_not_ge hP
    omega

/-- This is an equivalence of actual effective divisors and weighted multiplicity tuples. -/
def weightedEffectiveDivisorEquiv (N n : Nat) (hn : n≤N) :
    WeightedTuples (fun P : BoundedPlaces k K N => placeDegree k K P.val) n ≃
      {D : DivisorA k K // IsEffective k K D ∧ deg k K D=(n:ℤ)} := by
  classical
  refine
    { toFun := fun f => ⟨boundedDivisor k K N f.val,?_,?_⟩
      invFun := fun D => ⟨fun P => (D.val P.val).toNat,?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro P
    rw [boundedDivisor_apply]
    split_ifs <;> positivity
  · rw [boundedDivisor_degree]
    exact_mod_cast f.property
  · have h := congrArg (deg k K) (boundedDivisor_reconstruct k K N D.val D.property.1
      (by rw [D.property.2]; exact_mod_cast hn))
    rw [boundedDivisor_degree,D.property.2] at h
    exact_mod_cast h
  · intro f
    apply Subtype.ext
    funext P
    change (boundedDivisor k K N f.val P.val).toNat=f.val P
    rw [boundedDivisor_apply,dif_pos P.property,Int.toNat_natCast]
  · intro D
    apply Subtype.ext
    exact boundedDivisor_reconstruct k K N D.val D.property.1
      (by rw [D.property.2]; exact_mod_cast hn)

/-- The finite closed-place Euler product has precisely the genuine zeta coefficients through its cutoff. -/
theorem finite_place_euler_coefficient (N n : Nat) (hn : n≤N) :
    PowerSeries.coeff n (∏ P : BoundedPlaces k K N, geometricWeight (placeDegree k K P.val))=
      (effectiveCount k K n:ℤ) := by
  rw [coefficient_weighted_product (fun P : BoundedPlaces k K N => placeDegree k K P.val)
    (fun P => placeDegree_pos k K P.val) n]
  exact_mod_cast Nat.card_congr (weightedEffectiveDivisorEquiv k K N n hn)

end Mathproof.Problem18EffectiveDivisorEuler20260930
end
end

-- Module 1260/1686: Mathproof.Meta.Problem18EulerFiniteSeries20260930
/-
Clean-room rewrite (2026-10-04); no third-party code.
-/
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Finite products of local Euler factors and their logarithmic derivatives. -/

noncomputable section
namespace Mathproof.Problem18EulerFiniteSeries20260930
open PowerSeries Problem18EulerLocalSeries20260930
open scoped PowerSeries
variable {R : Type*} [CommRing R]

/-- Logarithmic derivative of a product of local factors over a finset. -/
private theorem X_mul_derivative_finset_prod {κ : Type*} (s : Finset κ) (d : κ → Nat)
    (hd : ∀ i, d i ≠ 0) (z : κ → R) :
    X * PowerSeries.derivative (R := R) (∏ i ∈ s, localEuler (d i) (z i)) =
      (∏ i ∈ s, localEuler (d i) (z i)) *
        ∑ i ∈ s, PowerSeries.C (d i : R) * (localEuler (d i) (z i) - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Derivation.map_one_eq_zero]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Derivation.leibniz, smul_eq_mul,
      smul_eq_mul]
    have hloc := X_mul_derivativeFun_localEuler (z a) (hd a)
    linear_combination (localEuler (d a) (z a)) * ih +
      (∏ i ∈ s, localEuler (d i) (z i)) * hloc

variable {ι : Type*} [Fintype ι]

def finiteEulerProduct (d : ι → Nat) (z : ι → R) : PowerSeries R :=
  ∏ i, localEuler (d i) (z i)

def finiteEulerLogDerivative (d : ι → Nat) (z : ι → R) : PowerSeries R :=
  ∑ i, PowerSeries.C (d i:R)*(localEuler (d i) (z i)-1)

theorem finiteEuler_derivative (d : ι → Nat) (hd : ∀ i, d i≠0) (z : ι → R) :
    X*PowerSeries.derivative (R := R) (finiteEulerProduct d z)=
      finiteEulerProduct d z*finiteEulerLogDerivative d z :=
  X_mul_derivative_finset_prod Finset.univ d hd z

theorem coeff_finiteEulerLogDerivative (d : ι → Nat) (hd : ∀ i, d i≠0)
    (z : ι → R) {n : Nat} (hn : n≠0) :
    coeff n (finiteEulerLogDerivative d z)=
      ∑ i, if d i∣n then (d i:R)*z i^(n/d i) else 0 := by
  rw [finiteEulerLogDerivative, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_C_mul, map_sub, coeff_localEuler (z i) (hd i), coeff_one, if_neg hn, sub_zero]
  split_ifs <;> simp

theorem constantCoeff_finiteEulerLogDerivative (d : ι → Nat) (hd : ∀ i, d i≠0)
    (z : ι → R) : constantCoeff (finiteEulerLogDerivative d z)=0 := by
  rw [finiteEulerLogDerivative, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_C_mul, map_sub,
    coeff_localEuler (z i) (hd i), coeff_one, if_pos (dvd_zero _), if_pos rfl, Nat.zero_div,
    pow_zero, sub_self, mul_zero]

end Mathproof.Problem18EulerFiniteSeries20260930
end
end

-- Module 1261/1686: Mathproof.Meta.Problem18EulerReciprocalRoots20260930
/-
Clean-room rewrite (2026-10-04); no third-party code.
-/
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Reciprocal roots of a complex polynomial with constant term one, and the resulting
power-sum formula for its formal logarithmic derivative. -/

namespace Mathproof.Problem18EulerReciprocalRoots20260930
open Polynomial PowerSeries Problem18EulerLocalSeries20260930
open scoped BigOperators PowerSeries

/-- The local logarithmic-derivative term `-aX/(1-aX)`. -/
noncomputable def reciprocalRootLogTerm (a : ℂ) : PowerSeries ℂ :=
  PowerSeries.C (-a) * PowerSeries.X * localEuler 1 a

noncomputable def reciprocalRootLogDerivative
    (s : Multiset ℂ) : PowerSeries ℂ :=
  (s.map reciprocalRootLogTerm).sum

private theorem coeff_logTerm (a : ℂ) {n : Nat} (hn : n ≠ 0) :
    PowerSeries.coeff n (reciprocalRootLogTerm a) = -a ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [reciprocalRootLogTerm, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
    coeff_localEuler a one_ne_zero, if_pos (one_dvd _), Nat.div_one]
  ring

private theorem constantCoeff_logTerm (a : ℂ) :
    PowerSeries.constantCoeff (reciprocalRootLogTerm a) = 0 := by
  simp [reciprocalRootLogTerm]

theorem coeff_reciprocalRootLogDerivative
    (s : Multiset ℂ) {n : Nat} (hn : n ≠ 0) :
    PowerSeries.coeff n (reciprocalRootLogDerivative s) =
      -(s.map (fun a ↦ a ^ n)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [reciprocalRootLogDerivative]
  | cons a s ih =>
    rw [reciprocalRootLogDerivative] at ih ⊢
    rw [Multiset.map_cons, Multiset.sum_cons, map_add, ih, coeff_logTerm a hn,
      Multiset.map_cons, Multiset.sum_cons]
    ring

theorem constantCoeff_reciprocalRootLogDerivative
    (s : Multiset ℂ) :
    PowerSeries.constantCoeff (reciprocalRootLogDerivative s) = 0 := by
  induction s using Multiset.induction_on with
  | empty => simp [reciprocalRootLogDerivative]
  | cons a s ih =>
    rw [reciprocalRootLogDerivative] at ih ⊢
    rw [Multiset.map_cons, Multiset.sum_cons, map_add, ih, constantCoeff_logTerm, add_zero]

/-- Formal product `∏ (1 - aX)` over a multiset. -/
private noncomputable def factorProd (s : Multiset ℂ) : PowerSeries ℂ :=
  (s.map fun a => (1 - PowerSeries.C a * PowerSeries.X : PowerSeries ℂ)).prod

private theorem X_mul_derivative_factorProd (s : Multiset ℂ) :
    PowerSeries.X * PowerSeries.derivative (R := ℂ) (factorProd s) =
      factorProd s * reciprocalRootLogDerivative s := by
  induction s using Multiset.induction_on with
  | empty =>
    simp [factorProd, reciprocalRootLogDerivative, Derivation.map_one_eq_zero]
  | cons a s ih =>
    rw [factorProd] at ih ⊢
    rw [reciprocalRootLogDerivative] at ih ⊢
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have hda : PowerSeries.derivative (R := ℂ) (1 - PowerSeries.C a * PowerSeries.X : PowerSeries ℂ) =
        -PowerSeries.C a := by
      simp [Derivation.map_one_eq_zero, Derivation.leibniz]
    have hinv := localEuler_mul_one_sub a (e := 1) one_ne_zero
    rw [pow_one] at hinv
    have hneg : PowerSeries.C (-a) = -PowerSeries.C a := map_neg _ _
    rw [hda, reciprocalRootLogTerm]
    linear_combination (1 - PowerSeries.C a * PowerSeries.X) * ih +
      (-(PowerSeries.C (-a) * PowerSeries.X) *
        (s.map fun a => (1 - PowerSeries.C a * PowerSeries.X : PowerSeries ℂ)).prod) * hinv +
      (-(PowerSeries.X *
        (s.map fun a => (1 - PowerSeries.C a * PowerSeries.X : PowerSeries ℂ)).prod)) * hneg

/-- Reflecting `∏ (X - a)` in its degree gives `∏ (1 - aX)`. -/
private theorem reflect_prod_X_sub_C (s : Multiset ℂ) :
    (s.map fun a => (Polynomial.X - Polynomial.C a : ℂ[X])).prod.natDegree ≤ s.card ∧
    reflect s.card (s.map fun a => (Polynomial.X - Polynomial.C a : ℂ[X])).prod =
      (s.map fun a => (1 - Polynomial.C a * Polynomial.X : ℂ[X])).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    obtain ⟨hdeg, hrefl⟩ := ih
    have h1 : (Polynomial.X - Polynomial.C a : ℂ[X]).natDegree ≤ 1 :=
      (natDegree_X_sub_C a).le
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    constructor
    · calc _ ≤ (Polynomial.X - Polynomial.C a : ℂ[X]).natDegree
            + (s.map fun a => (Polynomial.X - Polynomial.C a : ℂ[X])).prod.natDegree :=
            natDegree_mul_le
        _ ≤ s.card + 1 := by omega
    · rw [add_comm, reflect_mul _ _ h1 hdeg, hrefl, reflect_sub, reflect_C]
      have hX : reflect 1 (Polynomial.X : ℂ[X]) = 1 := by
        simp
      rw [hX, pow_one]

/-- A complex polynomial with constant term one is the product of `1 - aX` over the roots
of its reverse. -/
private theorem polynomial_eq_factor_prod (P : ℂ[X]) (hP : P.coeff 0 = 1) :
    P = (P.reverse.roots.map fun a => (1 - Polynomial.C a * Polynomial.X : ℂ[X])).prod := by
  have hP0 : P.coeff 0 ≠ 0 := by rw [hP]; exact one_ne_zero
  have htr : P.natTrailingDegree = 0 := natTrailingDegree_eq_zero.mpr (Or.inr hP0)
  have hmonic : P.reverse.Monic := by
    rw [Monic, reverse_leadingCoeff, trailingCoeff, htr, hP]
  have hdeg : P.reverse.natDegree = P.natDegree := by
    rw [reverse_natDegree, htr, Nat.sub_zero]
  have hcard : P.reverse.roots.card = P.natDegree := by
    rw [IsAlgClosed.card_roots_eq_natDegree, hdeg]
  have hsplit := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic
    (by rw [hcard, hdeg])
  have hrev : P = reflect P.natDegree P.reverse := by
    rw [reverse, reflect_reflect]
  rw [← (reflect_prod_X_sub_C P.reverse.roots).2, hsplit, hcard]
  exact hrev

private theorem coe_factor_prod (s : Multiset ℂ) :
    (((s.map fun a => (1 - Polynomial.C a * Polynomial.X : ℂ[X])).prod : ℂ[X]) :
        PowerSeries ℂ) = factorProd s := by
  induction s using Multiset.induction_on with
  | empty => simp [factorProd]
  | cons a s ih =>
    rw [factorProd] at ih ⊢
    simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.coe_mul, ih,
      Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_C, Polynomial.coe_X]

/-- The actual polynomial satisfies the reciprocal-root logarithmic derivative identity. -/
theorem polynomial_logarithmic_derivative (P : ℂ[X]) (hP : P.coeff 0=1) :
    PowerSeries.X*PowerSeries.derivative (R := ℂ) (P:PowerSeries ℂ)=
      (P:PowerSeries ℂ)*reciprocalRootLogDerivative P.reverse.roots := by
  have h : (P : PowerSeries ℂ) = factorProd P.reverse.roots := by
    conv_lhs => rw [polynomial_eq_factor_prod P hP]
    exact coe_factor_prod _
  rw [h]
  exact X_mul_derivative_factorProd _

/-- The multiset of reciprocal roots has at most the actual polynomial degree. -/
theorem reciprocal_roots_card_le (P : ℂ[X]) : P.reverse.roots.card≤P.natDegree :=
  (card_roots' _).trans (reverse_natDegree_le P)

end Mathproof.Problem18EulerReciprocalRoots20260930
end

-- Module 1262/1686: Mathproof.Meta.Problem18ZetaSeriesRoots20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Exact power-sum coefficients of the actual rational zeta expression. -/
noncomputable section
namespace Mathproof.Problem18ZetaSeriesRoots20260930
open PowerSeries Problem18EulerLocalSeries20260930 Problem18EulerReciprocalRoots20260930
open scoped PowerSeries

def rationalZetaSeries (P : Polynomial ℂ) (q : ℂ) : ℂ⟦X⟧ :=
  (P:ℂ⟦X⟧)*localEuler 1 1*localEuler 1 q

def rationalZetaLog (P : Polynomial ℂ) (q : ℂ) : ℂ⟦X⟧ :=
  reciprocalRootLogDerivative P.reverse.roots+(localEuler 1 1-1)+(localEuler 1 q-1)

/-- The exact denominator relation determines the actual rational series. -/
theorem eq_rationalZetaSeries_of_denominator (P : Polynomial ℂ) (q : ℂ) (Z : ℂ⟦X⟧)
    (hZ : (P:ℂ⟦X⟧)=(1-X)*(1-C q*X)*Z) : Z=rationalZetaSeries P q := by
  have h1 : localEuler 1 (1:ℂ)*(1-X)=1 := by
    simpa using localEuler_mul_one_sub (1:ℂ) (e:=1) one_ne_zero
  have hq : localEuler 1 q*(1-C q*X)=1 := by
    simpa using localEuler_mul_one_sub q (e:=1) one_ne_zero
  unfold rationalZetaSeries
  rw [hZ]
  calc
    Z=1*1*Z := by ring
    _ = (localEuler 1 (1:ℂ)*(1-X))*(localEuler 1 q*(1-C q*X))*Z := by rw [h1,hq]
    _ = _ := by ring

/-- Its division-free logarithmic derivative is the numerator contribution plus the two poles. -/
theorem rationalZeta_derivative (P : Polynomial ℂ) (hP : P.coeff 0=1) (q : ℂ) :
    X*PowerSeries.derivative (R := ℂ) (rationalZetaSeries P q)=
      rationalZetaSeries P q*rationalZetaLog P q := by
  have hp := polynomial_logarithmic_derivative P hP
  have h1 := X_mul_derivativeFun_localEuler (1:ℂ) (e:=1) one_ne_zero
  have hq := X_mul_derivativeFun_localEuler q (e:=1) one_ne_zero
  simp only [Nat.cast_one,map_one,one_mul] at h1 hq
  unfold rationalZetaSeries rationalZetaLog
  rw [Derivation.leibniz,Derivation.leibniz]
  simp only [smul_eq_mul]
  linear_combination (localEuler 1 (1:ℂ)*localEuler 1 q)*hp +
    ((P:ℂ⟦X⟧)*localEuler 1 q)*h1 + ((P:ℂ⟦X⟧)*localEuler 1 1)*hq

/-- Positive logarithmic-derivative coefficients are q^n+1 minus the genuine reciprocal-root sum. -/
theorem coeff_rationalZetaLog (P : Polynomial ℂ) (q : ℂ) {n : Nat} (hn : n≠0) :
    coeff n (rationalZetaLog P q)=q^n+1-(P.reverse.roots.map (fun α => α^n)).sum := by
  rw [rationalZetaLog,map_add,map_add,coeff_reciprocalRootLogDerivative _ hn,
    map_sub,map_sub,coeff_localEuler (1:ℂ) one_ne_zero,
    coeff_localEuler q one_ne_zero,PowerSeries.coeff_one,if_neg hn]
  simp only [one_dvd,if_true,Nat.div_one,one_pow,sub_zero]
  ring

/-- The logarithmic derivative has zero constant coefficient. -/
theorem constantCoeff_rationalZetaLog (P : Polynomial ℂ) (q : ℂ) :
    constantCoeff (rationalZetaLog P q)=0 := by
  rw [rationalZetaLog,map_add,map_add,constantCoeff_reciprocalRootLogDerivative,
    map_sub,map_sub]
  have h1 : constantCoeff (localEuler 1 (1:ℂ))=1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,coeff_localEuler (1:ℂ) one_ne_zero]
    simp
  have hq : constantCoeff (localEuler 1 q)=1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,coeff_localEuler q one_ne_zero]
    simp
  rw [h1,hq,map_one]
  ring

end Mathproof.Problem18ZetaSeriesRoots20260930
end
end

-- Module 1263/1686: Mathproof.Meta.Problem18ZetaClosedPointPowerSum20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Actual closed-place counts are reciprocal-root power sums of the RR numerator. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18ZetaClosedPointPowerSum20260930
open FunctionField FunctionField.Chart Module PowerSeries
open Problem18BoundedPlaceFiniteness20260930 Problem18DivisorZetaRationality20260930
  Problem18WeightedDivisorSeries20260930 Problem18EffectiveDivisorEuler20260930
  Problem18EulerLocalSeries20260930 Problem18EulerFiniteSeries20260930
  Problem18ZetaSeriesRoots20260930
open scoped Polynomial RatFunc PowerSeries
variable (k K : Type*) [Field k] [Field K] [Finite k]
  [Algebra k K] [Algebra k[X] K] [Algebra k⟮X⟯ K] [IsScalarTower k k[X] K]
  [IsScalarTower k[X] k⟮X⟯ K] [_root_.FunctionField k K]
  [Algebra.IsSeparable k⟮X⟯ K] [FunctionField.IsFullConstantField k K]

/-- The actual integer divisor series, with coefficients embedded in the complex numbers. -/
def complexDivisorZeta : ℂ⟦X⟧ := PowerSeries.map (Int.castRingHom ℂ) (divisorZeta k K)

/-- Mapping the literal geometric series gives the actual local Euler factor. -/
theorem map_geometricWeight (d : Nat) (hd : d≠0) :
    PowerSeries.map (Int.castRingHom ℂ) (geometricWeight d)=localEuler d (1:ℂ) := by
  ext n
  simp [geometricWeight,coeff_localEuler _ hd]

/-- The finite Euler product agrees with the actual divisor series to its cutoff. -/
theorem complex_finite_euler_coeff (N n : Nat) (hn : n≤N) :
    coeff n (finiteEulerProduct (fun P : BoundedPlaces k K N => placeDegree k K P.val)
      (fun _ => (1:ℂ)))=coeff n (complexDivisorZeta k K) := by
  have he : finiteEulerProduct (fun P : BoundedPlaces k K N => placeDegree k K P.val)
      (fun _ => (1:ℂ))=PowerSeries.map (Int.castRingHom ℂ)
        (∏ P : BoundedPlaces k K N, geometricWeight (placeDegree k K P.val)) := by
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro P _
    exact (map_geometricWeight _ (Nat.ne_of_gt (placeDegree_pos k K P.val))).symm
  rw [he,PowerSeries.coeff_map,finite_place_euler_coefficient k K N n hn]
  simp [complexDivisorZeta,divisorZeta]

/-- The constant term counts the unique zero effective divisor. -/
theorem complex_divisor_coeff_zero : coeff 0 (complexDivisorZeta k K)=1 := by
  rw [← complex_finite_euler_coeff k K 0 0 le_rfl,coeff_zero_eq_constantCoeff_apply,
    finiteEulerProduct,map_prod]
  apply Finset.prod_eq_one
  intro P _
  rw [← coeff_zero_eq_constantCoeff_apply,coeff_localEuler (1:ℂ)
    (Nat.ne_of_gt (placeDegree_pos k K P.val))]
  simp

/-- The actual closed-point divisor sum, finite because all its places have degree at most n. -/
def closedPointSum (n : Nat) : Nat :=
  ∑ P : BoundedPlaces k K n, if placeDegree k K P.val∣n then placeDegree k K P.val else 0

/-- Any actual numerator identity gives the exact closed-point power-sum formula. -/
theorem closed_point_power_sum (P : ℂ[X])
    (hP : (P:ℂ⟦X⟧)=(1-X)*(1-C (Nat.card k:ℂ)*X)*complexDivisorZeta k K)
    (n : Nat) (hn : n≠0) :
    (closedPointSum k K n:ℂ)=(Nat.card k:ℂ)^n+1-
      (P.reverse.roots.map (fun α => α^n)).sum := by
  have hz0 : constantCoeff (complexDivisorZeta k K)=1 := by
    simpa only [coeff_zero_eq_constantCoeff_apply] using complex_divisor_coeff_zero k K
  have hp0 : P.coeff 0=1 := by
    have h := congrArg (constantCoeff) hP
    simpa only [map_mul,map_sub,map_one,constantCoeff_X,map_zero,constantCoeff_C,sub_zero,mul_zero,one_mul,Polynomial.constantCoeff_coe,hz0] using h
  have hZ := eq_rationalZetaSeries_of_denominator P (Nat.card k:ℂ) _ hP
  let d : BoundedPlaces k K n → Nat := fun Q => placeDegree k K Q.val
  have hd : ∀ Q, d Q≠0 := fun Q => Nat.ne_of_gt (placeDegree_pos k K Q.val)
  have he := coeff_logDerivative_eq_of_coeff_eq_up_to
    (finiteEuler_derivative d hd (fun _ => (1:ℂ))) (rationalZeta_derivative P hp0 _)
    (constantCoeff_finiteEulerLogDerivative d hd (fun _ => (1:ℂ)))
    (constantCoeff_rationalZetaLog P _) (by
      rw [complex_finite_euler_coeff k K n 0 (Nat.zero_le n),complex_divisor_coeff_zero])
    (N:=n) (fun j hj => by
      rw [complex_finite_euler_coeff k K n j hj,hZ]) (n:=n) le_rfl
  rw [coeff_finiteEulerLogDerivative d hd _ hn,coeff_rationalZetaLog P _ hn] at he
  simpa [closedPointSum,d,Nat.cast_sum,Nat.cast_ite] using he

/-- Riemann--Roch provides one bounded-degree numerator for every closed-point power sum. -/
theorem exists_closed_point_numerator (B : DivisorA k K) (hB : deg k K B=1) :
    ∃ P : ℂ[X], P.natDegree≤2*genus k K ∧ P.coeff 0=1 ∧
      ∀ n : Nat, n≠0 → (closedPointSum k K n:ℂ)=(Nat.card k:ℂ)^n+1-
        (P.reverse.roots.map (fun α => α^n)).sum := by
  obtain ⟨P,hdeg,hP⟩ := divisor_zeta_rational k K B hB
  let Q := P.map (Int.castRingHom ℂ)
  have hQ : (Q:ℂ⟦X⟧)=(1-X)*(1-C (Nat.card k:ℂ)*X)*complexDivisorZeta k K := by
    have h := congrArg (PowerSeries.map (Int.castRingHom ℂ)) hP
    simpa [Q,Polynomial.polynomial_map_coe,complexDivisorZeta] using h
  have hz0 : constantCoeff (complexDivisorZeta k K)=1 := by
    simpa only [coeff_zero_eq_constantCoeff_apply] using complex_divisor_coeff_zero k K
  refine ⟨Q,Polynomial.natDegree_map_le.trans hdeg,?_,?_⟩
  · have h := congrArg (constantCoeff) hQ
    simpa only [map_mul,map_sub,map_one,constantCoeff_X,map_zero,constantCoeff_C,sub_zero,mul_zero,one_mul,Polynomial.constantCoeff_coe,hz0] using h
  · exact closed_point_power_sum k K Q hQ

end Mathproof.Problem18ZetaClosedPointPowerSum20260930
end
end

-- Module 1264/1686: Mathproof.Meta.Problem18ConstantRationalPointCount20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Actual rational-place counts under constant extension equal the closed-point divisor sum. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18ConstantRationalPointCount20260930
open Module FunctionField FunctionField.Chart
open Problem18PlaceRestriction20260930 Problem18RationalPlaceDescent20260930
  Problem18ConstantFieldDegree20260930 Problem18ConstantPlaceFiberCount20260930
  Problem18PlaceResidueRestriction20260930 Problem18BoundedPlaceFiniteness20260930
  Problem18EffectiveDivisorEuler20260930 Problem18ZetaClosedPointPowerSum20260930
open scoped Polynomial RatFunc
variable (k F E L : Type*) [Field k] [Field F] [Field E] [Field L]
  [Algebra k F] [Algebra k E] [Algebra k L] [Algebra F L] [Algebra E L]
  [IsScalarTower k F L] [IsScalarTower k E L] [Finite k] [Finite E] [FiniteDimensional F L]
  [FunctionField.IsFullConstantField k F]
  [Algebra k[X] F] [Algebra k⟮X⟯ F] [IsScalarTower k k[X] F]
  [IsScalarTower k[X] k⟮X⟯ F] [_root_.FunctionField k F] [Algebra.IsSeparable k⟮X⟯ F]

/-- The rationality criterion is exact, using both the residue embedding and complete splitting. -/
theorem rational_iff_restriction_degree_dvd (hgen : constantCompositum F E L=⊤)
    (Q : Place E L) : Q.degree=1 ↔
      (restrictPlace k F L (forgetConstants k E L Q)).degree ∣ finrank k E := by
  constructor
  · exact rational_restriction_degree_dvd k F L E Q
  · intro hd
    exact (constant_place_fiber_card_and_rational k F E L hgen _ hd).2 Q rfl

/-- The exact count of rational places after extension of constants. -/
theorem constant_rational_place_count (hgen : constantCompositum F E L=⊤) :
    Nat.card {Q : Place E L // Q.degree=1}=closedPointSum k F (finrank k E) := by
  classical
  let m := finrank k E
  have hm : 0< m := finrank_pos (R:=k) (M:=E)
  let f : Place E L → PlaceA k F := fun Q =>
    (chartToPlace k F).symm (restrictPlace k F L (forgetConstants k E L Q))
  let S := {P : PlaceA k F // placeDegree k F P ∣ m}
  have hd (Q : Place E L) : placeDegree k F (f Q)=
      (restrictPlace k F L (forgetConstants k E L Q)).degree := by
    rw [placeDegree_eq]; simp [f]
  let e := Equiv.sigmaSubtypeFiberEquivSubtype f (p:=fun Q => Q.degree=1)
    (q:=fun P => placeDegree k F P∣m) (fun Q => by
      rw [hd]; exact rational_iff_restriction_degree_dvd k F E L hgen Q)
  let T := {P : BoundedPlaces k F m // placeDegree k F P.val∣m}
  let eST : S ≃ T :=
    { toFun := fun P => ⟨⟨P.val,Nat.le_of_dvd hm P.property⟩,P.property⟩
      invFun := fun P => ⟨P.val.val,P.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  letI : Fintype S := Fintype.ofEquiv T eST.symm
  have hcard (P : S) : Nat.card {Q : Place E L // f Q=P.val}=placeDegree k F P.val := by
    have heq : ∀ Q : Place E L, f Q=P.val ↔
        restrictPlace k F L (forgetConstants k E L Q)=chartToPlace k F P.val := by
      intro Q
      exact (Equiv.symm_apply_eq (chartToPlace k F)).trans Iff.rfl
    rw [Nat.card_congr (Equiv.subtypeEquivRight heq),placeDegree_eq]
    exact (constant_place_fiber_card_and_rational k F E L hgen _
      (by simpa only [← placeDegree_eq] using P.property)).1
  letI (P : S) : Finite {Q : Place E L // f Q=P.val} :=
    Nat.finite_of_card_ne_zero (by rw [hcard P]; exact Nat.ne_of_gt (placeDegree_pos k F P.val))
  rw [← Nat.card_congr e,Nat.card_sigma]
  simp_rw [hcard]
  change (∑ P : S, placeDegree k F P.val)=_
  rw [Fintype.sum_equiv eST (fun P : S => placeDegree k F P.val)
    (fun P : T => placeDegree k F P.val.val) (fun _ => rfl)]
  unfold closedPointSum
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp [m]) (fun P : BoundedPlaces k F m => placeDegree k F P.val)).symm

end Mathproof.Problem18ConstantRationalPointCount20260930
end
end

-- Module 1265/1686: Mathproof.Meta.Problem18Claude.Problem18CurveCoverAverage20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Bombieri's cover averaging, in an abstract cover: a two-sided count of rational places
of a curve `C/K0` from the twisted upper bounds of a Galois cover `L/K0(X)` with constants `E`. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18CurveCoverAverage20261001
open Module FunctionField FunctionField.Chart
open Problem18ConstantFieldDegree20260930 Problem18PlaceRestriction20260930
  Problem18RationalPlaceDescent20260930 Problem18PlaceResidueRestriction20260930
  Problem18ConstantRationalLift20260930 Problem18ConstantRationalPointCount20260930
  Problem18FiniteCoverAverage20260930 Problem18ArithmeticFrobeniusDescent20260930
  Problem18ArithmeticTwistChart20260930 Problem18ArithmeticTwistedPointUpper20260930
  Problem18GaloisPlaceAction20260930 Problem18PlaceAutomorphism20260930
open scoped Polynomial RatFunc
attribute [local instance] Polynomial.algebra

/-! ### Generic compositum and restriction lemmas -/

section Compositum
variable (F E L : Type*) [Field F] [Field E] [Field L] [Algebra F L] [Algebra E L]

/-- Constants land in the compositum. -/
def compositumConstants : E →+* constantCompositum F E L :=
  (algebraMap E L).codRestrict (constantCompositum F E L).toSubring
    (algebraMap_mem_constantCompositum F E L)

instance compositumAlgebra : Algebra E (constantCompositum F E L) :=
  (compositumConstants F E L).toAlgebra

instance compositumTower : IsScalarTower E (constantCompositum F E L) L :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem compositum_generated :
    constantCompositum F E (constantCompositum F E L) = ⊤ := by
  let C := constantCompositum F E L
  have htop : (⊤ : IntermediateField F C).map C.val = C := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩; exact y.property
    · intro hx; exact ⟨⟨x,hx⟩,trivial,rfl⟩
  apply IntermediateField.map_injective C.val
  rw [htop,constantCompositum_def,IntermediateField.adjoin_map]
  have hrange : C.val '' Set.range (algebraMap E C) = Set.range (algebraMap E L) := by
    ext x
    constructor
    · rintro ⟨y,⟨c,rfl⟩,rfl⟩; exact ⟨c,rfl⟩
    · rintro ⟨c,rfl⟩; exact ⟨algebraMap E C c,⟨c,rfl⟩,rfl⟩
  rw [hrange]
  exact (constantCompositum_def F E L).symm

end Compositum

section TowerConstants
variable (k F E L : Type*) [Field k] [Field F] [Field E] [Field L]
  [Algebra k F] [Algebra k E] [Algebra k L] [Algebra F L] [Algebra E L]
  [IsScalarTower k F L] [IsScalarTower k E L]

instance compositumTowerConstants : IsScalarTower k E (constantCompositum F E L) :=
  IsScalarTower.of_algebraMap_eq fun c => by
    apply Subtype.ext
    change algebraMap k L c = algebraMap E L (algebraMap k E c)
    exact IsScalarTower.algebraMap_apply k E L c

end TowerConstants

section Restriction
variable (k F M L : Type*) [Field k] [Field F] [Field M] [Field L]
  [Algebra k F] [Algebra k M] [Algebra k L] [Algebra F M] [Algebra M L] [Algebra F L]
  [IsScalarTower k F M] [IsScalarTower k M L] [IsScalarTower k F L] [IsScalarTower F M L]
  [Algebra.IsAlgebraic F M] [Algebra.IsAlgebraic M L] [Algebra.IsAlgebraic F L]

/-- Restriction of places is transitive. -/
theorem restrict_trans (v : Place k L) :
    restrictPlace k F M (restrictPlace k M L v) = restrictPlace k F L v := by
  ext x
  change x ∈ restrictPlace k F M (restrictPlace k M L v) ↔ x ∈ restrictPlace k F L v
  rw [mem_restrictPlace, mem_restrictPlace, mem_restrictPlace,
    ← IsScalarTower.algebraMap_apply F M L]

end Restriction

section Forget
variable (k E F L : Type*) [Field k] [Field E] [Field F] [Field L]
  [Algebra k E] [Algebra k F] [Algebra k L] [Algebra E F] [Algebra E L] [Algebra F L]
  [IsScalarTower k E F] [IsScalarTower k E L] [IsScalarTower k F L] [IsScalarTower E F L]
  [Algebra.IsAlgebraic F L]

/-- Forgetting constants commutes with restriction. -/
theorem restrict_forget (Q : Place E L) :
    restrictPlace k F L (forgetConstants k E L Q) =
      forgetConstants k E F (restrictPlace E F L Q) := by
  ext x
  change x ∈ restrictPlace k F L (forgetConstants k E L Q) ↔ x ∈ restrictPlace E F L Q
  rw [mem_restrictPlace, mem_restrictPlace]
  rfl

end Forget

section Fixed
variable {A L : Type*} [Field A] [Field L] [Algebra A L]

/-- The actual fixed points of one automorphism. -/
def fixedPoints (τ : L ≃ₐ[A] L) : IntermediateField A L :=
  IntermediateField.fixedField (Subgroup.zpowers τ)

theorem mem_fixedPoints (τ : L ≃ₐ[A] L) (x : L) : x ∈ fixedPoints τ ↔ τ x = x := by
  rw [fixedPoints, IntermediateField.mem_fixedField_iff]
  constructor
  · intro h
    exact h τ (Subgroup.mem_zpowers τ)
  · intro h f hf
    have hs := (Subgroup.zpowers_le.mpr
      (show τ ∈ MulAction.stabilizer (L ≃ₐ[A] L) x from h)) hf
    exact hs

/-- Restriction of a ring automorphism to a stable intermediate field. -/
def restrictEquiv (S : IntermediateField A L) (θ : L ≃+* L)
    (h1 : ∀ x ∈ S, θ x ∈ S) (h2 : ∀ x ∈ S, θ.symm x ∈ S) : S ≃+* S where
  toFun x := ⟨θ x, h1 x x.2⟩
  invFun x := ⟨θ.symm x, h2 x x.2⟩
  left_inv x := Subtype.ext (θ.symm_apply_apply x)
  right_inv x := Subtype.ext (θ.apply_symm_apply x)
  map_mul' x y := Subtype.ext (map_mul θ (x : L) (y : L))
  map_add' x y := Subtype.ext (map_add θ (x : L) (y : L))

theorem restrictEquiv_apply (S : IntermediateField A L) (θ : L ≃+* L)
    (h1 : ∀ x ∈ S, θ x ∈ S) (h2 : ∀ x ∈ S, θ.symm x ∈ S) (x : S) :
    ((restrictEquiv S θ h1 h2 x : S) : L) = θ x := rfl

end Fixed

section RatFuncFixed
variable {K0 L : Type*} [Field K0] [Field L] [Algebra K0 L] [Algebra K0⟮X⟯ L]
  [IsScalarTower K0 K0⟮X⟯ L]

/-- A constant-linear automorphism fixing the coordinate fixes all rational functions. -/
theorem fixes_ratFunc (θ : L ≃ₐ[K0] L)
    (hx : θ (algebraMap K0⟮X⟯ L RatFunc.X) = algebraMap K0⟮X⟯ L RatFunc.X) (b : K0⟮X⟯) :
    θ (algebraMap K0⟮X⟯ L b) = algebraMap K0⟮X⟯ L b := by
  let f := IsScalarTower.toAlgHom K0 K0⟮X⟯ L
  have ht : (fixedPoints θ).comap f = ⊤ := by
    apply top_unique
    rw [← RatFunc.adjoin_X]
    apply IntermediateField.adjoin_le_iff.mpr
    rintro x (rfl : x = RatFunc.X)
    exact (mem_fixedPoints θ _).mpr hx
  have hb : b ∈ (fixedPoints θ).comap f := by rw [ht]; trivial
  exact (mem_fixedPoints θ _).mp hb

/-- Every intermediate field containing the coordinate contains all rational functions. -/
theorem ratFunc_mem (S : IntermediateField K0 L)
    (hX : algebraMap K0⟮X⟯ L RatFunc.X ∈ S) (b : K0⟮X⟯) : algebraMap K0⟮X⟯ L b ∈ S := by
  let f := IsScalarTower.toAlgHom K0 K0⟮X⟯ L
  have ht : S.comap f = ⊤ := by
    apply top_unique
    rw [← RatFunc.adjoin_X]
    apply IntermediateField.adjoin_le_iff.mpr
    rintro x (rfl : x = RatFunc.X)
    exact hX
  have hb : b ∈ S.comap f := by rw [ht]; trivial
  exact hb

end RatFuncFixed

/-! ### Degree of a place over a rational place of the rational function field -/

section DegreeBound
variable (K0 H : Type*) [Field K0] [Field H] [Algebra K0 H] [Algebra K0⟮X⟯ H]
  [IsScalarTower K0 K0⟮X⟯ H] [FiniteDimensional K0⟮X⟯ H]

/-- Residue-independent lifts are independent over `K0(X)` at a place above a rational place. -/
theorem residue_card_le (R : Place K0 H)
    (hP : (restrictPlace K0 K0⟮X⟯ H R).degree = 1) (s : Finset R.residueField)
    (hs : LinearIndependent K0 (fun i : s => (i : R.residueField))) :
    s.card ≤ finrank K0⟮X⟯ H := by
  classical
  let P := restrictPlace K0 K0⟮X⟯ H R
  have hlift : ∀ i : s, ∃ b : R.toValuationSubring, IsLocalRing.residue R.toValuationSubring b = (i : R.residueField) :=
    fun i => IsLocalRing.residue_surjective _
  choose b hb using hlift
  let w : s → H := fun i => (b i : H)
  have hwR : ∀ i, R.valuation (w i) ≤ 1 := by
    intro i
    rw [← Valuation.mem_valuationSubring_iff, R.valuationSubring_valuation]
    exact (b i).property
  have hequiv := restrictPlace_valuation_isEquiv K0 K0⟮X⟯ H R
  have hlt : ∀ z : K0⟮X⟯, P.valuation z < 1 ↔ R.valuation (algebraMap K0⟮X⟯ H z) < 1 :=
    fun z => hequiv.lt_one_iff_lt_one
  have hmemP : ∀ z : K0⟮X⟯, P.valuation z ≤ 1 → z ∈ P := by
    intro z hz
    rw [← Valuation.mem_valuationSubring_iff, P.valuationSubring_valuation] at hz
    exact hz
  have hind : LinearIndependent K0⟮X⟯ w := by
    rw [linearIndependent_iff']
    intro t g hg i0 hi0
    by_contra hg0
    obtain ⟨i1,hi1,hmax⟩ := Finset.exists_max_image t (fun i => P.valuation (g i)) ⟨i0,hi0⟩
    have hg1 : g i1 ≠ 0 := by
      intro h
      have h0 := hmax i0 hi0
      rw [h, map_zero] at h0
      exact hg0 ((Valuation.zero_iff _).mp (le_antisymm h0 zero_le))
    let d : s → K0⟮X⟯ := fun i => g i / g i1
    have hdP : ∀ i ∈ t, d i ∈ P := by
      intro i hi
      apply hmemP
      change P.valuation (g i / g i1) ≤ 1
      rw [map_div₀]
      exact div_le_one_of_le₀ (hmax i hi) zero_le
    have hd1 : d i1 = 1 := div_self hg1
    have hdsum : ∑ i ∈ t, algebraMap K0⟮X⟯ H (d i) * w i = 0 := by
      have he : ∑ i ∈ t, algebraMap K0⟮X⟯ H (d i) * w i =
          algebraMap K0⟮X⟯ H (g i1)⁻¹ * ∑ i ∈ t, g i • w i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp only [d, div_eq_mul_inv, map_mul, Algebra.smul_def, map_inv₀]
        ring
      rw [he, hg, mul_zero]
    have happrox : ∀ i : s, ∃ c : K0, i ∈ t →
        P.valuation (d i - algebraMap K0 K0⟮X⟯ c) < 1 := by
      intro i
      by_cases hi : i ∈ t
      · obtain ⟨c,hc⟩ := (degree_one_iff_approximation P).mp hP (d i) (hdP i hi)
        exact ⟨c, fun _ => hc⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose a ha using happrox
    have ha1 : a i1 ≠ 0 := by
      intro h
      have h1 := ha i1 hi1
      rw [hd1, h, map_zero, sub_zero, map_one] at h1
      exact lt_irrefl _ h1
    have hterm : ∀ i ∈ t, R.valuation
        (algebraMap K0⟮X⟯ H (algebraMap K0 K0⟮X⟯ (a i) - d i) * w i) < 1 := by
      intro i hi
      have h1 : R.valuation (algebraMap K0⟮X⟯ H (algebraMap K0 K0⟮X⟯ (a i) - d i)) < 1 := by
        rw [← hlt, Valuation.map_sub_swap]
        exact ha i hi
      rw [map_mul]
      calc R.valuation (algebraMap K0⟮X⟯ H (algebraMap K0 K0⟮X⟯ (a i) - d i)) *
            R.valuation (w i)
          ≤ R.valuation (algebraMap K0⟮X⟯ H (algebraMap K0 K0⟮X⟯ (a i) - d i)) * 1 :=
            mul_le_mul_right (hwR i) _
        _ < 1 := by rw [mul_one]; exact h1
    have hsumlt : R.valuation (∑ i ∈ t, algebraMap K0 H (a i) * w i) < 1 := by
      have he : ∑ i ∈ t, algebraMap K0 H (a i) * w i = ∑ i ∈ t,
          algebraMap K0⟮X⟯ H (algebraMap K0 K0⟮X⟯ (a i) - d i) * w i := by
        have h2 : ∑ i ∈ t, algebraMap K0⟮X⟯ H (algebraMap K0 K0⟮X⟯ (a i) - d i) * w i =
            ∑ i ∈ t, algebraMap K0 H (a i) * w i -
              ∑ i ∈ t, algebraMap K0⟮X⟯ H (d i) * w i := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          rw [map_sub, ← IsScalarTower.algebraMap_apply K0 K0⟮X⟯ H]
          ring
        rw [h2, hdsum, sub_zero]
      rw [he]
      exact Valuation.map_sum_lt' _ zero_lt_one hterm
    let y : R.toValuationSubring := ∑ i ∈ t, algebraMap K0 R.toValuationSubring (a i) * b i
    have hy : algebraMap R.toValuationSubring H y =
        ∑ i ∈ t, algebraMap K0 H (a i) * w i := by
      simp only [y, map_sum, map_mul]
      rfl
    have hres : IsLocalRing.residue R.toValuationSubring y = 0 := by
      rw [residue_zero_iff R y]
      change R.valuation (algebraMap R.toValuationSubring H y) < 1
      rw [hy]
      exact hsumlt
    have hsum0 : ∑ i ∈ t, a i • (i : R.residueField) = 0 := by
      rw [← hres]
      simp only [y, map_sum, map_mul, hb]
      apply Finset.sum_congr rfl
      intro i _
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply K0 R.toValuationSubring R.residueField,
        IsLocalRing.ResidueField.algebraMap_eq]
    exact ha1 (linearIndependent_iff'.mp hs t a hsum0 i1 hi1)
  have hc := hind.fintype_card_le_finrank
  simpa only [Fintype.card_coe] using hc

/-- A place above a rational place of `K0(X)` has positive degree at most `[H : K0(X)]`. -/
theorem degree_le_of_rational_restrict (R : Place K0 H)
    (hP : (restrictPlace K0 K0⟮X⟯ H R).degree = 1) :
    0 < R.degree ∧ R.degree ≤ finrank K0⟮X⟯ H := by
  have hrank : Module.rank K0 R.residueField ≤ (finrank K0⟮X⟯ H : Cardinal) :=
    rank_le (fun s hs => residue_card_le K0 H R hP s hs)
  haveI hfin : Module.Finite K0 R.residueField :=
    Module.rank_lt_aleph0_iff.mp (lt_of_le_of_lt hrank Cardinal.natCast_lt_aleph0)
  refine ⟨?_, Module.finrank_le_of_rank_le hrank⟩
  exact Module.finrank_pos

end DegreeBound

/-! ### Invariant places above rational places are rational -/

section DegreeOne
variable (k E L : Type*) [Field k] [Field E] [Field L]
  [Fintype k] [Finite E] [Algebra k E] [Algebra k L] [Algebra E L]
  [IsScalarTower k E L] [FunctionField.IsFullConstantField E L]
  [Algebra k⟮X⟯ L] [IsScalarTower k k⟮X⟯ L] [_root_.FunctionField k L]
  [Algebra.IsSeparable k⟮X⟯ L]

/-- A place invariant under an arithmetic Frobenius lift of the right order, lying over a
rational place of `k(X)`, is rational, once the cover degree has factorial dividing `[E:k]`. -/
theorem degree_one_of_invariant (θ : L ≃ₐ[k] L)
    (hx : θ (algebraMap k⟮X⟯ L RatFunc.X) = algebraMap k⟮X⟯ L RatFunc.X)
    (hθ : ∀ c : E, θ (algebraMap E L c) =
      algebraMap E L (FiniteField.frobeniusAlgEquivOfAlgebraic k E c))
    (ho : orderOf θ = finrank k E) (D : ℕ)
    (hD : finrank k⟮X⟯ L ≤ D * finrank k E) (hfact : D.factorial ∣ finrank k E)
    (Q : Place E L) (hQ : ∀ x, Q.valuation (θ x) = Q.valuation x)
    (hP : (restrictPlace k k⟮X⟯ L (forgetConstants k E L Q)).degree = 1) :
    Q.degree = 1 := by
  classical
  let H := arithmeticFixedField k L θ
  letI := arithmeticRatFuncAlgebra k E L θ hx
  letI := arithmeticPolyAlgebra k E L θ hx
  letI : IsScalarTower k k[X] H :=
    IsScalarTower.of_algHom ((arithmeticRatFuncHom k E L θ hx).comp
      (IsScalarTower.toAlgHom k k[X] k⟮X⟯))
  letI : IsScalarTower k k⟮X⟯ H := IsScalarTower.of_algHom (arithmeticRatFuncHom k E L θ hx)
  letI : IsScalarTower k[X] k⟮X⟯ H := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower k⟮X⟯ H L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI := (arithmeticChart_finite_separable k E L θ hx).1
  letI := (arithmeticChart_finite_separable k E L θ hx).2
  letI := arithmeticFixedField_full_constants k E L θ hθ
  have hfr := arithmeticFixedField_finrank k E L θ ho
  letI : FiniteDimensional H L := Module.finite_of_finrank_pos (hfr.symm ▸ finrank_pos)
  have hgen := arithmeticFixedField_compositum k E L θ hθ ho
  let R := restrictPlace k H L (forgetConstants k E L Q)
  have hR0 : restrictPlace k k⟮X⟯ H R = restrictPlace k k⟮X⟯ L (forgetConstants k E L Q) :=
    restrict_trans k k⟮X⟯ H L (forgetConstants k E L Q)
  obtain ⟨hpos, hle⟩ := degree_le_of_rational_restrict k H R (by rw [hR0]; exact hP)
  have hm : 0 < finrank k E := finrank_pos
  have hHd : finrank k⟮X⟯ H ≤ D := by
    have h := Module.finrank_mul_finrank k⟮X⟯ H L
    rw [hfr] at h
    nlinarith
  have hdvd : R.degree ∣ finrank k E :=
    (Nat.dvd_factorial hpos (hle.trans hHd)).trans hfact
  exact (rational_iff_restriction_degree_dvd k H E L hgen Q).mpr hdvd

end DegreeOne

/-! ### Rational descent through an arbitrary fixed subfield -/

section Descent
variable (k E L : Type*) [Field k] [Field E] [Field L]
  [Algebra k E] [Algebra k L] [Algebra E L] [IsScalarTower k E L]

/-- `rational_restrict_of_frobenius` for a fixed subfield given as a type. -/
theorem rational_restrict_type [Fintype k] [Finite E]
    (H : Type*) [Field H] [Algebra k H] [Algebra H L] [IsScalarTower k H L]
    [Algebra.IsAlgebraic H L] (θ : L ≃ₐ[k] L)
    (hH : ∀ x : H, θ (algebraMap H L x) = algebraMap H L x)
    (hE : ∀ c : E, θ (algebraMap E L c) =
      algebraMap E L (FiniteField.frobeniusAlgEquivOfAlgebraic k E c))
    (Q : Place E L) (hQ : Q.degree = 1)
    (hθ : ∀ x : L, Q.valuation (θ x) = Q.valuation x) :
    (restrictPlace k H L (forgetConstants k E L Q)).degree = 1 := by
  apply (degree_one_iff_approximation _).mpr
  intro x hx
  have hxQ : algebraMap H L x ∈ Q := (mem_restrictPlace k H L _ x).mp hx
  obtain ⟨c,hc⟩ := (degree_one_iff_approximation Q).mp hQ (algebraMap H L x) hxQ
  have hc' : Q.valuation (algebraMap H L x - algebraMap E L
      (FiniteField.frobeniusAlgEquivOfAlgebraic k E c)) < 1 := by
    have h := hθ (algebraMap H L x - algebraMap E L c)
    rw [map_sub, hH, hE] at h
    exact h.symm ▸ hc
  have hdiff : Q.valuation (algebraMap E L
      (FiniteField.frobeniusAlgEquivOfAlgebraic k E c - c)) < 1 := by
    have h := Q.valuation.map_sub_lt hc hc'
    convert h using 1
    congr 1
    rw [map_sub]
    ring
  have hcf : FiniteField.frobeniusAlgEquivOfAlgebraic k E c = c := by
    by_contra hne
    rw [Valuation.IsTrivialOn.eq_one _ (sub_ne_zero.mpr hne)] at hdiff
    exact lt_irrefl _ hdiff
  obtain ⟨a,ha⟩ := Problem18FrobeniusTwistField20260930.frobenius_fixed_mem_range k E c hcf
  refine ⟨a,?_⟩
  apply (restrictPlace_valuation_isEquiv k H L _).lt_one_iff_lt_one.mpr
  change Q.valuation (algebraMap H L (x - algebraMap k H a)) < 1
  rw [map_sub, ← IsScalarTower.algebraMap_apply k H L,
    IsScalarTower.algebraMap_apply k E L, ha]
  exact hc

end Descent

/-! ### Finiteness of place fibres over a finite set -/

section FiniteOver
variable (E F L : Type*) [Field E] [Field F] [Field L]
  [Algebra E F] [Algebra E L] [Algebra F L] [IsScalarTower E F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem finite_over (T : Finset (Place E F)) :
    {Q : Place E L | restrictPlace E F L Q ∈ T}.Finite := by
  have hsub : {Q : Place E L | restrictPlace E F L Q ∈ T} ⊆
      ⋃ P ∈ T, Set.range (fun R : PlaceFiber E F L P => R.val) := by
    intro Q hQ
    simp only [Set.mem_iUnion]
    exact ⟨_, hQ, ⟨Q, rfl⟩, rfl⟩
  exact (T.finite_toSet.biUnion fun P _ => Set.finite_range _).subset hsub

end FiniteOver

/-! ### The abstract cover average -/

section Abstract
variable (K0 E L : Type*) [Field K0] [Field E] [Field L]
  [Fintype K0] [Finite E] [Algebra K0 E] [Algebra K0 L] [Algebra E L]
  [IsScalarTower K0 E L] [FunctionField.IsFullConstantField E L]
  [Algebra K0⟮X⟯ L] [IsScalarTower K0 K0⟮X⟯ L] [_root_.FunctionField K0 L]
  [Algebra.IsSeparable K0⟮X⟯ L] [IsGalois K0⟮X⟯ L]

instance ratTowerTop (S : IntermediateField K0⟮X⟯ L) : IsScalarTower K0 S L :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

instance ratPlacesFinite : Finite {P : Place K0 K0⟮X⟯ // P.degree = 1} :=
  Nat.finite_of_card_ne_zero (by rw [rational_function_place_card K0]; omega)

noncomputable instance ratPlacesFintype : Fintype {P : Place K0 K0⟮X⟯ // P.degree = 1} :=
  Fintype.ofFinite _

/-- The constant extension of the base rational function field inside the cover. -/
abbrev baseField : IntermediateField K0⟮X⟯ L := constantCompositum K0⟮X⟯ E L

theorem frob_symm_apply (θ : L ≃ₐ[K0] L)
    (hθE : ∀ c : E, θ (algebraMap E L c) =
      algebraMap E L (FiniteField.frobeniusAlgEquivOfAlgebraic K0 E c)) (c : E) :
    θ.symm (algebraMap E L c) =
      algebraMap E L ((FiniteField.frobeniusAlgEquivOfAlgebraic K0 E).symm c) := by
  apply θ.injective
  rw [AlgEquiv.apply_symm_apply, hθE, AlgEquiv.apply_symm_apply]

/-- The Frobenius lift restricted to the base constant extension. -/
def baseFrob (θ : L ≃ₐ[K0] L)
    (hθX : θ (algebraMap K0⟮X⟯ L RatFunc.X) = algebraMap K0⟮X⟯ L RatFunc.X)
    (hθE : ∀ c : E, θ (algebraMap E L c) =
      algebraMap E L (FiniteField.frobeniusAlgEquivOfAlgebraic K0 E c)) :
    baseField K0 E L ≃+* baseField K0 E L := by
  let θK : L ≃ₐ[K0⟮X⟯] L := AlgEquiv.ofRingEquiv (f := θ.toRingEquiv)
    (fun b => fixes_ratFunc θ hθX b)
  refine restrictEquiv (baseField K0 E L) θ.toRingEquiv ?_ ?_
  · have hle : baseField K0 E L ≤ (baseField K0 E L).comap θK.toAlgHom := by
      apply (constantCompositum_le_iff K0⟮X⟯ E L).mpr
      intro c
      change θ (algebraMap E L c) ∈ baseField K0 E L
      rw [hθE]
      exact algebraMap_mem_constantCompositum K0⟮X⟯ E L _
    intro x hx
    exact hle hx
  · have hle : baseField K0 E L ≤ (baseField K0 E L).comap θK.symm.toAlgHom := by
      apply (constantCompositum_le_iff K0⟮X⟯ E L).mpr
      intro c
      change θ.symm (algebraMap E L c) ∈ baseField K0 E L
      rw [frob_symm_apply K0 E L θ hθE]
      exact algebraMap_mem_constantCompositum K0⟮X⟯ E L _
    intro x hx
    exact hle hx

open scoped Classical in
/-- The rational places of the base, lifted to its constant extension. -/
def baseLifts : Finset (Place E (baseField K0 E L)) :=
  Finset.univ.image (rationalConstantLift K0 K0⟮X⟯ E (baseField K0 E L)
    (compositum_generated K0⟮X⟯ E L))

theorem baseLifts_card : (baseLifts K0 E L).card = Fintype.card K0 + 1 := by
  classical
  unfold baseLifts
  rw [Finset.card_image_of_injective _ (rationalConstantLift_injective K0 K0⟮X⟯ E
      (baseField K0 E L) (compositum_generated K0⟮X⟯ E L)),
    Finset.card_univ, ← Nat.card_eq_fintype_card, rational_function_place_card K0,
    Nat.card_eq_fintype_card]

/-- A place lying over a base lift lies over a rational place of `K0(X)`. -/
theorem over_baseLifts_rational (Q : Place E L)
    (hQ : restrictPlace E (baseField K0 E L) L Q ∈ baseLifts K0 E L) :
    (restrictPlace K0 K0⟮X⟯ L (forgetConstants K0 E L Q)).degree = 1 := by
  classical
  unfold baseLifts at hQ
  obtain ⟨P0, -, hP0⟩ := Finset.mem_image.mp hQ
  have h := rationalConstantLift_restrict K0 K0⟮X⟯ E (baseField K0 E L)
    (compositum_generated K0⟮X⟯ E L) P0
  rw [hP0, ← restrict_forget K0 E (baseField K0 E L) L Q,
    restrict_trans K0 K0⟮X⟯ (baseField K0 E L) L] at h
  rw [h]
  exact P0.property

/-- A place over a rational place of `K0(X)` lies over a base lift. -/
theorem baseLifts_of_rational (Q : Place E L)
    (hQ : (restrictPlace K0 K0⟮X⟯ L (forgetConstants K0 E L Q)).degree = 1) :
    restrictPlace E (baseField K0 E L) L Q ∈ baseLifts K0 E L := by
  classical
  unfold baseLifts
  apply Finset.mem_image.mpr
  refine ⟨⟨_, hQ⟩, Finset.mem_univ _, ?_⟩
  have hu := exists_unique_rational_lift K0 K0⟮X⟯ E (baseField K0 E L)
    (compositum_generated K0⟮X⟯ E L) _ hQ
  have h1 := hu.choose_spec.2.2 (restrictPlace E (baseField K0 E L) L Q) (by
    rw [← restrict_forget K0 E (baseField K0 E L) L Q,
      restrict_trans K0 K0⟮X⟯ (baseField K0 E L) L])
  exact h1.symm

/-- The base averaging identity of Bombieri's argument. -/
theorem base_average (θ : L ≃ₐ[K0] L)
    (hθX : θ (algebraMap K0⟮X⟯ L RatFunc.X) = algebraMap K0⟮X⟯ L RatFunc.X)
    (hθE : ∀ c : E, θ (algebraMap E L c) =
      algebraMap E L (FiniteField.frobeniusAlgEquivOfAlgebraic K0 E c)) :
    ∑ σ : L ≃ₐ[baseField K0 E L] L, Nat.card {Q : Place E L //
      restrictPlace E (baseField K0 E L) L Q ∈ baseLifts K0 E L ∧
        ∀ x, Q.valuation (σ.symm (θ x)) = Q.valuation x}
      = (Fintype.card K0 + 1) * Nat.card (L ≃ₐ[baseField K0 E L] L) := by
  classical
  let τ : E ≃+* E := (FiniteField.frobeniusAlgEquivOfAlgebraic K0 E).toRingEquiv
  let φ := baseFrob K0 E L θ hθX hθE
  have hθ' : ∀ c, θ.toRingEquiv (algebraMap E L c) = algebraMap E L (τ c) := hθE
  have hφ : ∀ c, φ (algebraMap E (baseField K0 E L) c) =
      algebraMap E (baseField K0 E L) (τ c) := fun c => Subtype.ext (hθE c)
  have hcompat : ∀ x, θ.toRingEquiv (algebraMap (baseField K0 E L) L x) =
      algebraMap (baseField K0 E L) L (φ x) := fun _ => rfl
  have hF : ∀ x : K0⟮X⟯, φ (algebraMap K0⟮X⟯ (baseField K0 E L) x) =
      algebraMap K0⟮X⟯ (baseField K0 E L) x := fun x => Subtype.ext (fixes_ratFunc θ hθX x)
  have hT : ∀ P ∈ baseLifts K0 E L, pullbackPlace E (baseField K0 E L) φ τ hφ P = P := by
    intro P hP
    unfold baseLifts at hP
    obtain ⟨P0, -, rfl⟩ := Finset.mem_image.mp hP
    exact rationalConstantLift_stable K0 K0⟮X⟯ E (baseField K0 E L)
      (compositum_generated K0⟮X⟯ E L) φ τ hφ hF P0
  have h := finite_cover_invariant_sum E (baseField K0 E L) L θ.toRingEquiv φ τ hθ' hφ
    hcompat (baseLifts K0 E L) hT
  rw [baseLifts_card] at h
  exact h

end Abstract

/-! ### The two-sided count -/

instance algebraPrimeTowerTop {R' K L : Type*} [Field K] [Field L] [Algebra K L]
    (S : IntermediateField K L) [CommSemiring R'] [SMul R' K] [Algebra R' L]
    [IsScalarTower R' K L] : IsScalarTower R' S L :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

section Main
variable (K0 E L : Type*) [Field K0] [Field E] [Field L]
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
/-- Each twisted count over the base lifts obeys the twisted Bombieri bound. -/
theorem twist_count_le (θ' : L ≃ₐ[K0] L)
    (hx : θ' (algebraMap K0⟮X⟯ L RatFunc.X) = algebraMap K0⟮X⟯ L RatFunc.X)
    (hθ : ∀ c : E, θ' (algebraMap E L c) =
      algebraMap E L (FiniteField.frobeniusAlgEquivOfAlgebraic K0 E c))
    (ho : orderOf θ' = finrank K0 E) (D : ℕ)
    (hD : finrank K0⟮X⟯ L ≤ D * finrank K0 E) (hfact : D.factorial ∣ finrank K0 E)
    (hX : algebraMap K0⟮X⟯ L RatFunc.X = XK E L)
    (p : ℕ) [Fact p.Prime] [CharP L p] (a : ℕ) (hq : Fintype.card K0 = p^a)
    (ht : (genus E L+2)^2 < p^(a/2)) :
    Nat.card {Q : Place E L // restrictPlace E (baseField K0 E L) L Q ∈ baseLifts K0 E L ∧
      ∀ x, Q.valuation (θ' x) = Q.valuation x} ≤
        Fintype.card K0 + (2*genus E L+3)*p^(a-a/2) := by
  classical
  have hfin : {Q : Place E L | restrictPlace E (baseField K0 E L) L Q ∈ baseLifts K0 E L ∧
      ∀ x, Q.valuation (θ' x) = Q.valuation x}.Finite :=
    (finite_over E (baseField K0 E L) L (baseLifts K0 E L)).subset (fun Q hQ => hQ.1)
  have h := arithmetic_invariant_rational_place_card_le K0 E L θ' hx hθ ho hX p a hq ht
    hfin.toFinset (by
      intro Q hQ
      rw [Set.Finite.mem_toFinset] at hQ
      exact ⟨degree_one_of_invariant K0 E L θ' hx hθ ho D hD hfact Q hQ.2
        (over_baseLifts_rational K0 E L Q hQ.1), hQ.2⟩)
  rw [← Set.ncard_eq_toFinset_card _ hfin, ← Nat.card_coe_set_eq] at h
  exact h

omit hRatTower in
/-- The constant extension of the curve inside the cover. -/
abbrev curveExt (C : IntermediateField K0⟮X⟯ L) : IntermediateField C L :=
  constantCompositum C E L

include hRatTower in
/-- Bombieri's two-sided count for a curve `C` under a Galois cover with constants `E`. -/
theorem cover_two_sided (C : IntermediateField K0⟮X⟯ L)
    [FunctionField.IsFullConstantField K0 C]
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
    (ht : (genus E L+2)^2 < p^(a/2)) :
    Finite {P : Place K0 C // P.degree = 1} ∧
    Nat.card {P : Place K0 C // P.degree = 1} ≤
      Fintype.card K0 + (2*genus E L+3)*p^(a-a/2) ∧
    Fintype.card K0 + 1 ≤ Nat.card {P : Place K0 C // P.degree = 1} +
      (D-1)*((2*genus E L+3)*p^(a-a/2)) := by
  classical
  let τE : E ≃+* E := (FiniteField.frobeniusAlgEquivOfAlgebraic K0 E).toRingEquiv
  let q := Fintype.card K0
  let Bd := (2*genus E L+3)*p^(a-a/2)
  have hgenFE : constantCompositum C E (curveExt K0 E L C) = ⊤ := compositum_generated C E L
  haveI hCFE : IsScalarTower C (curveExt K0 E L C) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  -- degree bookkeeping
  letI instB : Algebra K0⟮X⟯ (baseField K0 E L) := IntermediateField.algebra' (baseField K0 E L)
  haveI : IsScalarTower K0⟮X⟯ (baseField K0 E L) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hm : finrank K0⟮X⟯ (baseField K0 E L) = finrank K0 E := full_constant_extension_degree K0 K0⟮X⟯ E L
  have hD' : finrank K0⟮X⟯ L ≤ D * finrank K0 E := by
    have h := Module.finrank_mul_finrank K0⟮X⟯ (baseField K0 E L) L
    rw [hm] at h
    rw [← h]
    nlinarith
  -- twists by elements of the base Galois group
  let tw : (L ≃ₐ[(baseField K0 E L)] L) → (L ≃ₐ[K0] L) := fun σ => θ.trans (σ.symm.restrictScalars K0)
  have hXB : algebraMap K0⟮X⟯ L RatFunc.X ∈ (baseField K0 E L) := (baseField K0 E L).algebraMap_mem RatFunc.X
  have hEB : ∀ c : E, algebraMap E L c ∈ (baseField K0 E L) := algebraMap_mem_constantCompositum K0⟮X⟯ E L
  have hsymmX : ∀ σ : L ≃ₐ[(baseField K0 E L)] L, σ.symm (algebraMap K0⟮X⟯ L RatFunc.X) =
      algebraMap K0⟮X⟯ L RatFunc.X := fun σ => σ.symm.commutes ⟨_, hXB⟩
  have hsymmE : ∀ (σ : L ≃ₐ[(baseField K0 E L)] L) (c : E), σ.symm (algebraMap E L c) = algebraMap E L c :=
    fun σ c => σ.symm.commutes ⟨_, hEB c⟩
  have htwX : ∀ σ, tw σ (algebraMap K0⟮X⟯ L RatFunc.X) = algebraMap K0⟮X⟯ L RatFunc.X := by
    intro σ
    change σ.symm (θ _) = _
    rw [hθX, hsymmX]
  have htwE : ∀ σ (c : E), tw σ (algebraMap E L c) =
      algebraMap E L (FiniteField.frobeniusAlgEquivOfAlgebraic K0 E c) := by
    intro σ c
    change σ.symm (θ _) = _
    rw [hθE, hsymmE]
  have htwo : ∀ σ, orderOf (tw σ) = finrank K0 E := fun σ =>
    hord _ (hsymmX σ) (hsymmE σ)
  have hbound : ∀ σ : L ≃ₐ[(baseField K0 E L)] L, Nat.card {Q : Place E L //
      restrictPlace E (baseField K0 E L) L Q ∈ baseLifts K0 E L ∧
        ∀ x, Q.valuation (σ.symm (θ x)) = Q.valuation x} ≤ q + Bd := fun σ =>
    twist_count_le K0 E L (tw σ) (htwX σ) (htwE σ) (htwo σ) D hD' hfact hX p a hq ht
  -- the curve side
  let θC : L ≃ₐ[C] L := AlgEquiv.ofRingEquiv (f := θ.toRingEquiv) (fun c => hθC c)
  let φF : (curveExt K0 E L C) ≃+* (curveExt K0 E L C) := by
    refine restrictEquiv (curveExt K0 E L C) θ.toRingEquiv ?_ ?_
    · have hle : (curveExt K0 E L C) ≤ (curveExt K0 E L C).comap θC.toAlgHom := by
        apply (constantCompositum_le_iff C E L).mpr
        intro c
        change θ (algebraMap E L c) ∈ (curveExt K0 E L C)
        rw [hθE]
        exact algebraMap_mem_constantCompositum C E L _
      intro x hx
      exact hle hx
    · have hle : (curveExt K0 E L C) ≤ (curveExt K0 E L C).comap θC.symm.toAlgHom := by
        apply (constantCompositum_le_iff C E L).mpr
        intro c
        change θ.symm (algebraMap E L c) ∈ (curveExt K0 E L C)
        rw [frob_symm_apply K0 E L θ hθE]
        exact algebraMap_mem_constantCompositum C E L _
      intro x hx
      exact hle hx
  have hθ' : ∀ c, θ.toRingEquiv (algebraMap E L c) = algebraMap E L (τE c) := hθE
  have hφF : ∀ c, φF (algebraMap E (curveExt K0 E L C) c) = algebraMap E (curveExt K0 E L C) (τE c) :=
    fun c => Subtype.ext (hθE c)
  have hcompatF : ∀ x, θ.toRingEquiv (algebraMap (curveExt K0 E L C) L x) = algebraMap (curveExt K0 E L C) L (φF x) :=
    fun _ => rfl
  have hfixF : ∀ x : C, φF (algebraMap C (curveExt K0 E L C) x) = algebraMap C (curveExt K0 E L C) x :=
    fun x => Subtype.ext (hθC x)
  let lift := rationalConstantLift K0 C E (curveExt K0 E L C) hgenFE
  let liftSet : Finset {P : Place K0 C // P.degree = 1} → Finset (Place E (curveExt K0 E L C)) :=
    fun S => S.image lift
  have hliftT : ∀ S, ∀ P ∈ liftSet S, pullbackPlace E (curveExt K0 E L C) φF τE hφF P = P := by
    intro S P hP
    obtain ⟨R, -, rfl⟩ := Finset.mem_image.mp hP
    exact rationalConstantLift_stable K0 C E (curveExt K0 E L C) hgenFE φF τE hφF hfixF R
  have hliftCard : ∀ S, (liftSet S).card = S.card := fun S =>
    Finset.card_image_of_injective _ (rationalConstantLift_injective K0 C E (curveExt K0 E L C) hgenFE)
  have hFavg : ∀ S, ∑ τ : L ≃ₐ[(curveExt K0 E L C)] L, Nat.card {Q : Place E L //
      restrictPlace E (curveExt K0 E L C) L Q ∈ liftSet S ∧
        ∀ x, Q.valuation (τ.symm (θ x)) = Q.valuation x} =
          S.card * Nat.card (L ≃ₐ[(curveExt K0 E L C)] L) := by
    intro S
    have h := finite_cover_invariant_sum E (curveExt K0 E L C) L θ.toRingEquiv φF τE hθ' hφF hcompatF
      (liftSet S) (hliftT S)
    rw [hliftCard] at h
    exact h
  -- comparison of the two Galois groups
  have hfixB : ∀ (τ : L ≃ₐ[(curveExt K0 E L C)] L) (b : (baseField K0 E L)), τ (algebraMap (baseField K0 E L) L b) = algebraMap (baseField K0 E L) L b := by
    intro τ b
    have hK : ∀ y : K0⟮X⟯, τ.toRingEquiv (algebraMap K0⟮X⟯ L y) = algebraMap K0⟮X⟯ L y := by
      intro y
      have h1 : algebraMap K0⟮X⟯ L y = algebraMap (curveExt K0 E L C) L (algebraMap C (curveExt K0 E L C) (algebraMap K0⟮X⟯ C y)) := by
        rw [← IsScalarTower.algebraMap_apply C (curveExt K0 E L C) L, ← IsScalarTower.algebraMap_apply K0⟮X⟯ C L]
      rw [h1]
      exact τ.commutes _
    let τK : L ≃ₐ[K0⟮X⟯] L := AlgEquiv.ofRingEquiv (f := τ.toRingEquiv) hK
    have hle : (baseField K0 E L) ≤ fixedPoints τK := by
      apply (constantCompositum_le_iff K0⟮X⟯ E L).mpr
      intro c
      rw [mem_fixedPoints]
      change τ (algebraMap E L c) = algebraMap E L c
      rw [IsScalarTower.algebraMap_apply E (curveExt K0 E L C) L]
      exact τ.commutes _
    exact (mem_fixedPoints τK _).mp (hle b.property)
  let ι : (L ≃ₐ[(curveExt K0 E L C)] L) → (L ≃ₐ[(baseField K0 E L)] L) := fun τ =>
    AlgEquiv.ofRingEquiv (f := τ.toRingEquiv) (hfixB τ)
  have hιinj : Function.Injective ι := by
    intro τ1 τ2 h
    ext x
    exact congrArg (fun σ : L ≃ₐ[(baseField K0 E L)] L => σ x) h
  -- sets compared
  have hFtoB : ∀ S (τ : L ≃ₐ[(curveExt K0 E L C)] L) (Q : Place E L),
      restrictPlace E (curveExt K0 E L C) L Q ∈ liftSet S →
        restrictPlace E (baseField K0 E L) L Q ∈ baseLifts K0 E L := by
    intro S τ Q hQ
    obtain ⟨R, -, hR⟩ := Finset.mem_image.mp hQ
    have hRL : restrictPlace K0 C L (forgetConstants K0 E L Q) = R.val := by
      have h := rationalConstantLift_restrict K0 C E (curveExt K0 E L C) hgenFE R
      change restrictPlace K0 C (curveExt K0 E L C) (forgetConstants K0 E (curveExt K0 E L C) (lift R)) = R.val at h
      rw [hR, ← restrict_forget K0 E (curveExt K0 E L C) L Q, restrict_trans K0 C (curveExt K0 E L C) L] at h
      exact h
    haveI : FiniteDimensional K0 R.val.residueField :=
      Module.finite_of_finrank_pos (by change 0 < R.val.degree; rw [R.property]; omega)
    haveI : Finite R.val.residueField := Module.finite_of_finite K0
    have hdvd := restriction_degree_dvd K0 K0⟮X⟯ C R.val
    rw [R.property, Nat.dvd_one] at hdvd
    apply baseLifts_of_rational K0 E L Q
    rw [← restrict_trans K0 K0⟮X⟯ C L, hRL]
    exact hdvd
  have hfinB : ∀ σ : L ≃ₐ[(baseField K0 E L)] L, {Q : Place E L | restrictPlace E (baseField K0 E L) L Q ∈ baseLifts K0 E L ∧
      ∀ x, Q.valuation (σ.symm (θ x)) = Q.valuation x}.Finite := fun σ =>
    (finite_over E (baseField K0 E L) L (baseLifts K0 E L)).subset (fun Q hQ => hQ.1)
  have hle : ∀ S (τ : L ≃ₐ[(curveExt K0 E L C)] L), Nat.card {Q : Place E L //
      restrictPlace E (curveExt K0 E L C) L Q ∈ liftSet S ∧
        ∀ x, Q.valuation (τ.symm (θ x)) = Q.valuation x} ≤
      Nat.card {Q : Place E L // restrictPlace E (baseField K0 E L) L Q ∈ baseLifts K0 E L ∧
        ∀ x, Q.valuation ((ι τ).symm (θ x)) = Q.valuation x} := by
    intro S τ
    change Nat.card ↥{Q : Place E L | restrictPlace E (curveExt K0 E L C) L Q ∈ liftSet S ∧
        ∀ x, Q.valuation (τ.symm (θ x)) = Q.valuation x} ≤
      Nat.card ↥{Q : Place E L | restrictPlace E (baseField K0 E L) L Q ∈ baseLifts K0 E L ∧
        ∀ x, Q.valuation ((ι τ).symm (θ x)) = Q.valuation x}
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    apply Set.ncard_le_ncard _ (hfinB (ι τ))
    intro Q hQ
    exact ⟨hFtoB S τ Q hQ.1, hQ.2⟩
  -- the upper bound for every finite set of rational places
  have hHpos : 0 < Nat.card (L ≃ₐ[(curveExt K0 E L C)] L) := Nat.card_pos
  have hupS : ∀ S : Finset {P : Place K0 C // P.degree = 1}, S.card ≤ q + Bd := by
    intro S
    have h1 := hFavg S
    have h2 : ∑ τ : L ≃ₐ[(curveExt K0 E L C)] L, Nat.card {Q : Place E L //
        restrictPlace E (curveExt K0 E L C) L Q ∈ liftSet S ∧
          ∀ x, Q.valuation (τ.symm (θ x)) = Q.valuation x} ≤
        ∑ _τ : L ≃ₐ[(curveExt K0 E L C)] L, (q + Bd) :=
      Finset.sum_le_sum fun τ _ => (hle S τ).trans (hbound (ι τ))
    rw [h1, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card] at h2
    rw [mul_comm (Nat.card _) (q + Bd)] at h2
    exact Nat.le_of_mul_le_mul_right h2 hHpos
  have hfinite : Finite {P : Place K0 C // P.degree = 1} := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq {P : Place K0 C // P.degree = 1} (q + Bd + 1)
    have := hupS S
    omega
  letI : Fintype {P : Place K0 C // P.degree = 1} := Fintype.ofFinite _
  have hN : Nat.card {P : Place K0 C // P.degree = 1} =
      (Finset.univ : Finset {P : Place K0 C // P.degree = 1}).card := by
    rw [Finset.card_univ, Nat.card_eq_fintype_card]
  have hBtoF : ∀ (τ : L ≃ₐ[(curveExt K0 E L C)] L) (Q : Place E L),
      restrictPlace E (baseField K0 E L) L Q ∈ baseLifts K0 E L →
      (∀ x, Q.valuation ((ι τ).symm (θ x)) = Q.valuation x) →
        restrictPlace E (curveExt K0 E L C) L Q ∈ liftSet Finset.univ := by
    intro τ Q hQ hinv
    have hdeg := degree_one_of_invariant K0 E L (tw (ι τ)) (htwX _) (htwE _) (htwo _) D hD'
      hfact Q hinv (over_baseLifts_rational K0 E L Q hQ)
    have hH : ∀ x : C, tw (ι τ) (algebraMap C L x) = algebraMap C L x := by
      intro x
      change τ.symm (θ (x : L)) = (x : L)
      rw [hθC]
      have h1 : (x : L) = algebraMap (curveExt K0 E L C) L (algebraMap C (curveExt K0 E L C) x) :=
        IsScalarTower.algebraMap_apply C (curveExt K0 E L C) L x
      rw [h1]
      exact τ.symm.commutes _
    have hR := rational_restrict_type K0 E L C (tw (ι τ)) hH (htwE _) Q hdeg hinv
    apply Finset.mem_image.mpr
    refine ⟨⟨_, hR⟩, Finset.mem_univ _, ?_⟩
    have hu := exists_unique_rational_lift K0 C E (curveExt K0 E L C) hgenFE _ hR
    have h1 := hu.choose_spec.2.2 (restrictPlace E (curveExt K0 E L C) L Q) (by
      rw [← restrict_forget K0 E (curveExt K0 E L C) L Q, restrict_trans K0 C (curveExt K0 E L C) L])
    exact h1.symm
  have heq : ∀ τ : L ≃ₐ[(curveExt K0 E L C)] L, Nat.card {Q : Place E L //
      restrictPlace E (baseField K0 E L) L Q ∈ baseLifts K0 E L ∧
        ∀ x, Q.valuation ((ι τ).symm (θ x)) = Q.valuation x} =
      Nat.card {Q : Place E L // restrictPlace E (curveExt K0 E L C) L Q ∈ liftSet Finset.univ ∧
        ∀ x, Q.valuation (τ.symm (θ x)) = Q.valuation x} := by
    intro τ
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro Q
    constructor
    · intro hQ
      exact ⟨hBtoF τ Q hQ.1 hQ.2, hQ.2⟩
    · intro hQ
      exact ⟨hFtoB Finset.univ τ Q hQ.1, hQ.2⟩
  refine ⟨hfinite, ?_, ?_⟩
  · rw [hN]
    exact hupS _
  · -- the lower bound
    let fB : (L ≃ₐ[(baseField K0 E L)] L) → ℕ := fun σ => Nat.card {Q : Place E L //
      restrictPlace E (baseField K0 E L) L Q ∈ baseLifts K0 E L ∧
        ∀ x, Q.valuation (σ.symm (θ x)) = Q.valuation x}
    have hsumB : ∑ σ, fB σ = (q + 1) * Nat.card (L ≃ₐ[(baseField K0 E L)] L) :=
      base_average K0 E L θ hθX hθE
    let Im : Finset (L ≃ₐ[(baseField K0 E L)] L) := Finset.univ.image ι
    have hsplit := Finset.sum_add_sum_compl Im fB
    have hIm : ∑ σ ∈ Im, fB σ = Nat.card {P : Place K0 C // P.degree = 1} *
        Nat.card (L ≃ₐ[(curveExt K0 E L C)] L) := by
      rw [Finset.sum_image (fun x _ y _ h => hιinj h)]
      have h := hFavg Finset.univ
      rw [← hN] at h
      rw [← h]
      apply Finset.sum_congr rfl
      intro τ _
      exact heq τ
    have hImc : ∑ σ ∈ Imᶜ, fB σ ≤ Imᶜ.card * (q + Bd) := by
      have h := Finset.sum_le_card_nsmul Imᶜ fB (q + Bd) (fun σ _ => hbound σ)
      simpa only [smul_eq_mul] using h
    have hImcard : Im.card = Nat.card (L ≃ₐ[(curveExt K0 E L C)] L) := by
      rw [Finset.card_image_of_injective _ hιinj, Finset.card_univ, Nat.card_eq_fintype_card]
    have hGcard : Nat.card (L ≃ₐ[(baseField K0 E L)] L) ≤ D := by
      rw [IsGalois.card_aut_eq_finrank]
      exact hD
    have hcompl : Imᶜ.card + Im.card = Nat.card (L ≃ₐ[(baseField K0 E L)] L) := by
      rw [Finset.card_compl, Nat.card_eq_fintype_card]
      exact Nat.sub_add_cancel (Finset.card_le_univ Im)
    rw [hsumB, hIm] at hsplit
    set N := Nat.card {P : Place K0 C // P.degree = 1}
    set h := Nat.card (L ≃ₐ[(curveExt K0 E L C)] L)
    set g := Nat.card (L ≃ₐ[(baseField K0 E L)] L)
    set r := Imᶜ.card
    rw [hImcard] at hcompl
    have hr : r ≤ D - 1 := by omega
    have hmain : (q + 1) * g ≤ N * h + r * (q + Bd) := by
      rw [← hsplit]
      exact Nat.add_le_add_left hImc _
    have hkey : (q + 1) * h ≤ N * h + r * Bd := by
      rw [← hcompl] at hmain
      nlinarith
    by_contra hlt
    push Not at hlt
    have h3 : (N + (D-1) * Bd + 1) * h ≤ (q + 1) * h := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hlt)
    have h4 : r * Bd ≤ (D - 1) * Bd * h := by
      calc r * Bd ≤ (D - 1) * Bd := Nat.mul_le_mul_right _ hr
        _ ≤ (D - 1) * Bd * h := Nat.le_mul_of_pos_right _ hHpos
    have h5 : (q + 1) * h ≤ (N + (D - 1) * Bd) * h := by
      rw [add_mul]
      linarith
    have h6 := le_trans h3 h5
    have h7 := Nat.le_of_mul_le_mul_right h6 hHpos
    omega

end Main

end Mathproof.Problem18CurveCoverAverage20261001
end
end

-- Module 1266/1686: Mathproof.Meta.Problem18FullConstantField20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! The full constant field of an actual finite function-field cover is finite and bounded. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18FullConstantField20260930
open FunctionField IntermediateField Module Polynomial
open Problem18ConstantFieldDegree20260930
open scoped RatFunc
variable (k M : Type*) [Field k] [Field M] [Algebra k M]
  [Algebra k⟮X⟯ M] [IsScalarTower k k⟮X⟯ M] [FiniteDimensional k⟮X⟯ M]

/-- Every algebraic constant has degree bounded by the actual function-field extension degree. -/
theorem constant_minpoly_degree_le (x : M) (hx : IsIntegral k x) :
    (minpoly k x).natDegree≤finrank k⟮X⟯ M := by
  rw [← IntermediateField.adjoin.finrank hx,
    ← IntermediateField.finrank_adjoin_simple_eq_finrank_adjoin_simple_of_isIntegrallyClosedIn
      (full_constant_integrallyClosed k k⟮X⟯) hx]
  exact LinearMap.finrank_le_finrank_of_injective (show Function.Injective
    (k⟮X⟯⟮x⟯.val.toLinearMap) from Subtype.val_injective)

/-- There are only finitely many algebraic constants, proved from bounded polynomial root sets. -/
theorem finite_full_constant_field [Finite k] : Finite (algebraicClosure k M) := by
  classical
  have hfin := Polynomial.bUnion_roots_finite (algebraMap k M) (finrank k⟮X⟯ M)
    (Set.toFinite (Set.univ : Set k))
  have hc : (algebraicClosure k M : Set M).Finite := hfin.subset (by
    intro x hx
    have hi : IsIntegral k x := hx
    apply Set.mem_iUnion.mpr
    refine ⟨minpoly k x,Set.mem_iUnion.mpr ⟨⟨constant_minpoly_degree_le k M x hi,
      fun _ => Set.mem_univ _⟩,?_⟩⟩
    have hr := (Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hi)).mpr (minpoly.aeval k x)
    simpa only [Polynomial.rootSet_def,Polynomial.aroots_def] using hr)
  exact hc.to_subtype

/-- The literal relative algebraic closure is a full constant field, with no maximality oracle. -/
theorem relative_closure_full_constants :
    FunctionField.IsFullConstantField (algebraicClosure k M) M := by
  constructor
  intro x hx
  exact ⟨⟨x,mem_algebraicClosure_iff.mpr (hx.restrictScalars k)⟩,rfl⟩

/-- The full constant-field degree is at most the actual function-field cover degree. -/
theorem full_constant_degree_le [Finite k] :
    letI := finite_full_constant_field k M
    finrank k (algebraicClosure k M)≤finrank k⟮X⟯ M := by
  letI := finite_full_constant_field k M
  have h := full_constant_extension_degree k k⟮X⟯ (algebraicClosure k M) M
  rw [← h]
  exact LinearMap.finrank_le_finrank_of_injective (show Function.Injective
    ((constantCompositum k⟮X⟯ (algebraicClosure k M) M).val.toLinearMap) from Subtype.val_injective)

end Mathproof.Problem18FullConstantField20260930
end
end

-- Module 1267/1686: Mathproof.Meta.Problem18NormalFunctionFieldCover20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Actual finite Galois closure and its finite full constant field for the averaging argument. -/
noncomputable section
namespace Mathproof.Problem18NormalFunctionFieldCover20260930
open IntermediateField FunctionField Module
open Problem18FullConstantField20260930
open scoped RatFunc

/-- The literal normal closure of a separable extension is separable. -/
theorem normalClosure_separable (A F Ω : Type*) [Field A] [Field F] [Field Ω]
    [Algebra A F] [Algebra A Ω] [Algebra.IsSeparable A F] :
    Algebra.IsSeparable A (normalClosure A F Ω) := by
  letI (f : F →ₐ[A] Ω) : Algebra.IsSeparable A f.fieldRange :=
    AlgEquiv.Algebra.isSeparable (AlgEquiv.ofInjectiveField f)
  change Algebra.IsSeparable A ↥(⨆ f : F →ₐ[A] Ω, f.fieldRange)
  infer_instance

variable (k F : Type*) [Field k] [Field F] [Algebra k F]
  [Algebra k⟮X⟯ F] [IsScalarTower k k⟮X⟯ F]
  [FiniteDimensional k⟮X⟯ F] [Algebra.IsSeparable k⟮X⟯ F]

/-- The cover is the actual normal closure inside the algebraic closure of the input field. -/
abbrev NormalCover := normalClosure k⟮X⟯ F (AlgebraicClosure F)

/-- The concrete normal cover is Galois over the rational-function base. -/
instance normalCover_isGalois : IsGalois k⟮X⟯ (NormalCover k F) where
  to_isSeparable := normalClosure_separable k⟮X⟯ F (AlgebraicClosure F)

/-- The concrete normal cover is also finite and Galois over the original function field. -/
theorem normalCover_finite_galois : FiniteDimensional F (NormalCover k F) ∧
    IsGalois F (NormalCover k F) := by
  exact ⟨FiniteDimensional.right k⟮X⟯ F (NormalCover k F),
    IsGalois.tower_top_of_isGalois k⟮X⟯ F (NormalCover k F)⟩

/-- Its full constants are the actual relative algebraic closure of k in the cover. -/
abbrev CoverConstants := algebraicClosure k (NormalCover k F)

/-- These actual constants form a finite field. -/
instance coverConstants_finite [Finite k] : Finite (CoverConstants k F) :=
  finite_full_constant_field k (NormalCover k F)

/-- They are full constants by relative algebraic closedness. -/
instance coverConstants_full : FunctionField.IsFullConstantField (CoverConstants k F)
    (NormalCover k F) := relative_closure_full_constants k (NormalCover k F)

/-- The constant-field degree is bounded by the degree of this actual finite cover. -/
theorem coverConstants_degree_le [Finite k] :
    finrank k (CoverConstants k F)≤finrank k⟮X⟯ (NormalCover k F) :=
  full_constant_degree_le k (NormalCover k F)

end Mathproof.Problem18NormalFunctionFieldCover20260930
end
end

-- Module 1268/1686: Mathproof.Meta.Problem18ConstantExtensionGalois20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Genuine finite constant composita are Galois extensions of the function field. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18ConstantExtensionGalois20260930
open Polynomial IntermediateField Problem18ConstantFieldDegree20260930
variable (k F E L : Type*) [Field k] [Field F] [Field E] [Field L]
  [Finite E] [Algebra k F] [Algebra k E] [Algebra k L] [Algebra F L] [Algebra E L]
  [IsScalarTower k F L] [IsScalarTower k E L]

include k in
/-- The actual compositum is separable, by separability of finite constants. -/
theorem constant_compositum_separable (hgen : constantCompositum F E L = ⊤) :
    Algebra.IsSeparable F L := by
  rw [← IntermediateField.isSeparable_top, ← hgen]
  apply (IntermediateField.isSeparable_adjoin_iff_isSeparable F L).mpr
  rintro _ ⟨c,rfl⟩
  exact ((Algebra.IsSeparable.isSeparable k c).map (IsScalarTower.toAlgHom k E L)
    (algebraMap E L).injective).tower_top F

include k in
/-- The displayed field is the splitting field of the actual finite-constant polynomial. -/
theorem constant_compositum_splittingField (hgen : constantCompositum F E L = ⊤) :
    Polynomial.IsSplittingField F L (X^(Nat.card E)-X : F[X]) := by
  classical
  letI : Fintype E := Fintype.ofFinite E
  have hp : (X^(Nat.card E)-X : F[X]) ≠ 0 :=
    FiniteField.X_pow_card_sub_X_ne_zero (Finite.one_lt_card (α:=E))
  constructor
  · have hs := (Polynomial.splits_X_pow_nat_card_sub_X (K:=E)).map (algebraMap E L)
    simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X] using hs
  · have ha : ∀ x ∈ Set.range (algebraMap E L), IsAlgebraic F x := by
      rintro _ ⟨c,rfl⟩
      exact ((Algebra.IsIntegral.isIntegral (R:=k) c).map
        (IsScalarTower.toAlgHom k E L)).isAlgebraic.tower_top F
    have htop : Algebra.adjoin F (Set.range (algebraMap E L)) = ⊤ :=
      (IntermediateField.adjoin_eq_top_iff_of_isAlgebraic ha).mp hgen
    apply top_unique
    rw [← htop]
    apply Algebra.adjoin_mono
    rintro _ ⟨c,rfl⟩
    apply (Polynomial.mem_rootSet_of_ne hp).mpr
    simp only [map_sub,map_pow,aeval_X]
    rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card, sub_self]

include k in
/-- Normality and separability are proved for the actual compositum. -/
theorem constant_compositum_isGalois (hgen : constantCompositum F E L = ⊤) : IsGalois F L := by
  letI := constant_compositum_separable k F E L hgen
  letI := constant_compositum_splittingField k F E L hgen
  letI : Normal F L := Normal.of_isSplittingField (X^(Nat.card E)-X : F[X])
  exact ⟨⟩

end Mathproof.Problem18ConstantExtensionGalois20260930
end
end

-- Module 1269/1686: Mathproof.Meta.Problem18ConstantExtensionInside20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Concrete constant extensions inside the actual algebraic closure. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18ConstantExtensionInside20260930
open IntermediateField Module
open Problem18ConstantFieldDegree20260930 Problem18ConstantExtensionExact20260930
  Problem18ConstantExtensionGalois20260930
variable (k F E : Type*) [Field k] [Field F] [Field E]
  [Algebra k F] [Algebra k E] [Finite k] [Finite E]
  [FunctionField.IsFullConstantField k F]

/-- An actual constants embedding is chosen using algebraic closedness. -/
def constantsEmbedding : E →ₐ[k] AlgebraicClosure F := IsAlgClosed.lift

def ambientConstantsAlgebra : Algebra E (AlgebraicClosure F) :=
  (constantsEmbedding k F E).toAlgebra

def ambientConstantsTower : letI := ambientConstantsAlgebra k F E
    IsScalarTower k E (AlgebraicClosure F) :=
  IsScalarTower.of_algHom (constantsEmbedding k F E)

/-- The actual field compositum, as a subfield of the algebraic closure. -/
abbrev ConstantExtension :=
  letI := ambientConstantsAlgebra k F E
  constantCompositum F E (AlgebraicClosure F)

/-- Constants have a literal inclusion in the compositum. -/
def constantsToExtension : E →+* ConstantExtension k F E :=
  letI := ambientConstantsAlgebra k F E
  (algebraMap E (AlgebraicClosure F)).codRestrict
    (ConstantExtension k F E).toSubring
    (algebraMap_mem_constantCompositum F E (AlgebraicClosure F))

instance extensionConstantsAlgebra : Algebra E (ConstantExtension k F E) :=
  (constantsToExtension k F E).toAlgebra

instance extensionConstantsTower : IsScalarTower k E (ConstantExtension k F E) :=
  IsScalarTower.of_algebraMap_eq fun c => by
    letI := ambientConstantsAlgebra k F E
    letI := ambientConstantsTower k F E
    apply Subtype.ext
    exact IsScalarTower.algebraMap_apply k E (AlgebraicClosure F) c

/-- The constructed field is generated by the original field and the supplied constants. -/
theorem constantExtension_generated : constantCompositum F E (ConstantExtension k F E)=⊤ := by
  letI := ambientConstantsAlgebra k F E
  letI := ambientConstantsTower k F E
  let C := ConstantExtension k F E
  have htop : (⊤ : IntermediateField F C).map C.val=C := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩; exact y.property
    · intro hx; exact ⟨⟨x,hx⟩,trivial,rfl⟩
  apply IntermediateField.map_injective C.val
  rw [htop,constantCompositum_def,IntermediateField.adjoin_map]
  have hrange : C.val '' Set.range (algebraMap E C)=Set.range (algebraMap E (AlgebraicClosure F)) := by
    ext x
    constructor
    · rintro ⟨y,⟨c,rfl⟩,rfl⟩; exact ⟨c,rfl⟩
    · rintro ⟨c,rfl⟩; exact ⟨algebraMap E C c,⟨c,rfl⟩,rfl⟩
  rw [hrange]
  rfl

/-- The constructed extension has exactly the constant-field degree. -/
theorem constantExtension_finrank : finrank F (ConstantExtension k F E)=finrank k E := by
  letI := ambientConstantsAlgebra k F E
  letI := ambientConstantsTower k F E
  exact full_constant_extension_degree k F E (AlgebraicClosure F)

instance constantExtension_finite : FiniteDimensional F (ConstantExtension k F E) :=
  Module.finite_of_finrank_pos ((constantExtension_finrank k F E).symm ▸ finrank_pos)

/-- Its constants are exactly E, proved from the actual compositum. -/
instance constantExtension_full_constants :
    FunctionField.IsFullConstantField E (ConstantExtension k F E) :=
  full_constant_extension_exact k F E (ConstantExtension k F E) (constantExtension_generated k F E)

/-- Finite fields are perfect, so the actual constant extension is Galois. -/
instance constantExtension_isGalois : IsGalois F (ConstantExtension k F E) :=
  constant_compositum_isGalois k F E (ConstantExtension k F E) (constantExtension_generated k F E)

end Mathproof.Problem18ConstantExtensionInside20260930
end
end

-- Module 1270/1686: Mathproof.Meta.Problem18ConstantExtensionChart20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! A constructed common separating coordinate after algebraic extension of constants. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18ConstantExtensionChart20260930
open FunctionField FunctionField.Chart Module Polynomial
open scoped RatFunc
attribute [local instance] Polynomial.algebra
variable (k E L : Type*) [Field k] [Field E] [Field L]
  [Algebra k E] [Algebra k L] [Algebra E L] [IsScalarTower k E L]
  [Algebra.IsAlgebraic k E]
  [Algebra k⟮X⟯ L] [IsScalarTower k k⟮X⟯ L]

/-- The old coordinate remains transcendental over the algebraic enlarged constants. -/
theorem coordinate_transcendental : Transcendental E (algebraMap k⟮X⟯ L RatFunc.X) := by
  have hk : Transcendental k (algebraMap k⟮X⟯ L RatFunc.X) :=
    (transcendental_algebraMap_iff (algebraMap k⟮X⟯ L).injective).mpr RatFunc.transcendental_X
  intro h
  exact hk (h.restrictScalars k)

/-- The polynomial chart is literal evaluation at the old separating coordinate. -/
def constantPolyHom : E[X] →ₐ[E] L := Polynomial.aeval (algebraMap k⟮X⟯ L RatFunc.X)

/-- Its injectivity is proved from transcendence, not assumed. -/
theorem constantPolyHom_injective : Function.Injective (constantPolyHom k E L) :=
  transcendental_iff_injective.mp (coordinate_transcendental k E L)

/-- The rational-function chart is the actual fraction-field extension of evaluation. -/
def constantRatHom : E⟮X⟯ →ₐ[E] L := RatFunc.liftAlgHom (constantPolyHom k E L)
  (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (constantPolyHom_injective k E L))

def constantRatAlgebra : Algebra E⟮X⟯ L := (constantRatHom k E L).toRingHom.toAlgebra

def constantPolyAlgebra : Algebra E[X] L := (constantPolyHom k E L).toRingHom.toAlgebra

/-- Both old and new charts have exactly the same coordinate. -/
theorem constantRatHom_X : constantRatHom k E L RatFunc.X=algebraMap k⟮X⟯ L RatFunc.X := by
  change RatFunc.liftRingHom _ _ RatFunc.X=_
  rw [RatFunc.liftRingHom_X]
  exact Polynomial.aeval_X _

/-- The constructed polynomial/rational-function charts form an actual tower. -/
theorem constant_chart_poly_tower :
    letI := constantPolyAlgebra k E L
    letI := constantRatAlgebra k E L
    IsScalarTower E[X] E⟮X⟯ L := by
  letI := constantPolyAlgebra k E L
  letI := constantRatAlgebra k E L
  apply IsScalarTower.of_algebraMap_eq
  intro p
  exact (RatFunc.liftRingHom_algebraMap _ _ p).symm

/-- Constants act compatibly on the constructed polynomial chart. -/
theorem constant_chart_constants_tower :
    letI := constantPolyAlgebra k E L
    IsScalarTower E E[X] L := by
  letI := constantPolyAlgebra k E L
  apply IsScalarTower.of_algebraMap_eq
  intro e
  exact (constantPolyHom k E L).commutes e |>.symm

/-- The rational chart is an E-algebra chart. -/
theorem constant_chart_rat_constants_tower :
    letI := constantRatAlgebra k E L
    IsScalarTower E E⟮X⟯ L := by
  letI := constantRatAlgebra k E L
  exact IsScalarTower.of_algHom (constantRatHom k E L)

/-- The constructed rational chart extends the old rational-function embedding. -/
theorem constant_chart_base_tower :
    letI := constantRatAlgebra k E L
    @IsScalarTower k⟮X⟯ E⟮X⟯ L
      (inferInstance : Algebra k⟮X⟯ E⟮X⟯).toSMul _ _ := by
  letI := constantPolyAlgebra k E L
  letI := constantRatAlgebra k E L
  letI := constant_chart_poly_tower k E L
  letI := constant_chart_constants_tower k E L
  letI := constant_chart_rat_constants_tower k E L
  apply IsScalarTower.of_algebraMap_eq'
  apply IsFractionRing.ringHom_ext (A:=k[X])
  intro p
  have he : ((algebraMap E⟮X⟯ L).comp (algebraMap k⟮X⟯ E⟮X⟯)).comp
      (algebraMap k[X] k⟮X⟯)=(algebraMap k⟮X⟯ L).comp (algebraMap k[X] k⟮X⟯) := by
    apply Polynomial.ringHom_ext'
    · ext c
      simp only [RingHom.comp_apply,Polynomial.algebraMap_apply,Polynomial.aeval_C,
        ← IsScalarTower.algebraMap_apply k[X] k⟮X⟯ E⟮X⟯,
        IsScalarTower.algebraMap_apply k[X] E[X] E⟮X⟯,
        ← IsScalarTower.algebraMap_apply E[X] E⟮X⟯ L]
      change constantPolyHom k E L (Polynomial.map (algebraMap k E) (Polynomial.C c))=_
      rw [Polynomial.map_C]
      change Polynomial.aeval (algebraMap k⟮X⟯ L RatFunc.X) (Polynomial.C (algebraMap k E c))=_
      rw [Polynomial.aeval_C,RatFunc.algebraMap_C,← RatFunc.algebraMap_eq_C]
      rw [← IsScalarTower.algebraMap_apply k E L,← IsScalarTower.algebraMap_apply k k⟮X⟯ L]
    · simp only [RingHom.comp_apply,← RatFunc.algebraMap_X,
        ← IsScalarTower.algebraMap_apply k[X] k⟮X⟯ E⟮X⟯,
        IsScalarTower.algebraMap_apply k[X] E[X] E⟮X⟯,
        ← IsScalarTower.algebraMap_apply E[X] E⟮X⟯ L]
      change constantPolyHom k E L (Polynomial.map (algebraMap k E) Polynomial.X)=_
      simp [constantPolyHom]
  exact (RingHom.congr_fun he p).symm

/-- Finiteness and separability over the new chart follow from the already finite old chart. -/
theorem constant_chart_finite_separable [FiniteDimensional k⟮X⟯ L]
    [Algebra.IsSeparable k⟮X⟯ L] :
    letI := constantRatAlgebra k E L
    FiniteDimensional E⟮X⟯ L ∧ Algebra.IsSeparable E⟮X⟯ L := by
  letI := constantRatAlgebra k E L
  letI := constant_chart_base_tower k E L
  constructor
  · exact FiniteDimensional.right k⟮X⟯ E⟮X⟯ L
  · exact Algebra.isSeparable_tower_top_of_isSeparable k⟮X⟯ E⟮X⟯ L

end Mathproof.Problem18ConstantExtensionChart20260930
end
end

-- Module 1271/1686: Mathproof.Meta.Problem18PoleSpaceConstantExtension20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Scalar extension gives the reverse dimension bound for actual bounded-pole spaces. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18PoleSpaceConstantExtension20260930
open Module FunctionField Problem18PoleSpaceConstantDescent20260930
  Problem18ConstantTensorTwist20260930 Problem18ConstantFieldDegree20260930
open scoped TensorProduct

variable (k F E L : Type*) [Field k] [Field F] [Field E] [Field L]
  [Algebra k F] [Algebra k E] [Algebra k L] [Algebra F L] [Algebra E L]
  [IsScalarTower k F L] [IsScalarTower k E L]
  [FiniteDimensional k E] [Algebra.IsSeparable k E]
  [FunctionField.IsFullConstantField k F]

/-- Multiplication with the constants tensor factor first is genuinely bijective. -/
theorem constantTensorMap_right_bijective (hgen : constantCompositum F E L = ⊤) :
    Function.Bijective (constantTensorMap k E F L) := by
  have he : (constantTensorMap k E F L : E ⊗[k] F → L) =
      (constantTensorEquiv k F E L hgen) ∘ (TensorProduct.comm k E F) := by
    funext z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [mul_comm]
    | add x y hx hy => simp only [map_add, Function.comp_apply] at hx hy ⊢; rw [hx,hy]
  rw [he]
  exact (constantTensorEquiv k F E L hgen).bijective.comp (TensorProduct.comm k E F).bijective

/-- The actual compositum tensor presentation, linear over the enlarged constants. -/
def constantTensorEquiv_right (hgen : constantCompositum F E L = ⊤) :
    E ⊗[k] F ≃ₐ[E] L :=
  AlgEquiv.ofBijective (constantTensorMap k E F L) (constantTensorMap_right_bijective k F E L hgen)

@[simp] theorem constantTensorEquiv_right_tmul (hgen : constantCompositum F E L = ⊤)
    (a : E) (b : F) :
    constantTensorEquiv_right k F E L hgen (a ⊗ₜ[k] b) =
      algebraMap E L a * algebraMap F L b := constantTensorMap_tmul k E F L a b

variable [Finite E] [FiniteDimensional F L]

/-- Actual scalar extension of a bounded-pole subspace embeds in the upstairs space. -/
theorem poleSpace_finrank_ge (hgen : constantCompositum F E L = ⊤) (x : F) (r : Nat)
    [FiniteDimensional k (poleSpace k F x r)]
    [FiniteDimensional E (poleSpace E L (algebraMap F L x) r)] :
    finrank k (poleSpace k F x r) ≤ finrank E (poleSpace E L (algebraMap F L x) r) := by
  let W := poleSpace k F x r
  let U := poleSpace E L (algebraMap F L x) r
  let e := constantTensorEquiv_right k F E L hgen
  let ψ : E ⊗[k] W →ₗ[E] L := e.toLinearMap.comp (W.subtype.baseChange E)
  have hψ (z : E ⊗[k] W) : ψ z ∈ U := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [ψ, LinearMap.comp_apply, LinearMap.baseChange_tmul, AlgEquiv.toLinearMap_apply,
        e, constantTensorEquiv_right_tmul, Submodule.subtype_apply]
      rw [← Algebra.smul_def]
      apply U.smul_mem
      exact (poleBound_constants_iff k L E _ _ r).mp
        (poleBound_algebraMap k F L x b r b.property)
    | add y z hy hz => simpa only [map_add] using U.add_mem hy hz
  let φ : E ⊗[k] W →ₗ[E] U := ψ.codRestrict U hψ
  have hinj : Function.Injective φ := by
    intro z w h
    apply Module.Flat.lTensor_preserves_injective_linearMap W.subtype W.injective_subtype
    apply e.injective
    exact congrArg Subtype.val h
  have hdim := LinearMap.finrank_le_finrank_of_injective hinj
  simpa only [Module.finrank_baseChange] using hdim

/-- Both trace descent and actual scalar extension identify the dimensions exactly. -/
theorem poleSpace_finrank_eq [IsGalois F L]
    (hgen : constantCompositum F E L = ⊤) (x : F) (r : Nat)
    [FiniteDimensional k (poleSpace k F x r)]
    [FiniteDimensional E (poleSpace E L (algebraMap F L x) r)] :
    finrank E (poleSpace E L (algebraMap F L x) r) = finrank k (poleSpace k F x r) :=
  le_antisymm (poleSpace_finrank_le k F L E hgen x r)
    (poleSpace_finrank_ge k F E L hgen x r)

end Mathproof.Problem18PoleSpaceConstantExtension20260930
end
end

-- Module 1272/1686: Mathproof.Meta.Problem18ConstantExtensionGenus20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Genus is invariant under genuine finite extension of full constants. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Polynomial RatFunc
attribute [local instance] Polynomial.algebra
namespace Mathproof.Problem18ConstantExtensionGenus20260930
open Module FunctionField FunctionField.Chart
open Problem18ConstantDescentGenus20260930 Problem18PoleSpaceConstantExtension20260930
  Problem18PoleSpaceConstantDescent20260930 Problem18ConstantFieldDegree20260930
  Problem18ConstantExtensionExact20260930

variable (k F E L : Type*) [Field k] [Field F] [Field E] [Field L]
  [Fintype k] [Finite E] [Algebra k F] [Algebra k E] [Algebra k L]
  [Algebra F L] [Algebra E L] [IsScalarTower k F L] [IsScalarTower k E L]
  [FiniteDimensional F L] [IsGalois F L] [FunctionField.IsFullConstantField k F]
  [Algebra k[X] F] [Algebra k⟮X⟯ F] [IsScalarTower k k[X] F]
  [IsScalarTower k[X] k⟮X⟯ F] [_root_.FunctionField k F]
  [Algebra.IsSeparable k⟮X⟯ F]
  [Algebra E[X] L] [Algebra E⟮X⟯ L] [IsScalarTower E E[X] L]
  [IsScalarTower E[X] E⟮X⟯ L] [_root_.FunctionField E L]
  [Algebra.IsSeparable E⟮X⟯ L]
  [Algebra k⟮X⟯ L] [IsScalarTower k⟮X⟯ F L]
  [hRatTower : @IsScalarTower k⟮X⟯ E⟮X⟯ L
    (inferInstance : Algebra k⟮X⟯ E⟮X⟯).toSMul _ _]

/-- Actual Riemann--Roch dimensions are invariant under extension of constants. -/
theorem ell_extension_eq (hgen : constantCompositum F E L = ⊤)
    (hx : algebraMap F L (XK k F) = XK E L) (r : Nat) :
    ell E L (r • polarDivisor E L (XK E L)) =
      ell k F (r • polarDivisor k F (XK k F)) := by
  letI : FiniteDimensional k (poleSpace k F (XK k F) r) := by
    rw [poleSpace_eq_RRspace k F _ (XK_ne_zero k F) r]
    infer_instance
  letI : FiniteDimensional E (poleSpace E L (algebraMap F L (XK k F)) r) := by
    rw [hx, poleSpace_eq_RRspace E L _ (XK_ne_zero E L) r]
    infer_instance
  have h := poleSpace_finrank_eq k F E L hgen (XK k F) r
  rw [hx, poleSpace_eq_RRspace E L _ (XK_ne_zero E L) r,
    poleSpace_eq_RRspace k F _ (XK_ne_zero k F) r] at h
  exact h

include hRatTower in
/-- Extending constants cannot increase genus; the dimension comparison is proved above. -/
theorem genus_extension_le (hgen : constantCompositum F E L = ⊤)
    (hx : algebraMap F L (XK k F) = XK E L) :
    letI := full_constant_extension_exact k F E L hgen
    genus E L ≤ genus k F := by
  letI := full_constant_extension_exact k F E L hgen
  have hd := functionField_finrank_eq k F E L hgen
  have hdegF (r : Nat) : deg k F (r • polarDivisor k F (XK k F)) =
      (r : ℤ)*finrank k⟮X⟯ F := by rw [deg_nsmul, deg_polarX_eq_finrank]
  have hdegL (r : Nat) : deg E L (r • polarDivisor E L (XK E L)) =
      (r : ℤ)*finrank k⟮X⟯ F := by rw [deg_nsmul, deg_polarX_eq_finrank, hd]
  have hg : (genus E L : ℤ) ≤ genus k F := by
    apply genus_le_of_family E L (polarDivisor E L (XK E L)) 0
    · intro r
      have he := ell_extension_eq k F E L hgen hx r
      have hb := riemann_ineq k F (r • polarDivisor k F (XK k F))
      simp only [zero_add, defect]
      rw [hdegL, he]
      rw [hdegF] at hb
      omega
    · intro m
      let r := (m+genus k F).toNat
      refine ⟨r,?_⟩
      have he := ell_extension_eq k F E L hgen hx r
      have hb := riemann_ineq k F (r • polarDivisor k F (XK k F))
      rw [hdegF] at hb
      have hn : (1 : ℤ) ≤ finrank k⟮X⟯ F := by exact_mod_cast
        (finrank_pos (R := k⟮X⟯) (M := F))
      have hr : m+genus k F ≤ (r : ℤ) := Int.self_le_toNat _
      have hr0 : (0 : ℤ) ≤ r := Int.natCast_nonneg _
      simp only [zero_add]
      rw [he]
      nlinarith
  exact_mod_cast hg

include hRatTower in
/-- Full genus invariance, with the enlarged full-constant-field condition discharged. -/
theorem genus_extension_eq (hgen : constantCompositum F E L = ⊤)
    (hx : algebraMap F L (XK k F) = XK E L) :
    letI := full_constant_extension_exact k F E L hgen
    genus E L = genus k F := by
  letI := full_constant_extension_exact k F E L hgen
  exact le_antisymm (genus_extension_le k F E L hgen hx)
    (genus_descent_le k F E L hgen hx)

end Mathproof.Problem18ConstantExtensionGenus20260930
end
end

-- Module 1273/1686: Mathproof.Meta.Problem18PowerSumRadius20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Finite power-sum separation by actual root-elimination operators. -/
namespace Mathproof.Problem18PowerSumRadius20260930

/-- A fixed nonzero amplitude cannot hide exponential growth above the comparison radius. -/
theorem le_of_weighted_powers_le (a b C R : ℝ) (ha : 0<a) (hR : 0<R)
    (h : ∀ n : Nat, a*b^n≤C*R^n) : b≤R := by
  by_contra hb
  have hratio : 1<b/R := (one_lt_div hR).mpr (lt_of_not_ge hb)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (C/a) hratio
  have hle : (b/R)^n≤C/a := by
    rw [div_pow]
    apply (div_le_div_iff₀ (pow_pos hR n) ha).mpr
    nlinarith [h n]
  exact (not_lt_of_ge hle) hn

/-- A finite complex power sum bounded by C R^n has no nonzero-weight root outside radius R.
The coefficients may be complex and may cancel; finite elimination proves separation. -/
theorem power_sum_radius (s : Finset ℂ) (c : ℂ → ℂ) (C R : ℝ) (hR : 0<R)
    (hbound : ∀ n : Nat, ‖∑ z∈s, c z*z^n‖≤C*R^n)
    (α : ℂ) (hα : α∈s) (hc : c α≠0) : ‖α‖≤R := by
  classical
  induction s using Finset.strongInductionOn generalizing c C with
  | _ s ih =>
    by_cases hs : s={α}
    · apply le_of_weighted_powers_le ‖c α‖ ‖α‖ C R (norm_pos_iff.mpr hc) hR
      intro n
      simpa only [hs,Finset.sum_singleton,norm_mul,norm_pow] using hbound n
    · obtain ⟨β,hβ,hβα⟩ : ∃ β∈s, β≠α := by
        by_contra hn
        apply hs
        apply Finset.eq_singleton_iff_unique_mem.mpr
        refine ⟨hα,?_⟩
        intro z hz
        by_contra hzα
        exact hn ⟨z,hz,hzα⟩
      let d : ℂ → ℂ := fun z => c z*(z-β)
      have hdiff (n : Nat) : (∑ z∈s.erase β, d z*z^n)=
          (∑ z∈s,c z*z^(n+1))-β*(∑ z∈s,c z*z^n) := by
        have he := Finset.sum_erase_add s (fun z => d z*z^n) hβ
        have hdβ : d β=0 := by simp [d]
        rw [hdβ,zero_mul,add_zero] at he
        rw [he,Finset.mul_sum,← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro z hz
        dsimp [d]
        rw [pow_succ]
        ring
      have hbound' (n : Nat) : ‖∑ z∈s.erase β,d z*z^n‖≤(C*(R+‖β‖))*R^n := by
        rw [hdiff]
        calc
          ‖(∑ z∈s,c z*z^(n+1))-β*(∑ z∈s,c z*z^n)‖ ≤
              ‖∑ z∈s,c z*z^(n+1)‖+‖β*(∑ z∈s,c z*z^n)‖ := norm_sub_le _ _
          _ ≤ C*R^(n+1)+‖β‖*(C*R^n) := by
            rw [norm_mul]
            exact add_le_add (hbound (n+1)) (mul_le_mul_of_nonneg_left (hbound n) (norm_nonneg β))
          _ = (C*(R+‖β‖))*R^n := by rw [pow_succ]; ring
      exact ih (s.erase β) (Finset.erase_ssubset hβ) d (C*(R+‖β‖)) hbound'
        (Finset.mem_erase.mpr ⟨Ne.symm hβα,hα⟩) (mul_ne_zero hc (sub_ne_zero.mpr (Ne.symm hβα)))

end Mathproof.Problem18PowerSumRadius20260930
end

-- Module 1274/1686: Mathproof.Meta.Problem18ZetaRadiusDescent20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Finite algebraic descent of eventual extension-degree estimates to every degree. -/
noncomputable section
namespace Mathproof.Problem18ZetaRadiusDescent20260930
open Problem18PowerSumRadius20260930 Problem18ZetaClosedPointPowerSum20260930
  Problem18EulerReciprocalRoots20260930

/-- An eventual multiset power-sum estimate controls every root, including repeated roots. -/
theorem multiset_radius_of_eventual (s : Multiset ℂ) (R C : ℝ) (hR : 0<R) (N : Nat)
    (hb : ∀ n : Nat, N≤n → ‖(s.map (fun α => α^n)).sum‖≤C*R^n)
    (α : ℂ) (hα : α∈s) : ‖α‖≤R := by
  classical
  by_cases ha : α=0
  · simpa [ha] using hR.le
  let c : ℂ → ℂ := fun z => (s.count z:ℂ)*z^N
  have hc : (s.count α:ℂ)≠0 := by
    exact_mod_cast Nat.ne_of_gt (Multiset.count_pos.mpr hα)
  apply power_sum_radius s.toFinset c (C*R^N) R hR ?_ α
    (Multiset.mem_toFinset.mpr hα) (mul_ne_zero hc (pow_ne_zero _ ha))
  intro n
  have he : (∑ z∈s.toFinset,c z*z^n)=(s.map (fun z => z^(N+n))).sum := by
    rw [Finset.sum_multiset_map_count]
    apply Finset.sum_congr rfl
    intro z _
    simp only [c,nsmul_eq_mul,pow_add,mul_assoc]
  rw [he]
  calc
    ‖(s.map (fun z => z^(N+n))).sum‖ ≤ C*R^(N+n) := hb _ (Nat.le_add_right _ _)
    _ = (C*R^N)*R^n := by rw [pow_add,mul_assoc]

/-- Once the radii are bounded, the power-sum constant becomes the actual number of roots. -/
theorem multiset_power_sum_bound (s : Multiset ℂ) (R : ℝ) (hR : 0≤R)
    (hs : ∀ α∈s, ‖α‖≤R) (n : Nat) :
    ‖(s.map (fun α => α^n)).sum‖≤(s.card:ℝ)*R^n := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_add,Nat.cast_one]
    calc
      ‖a^n+(s.map (fun α => α^n)).sum‖ ≤ ‖a^n‖+‖(s.map (fun α => α^n)).sum‖ := norm_add_le _ _
      _ ≤ R^n+(s.card:ℝ)*R^n := by
        rw [norm_pow]
        exact add_le_add (pow_le_pow_left₀ (norm_nonneg a) (hs a (by simp)) n)
          (ih (fun α hα => hs α (by simp [hα])))
      _ = ((s.card:ℝ)+1)*R^n := by ring

open FunctionField FunctionField.Chart
open scoped Polynomial RatFunc
variable (k K : Type*) [Field k] [Field K] [Finite k]
  [Algebra k K] [Algebra k[X] K] [Algebra k⟮X⟯ K] [IsScalarTower k k[X] K]
  [IsScalarTower k[X] k⟮X⟯ K] [_root_.FunctionField k K]
  [Algebra.IsSeparable k⟮X⟯ K] [FunctionField.IsFullConstantField k K]

/-- An eventual true point-sum bound gives the uniform genus bound in every positive degree.
The degree-one divisor and eventual bound remain explicit inputs for the cover argument to discharge. -/
theorem closed_point_error_of_eventual (B : DivisorA k K) (hB : deg k K B=1)
    (R C : ℝ) (hR : 0<R) (N : Nat)
    (hb : ∀ n : Nat, N≤n →
      ‖(closedPointSum k K n:ℂ)-((Nat.card k:ℂ)^n+1)‖≤C*R^n) :
    ∀ n : Nat, n≠0 →
      ‖(closedPointSum k K n:ℂ)-((Nat.card k:ℂ)^n+1)‖≤(2*genus k K:Nat)*R^n := by
  obtain ⟨P,hdeg,_,hP⟩ := exists_closed_point_numerator k K B hB
  have hr : ∀ α∈P.reverse.roots, ‖α‖≤R := by
    apply multiset_radius_of_eventual P.reverse.roots R C hR (N+1)
    intro n hn
    have hz : n≠0 := by omega
    have he : (closedPointSum k K n:ℂ)-((Nat.card k:ℂ)^n+1)=
        -(P.reverse.roots.map (fun α => α^n)).sum := by rw [hP n hz]; ring
    have h := hb n (by omega)
    rwa [he,norm_neg] at h
  intro n hn
  rw [hP n hn,sub_sub_cancel_left,norm_neg]
  apply (multiset_power_sum_bound _ R hR.le hr n).trans
  have hc : (P.reverse.roots.card:ℝ)≤(2*genus k K:Nat) := by
    exact_mod_cast (reciprocal_roots_card_le P).trans hdeg
  exact mul_le_mul_of_nonneg_right hc (pow_nonneg hR.le n)

end Mathproof.Problem18ZetaRadiusDescent20260930
end
end

-- Module 1275/1686: Mathproof.Meta.Problem18DegreeOneDivisorDescent20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! A degree-one divisor constructed from actual closed points in consecutive extension degrees. -/
noncomputable section
namespace Mathproof.Problem18DegreeOneDivisorDescent20260930
open FunctionField FunctionField.Chart Problem18ZetaClosedPointPowerSum20260930
  Problem18EffectiveDivisorEuler20260930
open scoped Polynomial RatFunc
variable (k K : Type*) [Field k] [Field K] [Finite k]
  [Algebra k K] [Algebra k[X] K] [Algebra k⟮X⟯ K] [IsScalarTower k k[X] K]
  [IsScalarTower k[X] k⟮X⟯ K] [_root_.FunctionField k K]
  [Algebra.IsSeparable k⟮X⟯ K] [FunctionField.IsFullConstantField k K]

/-- Positivity of the literal closed-point sum supplies an actual place whose degree divides n. -/
theorem exists_place_degree_dvd_of_positive (n : Nat) (hn : 0<closedPointSum k K n) :
    ∃ P : PlaceA k K, placeDegree k K P∣n := by
  classical
  unfold closedPointSum at hn
  obtain ⟨P,_,hP⟩ := Finset.sum_pos_iff.mp hn
  refine ⟨P.val,?_⟩
  by_contra hd
  simp [hd] at hP

/-- Two consecutive true positive point sums construct an actual integral divisor of degree one. -/
theorem degree_one_divisor_of_consecutive (m : Nat)
    (h0 : 0<closedPointSum k K m) (h1 : 0<closedPointSum k K (m+1)) :
    ∃ D : DivisorA k K, deg k K D=1 := by
  obtain ⟨P,hP⟩ := exists_place_degree_dvd_of_positive k K m h0
  obtain ⟨Q,hQ⟩ := exists_place_degree_dvd_of_positive k K (m+1) h1
  refine ⟨Finsupp.single Q (((m+1)/placeDegree k K Q:Nat):ℤ)-
    Finsupp.single P ((m/placeDegree k K P:Nat):ℤ),?_⟩
  rw [deg_sub,deg_single,deg_single]
  have hP' : (((m/placeDegree k K P:Nat):ℤ)*(placeDegree k K P:ℤ))=(m:ℤ) := by
    exact_mod_cast Nat.div_mul_cancel hP
  have hQ' : ((((m+1)/placeDegree k K Q:Nat):ℤ)*(placeDegree k K Q:ℤ))=((m+1:Nat):ℤ) := by
    exact_mod_cast Nat.div_mul_cancel hQ
  rw [hP',hQ']
  omega

/-- Eventual positivity suffices; no rational-place or degree-one-divisor input survives. -/
theorem degree_one_divisor_of_eventual (N : Nat)
    (h : ∀ n : Nat, N≤n → 0<closedPointSum k K n) :
    ∃ D : DivisorA k K, deg k K D=1 :=
  degree_one_divisor_of_consecutive k K N (h N le_rfl) (h (N+1) (Nat.le_succ N))

/-- A genuine eventual square-root-scale error implies eventual positivity of actual point sums. -/
theorem eventual_positive_of_error (R C : ℝ) (hR : 0<R)
    (hRq : R<(Nat.card k:ℝ)) (N : Nat)
    (hb : ∀ n : Nat, N≤n →
      ‖(closedPointSum k K n:ℂ)-((Nat.card k:ℂ)^n+1)‖≤C*R^n) :
    ∃ M : Nat, ∀ n : Nat, M≤n → 0<closedPointSum k K n := by
  have hr : 1<(Nat.card k:ℝ)/R := (one_lt_div hR).mpr hRq
  obtain ⟨M,hM⟩ := pow_unbounded_of_one_lt C hr
  refine ⟨max N M,fun n hn => ?_⟩
  have hnN : N≤n := (le_max_left _ _).trans hn
  have hnM : M≤n := (le_max_right _ _).trans hn
  have hpow : C*R^n<(Nat.card k:ℝ)^n := by
    have h : C<((Nat.card k:ℝ)/R)^n := hM.trans_le (pow_le_pow_right₀ hr.le hnM)
    rw [div_pow] at h
    exact (lt_div_iff₀ (pow_pos hR n)).mp h
  have h := hb n hnN
  by_contra hz
  have hz : closedPointSum k K n=0 := by omega
  have he : (Nat.card k:ℂ)^n+1=((Nat.card k^n+1:Nat):ℂ) := by push_cast; rfl
  rw [hz,Nat.cast_zero,zero_sub,norm_neg,he,Complex.norm_natCast] at h
  push_cast at h
  linarith

/-- The complete zeta descent has no degree-one-place or degree-one-divisor assumption.
Only the actual eventual point estimate remains to be provided by the cover construction. -/
theorem closed_point_uniform_error_of_eventual (R C : ℝ) (hR : 0<R)
    (hRq : R<(Nat.card k:ℝ)) (N : Nat)
    (hb : ∀ n : Nat, N≤n →
      ‖(closedPointSum k K n:ℂ)-((Nat.card k:ℂ)^n+1)‖≤C*R^n) :
    ∀ n : Nat, n≠0 →
      ‖(closedPointSum k K n:ℂ)-((Nat.card k:ℂ)^n+1)‖≤(2*genus k K:Nat)*R^n := by
  obtain ⟨M,hM⟩ := eventual_positive_of_error k K R C hR hRq N hb
  obtain ⟨B,hB⟩ := degree_one_divisor_of_eventual k K M hM
  exact Problem18ZetaRadiusDescent20260930.closed_point_error_of_eventual k K B hB R C hR N hb
end Mathproof.Problem18DegreeOneDivisorDescent20260930
end
end

-- Module 1286/1686: Mathproof.Meta.Problem18IMPFieldProgram20261001
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
namespace Mathproof.Problem18IMPFieldProgram20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning Lax13Proofs.Compile
open Problem18AllFormatRoot20260930
open Problem18IMPFieldLayout20261001 Problem18IMPFieldAddition20261001
open Problem18IMPFieldMultiplication20261001 Problem18IMPFieldPower20261001
open Problem18IMPFieldPowerInitialization20261001 Problem18IMPFieldPrimitives20261001
open Problem18IMPFixedCoordinates20261001 Problem18IMPFieldIO20261001
open Problem18IMPFieldCompilerLayout20261001

inductive Operation where
  | primitive (op : Primitive)
  | equality
  | coordinates

def blockNames (base : String) : Names :=
  ⟨canonical.mem,base,canonical.i,canonical.e,canonical.value⟩

def outputNames : Names :=
  ⟨canonical.mem,canonical.outBase,canonical.i,canonical.flag,canonical.value⟩

def pointerExpr (n : Nat) : Expr :=
  .add (.mul (.lit n) (.var canonical.e)) (.lit 1)

def readHeader : Com :=
  .seq (.read canonical.flag) <|
  .seq (.read canonical.p) <|
  .seq (.read canonical.e) <| .read canonical.exp

def initializePointers : Com :=
  .seq (.assign canonical.modBase (.lit 0)) <|
  .seq (.assign canonical.aBase (pointerExpr 1)) <|
  .seq (.assign canonical.bBase (pointerExpr 2)) <|
  .seq (.assign canonical.outBase (pointerExpr 3)) <|
    .assign coordinateNames.workBase (pointerExpr 5)

def loadCoefficients : Com :=
  .seq (readBlock (blockNames canonical.modBase)) <|
  .seq (.store canonical.mem (.var canonical.e) (.lit 1)) <|
  .seq (readBlock (blockNames canonical.aBase)) <|
    readBlock (blockNames canonical.bBase)

def compute : Operation → Com
  | .primitive op=>op.code
  | .equality=>eqRoutine canonical
  | .coordinates=>coordinateRoutine

def outputCount : Operation→Nat
  | .coordinates=>2
  | _=>1

def finish (op : Operation) : Com :=
  match op with
  | .equality=>.write (.var canonical.flag)
  | _=>.seq (.assign canonical.flag (.mul (.lit (outputCount op)) (.var canonical.e)))
      (writeBlock outputNames)

/-- A literal program on the compiler's length-prefixed natural input stream. -/
def fieldProgram (op : Operation) : Com :=
  .seq readHeader <| .seq initializePointers <| .seq loadCoefficients <|
    .seq (compute op) (finish op)

variable {K : Type} [Field K] (F : FieldPresentation K)

def coefficients (x : K) : List Nat := List.ofFn fun i=>(F.coordinate x i).val

def modulus : List Nat := List.ofFn fun i=>(F.modulus i).val

def fieldInput (a b : K) (q : Nat) : List Nat :=
  [F.p,F.e,q]++modulus F++coefficients F a++coefficients F b

/-- The monic modulus uses e+1 cells; all arrays are zero initialized by the actual compiler. -/
def extents (e : Nat) (array : String) : Nat :=
  if array=canonical.mem then 13*e+1 else if array=canonical.scratch then 16*(e+1) else 0

theorem fieldInput_length (a b : K) (q : Nat) : (fieldInput F a b q).length=3+3*F.e := by
  simp [fieldInput,modulus,coefficients]
  omega

theorem coefficients_bound (a : K) : ∀v∈coefficients F a,v<F.p := by
  intro v hv
  obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hv
  exact (F.coordinate a i).isLt

theorem modulus_bound : ∀v∈modulus F,v<F.p := by
  intro v hv
  obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hv
  exact (F.modulus i).isLt

def headerState (σ : Env) (length p e q : Nat) (rest : List Nat) : Env :=
  {(((σ.setVar canonical.flag length).setVar canonical.p p).setVar canonical.e e).setVar
    canonical.exp q with inp:=rest}

theorem readHeader_run {B length p e q : Nat} (σ : Env) (rest : List Nat)
    (hin : σ.inp=length::p::e::q::rest) :
    Run B readHeader σ (headerState σ length p e q rest) 4 := by
  let σ₁ : Env := {σ.setVar canonical.flag length with inp:=p::e::q::rest}
  let σ₂ : Env := {σ₁.setVar canonical.p p with inp:=e::q::rest}
  let σ₃ : Env := {σ₂.setVar canonical.e e with inp:=q::rest}
  have h₁ : Run B (.read canonical.flag) σ σ₁ 1 := Run.read hin
  have h₂ : Run B (.read canonical.p) σ₁ σ₂ 1 := Run.read rfl
  have h₃ : Run B (.read canonical.e) σ₂ σ₃ 1 := Run.read rfl
  have h₄ : Run B (.read canonical.exp) σ₃ (headerState σ length p e q rest) 1 :=
    Run.read rfl
  exact h₁.seq (h₂.seq (h₃.seq h₄))

def pointerState (σ : Env) (e : Nat) : Env :=
  ((((σ.setVar canonical.modBase 0).setVar canonical.aBase (e+1)).setVar
    canonical.bBase (2*e+1)).setVar canonical.outBase (3*e+1)).setVar
      coordinateNames.workBase (5*e+1)

theorem initializePointers_run {B e : Nat} (σ : Env)
    (he : σ.vars canonical.e=e) (hB : 5*(e+1)<B) :
    Run B initializePointers σ (pointerState σ e) 30 := by
  change σ.vars "P18.e"=e at he
  have hz : (Expr.lit 0).evalB B σ=some 0 := evalB_lit (by omega)
  have h₁ : (pointerExpr 1).evalB B (σ.setVar canonical.modBase 0)=some (e+1) := by
    simp [pointerExpr,Expr.evalB,Expr.add,Expr.mul,fit,Bop.apply,canonical,he,
      show 1<B by omega,show e<B by omega,show e+1<B by omega]
  have h₂ : (pointerExpr 2).evalB B
      ((σ.setVar canonical.modBase 0).setVar canonical.aBase (e+1))=some (2*e+1) := by
    simp [pointerExpr,Expr.evalB,Expr.add,Expr.mul,fit,Bop.apply,canonical,he,
      show 1<B by omega,show 2<B by omega,show e<B by omega,show 2*e<B by omega,show 2*e+1<B by omega]
  have h₃ : (pointerExpr 3).evalB B
      (((σ.setVar canonical.modBase 0).setVar canonical.aBase (e+1)).setVar
        canonical.bBase (2*e+1))=some (3*e+1) := by
    simp [pointerExpr,Expr.evalB,Expr.add,Expr.mul,fit,Bop.apply,canonical,he,
      show 1<B by omega,show 3<B by omega,show e<B by omega,show 3*e<B by omega,show 3*e+1<B by omega]
  have h₄ : (pointerExpr 5).evalB B
      ((((σ.setVar canonical.modBase 0).setVar canonical.aBase (e+1)).setVar
        canonical.bBase (2*e+1)).setVar canonical.outBase (3*e+1))=some (5*e+1) := by
    simp [pointerExpr,Expr.evalB,Expr.add,Expr.mul,fit,Bop.apply,canonical,coordinateNames,he,
      show 1<B by omega,show 5<B by omega,show e<B by omega,show 5*e<B by omega,show 5*e+1<B by omega]
  exact ((Run.assign (x:=canonical.modBase) hz).seq
    ((Run.assign (x:=canonical.aBase) h₁).seq
    ((Run.assign (x:=canonical.bBase) h₂).seq
    ((Run.assign (x:=canonical.outBase) h₃).seq
      (Run.assign (x:=coordinateNames.workBase) h₄))))).mono (by
        simp [Expr.size,pointerExpr,Expr.add,Expr.mul])

def loadedModulus (σ : Env) (ms as bs : List Nat) : Env :=
  readState (blockNames canonical.modBase) σ ms (as++bs) ms.length

def loadedMonic (σ : Env) (ms as bs : List Nat) : Env :=
  (loadedModulus σ ms as bs).setArr canonical.mem ms.length 1

def loadedFirst (σ : Env) (ms as bs : List Nat) : Env :=
  readState (blockNames canonical.aBase) (loadedMonic σ ms as bs) as bs as.length

def loadedState (σ : Env) (ms as bs : List Nat) : Env :=
  readState (blockNames canonical.bBase) (loadedFirst σ ms as bs) bs [] bs.length

theorem blockNames_valid (base : String) (hi : base≠canonical.i)
    (he : base≠canonical.e) (hv : base≠canonical.value) : (blockNames base).Valid := by
  simp only [canonical] at hi he hv
  simp [Names.Valid,blockNames,hi,he,hv,canonical]

theorem readState_length (r : Names) (σ : Env) (xs rest : List Nat) (j : Nat) (a : String) :
    ((readState r σ xs rest j).arrs a).length=(σ.arrs a).length := by
  simp [readState,pointState_array_length]

theorem loadCoefficients_run {B e : Nat} (σ : Env) (ms as bs : List Nat)
    (he : σ.vars canonical.e=e) (hm : ms.length=e) (ha : as.length=e) (hb : bs.length=e)
    (hmod : σ.vars canonical.modBase=0) (hfirst : σ.vars canonical.aBase=e+1)
    (hsecond : σ.vars canonical.bBase=2*e+1)
    (hin : σ.inp=ms++as++bs) (hfit : 3*e+1≤(σ.arrs canonical.mem).length)
    (hword : (σ.arrs canonical.mem).length<B) (hepos : 0<e)
    (hvalues : ∀v∈ms++as++bs,v<B) :
    Run B loadCoefficients σ (loadedState σ ms as bs) (100*(e+1)) := by
  have hmvalid : (blockNames canonical.modBase).Valid := by
    apply blockNames_valid <;> decide
  have havalid : (blockNames canonical.aBase).Valid := by
    apply blockNames_valid <;> decide
  have hbvalid : (blockNames canonical.bBase).Valid := by
    apply blockNames_valid <;> decide
  have hmRun:=readBlock_run (blockNames canonical.modBase) hmvalid σ ms (as++bs)
    (by simpa [List.append_assoc] using hin) (by omega) (by simpa [blockNames,hm] using he)
    (by simpa [blockNames,hmod,hm] using (show e≤(σ.arrs canonical.mem).length by omega))
    hword (fun v hv=>hvalues v (by simp [hv]))
  have hme : (loadedModulus σ ms as bs).vars canonical.e=e := by
    simpa [loadedModulus,blockNames,canonical] using
      readState_vars (blockNames canonical.modBase) σ ms (as++bs) ms.length canonical.e
        (by decide) (by decide) |>.trans he
  have hmLen : ((loadedModulus σ ms as bs).arrs canonical.mem).length=
      (σ.arrs canonical.mem).length := readState_length _ _ _ _ _ _
  have hs := Run.store (a:=canonical.mem)
    (show (Expr.var canonical.e).evalB B (loadedModulus σ ms as bs)=some e from
      by simpa only [hme] using evalB_var (σ:=loadedModulus σ ms as bs) (x:=canonical.e) (by rw [hme]; omega))
    (evalB_lit (by omega : 1<B)) (by rw [hmLen]; omega)
  have hma : (loadedMonic σ ms as bs).vars canonical.aBase=e+1 := by
    simp only [loadedMonic,vars_setArr]
    exact (readState_vars _ _ _ _ _ _ (by decide) (by decide)).trans hfirst
  have hmb : (loadedMonic σ ms as bs).vars canonical.bBase=2*e+1 := by
    simp only [loadedMonic,vars_setArr]
    exact (readState_vars _ _ _ _ _ _ (by decide) (by decide)).trans hsecond
  have hme' : (loadedMonic σ ms as bs).vars canonical.e=e := by
    simpa only [loadedMonic,vars_setArr] using hme
  have hmaLen : ((loadedMonic σ ms as bs).arrs canonical.mem).length=
      (σ.arrs canonical.mem).length := by simp [loadedMonic,hmLen]
  have haRun:=readBlock_run (blockNames canonical.aBase) havalid (loadedMonic σ ms as bs) as bs
    (by simp [loadedMonic,loadedModulus,readState]) (by omega)
    (by simpa [blockNames,ha] using hme')
    (by simp only [blockNames,hma,hmaLen,ha]; omega)
    (by rw [show (blockNames canonical.aBase).array=canonical.mem from rfl,hmaLen]; exact hword)
    (fun v hv=>hvalues v (by simp [hv]))
  have hae : (loadedFirst σ ms as bs).vars canonical.e=e :=
    (readState_vars _ _ _ _ _ _ (by decide) (by decide)).trans hme'
  have hab : (loadedFirst σ ms as bs).vars canonical.bBase=2*e+1 :=
    (readState_vars _ _ _ _ _ _ (by decide) (by decide)).trans hmb
  have haLen : ((loadedFirst σ ms as bs).arrs canonical.mem).length=
      (σ.arrs canonical.mem).length := (readState_length _ _ _ _ _ _).trans hmaLen
  have hbRun:=readBlock_run (blockNames canonical.bBase) hbvalid (loadedFirst σ ms as bs) bs []
    (by simp [loadedFirst,readState]) (by omega) (by simpa [blockNames,hb] using hae)
    (by simp only [blockNames,hab,haLen,hb]; omega)
    (by rw [show (blockNames canonical.bBase).array=canonical.mem from rfl,haLen]; exact hword)
    (fun v hv=>hvalues v (by simp [hv]))
  have hs' : Run B (.store canonical.mem (.var canonical.e) (.lit 1))
      (loadedModulus σ ms as bs) (loadedMonic σ ms as bs) 3 := by
    simpa only [loadedMonic,hm,Expr.size] using hs
  have hseq:=hmRun.seq (hs'.seq (haRun.seq hbRun))
  exact hseq.mono (show
    20*(ms.length+1)+(1+(Expr.var canonical.e).size+(Expr.lit 1).size+
      (20*(as.length+1)+20*(bs.length+1)))≤100*(e+1) by
        simp only [hm,ha,hb,Expr.size]; omega)

end Mathproof.Problem18IMPFieldProgram20261001
end

