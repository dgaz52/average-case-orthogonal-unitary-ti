/-
Copyright (c) 2026 David Ganz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported to the module system in 2026. For third-party work see NOTICE.
-/
module
public import TI.M0064

@[expose] public section
set_option linter.all false

-- Module 92/1686: CompPoly.Data.List.Lemmas
/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Gregor Mitscha-Baude
-/
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Auxiliary lemmas for `List`
-/

public section
universe u v w

namespace List

variable {m : Type u → Type v} [Monad m] [LawfulMonad m] {α : Type w} {β : Type u}
    (f : α → β) (l : List α)

variable {α : Type*} {unit : α}

@[simp] theorem rightpad_length (n : Nat) (unit : α) (l : List α) :
    (rightpad n unit l).length = max n l.length := by
  simp only [rightpad, length_append, length_replicate, Nat.add_comm l.length _, Nat.sub_add_eq_max]

-- lemma getD_eq_getElem {l : List α} {i : Nat} {unit : α} (hi : i < l.length) :
--     l.getD i unit = l[i] := by
--   rw [getD_eq_getElem?_getD, getElem?_eq_getElem hi, Option.getD_some]

-- lemma getD_eq_default {l : List α} {i : Nat} {unit : α} (hi : i ≥ l.length) :
--     l.getD i unit = unit := by
--   rw [getD_eq_getElem?_getD, getElem?_eq_none hi, Option.getD_none]

@[simp] theorem rightpad_getD_eq_getD (l : List α) (n : Nat) (unit : α) (i : Nat) :
    (rightpad n unit l).getD i unit = l.getD i unit := by
  rcases (Nat.lt_or_ge i l.length) with h_lt | h_ge
  · have h_lt': i < (rightpad n unit l).length := by rw [rightpad_length]; omega
    simp only [h_lt, h_lt', getD_eq_getElem] -- eliminate `getD`
    simp [h_lt]
  rw [getD_eq_default _ _ h_ge] -- eliminate second `getD` for `unit`
  rcases (Nat.lt_or_ge i n) with h_lt₂ | h_ge₂
  · have h_lt' : i < (rightpad n unit l).length := by rw [rightpad_length]; omega
    rw [getD_eq_getElem _ _ h_lt'] -- eliminate first `getD`
    simp [h_ge]
  · have h_ge' : i ≥ (rightpad n unit l).length := by rw [rightpad_length]; omega
    rw [getD_eq_default _ _ h_ge'] -- eliminate first `getD`

theorem rightpad_getElem_eq_getD {a b : List α} {unit : α} {i : Nat}
    (h : i < (a.rightpad b.length unit).length) :
  (a.rightpad b.length unit)[i] = a.getD i unit := by
  rw [← rightpad_getD_eq_getD a b.length, getD_eq_getElem _ _ h]

/-- Given two lists of potentially different lengths, right-pads the shorter list with `unit`
  elements until they are the same length. -/
def matchSize (l₁ : List α) (l₂ : List α) (unit : α) : List α × List α :=
  (l₁.rightpad (l₂.length) unit, l₂.rightpad (l₁.length) unit)

end List
end
end

-- Module 93/1686: CompPoly.Data.Array.Lemmas
/-
Copyright (c) 2025 CompPoly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Gregor Mitscha-Baude
-/
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Auxiliary lemmas for `Array`
-/

public section
universe u

namespace Array

variable {α : Type*} {unit : α}

/-- Checks if an array of elements from a type `R` is a boolean array, i.e., if every element is
  either `0` or `1`. -/
def isBoolean {R : Type _} [Zero R] [One R] (a : Array R) : Prop :=
    ∀ i : Fin a.size, (a[i] = 0) ∨ (a[i] = 1)

lemma rightpad_toList {a : Array α} {n : Nat} {unit : α} :
    a.rightpad n unit = mk (a.toList.rightpad n unit) := by
  cases a
  simp

lemma rightpad_getElem_eq_getD {a : Array α} {n : Nat} {unit : α} {i : Nat}
    (h : i < (a.rightpad n unit).size) : (a.rightpad n unit)[i] = a.getD i unit := by
  simp_rw [rightpad_toList] at h ⊢
  -- By definition of `rightpad`, the element at position `i` in the right-padded array is
  -- the same as the element at position `i` in the original list `a` if `i` is within
  -- the bounds of `a`.
  have h_rightpad_getElem_eq_getD : (a.toList.rightpad n unit)[i] = a.toList.getD i unit := by
    grind
  cases a
  aesop

/-- `Array` version of `List.matchSize`, which rightpads the arrays to the same length. -/
@[reducible]
def matchSize (a b : Array α) (unit : α) : Array α × Array α :=
  (a.rightpad (b.size) unit, b.rightpad (a.size) unit)

attribute [simp] Array.getElem?_eq_getElem

-- @[simp] theorem matchSize_comm (a : Array α) (b : Array α) (unit : α) :
--     matchSize a b unit = (matchSize b a unit).swap := by
--   simp [matchSize, List.matchSize]

/-- find index from the end of an array -/
def findIdxRev? (cond : α → Bool) (as : Array α) : Option (Fin as.size) :=
  find ⟨ as.size, Nat.lt_succ_self _ ⟩
where
  find : Fin (as.size + 1) → Option (Fin as.size)
    | 0 => none
    | ⟨ i+1, h ⟩ =>
      if (cond as[i]) then
        some ⟨ i, Nat.lt_of_succ_lt_succ h ⟩
      else
        find ⟨ i, Nat.lt_of_succ_lt h ⟩

/-- if findIdxRev? finds an index, the condition is satisfied on that element -/
lemma findIdxRev?_def {cond} {as : Array α} {k : Fin as.size} :
    findIdxRev? cond as = some k → cond as[k] := by
  suffices aux : ∀ i, findIdxRev?.find cond as i = some k → cond as[k] by apply aux
  intro i
  unfold findIdxRev?.find
  induction i using findIdxRev?.find.induct cond as with
  | case1 => simp
  | case2 => simp [*]; rintro rfl; assumption
  | case3 => unfold findIdxRev?.find; simp [*]; assumption

/-- if findIdxRev? finds an index, then for every greater index the condition doesn't hold -/
lemma findIdxRev?_maximal {cond} {as : Array α} {k : Fin as.size} :
    findIdxRev? cond as = some k → ∀ j : Fin as.size, j > k → ¬ cond as[j] := by
  suffices aux : ∀ i, findIdxRev?.find cond as i = some k →
    ∀ j : Fin as.size, j > k → j.val < i → ¬ cond as[j] by
    intro h j j_gt_k
    exact aux ⟨ as.size, Nat.lt_succ_self _ ⟩ h j j_gt_k j.is_lt
  intro i
  unfold findIdxRev?.find
  induction i using findIdxRev?.find.induct cond as with
  | case1 => simp
  | case2 i =>
    simp [*]
    rintro rfl j (_: j > i) _ -- contradiction
    omega
  | case3 i _ not_true ih =>
    simp [*]
    unfold findIdxRev?.find
    intro h j j_gt_k j_lt_isucc
    specialize ih h j j_gt_k
    rcases (Nat.lt_or_eq_of_le (by omega): j < i ∨ j = i) with (j_lt_i | rfl)
    · specialize ih j_lt_i
      rwa [Bool.not_eq_true] at ih
    · simp only [not_true]

/-- if the condition is false on all elements, then findIdxRev? finds nothing -/
lemma findIdxRev?_eq_none {cond} {as : Array α} (h : ∀ i, (hi : i < as.size) → ¬ cond as[i]) :
    findIdxRev? cond as = none := by
  apply aux
where
  aux i : findIdxRev?.find cond as i = none := by
    unfold findIdxRev?.find
    split
    next => tauto
    next _ j _ =>
      split -- then/else cases inside .find
      next cond_true =>
        have cond_false : ¬ cond as[j] := h j _
        have : False := cond_false cond_true
        contradiction
      -- recursively invoke the theorem we are proving!
      apply aux

lemma findIdxRev?_empty_none {cond} {as : Array α} (h : as = #[]) :
    findIdxRev? cond as = none := by
  rw [h]
  apply findIdxRev?_eq_none
  simp

/-- if the condition is true on some element, then findIdxRev? finds something -/
lemma findIdxRev?_eq_some {cond} {as : Array α} (h : ∃ i, ∃ hi : i < as.size, cond as[i]) :
    ∃ k : Fin as.size, findIdxRev? cond as = some k := by
  obtain ⟨ i, hi, hcond ⟩ := h
  apply aux ⟨ as.size, Nat.lt_succ_self _ ⟩ ⟨ .mk i hi, hi, hcond ⟩
where
  aux (i : Fin (as.size + 1)) (h': ∃ i' : Fin as.size, i' < i.val ∧ cond as[i']) :
    ∃ k, findIdxRev?.find cond as i = some k := by
    unfold findIdxRev?.find
    split
    next => tauto
    next _ j hj =>
      split -- then/else cases inside .find
      · use .mk j (by omega)
      · obtain ⟨ k, hk : k < j + 1, hcond ⟩ := h'
        apply aux -- recursively invoke the theorem we are proving!
        have : k.val ≠ j := by rintro rfl; contradiction
        have : k.val < j := by omega
        use k

/-- Get the last element of an array, assuming the array is non-empty. -/
def getLast (a : Array α) (h : a.size > 0) : α := a[a.size - 1]

/-- Get the last element of an array, or `v₀` if the array is empty. -/
def getLastD (a : Array α) (v₀ : α) : α := a.getD (a.size - 1) v₀

end Array
end
end

-- Module 94/1686: CompPoly.Univariate.Raw.Core
/-
Copyright (c) 2025 CompPoly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Gregor Mitscha-Baude, Derek Sorensen, Desmond Coles
-/
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Raw Computable Univariate Polynomials

Core definitions for array-backed computable univariate polynomials.
-/

public section

open Polynomial

namespace CompPoly

/-- A type analogous to `Polynomial` that supports computable operations. This is defined to be a
  wrapper around `Array`.

  For example, the Array `#[1,2,3]` represents the polynomial `1 + 2x + 3x^2`.
  Two arrays may represent the same polynomial via zero-padding,
  for example `#[1,2,3] = #[1,2,3,0,0,0,...]`.
-/
@[expose, reducible, inline, specialize]
def CPolynomial.Raw (R : Type*) := Array R

namespace CPolynomial.Raw

/-- Construct a `CPolynomial.Raw` from an array of coefficients. -/
@[expose, reducible]
def mk {R : Type*} (coeffs : Array R) : CPolynomial.Raw R := coeffs

/-- Extract the underlying array of coefficients. -/
@[expose, reducible]
def coeffs {R : Type*} (p : CPolynomial.Raw R) : Array R := p

variable {R : Type*}
variable {Q : Type*}

section Foundations

/-- The coefficient of `X^i` in the polynomial. Returns `0` if `i` is out of bounds. -/
@[reducible]
def coeff [Zero R] (p : CPolynomial.Raw R) (i : ℕ) : R := p.getD i 0

/-- The constant polynomial `C r`. -/
def C (r : R) : CPolynomial.Raw R := #[r]

/-- The variable `X`. -/
def X [Zero R] [One R] : CPolynomial.Raw R := #[0, 1]

/-- Construct a monomial `c * X^n` as a `CPolynomial.Raw R`.

  The result is an array with `n` zeros followed by `c`.
  For example, `monomial 2 3` = `#[0, 0, 3]` represents `3 * X^2`.

  Note: If `c = 0`, this returns `#[]` (the zero polynomial).
-/
def monomial [Zero R] [DecidableEq R] (n : ℕ) (c : R) : CPolynomial.Raw R :=
  if c = 0 then #[] else .mk (Array.replicate n 0 ++ #[c])

/-- Return the index of the last non-zero coefficient of a `CPolynomial.Raw` -/
def lastNonzero [Zero R] [BEq R] (p : CPolynomial.Raw R) : Option (Fin p.size) :=
  p.findIdxRev? (· != 0)

/-- Remove trailing zeroes from a `CPolynomial.Raw`.
Requires `BEq` to check if the coefficients are zero. -/
def trim [Zero R] [BEq R] (p : CPolynomial.Raw R) : CPolynomial.Raw R :=
  match p.lastNonzero with
  | none => #[]
  | some i => p.extract 0 (i.val + 1)

/-- Return the degree of a `CPolynomial.Raw`. -/
def degree [Zero R] [BEq R] (p : CPolynomial.Raw R) : WithBot ℕ :=
  match p.lastNonzero with
  | none => ⊥
  | some i => i.val

/-- Natural number degree of a `CPolynomial.Raw`.

  Returns the degree as a natural number. For the zero polynomial, returns `0`.
  This matches Mathlib's `Polynomial.natDegree` API.
-/
def natDegree [Zero R] [BEq R] (p : CPolynomial.Raw R) : ℕ :=
  match p.lastNonzero with
  | none => 0
  | some i => i.val

/-- Return the leading coefficient of a `CPolynomial.Raw` as the last coefficient
of the trimmed array, or `0` if the trimmed array is empty. -/
def leadingCoeff [Zero R] [BEq R] (p : CPolynomial.Raw R) : R := p.trim.getLastD 0

/-- Semantic canonicality for raw coefficient arrays: a polynomial is canonical iff its
last stored coefficient, when present, is nonzero. This invariant is independent of any
particular `BEq` instance. -/
def IsCanonical [Zero R] (p : CPolynomial.Raw R) : Prop :=
  ∀ hp : p.size > 0, p.getLast hp ≠ 0

/-- A polynomial is canonical if it has no trailing zeros, i.e. `p.trim = p`. -/
def canonical [Zero R] [BEq R] (p : CPolynomial.Raw R) : Prop := p.trim = p

/- Lemmas about trimming and canonical forms.
  Central results: `trim_twice`, `canonical_iff`, `eq_of_equiv`, `canonical_ext`. -/
namespace Trim

/-- If all coefficients are zero, `lastNonzero` is `none`. -/
theorem lastNonzero_none [Zero R] [BEq R] [LawfulBEq R] {p : CPolynomial.Raw R} :
    (∀ i, (hi : i < p.size) → p[i] = 0) → p.lastNonzero = none := by
  intro h
  apply Array.findIdxRev?_eq_none
  intros
  rw [bne_iff_ne, ne_eq, not_not]
  apply_assumption

/-- If there is a non-zero coefficient, `lastNonzero` is `some`. -/
theorem lastNonzero_some [Zero R] [BEq R] [LawfulBEq R]
    {p : CPolynomial.Raw R} {i} (hi : i < p.size)
    (h : p[i] ≠ 0) : ∃ k, p.lastNonzero = some k :=
  Array.findIdxRev?_eq_some ⟨i, hi, bne_iff_ne.mpr h⟩

/-- `lastNonzero` returns the largest index with a non-zero coefficient. -/
theorem lastNonzero_spec [Zero R] [BEq R] [LawfulBEq R] {p : CPolynomial.Raw R} {k} :
    p.lastNonzero = some k
  → p[k] ≠ 0 ∧ (∀ j, (hj : j < p.size) → j > k → p[j] = 0) := by
  intro (h : p.lastNonzero = some k)
  constructor
  · by_contra
    have h : p[k] != 0 := Array.findIdxRev?_def h
    rwa [‹p[k] = 0›, bne_self_eq_false, Bool.false_eq_true] at h
  · intro j hj j_gt_k
    have h : ¬(p[j] != 0) := Array.findIdxRev?_maximal h ⟨ j, hj ⟩ j_gt_k
    rwa [bne_iff_ne, ne_eq, not_not] at h

/-- The property that an index is the last non-zero coefficient. -/
def lastNonzeroProp [Zero R] {p : CPolynomial.Raw R} (k : Fin p.size) : Prop :=
  p[k] ≠ 0 ∧ (∀ j, (hj : j < p.size) → j > k → p[j] = 0)

/-- The last non-zero index is unique. -/
lemma lastNonzero_unique [Zero Q] {p : CPolynomial.Raw Q} {k k' : Fin p.size} :
    lastNonzeroProp k → lastNonzeroProp k' → k = k' := by
  suffices weaker : ∀ k k', lastNonzeroProp k → lastNonzeroProp k' → k ≤ k' by
    intro h h'
    exact Fin.le_antisymm (weaker k k' h h') (weaker k' k h' h)
  intro k k' ⟨ h_nonzero, h ⟩ ⟨ h_nonzero', h' ⟩
  by_contra k_not_le
  have : p[k] = 0 := h' k k.is_lt (Nat.lt_of_not_ge k_not_le)
  contradiction

/-- Characterization of `lastNonzero` via `lastNonzeroProp`. -/
theorem lastNonzero_some_iff [Zero R] [BEq R] [LawfulBEq R] {p : CPolynomial.Raw R} {k} :
    p.lastNonzero = some k ↔ (p[k] ≠ 0 ∧ (∀ j, (hj : j < p.size) → j > k → p[j] = 0)) := by
  constructor
  · apply lastNonzero_spec
  intro h_prop
  have ⟨ k', h_some'⟩ := lastNonzero_some k.is_lt h_prop.left
  have k_is_k' := lastNonzero_unique (lastNonzero_spec h_some') h_prop
  rwa [← k_is_k']

/-- eliminator for `p.lastNonzero`, e.g. use with the induction tactic as follows:
  ```
  induction p using lastNonzero_induct with
  | case1 p h_none h_all_zero => ...
  | case2 p k h_some h_nonzero h_max => ...
  ```
-/
theorem lastNonzero_induct [Zero R] [BEq R] [LawfulBEq R] {motive : CPolynomial.Raw R → Prop}
    (case1 : ∀ p, p.lastNonzero = none → (∀ i, (hi : i < p.size) → p[i] = 0) → motive p)
  (case2 : ∀ p : CPolynomial.Raw R, ∀ k : Fin p.size, p.lastNonzero = some k → p[k] ≠ 0 →
    (∀ j : ℕ, (hj : j < p.size) → j > k → p[j] = 0) → motive p)
  (p : CPolynomial.Raw R) : motive p := by
  by_cases h : ∀ i, (hi : i < p.size) → p[i] = 0
  · exact case1 p (lastNonzero_none h) h
  · push Not at h; rcases h with ⟨ i, hi, h ⟩
    obtain ⟨ k, h_some ⟩ := lastNonzero_some hi h
    have ⟨ h_nonzero, h_max ⟩ := lastNonzero_spec h_some
    exact case2 p k h_some h_nonzero h_max

/-- eliminator for `p.trim`; use with the induction tactic as follows:
  ```
  induction p using induct with
  | case1 p h_empty h_all_zero => ...
  | case2 p k h_extract h_nonzero h_max => ...
  ```
-/
theorem induct [Zero R] [BEq R] [LawfulBEq R] {motive : CPolynomial.Raw R → Prop}
    (case1 : ∀ p, p.trim = #[] → (∀ i, (hi : i < p.size) → p[i] = 0) → motive p)
  (case2 : ∀ p : CPolynomial.Raw R, ∀ k : Fin p.size, p.trim = p.extract 0 (k + 1)
    → p[k] ≠ 0 → (∀ j : ℕ, (hj : j < p.size) → j > k → p[j] = 0) → motive p)
  (p : CPolynomial.Raw R) : motive p := by induction p using lastNonzero_induct with
  | case1 p h_none h_all_zero =>
    have h_empty : p.trim = #[] := by unfold trim; rw [h_none]
    exact case1 p h_empty h_all_zero
  | case2 p k h_some h_nonzero h_max =>
    have h_extract : p.trim = p.extract 0 (k + 1) := by unfold trim; rw [h_some]
    exact case2 p k h_extract h_nonzero h_max

/-- eliminator for `p.trim`; e.g. use for case distinction as follows:
  ```
  rcases (Trim.elim p) with ⟨ h_empty, h_all_zero ⟩ | ⟨ k, h_extract, h_nonzero, h_max ⟩
  ```
-/
theorem elim [Zero R] [BEq R] [LawfulBEq R] (p : CPolynomial.Raw R) :
    (p.trim = #[] ∧  (∀ i, (hi : i < p.size) → p[i] = 0))
    ∨ (∃ k : Fin p.size,
        p.trim = p.extract 0 (k + 1)
      ∧ p[k] ≠ 0
      ∧ (∀ j : ℕ, (hj : j < p.size) → j > k → p[j] = 0)) := by induction p using induct with
  | case1 p h_empty h_all_zero => left; exact ⟨h_empty, h_all_zero⟩
  | case2 p k h_extract h_nonzero h_max => right; exact ⟨k, h_extract, h_nonzero, h_max⟩

theorem size_le_size [Zero R] [BEq R] (p : CPolynomial.Raw R) : p.trim.size ≤ p.size := by
  unfold trim
  match h : p.lastNonzero with
  | none => simp
  | some i => simp [Array.size_extract]

attribute [simp] Array.getElem?_eq_none

theorem coeff_eq_getElem_of_lt [Zero R] [BEq R] [LawfulBEq R]
    {p : CPolynomial.Raw R} {i} (hi : i < p.size) :
    p.trim.coeff i = p[i] := by
  induction p using induct with
  | case1 p h_empty h_all_zero =>
    specialize h_all_zero i hi
    simp [h_empty, h_all_zero]
  | case2 p k h_extract h_nonzero h_max =>
    simp [h_extract]
    have h_size : k + 1 = (p.extract 0 (k + 1)).size := by
      simp [Array.size_extract]
    rcases (Nat.lt_or_ge k i) with hik | hik
    · have hik' : i ≥ (p.extract 0 (k + 1)).size := by linarith
      rw [Array.getElem?_eq_none hik', Option.getD_none]
      exact h_max i hi hik |> Eq.symm
    · have hik' : i < (p.extract 0 (k + 1)).size := by linarith
      rw [Array.getElem?_eq_getElem hik', Option.getD_some, Array.getElem_extract]
      simp only [zero_add]

theorem coeff_eq_coeff [Zero R] [BEq R] [LawfulBEq R]
    (p : CPolynomial.Raw R) (i : ℕ) :
    p.trim.coeff i = p.coeff i := by
  rcases (Nat.lt_or_ge i p.size) with hi | hi
  · rw [coeff_eq_getElem_of_lt hi]
    simp [hi]
  · have hi' : i ≥ p.trim.size := by linarith [size_le_size p]
    simp [hi, hi']

lemma coeff_eq_getElem [Zero Q] {p : CPolynomial.Raw Q} {i} (hp : i < p.size) :
    p.coeff i = p[i] := by
  simp [hp]

/-- Equivalence relation: two polynomials are equivalent if all coefficients agree. -/
def equiv [Zero R] (p q : CPolynomial.Raw R) : Prop :=
  ∀ i, p.coeff i = q.coeff i

lemma coeff_eq_zero [Zero Q] {p : CPolynomial.Raw Q} :
    (∀ i, (hi : i < p.size) → p[i] = 0) ↔ ∀ i, p.coeff i = 0 := by
  constructor <;> intro h i
  · cases Nat.lt_or_ge i p.size <;> simp [*]
  · intro hi; specialize h i; simp [hi] at h; assumption

lemma eq_degree_of_equiv [Zero R] [BEq R] [LawfulBEq R] {p q : CPolynomial.Raw R} :
    equiv p q → p.degree = q.degree := by
  unfold equiv degree
  intro h_equiv
  induction p using lastNonzero_induct with
  | case1 p h_none_p h_all_zero =>
    have h_zero_p : ∀ i, p.coeff i = 0 := coeff_eq_zero.mp h_all_zero
    have h_zero_q : ∀ i, q.coeff i = 0 := by intro i; rw [← h_equiv, h_zero_p]
    have h_none_q : q.lastNonzero = none := lastNonzero_none (coeff_eq_zero.mpr h_zero_q)
    rw [h_none_p, h_none_q]
  | case2 p k h_some_p h_nonzero_p h_max_p =>
    have h_equiv_k := h_equiv k
    have k_lt_q : k < q.size := by
      by_contra h_not_lt
      have h_ge := Nat.le_of_not_lt h_not_lt
      simp [h_ge] at h_equiv_k
      contradiction
    simp [k_lt_q] at h_equiv_k
    have h_nonzero_q : q[k.val] ≠ 0 := by rwa [← h_equiv_k]
    have h_max_q : ∀ j, (hj : j < q.size) → j > k → q[j] = 0 := by
      intro j hj j_gt_k
      have h_eq := h_equiv j
      simp [hj] at h_eq
      rw [← h_eq]
      rcases Nat.lt_or_ge j p.size with hj | hj
      · simp [hj, h_max_p j hj j_gt_k]
      · simp [hj]
    have h_some_q : q.lastNonzero = some ⟨ k, k_lt_q ⟩ :=
      lastNonzero_some_iff.mpr ⟨ h_nonzero_q, h_max_q ⟩
    rw [h_some_p, h_some_q]

theorem eq_of_equiv [Zero R] [BEq R] [LawfulBEq R] {p q : CPolynomial.Raw R} :
    equiv p q → p.trim = q.trim := by
  unfold equiv
  intro h
  ext
  · have h_deg := eq_degree_of_equiv h
    unfold trim
    cases hp : p.lastNonzero with
    | none =>
      cases hq : q.lastNonzero with
      | none => rfl
      | some j => unfold degree at h_deg; simp [hp, hq] at h_deg
    | some i =>
      cases hq : q.lastNonzero with
      | none => unfold degree at h_deg; simp [hp, hq] at h_deg
      | some j =>
        unfold degree at h_deg
        simp only [hp, hq] at h_deg
        simp [Array.size_extract, Nat.succ_le_of_lt i.is_lt, Nat.succ_le_of_lt j.is_lt]
        exact_mod_cast h_deg
  · rw [← coeff_eq_getElem, ← coeff_eq_getElem]
    rw [coeff_eq_coeff, coeff_eq_coeff, h _]

theorem trim_equiv [Zero R] [BEq R] [LawfulBEq R] (p : CPolynomial.Raw R) :
    equiv p.trim p := by
  apply coeff_eq_coeff

theorem trim_twice [Zero R] [BEq R] [LawfulBEq R] (p : CPolynomial.Raw R) :
    p.trim.trim = p.trim := by
  apply eq_of_equiv
  apply trim_equiv

theorem canonical_empty [Zero R] [BEq R] : (mk (R := R) #[]).trim = #[] := by
  have : (mk (R:=R) #[]).lastNonzero = none := by
    simp [lastNonzero]
    apply Array.findIdxRev?_empty_none
    rfl
  rw [trim, this]

theorem canonical_of_size_zero [Zero R] [BEq R] {p : CPolynomial.Raw R} :
    p.size = 0 → p.trim = p := by
  intro h
  suffices h_empty : p = #[] by rw [h_empty]; exact canonical_empty
  exact Array.eq_empty_of_size_eq_zero h

theorem canonical_nonempty_iff [Zero R] [BEq R] [LawfulBEq R]
    {p : CPolynomial.Raw R} (hp : p.size > 0) :
    p.trim = p ↔ p.lastNonzero = some ⟨ p.size - 1, Nat.pred_lt_self hp ⟩ := by
  unfold trim
  induction p using lastNonzero_induct with
  | case1 p h_none h_all_zero =>
    simp [h_none]
    by_contra h_empty
    subst h_empty
    contradiction
  | case2 p k h_some h_nonzero h_max =>
    simp [h_some]
    constructor
    · intro h
      ext
      have : p ≠ #[] := Array.ne_empty_of_size_pos hp
      simp [this] at h
      have : k + 1 ≤ p.size := Nat.succ_le_of_lt k.is_lt
      have : p.size = k + 1 := Nat.le_antisymm h this
      simp [this]
    · intro h
      have : k + 1 = p.size := by rw [h]; exact Nat.succ_pred_eq_of_pos hp
      rw [this]
      right
      exact le_refl _

theorem lastNonzero_last_iff [Zero R] [BEq R] [LawfulBEq R]
    {p : CPolynomial.Raw R} (hp : p.size > 0) :
    p.lastNonzero = some ⟨ p.size - 1, Nat.pred_lt_self hp ⟩ ↔ p.getLast hp ≠ 0 := by
  induction p using lastNonzero_induct with
  | case1 => simp [Array.getLast, *]
  | case2 p k h_some h_nonzero h_max =>
    simp only [h_some, Option.some_inj, Array.getLast]
    constructor
    · intro h
      have : k = p.size - 1 := by rw [h]
      conv => lhs; congr; case i => rw [← this]
      assumption
    · intro h
      rcases Nat.lt_trichotomy k (p.size - 1) with h_lt | h_eq | h_gt
      · specialize h_max (p.size - 1) (Nat.pred_lt_self hp) h_lt
        contradiction
      · ext; assumption
      · have : k < p.size := k.is_lt
        have : k ≥ p.size := Nat.le_of_pred_lt h_gt
        linarith

theorem canonical_iff [Zero R] [BEq R] [LawfulBEq R] {p : CPolynomial.Raw R} :
    p.trim = p ↔ IsCanonical p := by
  constructor
  · intro h hp
    rwa [← lastNonzero_last_iff hp, ← canonical_nonempty_iff hp]
  · rintro h
    rcases Nat.eq_zero_or_pos p.size with h_zero | hp
    · exact canonical_of_size_zero h_zero
    · rw [canonical_nonempty_iff hp, lastNonzero_last_iff hp]
      exact h hp

theorem isCanonical_empty [Zero R] : IsCanonical (mk (R := R) #[]) := by
  intro hp
  simp at hp

/-- Non-dependent canonicality criterion using `getLastD`. -/
theorem isCanonical_iff_size_eq_zero_or_getLastD_ne_zero [Zero R]
    {p : CPolynomial.Raw R} :
    IsCanonical p ↔ p.size = 0 ∨ p.getLastD 0 ≠ 0 := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos p.size with h0 | hp
    · exact Or.inl h0
    · exact Or.inr (by simpa [Array.getLastD, Array.getLast, hp] using h hp)
  · intro h hp
    rcases h with h0 | hlast
    · exact (Nat.ne_of_gt hp h0).elim
    · simpa [Array.getLastD, Array.getLast, hp] using hlast

theorem trim_eq_of_isCanonical [Zero R] [BEq R] [LawfulBEq R]
    {p : CPolynomial.Raw R} (hp : IsCanonical p) :
    p.trim = p :=
  canonical_iff.mpr hp

theorem isCanonical_of_trim_eq [Zero R] [BEq R] [LawfulBEq R]
    {p : CPolynomial.Raw R} (hp : p.trim = p) :
    IsCanonical p :=
  canonical_iff.mp hp

theorem isCanonical_trim [Zero R] [BEq R] [LawfulBEq R]
    (p : CPolynomial.Raw R) : IsCanonical p.trim :=
  isCanonical_of_trim_eq (trim_twice p)

@[grind =]
lemma push_trim [Zero R] [BEq R] [LawfulBEq R] (arr : Array R) (c : R) :
    ¬c = 0 → trim (arr.push c) = arr.push c := by
  rw [Trim.canonical_iff]
  intros h_c hp
  simp [Array.getLast]
  exact h_c

theorem non_zero_map [Zero R] [BEq R] [LawfulBEq R]
    (f : R → R) (hf : ∀ r, f r = 0 → r = 0) (p : CPolynomial.Raw R) :
    let fp := mk (p.map f);
  p.trim = p → fp.trim = fp := by
  intro fp p_canon
  by_cases hp : p.size > 0
  · apply canonical_iff.mpr
    intro hfp
    have h_nonzero := canonical_iff.mp p_canon hp
    have : fp.getLast hfp = f (p.getLast hp) := by simp [Array.getLast, fp]
    rw [this]
    by_contra h_zero
    specialize hf (p.getLast hp) h_zero
    contradiction
  have : p.size = 0 := by linarith
  have : fp.size = 0 := by simp [this, fp]
  apply canonical_of_size_zero this

/-- Canonical polynomials enjoy a stronger extensionality theorem:
  they just need to agree at all coefficients (without assuming equal sizes)
-/
theorem canonical_ext [Zero R] [BEq R] [LawfulBEq R]
    {p q : CPolynomial.Raw R} (hp : p.trim = p) (hq : q.trim = q) :
    equiv p q → p = q := by
  intro h_equiv
  rw [← hp, ← hq]
  exact eq_of_equiv h_equiv

theorem isCanonical_ext [Zero R] [BEq R] [LawfulBEq R] {p q : CPolynomial.Raw R}
    (hp : IsCanonical p) (hq : IsCanonical q) :
    equiv p q → p = q := by
  exact canonical_ext (trim_eq_of_isCanonical hp) (trim_eq_of_isCanonical hq)

end Trim

end Foundations

end CPolynomial.Raw

end CompPoly
end
end

-- Module 95/1686: CompPoly.Univariate.Raw.Ops
/-
Copyright (c) 2025 CompPoly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Gregor Mitscha-Baude, Derek Sorensen, Desmond Coles,
  Natalie Klaus, Dimitris Mitsios
-/
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Raw Univariate Polynomial Operations

Operations and evaluation lemmas for raw computable univariate polynomials.
-/

public section

namespace CompPoly

namespace CPolynomial.Raw

variable {R : Type*}
variable {Q : Type*}

section Operations

section Semiring

variable {S : Type*}

/-- Evaluates a `CPolynomial.Raw` at `x : S` using a ring homomorphism `f : R →+* S`.

  Computes `f(a₀) + f(a₁) * x + f(a₂) * x² + ...` where `aᵢ` are the coefficients.  -/
def eval₂ [Semiring R] [Semiring S] (f : R →+* S) (x : S) (p : CPolynomial.Raw R) : S :=
  p.zipIdx.foldl (fun acc ⟨a, i⟩ => acc + f a * x ^ i) 0

/-- Evaluates a `CPolynomial.Raw` at `x : S` using Horner's method.

  Computes `f(aₙ) + x * (f(aₙ₋₁) + x * (... + x * f(a₀)))` via a right fold. -/
@[inline, specialize]
def eval₂Horner [Semiring R] [Semiring S] (f : R →+* S) (x : S) (p : CPolynomial.Raw R) : S :=
  p.foldr (fun a acc => acc * x + f a) 0

/-- Evaluates a `CPolynomial.Raw` at a given value -/
@[inline, specialize]
def eval [Semiring R] (x : R) (p : CPolynomial.Raw R) : R :=
  p.eval₂ (RingHom.id R) x

/-- Raw addition: pointwise sum of coefficient arrays (padded to equal length).

  The result may have trailing zeros and should be trimmed for canonical form. -/
@[inline, specialize]
def addRaw [Zero R] [Add R] (p q : CPolynomial.Raw R) : CPolynomial.Raw R :=
  let ⟨p', q'⟩ := Array.matchSize p q 0
  .mk (Array.zipWith (· + ·) p' q' )

/-- Addition of two `CPolynomial.Raw`s, with result trimmed. -/
@[inline, specialize]
def add [Zero R] [Add R] [BEq R] (p q : CPolynomial.Raw R) : CPolynomial.Raw R :=
  addRaw p q |> trim

section SMulDefs

/-- Scalar multiplication: multiplies each coefficient by `r`. -/
@[inline, specialize]
def smul [Mul R] (r : R) (p : CPolynomial.Raw R) : CPolynomial.Raw R :=
  .mk (Array.map (fun a => r * a) p)

/-- Right scalar multiplication: multiplies each coefficient by `r` on the right.

  Corresponds to `p.toPoly * Polynomial.C r`, in contrast to `smul` which corresponds
  to `Polynomial.C r * p.toPoly`. The distinction matters in non-commutative semirings. -/
@[inline, specialize]
def smulRight [Mul R] (r : R) (p : CPolynomial.Raw R) : CPolynomial.Raw R :=
  .mk (Array.map (fun a => a * r) p)

/-- Raw scalar multiplication by a natural number (may have trailing zeros). -/
@[inline, specialize]
def nsmulRaw [Semiring R] (n : ℕ) (p : CPolynomial.Raw R) : CPolynomial.Raw R :=
  .mk (Array.map (fun a => n * a) p)

/-- Scalar multiplication of `CPolynomial.Raw` by a natural number, with result trimmed. -/
@[inline, specialize]
def nsmul [Semiring R] [BEq R] (n : ℕ) (p : CPolynomial.Raw R) : CPolynomial.Raw R :=
  nsmulRaw n p |> trim

end SMulDefs

section MulPowXDefs

/-- Multiplication by `X^i`: shifts coefficients right by `i` positions (prepends `i` zeros). -/
@[inline, specialize]
def mulPowX [Zero R] (i : Nat) (p : CPolynomial.Raw R) : CPolynomial.Raw R :=
  .mk (Array.replicate i 0 ++ p)

/-- Multiplication of a `CPolynomial.Raw` by `X`, reduces to `mulPowX 1`. -/
@[inline, specialize]
def mulX [Zero R] (p : CPolynomial.Raw R) : CPolynomial.Raw R := p.mulPowX 1

end MulPowXDefs

/-- Multiplication accumulator using the naive `O(n²)` algorithm: `Σᵢ (aᵢ * q) * X^i`.

  The partial sums are combined with the untrimmed `addRaw`, so the result may carry
  trailing zeros and should be trimmed for canonical form. Deferring the trim to the
  end (see `mul`) avoids an `O(size)` scan after every partial sum. -/
@[inline, specialize]
def mulRaw [Semiring R] (p q : CPolynomial.Raw R) : CPolynomial.Raw R :=
  p.zipIdx.foldl (fun acc ⟨a, i⟩ => acc.addRaw <| (smul a q).mulPowX i) (mk #[])

/-- Multiplication using the naive `O(n²)` algorithm: `Σᵢ (aᵢ * q) * X^i`.

  Trims only once, at the end of the convolution fold, rather than after every
  partial sum (`mulRaw` does the untrimmed accumulation). -/
@[inline, specialize]
def mul [Semiring R] [BEq R] (p q : CPolynomial.Raw R) : CPolynomial.Raw R :=
  (mulRaw p q).trim

/-- Exponentiation of a `CPolynomial.Raw` by a natural number `n` via repeated multiplication.
This is the specification; `powBySq` is the efficient O(log n) implementation. -/
@[inline, specialize]
def pow [Semiring R] [BEq R] (p : CPolynomial.Raw R) (n : Nat) : CPolynomial.Raw R :=
  (mul p)^[n] (C 1)

/-- Repeated-squaring core that accumulates with the untrimmed `mulRaw`, deferring
the canonicalization trim to the outer `powBySq` wrapper. The output may carry
trailing zeros and is not in canonical form.

For $ n > 0 $, computes $ p ^ n $ by recursing on $ n / 2 $:
* If $ n $ is even: $ (p ^ {n/2})^2 $
* If $ n $ is odd:  $ p \cdot (p ^ {n/2})^2 $
-/
@[inline, specialize]
def powBySqUntrimmed [Semiring R] (p : CPolynomial.Raw R) : Nat → CPolynomial.Raw R
  | 0 => C 1
  | n + 1 =>
    let half := powBySqUntrimmed p ((n + 1) / 2)
    let sq := mulRaw half half
    if (n + 1) % 2 = 0 then sq else mulRaw p sq
  decreasing_by omega

/-- Exponentiation via repeated squaring: $ O(\log n) $ multiplications
instead of $ O(n) $. Delegates to `powBySqUntrimmed` and trims only once
at the end, rather than after every squaring step.
-/
@[inline, specialize]
def powBySq [Semiring R] [BEq R] (p : CPolynomial.Raw R) (n : Nat) : CPolynomial.Raw R :=
  (powBySqUntrimmed p n).trim

instance : Zero (CPolynomial.Raw R) := ⟨#[]⟩
instance [One R] : One (CPolynomial.Raw R) := ⟨C 1⟩
instance [Zero R] [Add R] [BEq R] : Add (CPolynomial.Raw R) := ⟨add⟩
instance [Mul R] : SMul R (CPolynomial.Raw R) := ⟨smul⟩

instance [Semiring R] [BEq R] : Mul (CPolynomial.Raw R) := ⟨mul⟩
instance [Semiring R] [BEq R] : Pow (CPolynomial.Raw R) Nat := ⟨pow⟩

/-- Keep only the stored coefficients with index `< k`. -/
@[inline, specialize]
def truncate [Zero R] (k : Nat) (p : CPolynomial.Raw R) : CPolynomial.Raw R :=
  p.extract 0 k

/-- Reverse the first `n` coefficients, padding missing coefficients with zero. -/
@[inline, specialize]
def reverse [Zero R] (n : Nat) (p : CPolynomial.Raw R) : CPolynomial.Raw R :=
  Array.ofFn fun i : Fin n ↦ p.coeff (n - 1 - i.val)

/-- Low product computed by the coefficient convolution formula. -/
@[inline, specialize]
def mulLowConvolution [Semiring R] (k : Nat) (p q : CPolynomial.Raw R) : CPolynomial.Raw R :=
  Array.ofFn fun i : Fin k ↦
    (Finset.range (i.val + 1)).sum fun j ↦ p.coeff j * q.coeff (i.val - j)

/-- Backend for computing the low `k` coefficients of a raw product. -/
structure MulLowContext (R : Type*) [Semiring R] [BEq R] [LawfulBEq R] where
  /-- Return the low `k` coefficients of `p * q`. -/
  mulLow : Nat → CPolynomial.Raw R → CPolynomial.Raw R → CPolynomial.Raw R
  /-- The backend does not return coefficients at degree `>= k`. -/
  size_le : ∀ k p q, (mulLow k p q).size ≤ k
  /-- Low coefficients agree with ordinary raw multiplication. -/
  coeff_of_lt : ∀ k p q i, i < k → (mulLow k p q).coeff i = (p * q).coeff i

/-- Upper bound on degree: `size - 1` if non-empty, `⊥` if empty. -/
def degreeBound (p : CPolynomial.Raw R) : WithBot Nat :=
  match p.size with
  | 0 => ⊥
  | .succ n => n

/-- Check if a `CPolynomial.Raw` is monic, i.e. its leading coefficient is 1. -/
def monic [Zero R] [One R] [BEq R] (p : CPolynomial.Raw R) : Bool := p.leadingCoeff == 1

/-- Pseudo-division by `X`: removes the constant term and shifts remaining coefficients left. -/
def divX (p : CPolynomial.Raw R) : CPolynomial.Raw R := p.extract 1 p.size

end Semiring

section Ring

/-- Negation of a `CPolynomial.Raw`. -/
@[inline, specialize]
def neg [Neg R] (p : CPolynomial.Raw R) : CPolynomial.Raw R := p.map (fun a => -a)

/-- Subtraction of two `CPolynomial.Raw`s. -/
@[inline, specialize]
def sub [Zero R] [Add R] [Neg R] [BEq R]
    (p q : CPolynomial.Raw R) : CPolynomial.Raw R :=
  p.add q.neg

instance [Neg R] : Neg (CPolynomial.Raw R) := ⟨neg⟩
instance [Zero R] [Add R] [Neg R] [BEq R] : Sub (CPolynomial.Raw R) := ⟨sub⟩

end Ring

end Operations

end CPolynomial.Raw

end CompPoly
end
end

-- Module 96/1686: CompPoly.Univariate.Raw.Division
/-
Copyright (c) 2025 CompPoly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Gregor Mitscha-Baude, Derek Sorensen, Desmond Coles, Valerii Huhnin
-/
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Raw Univariate Polynomial Division

Division algorithms for raw computable univariate polynomials.
-/

public section

namespace CompPoly

namespace CPolynomial.Raw

variable {R : Type*}

section Division

variable [BEq R]

/-- Division with remainder by a monic polynomial using polynomial long division. -/
@[expose]
def divModByMonicAux [CommRing R] (p : CPolynomial.Raw R) (q : CPolynomial.Raw R) :
    CPolynomial.Raw R × CPolynomial.Raw R :=
  go p.size p q
where
  go : Nat → CPolynomial.Raw R → CPolynomial.Raw R → CPolynomial.Raw R × CPolynomial.Raw R
  | 0, p, _ => ⟨0, p⟩
  | n+1, p, q =>
      if p.size < q.size then
        ⟨0, p⟩
      else
        let k := p.size - q.size
        let q' := C p.leadingCoeff * (q * X.pow k)
        let p' := (p - q').trim
        let (e, f) := go n p' q
        ⟨e + C p.leadingCoeff * X^k, f⟩

/-- Division of `p : CPolynomial.Raw R` by a monic `q : CPolynomial.Raw R`. -/
def divByMonic [CommRing R] (p : CPolynomial.Raw R) (q : CPolynomial.Raw R) :
    CPolynomial.Raw R :=
  (divModByMonicAux p q).1

/-- Modulus of `p : CPolynomial.Raw R` by a monic `q : CPolynomial.Raw R`. -/
def modByMonic [CommRing R] (p : CPolynomial.Raw R) (q : CPolynomial.Raw R) :
    CPolynomial.Raw R :=
  (divModByMonicAux p q).2

/-- Subtract `scale * q * X^shift` from `p` without using general polynomial multiplication. -/
@[inline, specialize]
def subScaledShift [Field R] (p q : CPolynomial.Raw R) (scale : R) (shift : Nat) :
    CPolynomial.Raw R :=
  let coeffs := Array.ofFn (n := p.size) fun j : Fin p.size ↦
    let i := j.val - shift
    let subtractCoeff := if shift ≤ j.val ∧ i < q.size then scale * q.coeff i else 0
    p.coeff j.val - subtractCoeff
  (CPolynomial.Raw.mk coeffs).trim

/-- Remainder-only long division by a monic polynomial.

Unlike `modByMonic`, this does not compute the quotient and avoids the general
polynomial multiplications used by each cancellation step. It is intended as an
executable implementation for the canonical `modByMonic` specification.
-/
@[expose, inline, specialize]
def modByMonicRemainderOnly [Field R] (p : CPolynomial.Raw R) (q : CPolynomial.Raw R) :
    CPolynomial.Raw R :=
  go p.size p q
where
  go : Nat → CPolynomial.Raw R → CPolynomial.Raw R → CPolynomial.Raw R
  | 0, p, _ => p
  | n + 1, p, q =>
      if p.size < q.size then
        p
      else
        let k := p.size - q.size
        let p' := subScaledShift p q p.leadingCoeff k
        go n p' q

/-- Inverse modulo `X^k`, using Newton iteration and the supplied low-product backend. -/
@[expose, inline, specialize]
def inverseModX [Field R] [LawfulBEq R] (M : MulLowContext R) (k : Nat)
    (p : CPolynomial.Raw R) : CPolynomial.Raw R :=
  if k = 0 then
    #[]
  else
    go (k + 1) 1 (C (p.coeff 0)⁻¹)
where
  go : Nat → Nat → CPolynomial.Raw R → CPolynomial.Raw R
  | 0, _, g => truncate k g
  | fuel + 1, n, g =>
      if k ≤ n then
        truncate k g
      else
        let next := Nat.min k (2 * n)
        let fg := M.mulLow next p g
        let correction := C (2 : R) - fg
        let g' := M.mulLow next g correction
        go fuel next g'

/-- Division of two `CPolynomial.Raw`s. -/
def div [Field R] (p q : CPolynomial.Raw R) : CPolynomial.Raw R :=
  (C (q.leadingCoeff)⁻¹ • p).divByMonic (C (q.leadingCoeff)⁻¹ * q)

/-- Modulus of two `CPolynomial.Raw`s. -/
def mod [Field R] (p q : CPolynomial.Raw R) : CPolynomial.Raw R :=
  (C (q.leadingCoeff)⁻¹ • p).modByMonic (C (q.leadingCoeff)⁻¹ * q)

end Division

end CPolynomial.Raw

end CompPoly
end
end

-- Module 97/1686: CompPoly.Univariate.Raw.Proofs
/-
Copyright (c) 2025 CompPoly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Gregor Mitscha-Baude, Derek Sorensen, Desmond Coles,
  Natalie Klaus, Dimitris Mitsios, Valerii Huhnin
-/
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Raw Univariate Polynomial Proofs

Proofs about operations on raw computable univariate polynomials.
-/

public section

namespace CompPoly

namespace CPolynomial.Raw

variable {R : Type*}
variable {Q : Type*}

section Operations

section Semiring

variable [Semiring R] [BEq R]
variable [Semiring Q]

variable {S : Type*}
variable (p q r : CPolynomial.Raw R)

lemma pow_zero (p : CPolynomial.Raw R) :
    p ^ 0 = C 1 := by
      exact rfl

lemma pow_succ (p : CPolynomial.Raw R) (n : ℕ) :
    p ^ (n + 1) = p * (p ^ n) := by
  change (mul p)^[n + 1] (C 1) = mul p ((mul p)^[n] (C 1))
  rw [Function.iterate_succ_apply']

section AddDefs

lemma matchSize_size_eq {p q : CPolynomial.Raw Q} :
    let (p', q') := Array.matchSize p q 0
    p'.size = q'.size := by
  change (Array.rightpad _ _ _).size = (Array.rightpad _ _ _).size
  rw [Array.size_rightpad, Array.size_rightpad]
  omega

lemma matchSize_size {p q : CPolynomial.Raw Q} :
    let (p', _) := Array.matchSize p q 0
    p'.size = max p.size q.size := by
  change (Array.rightpad _ _ _).size = max (Array.size _) (Array.size _)
  rw [Array.size_rightpad]
  omega

lemma zipWith_size {R} {f : R → R → R} {a b : Array R} (h : a.size = b.size) :
    (Array.zipWith f a b).size = a.size := by
  simp; omega

omit [BEq R] in
lemma concat_coeff₁ (i : ℕ) : i < p.size →
    (p ++ q).coeff i = p.coeff i := by simp; grind

omit [BEq R] in
lemma concat_coeff₂ (i : ℕ) : i ≥ p.size →
    (p ++ q).coeff i = q.coeff (i - p.size) := by simp; grind

theorem add_size {p q : CPolynomial.Raw Q} : (addRaw p q).size = max p.size q.size := by
  change (Array.zipWith _ _ _ ).size = max p.size q.size
  rw [zipWith_size matchSize_size_eq, matchSize_size]

theorem add_coeff {p q : CPolynomial.Raw Q} {i : ℕ} (hi : i < (addRaw p q).size) :
    (addRaw p q)[i] = p.coeff i + q.coeff i := by
  simp [addRaw]
  by_cases hi' : i < p.size <;> by_cases hi'' : i < q.size <;>
    simp_all [Array.rightpad_getElem_eq_getD]

theorem add_coeff? (p q : CPolynomial.Raw Q) (i : ℕ) :
    (addRaw p q).coeff i = p.coeff i + q.coeff i := by
  rcases (Nat.lt_or_ge i (addRaw p q).size) with h_lt | h_ge
  · rw [← add_coeff h_lt]; simp [h_lt]
  have h_lt' : i ≥ max p.size q.size := by rwa [← add_size]
  have h_p : i ≥ p.size := by omega
  have h_q : i ≥ q.size := by omega
  simp [h_ge, h_p, h_q]

lemma add_coeff_trimmed [LawfulBEq R] (p q : CPolynomial.Raw R) (i : ℕ) :
    (p + q).coeff i = p.coeff i + q.coeff i := by
      have h_add : p + q = (p.addRaw q).trim := by rfl
      have h_trim_coeff : ∀ (p : CPolynomial.Raw R) (i : ℕ), p.coeff i = p.trim.coeff i := by
          exact fun p i => Eq.symm (Trim.coeff_eq_coeff p i)
      convert h_trim_coeff ( p.addRaw q ) i using 1
      · rw[h_add, ←h_trim_coeff]
      · rw [← h_trim_coeff, add_coeff? ]

omit [BEq R] in
lemma smul_equiv : ∀ (i : ℕ) (r : R),
    (smul r p).coeff i = r * (p.coeff i) := by
  intro i r
  unfold smul mk coeff
  rcases (Nat.lt_or_ge i p.size) with hi | hi <;> simp [hi]

lemma trim_add_trim [LawfulBEq R] (p q : CPolynomial.Raw R) : p.trim + q = p + q := by
  apply Trim.eq_of_equiv
  intro i
  rw [add_coeff?, add_coeff?, Trim.coeff_eq_coeff]

end AddDefs

section AddTheorems

omit [Semiring Q] in
@[simp] theorem zero_def : (0 : CPolynomial.Raw Q) = #[] := rfl

theorem add_comm : p + q = q + p := by
  apply congrArg trim
  ext
  · simp only [add_size]; omega
  · simp only [add_coeff]
    apply _root_.add_comm

theorem zero_canonical : (0 : CPolynomial.Raw R).trim = 0 := Trim.canonical_empty

@[simp]
theorem leadingCoeff_zero : leadingCoeff (0 : CPolynomial.Raw R) = (0 : R) := by
  rw [leadingCoeff, zero_canonical]; rfl

theorem monomial_canonical [LawfulBEq R] [DecidableEq R] (n : ℕ) (c : R) :
    (monomial n c).trim = monomial n c := by
  by_cases h : c = 0
  · simp [monomial, if_pos h, Trim.canonical_empty]
  · simp [monomial, if_neg h, mk]
    rw [Trim.push_trim _ _ h]

theorem X_canonical [Nontrivial R] [LawfulBEq R] : X.trim = (X : CPolynomial.Raw R) := by
  unfold X
  change trim (#[0].push 1) = #[0].push 1
  apply Trim.push_trim
  simp

omit [BEq R] in
lemma coeff_monomial [DecidableEq R] {n i : ℕ} {c : R} :
    ((monomial n) c).coeff i = if n = i then c else 0 := by
  by_cases hc : c = 0
  · simp [monomial, hc]
  · unfold monomial
    rw [if_neg hc]; clear hc
    have h_arr : (mk (Array.replicate n 0 ++ #[c])) =
                   mk (Array.replicate n 0) ++ mk #[c] := by rfl
    rw [h_arr]; clear h_arr
    by_cases hn : n = i
    · rw [if_pos hn, hn]; clear hn
      have : (mk (Array.replicate i 0) ++ mk #[c]).coeff i = (mk #[c]).coeff 0 := by
        rw [concat_coeff₂]
        simp only [Array.size_replicate, tsub_self, Array.getD_eq_getD_getElem?,
                   List.size_toArray, List.length_cons, List.length_nil, zero_add,
                   zero_lt_one, getElem?_pos, List.getElem_toArray,
                   List.getElem_cons_zero, Option.getD_some]
        have : Array.size (mk (Array.replicate i 0)) = i := by grind
        rw [← this]
        simp
      rw [this]
      simp
    · rw [if_neg hn]
      by_cases h_ineq : i < n
      · have : (mk (Array.replicate n 0 ++ #[c])).coeff i =
               (mk (Array.replicate n 0)).coeff i := by
          rw [concat_coeff₁]
          grind
        rw [this]; clear this
        simp [Array.getD_eq_getD_getElem?]
        grind
      · have hi : i > n := by grind
        clear h_ineq hn
        grind

omit [BEq R] in
lemma coeff_C (r : R) (i : ℕ) : (C r).coeff i = if i = 0 then r else 0 := by
  unfold C coeff; split_ifs with h <;> simp [h]

omit [BEq R] in
lemma coeff_X (i : ℕ) : (X : CPolynomial.Raw R).coeff i = if i = 1 then 1 else 0 := by
  unfold coeff
  rcases i with ( _ | _ | i ) <;> rfl

omit [BEq R] in
@[simp]
lemma coeff_zero (i : ℕ) : (0 : CPolynomial.Raw R).coeff i = 0 := by
  simp [coeff, zero_def]

omit [BEq R] in
lemma coeff_one (i : ℕ) :
    coeff (1 : CPolynomial.Raw R) i = if i = 0 then 1 else 0 := by
  by_cases h : i = 0
  · rw [if_pos h, h]
    change coeff #[1] 0 = 1
    simp
  · rw [if_neg h]
    change coeff #[1] i = 0
    grind

theorem zero_add (hp : p.canonical) : 0 + p = p := by
  rw (occs := .pos [2]) [← hp]
  apply congrArg trim
  ext <;> simp [add_size, add_coeff, *]

theorem add_zero (hp : p.canonical) : p + 0 = p := by
  rw [add_comm, zero_add p hp]

theorem zero_add_trim [LawfulBEq R] (p : CPolynomial.Raw R) : 0 + p = p.trim := by
  apply congrArg trim
  ext <;> simp [add_size, add_coeff, *]

theorem add_assoc [LawfulBEq R] : p + q + r = p + (q + r) := by
  change (addRaw p q).trim + r = p + (addRaw q r).trim
  rw [trim_add_trim, add_comm p, trim_add_trim, add_comm _ p]
  apply congrArg trim
  ext i
  · simp only [add_size]; omega
  · simp only [add_coeff, add_coeff?]
    apply _root_.add_assoc

end AddTheorems

section MulInfrastructure

section MulOneTrimHelpers

lemma foldl_preserves_canonical {α : Type*}
    (f : CPolynomial.Raw R → α → CPolynomial.Raw R)
    (z : CPolynomial.Raw R) (as : Array α)
    (hz : z.trim = z)
    (hf : ∀ acc x, (f acc x).trim = f acc x) :
    (as.foldl f z).trim = as.foldl f z := by
      induction' as using Array.recOn with a as ih
      induction a using List.reverseRecOn <;> aesop

lemma coeff_foldl_add {α : Type*} [LawfulBEq R]
    (l : List α)
    (f : α → CPolynomial.Raw R)
    (z : CPolynomial.Raw R) (k : ℕ) :
    (l.foldl (fun acc x => acc + f x) z).coeff k
      = z.coeff k + (l.map (fun x => (f x).coeff k)).sum := by
      induction' l using List.reverseRecOn with l ih generalizing z
      · simp
      · simp +zetaDelta at *
        convert congr_arg₂ ( · + · ) ( ‹∀ z : CPolynomial.Raw R, (
          List.foldl ( fun ( acc : CPolynomial.Raw R ) ( x : α ) => acc + f x ) z l )[ k ]?.getD 0
            = z[k]?.getD 0 + ( List.map ( fun x => ( f x)[ k ]?.getD 0 ) l ).sum› z ) rfl using 1
        any_goals exact ( f ih )[ k ]?.getD 0
        · convert add_coeff_trimmed _ _ k
          rotate_left 3
          (expose_names; exact inst_1)
          (expose_names; exact inst_2)
          exact List.foldl ( fun acc x => acc + f x ) z l
          exact f ih
          · exact Eq.symm Array.getD_eq_getD_getElem?
          · exact Eq.symm Array.getD_eq_getD_getElem?
          · exact Eq.symm Array.getD_eq_getD_getElem?
        · module

/-- Coefficient of an untrimmed `addRaw` accumulator fold: the same statement as
  `coeff_foldl_add`, but the partial sums are combined with `addRaw` (no per-step
  trim). This is what `mulRaw` folds with. -/
lemma coeff_foldl_addRaw {α : Type*} [LawfulBEq R]
    (l : List α)
    (f : α → CPolynomial.Raw R)
    (z : CPolynomial.Raw R) (k : ℕ) :
    (l.foldl (fun acc x => acc.addRaw (f x)) z).coeff k
      = z.coeff k + (l.map (fun x => (f x).coeff k)).sum := by
  induction l generalizing z with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, add_coeff?, _root_.add_assoc]

/-- The trimmed-add convolution fold is already canonical: trimming after every
  partial sum leaves a polynomial that is trim-stable. This is the old
  `mul_is_trimmed` argument, kept as a bridge for `mul_eq_foldl`. -/
private lemma foldl_trimAdd_canonical [LawfulBEq R] (p q : CPolynomial.Raw R) :
    (p.zipIdx.foldl (fun acc ⟨a, i⟩ => acc + (smul a q).mulPowX i) (mk #[])).trim
      = p.zipIdx.foldl (fun acc ⟨a, i⟩ => acc + (smul a q).mulPowX i) (mk #[]) := by
  apply foldl_preserves_canonical
  · exact Trim.canonical_empty
  · intro acc x
    exact Trim.trim_twice (addRaw acc ((smul x.1 q).mulPowX x.2))

/-- `mul` agrees with the trimmed-add convolution fold (the previous definition of
  `mul`). `mul` now folds with the untrimmed `addRaw` and trims once at the end;
  this lemma is the bridge that lets the existing coefficient and equivalence
  proofs go through unchanged. -/
lemma mul_eq_foldl [LawfulBEq R] (p q : CPolynomial.Raw R) :
    p * q = p.zipIdx.foldl (fun acc ⟨a, i⟩ => acc + (smul a q).mulPowX i) (mk #[]) := by
  have hcoeff : Trim.equiv (mulRaw p q)
      (p.zipIdx.foldl (fun acc ⟨a, i⟩ => acc + (smul a q).mulPowX i) (mk #[])) := by
    intro k
    unfold mulRaw
    rw [← Array.foldl_toList, coeff_foldl_addRaw, ← Array.foldl_toList, coeff_foldl_add]
  show (mulRaw p q).trim = _
  rw [Trim.eq_of_equiv hcoeff, foldl_trimAdd_canonical]

end MulOneTrimHelpers

section MulAssocSumHelpers

omit [BEq R] in
lemma sum_zipIdx_eq_sum_range {α : Type*} [AddCommMonoid α] (p : CPolynomial.Raw R)
    (f : R → ℕ → α) : (p.zipIdx.toList.map (fun ⟨a, i⟩ => f a i)).sum =
    (Finset.range p.size).sum (fun i => f (p.coeff i) i) := by
      refine' congr_arg _ ( List.ext_get _ _ ) <;> aesop

theorem double_sum_eq [LawfulBEq R] (p q r : CPolynomial.Raw R) (n : ℕ) :
    (Finset.range (n + 1)).sum (fun j =>
      (Finset.range (j + 1)).sum (fun i =>
        p.coeff i * q.coeff (j - i) * r.coeff (n - j)))
    =
    (Finset.range (n + 1)).sum (fun i =>
      (Finset.range (n - i + 1)).sum (fun k =>
        p.coeff i * q.coeff k * r.coeff (n - i - k))) := by
          have h_interchange : ∑ j ∈ Finset.range (n + 1),
              ∑ i ∈ Finset.range (j + 1), p.coeff i * q.coeff (j - i) * r.coeff (n - j)
                  = ∑ i ∈ Finset.range (n + 1),
                      ∑ j ∈ Finset.Ico i (n + 1),
                          p.coeff i * q.coeff (j - i) * r.coeff (n - j) := by
            simp_rw [Finset.range_eq_Ico]
            rw [Finset.sum_Ico_Ico_comm]
          convert h_interchange using 2
          rw [ Finset.sum_Ico_eq_sum_range ]
          simp +decide [ Nat.sub_add_comm ( Finset.mem_range_succ_iff.mp ‹_› ) ]
          exact Finset.sum_congr rfl fun _ _ => by rw [ Nat.sub_sub ]

omit [BEq R] in
lemma sum_range_extend  (p q : CPolynomial.Raw R) (k : ℕ) :
    (Finset.range p.size).sum (fun i => if k < i then 0 else p.coeff i * q.coeff (k - i)) =
    (Finset.range (k + 1)).sum (fun i => p.coeff i * q.coeff (k - i)) := by
      by_cases h : p.size ≤ k + 1
      · rw [ ← Finset.sum_range_add_sum_Ico _ h ]
        rw [ Finset.sum_congr rfl fun i hi =>
            if_neg ( by linarith [ Finset.mem_range.mp hi ] ), Finset.sum_Ico_eq_sum_range ]
        simp +decide [ coeff ]
      · rw [ Finset.sum_ite ]
        rw [ show Finset.filter ( fun x => ¬k < x ) ( Finset.range ( Array.size p ) )
            = Finset.range ( k + 1 ) from ?_ ]
        · simp +zetaDelta at *
        · ext; simp; omega

lemma sum_range_reverse [LawfulBEq R] (p q : CPolynomial.Raw R) (k : ℕ) :
    (Finset.range (k + 1)).sum (fun i => p.coeff i * q.coeff (k - i)) =
    (Finset.range (k + 1)).sum (fun j => p.coeff (k - j) * q.coeff j) := by
  rw [← Finset.sum_range_reflect (fun j => p.coeff (k - j) * q.coeff j) (k + 1)]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Finset.mem_range] at hj
  have hj' : j ≤ k := Nat.lt_succ_iff.mp hj
  simp only [Nat.add_sub_cancel, Nat.sub_sub_self hj']

end MulAssocSumHelpers

end MulInfrastructure

section SMulTheorems

theorem nsmul_zero [LawfulBEq R] (p : CPolynomial.Raw R) : nsmul 0 p = 0 := by
  suffices (nsmulRaw 0 p).lastNonzero = none by simp [nsmul, trim, *]
  apply Trim.lastNonzero_none
  intros; unfold nsmulRaw
  simp only [Nat.cast_zero, zero_mul, Array.getElem_map]

theorem nsmulRawSucc (n : ℕ) (p : CPolynomial.Raw Q) :
    nsmulRaw (n + 1) p = addRaw (nsmulRaw n p) p := by
  unfold nsmulRaw
  ext
  · simp [add_size]
  next i _ hi =>
    simp [add_size] at hi
    simp [add_coeff, hi]
    rw [_root_.add_mul (R:=Q) n 1 p[i], one_mul]

theorem nsmul_succ [LawfulBEq R] (n : ℕ) {p : CPolynomial.Raw R} :
    nsmul (n + 1) p = nsmul n p + p := by
  unfold nsmul
  rw [trim_add_trim]
  apply congrArg trim
  apply nsmulRawSucc

lemma smul_coeff [LawfulBEq R] (a : R) (p : CPolynomial.Raw R) (k : ℕ) :
    (smul a p).coeff k = a * p.coeff k := by
  exact smul_equiv p k a

lemma coeff_smul_add_distrib [LawfulBEq R] (a : R) (q r : CPolynomial.Raw R) (i : ℕ) :
    (smul a (q + r)).coeff i = (smul a q).coeff i + (smul a r).coeff i := by
      have h_expand : (smul a (q + r)).coeff i = a * ((q + r).coeff i) ∧
                         ((smul a q).coeff i) + ((smul a r).coeff i) =
                            a * (q.coeff i) + a * (r.coeff i) := by
                           have h_expand : ∀ (p : CPolynomial.Raw R), (smul a p).coeff i
                              = a * p.coeff i := by
                             exact fun p => smul_equiv p i a
                           exact ⟨ h_expand _, by rw [ h_expand, h_expand ] ⟩
      convert h_expand.1 using 1
      rw [ h_expand.2 ]
      rw [ add_coeff_trimmed ]
      simp +decide [ mul_add ]

lemma coeff_add_smul [LawfulBEq R]  (a b : R) (q : CPolynomial.Raw R) (k : ℕ) :
    (smul (a + b) q).coeff k = (smul a q).coeff k + (smul b q).coeff k := by
      have h_distrib : ∀ (a b : R) (q : CPolynomial.Raw R) (k : ℕ),
          (a + b) * q.coeff k = a * q.coeff k + b * q.coeff k := by
        exact fun a b q k => add_mul a b _
      convert h_distrib a b q k using 1
      · exact smul_equiv q k (a + b)
      · congr! 1
        · exact smul_equiv q k a
        · exact smul_equiv q k b

end SMulTheorems

section MulPowXLemmas

omit [BEq R] in
lemma coeff_sum : ∀ (p : CPolynomial.Raw R) (k : ℕ),
    (p.zipIdx.map (fun ⟨a, i⟩ => ((smul a 1).mulPowX i).coeff k)).sum = p.coeff k := by
  intro p k; induction' p with p ih generalizing k; simp +decide [ * ]
  induction' p using List.reverseRecOn with p ih generalizing k <;>
    simp +decide [ *, List.zipIdx_append ]
  by_cases hk : k < p.length <;> simp_all +decide [ List.getElem?_append_right ]
  · simp +decide [ hk, List.getElem?_append]
    rw [ mulPowX ]
    simp +decide [ Array.getElem?_append, hk ]
  · simp +decide [ mulPowX ]
    unfold smul; simp +decide [ Array.getElem?_append ]
    rw [ if_neg hk.not_gt ]; cases k - p.length <;> simp +decide
    · exact mul_one _
    · exact rfl

lemma coeff_mul [LawfulBEq R] (p q : CPolynomial.Raw R) (k : ℕ) :
    (p * q).coeff k = (p.zipIdx.toList.map (fun ⟨a, i⟩ =>
        ((smul a q).mulPowX i).coeff k)).sum := by
      convert coeff_foldl_add _ _ _ _ using 1
      rotate_left 2
      exact inferInstance
      exact inferInstance
      exact R × ℕ
      (expose_names; exact inst_2)
      exact ( Array.zipIdx p ).toList
      exact fun x => smul x.1 q |> fun y
          => mulPowX x.2 y
      exact mk #[]
      exact k
      · congr
        simp only [Array.toList_zipIdx]
        have h_mul_def : ∀ (p q : CPolynomial.Raw R), p * q
            = (p.zipIdx.foldl (fun acc ⟨a, i⟩ => acc + (smul a q).mulPowX i) (mk #[])) :=
          fun p q => mul_eq_foldl p q
        convert h_mul_def p q using 1
        conv => rw [ ← Array.toList_zipIdx ]
        rw [Array.foldl_toList]
      · cases k <;> simp +decide [ * ]

lemma coeff_mulPowX [LawfulBEq R] (i : ℕ) (p : CPolynomial.Raw R) (k : ℕ) :
    (p.mulPowX i).coeff k = if k < i then 0 else p.coeff (k - i) := by
      split_ifs <;> simp_all +decide [ coeff, mulPowX ]
      · rw [ Array.getElem?_append ]; aesop
      · grind

lemma coeff_mulPowX' [LawfulBEq R] (p : CPolynomial.Raw R) (n i : ℕ) :
    (p.mulPowX n).coeff i = if i < n then 0 else p.coeff (i - n) := by
      unfold mulPowX
      split_ifs <;> simp_all +decide [ coeff ]
      · rw [ Array.getElem?_append ]
        aesop
      · simp only [Array.getElem?_append, Array.getElem?_replicate,Array.size_replicate]
        split_ifs
        · omega
        · rfl

lemma mulPowX_coeff' [LawfulBEq R] (p : CPolynomial.Raw R) (n k : ℕ) :
    (p.mulPowX n).coeff k = if k < n then 0 else p.coeff (k - n) := by
  exact coeff_mulPowX' p n k

lemma coeff_mulPowX_smul_add [LawfulBEq R] (i : ℕ) (a b : R) (q : CPolynomial.Raw R) (k : ℕ) :
    ((smul (a + b) q).mulPowX i).coeff k =
        ((smul a q).mulPowX i).coeff k + ((smul b q).mulPowX i).coeff k := by
  rw [coeff_mulPowX, coeff_mulPowX, coeff_mulPowX]
  split_ifs
  · simp
  · rw [coeff_add_smul]

omit [BEq R] in
lemma mulPowX_zero (p : CPolynomial.Raw R) :
    p.mulPowX 0 = p := by
    simp [mulPowX]

end MulPowXLemmas

section MulInfrastructure

section MulCoeffHelpers

lemma equiv_mul_one [LawfulBEq R] (p : CPolynomial.Raw R) : Trim.equiv (p * 1) p := by
  have h_mul_one : ∀ (p : CPolynomial.Raw R), (p * 1).coeff = p.coeff := by
    intro p; funext i
    rw [ show p * 1 = p * 1 from rfl ]
    have mul_one_unwrap : ∀ (p : CPolynomial.Raw R), (p * 1).coeff = fun k =>
      (p.zipIdx.map (fun ⟨a, i⟩ => ((smul a 1).mulPowX i).coeff k)).sum := by
      intro p; funext k; exact (by
      convert coeff_foldl_add
          ( p.zipIdx.toList ) ( fun ⟨ a, i ⟩ => ( smul a 1 ).mulPowX i ) ( mk #[] ) k using 1
      · have h_mul_def : ∀ (p : CPolynomial.Raw R), p * 1 =
            (p.zipIdx.foldl (fun acc ⟨a, i⟩ => acc + (smul a 1).mulPowX i) (mk #[])) :=
          fun p => mul_eq_foldl p 1
        rw [h_mul_def, Array.foldl_toList]
      · simp +decide
        conv => rw [ ← Array.toList_zipIdx ]
        conv => rw [ ← Array.toList_map ]
        exact Eq.symm Array.sum_toList)
    exact (by exact mul_one_unwrap p ▸ coeff_sum p i ▸ rfl)
  exact congrFun (h_mul_one p)

theorem mul_is_trimmed [LawfulBEq R] (p q : CPolynomial.Raw R) : (p * q).trim = p * q := by
  show ((mulRaw p q).trim).trim = (mulRaw p q).trim
  exact Trim.trim_twice (mulRaw p q)

/-- `Raw.add` trims at the end of its accumulation, so its output is canonical. -/
theorem add_is_trimmed [LawfulBEq R] (p q : CPolynomial.Raw R) : (p + q).trim = p + q := by
  show ((addRaw p q).trim).trim = (addRaw p q).trim
  exact Trim.trim_twice (addRaw p q)

lemma coeff_mul_eq_sum_range [LawfulBEq R] (p q : CPolynomial.Raw R) (k : ℕ) (n : ℕ)
    (h : p.size ≤ n) : (p * q).coeff k =
        List.sum ((List.range n).map (fun i => ((smul (p.coeff i) q).mulPowX i).coeff k)) := by
      have h_coeff : (p * q).coeff k =
          ((p.zipIdx.toList).map
              (fun (x : R × ℕ) => ((smul x.1 q).mulPowX x.2).coeff k)).sum := by
        convert coeff_mul p q k using 1
      have h_split : List.sum (List.map
          (fun i => (mulPowX i (smul (p.coeff i) q)).coeff k) (List.range n)) =
        List.sum (List.map
            (fun i => (mulPowX i (smul (p.coeff i) q)).coeff k) (List.range p.size)) +
                List.sum (List.map (fun i => (mulPowX i (smul (p.coeff i) q)).coeff k)
                    (List.drop p.size (List.range n))) := by
          rw [ ← List.sum_append, ← List.take_append_drop ( Array.size p )
               ( List.range n ), List.map_append ]
          simp +decide [ h ]
      have h_drop_zero : List.sum (List.map
          (fun i => (mulPowX i (smul (p.coeff i) q)).coeff k)
              (List.drop p.size (List.range n))) = 0 := by
        have h_zero_sum : ∀ i ∈ List.drop p.size (List.range n),
            (mulPowX i (smul (p.coeff i) q)).coeff k = 0 := by
          intro i hi
          have h_zero_coeff : p.coeff i = 0 := by
            have := List.mem_iff_get.mp hi; aesop
          simp [h_zero_coeff]
          simp +decide [ mulPowX, smul ]
          grind
        exact List.sum_eq_zero fun x hx =>
            by obtain ⟨ i, hi, rfl ⟩ := List.mem_map.mp hx; exact h_zero_sum i hi
      simp_all +decide
      congr! 1
      refine' List.ext_get _ _ <;> aesop

lemma C_mul_eq_smul_trim [LawfulBEq R] (r : R)
    (q : CPolynomial.Raw R) :
    C r * q = (smul r q).trim := by
  rw [ mul_eq_foldl ]
  simp +decide [ C ]
  convert zero_add_trim ( smul r q ) using 1
  congr
  exact mulPowX_zero (smul r q)

omit [BEq R] in
lemma smul_one_eq_self (p : CPolynomial.Raw R) :
    smul 1 p = p := by
  unfold smul
  cases p; aesop

omit [BEq R] in
lemma smul_zero_eq_replicate_zero (p : CPolynomial.Raw R) :
    smul 0 p = mk (Array.replicate p.size 0) := by
  unfold smul; aesop

lemma trim_replicate_zero [LawfulBEq R] (n : ℕ) :
    (mk (Array.replicate n (0 : R))).trim = 0 := by
  convert Trim.trim_twice ( mk ( Array.replicate n 0 ) ) using 1;
  have h_trim_empty : ∀ {p : CPolynomial.Raw R},
      p = mk (Array.replicate p.size 0) → p.trim = 0 := by
    intro p hp
    have h_last : p.lastNonzero = none := by
      apply Trim.lastNonzero_none
      grind
    unfold trim; simp +decide [ h_last ]
  rw [ h_trim_empty ]
  · exact iff_of_true rfl ( Trim.trim_twice _ )
  · grind

lemma smul_zero_trim [LawfulBEq R]
    (p : CPolynomial.Raw R) : (smul 0 p).trim = 0 := by
  rw [ smul_zero_eq_replicate_zero ];
  exact trim_replicate_zero (Array.size p)

lemma X_mul_eq_mulX_trim [LawfulBEq R]
    (p : CPolynomial.Raw R) :
    X * p = (mulX p).trim := by
  convert zero_add_trim p.mulX using 1
  rw [ mul_eq_foldl ]
  simp [X, Array.zipIdx]
  congr! 1
  · convert smul_zero_trim p using 1
    · convert zero_add_trim _ using 1
      · exact congr_arg _ (by exact (mulPowX_zero (smul 0 p)).symm)
      · exact ‹LawfulBEq R›
  · rw [ smul_one_eq_self ]
    rfl

lemma mulX_monomial_one [DecidableEq R] [LawfulBEq R] [Nontrivial R] (n : ℕ) :
    mulX (monomial n (1 : R)) =
    monomial (n + 1) 1 := by
  unfold monomial;
  simp +decide [ mulX, Array.replicate_succ ];
  unfold mulPowX;
  simp +decide [ mk, Array.push ];
  exact Nat.recOn n (by simp +decide) fun n ih =>
    by simp +decide [ List.replicate ] at ih ⊢; tauto

lemma X_pow_eq_monomial_one [DecidableEq R] [LawfulBEq R] [Nontrivial R] (n : ℕ) :
    (X : CPolynomial.Raw R) ^ n = monomial n 1 := by
  have h_monomial : ∀ n : ℕ,
      (monomial n (1 : R)).trim =
      monomial n (1 : R) := by
    exact fun n => monomial_canonical n 1
  induction' n with n ih;
  · unfold X monomial
    aesop
  · rw [ pow_succ, ih ];
    rw [ X_mul_eq_mulX_trim ];
    rw [ mulX_monomial_one, h_monomial ]

lemma smul_monomial_one_trim [DecidableEq R] [LawfulBEq R]
    [Nontrivial R] (n : ℕ) (r : R) :
    (smul r (monomial n 1)).trim =
    monomial n r := by
  unfold smul monomial
  simp +decide
  split_ifs with h;
  · subst r
    simpa +decide [Array.replicate_succ] using
      (trim_replicate_zero (R := R) (n + 1))
  · exact Trim.push_trim (Array.replicate n 0) r h

lemma smul_mulPowX_coeff [LawfulBEq R] (a : R) (q : CPolynomial.Raw R) (i k : ℕ) :
    ((smul a q).mulPowX i).coeff k = if k < i then 0 else a * q.coeff (k - i) := by
    convert mulPowX_coeff' (smul a q) i k using 1
    rw [ smul_coeff ]

lemma mul_coeff_list [LawfulBEq R] (p q : CPolynomial.Raw R) (k : ℕ) :
    (p * q).coeff k = (p.zipIdx.toList.map
      (fun ⟨a, i⟩ => if k < i then 0 else a * q.coeff (k - i))).sum := by
  rw [coeff_mul, Array.toList_zipIdx]
  have h_term : ∀ x ∈ p.toList.zipIdx,
      ((smul x.1 q).mulPowX x.2).coeff k = if k < x.2 then 0 else x.1 * q.coeff (k - x.2) := by
    intro x hx
    exact smul_mulPowX_coeff x.1 q x.2 k
  rw [List.map_congr_left h_term]

lemma mul_coeff_range_size [LawfulBEq R] (p q : CPolynomial.Raw R) (k : ℕ) :
    (p * q).coeff k = (Finset.range p.size).sum
      (fun i => if k < i then 0 else p.coeff i * q.coeff (k - i)) := by
        have h_coeff_mul_ci : (p * q).coeff k = (p.zipIdx.toList.map (fun ⟨a, i⟩
            => if k < i then 0 else a * q.coeff (k - i))).sum := by
          exact mul_coeff_list p q k
        convert sum_zipIdx_eq_sum_range p ( fun a i =>
            if k < i then 0 else a * q.coeff ( k - i ) ) using 1

lemma mul_coeff [LawfulBEq R] (p q : CPolynomial.Raw R) (k : ℕ) :
    (p * q).coeff k = (Finset.range (k + 1)).sum (fun i => p.coeff i * q.coeff (k - i)) := by
  rw [mul_coeff_range_size, sum_range_extend]

namespace MulLowContext

/-- Low-product backend using the coefficient convolution formula. -/
def convolution [LawfulBEq R] : MulLowContext R where
  mulLow := mulLowConvolution
  size_le := by
    intro k p q
    simp [mulLowConvolution]
  coeff_of_lt := by
    intro k p q i hi
    rw [mulLowConvolution, CPolynomial.Raw.coeff]
    have hsize : i < (Array.ofFn fun j : Fin k ↦
        (Finset.range (j.val + 1)).sum fun l ↦ p.coeff l * q.coeff (j.val - l)).size := by
      simpa using hi
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hsize]
    simp only [Option.getD_some]
    simpa using (mul_coeff p q i).symm

end MulLowContext

namespace MulLowContext

end MulLowContext

lemma mul_assoc_coeff_rhs [LawfulBEq R] (p q r : CPolynomial.Raw R) (n : ℕ) :
    (p * (q * r)).coeff n =
      (Finset.range (n + 1)).sum (fun i =>
        (Finset.range (n - i + 1)).sum (fun j =>
          p.coeff i * q.coeff j * r.coeff (n - i - j))) := by
  rw [mul_coeff]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_coeff]
  simp only [Finset.mem_range] at hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  exact (mul_assoc _ _ _).symm

lemma mul_mul_coeff [LawfulBEq R] (p q r : CPolynomial.Raw R) (n : ℕ) :
    ((p * q) * r).coeff n =
      (Finset.range (n + 1)).sum (fun j =>
        (Finset.range (j + 1)).sum (fun i =>
          p.coeff i * q.coeff (j - i) * r.coeff (n - j))) := by
            convert mul_coeff _ _ _
            · rw [ mul_coeff, Finset.sum_mul _ _ _ ]
            · (expose_names; exact inst_2)

lemma mul_assoc_coeff [LawfulBEq R] (p q r : CPolynomial.Raw R) (n : ℕ) :
    ((p * q) * r).coeff n = (p * (q * r)).coeff n := by
  rw [mul_mul_coeff, mul_assoc_coeff_rhs, double_sum_eq]

lemma mul_assoc_equiv [LawfulBEq R] (p q r : CPolynomial.Raw R) :
    Trim.equiv ((p * q) * r) (p * (q * r)) := by
  intro i
  exact mul_assoc_coeff p q r i

end MulCoeffHelpers

end MulInfrastructure

section MulTheorems

protected theorem mul_zero [LawfulBEq R] (p : CPolynomial.Raw R) : p * 0 = 0 := by
  have : ∀ (k : ℕ), ( p * 0 ).coeff k = 0 := by
    intro k
    rw [ mul_coeff ]
    simp
  apply Trim.canonical_ext
  · exact mul_is_trimmed p 0
  · exact Trim.canonical_empty
  · exact this

protected theorem zero_mul [LawfulBEq R] (p : CPolynomial.Raw R) : 0 * p = 0 := by
  have : ∀ (k : ℕ), ( 0 * p ).coeff k = 0 := by
    intro k
    rw [ mul_coeff ]
    simp
  apply Trim.canonical_ext
  · exact mul_is_trimmed 0 p
  · exact Trim.canonical_empty
  · exact this

theorem mul_one_trim [LawfulBEq R] (p : CPolynomial.Raw R) : p * 1 = p.trim := by
  have h_equiv : Trim.equiv (p * 1) p := by
    exact equiv_mul_one p
  have h_trim : (p * 1).trim = p * 1 := by
    exact mul_is_trimmed p 1
  have h_trim_p : p.trim.trim = p.trim := by
    exact Trim.trim_twice p
  exact (by
  apply Trim.canonical_ext
  · exact h_trim
  · exact h_trim_p
  · exact fun i => by rw [ h_equiv i, Trim.coeff_eq_coeff .. ])

theorem one_mul_trim [LawfulBEq R] (p : CPolynomial.Raw R) : 1 * p = p.trim := by
  have h_mul_def : ∀ (a b : CPolynomial.Raw R),
      a.mul b = (a.zipIdx.foldl (fun acc ⟨a', i⟩ => acc.add ((smul a' b).mulPowX i)) (mk #[])) :=
        fun a b => mul_eq_foldl a b
  have : 1 * p = (mk #[1] : CPolynomial.Raw R).mul p := by rfl
  rw [this, h_mul_def]
  show (mk #[1]).zipIdx.foldl (fun acc ⟨a', i⟩ => acc.add ((smul a' p).mulPowX i)) (mk #[])
      = p.trim
  conv_lhs => rw [show (mk #[1] : CPolynomial.Raw R).zipIdx = #[(1, 0)] by rfl]
  rw [show Array.foldl (fun acc ⟨a', i⟩ => acc.add ((smul a' p).mulPowX i)) (mk #[]) #[(1, 0)] =
           (mk #[] : CPolynomial.Raw R).add ((smul 1 p).mulPowX 0) by rfl]
  rw [show (smul (1 : R) p).mulPowX 0 = p by simp [smul, mulPowX, one_mul]]
  have : (mk #[]).add p = 0 + p := by rfl
  rw[this, zero_add_trim]

protected theorem mul_add [LawfulBEq R] (p q r : CPolynomial.Raw R) :
    p * (q + r) = p * q + p * r := by
      have h_eq : p * (q + r) = p * q + p * r ↔ p * (q + r) = (p * q + p * r).trim := by
        have h_canonical : (p * q).trim = p * q ∧ (p * r).trim = p * r := by
          exact ⟨ mul_is_trimmed p q, mul_is_trimmed p r ⟩
        have h_add_trim : ∀ (p q : CPolynomial.Raw R), (p + q).trim = p.trim + q.trim := by
          intros p q
          have h_add_trim : ∀ (p q : CPolynomial.Raw R), (p + q).trim = p.trim + q.trim := by
            intros p q
            have h_add_trim : ∀ (p q : CPolynomial.Raw R), (p + q).coeff
                = (p.trim + q.trim).coeff := by
              intros p q
              ext k
              simp only [Array.getD_eq_getD_getElem?]
              convert add_coeff_trimmed p q k using 1
              ·exact Eq.symm Array.getD_eq_getD_getElem?
              · convert add_coeff_trimmed p.trim q.trim k using 1
                · exact Eq.symm Array.getD_eq_getD_getElem?
                · rw [ Trim.coeff_eq_coeff, Trim.coeff_eq_coeff ]
            apply Trim.canonical_ext
            · exact Trim.trim_twice (p + q)
            · apply Trim.trim_twice
            · exact fun i => by rw [ Trim.coeff_eq_coeff, h_add_trim ]
          exact h_add_trim p q
        rw [ h_add_trim, h_canonical.1, h_canonical.2 ]
      have h_equiv : (p * (q + r)).coeff = (p * q + p * r).coeff := by
        ext k
        rw [ coeff_mul, add_coeff_trimmed ]
        rw [ coeff_mul, coeff_mul ]
        rw [ ← List.sum_map_add ]
        congr! 2
        ext ⟨ a, i ⟩; by_cases hi : k < i <;> simp +decide
        · simp +decide [mulPowX]
          rw [ Array.getElem?_append, Array.getElem?_append, Array.getElem?_append ]; aesop
        · convert coeff_smul_add_distrib a q r ( k - i ) using 1
          · convert coeff_mulPowX i ( smul a ( q + r ) ) k using 1
            · exact Eq.symm Array.getD_eq_getD_getElem?
            · aesop
          · simp +decide [ mulPowX]
            grind
      have h_trim : (p * (q + r)).trim = (p * q + p * r).trim := by
        exact Trim.eq_of_equiv (congrFun h_equiv)
      convert h_eq.mpr _
      convert h_trim using 1
      exact Eq.symm (mul_is_trimmed p (q + r))

protected theorem add_mul [LawfulBEq R] (p q r : CPolynomial.Raw R) :
    (p + q) * r = p * r + q * r := by
  have h_coeff : ∀ k, ((p + q) * r).coeff k = (p * r + q * r).coeff k := by
    intro k
    have h_sum : ((p + q) * r).coeff k =
        List.sum ((List.range (p.size + q.size)).map
            (fun i => ((smul ((p + q).coeff i) r).mulPowX i).coeff k)) := by
      convert coeff_mul_eq_sum_range ( p + q ) r k ( p.size + q.size ) _ using 1
      have h_size_sum : (p + q).size ≤ max p.size q.size := by
        change (p.addRaw q).trim.size ≤ max p.size q.size
        exact le_trans (Trim.size_le_size (p.addRaw q)) (le_of_eq add_size)
      exact le_trans h_size_sum ( max_le ( Nat.le_add_right _ _ ) ( Nat.le_add_left _ _ ) )
    have h_split : List.sum ((List.range (p.size + q.size)).map
        (fun i => ((smul ((p + q).coeff i) r).mulPowX i).coeff k)) =
      List.sum ((List.range (p.size + q.size)).map
          (fun i => ((smul (p.coeff i) r).mulPowX i).coeff k)) +
          List.sum ((List.range (p.size + q.size)).map
              (fun i => ((smul (q.coeff i) r).mulPowX i).coeff k)) := by
        have h_split : ∀ i ∈ List.range (p.size + q.size),
            ((smul ((p + q).coeff i) r).mulPowX i).coeff k =
              ((smul (p.coeff i) r).mulPowX i).coeff k +
                  ((smul (q.coeff i) r).mulPowX i).coeff k := by
            intro i hi
            have h_split : ((p + q).coeff i) = (p.coeff i) + (q.coeff i) := by
              exact add_coeff_trimmed p q i
            convert coeff_mulPowX_smul_add i ( p.coeff i ) ( q.coeff i ) r k using 1
            rw [ h_split ]
        rw [ ← List.sum_map_add, List.map_congr_left h_split ]
    have h_coeff_r : (p * r).coeff k + (q * r).coeff k =
        List.sum ((List.range (p.size + q.size)).map
            (fun i => ((smul (p.coeff i) r).mulPowX i).coeff k)) +
                List.sum ((List.range (p.size + q.size)).map
                    (fun i => ((smul (q.coeff i) r).mulPowX i).coeff k)) := by
      have h_coeff_r : (p * r).coeff k =
          List.sum ((List.range (p.size + q.size)).map
              (fun i => ((smul (p.coeff i) r).mulPowX i).coeff k))
                  ∧ (q * r).coeff k = List.sum
                      ((List.range (p.size + q.size)).map
                          (fun i => ((smul (q.coeff i) r).mulPowX i).coeff k)) := by
        apply And.intro
        · convert coeff_mul_eq_sum_range p r k ( p.size + q.size )
              ( by linarith ) using 1
        · convert coeff_mul_eq_sum_range q r k ( p.size + q.size )
              ( by linarith ) using 1
      rw [h_coeff_r.1, h_coeff_r.2 ]
    rw [ h_sum, h_split, ← h_coeff_r, add_coeff_trimmed ]
  convert Trim.canonical_ext _ _ ( h_coeff )
  · exact mul_is_trimmed (p + q) r
  · apply Trim.trim_twice

protected theorem mul_assoc [LawfulBEq R] (p q r : CPolynomial.Raw R) :
    p * q * r = p * (q * r) := by
  apply Trim.canonical_ext
  · exact mul_is_trimmed (p * q) r
  · exact mul_is_trimmed p (q * r)
  · exact mul_assoc_equiv p q r

end MulTheorems

section EvalTheorems

variable [Semiring S]

omit [BEq R] in
private lemma foldl_zipIdx_eq_foldr_pow_k
    (f : R →+* S) (x : S) (init : S) (k : Nat) (l : List R) :
    List.foldl (fun acc a => acc + (f a.1) * x ^ a.2) init (l.zipIdx k) =
      List.foldr (fun a acc => acc * x + f a) 0 l * x ^ k + init := by
    induction l generalizing init k with
    | nil => simp
    | cons head tail tail_ih =>
           simp only [List.foldr_cons, List.zipIdx_cons, List.foldl_cons]
           rw [tail_ih]
           rw [add_mul, mul_assoc, ← pow_succ', _root_.add_comm init, _root_.add_assoc]

omit [BEq R] in
/-- Horner evaluation agrees with the sum-of-powers evaluation. -/
theorem eval₂Horner_eq_eval₂
    (f : R →+* S) (x : S) (p : CPolynomial.Raw R) :
    eval₂Horner f x p = eval₂ f x p := by
    unfold eval₂ eval₂Horner
    rw [← Array.foldl_toList, ← Array.foldr_toList, Array.toList_zipIdx]
    have := foldl_zipIdx_eq_foldr_pow_k f x 0 0 p.toList
    simpa using this.symm

end EvalTheorems

end Semiring

section CommutativeSemiring

variable [CommSemiring R] [BEq R]

lemma mul_coeff_comm [LawfulBEq R] (p q : CPolynomial.Raw R) (k : ℕ) :
    (Finset.range (k + 1)).sum (fun i => p.coeff i * q.coeff (k - i)) =
    (Finset.range (k + 1)).sum (fun i => q.coeff i * p.coeff (k - i)) := by
  rw [sum_range_reverse]
  apply Finset.sum_congr rfl
  intro j _
  ring_nf

lemma mul_comm_coeff [LawfulBEq R] (p q : CPolynomial.Raw R) (k : ℕ) :
    (p * q).coeff k = (q * p).coeff k := by
  rw [mul_coeff, mul_coeff]
  exact mul_coeff_comm p q k

lemma mul_comm_equiv [LawfulBEq R] (p q : CPolynomial.Raw R) :
    Trim.equiv (p * q) (q * p) := by
  intro i
  exact mul_comm_coeff p q i

protected theorem mul_comm [LawfulBEq R] (p q : CPolynomial.Raw R) : p * q = q * p := by
  apply Trim.canonical_ext
  · exact mul_is_trimmed p q
  · exact mul_is_trimmed q p
  · exact mul_comm_equiv p q

end CommutativeSemiring

lemma neg_coeff {R : Type*} [NegZeroClass R] (p : CPolynomial.Raw R) (i : ℕ) :
    p.neg.coeff i = - p.coeff i := by
  unfold neg coeff
  rcases (Nat.lt_or_ge i p.size) with hi | hi <;> simp [hi]

section Ring

variable [Ring R] [BEq R]

theorem neg_trim [LawfulBEq R] (p : CPolynomial.Raw R) : p.trim = p → (-p).trim = -p := by
  apply Trim.non_zero_map
  simp

theorem neg_add_cancel [LawfulBEq R] (p : CPolynomial.Raw R) : -p + p = 0 := by
  rw [← zero_canonical]
  apply Trim.eq_of_equiv; unfold Trim.equiv; intro i
  rw [add_coeff?]
  rcases (Nat.lt_or_ge i p.size) with hi | hi <;> simp [hi, Neg.neg, neg]

lemma sub_coeff [LawfulBEq R] (p q : CPolynomial.Raw R) (i : ℕ) :
    (p - q).coeff i = p.coeff i - q.coeff i := by
  change coeff (p + -q) i = p.coeff i - q.coeff i
  rw [add_coeff_trimmed]
  change p.coeff i + (neg q).coeff i = p.coeff i - q.coeff i
  rw [neg_coeff, ← sub_eq_add_neg]

end Ring

section DivisionTheorems

variable [BEq R]

section
variable [CommRing R] [Nontrivial R]

lemma coeff_mul_X_pow [LawfulBEq R] (p : CPolynomial.Raw R) (n i : ℕ) :
    (p * X ^ n).coeff i =
      if n ≤ i ∧ i - n < p.size then p.coeff (i - n) else 0 := by
  classical
  rw [X_pow_eq_monomial_one, mul_coeff]
  by_cases hn : n ≤ i
  · have hmem : i - n ∈ Finset.range (i + 1) := by
      simp only [Finset.mem_range]
      omega
    rw [Finset.sum_eq_single (i - n)]
    · rw [coeff_monomial]
      have hidx : n = i - (i - n) := by omega
      by_cases hp : i - n < p.size
      · rw [if_pos hidx, if_pos ⟨hn, hp⟩, mul_one]
      · have hp' : p.size ≤ i - n := by omega
        have hcoeff : p.coeff (i - n) = 0 := by
          simp [coeff, Array.getElem?_eq_none hp']
        rw [if_pos hidx, if_neg (by intro h; exact hp h.2), mul_one]
        exact hcoeff
    · intro b hbmem hb
      rw [coeff_monomial]
      have hidx : n ≠ i - b := by
        intro h
        have hb_le : b ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hbmem)
        have : b = i - n := by omega
        exact hb this
      simp [hidx]
    · intro h
      exact (h hmem).elim
  · have hsum :
        (∑ x ∈ Finset.range (i + 1), p.coeff x * (monomial n (1 : R)).coeff (i - x)) =
          0 := by
      apply Finset.sum_eq_zero
      intro b _
      rw [coeff_monomial]
      have hidx : n ≠ i - b := by
        intro h
        have : n ≤ i := by omega
        exact hn this
      simp [hidx]
    rw [hsum]
    simp [hn]

lemma coeff_C_mul_X_pow [LawfulBEq R] (scale : R) (p : CPolynomial.Raw R) (n i : ℕ) :
    (C scale * (p * X ^ n)).coeff i =
      if n ≤ i ∧ i - n < p.size then scale * p.coeff (i - n) else 0 := by
  rw [C_mul_eq_smul_trim, Trim.coeff_eq_coeff, smul_coeff, coeff_mul_X_pow]
  split_ifs <;> simp

end

section
variable [Field R]

lemma subScaledShift_eq_sub_C_mul_X_pow [LawfulBEq R]
    (p q : CPolynomial.Raw R) (scale : R) (shift : ℕ)
    (hsize : shift + q.size ≤ p.size) :
    subScaledShift p q scale shift = (p - C scale * (q * X ^ shift)).trim := by
  apply Trim.eq_of_equiv
  intro i
  change (CPolynomial.Raw.mk (Array.ofFn fun j : Fin p.size ↦
      let i := j.val - shift
      let subtractCoeff := if shift ≤ j.val ∧ i < q.size then scale * q.coeff i else 0
      p.coeff j.val - subtractCoeff)).coeff i =
    (p - C scale * (q * X ^ shift)).coeff i
  rw [sub_coeff, coeff_C_mul_X_pow]
  by_cases hi : i < p.size
  · simp [coeff, hi]
  · have hnot : ¬(shift ≤ i ∧ i - shift < q.size) := by omega
    simp [coeff, hi, hnot]

lemma modByMonicRemainderOnly_go_eq_divModByMonicAux_go_snd [LawfulBEq R] :
    ∀ (n : ℕ) (p q : CPolynomial.Raw R),
      modByMonicRemainderOnly.go n p q = (divModByMonicAux.go n p q).2 := by
  intro n
  induction n with
  | zero =>
      intro p q
      rfl
  | succ n ih =>
      intro p q
      unfold modByMonicRemainderOnly.go divModByMonicAux.go
      by_cases hsize : p.size < q.size
      · simp [hsize]
      · simp [hsize]
        have hle : p.size - q.size + q.size ≤ p.size := by omega
        rw [subScaledShift_eq_sub_C_mul_X_pow p q p.leadingCoeff (p.size - q.size) hle]
        exact ih _ _

/-- The remainder-only raw monic remainder agrees with the canonical raw monic remainder. -/
theorem modByMonicRemainderOnly_eq_modByMonic [LawfulBEq R]
    (p q : CPolynomial.Raw R) :
    modByMonicRemainderOnly p q = modByMonic p q := by
  exact modByMonicRemainderOnly_go_eq_divModByMonicAux_go_snd p.size p q

end

section
variable [CommRing R]

/-- The quotient produced by the monic long-division recursion is canonical regardless of input:
each non-base step accumulates via `Raw.add` (which trims), and the base case returns `0`. -/
lemma divModByMonicAux_go_fst_canonical [LawfulBEq R] :
    ∀ (n : ℕ) (p q : CPolynomial.Raw R),
      (divModByMonicAux.go n p q).1.trim = (divModByMonicAux.go n p q).1 := by
  intro n
  induction n with
  | zero =>
      intro p q
      exact Trim.canonical_empty
  | succ n _ih =>
      intro p q
      unfold divModByMonicAux.go
      by_cases hsize : p.size < q.size
      · simp [hsize]; exact Trim.canonical_empty
      · simp only [hsize, ↓reduceIte]
        exact add_is_trimmed _ _

/-- The remainder produced by the monic long-division recursion is canonical when the input is.
Each recursive step feeds the next call a trimmed `(p - q').trim`, and the base case returns the
input unchanged. -/
lemma divModByMonicAux_go_snd_canonical [LawfulBEq R] :
    ∀ (n : ℕ) (p q : CPolynomial.Raw R), p.trim = p →
      (divModByMonicAux.go n p q).2.trim = (divModByMonicAux.go n p q).2 := by
  intro n
  induction n with
  | zero =>
      intro p _q hp
      exact hp
  | succ n ih =>
      intro p q hp
      unfold divModByMonicAux.go
      by_cases hsize : p.size < q.size
      · simp [hsize]; exact hp
      · simp only [hsize, ↓reduceIte]
        exact ih _ q (Trim.trim_twice _)

/-- `Raw.divByMonic` returns a canonical polynomial regardless of whether `p` is canonical. -/
theorem divByMonic_canonical [LawfulBEq R] (p q : CPolynomial.Raw R) :
    (divByMonic p q).trim = divByMonic p q :=
  divModByMonicAux_go_fst_canonical p.size p q

/-- `Raw.modByMonic` returns a canonical polynomial when `p` is canonical. -/
theorem modByMonic_canonical [LawfulBEq R] {p : CPolynomial.Raw R} (hp : p.trim = p)
    (q : CPolynomial.Raw R) : (modByMonic p q).trim = modByMonic p q :=
  divModByMonicAux_go_snd_canonical p.size p q hp

end

section
variable [Field R]

/-- `subScaledShift` ends with `.trim`, so its result is canonical. -/
theorem subScaledShift_is_trimmed [LawfulBEq R]
    (p q : CPolynomial.Raw R) (scale : R) (shift : ℕ) :
    (subScaledShift p q scale shift).trim = subScaledShift p q scale shift := by
  unfold subScaledShift
  exact Trim.trim_twice _

/-- The remainder-only long-division recursion preserves canonicality of `p`. -/
lemma modByMonicRemainderOnly_go_canonical [LawfulBEq R] :
    ∀ (n : ℕ) (p q : CPolynomial.Raw R), p.trim = p →
      (modByMonicRemainderOnly.go n p q).trim = modByMonicRemainderOnly.go n p q := by
  intro n
  induction n with
  | zero =>
      intro p _q hp
      exact hp
  | succ n ih =>
      intro p q hp
      unfold modByMonicRemainderOnly.go
      by_cases hsize : p.size < q.size
      · simp [hsize]; exact hp
      · simp only [hsize, ↓reduceIte]
        exact ih _ q (subScaledShift_is_trimmed _ _ _ _)

/-- `Raw.modByMonicRemainderOnly` returns a canonical polynomial when `p` is canonical. -/
theorem modByMonicRemainderOnly_canonical [LawfulBEq R]
    {p : CPolynomial.Raw R} (hp : p.trim = p) (q : CPolynomial.Raw R) :
    (modByMonicRemainderOnly p q).trim = modByMonicRemainderOnly p q :=
  modByMonicRemainderOnly_go_canonical p.size p q hp

/-- `Raw.div` returns a canonical polynomial (no condition on inputs). -/
theorem div_canonical [LawfulBEq R] (p q : CPolynomial.Raw R) :
    (div p q).trim = div p q :=
  divByMonic_canonical _ _

/-- `Raw.mod` returns a canonical polynomial (no condition on inputs).
The intermediate `C (q.leadingCoeff)⁻¹ • p` is `C _ * p` via `Mul.toSMul`, which trims. -/
theorem mod_canonical [LawfulBEq R] (p q : CPolynomial.Raw R) :
    (mod p q).trim = mod p q := by
  unfold mod
  apply modByMonic_canonical
  exact mul_is_trimmed _ _

end

end DivisionTheorems

end Operations

section AddCommSemigroup

variable [Semiring R] [BEq R]

end AddCommSemigroup

section RepeatedSquaring

variable [Semiring R] [BEq R] [LawfulBEq R] [Nontrivial R]

/-- `pow` preserves trimming (Raw-level version). -/
lemma pow_is_trimmed (p : CPolynomial.Raw R) (n : ℕ) :
    (p ^ n).trim = p ^ n := by
  induction n with
  | zero => exact Trim.push_trim #[] 1 one_ne_zero
  | succ n ih => rw [pow_succ]; exact mul_is_trimmed p (p ^ n)

/-- Additive law for exponentiation: $ p ^ {a + b} = p ^ a \cdot p ^ b $. -/
theorem pow_add (p : CPolynomial.Raw R) (a b : ℕ) :
    p ^ (a + b) = p ^ a * p ^ b := by
  induction a with
  | zero =>
    simp only [Nat.zero_add, pow_zero]
    show p ^ b = C 1 * p ^ b
    rw [show (C 1 : CPolynomial.Raw R) = 1 from rfl, one_mul_trim, pow_is_trimmed]
  | succ n ih =>
    rw [Nat.succ_add, pow_succ, ih, pow_succ, Raw.mul_assoc]

omit [LawfulBEq R] [Nontrivial R] in
private theorem mul_eq_hmul (a b : CPolynomial.Raw R) : a.mul b = a * b := rfl

omit [Nontrivial R] in
/-- Multiplication depends only on the coefficient sequences of its inputs,
so trimming either side preserves the product. -/
lemma mul_trim_eq_mul (a b : CPolynomial.Raw R) : a.trim * b.trim = a * b := by
  have hequiv : Trim.equiv (a.trim * b.trim) (a * b) := by
    intro k
    rw [mul_coeff, mul_coeff]
    apply Finset.sum_congr rfl
    intro i _
    rw [Trim.coeff_eq_coeff, Trim.coeff_eq_coeff]
  have h := Trim.eq_of_equiv hequiv
  rw [mul_is_trimmed, mul_is_trimmed] at h
  exact h

/-- `powBySq` agrees with `pow` (repeated squaring = repeated multiplication).

`powBySq` accumulates intermediate squarings with the untrimmed `mulRaw` and trims
once at the end, so the proof bridges through `mul_trim_eq_mul` to relate each
`mulRaw` step back to the spec `pow`. -/
theorem powBySq_eq_pow (p : CPolynomial.Raw R) : ∀ n : ℕ, powBySq p n = p ^ n
  | 0 => by
    show (powBySqUntrimmed p 0).trim = p ^ 0
    unfold powBySqUntrimmed
    rw [pow_zero]
    exact Trim.push_trim #[] 1 one_ne_zero
  | n + 1 => by
    show (powBySqUntrimmed p (n + 1)).trim = p ^ (n + 1)
    have ih : (powBySqUntrimmed p ((n + 1) / 2)).trim = p ^ ((n + 1) / 2) :=
      powBySq_eq_pow p ((n + 1) / 2)
    unfold powBySqUntrimmed
    try rw [WellFounded.Nat.fix_eq]
    try simp only [← powBySqUntrimmed.eq_1]
    -- The recursive call also gets unfolded to a `match`; refold it via `ih`
    -- before resolving the if-branch. We use that `(mulRaw a b).trim = a * b`
    -- definitionally, then `mul_trim_eq_mul` to swap inputs for their trims.
    by_cases heven : (n + 1) % 2 = 0
    · simp only [heven, ↓reduceIte, ↓reduceDIte]
      -- Goal: (mulRaw (powBySqUntrimmed p ((n+1)/2)) (powBySqUntrimmed p ((n+1)/2))).trim = p^(n+1)
      -- (mulRaw a b).trim is definitionally `a * b` (def of `mul`).
      show (powBySqUntrimmed p ((n + 1) / 2)) *
        (powBySqUntrimmed p ((n + 1) / 2)) = p ^ (n + 1)
      rw [← mul_trim_eq_mul, ih, ← pow_add]
      congr 1; omega
    · simp only [heven, ↓reduceIte, ↓reduceDIte]
      show p * (mulRaw (powBySqUntrimmed p ((n + 1) / 2))
        (powBySqUntrimmed p ((n + 1) / 2))) = p ^ (n + 1)
      rw [← mul_trim_eq_mul p (mulRaw _ _)]
      show p.trim * ((powBySqUntrimmed p ((n + 1) / 2)) *
        (powBySqUntrimmed p ((n + 1) / 2))) = p ^ (n + 1)
      rw [← mul_trim_eq_mul (powBySqUntrimmed p ((n + 1) / 2))
        (powBySqUntrimmed p ((n + 1) / 2)), ih, ← pow_add]
      -- p.trim * p ^ k = p ^ (k + 1) for the odd case
      rw [show p.trim * p ^ ((n + 1) / 2 + (n + 1) / 2) =
            p * p ^ ((n + 1) / 2 + (n + 1) / 2) by
        conv_lhs => rw [← pow_is_trimmed p ((n + 1) / 2 + (n + 1) / 2)]
        exact mul_trim_eq_mul _ _]
      rw [← pow_succ]
      congr 1; omega
termination_by n => n
decreasing_by omega

end RepeatedSquaring

end CPolynomial.Raw

end CompPoly
end
end

-- Module 98/1686: CompPoly.Univariate.Basic
/-
Copyright (c) 2025 CompPoly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Gregor Mitscha-Baude, Derek Sorensen, Desmond Coles, Valerii Huhnin
-/
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
  # Computable Univariate Polynomials

  This file defines `CPolynomial R`, the type of canonical univariate polynomials.
  Canonicality is tracked semantically by requiring the last stored coefficient, when present,
  to be nonzero.

  This provides a unique representation for each polynomial, enabling stronger extensionality
  properties compared to the raw `CPolynomial.Raw` type.
-/

public section
namespace CompPoly

open CPolynomial.Raw

variable {R : Type*}

/-- Computable univariate polynomials are represented canonically with no trailing zeros.

  A polynomial `p : CPolynomial.Raw R` is canonical if its last stored coefficient is nonzero
  whenever the underlying array is nonempty. This gives an instance-stable carrier while keeping
  the raw normalization algorithms available separately.

  `Raw.mul` defers trimming to the end of its convolution fold (it accumulates with the
  untrimmed `Raw.mulRaw` and trims once). `Raw.powBySq` likewise routes through an
  untrimmed `powBySqUntrimmed` and trims once at the top of the repeated-squaring
  recursion. `CPolynomial.divX` skips trimming entirely: the input is canonical and
  `extract 1 size` only strips from the front, so the leading coefficient (when present)
  is preserved and the result is already canonical. The division wrappers (`divByMonic`,
  `modByMonic`, `modByMonicRemainderOnly`, `modByMonicByReversal`, `div`, `mod`) likewise
  skip the redundant post-trim: each underlying `Raw` algorithm bottoms out in operations
  (`Raw.add`, `Raw.sub`, `subScaledShift`) that already trim. `CLagrange.basis` folds the
  `s.erase i` factors with the untrimmed `Raw.mulRaw` via `Quotient.liftOn` on the
  underlying multiset and trims once at the end, and `CLagrange.interpolate` does the
  analogous deferred-trim sum via `Raw.addRaw`/`Raw.mulRaw`.
  Remaining opportunities to trim only at the end of an iterative computation:
  the `Array.foldl` accumulator in `Bivariate/ToPoly.lean` (`toPoly_foldl_zipIdx_eq_sum`),
  and the two `ExtTreeMap.foldl` monomial accumulators in `Multivariate/Operations.lean`.
  The NTT `butterflyStage` in `Univariate/NTT/Transform.lean` is not on this list: it
  operates on a scalar coefficient `Array R` and never calls `trim`.
-/
@[expose, implicit_reducible]
def CPolynomial (R : Type*) [Zero R] := { p : CPolynomial.Raw R // IsCanonical p }

namespace CPolynomial

section ZeroOnly

/-- Extensionality for canonical polynomials. -/
@[ext] theorem ext [Zero R] {p q : CPolynomial R} (h : p.val = q.val) : p = q := by
  exact Subtype.ext h

/-- Canonical polynomials coerce to raw polynomials. -/
instance [Zero R] : Coe (CPolynomial R) (CPolynomial.Raw R) where coe := Subtype.val

/-- The zero polynomial is canonical without any normalization assumptions. -/
instance [Zero R] : Zero (CPolynomial R) := ⟨⟨#[], Trim.isCanonical_empty⟩⟩

/-- `CPolynomial R` has `BEq` when `R` does, comparing the underlying coefficient arrays. -/
instance (R : Type*) [Zero R] [BEq R] : BEq (CPolynomial R) where
  beq p q := p.val == q.val

/-- `CPolynomial R` has `LawfulBEq` when `R` does: `p == q` iff `p = q`. -/
protected instance (R : Type*) [Zero R] [BEq R] [LawfulBEq R] : LawfulBEq (CPolynomial R) where
  rfl := by
    have h_raw : ∀ (a : CPolynomial.Raw R), a == a ↔ a = a := by
      aesop
    convert h_raw _
    swap
    exact #[]
    simp +decide [ BEq.beq ]
  eq_of_beq h := Subtype.ext (LawfulBEq.eq_of_beq h)

/-- `CPolynomial R` has `DecidableEq` when `R` does, via the underlying `Array R` representation. -/
instance (R : Type*) [Zero R] [DecidableEq R] : DecidableEq (CPolynomial R) :=
  @Subtype.instDecidableEq
    (CPolynomial.Raw R)
    (fun p => IsCanonical p)
    inferInstance

end ZeroOnly

section Operations

/-- Canonical computable polynomials are trim-stable. -/
@[simp] theorem trim_eq [Zero R] [BEq R] [LawfulBEq R] (p : CPolynomial R) : p.val.trim = p.val :=
  Trim.trim_eq_of_isCanonical p.property

/-- Addition of canonical polynomials (result is canonical). -/
instance [Semiring R] [BEq R] [LawfulBEq R] : Add (CPolynomial R) where
  add p q := ⟨p.val + q.val,
    Trim.isCanonical_of_trim_eq (Raw.add_is_trimmed p.val q.val)⟩

protected theorem add_comm [Semiring R] [BEq R] [LawfulBEq R]
    (p q : CPolynomial R) : p + q = q + p := by
  apply CPolynomial.ext
  change p.val + q.val = q.val + p.val
  exact Raw.add_comm p.val q.val

protected theorem add_assoc [Semiring R] [BEq R] [LawfulBEq R]
    (p q r : CPolynomial R) : p + q + r = p + (q + r) := by
  apply CPolynomial.ext
  change p.val + q.val + r.val = p.val + (q.val + r.val)
  exact Raw.add_assoc p.val q.val r.val

protected theorem zero_add [Semiring R] [BEq R] [LawfulBEq R] (p : CPolynomial R) : 0 + p = p := by
  apply CPolynomial.ext
  change (#[] : CPolynomial.Raw R) + p.val = p.val
  exact Raw.zero_add p.val (trim_eq p)

protected theorem add_zero [Semiring R] [BEq R] [LawfulBEq R] (p : CPolynomial R) : p + 0 = p := by
  apply CPolynomial.ext
  change p.val + (#[] : CPolynomial.Raw R) = p.val
  exact Raw.add_zero p.val (trim_eq p)

/-- Scalar multiplication by a natural number (result is canonical). -/
def nsmul [Semiring R] [BEq R] [LawfulBEq R] (n : ℕ) (p : CPolynomial R) : CPolynomial R :=
  ⟨Raw.nsmul n p.val,
    Trim.isCanonical_of_trim_eq (by
      simpa [Raw.nsmul] using Trim.trim_twice (Raw.nsmulRaw n p.val))⟩

protected theorem nsmul_zero [Semiring R] [BEq R] [LawfulBEq R]
    (p : CPolynomial R) : nsmul 0 p = 0 := by
  apply CPolynomial.ext
  change Raw.nsmul 0 p.val = (#[] : CPolynomial.Raw R)
  exact Raw.nsmul_zero p.val

theorem nsmul_succ [Semiring R] [BEq R] [LawfulBEq R]
    (n : ℕ) (p : CPolynomial R) : nsmul (n + 1) p = nsmul n p + p := by
  apply CPolynomial.ext
  change Raw.nsmul (n + 1) p.val = Raw.nsmul n p.val + p.val
  exact Raw.nsmul_succ n (p := p.val)

/-- Multiplication of canonical polynomials.

  The product of two canonical polynomials is canonical because multiplication
  preserves the "no trailing zeros" property.
-/
instance [Semiring R] [BEq R] [LawfulBEq R] : Mul (CPolynomial R) where
  mul p q :=
    ⟨p.val * q.val, Trim.isCanonical_of_trim_eq (mul_is_trimmed p.val q.val)⟩

lemma one_is_trimmed [Semiring R] [BEq R] [LawfulBEq R] [Nontrivial R] :
    (1 : CPolynomial.Raw R).trim = 1 :=
  Trim.push_trim #[] 1 one_ne_zero

/-- The constant polynomial 1 is canonical, and is the Unit for multiplication.

  This is `#[1]`, which has no trailing zeros.

  This proof does not work without the assumption that R is non-trivial.
-/
instance [Semiring R] [BEq R] [LawfulBEq R] [Nontrivial R] : One (CPolynomial R) where
  one := ⟨Raw.C 1, Trim.isCanonical_of_trim_eq one_is_trimmed⟩

/-- The coefficient of `X^i` in the polynomial. Returns `0` if `i` is out of bounds. -/
@[reducible]
def coeff [Zero R] (p : CPolynomial R) (i : ℕ) : R := p.val.coeff i

/-- Build a canonical polynomial from a dense coefficient array. -/
def ofArray [Zero R] [BEq R] [LawfulBEq R]
    (coeffs : Array R) : CPolynomial R :=
  let raw : CPolynomial.Raw R := coeffs
  ⟨raw.trim, Trim.isCanonical_trim raw⟩

/-- Coefficients of `ofArray` are exactly the source array entries, with zero default. -/
theorem coeff_ofArray [Zero R] [BEq R] [LawfulBEq R]
    (coeffs : Array R) (i : Nat) :
    (CPolynomial.ofArray coeffs).coeff i = coeffs.getD i 0 := by
  unfold CPolynomial.coeff CPolynomial.ofArray
  rw [CPolynomial.Raw.Trim.coeff_eq_coeff]

/-- The constant polynomial `C r`. -/
def C [Zero R] [BEq R] [LawfulBEq R] (r : R) : CPolynomial R :=
  ⟨(Raw.C r).trim, Trim.isCanonical_trim (Raw.C r)⟩

/-- The variable `X`. -/
def X [Semiring R] [BEq R] [LawfulBEq R] [Nontrivial R] : CPolynomial R :=
  ⟨Raw.X, Trim.isCanonical_of_trim_eq X_canonical⟩

/-- Construct a canonical monomial `c * X^n` as a `CPolynomial R`.

  The result is canonical (no trailing zeros) when `c ≠ 0`.
  For example, `monomial 2 3` represents `3 * X^2`.

  Note: If `c = 0`, this returns `0` (the zero polynomial).
-/
def monomial [Semiring R] [BEq R] [LawfulBEq R] [DecidableEq R]
    (n : ℕ) (c : R) : CPolynomial R :=
  ⟨Raw.monomial n c, Trim.isCanonical_of_trim_eq (Raw.monomial_canonical n c)⟩

/-- Return the degree of a `CPolynomial`. -/
def degree [Zero R] (p : CPolynomial R) : WithBot ℕ :=
  match p.val.size with
  | 0 => ⊥
  | .succ n => n

/-- Natural number degree of a canonical polynomial.

  Returns the degree as a natural number. For the zero polynomial, returns `0`.
  This matches Mathlib's `Polynomial.natDegree` API.
-/
def natDegree [Zero R] (p : CPolynomial R) : ℕ :=
  match p.val.size with
  | 0 => 0
  | .succ n => n

/-- Return the leading coefficient of a `CPolynomial` as the last coefficient
of the trimmed array, or `0` if the trimmed array is empty. -/
def leadingCoeff [Zero R] (p : CPolynomial R) : R := p.val.getLastD 0

/-- Evaluate a polynomial at a point. -/
def eval [Semiring R] (x : R) (p : CPolynomial R) : R :=
  p.val.zipIdx.foldl (fun acc ⟨a, i⟩ => acc + a * x ^ i) 0

/-- Evaluate at `x : S` via a ring hom
`f : R →+* S`; `eval₂ f x p = f(a₀) + f(a₁)*x + f(a₂)*x² + ...`. -/
def eval₂ {S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (x : S) (p : CPolynomial R) : S :=
  p.val.zipIdx.foldl (fun acc ⟨a, i⟩ => acc + f a * x ^ i) 0

/-- Evaluate at `x : S` via a ring hom using Horner's method. -/
@[inline, specialize]
def eval₂Horner {S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (x : S) (p : CPolynomial R) : S :=
  p.val.eval₂Horner f x

/-- Horner evaluation agrees with the sum-of-powers evaluation. -/
theorem eval₂_horner_eq_eval₂ {S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (x : S) (p : CPolynomial R) :
    eval₂Horner f x p = eval₂ f x p :=
  CPolynomial.Raw.eval₂Horner_eq_eval₂ f x p.val

/-- The support of a polynomial: indices with nonzero coefficients. -/
def support [Zero R] [BEq R] (p : CPolynomial R) : Finset ℕ :=
  (Finset.range p.val.size).filter (fun i => p.val.coeff i != 0)

/-- Number of coefficients (length of the underlying array). -/
def size [Zero R] (p : CPolynomial R) : ℕ := p.val.size

/-- Upper bound on degree: `size - 1` if non-empty, `⊥` if empty. -/
def degreeBound [Zero R] (p : CPolynomial R) : WithBot Nat := p.degree

/-- Check if a `CPolynomial` is monic, i.e. its leading coefficient is 1. -/
def monic [Zero R] [One R] [BEq R] (p : CPolynomial R) : Bool := p.leadingCoeff == 1

/-- The polynomial with the constant term removed; `coeff (divX p) i = coeff p (i + 1)`.

  No post-extract trim is needed: since `p` is canonical, its last entry is nonzero, and
  `extract 1 p.val.size` strips only from the front, so the result is already canonical
  (vacuously when `p.val.size ≤ 1`). -/
def divX [Zero R] (p : CPolynomial R) : CPolynomial R :=
  ⟨p.val.extract 1 p.val.size, by
    intro hq
    have hsize_eq : (p.val.extract 1 p.val.size).size = p.val.size - 1 := by
      simp [Array.size_extract]
    have hp_pos : 0 < p.val.size := by
      rw [hsize_eq] at hq; omega
    have h_last_eq :
        (p.val.extract 1 p.val.size).getLast hq = p.val.getLast hp_pos := by
      show (p.val.extract 1 p.val.size)[(p.val.extract 1 p.val.size).size - 1]
        = p.val[p.val.size - 1]
      rw [Array.getElem_extract]
      congr 1
      rw [hsize_eq]; omega
    rw [h_last_eq]
    exact p.property hp_pos⟩

/-- Coefficient of the constant polynomial `C r`. -/
lemma coeff_C [Zero R] [BEq R] [LawfulBEq R] (r : R) (i : ℕ) :
    coeff (C r) i = if i = 0 then r else 0 := by
  unfold coeff C
  rw [Trim.coeff_eq_coeff]
  unfold Raw.C Raw.coeff
  split_ifs with h <;> simp [h]

/-- Coefficient of the variable `X`. -/
lemma coeff_X [Semiring R] [BEq R] [LawfulBEq R] [Nontrivial R] (i : ℕ) :
    coeff X i = if i = 1 then 1 else 0 := by
  unfold coeff X Raw.X Raw.coeff
  rcases i with (_ | _ | i) <;> rfl

/-- Coefficient of the zero polynomial. -/
@[simp]
lemma coeff_zero [Zero R] (i : ℕ) : coeff (0 : CPolynomial R) i = 0 := by
  change (#[].getD i 0) = 0
  simp

/-- Coefficient of the constant polynomial `1`. -/
lemma coeff_one [Semiring R] [BEq R] [LawfulBEq R] [Nontrivial R] (i : ℕ) :
    coeff (1 : CPolynomial R) i = if i = 0 then 1 else 0 := by
  change Raw.coeff (1 : CPolynomial.Raw R) i = if i = 0 then 1 else 0
  exact Raw.coeff_one (R := R) i

/-- Coefficient of a sum. -/
lemma coeff_add [Semiring R] [BEq R] [LawfulBEq R]
    (p q : CPolynomial R) (i : ℕ) : coeff (p + q) i = coeff p i + coeff q i := by
  unfold coeff; exact Raw.add_coeff_trimmed p.val q.val i

/-- Coefficient of a monomial. -/
lemma coeff_monomial [Semiring R] [BEq R] [LawfulBEq R] [DecidableEq R]
    (n i : ℕ) (c : R) :
    coeff (monomial n c) i = if i = n then c else 0 := by
  unfold coeff monomial; rw [Raw.coeff_monomial]; simp only [eq_comm]

/-- Coefficient of a product (convolution sum). -/
lemma coeff_mul [Semiring R] [BEq R] [LawfulBEq R]
    (p q : CPolynomial R) (k : ℕ) :
    coeff (p * q) k = (Finset.range (k + 1)).sum (fun i => coeff p i * coeff q (k - i)) := by
  unfold coeff; exact Raw.mul_coeff p.val q.val k

/-- Two polynomials are equal iff they have the same coefficients. -/
theorem eq_iff_coeff [Zero R] [BEq R] [LawfulBEq R] {p q : CPolynomial R} :
    p = q ↔ ∀ i, coeff p i = coeff q i := by
  constructor
  · intro h i; rw [h]
  · intro h; apply ext; exact Trim.isCanonical_ext p.property q.property (fun i => h i)

/-- An index is in the support iff the coefficient there is nonzero. -/
lemma mem_support_iff [Zero R] [BEq R] [LawfulBEq R] (p : CPolynomial R) (i : ℕ) :
    i ∈ p.support ↔ coeff p i ≠ 0 := by
  unfold support coeff
  rw [Finset.mem_filter]
  constructor
  · intro ⟨hi, h⟩; rwa [bne_iff_ne] at h
  · intro h; constructor
    · by_contra hle
      have hge : p.val.size ≤ i := by rwa [Finset.mem_range, not_lt] at hle
      rw [Raw.coeff, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hge, Option.getD_none]
        at h
      exact h rfl
    · exact bne_iff_ne.mpr h

/-- The support of the sum of two polynomials is a subset of the union of their supports. -/
theorem support_add_subset [Semiring R] [DecidableEq R]
    [BEq R] [LawfulBEq R] (p q : CPolynomial R) : (p + q).support ⊆ p.support ∪ q.support := by
    intro i hi
    rw [mem_support_iff, coeff_add] at hi
    rw [Finset.mem_union, mem_support_iff, mem_support_iff]
    exact not_and_or.mp fun ⟨h1, h2⟩ => hi (by rw [h1, h2]; simp)

lemma coeff_C_mul [Semiring R] [BEq R] [LawfulBEq R] [Nontrivial R]
    (p : CPolynomial R) (c : R) :
    ∀ i, coeff ((C c) * p) i = c * (coeff p i) := by
  intros i
  rw [coeff_mul, Finset.sum_eq_single 0]
  · simp only [coeff_C, ↓reduceIte, tsub_zero]
  · intros b _ h
    simp only [coeff_C, ↓reduceIte, h, NonUnitalNonAssocSemiring.zero_mul]
  · simp

/-- Lemmas on coefficients and multiplication by `X`. -/
lemma coeff_X_mul_succ [Semiring R] [BEq R] [LawfulBEq R] [Nontrivial R]
    (p : CPolynomial R) (n : ℕ) :
    coeff (X * p) (n + 1) = coeff p n := by
  unfold coeff
  change ((X.val * p.val).coeff (n + 1) = p.val.coeff n)
  rw [Raw.mul_coeff]
  simp only [X]
  have hmem : (1 : ℕ) ∈ Finset.range (n + 1 + 1) := by simp
  have hsum :
      (Finset.range (n + 1 + 1)).sum (fun i => Raw.X.coeff i * p.val.coeff (n + 1 - i)) =
        Raw.X.coeff 1 * p.val.coeff (n + 1 - 1) := by
    refine Finset.sum_eq_single_of_mem (a := 1) hmem ?_
    intro i hi hne
    rw [Raw.coeff_X (R := R) i]
    simp [hne]
  rw [hsum]
  have hn : n + 1 - 1 = n := by omega
  rw [hn, Raw.coeff_X (R := R) 1]
  simp

lemma coeff_X_mul_zero [Semiring R] [BEq R] [LawfulBEq R] [Nontrivial R]
    (p : CPolynomial R) : coeff (X * p) 0 = 0 := by
  unfold coeff
  change ((Raw.X * p.val) : Raw R).coeff 0 = 0
  rw [Raw.mul_coeff]
  -- (Finset.range 1).sum ... reduces to the single term at 0
  simp [Raw.X]

theorem coeff_mul_X_succ [Semiring R] [BEq R] [LawfulBEq R] [Nontrivial R]
    (p : CPolynomial R) (n : ℕ) :
    coeff (p * X) (n + 1) = coeff p n := by
  unfold coeff
  change ((p.val * X.val).coeff (n + 1) = p.val.coeff n)
  rw [Raw.mul_coeff]
  simp only [X]
  have hmem : n ∈ Finset.range (n + 1 + 1) := by
    simp [Finset.mem_range]
  have hsum :
      (Finset.range (n + 1 + 1)).sum (fun i => p.val.coeff i * Raw.X.coeff (n + 1 - i)) =
        p.val.coeff n * Raw.X.coeff (n + 1 - n) := by
    refine Finset.sum_eq_single_of_mem (a := n) hmem ?_
    intro i hi hne
    have hsub : n + 1 - i ≠ 1 := by
      intro h
      have : i = n := by
        omega
      exact hne this
    rw [Raw.coeff_X (R := R) (n + 1 - i)]
    simp [hsub]
  rw [hsum]
  have hn : n + 1 - n = 1 := by
    omega
  rw [hn, Raw.coeff_X (R := R) 1]
  simp

theorem coeff_mul_X_zero [Semiring R] [BEq R] [LawfulBEq R] [Nontrivial R]
    (p : CPolynomial R) : coeff (p * X) 0 = 0 := by
  rw [coeff_mul]
  simp [X, Raw.X]

lemma coeff_extract_succ [Zero R] (a : CPolynomial.Raw R) (i : ℕ) :
    Raw.coeff (a.extract 1 a.size) i = Raw.coeff a (i + 1) := by
  simp [Raw.coeff, Array.getElem?_extract]
  by_cases h : i < a.size - 1
  · have h1 : 1 + i = i + 1 := by omega
    simp [h, h1]
  · have hge : a.size ≤ i + 1 := by omega
    simp [h, Array.getElem?_eq_none (xs := a) (i := i + 1) hge]

lemma coeff_divX [Zero R] (p : CPolynomial R) (i : ℕ) :
    coeff (divX p) i = coeff p (i + 1) :=
  coeff_extract_succ (a := (↑p : CPolynomial.Raw R)) (i := i)

lemma X_mul_divX_add [Semiring R] [BEq R] [LawfulBEq R] [Nontrivial R]
    (p : CPolynomial R) : p = X * divX p + C (coeff p 0) := by
  apply CPolynomial.ext
  rw [CPolynomial.add_comm]
  refine Trim.isCanonical_ext (p := p.val)
      (q := (C (coeff p 0) + X * divX p).val) ?_ ?_ ?_
  · exact p.property
  · exact (C (coeff p 0) + X * divX p).property
  · intro k
    change coeff p k = coeff (C (coeff p 0) + X * divX p) k
    cases k with
    | zero =>
        rw [coeff_add (p := C (coeff p 0)) (q := X * divX p) (i := 0)]
        have hC0 : coeff (C (coeff p 0)) 0 = coeff p 0 := by
          simpa using (coeff_C (R := R) (r := coeff p 0) (i := 0))
        have hX0 : coeff (X * divX p) 0 = 0 := by
          simpa using (coeff_X_mul_zero (R := R) (p := divX p))
        rw [hC0, hX0]
        rw [_root_.add_zero]
    | succ n =>
        rw [coeff_add (p := C (coeff p 0)) (q := X * divX p) (i := n + 1)]
        have hCsucc : coeff (C (coeff p 0)) (n + 1) = 0 := by
          simpa [Nat.succ_ne_zero n] using
            (coeff_C (R := R) (r := coeff p 0) (i := n + 1))
        have hXsucc : coeff (X * divX p) (n + 1) = coeff (divX p) n := by
          simpa using (coeff_X_mul_succ (R := R) (p := divX p) (n := n))
        have hdivX : coeff (divX p) n = coeff p (n + 1) := by
          simpa using (coeff_divX (p := p) (i := n))
        rw [hCsucc, hXsucc, hdivX]
        rw [_root_.zero_add]

theorem divX_mul_X_add [Semiring R] [BEq R] [LawfulBEq R] [Nontrivial R]
    (p : CPolynomial R) : divX p * X + C (p.coeff 0) = p := by
  classical
  rw [eq_iff_coeff]
  intro k
  cases k with
  | zero =>
      rw [coeff_add (p := divX p * X) (q := C (p.coeff 0)) (i := 0)]
      rw [coeff_mul_X_zero (p := divX p)]
      rw [coeff_C (R := R) (r := p.coeff 0) (i := 0)]
      simp
  | succ n =>
      rw [coeff_add (p := divX p * X) (q := C (p.coeff 0)) (i := n + 1)]
      rw [coeff_mul_X_succ (p := divX p) (n := n)]
      rw [coeff_C (R := R) (r := p.coeff 0) (i := n + 1)]
      have hne : n + 1 ≠ 0 := by
        exact Nat.succ_ne_zero n
      simp only [Array.getD_eq_getD_getElem?, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceIte]
      rw [_root_.add_zero]
      simpa using (coeff_divX (p := p) (i := n))

lemma divX_size_lt [Zero R] (p : CPolynomial R) (hp : p.val.size > 0) :
    (divX p).val.size < p.val.size := by
  show (p.val.extract 1 p.val.size).size < p.val.size
  rw [show (p.val.extract 1 p.val.size).size = p.val.size - 1 by
    simp only [Array.size_extract, min_self]]
  exact Nat.pred_lt_self hp

/-- Induction principle for polynomials (mirrors mathlib's `Polynomial.induction_on`). -/
theorem induction_on [Semiring R] [BEq R] [LawfulBEq R] [Nontrivial R]
    {P : CPolynomial R → Prop} (p : CPolynomial R)
    (h0 : P 0) (hC : ∀ a, P (C a)) (hadd : ∀ p q, P p → P q → P (p + q))
    (hX : ∀ p, P p → P (X * p)) : P p := by
  -- Strong induction on the size of the underlying coefficient array
  refine
    (Nat.strong_induction_on
        (motive := fun n : ℕ => ∀ p : CPolynomial R, p.val.size = n → P p)
        (p.val.size) ?_) p rfl
  intro n ih p hn
  cases n with
  | zero =>
      have hval : p.val = (#[] : CPolynomial.Raw R) := by
        exact Array.eq_empty_of_size_eq_zero (by simpa using hn)
      have hp0 : p = (0 : CPolynomial R) := by
        apply CPolynomial.ext
        change p.val = (#[] : CPolynomial.Raw R)
        exact hval
      simpa [hp0] using h0
  | succ n =>
      have hp_pos : p.val.size > 0 := by
        simp [hn]
      have hdivX_lt : (divX p).val.size < Nat.succ n := by
        have ht := divX_size_lt (p := p) hp_pos
        simpa [hn] using ht
      have hdivX : P (divX p) := ih (divX p).val.size hdivX_lt (divX p) rfl
      have hXt : P (X * divX p) := hX (divX p) hdivX
      have hC0 : P (C (coeff p 0)) := hC (coeff p 0)
      have hsum : P (C (coeff p 0) + X * divX p) := hadd _ _ hC0 hXt
      -- Rewrite using Horner decomposition
      rw [X_mul_divX_add (p := p), CPolynomial.add_comm]
      exact hsum

lemma degree_eq_support_max_aux_mem_support [Zero R] [BEq R] [LawfulBEq R]
    (p : CPolynomial R) {k : Fin p.val.size}
    (hk : p.val.lastNonzero = some k) : k.val ∈ p.support := by
  unfold CPolynomial.support
  rcases k with ⟨k, hklt⟩
  refine (Finset.mem_filter).2 ?_
  refine ⟨?_, ?_⟩
  · exact Finset.mem_range.2 hklt
  · have hnonzeroFin : p.val[(⟨k, hklt⟩ : Fin p.val.size)] ≠ (0 : R) := by
        simpa using (Trim.lastNonzero_spec (p := p.val) (k := ⟨k, hklt⟩) hk).1
    have hnonzero : p.val[k]'hklt ≠ (0 : R) := by
      simpa using hnonzeroFin
    have hcoeff_ne : p.val.coeff k ≠ (0 : R) := by
      have hcoeff : p.val.coeff k = p.val[k]'hklt := by
        simpa using (Trim.coeff_eq_getElem (p := p.val) (i := k) hklt)
      simpa [hcoeff] using hnonzero
    exact bne_iff_ne.mpr hcoeff_ne

/-- When `p ≠ 0`, `degree p` equals `natDegree p` (as `WithBot ℕ`). -/
theorem degree_eq_natDegree [Zero R] (p : CPolynomial R) (hp : p ≠ 0) :
    p.degree = p.natDegree := by
  cases hs : p.val.size with
  | zero =>
      have hval : p.val = (#[] : CPolynomial.Raw R) := Array.eq_empty_of_size_eq_zero hs
      apply (hp ?_).elim
      apply CPolynomial.ext
      change p.val = (#[] : CPolynomial.Raw R)
      exact hval
  | succ n =>
      have hdeg : p.degree = n := by simp [CPolynomial.degree, hs]
      have hnat : p.natDegree = n := by simp [CPolynomial.natDegree, hs]
      rw [hdeg, hnat]

/-- Lemma for computing the degree of 0 in proofs. -/
lemma degree_zero [Zero R] : degree (0 : CPolynomial R) = ⊥ := by
  rfl

/-- The natural degree is the maximum element of the support. -/
theorem natDegree_eq_support_sup [Zero R] [BEq R] [LawfulBEq R] (p : CPolynomial R) :
    p.natDegree = p.support.sup (fun n => n) := by
  cases hs : p.val.size with
  | zero =>
      have hval : p.val = (#[] : CPolynomial.Raw R) := Array.eq_empty_of_size_eq_zero hs
      rw [CPolynomial.natDegree, CPolynomial.support, hval]
      rfl
  | succ n =>
      have hp : p.val.size > 0 := by simp [hs]
      have hp' : n < p.val.size := by
        simp [hs]
      have hnat : p.natDegree = n := by
        simp [CPolynomial.natDegree, hs]
      have hlast :
          p.val.lastNonzero = some ⟨n, hp'⟩ := by
        simpa [hs] using (Trim.canonical_nonempty_iff (p := p.val) hp).mp (trim_eq p)
      have hspec := Trim.lastNonzero_spec (p := p.val) (k := ⟨n, hp'⟩) hlast
      have hn_mem : n ∈ p.support := by
        exact degree_eq_support_max_aux_mem_support (p := p) hlast
      have hle : ∀ m, m ∈ p.support → m ≤ n := by
        intro m hm
        have hm_lt : m < p.val.size := (Finset.mem_filter.mp hm).1 |> Finset.mem_range.mp
        by_cases hmn : m ≤ n
        · exact hmn
        · have hm_gt : m > n := Nat.lt_of_not_ge hmn
          have hm_zero : p.val[m] = 0 := hspec.2 m hm_lt hm_gt
          have hm_nonzero : p.val.coeff m ≠ 0 := (CPolynomial.mem_support_iff p m).mp hm
          have hcoeff : p.val.coeff m = p.val[m] := by
            simpa using (Trim.coeff_eq_getElem (p := p.val) (i := m) hm_lt)
          exact (hm_nonzero (hcoeff.trans hm_zero)).elim
      rw [hnat]
      apply le_antisymm
      · simpa using (Finset.le_sup (f := fun m => m) hn_mem)
      · exact Finset.sup_le fun m hm => hle m hm

/-- If `coeff p i ≠ 0` then `i ≤ p.natDegree`. -/
theorem le_natDegree_of_ne_zero [Zero R] [BEq R] [LawfulBEq R]
    {p : CPolynomial R} {i : ℕ} (h : coeff p i ≠ 0) :
    i ≤ p.natDegree := by
  rw [natDegree_eq_support_sup]
  exact Finset.le_sup (f := fun n => n) ((mem_support_iff p i).mpr h)

/-- The natDegree of a sum is at most the max of the natDegrees. -/
theorem natDegree_add_le [Semiring R] [DecidableEq R]
    [BEq R] [LawfulBEq R] (p q : CPolynomial R) :
    (p + q).natDegree ≤ max p.natDegree q.natDegree := by
  rw [natDegree_eq_support_sup (p + q), natDegree_eq_support_sup p,
    natDegree_eq_support_sup q, ← Finset.sup_union]
  exact Finset.sup_mono (support_add_subset p q)

/-- The leading coefficient of a nonzero polynomial is nonzero. -/
lemma leadingCoeff_ne_zero [Zero R] [BEq R] [LawfulBEq R] {p : CPolynomial R} (h : p ≠ 0) :
    p.leadingCoeff ≠ 0 := by
  unfold leadingCoeff
  apply Or.resolve_left
   (Trim.isCanonical_iff_size_eq_zero_or_getLastD_ne_zero.mp p.property)
  intro hsize
  exact h (ext (Array.eq_empty_of_size_eq_zero hsize))

section Division

/-- Quotient of `p` by a monic polynomial `q`. Matches Mathlib's `Polynomial.divByMonic`. -/
def divByMonic [CommRing R] [BEq R] [LawfulBEq R] [Nontrivial R] (p q : CPolynomial R) :
    CPolynomial R :=
  ⟨Raw.divByMonic p.val q.val,
   Trim.isCanonical_of_trim_eq (Raw.divByMonic_canonical p.val q.val)⟩

/-- Remainder of `p` modulo a monic polynomial `q`. Matches Mathlib's `Polynomial.modByMonic`. -/
def modByMonic [CommRing R] [BEq R] [LawfulBEq R] [Nontrivial R] (p q : CPolynomial R) :
    CPolynomial R :=
  ⟨Raw.modByMonic p.val q.val,
   Trim.isCanonical_of_trim_eq
     (Raw.modByMonic_canonical (Trim.trim_eq_of_isCanonical p.property) q.val)⟩

/-- Remainder of `p` modulo a monic polynomial `q`, using a remainder-only implementation. -/
def modByMonicRemainderOnly [Field R] [BEq R] [LawfulBEq R]
    (p q : CPolynomial R) : CPolynomial R :=
  ⟨Raw.modByMonicRemainderOnly p.val q.val,
   Trim.isCanonical_of_trim_eq
     (Raw.modByMonicRemainderOnly_canonical (Trim.trim_eq_of_isCanonical p.property) q.val)⟩

/-- The remainder-only monic remainder agrees with the canonical monic remainder. -/
theorem modByMonicRemainderOnly_eq_modByMonic [Field R] [BEq R] [LawfulBEq R]
    (p q : CPolynomial R) : modByMonicRemainderOnly p q = modByMonic p q := by
  apply CPolynomial.ext
  simp [modByMonicRemainderOnly, modByMonic, Raw.modByMonicRemainderOnly_eq_modByMonic]

/-- Quotient of `p` by `q` (when `R` is a field). -/
def div [Field R] [BEq R] [LawfulBEq R] (p q : CPolynomial R) : CPolynomial R :=
  ⟨Raw.div p.val q.val, Trim.isCanonical_of_trim_eq (Raw.div_canonical p.val q.val)⟩

/-- Any `CPolynomial` divided by the zero polynomial gives the zero
polynomial. -/
@[simp]
protected theorem div_zero [Field R] [BEq R] [LawfulBEq R] (p : CPolynomial R) : p.div 0 = 0 := by
  apply Subtype.ext; show Raw.div p.val 0 = 0; unfold Raw.div
  rw [Raw.mul_zero, Raw.leadingCoeff_zero, inv_zero]
  rw [smul_eq_mul, Raw.C_mul_eq_smul_trim, Raw.smul_zero_trim]; rfl

/-- Remainder of `p` modulo `q` (when `R` is a field). -/
def mod [Field R] [BEq R] [LawfulBEq R] (p q : CPolynomial R) : CPolynomial R :=
  ⟨Raw.mod p.val q.val, Trim.isCanonical_of_trim_eq (Raw.mod_canonical p.val q.val)⟩

/-- Any `CPolynomial` modulo the zero polynomial gives the zero
polynomial. -/
@[simp]
theorem mod_zero [Field R] [BEq R] [LawfulBEq R] (p : CPolynomial R) : p.mod 0 = 0 := by
  apply Subtype.ext; show Raw.mod p.val 0 = 0; unfold Raw.mod
  rw [Raw.mul_zero, Raw.leadingCoeff_zero, inv_zero]
  rw [smul_eq_mul, Raw.C_mul_eq_smul_trim, Raw.smul_zero_trim]; rfl

instance [Field R] [BEq R] [LawfulBEq R] : Div (CPolynomial R) := ⟨div⟩

end Division

end Operations

section Semiring

protected lemma one_mul [Semiring R] [BEq R] [LawfulBEq R] [Nontrivial R]
    (p : CPolynomial R) : 1 * p = p := by
  apply Subtype.ext
  have : (1 * p : CPolynomial R) = (1: CPolynomial.Raw R) * p.val := rfl
  rw[this, one_mul_trim]
  exact trim_eq p

protected lemma mul_one [Semiring R] [BEq R] [LawfulBEq R] [Nontrivial R]
    (p : CPolynomial R) : p * 1 = p := by
  apply Subtype.ext
  have : (p * 1 : CPolynomial R) = p.val * (1: CPolynomial.Raw R) := rfl
  rw[this, mul_one_trim]
  exact trim_eq p

protected lemma mul_assoc [Semiring R] [BEq R] [LawfulBEq R]
    (p q r : CPolynomial R) : (p * q) * r = p * (q * r) := by
  apply Subtype.ext
  exact Raw.mul_assoc p.val q.val r.val

lemma zero_mul [Semiring R] [BEq R] [LawfulBEq R] (p : CPolynomial R) : 0 * p = 0 := by
  apply Subtype.ext
  exact Raw.zero_mul p.val

lemma mul_zero [Semiring R] [BEq R] [LawfulBEq R] (p : CPolynomial R) : p * 0 = 0 := by
  apply Subtype.ext
  exact Raw.mul_zero p.val

protected lemma mul_add [Semiring R] [BEq R] [LawfulBEq R]
    (p q r : CPolynomial R) : p * (q + r) = p * q + p * r := by
  apply Subtype.ext
  exact Raw.mul_add p.val q.val r.val

protected lemma add_mul [Semiring R] [BEq R] [LawfulBEq R]
    (p q r : CPolynomial R) : (p + q) * r = p * r + q * r := by
  apply Subtype.ext
  exact Raw.add_mul p.val q.val r.val

lemma pow_is_trimmed [Semiring R] [BEq R] [LawfulBEq R] [Nontrivial R]
    (p : CPolynomial.Raw R) (n : ℕ) : (p ^ n).trim = p ^ n := by
  induction' n with n ih generalizing p
  · change (Raw.C (1 : R)).trim = Raw.C (1 : R)
    exact one_is_trimmed
  · have h_exp : p ^ (n + 1) = p * p ^ n := by
      exact pow_succ p n
    rw [h_exp]
    exact mul_is_trimmed p (p ^ n)

lemma pow_succ_right [Semiring R] [BEq R] [LawfulBEq R] [Nontrivial R]
    (p : CPolynomial.Raw R) (n : ℕ) : p ^ (n + 1) = p ^ n * p := by
      convert pow_succ p n using 1;
      induction' n with n ih;
      · have h_pow_zero : p ^ 0 = 1 := by
          exact rfl
        rw [h_pow_zero, mul_one_trim, one_mul_trim];
      · simp_all +decide [Raw.pow_succ];
        convert Raw.mul_assoc p ( p ^ n ) p using 1;
        grind

/--
`CPolynomial R` forms a commutative monoid when `R` is a semiring.
-/
instance [Semiring R] [BEq R] [LawfulBEq R] : AddCommMonoid (CPolynomial R) where
  zero := 0
  add := (· + ·)
  add_assoc := CPolynomial.add_assoc
  add_comm := CPolynomial.add_comm
  zero_add := CPolynomial.zero_add
  add_zero := by intro p; exact CPolynomial.add_zero p
  nsmul := CPolynomial.nsmul
  nsmul_zero := CPolynomial.nsmul_zero
  nsmul_succ := CPolynomial.nsmul_succ

/-- `CPolynomial R` forms a semiring when `R` is a semiring.

  The semiring structure extends the `AddCommGroup` structure with multiplication.
  All operations preserve the canonical property (no trailing zeros).
-/
instance [Semiring R] [BEq R] [LawfulBEq R] [Nontrivial R] : Semiring (CPolynomial R) where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  add_assoc := CPolynomial.add_assoc
  zero_add := CPolynomial.zero_add
  add_zero := by intro p; exact CPolynomial.add_zero p
  add_comm := CPolynomial.add_comm
  zero_mul := by intro p; exact CPolynomial.zero_mul p
  mul_zero := by intro p; exact CPolynomial.mul_zero p
  mul_assoc := by intro p q r; exact CPolynomial.mul_assoc p q r
  one_mul := by intro p; exact CPolynomial.one_mul p
  mul_one := by intro p; exact CPolynomial.mul_one p
  left_distrib := by intro p q r; exact CPolynomial.mul_add p q r
  right_distrib := by intro p q r; exact CPolynomial.add_mul p q r
  nsmul := CPolynomial.nsmul
  nsmul_zero := CPolynomial.nsmul_zero
  nsmul_succ := CPolynomial.nsmul_succ
  npow n p := ⟨Raw.powBySq p.val n, by
    rw [Raw.powBySq_eq_pow]
    exact Trim.isCanonical_of_trim_eq
      (CPolynomial.pow_is_trimmed p.val n)⟩
  npow_zero := by
    intro x; apply Subtype.ext
    show Raw.powBySq x.val 0 = Raw.C 1
    rw [Raw.powBySq_eq_pow]; rfl
  npow_succ := by
    intro n p; apply Subtype.ext
    show Raw.powBySq p.val (n + 1) = (⟨Raw.powBySq p.val n, _⟩ * p).val
    simp only [Raw.powBySq_eq_pow]
    exact CPolynomial.pow_succ_right p.val n
  natCast_zero := by rfl
  natCast_succ := by intro n; rfl

/-- The underlying `Raw` value of `p ^ n` equals `p.val ^ n`
(using the Raw `Pow` instance). This bridges the optimized
`powBySq` used in the `Semiring` instance with the spec
`pow`. -/
lemma val_pow [Semiring R] [BEq R] [LawfulBEq R] [Nontrivial R]
    (p : CPolynomial R) (n : ℕ) : (p ^ n).val = p.val ^ n :=
  Raw.powBySq_eq_pow p.val n

/-- `C r * X^n = monomial n r` as canonical polynomials. -/
lemma C_mul_X_pow_eq_monomial [Semiring R] [BEq R] [LawfulBEq R] [DecidableEq R] [Nontrivial R]
    (r : R) (n : ℕ) :
    (C r : CPolynomial R) * X ^ n = monomial n r := by
  apply Subtype.ext
  -- Reduce to Raw-level equality via val_pow
  have hval : (C r * X ^ n : CPolynomial R).val =
      (Raw.C r).trim * (Raw.X : CPolynomial.Raw R) ^ n := by
    show (C r).val * (X ^ n : CPolynomial R).val = _
    rw [val_pow]; rfl
  rw [hval]
  show (Raw.C r).trim * Raw.X ^ n = Raw.monomial n r
  by_cases hr : r = 0
  · subst hr
    rw [show (Raw.C (0 : R)).trim = (0 : CPolynomial.Raw R) from Raw.trim_replicate_zero 1,
        Raw.zero_mul]
    simp [Raw.monomial]
  · rw [show (Raw.C r).trim = Raw.C r from Trim.canonical_iff.mpr fun hp ↦ hr,
        Raw.C_mul_eq_smul_trim, Raw.X_pow_eq_monomial_one]
    exact Raw.smul_monomial_one_trim n r

end Semiring

section CommSemiring

protected lemma mul_comm [CommSemiring R] [BEq R] [LawfulBEq R]
    (p q : CPolynomial R) : p * q = q * p := by
  apply Subtype.ext
  have dist_lhs : (p * q : CPolynomial R) = (p.val * q.val : CPolynomial.Raw R) := rfl
  have dist_rhs : (q * p : CPolynomial R) = (q.val * p.val : CPolynomial.Raw R) := rfl
  rw [dist_lhs, dist_rhs]
  exact Raw.mul_comm p.val q.val

/-- `CPolynomial R` forms a commutative semiring when `R` is a commutative semiring.

  Commutativity follows from the commutativity of multiplication in the base ring.
-/
instance [CommSemiring R] [BEq R] [LawfulBEq R] [Nontrivial R] : CommSemiring (CPolynomial R) where
  __ := (inferInstance : Semiring (CPolynomial R))
  mul_comm := by intro p q; exact CPolynomial.mul_comm p q

end CommSemiring

section Ring

instance [Ring R] [BEq R] [LawfulBEq R] : Neg (CPolynomial R) where
  neg p := ⟨-p.val, Trim.isCanonical_of_trim_eq (neg_trim p.val (trim_eq p))⟩

instance [Ring R] [BEq R] [LawfulBEq R] : Sub (CPolynomial R) where
  sub p q := p + -q

/-- Erase the coefficient at index `n` (same as `p` except `coeff n = 0`, then trimmed).

  Uses an in-place `Array.setIfInBounds` and avoids allocating a length-`n` monomial
  array plus the padding/zip passes of `sub`. -/
def erase [Zero R] [BEq R] [LawfulBEq R] (n : ℕ) (p : CPolynomial R) : CPolynomial R :=
  let arr : CPolynomial.Raw R := p.val.setIfInBounds n 0
  ⟨arr.trim, Trim.isCanonical_trim arr⟩

lemma coeff_neg [Ring R] [BEq R] [LawfulBEq R]
    (p : CPolynomial R) (i : ℕ) : coeff (-p) i = -coeff p i := by
  unfold coeff; exact Raw.neg_coeff p.val i

lemma coeff_sub [Ring R] [BEq R] [LawfulBEq R]
    (p q : CPolynomial R) (i : ℕ) : coeff (p - q) i = coeff p i - coeff q i := by
  unfold coeff; exact Raw.sub_coeff p.val q.val i

protected theorem neg_add_cancel [Ring R] [BEq R] [LawfulBEq R]
    (p : CPolynomial R) : -p + p = 0 := by
  apply Subtype.ext
  have dist_lhs : (-p + p).val  = ((-p).val + p.val) := rfl
  rw [dist_lhs]
  exact Raw.neg_add_cancel p.val

instance [Ring R] [BEq R] [LawfulBEq R] : AddCommGroup (CPolynomial R) where
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  sub := HSub.hSub
  add_assoc := CPolynomial.add_assoc
  zero_add := CPolynomial.zero_add
  add_zero := CPolynomial.add_zero
  add_comm := CPolynomial.add_comm
  neg_add_cancel := by intro a; exact CPolynomial.neg_add_cancel (p := a)
  nsmul := CPolynomial.nsmul
  nsmul_zero := CPolynomial.nsmul_zero
  nsmul_succ := CPolynomial.nsmul_succ
  sub_eq_add_neg := by intro a b; rfl
  zsmul := zsmulRec
  zsmul_zero' := by intro p; apply Subtype.ext; rfl
  zsmul_succ' := by intro n p; apply Subtype.ext; rfl
  zsmul_neg' := by intro n p; apply Subtype.ext; rfl

/-- `CPolynomial R` forms a ring when `R` is a ring.

  The ring structure extends the semiring structure with negation and subtraction.
  Most of the structure is already provided by the `Semiring` instance.
-/
instance [Ring R] [BEq R] [LawfulBEq R] [Nontrivial R] : Ring (CPolynomial R) where
  __ := (inferInstance : Semiring (CPolynomial R))
  __ := (inferInstance : AddCommGroup (CPolynomial R))
  intCast_ofNat := by intro n; apply Subtype.ext; rfl
  intCast_negSucc := by intro n; apply Subtype.ext; rfl

end Ring

section CommRing

/-- `CPolynomial R` forms a commutative ring when `R` is a commutative ring.

  This combines the `CommSemiring` and `Ring` structures.
-/
instance [CommRing R] [BEq R] [LawfulBEq R] [Nontrivial R] : CommRing (CPolynomial R) where
  __ := (inferInstance : Ring (CPolynomial R))
  __ := (inferInstance : CommSemiring (CPolynomial R))

end CommRing

section Module

-- The assumptions are required for `CPolynomial R` to be a module and are necessary downstream.

/-- Scalar multiplication for canonical polynomials: multiply each coefficient by `r`,
then trim to restore canonicity. -/
instance smul [Semiring R] [BEq R] [LawfulBEq R] : SMul R (CPolynomial R) where
  smul r p := ⟨(Raw.smul r p.val).trim, Trim.isCanonical_trim (Raw.smul r p.val)⟩

/-- Coefficient of a scalar multiple. -/
lemma coeff_smul [Semiring R] [BEq R] [LawfulBEq R]
    (r : R) (p : CPolynomial R) (i : ℕ) :
    coeff (r • p) i = r * coeff p i := by
  show (Raw.smul r p.val).trim.coeff i = r * p.val.coeff i
  rw [Trim.coeff_eq_coeff, Raw.smul_equiv]

/-- Scalar multiplication on 0 gives 0. -/
protected lemma smul_zero [Semiring R] [BEq R] [LawfulBEq R]
    (r : R) : r • (0 : CPolynomial R) = 0 := by
  rw [eq_iff_coeff]; intro i
  rw [coeff_smul, coeff_zero]; simp

/-- Helper lemma: Two CPolynomials are equal if
    the underlying Raw CPolynomials are trim equivalent. -/
lemma smul_eq_of_coeff_eq [Zero R] [BEq R] [LawfulBEq R] {p q : CPolynomial R}
    (h : Trim.equiv p.val q.val) : p = q := by
  apply CPolynomial.ext
  exact Trim.isCanonical_ext p.property q.property h

/-- Scalar multiplication distributes. -/
protected lemma smul_add [Semiring R] [BEq R] [LawfulBEq R]
    (r : R) (p q : CPolynomial R) :
    r • (p + q) = r • p + r • q := by
  apply smul_eq_of_coeff_eq; intro i
  show (Raw.smul r (p.val + q.val)).trim.coeff i =
    ((Raw.smul r p.val).trim + (Raw.smul r q.val).trim).coeff i
  rw [Trim.coeff_eq_coeff, smul_equiv, add_coeff_trimmed,
      add_coeff_trimmed, Trim.coeff_eq_coeff, Trim.coeff_eq_coeff,
      smul_equiv, smul_equiv]
  exact Distrib.left_distrib r (p.val.coeff i) (q.val.coeff i)

/-- Scalar multiplication distributes across scalar addition. -/
protected lemma add_smul [Semiring R] [BEq R] [LawfulBEq R]
    (r s : R) (p : CPolynomial R) :
    (r + s) • p = r • p + s • p := by
  rw [eq_iff_coeff]; intro i
  rw [coeff_smul, coeff_add, coeff_smul, coeff_smul]; grind

/-- Scalar multiplication by 0 gives 0. -/
protected lemma zero_smul [Semiring R] [BEq R] [LawfulBEq R]
    (p : CPolynomial R) : (0 : R) • p = 0 := by
  apply smul_eq_of_coeff_eq; intro i
  show (Raw.smul 0 p.val).trim.coeff i = (0 : Raw R).coeff i
  rw [Trim.coeff_eq_coeff, smul_equiv]
  exact MulZeroClass.zero_mul (p.val.coeff i)

/-- Scalar multiplication on p by 1 gives p. -/
protected lemma one_smul [Semiring R] [BEq R] [LawfulBEq R]
    (p : CPolynomial R) : (1 : R) • p = p := by
  rw [eq_iff_coeff]; intro i
  rw [coeff_smul, _root_.one_mul]

/-- Scalar multiplication is associative. -/
lemma mul_smul [Semiring R] [BEq R] [LawfulBEq R]
    (r s : R) (p : CPolynomial R) :
    (r * s) • p = r • (s • p) := by
  rw [eq_iff_coeff]; intro i
  rw [coeff_smul, coeff_smul, coeff_smul, _root_.mul_assoc]

/-- `CPolynomial` forms a module when R is a semiring. -/
instance [Semiring R] [BEq R] [LawfulBEq R] : Module R (CPolynomial R) where
  smul:= SMul.smul
  mul_smul := mul_smul
  one_smul := CPolynomial.one_smul
  smul_zero := CPolynomial.smul_zero
  smul_add := CPolynomial.smul_add
  add_smul := CPolynomial.add_smul
  zero_smul := CPolynomial.zero_smul

/-- Equality between `div` and `divByMonic` for `CPolynomial R` -/
theorem div_eq_divByMonic [Field R] [BEq R] [LawfulBEq R] (p q : CPolynomial R) :
    p.div q =
      (q.leadingCoeff⁻¹ • p).divByMonic (q.leadingCoeff⁻¹ • q) := by
  apply Subtype.ext; show Raw.div p.val q.val = _
  have hq_lc : Raw.leadingCoeff q.val = q.leadingCoeff :=
    show q.val.trim.getLastD 0 = q.val.getLastD 0 by rw [trim_eq q]
  rw [Raw.div, hq_lc, smul_eq_mul, Raw.C_mul_eq_smul_trim, Raw.C_mul_eq_smul_trim]
  rfl

end Module

end CPolynomial

end CompPoly
end
end

-- Module 99/1686: CompPoly.Univariate.Linear
/-
Copyright (c) 2025 CompPoly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Desmond Coles, Derek Sorensen
-/
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Linear Algebra API for Computable Univariate Polynomials

This file contains linear maps and instance-stable bounded-degree predicates for `CPolynomial`.
-/

public section

namespace CompPoly

namespace CPolynomial

variable {R : Type*}

section LinearMaps

variable [Semiring R] [BEq R] [LawfulBEq R]

/-- This is an R-linear function that returns the coefficient of X^n. -/
def lcoeff (n : ℕ) : (CPolynomial R) →ₗ[R] R where
  toFun p := coeff p n
  map_add' p q := coeff_add p q n
  map_smul' r p := coeff_smul r p n

/-- Applying `lcoeff n` returns the coefficient of degree `n`. -/
@[simp]
theorem lcoeff_apply (n : ℕ) (p : CPolynomial R) : lcoeff n p = coeff p n := by
  rfl

end LinearMaps

section DegreeBounds

variable [Zero R]

/-- The set of `CPolynomial R` consisting of polynomials of degree ≤ `n`. -/
def degreeLE (n : WithBot ℕ) : Set (CPolynomial R) :=
  { p | p.val.degreeBound ≤ n }

/-- The set of `CPolynomial R` consisting of polynomials of degree < `n`. -/
def degreeLT (n : ℕ) : Set (CPolynomial R) :=
  { p | p.val.degreeBound < n }

/-- Membership in `degreeLE` is the corresponding degree bound. -/
theorem mem_degreeLE {n : WithBot ℕ} {p : CPolynomial R} :
    p ∈ degreeLE (R := R) n ↔ p.degree ≤ n := by
  rfl

/-- Membership in `degreeLT` is the corresponding strict degree bound. -/
theorem mem_degreeLT {n : ℕ} {p : CPolynomial R} :
    p ∈ degreeLT (R := R) n ↔ p.degree < n := by
  rfl

/-- `degreeLT n` is exactly the bounded-size carrier storing at most `n` coefficients. -/
theorem mem_degreeLT_iff_size_le {n : ℕ} {p : CPolynomial R} :
    p ∈ degreeLT (R := R) n ↔ p.val.size ≤ n := by
  cases hs : p.val.size with
  | zero =>
      simp [degreeLT, Raw.degreeBound, hs]
  | succ m =>
      simp [degreeLT, Raw.degreeBound, hs]

/-- The zero polynomial has bounded degree for every cutoff. -/
theorem zero_mem_degreeLT (n : ℕ) : (0 : CPolynomial R) ∈ degreeLT (R := R) n := by
  rw [mem_degreeLT_iff_size_le]
  exact Nat.zero_le n

end DegreeBounds

section DegreeLTSubtype

variable [Semiring R] [BEq R] [LawfulBEq R]

/-- `degreeLT n` is closed under addition. -/
theorem add_mem_degreeLT {n : ℕ} {p q : CPolynomial R}
    (hp : p ∈ degreeLT (R := R) n) (hq : q ∈ degreeLT (R := R) n) :
    p + q ∈ degreeLT (R := R) n := by
  rw [mem_degreeLT_iff_size_le] at hp hq ⊢
  calc
    (p + q).val.size = (Raw.addRaw p.val q.val).trim.size := by rfl
    _ ≤ (Raw.addRaw p.val q.val).size := Raw.Trim.size_le_size _
    _ = max p.val.size q.val.size := Raw.add_size
    _ ≤ n := max_le hp hq

/-- `degreeLT n` is closed under additive scalar multiplication. -/
theorem nsmul_mem_degreeLT {n m : ℕ} {p : CPolynomial R}
    (hp : p ∈ degreeLT (R := R) n) :
    m • p ∈ degreeLT (R := R) n := by
  rw [mem_degreeLT_iff_size_le] at hp ⊢
  calc
    (m • p).val.size = (Raw.nsmulRaw m p.val).trim.size := by rfl
    _ ≤ (Raw.nsmulRaw m p.val).size := Raw.Trim.size_le_size _
    _ = p.val.size := by simp [Raw.nsmulRaw]
    _ ≤ n := hp

/-- `degreeLT n` is closed under semiring scalar multiplication. -/
theorem smul_mem_degreeLT {n : ℕ} (r : R) {p : CPolynomial R}
    (hp : p ∈ degreeLT (R := R) n) :
    r • p ∈ degreeLT (R := R) n := by
  rw [mem_degreeLT_iff_size_le] at hp ⊢
  calc
    (r • p).val.size = (Raw.smul r p.val).trim.size := by rfl
    _ ≤ (Raw.smul r p.val).size := Raw.Trim.size_le_size _
    _ = p.val.size := by simp [Raw.smul]
    _ ≤ n := hp

instance (n : ℕ) : Zero ↥(degreeLT (R := R) n) where
  zero := ⟨0, zero_mem_degreeLT (R := R) n⟩

instance (n : ℕ) : Add ↥(degreeLT (R := R) n) where
  add p q := ⟨p.1 + q.1, add_mem_degreeLT p.2 q.2⟩

instance (n : ℕ) : SMul ℕ ↥(degreeLT (R := R) n) where
  smul m p := ⟨m • p.1, nsmul_mem_degreeLT (R := R) (n := n) (m := m) p.2⟩

instance (n : ℕ) : SMul R ↥(degreeLT (R := R) n) where
  smul r p := ⟨r • p.1, smul_mem_degreeLT (R := R) (n := n) r p.2⟩

instance (n : ℕ) : AddCommMonoid ↥(degreeLT (R := R) n) where
  add_assoc := by
    intro a b c
    apply Subtype.ext
    change (a.1 + b.1) + c.1 = a.1 + (b.1 + c.1)
    exact CPolynomial.add_assoc a.1 b.1 c.1
  add_comm := by
    intro a b
    apply Subtype.ext
    change a.1 + b.1 = b.1 + a.1
    exact CPolynomial.add_comm a.1 b.1
  zero_add := by
    intro a
    apply Subtype.ext
    exact CPolynomial.zero_add a.1
  add_zero := by
    intro a
    apply Subtype.ext
    exact CPolynomial.add_zero a.1
  nsmul := (· • ·)
  nsmul_zero := by
    intro p
    apply Subtype.ext
    exact CPolynomial.nsmul_zero p.1
  nsmul_succ := by
    intro m p
    apply Subtype.ext
    change (m + 1) • p.1 = m • p.1 + p.1
    exact CPolynomial.nsmul_succ m p.1

instance (n : ℕ) : Module R ↥(degreeLT (R := R) n) where
  smul := (· • ·)
  one_smul := by
    intro p
    apply Subtype.ext
    exact CPolynomial.one_smul p.1
  mul_smul := by
    intro r s p
    apply Subtype.ext
    change (r * s) • p.1 = r • s • p.1
    exact CPolynomial.mul_smul r s p.1
  smul_zero := by
    intro r
    apply Subtype.ext
    exact CPolynomial.smul_zero (R := R) r
  smul_add := by
    intro r p q
    apply Subtype.ext
    exact CPolynomial.smul_add r p.1 q.1
  add_smul := by
    intro r s p
    apply Subtype.ext
    change (r + s) • p.1 = r • p.1 + s • p.1
    exact CPolynomial.add_smul r s p.1
  zero_smul := by
    intro p
    apply Subtype.ext
    exact CPolynomial.zero_smul p.1

/-- The first `n` coefficients on `degreeLT n` form a computable linear map to `Fin n → R`. -/
def degreeLTCoeffs (n : ℕ) : ↥(degreeLT (R := R) n) →ₗ[R] (Fin n → R) where
  toFun p i := coeff p.1 ↑i
  map_add' := by
    intro p q
    funext i
    exact coeff_add p.1 q.1 i
  map_smul' := by
    intro r p
    funext i
    exact coeff_smul r p.1 i

/-- Applying `degreeLTCoeffs` returns the corresponding bounded coefficient. -/
@[simp]
theorem degreeLTCoeffs_apply (n : ℕ) (p : ↥(degreeLT (R := R) n)) (i : Fin n) :
    degreeLTCoeffs n p i = coeff p.1 i := by
  rfl

end DegreeLTSubtype

end CPolynomial

end CompPoly
end
end

-- Module 100/1686: CompPoly.Univariate.ToPoly.Core
/-
Copyright (c) 2025 CompPoly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Gregor Mitscha-Baude, Derek Sorensen
-/
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Computable Univariate To `Polynomial`

Conversions between computable univariate polynomials and mathlib `Polynomial`.
-/

public section

open Polynomial

/-- Convert a mathlib `Polynomial` to a `CPolynomial.Raw` by extracting coefficients
up to the degree. -/
def Polynomial.toImpl {R : Type*} [Semiring R] (p : R[X]) : CompPoly.CPolynomial.Raw R :=
  match p.degree with
  | ⊥ => #[]
  | some d  => .ofFn (fun i : Fin (d + 1) => p.coeff i)

namespace CompPoly

namespace CPolynomial

open Raw

variable {R : Type*}
variable {Q : Type*}

section ToPolyDefs

/-- Convert a `CPolynomial.Raw` to a (mathlib) `Polynomial`. -/
noncomputable def Raw.toPoly [Semiring R] (p : CPolynomial.Raw R) : Polynomial R :=
  p.eval₂ Polynomial.C Polynomial.X

/-- Convert a canonical polynomial to a (mathlib) `Polynomial`. -/
noncomputable def toPoly [Semiring R] (p : CPolynomial R) : Polynomial R := p.val.toPoly

end ToPolyDefs

section ToPoly

variable [Semiring R] [BEq R]
variable [Semiring Q]

namespace Raw

alias ofPoly := Polynomial.toImpl

/-- Evaluation is preserved by `toPoly`. -/
theorem eval_toPoly_eq_eval (x : Q) (p : CPolynomial.Raw Q) : p.toPoly.eval x = p.eval x := by
  unfold Raw.toPoly Raw.eval eval₂
  rw [← Array.foldl_hom (Polynomial.eval x)
    (g₁ := fun acc (t : Q × ℕ) ↦ acc + Polynomial.C t.1 * Polynomial.X ^ t.2)
    (g₂ := fun acc (a, i) ↦ acc + a * x ^ i) ]
  · congr; exact Polynomial.eval_zero
  simp

/-- The coefficients of `p.toPoly` match those of `p`. -/
lemma coeff_toPoly {p : CPolynomial.Raw Q} {n : ℕ} : p.toPoly.coeff n = p.coeff n := by
  unfold Raw.toPoly Raw.eval₂

  let f := fun (acc: Q[X]) ((a,i): Q × ℕ) ↦ acc + Polynomial.C a * Polynomial.X ^ i
  change (Array.foldl f 0 p.zipIdx).coeff n = p.coeff n

  let motive (size: ℕ) (acc: Q[X]) := acc.coeff n = if (n < size) then p.coeff n else 0

  have zipIdx_size : p.zipIdx.size = p.size := by simp [Array.zipIdx]

  suffices h : motive p.zipIdx.size (Array.foldl f 0 p.zipIdx) by
    rw [h, ite_eq_left_iff, zipIdx_size]
    intro hn
    replace hn : n ≥ p.size := by linarith
    rw [Raw.coeff, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hn, Option.getD_none]

  apply Array.foldl_induction motive
  · simp [motive]

  change ∀ (i : Fin p.zipIdx.size) acc, motive i acc → motive (i + 1) (f acc p.zipIdx[i])
  unfold motive f
  intros i acc h
  have i_lt_p : i < p.size := by linarith [i.is_lt]
  have : p.zipIdx[i] = (p[i], ↑i) := by simp [Array.getElem_zipIdx]
  rw [this, Polynomial.coeff_add, Polynomial.coeff_C_mul, coeff_X_pow, mul_ite, h]
  rcases (Nat.lt_trichotomy i n) with hlt | rfl | hgt
  · have h1 : ¬ (n < i) := by linarith
    have h2 : ¬ (n = i) := by linarith
    have h3 : ¬ (n < i + 1) := by linarith
    simp [h1, h2, h3]
  · simp [i_lt_p]
  · have h1 : ¬ (n = i) := by linarith
    have h2 : n < i + 1 := by linarith
    simp [hgt, h1, h2]

/-- Case analysis for `toImpl`: either the polynomial is zero or has a specific form. -/
lemma toImpl_elim (p : Q[X]) :
    (p = 0 ∧ p.toImpl = #[])
  ∨ (p ≠ 0 ∧ p.toImpl = .ofFn (fun i : Fin (p.natDegree + 1) => p.coeff i)) := by
  unfold toImpl
  by_cases hbot : p.degree = ⊥
  · left
    use degree_eq_bot.mp hbot
    rw [hbot]
  right
  use degree_ne_bot.mp hbot
  have hnat : p.degree = p.natDegree := Polynomial.degree_eq_natDegree (degree_ne_bot.mp hbot)
  simp [hnat]

/-- `toImpl` is a right-inverse of `toPoly`: the round-trip from `Polynomial` is the identity.

  This shows `toPoly` is surjective and `toImpl` is injective. -/
theorem toPoly_toImpl {p : Q[X]} : p.toImpl.toPoly = p := by
  ext n
  rw [coeff_toPoly]
  rcases toImpl_elim p with ⟨rfl, h⟩ | ⟨_, h⟩
  · simp [h]
  rw [h]
  by_cases h : n < p.natDegree + 1
  · simp [h]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp only [h, reduceDIte, Option.getD_none]
  replace h := Nat.lt_of_succ_le (not_lt.mp h)
  symm
  exact coeff_eq_zero_of_natDegree_lt h

/-- Trimming doesn't change the `toPoly` image. -/
@[grind =]
lemma toPoly_trim [LawfulBEq R] {p : CPolynomial.Raw R} : p.trim.toPoly = p.toPoly := by
  ext n
  rw [coeff_toPoly, coeff_toPoly, Trim.coeff_eq_coeff]

/-- `toPoly` preserves addition. -/
@[grind =]
theorem toPoly_addRaw {p q : CPolynomial.Raw Q} : (addRaw p q).toPoly = p.toPoly + q.toPoly := by
  ext n
  rw [Polynomial.coeff_add, coeff_toPoly, coeff_toPoly, coeff_toPoly, add_coeff?]

@[grind =]
lemma toPoly_add [LawfulBEq R] (p q : CPolynomial.Raw R) :
    (p + q).toPoly = p.toPoly + q.toPoly := by
  change (p.add q).toPoly = p.toPoly + q.toPoly; unfold add
  rw [toPoly_trim, toPoly_addRaw]

/-- Non-zero polynomials map to non-empty arrays. -/
lemma toImpl_nonzero {p : Q[X]} (hp : p ≠ 0) : p.toImpl.size > 0 := by
  rcases toImpl_elim p with ⟨rfl, _⟩ | ⟨_, h⟩
  · contradiction
  suffices h : p.toImpl ≠ #[] from Array.size_pos_iff.mpr h
  simp [h]

/-- The last coefficient of `toImpl p` is the leading coefficient of `p`. -/
lemma getLast_toImpl {p : Q[X]} (hp : p ≠ 0) : let h : p.toImpl.size > 0 := toImpl_nonzero hp;
    p.toImpl[p.toImpl.size - 1] = p.leadingCoeff := by
  rcases toImpl_elim p with ⟨rfl, _⟩ | ⟨_, h⟩
  · contradiction
  simp [h]

omit [BEq R] in
/-- `toImpl` lands in the semantic canonical carrier used by `CPolynomial`. -/
@[simp]
theorem isCanonical_toImpl (p : R[X]) : IsCanonical p.toImpl := by
  rcases toImpl_elim p with ⟨rfl, h⟩ | ⟨h_nz, _⟩
  · simpa [h] using (Trim.isCanonical_empty (R := R))
  · intro hp
    have hlast : p.toImpl.getLast hp = p.leadingCoeff := by
      simpa [Array.getLast] using (getLast_toImpl (Q := R) (p := p) h_nz)
    rw [hlast]
    exact Polynomial.leadingCoeff_ne_zero.mpr h_nz

end Raw

omit [BEq R] in
/-- Building a canonical polynomial from `toImpl` and converting it back yields the
original mathlib polynomial. -/
theorem toPoly_mk_toImpl (p : R[X]) :
    CPolynomial.toPoly ⟨p.toImpl, Raw.isCanonical_toImpl p⟩ = p := by
  exact Raw.toPoly_toImpl

/-- On canonical polynomials, `toImpl` is a left-inverse of `toPoly`.

  This shows `toPoly` is a bijection from `CPolynomial R` to `Polynomial R`. -/
@[grind =]
lemma toImpl_toPoly_of_canonical [LawfulBEq R] (p : CPolynomial R) : p.toPoly.toImpl = p := by
  suffices h_inj : ∀ q : CPolynomial R, p.toPoly = q.toPoly → p = q by
    have : p.toPoly = p.toPoly.toImpl.toPoly := by rw [toPoly_toImpl]
    exact
      h_inj ⟨p.toPoly.toImpl, isCanonical_toImpl p.toPoly⟩ this
        |> congrArg Subtype.val
        |>.symm
  intro q hpq
  apply CPolynomial.ext
  apply Trim.isCanonical_ext p.property q.property
  intro i
  rw [← coeff_toPoly, ← coeff_toPoly]
  exact hpq |> congrArg (fun p => p.coeff i)

/-- The round-trip from `CPolynomial.Raw` to `Polynomial` and back yields the canonical form. -/
@[simp, grind =]
theorem Raw.toImpl_toPoly [LawfulBEq R] (p : CPolynomial.Raw R) : p.toPoly.toImpl = p.trim := by
  rw [← toPoly_trim]
  exact toImpl_toPoly_of_canonical ⟨ p.trim, Trim.isCanonical_trim p⟩

/-- `toPoly` maps a canonical polynomial to `0` iff the polynomial is `0`. -/
theorem toPoly_eq_zero_iff [LawfulBEq R] (p : CPolynomial R) :
    p.toPoly = 0 ↔ p = 0 := by
  constructor
  · intro hp
    apply CPolynomial.ext
    calc
      (p : CPolynomial.Raw R) = p.toPoly.toImpl := (toImpl_toPoly_of_canonical p).symm
      _ = (0 : CPolynomial.Raw R) := by
        simp [hp, Polynomial.toImpl]
  · rintro rfl
    ext n
    rw [CPolynomial.toPoly, Raw.coeff_toPoly, Polynomial.coeff_zero]
    simpa [CPolynomial.coeff] using (CPolynomial.coeff_zero (R := R) n)

end ToPoly

end CPolynomial

end CompPoly
end
end

-- Module 101/1686: CompPoly.Univariate.ToPoly.Equiv
/-
Copyright (c) 2025 CompPoly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Gregor Mitscha-Baude, Derek Sorensen
-/
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# `toPoly` Equivalence

Ring equivalences between computable univariate polynomials and `Polynomial`.
-/

public section

open Polynomial

namespace CompPoly

namespace CPolynomial

open Raw

variable {R : Type*} [Semiring R] [BEq R]

section RingEquiv

@[grind =]
lemma Raw.toPoly_neg {R : Type*} [Ring R] [BEq R] [LawfulBEq R] (p : CPolynomial.Raw R) :
    (-p).toPoly = -p.toPoly := by
  ext i
  rw [Polynomial.coeff_neg, Raw.coeff_toPoly, Raw.coeff_toPoly]
  change p.neg.coeff i = -p.coeff i
  exact Raw.neg_coeff p i

@[grind =]
lemma toPoly_neg {R : Type*} [Ring R] [BEq R] [LawfulBEq R] (p : CPolynomial R) :
    (-p).toPoly = -p.toPoly := by
  exact Raw.toPoly_neg p.val

@[grind =]
lemma toPoly_add [LawfulBEq R] (p q : CPolynomial R) :
    (p + q).toPoly = p.toPoly + q.toPoly := by
  apply Raw.toPoly_add

@[grind =]
lemma Raw.toPoly_sub {R : Type*} [Ring R] [BEq R] [LawfulBEq R]
    (p q : CPolynomial.Raw R) :
    (p - q).toPoly = p.toPoly - q.toPoly := by
  rw [sub_eq_add_neg p.toPoly q.toPoly]
  change (p + -q).toPoly = p.toPoly + -q.toPoly
  rw [Raw.toPoly_add, Raw.toPoly_neg]

@[grind =]
lemma toPoly_sub {R : Type*} [Ring R] [BEq R] [LawfulBEq R] (p q : CPolynomial R) :
    (p - q).toPoly = p.toPoly - q.toPoly := by
  rw [sub_eq_add_neg p.toPoly q.toPoly]
  change (p + -q).toPoly = p.toPoly + -q.toPoly
  rw [toPoly_add, toPoly_neg]

@[grind =]
lemma Raw.toPoly_mul_coeff [LawfulBEq R] (p q : CPolynomial.Raw R) (i : ℕ) :
    (p * q).toPoly.coeff i = (p.toPoly * q.toPoly).coeff i := by
  rw [coeff_toPoly, mul_coeff, Polynomial.coeff_mul]; simp
  have h_antidiagonal :
      Finset.HasAntidiagonal.antidiagonal i =
      Finset.image (fun x => (x, i - x)) (Finset.range (i + 1)) := by
    exact Finset.Nat.antidiagonal_eq_image i
  simp [h_antidiagonal ]
  have h_coeff : ∀ x, p.toPoly.coeff x = p[x]?.getD 0 ∧ q.toPoly.coeff x = q[x]?.getD 0 := by
    intro x
    repeat rw [coeff_toPoly]
    constructor <;> simp
  refine Finset.sum_congr rfl ?_
  intro x hx
  rcases h_coeff x with ⟨hp, _hq⟩
  rcases h_coeff (i - x) with ⟨_, hq⟩
  simp [hp, hq]

@[grind =]
lemma Raw.toPoly_mul [LawfulBEq R] (p q : CPolynomial.Raw R) :
    (p * q).toPoly = p.toPoly * q.toPoly := by
  ext i
  exact Raw.toPoly_mul_coeff p q i

@[grind =]
lemma toPoly_mul [LawfulBEq R] (p q : CPolynomial R) :
    (p * q).toPoly = p.toPoly * q.toPoly := by
  exact Raw.toPoly_mul p.val q.val

@[simp, grind =]
lemma eval₂_C {R : Type*} [Semiring R] {S : Type*} [Semiring S]
    (f : R →+* S) (x : S) (r : R) :
    (Raw.C r).eval₂ f x = f r := by
  unfold CPolynomial.Raw.eval₂ Raw.C
  ring_nf
  simp [Array.zipIdx]

@[simp, grind =]
lemma Raw.toPoly_C {R : Type*} [Semiring R] (r : R) :
    (Raw.C r).toPoly = Polynomial.C r := by
  unfold Raw.toPoly
  exact eval₂_C Polynomial.C Polynomial.X r

@[simp, grind =]
lemma Raw.toPoly_one {R : Type*} [Semiring R] :
    (1 : CPolynomial.Raw R).toPoly = 1 := by
  have : (1 : CPolynomial.Raw R).toPoly = (Raw.C 1).toPoly := by rfl
  apply this.trans; clear this
  apply toPoly_C

lemma toPoly_one [LawfulBEq R] [Nontrivial R] :
    (1 : CPolynomial R).toPoly = 1 := by
  apply Raw.toPoly_one

@[grind =]
lemma Raw.toPoly_pow [LawfulBEq R] (p : CPolynomial.Raw R) :
    ∀ n : ℕ, (p ^ n).toPoly = p.toPoly ^ n
  | 0 => by
      simp [Raw.pow_zero]
  | n + 1 => by
      rw [Raw.pow_succ, Raw.toPoly_mul, Raw.toPoly_pow p n]
      simp [pow_succ']

@[simp, grind =]
lemma Raw.toPoly_zero {R : Type*} [Semiring R] : (0 : CPolynomial.Raw R).toPoly = 0 := by
  simp [Raw.toPoly, Raw.eval₂]
  rfl

lemma toPoly_zero {R : Type*} [Semiring R] : (0 : CPolynomial R).toPoly = 0 := by
  apply Raw.toPoly_zero

@[simp, grind =]
lemma Raw.toPoly_X {R : Type*} [Semiring R] :
    (Raw.X : CPolynomial.Raw R).toPoly = Polynomial.X := by
  unfold CPolynomial.Raw.X
  simp [Raw.toPoly, Raw.eval₂]

@[grind =]
lemma toPoly_pow [Nontrivial R] [LawfulBEq R] (p : CPolynomial R) (n : ℕ) :
    (p ^ n).toPoly = p.toPoly ^ n := by
  change (p ^ n).val.toPoly = p.val.toPoly ^ n
  rw [val_pow]
  exact Raw.toPoly_pow p.val n

noncomputable def ringEquiv [LawfulBEq R] [Nontrivial R] :
  CPolynomial R ≃+* Polynomial R where
  toFun := CPolynomial.toPoly
  invFun := fun p => ⟨p.toImpl, isCanonical_toImpl p⟩
  left_inv := by
    unfold Function.LeftInverse; intro x
    apply Subtype.ext; apply toImpl_toPoly_of_canonical
  right_inv := by
    unfold Function.RightInverse CPolynomial.toPoly
    apply toPoly_toImpl
  map_mul' := by intros p q; rw [toPoly_mul p q]
  map_add' := by intros p q; apply toPoly_add

/-- The forward map of `ringEquiv` is `toPoly`. -/
@[simp]
theorem ringEquiv_apply [LawfulBEq R] [Nontrivial R] (p : CPolynomial R) :
    ringEquiv p = p.toPoly := by
  rfl

end RingEquiv

end CPolynomial

end CompPoly
end
end

-- Module 102/1686: CompPoly.Univariate.ToPoly.Impl
/-
Copyright (c) 2025 CompPoly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Gregor Mitscha-Baude, Derek Sorensen
-/
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Proofs of Correctness for CPolynomial Operations, wrt Mathlib Specs

Proofs that operations defined on CPolynomial and CPolynomial.Raw are correct
wrt the mathlib specs, using the ring equivalence
-/

public section

open Polynomial

namespace CompPoly

namespace CPolynomial

open Raw

section ImplementationCorrectness

variable {R : Type*} [Semiring R]

/-- CPolynomial.C is correct wrt the Mathlib spec. -/
theorem C_toPoly [BEq R] [LawfulBEq R] (r : R) : (C r).toPoly = Polynomial.C r := by
  change ((Raw.C r).trim : Raw R).toPoly = Polynomial.C r
  rw [Raw.toPoly_trim]
  exact Raw.toPoly_C r

/-- CPolynomial.X is correct wrt the Mathlib spec. -/
theorem X_toPoly [BEq R] [LawfulBEq R] [Nontrivial R] :
    (X : CPolynomial R).toPoly = Polynomial.X := by
  change (CPolynomial.Raw.X : CPolynomial.Raw R).toPoly = Polynomial.X
  exact CPolynomial.Raw.toPoly_X (R := R)

/-- CPolynomial.eval is correct wrt the Mathlib spec. -/
theorem eval_toPoly [BEq R] [LawfulBEq R] (x : R) (p : CPolynomial R) :
    eval x p = p.toPoly.eval x := by
  change Raw.eval x p.val = p.val.toPoly.eval x
  exact (Raw.eval_toPoly_eq_eval x p.val).symm

/-- Evaluation of a constant computable polynomial. -/
theorem eval_C [BEq R] [LawfulBEq R] (a c : R) :
    CPolynomial.eval a (CPolynomial.C c) = c := by
  rw [CPolynomial.eval_toPoly, CPolynomial.C_toPoly, Polynomial.eval_C]

/-- Raw.eval₂ is correct wrt the Mathlib spec. -/
theorem Raw.eval₂_toPoly {S : Type*} [Semiring S]
    (f : R →+* S) (x : S) (p : CPolynomial.Raw R) :
    p.eval₂ f x = p.toPoly.eval₂ f x := by
  unfold CompPoly.CPolynomial.Raw.toPoly CompPoly.CPolynomial.Raw.eval₂
  rw [← Array.foldl_hom (fun q : R[X] => q.eval₂ f x)
    (g₁ := fun acc (t : R × ℕ) => acc + Polynomial.C t.1 * Polynomial.X ^ t.2)
    (g₂ := fun acc (a, i) => acc + f a * x ^ i)]
  · simp
  · intro acc t
    rcases t with ⟨a, i⟩
    simp [Polynomial.eval₂_add, Polynomial.C_mul_X_pow_eq_monomial]

/-- CPolynomial.eval₂ is correct wrt the Mathlib spec. -/
theorem eval₂_toPoly {S : Type*} [Semiring S]
    (f : R →+* S) (x : S) (p : CPolynomial R) :
    eval₂ f x p = p.toPoly.eval₂ f x := by
  simpa [CompPoly.CPolynomial.eval₂, CompPoly.CPolynomial.toPoly, CompPoly.CPolynomial.Raw.eval₂]
    using
    (Raw.eval₂_toPoly (f := f) (x := x) (p := p.val))

/-- CPolynomial.coeff is correct wrt the Mathlib spec. -/
theorem coeff_toPoly [BEq R] [LawfulBEq R] (p : CPolynomial R) (i : ℕ) :
    p.coeff i = p.toPoly.coeff i := by
  unfold toPoly coeff
  simp [Raw.coeff_toPoly]

/-- lemma: toImpl is natDegree's succ -/
private lemma size_toImpl_eq_natDegree_succ {q : R[X]} (hq : q ≠ 0) :
    q.toImpl.size = q.natDegree + 1 := by
  rcases Raw.toImpl_elim q with ⟨hzero, _⟩ | ⟨_, himpl⟩
  · exact (hq hzero).elim
  · simp [himpl]

/-- lemma: size = natDegree's succ -/
private lemma size_eq_toPoly_natDegree_succ [BEq R] [LawfulBEq R]
    (p : CPolynomial R) (hp : p ≠ 0) :
    p.val.size = p.toPoly.natDegree + 1 := by
  have htoPoly : p.toPoly ≠ 0 := (toPoly_eq_zero_iff p).not.mpr hp
  have hsize : p.toPoly.toImpl.size = p.val.size := by
    simpa using congrArg Array.size (toImpl_toPoly_of_canonical p)
  rw [← hsize]
  exact size_toImpl_eq_natDegree_succ htoPoly

/-- CPolynomial.degree is correct wrt the Mathlib spec. -/
theorem degree_toPoly [BEq R] [LawfulBEq R] (p : CPolynomial R) :
    p.degree = p.toPoly.degree := by
  by_cases hp : p = 0
  · subst hp
    rw [toPoly_zero, CPolynomial.degree]
    rfl
  · have hsize := size_eq_toPoly_natDegree_succ p hp
    have htoPoly : p.toPoly ≠ 0 := (toPoly_eq_zero_iff p).not.mpr hp
    cases hs : p.val.size with
    | zero =>
        simp [hs] at hsize
    | succ n =>
        have hnat : p.toPoly.natDegree = n := by omega
        simp [CPolynomial.degree, hs, hnat,
          Polynomial.degree_eq_natDegree htoPoly]

/-- CPolynomial.natDegree is correct wrt the Mathlib spec. -/
theorem natDegree_toPoly [BEq R] [LawfulBEq R] (p : CPolynomial R) :
    p.natDegree = p.toPoly.natDegree := by
  by_cases hp : p = 0
  · subst hp
    rw [
      toPoly_zero,
      CPolynomial.natDegree
    ]
    rfl
  · have hsize := size_eq_toPoly_natDegree_succ p hp
    cases hs : p.val.size with
    | zero =>
        simp [hs] at hsize
    | succ n =>
        have hnat : p.toPoly.natDegree = n := by omega
        rw [
          hnat,
          CPolynomial.natDegree,
          hs
        ]

/-- CPolynomial.leadingCoeff is correct wrt the Mathlib spec. -/
theorem leadingCoeff_toPoly [BEq R] [LawfulBEq R] (p : CPolynomial R) :
    p.leadingCoeff = p.toPoly.leadingCoeff := by
  by_cases hp : p = 0
  · subst hp
    rw [toPoly_zero, CPolynomial.leadingCoeff]
    rfl
  · have htoPoly : p.toPoly ≠ 0 := (toPoly_eq_zero_iff p).not.mpr hp
    have hpos : p.val.size > 0 := by
      have hsize := size_eq_toPoly_natDegree_succ p hp
      omega
    have hlastImpl :
        p.toPoly.toImpl.getLast (Raw.toImpl_nonzero htoPoly) = p.toPoly.leadingCoeff := by
      simpa [Array.getLast] using Raw.getLast_toImpl htoPoly
    have hround : p.toPoly.toImpl = (p : CPolynomial.Raw R) := by
      simpa using toImpl_toPoly_of_canonical p
    have hlast : p.val.getLast hpos = p.toPoly.leadingCoeff := by
      simpa [hround, Array.getLast] using hlastImpl
    simpa [CPolynomial.leadingCoeff, Array.getLastD, Array.getLast, hpos] using hlast

/-- CPolynomial.monic is correct wrt the Mathlib spec -/
theorem monic_toPoly_iff [BEq R] [LawfulBEq R] (p : CPolynomial R) :
    p.monic ↔ p.toPoly.Monic := by
  rw [monic, Polynomial.Monic.def, beq_iff_eq, leadingCoeff_toPoly]

end ImplementationCorrectness

section EvaluationDivision

variable {R : Type*}

/-- Evaluation preserves multiplication. -/
theorem eval_mul [CommSemiring R] [BEq R] [LawfulBEq R]
    (p q : CPolynomial R) (x : R) :
    (p * q).eval x = p.eval x * q.eval x := by
  rw [eval_toPoly, toPoly_mul, Polynomial.eval_mul, ← eval_toPoly, ← eval_toPoly]

/-- Evaluation preserves subtraction. -/
theorem eval_sub [Ring R] [BEq R] [LawfulBEq R]
    (a : R) (p q : CPolynomial R) :
    CPolynomial.eval a (p - q) = CPolynomial.eval a p - CPolynomial.eval a q := by
  rw [CPolynomial.eval_toPoly, CPolynomial.toPoly_sub, Polynomial.eval_sub,
    ← CPolynomial.eval_toPoly, ← CPolynomial.eval_toPoly]

/-- Evaluation of the constant one computable polynomial. -/
theorem eval_one [Semiring R] [BEq R] [LawfulBEq R] [Nontrivial R]
    (a : R) : CPolynomial.eval a (1 : CPolynomial R) = 1 := by
  rw [CPolynomial.eval_toPoly, CPolynomial.toPoly_one, Polynomial.eval_one]

namespace Raw

end Raw

end EvaluationDivision

end CPolynomial

end CompPoly
end
end

-- Module 103/1686: CompPoly.Univariate.ToPoly.Degree
/-
Copyright (c) 2025 CompPoly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Gregor Mitscha-Baude, Derek Sorensen
-/
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# `toPoly` Degree Lemmas

Degree lemmas for the computable-univariate to `Polynomial` conversion.
-/

public section

open Polynomial

namespace CompPoly

namespace CPolynomial

open Raw

variable {R : Type*} [Semiring R] [BEq R]

section LinearEquiv

variable [LawfulBEq R]

lemma toPoly_smul (r : R) (p : CPolynomial R) :
    (r • p).toPoly = r • p.toPoly := by
  ext i; rw [Polynomial.coeff_smul, ← coeff_toPoly, ← coeff_toPoly, coeff_smul, smul_eq_mul]

noncomputable def toPolyLinearEquiv : CPolynomial R ≃ₗ[R] R[X] where
  toFun := toPoly
  invFun := fun p => ⟨p.toImpl, isCanonical_toImpl p⟩
  map_add' := toPoly_add
  map_smul' := toPoly_smul
  left_inv := fun p => Subtype.ext (toImpl_toPoly_of_canonical p)
  right_inv := toPoly_mk_toImpl

/-- The forward map of `toPolyLinearEquiv` is `toPoly`. -/
@[simp]
theorem toPolyLinearEquiv_apply (p : CPolynomial R) : toPolyLinearEquiv p = p.toPoly := by
  rfl

theorem degree_lt_iff_coeff_zero (p : CPolynomial R) (n : ℕ) :
    p.degree < n ↔ ∀ k : ℕ, n ≤ k → p.coeff k = 0 := by
    rw [degree_toPoly, Polynomial.degree_lt_iff_coeff_zero]
    simp only [coeff_toPoly]

section degreeLTEquiv

lemma monomial_mem_degreeLT [DecidableEq R] {n : ℕ} (i : Fin n) (c : R) :
    monomial (R := R) (i : ℕ) c ∈ degreeLT (R := R) n := by
  rw [mem_degreeLT_iff_size_le]
  by_cases hc : c = 0
  · simp [monomial, Raw.monomial, hc]
  · simp [monomial, Raw.monomial, hc, Nat.succ_le_of_lt i.isLt]

lemma degreeLTEquiv_invFun_mem [DecidableEq R] (n : ℕ) (f : Fin n → R) :
    Finset.univ.sum (fun i : Fin n => monomial (R := R) (i : ℕ) (f i)) ∈ degreeLT (R := R) n := by
  refine Finset.induction_on Finset.univ ?_ ?_
  · exact zero_mem_degreeLT (R := R) n
  · intro i s hi hs
    rw [Finset.sum_insert hi]
    exact add_mem_degreeLT (monomial_mem_degreeLT (R := R) i (f i)) hs

lemma degreeLTEquiv_left_inv [DecidableEq R] (n : ℕ)
    (p : ↥(degreeLT (R := R) n)) :
    (⟨
      Finset.univ.sum (fun i : Fin n => monomial (R := R) (↑i) (coeff p.1 i)),
      degreeLTEquiv_invFun_mem (R := R) n (fun i => coeff p.1 i)
    ⟩ : ↥(degreeLT (R := R) n)) = p := by
  apply Subtype.ext
  rw [eq_iff_coeff]
  intro i
  rw [show coeff (∑ j : Fin n, monomial (R := R) (↑j) (coeff p.1 j)) i =
    ∑ j : Fin n, coeff (monomial (R := R) (↑j) (coeff p.1 j)) i from
      by simpa only [lcoeff_apply] using map_sum (lcoeff (R := R) i) _ _]
  simp only [coeff_monomial]
  by_cases hi : i < n
  · rw [Finset.sum_eq_single_of_mem ⟨i, hi⟩ (Finset.mem_univ _)
      (fun j _ hji => if_neg fun h => hji (Fin.ext h.symm))]
    simp
  · rw [show coeff p.1 i = 0 from
      (degree_lt_iff_coeff_zero p.1 n).mp (mem_degreeLT.mp p.2) i (by omega)]
    exact Finset.sum_eq_zero fun j _ => if_neg (by have := j.isLt; omega)

lemma degreeLTEquiv_right_inv [DecidableEq R] (n : ℕ)
    (f : Fin n → R) :
    (fun i : Fin n => coeff
      (Finset.univ.sum (fun j : Fin n => monomial (R := R) (↑j) (f j))) i) = f := by
  funext i
  rw [show coeff (∑ j : Fin n, monomial (R := R) (↑j) (f j)) ↑i =
    ∑ j : Fin n, coeff (monomial (R := R) (↑j) (f j)) ↑i from
      by simpa only [lcoeff_apply] using map_sum (lcoeff (R := R) ↑i) _ _]
  simp only [coeff_monomial]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
    (fun j _ hji => if_neg fun h => hji (Fin.ext (by omega)))]
  simp

def degreeLTEquiv [DecidableEq R] (n : ℕ) :
    ↥(degreeLT (R := R) n) ≃ₗ[R] (Fin n → R) where
  toFun := degreeLTCoeffs (R := R) n
  invFun := fun f => ⟨Finset.univ.sum (fun i : Fin n => monomial (R := R) (↑i) (f i)),
    degreeLTEquiv_invFun_mem (R := R) n f⟩
  left_inv := by
    intro p
    simpa only [degreeLTCoeffs_apply] using degreeLTEquiv_left_inv (R := R) n p
  right_inv := by
    intro f
    funext i
    rw [degreeLTCoeffs_apply]
    exact congrFun (degreeLTEquiv_right_inv (R := R) n f) i
  map_add' := by
    intro p q
    exact (degreeLTCoeffs (R := R) n).map_add p q
  map_smul' := by
    intro r p
    exact (degreeLTCoeffs (R := R) n).map_smul r p

end degreeLTEquiv

end LinearEquiv

end CPolynomial

end CompPoly
end
end

-- Module 104/1686: CompPoly.ToMathlib.Polynomial.Div
/-
Copyright (c) 2026 CompPoly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Conejero
-/
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Bridge lemmas for `Polynomial.divByMonic`

R-linearity of `divByMonic` in the dividend, dual to Mathlib's
`Polynomial.smul_modByMonic`.

Note, there's a PR to Mathlib that includes this result and this file
should be deleted if/when that PR is accepted:
https://github.com/leanprover-community/mathlib4/pull/39868
-/

public section

namespace Polynomial

theorem smul_divByMonic_compPoly {R : Type*} [CommRing R]
    (c : R) (p q : R[X]) : c • p /ₘ q = c • (p /ₘ q) := by
  by_cases hq : q.Monic
  · rcases subsingleton_or_nontrivial R with hR | hR
    · exact Subsingleton.elim _ _
    · exact (div_modByMonic_unique (c • (p /ₘ q)) (c • (p %ₘ q)) hq
        ⟨by rw [mul_smul_comm, ← smul_add, modByMonic_add_div],
         (degree_smul_le _ _).trans_lt (degree_modByMonic_lt _ hq)⟩).1
  · simp [divByMonic_eq_of_not_monic _ hq]

end Polynomial
end
end

-- Module 105/1686: CompPoly.Univariate.DivisionCorrectness
/-
Copyright (c) 2026 CompPoly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Valerii Huhnin, Juan Conejero
-/
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Univariate Division Correctness

Correctness theorems for division-style univariate polynomial algorithms.
-/

public section

namespace CompPoly
namespace CPolynomial

open Raw
open Polynomial

variable {R : Type*}

section Division

variable [Field R] [BEq R] [LawfulBEq R]

/-- Two polynomials agree on all coefficients below `k`. -/
private def lowEq (k : Nat) (p q : R[X]) : Prop :=
  ∀ i, i < k → p.coeff i = q.coeff i

omit [BEq R] [LawfulBEq R] in
private lemma lowEq.refl (k : Nat) (p : R[X]) : lowEq k p p := by
  intro _ _
  rfl

omit [BEq R] [LawfulBEq R] in
private lemma lowEq.symm {k : Nat} {p q : R[X]} (h : lowEq k p q) :
    lowEq k q p := by
  intro i hi
  exact (h i hi).symm

omit [BEq R] [LawfulBEq R] in
private lemma lowEq.trans {k : Nat} {p q r : R[X]} (hpq : lowEq k p q)
    (hqr : lowEq k q r) : lowEq k p r := by
  intro i hi
  exact (hpq i hi).trans (hqr i hi)

omit [BEq R] [LawfulBEq R] in
private lemma lowEq.add {k : Nat} {p₁ p₂ q₁ q₂ : R[X]}
    (h₁ : lowEq k p₁ q₁) (h₂ : lowEq k p₂ q₂) :
    lowEq k (p₁ + p₂) (q₁ + q₂) := by
  intro i hi
  simp [h₁ i hi, h₂ i hi]

omit [BEq R] [LawfulBEq R] in
private lemma lowEq.neg {k : Nat} {p q : R[X]} (h : lowEq k p q) :
    lowEq k (-p) (-q) := by
  intro i hi
  simp [h i hi]

omit [BEq R] [LawfulBEq R] in
private lemma lowEq.sub {k : Nat} {p₁ p₂ q₁ q₂ : R[X]}
    (h₁ : lowEq k p₁ q₁) (h₂ : lowEq k p₂ q₂) :
    lowEq k (p₁ - p₂) (q₁ - q₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg q₁]
  exact h₁.add h₂.neg

omit [BEq R] [LawfulBEq R] in
private lemma lowEq.mul_left {k : Nat} {p q : R[X]} (r : R[X])
    (h : lowEq k p q) : lowEq k (r * p) (r * q) := by
  intro i hi
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro x hx
  rcases x with ⟨a, b⟩
  have hab : a + b = i := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have hb : b < k := by omega
  rw [h b hb]

omit [BEq R] [LawfulBEq R] in
private lemma lowEq.mul_right {k : Nat} {p q : R[X]} (r : R[X])
    (h : lowEq k p q) : lowEq k (p * r) (q * r) := by
  intro i hi
  calc
    (p * r).coeff i = (r * p).coeff i := by rw [_root_.mul_comm p r]
    _ = (r * q).coeff i := lowEq.mul_left (k := k) (p := p) (q := q) r h i hi
    _ = (q * r).coeff i := by rw [_root_.mul_comm q r]

end Division

section
variable [CommRing R] [BEq R] [LawfulBEq R] [Nontrivial R]

omit [BEq R] [LawfulBEq R] [Nontrivial R] in
private lemma toImpl_size_le_of_degree_lt (f : R[X]) (n : Nat)
    (hdeg : f.degree < (n : WithBot Nat)) : f.toImpl.size ≤ n := by
  rcases Raw.toImpl_elim f with ⟨_hzero, himpl⟩ | ⟨hnz, himpl⟩
  · simp [himpl]
  · have hdegree : f.degree = f.natDegree := Polynomial.degree_eq_natDegree hnz
    have hnat : f.natDegree < n := by
      rw [hdegree] at hdeg
      exact_mod_cast hdeg
    simp [himpl]
    omega

omit [LawfulBEq R] [Nontrivial R] in
private lemma raw_coeff_last_eq_leadingCoeff_of_trim_eq (q : Raw R)
    (htrim : q.trim = q) (hpos : 0 < q.size) :
    q.coeff (q.size - 1) = q.leadingCoeff := by
  rw [Raw.leadingCoeff, htrim]
  simp [Raw.coeff, Array.getLastD, hpos]

private lemma div_step_degree_lt (p q : Raw R)
    (hptrim : p.trim = p) (hqtrim : q.trim = q)
    (hqmonic : q.leadingCoeff = 1) (hsize : ¬p.size < q.size) (hqpos : 0 < q.size) :
    ((p - Raw.C p.leadingCoeff * (q * Raw.X ^ (p.size - q.size))).trim).toPoly.degree <
      ((p.size - 1 : Nat) : WithBot Nat) := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  rw [Raw.toPoly_trim, Raw.coeff_toPoly, Raw.sub_coeff, Raw.coeff_C_mul_X_pow]
  have hppos : 0 < p.size := by omega
  have hplast : p.coeff (p.size - 1) = p.leadingCoeff :=
    raw_coeff_last_eq_leadingCoeff_of_trim_eq p hptrim hppos
  have hqlast : q.coeff (q.size - 1) = 1 := by
    rw [raw_coeff_last_eq_leadingCoeff_of_trim_eq q hqtrim hqpos, hqmonic]
  by_cases hm_top : m = p.size - 1
  · subst m
    have hcond :
        p.size - q.size ≤ p.size - 1 ∧
          p.size - 1 - (p.size - q.size) < q.size := by
      omega
    rw [if_pos hcond]
    have hidx : p.size - 1 - (p.size - q.size) = q.size - 1 := by omega
    rw [hplast, hidx, hqlast]
    simp
  · have hmp : p.size ≤ m := by omega
    have hpcoeff : p.coeff m = 0 := by simp [Raw.coeff, hmp]
    have hcond :
        ¬(p.size - q.size ≤ m ∧ m - (p.size - q.size) < q.size) := by
      omega
    rw [if_neg hcond, hpcoeff]
    simp

private lemma div_step_size_lt (p q : Raw R)
    (hptrim : p.trim = p) (hqtrim : q.trim = q)
    (hqmonic : q.leadingCoeff = 1) (hsize : ¬p.size < q.size) (hqpos : 0 < q.size) :
    ((p - Raw.C p.leadingCoeff * (q * Raw.X ^ (p.size - q.size))).trim).size < p.size := by
  let p' := (p - Raw.C p.leadingCoeff * (q * Raw.X ^ (p.size - q.size))).trim
  have hdeg : p'.toPoly.degree < ((p.size - 1 : Nat) : WithBot Nat) :=
    div_step_degree_lt p q hptrim hqtrim hqmonic hsize hqpos
  have hle : p'.toPoly.toImpl.size ≤ p.size - 1 :=
    toImpl_size_le_of_degree_lt p'.toPoly (p.size - 1) hdeg
  have hround := Raw.toImpl_toPoly (R := R) p'
  have htrim' : p'.trim = p' := by
    exact Trim.trim_twice _
  have hsize' : p'.size = p'.toPoly.toImpl.size := by
    rw [hround, htrim']
  have hppos : 0 < p.size := by omega
  change p'.size < p.size
  omega

omit [BEq R] [LawfulBEq R] [Nontrivial R] in
private lemma raw_toPoly_degree_lt_of_size_lt (p q : Raw R)
    (hsize : p.size < q.size)
    (hqdegree : q.toPoly.degree = ((q.size - 1 : Nat) : WithBot Nat)) :
    p.toPoly.degree < q.toPoly.degree := by
  rw [hqdegree, Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  rw [Raw.coeff_toPoly]
  have hp : p.size ≤ m := by omega
  simp [Raw.coeff, hp]

private theorem raw_divModByMonicAux_go_spec (q : Raw R)
    (hqtrim : q.trim = q) (hqmonic : q.leadingCoeff = 1) (hqpos : 0 < q.size)
    (hqdegree : q.toPoly.degree = ((q.size - 1 : Nat) : WithBot Nat)) :
    ∀ fuel p,
      p.trim = p →
      p.size ≤ fuel →
      let qr := Raw.divModByMonicAux.go fuel p q
      qr.2.toPoly + q.toPoly * qr.1.toPoly = p.toPoly ∧
        qr.2.toPoly.degree < q.toPoly.degree := by
  intro fuel
  induction fuel with
  | zero =>
      intro p hptrim hfuel
      have hpzero : p.size = 0 := by omega
      unfold Raw.divModByMonicAux.go
      constructor
      · rw [Raw.toPoly_zero]
        ring
      · exact raw_toPoly_degree_lt_of_size_lt p q (by omega) hqdegree
  | succ fuel ih =>
      intro p hptrim hfuel
      unfold Raw.divModByMonicAux.go
      by_cases hsize : p.size < q.size
      · simp only [hsize, ↓reduceIte]
        constructor
        · rw [Raw.toPoly_zero]
          ring
        · exact raw_toPoly_degree_lt_of_size_lt p q hsize hqdegree
      · simp only [hsize, ↓reduceIte]
        -- Match `divModByMonicAux.go` exactly (`X.pow`) so `step` is definitionally
        -- the recursive remainder; avoid expensive `change`/`whnf` on huge terms.
        set k := p.size - q.size
        set step := (p - Raw.C p.leadingCoeff * (q * Raw.X.pow k)).trim
        have hstep_as_pow :
            step = (p - Raw.C p.leadingCoeff * (q * Raw.X ^ k)).trim := by
          simp only [step, HPow.hPow, Pow.pow]
        have hstep_size : step.size < p.size := by
          simpa [hstep_as_pow, k] using
            div_step_size_lt p q hptrim hqtrim hqmonic hsize hqpos
        have hstep_trim : step.trim = step := Trim.trim_twice _
        have hstep_fuel : step.size ≤ fuel := by omega
        obtain ⟨hrel, hdeg⟩ := ih step hstep_trim hstep_fuel
        constructor
        · -- Remainder/quotient relation from the IH, then unwind one division step.
          rw [Raw.toPoly_add, _root_.mul_add, ← _root_.add_assoc, hrel]
          rw [hstep_as_pow]
          simp only [k]
          rw [Raw.toPoly_trim, Raw.toPoly_sub, Raw.toPoly_mul, Raw.toPoly_C,
            Raw.toPoly_mul, Raw.toPoly_pow, Raw.toPoly_X]
          rw [Raw.toPoly_mul, Raw.toPoly_C, Raw.toPoly_pow, Raw.toPoly_X]
          ring
        · exact hdeg

private theorem raw_divModByMonicAux_toPoly_eq (p q : CPolynomial R)
    (hq_monic : q.toPoly.Monic) :
    (p.val.divByMonic q.val).toPoly = p.toPoly /ₘ q.toPoly ∧
    (p.val.modByMonic q.val).toPoly = p.toPoly %ₘ q.toPoly := by
  have hq_lc : q.leadingCoeff = 1 := by simpa [leadingCoeff_toPoly]
  have hqpos : 0 < q.val.size := Nat.pos_of_ne_zero fun h => by
    simp [CPolynomial.leadingCoeff, Array.getLastD, h] at hq_lc
  have hqdegree : q.toPoly.degree = ((q.val.size - 1 : Nat) : WithBot Nat) := by
    rw [←degree_toPoly]
    obtain ⟨_, hn⟩ := Nat.exists_eq_succ_of_ne_zero hqpos.ne'
    simp [CPolynomial.degree, hn]
  have gospec := raw_divModByMonicAux_go_spec q.val
    (Trim.trim_eq_of_isCanonical q.property)
    (by simpa [Raw.leadingCoeff]) hqpos hqdegree p.val.size p.val
    (Trim.trim_eq_of_isCanonical p.property) (Nat.le_refl p.val.size)
  have hunique := Polynomial.div_modByMonic_unique _ _ hq_monic gospec
  exact ⟨hunique.1.symm, hunique.2.symm⟩

/-- CompPoly's `divByMonic` is correct w.r.t. Mathlib's `divByMonic`  -/
theorem divByMonic_toPoly_eq_divByMonic (p q : CPolynomial R)
    (hmonic : q.monic) :
    (p.divByMonic q).toPoly = p.toPoly /ₘ q.toPoly :=
  (raw_divModByMonicAux_toPoly_eq p q ((monic_toPoly_iff q).mp hmonic)).1

/-- CompPoly's `modByMonic` is correct w.r.t. Mathlib's `modByMonic`  -/
theorem modByMonic_toPoly_eq_modByMonic (p q : CPolynomial R)
    (hmonic : q.monic) :
    (p.modByMonic q).toPoly = p.toPoly %ₘ q.toPoly :=
  (raw_divModByMonicAux_toPoly_eq p q ((monic_toPoly_iff q).mp hmonic)).2

end

section Division
variable [Field R] [BEq R] [LawfulBEq R]

/-- Any nonzero polynomial scaled by the inverse of its leading
coefficient is monic. -/
theorem leadingCoeff_inv_smul_monic (p : CPolynomial R) (hp : p ≠ 0) :
    (p.leadingCoeff⁻¹ • p).monic := by
  rw [monic_toPoly_iff, toPoly_smul, Polynomial.smul_eq_C_mul, _root_.mul_comm, leadingCoeff_toPoly]
  exact Polynomial.monic_mul_leadingCoeff_inv ((toPoly_eq_zero_iff p).not.mpr hp)

/-- Equality between CompPoly's `div` and Mathlib's `divByMonic` -/
theorem div_toPoly_eq_divByMonic (p q : CPolynomial R) (hq : q ≠ 0) :
    (p.div q).toPoly =
      q.leadingCoeff⁻¹ • p.toPoly /ₘ (q.leadingCoeff⁻¹ • q.toPoly) := by
  rw [div_eq_divByMonic]
  rw [divByMonic_toPoly_eq_divByMonic _ _ (leadingCoeff_inv_smul_monic _ hq)]
  rw [toPoly_smul, toPoly_smul]

/-- CompPoly's `div` is correct w.r.t. Mathlib's `div`. -/
theorem div_toPoly_eq_div (p q : CPolynomial R) :
    (p.div q).toPoly = p.toPoly / q.toPoly := by
  by_cases hq : q = 0; simp [hq, toPoly_zero]
  rw [Polynomial.div_def, ←leadingCoeff_toPoly, _root_.mul_comm q.toPoly]
  rw [←Polynomial.smul_eq_C_mul, ←Polynomial.smul_divByMonic_compPoly]
  rw [←Polynomial.smul_eq_C_mul, div_toPoly_eq_divByMonic p q hq]

end Division

end CPolynomial
end CompPoly
end
end

-- Module 106/1686: CompPoly.Univariate.EuclideanAlgorithm
/-
Copyright (c) 2026 CompPoly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Conejero, Valerii Huhnin
-/
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Extended Euclidean Algorithm for `CPolynomial`

`xgcd p q` returns a triple `(r, s, t)` with `r = s * p + t * q`.
Early stop when `r.natDegree < threshold`.
The default `threshold = 0` makes `r` the Greatest Common Divisor of `p` and `q`.

For positive thresholds, `xgcd_stopSpec` characterizes the output: `BezoutStopSpec` packages
the Bézout identity together with the residue/cofactor degree bounds at the stopping point,
via the loop invariant `BezoutDegreeInvariant`.
-/

public section

namespace CompPoly

namespace CPolynomial

variable {R : Type*}

/-- Extended euclidean algorithm on `p, q`.

Stops when `r.natDegree < threshold`, `r = 0`, or fuel `n` exhausted.

If `threshold > 0` then `xgcdAux` need not compute the greatest common divisor.

Potential optimization: the raw long division behind `r' / r` already computes
`r' - (r' / r) * r` but it's not exposed through `CPolynomial R`.
-/
def xgcdAux [Field R] [BEq R] [LawfulBEq R]
    (threshold n : ℕ) (r s t r' s' t' : CPolynomial R) :
    CPolynomial R × CPolynomial R × CPolynomial R :=
  match n with
  | 0 => (r', s', t')
  | k + 1 =>
    if r.natDegree < threshold then
      (r, s, t)
    else if r == 0 then
      (r', s', t')
    else
      let q := r' / r
      xgcdAux threshold k
        (r' - q * r) (s' - q * s) (t' - q * t) r s t

/-- Extended euclidean algorithm for `(p, q)`.

Returns `(r, s, t)` with `r = s * p + t * q`.

With the default `threshold = 0` returns the gcd of `p` and `q`.
With `threshold > 0` stops when `r.natDegree < threshold`.

If `threshold > 0` then `xgcdAux` need not compute the greatest common divisor.
-/
def xgcd [Field R] [BEq R] [LawfulBEq R]
    (p q : CPolynomial R) (threshold : ℕ := 0) :
    CPolynomial R × CPolynomial R × CPolynomial R :=
  xgcdAux threshold p.val.size p 1 0 q 0 1

/-! ### Bezout-identity correctness -/

/-! # `xgcd` correctness (threshold 0)

Correctness theorems for `xgcd` with the default threshold 0.
-/

private lemma toPoly_sub_div_mul [Field R] [BEq R] [LawfulBEq R]
    (r r' a b : CPolynomial R) :
    (a - (r' / r) * b).toPoly = a.toPoly - (r'.toPoly / r.toPoly) * b.toPoly := by
  rw [show r' / r = r'.div r from rfl, toPoly_sub, toPoly_mul, div_toPoly_eq_div]

/-- The gcd component of CompPoly's `xgcdAux` at threshold `0` coincides with
Mathlib's `EuclideanDomain.gcd`. -/
lemma xgcdAux_toPoly_eq_gcd
    [Field R] [BEq R] [LawfulBEq R] [DecidableEq R]
    (n : ℕ) (r r' s t s' t' : CPolynomial R)
    (hn : r.toPoly.degree < n) :
    (xgcdAux 0 n r s t r' s' t').1.toPoly =
      EuclideanDomain.gcd r.toPoly r'.toPoly := by
  induction n generalizing r r' s t s' t' with
  | zero =>
    have hr : r = 0 := (toPoly_eq_zero_iff r).mp
      (Polynomial.degree_eq_bot.mp (Nat.WithBot.lt_zero_iff.mp hn))
    rw [xgcdAux, hr, toPoly_zero, EuclideanDomain.gcd_zero_left]
  | succ k ih =>
    rw [xgcdAux, if_neg (Nat.not_lt_zero _)]
    by_cases hr : r = 0; simp [hr, toPoly_zero, EuclideanDomain.gcd_zero_left]
    rw [if_neg (by simpa), ih] <;>
    rw [toPoly_sub_div_mul, _root_.mul_comm, ←EuclideanDomain.mod_eq_sub_mul_div]
    · rw [EuclideanDomain.gcd_val r.toPoly r'.toPoly]
    · have hrtp : r.toPoly ≠ 0 := (toPoly_eq_zero_iff r).not.mpr hr
      exact lt_of_lt_of_le (Polynomial.degree_mod_lt _ hrtp) (Order.le_of_lt_succ hn)

/-- The gcd component of CompPoly's `xgcd` at threshold `0`
coincides with Mathlib's `EuclideanDomain.gcd`. -/
theorem xgcd_toPoly_eq_gcd [Field R] [BEq R] [LawfulBEq R] [DecidableEq R] (p q : CPolynomial R) :
    (xgcd p q).1.toPoly = EuclideanDomain.gcd p.toPoly q.toPoly := by
  unfold xgcd; apply xgcdAux_toPoly_eq_gcd
  rw [←degree_toPoly]
  exact mem_degreeLT.mp (mem_degreeLT_iff_size_le.mpr le_rfl)

/-! ### Normalized `xgcd` -/

private theorem Raw.toPoly_smul_m0105 [Semiring R] [BEq R] [LawfulBEq R]
    (c : R) (p : CPolynomial.Raw R) :
    (c • p).toPoly = c • p.toPoly := by
  ext i
  rw [Polynomial.coeff_smul]
  rw [CPolynomial.Raw.coeff_toPoly, CPolynomial.Raw.coeff_toPoly]
  exact CPolynomial.Raw.smul_coeff c p i

end CPolynomial

/-! ## Stop specification for positive thresholds

`BezoutDegreeInvariant` is the invariant of the partial-EEA (`xgcd`) loop: each non-stop
step preserves it (`BezoutDegreeInvariant.step`), and at the stopping threshold it yields
the output specification `BezoutStopSpec` (`xgcd_stopSpec`).

This is the classical degree theory of the extended Euclidean algorithm — the row identity
`deg t + deg r' = deg g₀` and the complementary cofactor bound at the stop — i.e. the
contract behind rational-function reconstruction and Reed-Solomon decoding. -/

open Polynomial
open CPolynomial hiding X C add_comm zero_add mul_comm mul_zero mul_one one_mul mul_assoc

variable {F : Type*}

/-- Loop invariant of one partial-EEA (`xgcd`) step. -/
structure BezoutDegreeInvariant [Ring F] (g₀ g₁ : F[X]) (threshold : ℕ)
    (r s t r' s' t' : F[X]) : Prop where
  bez : r = s * g₀ + t * g₁
  bez' : r' = s' * g₀ + t' * g₁
  det : IsUnit (s' * t - s * t')
  degt : t'.degree < t.degree
  degr : r.degree < r'.degree
  thr : threshold ≤ r'.degree

/-- One Euclidean step grows the cofactor degree: `deg t < deg (t' - (r'/r) t)`. -/
private lemma cofactor_degree_grows [Field F]
    (r r' t t' : F[X]) (hr : r ≠ 0)
    (hrr : r.degree < r'.degree) (htt : t'.degree < t.degree) :
    t.degree < (t' - r' / r * t).degree := by
  have hgt : t.degree < (r' / r * t).degree := by
    simpa using WithBot.add_lt_add_right (degree_ne_bot.mpr (ne_zero_of_degree_gt htt))
      (pos_of_lt_add_right (degree_add_div hr hrr.le ▸ hrr))
  rwa [degree_sub_eq_right_of_degree_lt (htt.trans hgt)]

/-- A non-stop Euclidean step preserves the invariant. -/
lemma BezoutDegreeInvariant.step [Field F]
    {g₀ g₁ : F[X]} {threshold : ℕ} {r s t r' s' t' : F[X]}
    (h : BezoutDegreeInvariant g₀ g₁ threshold r s t r' s' t') (hr : r ≠ 0)
    (hstop : ¬ r.natDegree < threshold) :
    BezoutDegreeInvariant
      g₀ g₁ threshold (r' - r' / r * r) (s' - r' / r * s) (t' - r' / r * t) r s t := by
  refine ⟨(by rw [h.bez, h.bez']; ring), h.bez, ?_, ?_, ?_, ?_⟩
  · ring_nf; simpa [mul_comm] using h.det.neg
  · exact cofactor_degree_grows _ _ _ _ hr h.degr h.degt
  · rw [mul_comm, ← EuclideanDomain.mod_eq_sub_mul_div]; exact degree_mod_lt _ hr
  · rw [degree_eq_natDegree hr]; exact_mod_cast not_lt.mp hstop

/-- Stop spec of the partial EEA: `R = S g₀ + T g₁`, residue degree below `threshold`,
and the cofactor `T` nonzero with complementary degree `deg T + threshold ≤ deg g₀`. -/
structure BezoutStopSpec [Semiring F] (g₀ g₁ : F[X]) (threshold : ℕ) (R S T : F[X]) : Prop where
  bez : R = S * g₀ + T * g₁
  resDeg : R.natDegree < threshold
  cofDeg : T.degree + threshold ≤ g₀.degree
  cofNe : T ≠ 0

end CompPoly
end
end

-- Module 107/1686: CompPoly.Univariate.NTT.Domain
/-
Copyright (c) 2026 CompPoly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salih Erdem Koçak, Doran Pamukçu, Valerii Huhnin
-/
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# NTT Domain

This file defines the radix-2 NTT domain parameters and basic raw-polynomial
shape helpers used by forward/inverse NTT.
-/

public section

namespace CompPoly
namespace CPolynomial
namespace NTT

variable {R : Type*} [Field R]

/-- Parameters for a radix-2 NTT domain of size `2 ^ logN`. -/
structure Domain (R : Type*) [Field R] where
  logN : Nat
  omega : R
  primitive : IsPrimitiveRoot omega (2 ^ logN)

namespace Domain

/-- Domain size. -/
@[simp, implicit_reducible] def n (D : Domain R) : Nat := 2 ^ D.logN

/-- Index type for vectors over the domain. -/
abbrev Idx (D : Domain R) := Fin D.n

/-- Inverse root of unity. -/
@[inline] def omegaInv (D : Domain R) : R := D.omega⁻¹

/-- The domain with the inverse root, used by inverse NTT butterflies. -/
def inverse (D : Domain R) : Domain R where
  logN := D.logN
  omega := D.omegaInv
  primitive := by
    simpa [omegaInv] using D.primitive.inv

/-- Multiplicative inverse of the domain size in `R`. -/
@[inline] def nInv (D : Domain R) : R := ((D.n : Nat) : R)⁻¹

@[simp] lemma n_pos (D : Domain R) : 0 < D.n := by
  simp [n]

section RawHelpers

variable [BEq R]

/-- Required convolution length for multiplying `p` and `q`. -/
def requiredLength (p q : CPolynomial.Raw R) : Nat :=
  if p.trim.size = 0 ∨ q.trim.size = 0 then
    0
  else
    p.trim.size + q.trim.size - 1

/-- Whether domain `D` is large enough for multiplying `p` and `q`. -/
def fits (D : Domain R) (p q : CPolynomial.Raw R) : Prop :=
  requiredLength p q ≤ D.n

/-- Truncate a polynomial to at most `m` coefficients. -/
def truncate (m : Nat) (p : CPolynomial.Raw R) : CPolynomial.Raw R :=
  p.extract 0 m

end RawHelpers
end Domain

/-- The smallest radix-2 exponent that can cover a requested convolution length. -/
def bestLogN (requiredLen : Nat) : Nat :=
  Nat.clog 2 requiredLen

/-- Load an array in natural order and pad it to a domain-sized array. -/
@[inline] def loadNaturalArray (D : Domain R) (a : Array R) : Array R :=
  Array.ofFn (fun i : D.Idx => a.getD i.1 0)

/-- An NTT domain bundled with proof that it covers the requested convolution length. -/
abbrev FittingDomain (R : Type*) [Field R] (requiredLen : Nat) :=
  { D : Domain R // requiredLen ≤ D.n }

/--
Generic adapter from field-specific radix-2 domain tables to a best-fitting domain lookup.

The adapter chooses `logN = Nat.clog 2 requiredLen`, then returns `none` if that exponent
is outside the supported table.
-/
def bestDomainForLength?
    (maxLogN : Nat) (domainOfLogN : (logN : Nat) → logN ≤ maxLogN → Domain R)
    (domainOfLogN_logN : ∀ logN hlogN, (domainOfLogN logN hlogN).logN = logN)
    (requiredLen : Nat) : Option (FittingDomain R requiredLen) :=
  let logN := bestLogN requiredLen
  if hlogN : logN ≤ maxLogN then
    some ⟨domainOfLogN logN hlogN, by
      have hfit : requiredLen ≤ 2 ^ logN := by
        simpa [logN, bestLogN] using Nat.le_pow_clog (by decide : 1 < 2) requiredLen
      simpa [Domain.n, domainOfLogN_logN logN hlogN] using hfit⟩
  else
    none

end NTT
end CPolynomial
end CompPoly
end
end

-- Module 108/1686: CompPoly.Data.Fin.BigOperators
/-
Copyright (c) 2025 CompPoly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Quang Dao
-/
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!

# More lemmas about Fin and big operators

-/

public section

variable {r : ℕ} [NeZero r]

lemma Fin.val_add_one' (a : Fin r) (h_a_add_1 : a + 1 < r) : (a + 1).val = a.val + 1 := by
  rw [←Nat.mod_eq_of_lt (a := 1) (b := r) (by omega)] -- ⊢ ↑(b + 1) = ↑b + 1 % r
  apply Fin.val_add_eq_of_add_lt -- ⊢ ↑b + ↑1 < r
  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  exact h_a_add_1

 -- can use Fin.sub_val_of_le

lemma Fin.lt_succ' (a : Fin r) (h_a_add_1 : a + 1 < r) : a < a + 1 := by
  apply Fin.mk_lt_of_lt_val
  rw [Fin.val_add_one' (a := a) (h_a_add_1 := h_a_add_1)]
  exact Nat.lt_succ_self a.val

lemma Fin.le_succ (a : Fin r) (h_a_add_1 : a + 1 < r) : a ≤ a + 1 := by
  apply Fin.le_of_lt
  exact Fin.lt_succ' (a := a) (h_a_add_1 := h_a_add_1)
end
end

-- Module 109/1686: CompPoly.Data.Nat.Bitwise
/-
Copyright (c) 2025 CompPoly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Quang Dao
-/
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Bit operations on natural numbers

Naming convention:
- ..._getBit_1 or _eq_one : the value of getBit is 1 at the specified bit(s)
- getBit_of_... : the value of getBit is the value of the specified bit(s), under some preconditions
-/

public section

open NNReal ENat

section ENNReal
open ENNReal
variable {a b c d : ℝ≥0∞} {r p q : ℝ≥0}
-- Reference: `FormulaRabbit81`'s PR: https://github.com/leanprover-community/mathlib4/commit/2452ad7288de553bc1201969ed13782affaf3459

-- lemma ENNReal.div_lt_div_iff_left (hc₀ : c ≠ 0) (hc : c ≠ ∞) : a / c < b / c ↔ a < b :=
--   ENNReal.mul_lt_mul_right (by simpa) (by simpa)

-- @[gcongr]
-- lemma ENNReal.div_lt_div_right (hc₀ : c ≠ 0) (hc : c ≠ ∞) (hab : a < b) : a / c < b / c :=
--   (ENNReal.div_lt_div_iff_left hc₀ hc).2 hab

lemma ENNReal.coe_NNRat_coe_NNReal (x : ℚ≥0) : (x : ENNReal) = ((x : ℝ≥0) : ENNReal) := by rfl
-- We can use `NNRat.cast_div` or so after `ENNReal.coe_NNRat_coe_NNReal`

lemma ENNReal.coe_Nat_coe_NNRat (x : ℕ) : (x : ENNReal) = ((x : ℚ≥0) : ENNReal) := by rfl
-- We can use `NNRat.cast_div` or so after `ENNReal.coe_NNRat_coe_NNReal`

end ENNReal

namespace Nat

-- #eval Nat.popCount 13

end Nat
end
end

-- Module 110/1686: CompPoly.Univariate.NTT.Transform
/-
Copyright (c) 2026 CompPoly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salih Erdem Koçak, Doran Pamukçu
-/
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Shared radix-2 NTT transform

This file provides the root-parametric bit-reversal and butterfly machinery used
by forward and inverse radix-2 NTTs.
-/

public section

namespace CompPoly
namespace CPolynomial
namespace NTT
namespace Transform

variable {R : Type*} [Field R]

/-- Reverse the lowest `bits` bits of `i`. -/
def bitRevNat : Nat → Nat → Nat
  | 0, _ => 0
  | bits + 1, i => ((i &&& 1) <<< bits) ||| bitRevNat bits (i >>> 1)

/-- Apply bit-reversal permutation to an evaluation array. -/
def bitRevPermute (D : Domain R) (a : Array R) : Array R :=
  Array.ofFn (fun i : D.Idx => a.getD (bitRevNat D.logN i.1) 0)

def butterflyInnerStep
    (blockSize half : Nat) (wm : R) (block j : Nat) (st : Array R × R) : Array R × R :=
  let acc := st.1
  let w := st.2
  let i0 := block * blockSize + j
  let i1 := i0 + half
  let u := acc.getD i0 0
  let t := w * acc.getD i1 0
  (((acc.set! i0 (u + t)).set! i1 (u - t)), w * wm)

def butterflyBlockStep
    (blockSize half : Nat) (wm : R) (block : Nat) (acc : Array R) : Array R :=
  (Nat.rec (motive := fun _ => Array R × R)
    (acc, (1 : R))
    (fun j st => butterflyInnerStep blockSize half wm block j st)
    half).1

/-- One butterfly stage of the iterative radix-2 transform. -/
def butterflyStage (D : Domain R) (stage : Nat) (a : Array R) : Array R := Id.run do
  let blockSize : Nat := 2 ^ (stage + 1)
  let half : Nat := 2 ^ stage
  let wm := D.omega ^ (D.n / blockSize)
  let mut acc := a
  for block in [0:D.n / blockSize] do
    let mut st : Array R × R := (acc, (1 : R))
    for j in [0:half] do
      st := butterflyInnerStep blockSize half wm block j st
    acc := st.1
  return acc

/--
Pure structural-recursive specification of one butterfly stage.

This matches the imperative control flow of `butterflyStage`, but replaces the
`for` loops with explicit `Nat.rec` recursors.
-/
def butterflyStageSpec (D : Domain R) (stage : Nat) (a : Array R) : Array R :=
  let blockSize : Nat := 2 ^ (stage + 1)
  let half : Nat := 2 ^ stage
  let wm := D.omega ^ (D.n / blockSize)
  Nat.rec (motive := fun _ => Array R)
    a
    (fun block acc => butterflyBlockStep blockSize half wm block acc)
    (D.n / blockSize)

/-- Run all radix-2 butterfly stages (complexity: `O(n log n)`). -/
def runStages (D : Domain R) (a : Array R) : Array R := Id.run do
  let mut acc := a
  for stage in [0:D.logN] do
    acc := butterflyStage D stage acc
  return acc

end Transform
end NTT
end CPolynomial
end CompPoly
end
end

-- Module 111/1686: CompPoly.Univariate.NTT.Forward
/-
Copyright (c) 2026 CompPoly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salih Erdem Koçak, Doran Pamukçu
-/
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Forward NTT

This file provides spec-level forward NTT definitions together with an
iterative radix-2 implementation.
-/

public section

open scoped BigOperators

namespace CompPoly
namespace CPolynomial
namespace NTT
namespace Forward

variable {R : Type*} [Field R]

open Transform

/--
Proof-oriented stagewise specification for the forward transform.

`forwardStageSpec D completed a` means: start from the bit-reversed input `a`,
then apply exactly the first `completed` radix-2 butterfly stages.
-/
def forwardStageSpec (D : Domain R) (completed : Nat) (a : Array R) : Array R :=
  Nat.rec (bitRevPermute D a) (fun stage acc => butterflyStage D stage acc) completed

/--
Stagewise pure specification built from `butterflyStageSpec`.

This removes the mutable-array implementation details but still mirrors the
radix-2 control flow exactly.
-/
def forwardStagePureSpec (D : Domain R) (completed : Nat) (a : Array R) : Array R :=
  Nat.rec (bitRevPermute D a) (fun stage acc => butterflyStageSpec D stage acc) completed

@[simp] theorem forwardStageSpec_zero (D : Domain R) (a : Array R) :
    forwardStageSpec D 0 a = bitRevPermute D a := rfl

@[simp] theorem forwardStageSpec_succ (D : Domain R) (stage : Nat) (a : Array R) :
    forwardStageSpec D (stage + 1) a =
      butterflyStage D stage (forwardStageSpec D stage a) := rfl

@[simp] theorem forwardStagePureSpec_zero (D : Domain R) (a : Array R) :
    forwardStagePureSpec D 0 a = bitRevPermute D a := rfl

@[simp] theorem forwardStagePureSpec_succ (D : Domain R) (stage : Nat) (a : Array R) :
    forwardStagePureSpec D (stage + 1) a =
      butterflyStageSpec D stage (forwardStagePureSpec D stage a) := rfl

/-- Intended fast implementation entry point for NTT. -/
@[inline] def forwardImpl (D : Domain R) (p : CPolynomial.Raw R) : Array R :=
  Transform.runStages D (Transform.bitRevPermute D p)

end Forward
end NTT
end CPolynomial
end CompPoly
end
end

-- Module 112/1686: CompPoly.Univariate.NTT.Inverse
/-
Copyright (c) 2026 CompPoly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salih Erdem Koçak, Doran Pamukçu
-/
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Inverse NTT

This file provides inverse NTT APIs and correctness statement.
-/

public section

open scoped BigOperators

namespace CompPoly
namespace CPolynomial
namespace NTT
namespace Inverse

variable {R : Type*} [Field R]

/-- Apply the final `n⁻¹` normalization for the inverse transform. -/
def normalize (D : Domain R) (a : Array R) : Array R :=
  Array.ofFn (fun i : D.Idx => D.nInv * a.getD i.1 0)

/-- Intended fast implementation entry point for inverse NTT. -/
def inverseImpl (D : Domain R) (v : Array R) : CPolynomial.Raw R :=
  normalize D (Transform.runStages D.inverse (Transform.bitRevPermute D.inverse v))

end Inverse
end NTT
end CPolynomial
end CompPoly
end
end

-- Module 113/1686: CompPoly.Univariate.NTT.FastMul
/-
Copyright (c) 2026 CompPoly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salih Erdem Koçak, Doran Pamukçu
-/
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Fast Multiplication via NTT

This file wires forward NTT, pointwise multiplication, and inverse NTT into a
spec/implementation pipeline.
-/

public section

namespace CompPoly
namespace CPolynomial
namespace NTT
namespace FastMul

variable {R : Type*} [Field R]

/-- Pointwise multiplication in evaluation form. -/
@[inline] def pointwiseMul (D : Domain R) (a b : Array R) : Array R :=
  Array.ofFn (fun i : D.Idx => a.getD i.1 0 * b.getD i.1 0)

section RawMul

variable [BEq R] [LawfulBEq R]

namespace Raw

/--
Raw implementation pipeline for NTT-based multiplication.

Correctness as ordinary polynomial multiplication requires
`Domain.fits D p q`; see `fastMulImpl_trim_eq_mul`. Without this precondition,
this function only exposes the raw NTT pipeline result, which may include cyclic
wraparound and has no product-correctness guarantee. The output is not trimmed;
use `FastMul.fastMulImpl` for the canonical public API.
-/
@[inline] def fastMulImpl (D : Domain R) (p q : CPolynomial.Raw R) : CPolynomial.Raw R :=
  let pHat := Forward.forwardImpl D p
  let qHat := Forward.forwardImpl D q
  let cHat := pointwiseMul D pHat qHat
  let c := Inverse.inverseImpl D cHat
  Domain.truncate (Domain.requiredLength p q) c

end Raw

/--
Implementation pipeline for NTT-based multiplication as a canonical polynomial.

Correctness as ordinary polynomial multiplication requires
`Domain.fits D p.val q.val`; see `fastMulImpl_eq_mul`. Without this precondition,
the raw NTT computation may include cyclic wraparound before canonicalization.
-/
@[inline] def fastMulImpl (D : Domain R) (p q : CPolynomial R) : CPolynomial R :=
  ⟨(Raw.fastMulImpl D p.val q.val).trim,
    CPolynomial.Raw.Trim.isCanonical_trim (Raw.fastMulImpl D p.val q.val)⟩

end RawMul

end FastMul
end NTT

end CPolynomial
end CompPoly
end
end

-- Module 114/1686: CompPoly.Univariate.NTT.FastMulLow
/-
Copyright (c) 2026 CompPoly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Valerii Huhnin
-/
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Low Product via NTT

This file exposes an NTT-backed `Raw.MulLowContext` for computing the low
coefficients of a raw polynomial product.
-/

public section

namespace CompPoly
namespace CPolynomial
namespace NTT
namespace FastMulLow

variable {R : Type*} [Field R] [BEq R] [LawfulBEq R]

def run
    (bestDomainForLength? : (requiredLen : Nat) →
      Option (FittingDomain R requiredLen))
    (k : Nat) (p q : CPolynomial.Raw R) : CPolynomial.Raw R :=
  match bestDomainForLength?
      (Domain.requiredLength (CPolynomial.Raw.truncate k p) (CPolynomial.Raw.truncate k q)) with
  | some ⟨D, _⟩ =>
      CPolynomial.Raw.truncate k
        (FastMul.Raw.fastMulImpl D (CPolynomial.Raw.truncate k p)
          (CPolynomial.Raw.truncate k q))
  | none =>
      (CPolynomial.Raw.MulLowContext.convolution (R := R)).mulLow k p q

end FastMulLow
end NTT
end CPolynomial
end CompPoly
end
end

-- Module 115/1686: CompPoly.Univariate.NTTFast.Plan
/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Valerii Huhnin
-/
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Planned NTTFast multiplication

This file adds a reusable `NTTFast` plan that caches domain-derived data for
repeated NTT-based multiplication.
-/

public section

namespace CompPoly
namespace CPolynomial
namespace NTTFast

variable {R : Type*} [Field R]

/-- Cached domain data for repeated NTTFast multiplications. -/
structure Plan (R : Type*) [Field R] where
  domain : NTT.Domain R
  inverseDomain : NTT.Domain R
  nInv : R
  twiddles : Array (Array R)
  inverseTwiddles : Array (Array R)

namespace Plan

/-- Precompute the twiddle powers used by one radix-2 stage. -/
def twiddlePowers (D : NTT.Domain R) (stage : Nat) : Array R := Id.run do
  let blockSize : Nat := 2 ^ (stage + 1)
  let half : Nat := 2 ^ stage
  let wm := D.omega ^ (D.n / blockSize)
  let mut powers := #[]
  let mut w := (1 : R)
  for _ in [0:half] do
    powers := powers.push w
    w := w * wm
  return powers

/-- Precompute the per-stage twiddle table for a domain. -/
def twiddleTable (D : NTT.Domain R) : Array (Array R) :=
  Array.ofFn (fun stage : Fin D.logN ↦ twiddlePowers D stage.1)

/-- Build a reusable plan from an NTT domain. -/
def ofDomain (D : NTT.Domain R) : Plan R :=
  { domain := D
    inverseDomain := D.inverse
    nInv := D.nInv
    twiddles := twiddleTable D
    inverseTwiddles := twiddleTable D.inverse }

/-- Inner DIT butterfly loop for one block. -/
def butterflyDITInner
    (twiddles : Array R) (limit : Nat) (j i0 i1 : Nat) (acc : Array R) : Array R :=
  if j < limit then
    let w := twiddles.getD j 0
    let u := acc.getD i0 0
    let t := w * acc.getD i1 0
    let acc := (acc.set! i0 (u + t)).set! i1 (u - t)
    butterflyDITInner twiddles limit (j + 1) (i0 + 1) (i1 + 1) acc
  else
    acc
termination_by limit - j
decreasing_by omega

/-- Outer DIT butterfly loop over blocks. -/
def butterflyDITBlocks
    (twiddles : Array R) (blockSize half blocks : Nat) (block : Nat) (acc : Array R) :
    Array R :=
  if block < blocks then
    let base := block * blockSize
    let acc := butterflyDITInner twiddles half 0 base (base + half) acc
    butterflyDITBlocks twiddles blockSize half blocks (block + 1) acc
  else
    acc
termination_by blocks - block
decreasing_by omega

/-- One butterfly stage using precomputed twiddle powers for that stage. -/
def butterflyStageWithTwiddles
    (D : NTT.Domain R) (stage : Nat) (twiddles : Array R) (a : Array R) : Array R :=
  let blockSize : Nat := 2 ^ (stage + 1)
  let half : Nat := 2 ^ stage
  butterflyDITBlocks twiddles blockSize half (D.n / blockSize) 0 a

/-- Inner fused DIT loop for two adjacent radix-2 stages. -/
def butterflyDITRadix4Inner
    (twiddlesLow twiddlesHigh : Array R) (limit : Nat) (j i0 i1 i2 i3 : Nat)
    (acc : Array R) : Array R :=
  if j < limit then
    let wLow := twiddlesLow.getD j 0
    let wHigh0 := twiddlesHigh.getD j 0
    let wHigh1 := twiddlesHigh.getD (j + limit) 0
    let x0 := acc.getD i0 0
    let x1 := acc.getD i1 0
    let x2 := acc.getD i2 0
    let x3 := acc.getD i3 0
    let t1 := wLow * x1
    let t3 := wLow * x3
    let a0 := x0 + t1
    let a1 := x0 - t1
    let a2 := x2 + t3
    let a3 := x2 - t3
    let u2 := wHigh0 * a2
    let u3 := wHigh1 * a3
    let acc := (((acc.set! i0 (a0 + u2)).set! i1 (a1 + u3)).set! i2 (a0 - u2)).set! i3
      (a1 - u3)
    butterflyDITRadix4Inner twiddlesLow twiddlesHigh limit (j + 1) (i0 + 1) (i1 + 1)
      (i2 + 1) (i3 + 1) acc
  else
    acc
termination_by limit - j
decreasing_by omega

/-- Outer fused DIT loop over radix-4 blocks. -/
def butterflyDITRadix4Blocks
    (twiddlesLow twiddlesHigh : Array R) (blockSize quarter blocks block : Nat)
    (acc : Array R) : Array R :=
  if block < blocks then
    let base := block * blockSize
    let acc := butterflyDITRadix4Inner twiddlesLow twiddlesHigh quarter 0 base
      (base + quarter) (base + 2 * quarter) (base + 3 * quarter) acc
    butterflyDITRadix4Blocks twiddlesLow twiddlesHigh blockSize quarter blocks (block + 1) acc
  else
    acc
termination_by blocks - block
decreasing_by omega

/-- Run two adjacent DIT radix-2 stages as one radix-4 pass. -/
def butterflyRadix4StageWithTwiddles
    (D : NTT.Domain R) (lowStage : Nat) (twiddlesLow twiddlesHigh : Array R)
    (a : Array R) : Array R :=
  let blockSize : Nat := 2 ^ (lowStage + 2)
  let quarter : Nat := 2 ^ lowStage
  butterflyDITRadix4Blocks twiddlesLow twiddlesHigh blockSize quarter (D.n / blockSize) 0 a

/-- Run DIT stages using fused radix-4 passes where possible. -/
def runStagesRadix4WithTwiddles (D : NTT.Domain R) (twiddles : Array (Array R)) (a : Array R) :
    Array R := Id.run do
  let mut acc := a
  let pairs := D.logN / 2
  for pass in [0:pairs] do
    let lowStage := 2 * pass
    let highStage := lowStage + 1
    acc := butterflyRadix4StageWithTwiddles D lowStage (twiddles.getD lowStage #[])
      (twiddles.getD highStage #[]) acc
  if D.logN % 2 = 1 then
    acc := butterflyStageWithTwiddles D (D.logN - 1) (twiddles.getD (D.logN - 1) #[]) acc
  return acc

/-- Inner DIF butterfly loop for one block. -/
def butterflyDIFInner
    (twiddles : Array R) (limit : Nat) (j i0 i1 : Nat) (acc : Array R) : Array R :=
  if j < limit then
    let w := twiddles.getD j 0
    let u := acc.getD i0 0
    let v := acc.getD i1 0
    let acc := (acc.set! i0 (u + v)).set! i1 (w * (u - v))
    butterflyDIFInner twiddles limit (j + 1) (i0 + 1) (i1 + 1) acc
  else
    acc
termination_by limit - j
decreasing_by omega

/-- Outer DIF butterfly loop over blocks. -/
def butterflyDIFBlocks
    (twiddles : Array R) (blockSize half blocks : Nat) (block : Nat) (acc : Array R) :
    Array R :=
  if block < blocks then
    let base := block * blockSize
    let acc := butterflyDIFInner twiddles half 0 base (base + half) acc
    butterflyDIFBlocks twiddles blockSize half blocks (block + 1) acc
  else
    acc
termination_by blocks - block
decreasing_by omega

/--
One decimation-in-frequency butterfly stage using precomputed twiddle powers.

This accepts natural-order data and, when run from large stages down to small
stages, produces bit-reversed evaluation order.
-/
def butterflyStageDIFWithTwiddles
    (D : NTT.Domain R) (stage : Nat) (twiddles : Array R) (a : Array R) : Array R :=
  let blockSize : Nat := 2 ^ (stage + 1)
  let half : Nat := 2 ^ stage
  butterflyDIFBlocks twiddles blockSize half (D.n / blockSize) 0 a

/-- Inner paired DIF butterfly loop for one block. -/
def butterflyDIFPairInner
    (twiddles : Array R) (limit : Nat) (j i0 i1 : Nat) (accA accB : Array R) :
    Array R × Array R :=
  if j < limit then
    let w := twiddles.getD j 0
    let uA := accA.getD i0 0
    let vA := accA.getD i1 0
    let accA := (accA.set! i0 (uA + vA)).set! i1 (w * (uA - vA))
    let uB := accB.getD i0 0
    let vB := accB.getD i1 0
    let accB := (accB.set! i0 (uB + vB)).set! i1 (w * (uB - vB))
    butterflyDIFPairInner twiddles limit (j + 1) (i0 + 1) (i1 + 1) accA accB
  else
    (accA, accB)
termination_by limit - j
decreasing_by omega

/-- Outer paired DIF butterfly loop over blocks. -/
def butterflyDIFPairBlocks
    (twiddles : Array R) (blockSize half blocks block : Nat) (accA accB : Array R) :
    Array R × Array R :=
  if block < blocks then
    let base := block * blockSize
    let (accA, accB) := butterflyDIFPairInner twiddles half 0 base (base + half) accA accB
    butterflyDIFPairBlocks twiddles blockSize half blocks (block + 1) accA accB
  else
    (accA, accB)
termination_by blocks - block
decreasing_by omega

/-- One paired DIF butterfly stage using precomputed twiddle powers. -/
def butterflyStageDIFPairWithTwiddles
    (D : NTT.Domain R) (stage : Nat) (twiddles : Array R) (a b : Array R) :
    Array R × Array R :=
  let blockSize : Nat := 2 ^ (stage + 1)
  let half : Nat := 2 ^ stage
  butterflyDIFPairBlocks twiddles blockSize half (D.n / blockSize) 0 a b

/-- Inner fused DIF loop for two adjacent radix-2 stages. -/
def butterflyDIFRadix4Inner
    (twiddlesHigh twiddlesLow : Array R) (limit : Nat) (j i0 i1 i2 i3 : Nat)
    (acc : Array R) : Array R :=
  if j < limit then
    let wHigh0 := twiddlesHigh.getD j 0
    let wHigh1 := twiddlesHigh.getD (j + limit) 0
    let wLow := twiddlesLow.getD j 0
    let x0 := acc.getD i0 0
    let x1 := acc.getD i1 0
    let x2 := acc.getD i2 0
    let x3 := acc.getD i3 0
    let a0 := x0 + x2
    let a2 := wHigh0 * (x0 - x2)
    let a1 := x1 + x3
    let a3 := wHigh1 * (x1 - x3)
    let acc := (((acc.set! i0 (a0 + a1)).set! i1 (wLow * (a0 - a1))).set! i2
      (a2 + a3)).set! i3 (wLow * (a2 - a3))
    butterflyDIFRadix4Inner twiddlesHigh twiddlesLow limit (j + 1) (i0 + 1) (i1 + 1)
      (i2 + 1) (i3 + 1) acc
  else
    acc
termination_by limit - j
decreasing_by omega

/-- Outer fused DIF loop over radix-4 blocks. -/
def butterflyDIFRadix4Blocks
    (twiddlesHigh twiddlesLow : Array R) (blockSize quarter blocks block : Nat)
    (acc : Array R) : Array R :=
  if block < blocks then
    let base := block * blockSize
    let acc := butterflyDIFRadix4Inner twiddlesHigh twiddlesLow quarter 0 base
      (base + quarter) (base + 2 * quarter) (base + 3 * quarter) acc
    butterflyDIFRadix4Blocks twiddlesHigh twiddlesLow blockSize quarter blocks (block + 1) acc
  else
    acc
termination_by blocks - block
decreasing_by omega

/-- Run two adjacent DIF radix-2 stages as one radix-4 pass. -/
def butterflyRadix4StageDIFWithTwiddles
    (D : NTT.Domain R) (lowStage : Nat) (twiddlesHigh twiddlesLow : Array R)
    (a : Array R) : Array R :=
  let blockSize : Nat := 2 ^ (lowStage + 2)
  let quarter : Nat := 2 ^ lowStage
  butterflyDIFRadix4Blocks twiddlesHigh twiddlesLow blockSize quarter (D.n / blockSize) 0 a

/-- Run DIF stages using fused radix-4 passes where possible. -/
def runStagesDIFRadix4WithTwiddles
    (D : NTT.Domain R) (twiddles : Array (Array R)) (a : Array R) : Array R := Id.run do
  let mut acc := a
  let pairs := D.logN / 2
  for pass in [0:pairs] do
    let highStage := D.logN - 1 - 2 * pass
    let lowStage := highStage - 1
    acc := butterflyRadix4StageDIFWithTwiddles D lowStage (twiddles.getD highStage #[])
      (twiddles.getD lowStage #[]) acc
  if D.logN % 2 = 1 then
    acc := butterflyStageDIFWithTwiddles D 0 (twiddles.getD 0 #[]) acc
  return acc

/-- Inner paired fused DIF loop for two adjacent radix-2 stages. -/
def butterflyDIFRadix4PairInner
    (twiddlesHigh twiddlesLow : Array R) (limit : Nat) (j i0 i1 i2 i3 : Nat)
    (accA accB : Array R) : Array R × Array R :=
  if j < limit then
    let wHigh0 := twiddlesHigh.getD j 0
    let wHigh1 := twiddlesHigh.getD (j + limit) 0
    let wLow := twiddlesLow.getD j 0
    let x0A := accA.getD i0 0
    let x1A := accA.getD i1 0
    let x2A := accA.getD i2 0
    let x3A := accA.getD i3 0
    let a0A := x0A + x2A
    let a2A := wHigh0 * (x0A - x2A)
    let a1A := x1A + x3A
    let a3A := wHigh1 * (x1A - x3A)
    let accA := (((accA.set! i0 (a0A + a1A)).set! i1 (wLow * (a0A - a1A))).set! i2
      (a2A + a3A)).set! i3 (wLow * (a2A - a3A))
    let x0B := accB.getD i0 0
    let x1B := accB.getD i1 0
    let x2B := accB.getD i2 0
    let x3B := accB.getD i3 0
    let a0B := x0B + x2B
    let a2B := wHigh0 * (x0B - x2B)
    let a1B := x1B + x3B
    let a3B := wHigh1 * (x1B - x3B)
    let accB := (((accB.set! i0 (a0B + a1B)).set! i1 (wLow * (a0B - a1B))).set! i2
      (a2B + a3B)).set! i3 (wLow * (a2B - a3B))
    butterflyDIFRadix4PairInner twiddlesHigh twiddlesLow limit (j + 1) (i0 + 1)
      (i1 + 1) (i2 + 1) (i3 + 1) accA accB
  else
    (accA, accB)
termination_by limit - j
decreasing_by omega

/-- Outer paired fused DIF loop over radix-4 blocks. -/
def butterflyDIFRadix4PairBlocks
    (twiddlesHigh twiddlesLow : Array R) (blockSize quarter blocks block : Nat)
    (accA accB : Array R) : Array R × Array R :=
  if block < blocks then
    let base := block * blockSize
    let (accA, accB) := butterflyDIFRadix4PairInner twiddlesHigh twiddlesLow quarter 0
      base (base + quarter) (base + 2 * quarter) (base + 3 * quarter) accA accB
    butterflyDIFRadix4PairBlocks twiddlesHigh twiddlesLow blockSize quarter blocks
      (block + 1) accA accB
  else
    (accA, accB)
termination_by blocks - block
decreasing_by omega

/-- Run two adjacent paired DIF radix-2 stages as one radix-4 pass. -/
def butterflyRadix4StageDIFPairWithTwiddles
    (D : NTT.Domain R) (lowStage : Nat) (twiddlesHigh twiddlesLow : Array R)
    (a b : Array R) : Array R × Array R :=
  let blockSize : Nat := 2 ^ (lowStage + 2)
  let quarter : Nat := 2 ^ lowStage
  butterflyDIFRadix4PairBlocks twiddlesHigh twiddlesLow blockSize quarter (D.n / blockSize)
    0 a b

/-- Run paired DIF stages using fused radix-4 passes where possible. -/
def runStagesDIFRadix4PairWithTwiddles
    (D : NTT.Domain R) (twiddles : Array (Array R)) (a b : Array R) :
    Array R × Array R := Id.run do
  let mut accA := a
  let mut accB := b
  let pairs := D.logN / 2
  for pass in [0:pairs] do
    let highStage := D.logN - 1 - 2 * pass
    let lowStage := highStage - 1
    let (nextA, nextB) := butterflyRadix4StageDIFPairWithTwiddles D lowStage
      (twiddles.getD highStage #[]) (twiddles.getD lowStage #[]) accA accB
    accA := nextA
    accB := nextB
  if D.logN % 2 = 1 then
    let (nextA, nextB) := butterflyStageDIFPairWithTwiddles D 0 (twiddles.getD 0 #[]) accA
      accB
    accA := nextA
    accB := nextB
  return (accA, accB)

/-- Forward transform through a reusable plan. -/
@[inline] def forwardImpl (P : Plan R) (p : CPolynomial.Raw R) : Array R :=
  runStagesDIFRadix4WithTwiddles P.domain P.twiddles (NTT.loadNaturalArray P.domain p)

/-- Forward-transform two multiplication inputs through the same stage loops. -/
@[inline] def forwardPairImpl (P : Plan R) (p q : CPolynomial.Raw R) : Array R × Array R :=
  runStagesDIFRadix4PairWithTwiddles P.domain P.twiddles (NTT.loadNaturalArray P.domain p)
    (NTT.loadNaturalArray P.domain q)

/-- Apply the cached inverse-domain normalization factor. -/
@[inline] def normalize (P : Plan R) (a : Array R) : Array R :=
  Array.ofFn (fun i : P.domain.Idx ↦ P.nInv * a.getD i.1 0)

/-- Inverse transform through a reusable plan. -/
@[inline] def inverseImpl (P : Plan R) (v : Array R) : CPolynomial.Raw R :=
  normalize P (runStagesRadix4WithTwiddles P.inverseDomain P.inverseTwiddles v)

namespace Raw

/-- Raw planned pipeline for NTT-based multiplication. -/
@[inline] def fastMulImpl [BEq R]
    (P : Plan R) (p q : CPolynomial.Raw R) : CPolynomial.Raw R :=
  let (pHat, qHat) := forwardPairImpl P p q
  let cHat := NTT.FastMul.pointwiseMul P.domain pHat qHat
  let c := inverseImpl P cHat
  NTT.Domain.truncate (NTT.Domain.requiredLength p q) c

end Raw

/-- Planned pipeline for NTT-based multiplication as a canonical polynomial. -/
@[inline] def fastMulImpl [BEq R] [LawfulBEq R]
    (P : Plan R) (p q : CPolynomial R) : CPolynomial R :=
  let raw := Raw.fastMulImpl P p.val q.val
  ⟨raw.trim, CPolynomial.Raw.Trim.isCanonical_trim raw⟩

end Plan
end NTTFast
end CPolynomial
end CompPoly
end
end

-- Module 116/1686: CompPoly.Univariate.NTTFast.FastMul
/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Valerii Huhnin
-/
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Fast multiplication via NTT

This file exposes the one-shot `NTTFast` multiplication entry point. It builds an
`NTTFast.Plan` for the given domain and runs the planned multiplication pipeline.
-/

public section

namespace CompPoly
namespace CPolynomial
namespace NTTFast

variable {R : Type*} [Field R]

namespace Raw

/--
Raw pipeline for NTT-based multiplication.

Correctness as ordinary polynomial multiplication requires `NTT.Domain.fits D p q`.
This raw API deliberately does not trim.
-/
@[inline] def fastMulImpl [BEq R]
    (D : NTT.Domain R) (p q : CPolynomial.Raw R) : CPolynomial.Raw R :=
  let plan := Plan.ofDomain D
  Plan.Raw.fastMulImpl plan p q

end Raw

/-- Pipeline for NTT-based multiplication as a canonical polynomial. -/
@[inline] def fastMulImpl [BEq R] [LawfulBEq R]
    (D : NTT.Domain R) (p q : CPolynomial R) : CPolynomial R :=
  let plan := Plan.ofDomain D
  Plan.fastMulImpl plan p q

end NTTFast
end CPolynomial
end CompPoly
end
end

-- Module 117/1686: CompPoly.Univariate.NTTFast.Correctness.Basic
/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Valerii Huhnin
-/
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Basic NTTFast correctness facts

Cached-plan well-formedness, twiddle-table facts, and shared proof helpers for
`NTTFast` correctness.
-/

public section
namespace CompPoly
namespace CPolynomial
namespace NTTFast

open scoped BigOperators

variable {R : Type*} [Field R]

namespace Plan

/-- Loading raw coefficients into a domain-sized array is `Array.ofFn` with zero padding. -/
theorem loadNaturalArray_eq (D : NTT.Domain R) (a : Array R) :
    NTT.loadNaturalArray D a = Array.ofFn (fun i : D.Idx ↦ a.getD i.1 0) := by
  rfl

end Plan

end NTTFast
end CPolynomial
end CompPoly
end
end

-- Module 118/1686: CompPoly.Univariate.NTTFast.FastMulLow
/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Valerii Huhnin
-/
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Low Product via NTTFast

This file exposes an `NTTFast`-backed `Raw.MulLowContext` for computing the low
coefficients of a raw polynomial product.
-/

public section

namespace CompPoly
namespace CPolynomial
namespace NTTFast
namespace FastMulLow

variable {R : Type*} [Field R] [BEq R] [LawfulBEq R]

def run
    (bestDomainForLength? : (requiredLen : Nat) →
      Option (NTT.FittingDomain R requiredLen))
    (k : Nat) (p q : CPolynomial.Raw R) : CPolynomial.Raw R :=
  match bestDomainForLength?
      (NTT.Domain.requiredLength (CPolynomial.Raw.truncate k p)
        (CPolynomial.Raw.truncate k q)) with
  | some ⟨D, _⟩ =>
      CPolynomial.Raw.truncate k
        (Raw.fastMulImpl D (CPolynomial.Raw.truncate k p)
          (CPolynomial.Raw.truncate k q))
  | none =>
      (CPolynomial.Raw.MulLowContext.convolution (R := R)).mulLow k p q

end FastMulLow
end NTTFast
end CPolynomial
end CompPoly
end
end

-- Module 119/1686: CompPoly.Univariate.Raw.Context
/-
Copyright (c) 2026 CompPoly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Valerii Huhnin
-/
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Raw Univariate Algorithm Contexts

Array-level execution dictionaries for reusable raw univariate polynomial
kernels.
-/

public section

namespace CompPoly

namespace CPolynomial

namespace Raw

variable {R : Type*}

/-- Internal raw multiplication backend for array-level polynomial kernels. -/
structure MulContext (R : Type*) [Semiring R] [BEq R] [LawfulBEq R] where
  /-- Multiply two raw polynomials, returning the trimmed raw product. -/
  mul : CPolynomial.Raw R → CPolynomial.Raw R → CPolynomial.Raw R
  /-- The backend agrees with raw polynomial multiplication. -/
  mul_eq_mul : ∀ p q, mul p q = p * q

/-- Internal raw monic-remainder backend for array-level polynomial kernels. -/
structure ModContext (R : Type*) [Field R] [BEq R] [LawfulBEq R] where
  /-- Reduce the first raw polynomial modulo the second raw monic divisor. -/
  modByMonic : CPolynomial.Raw R → CPolynomial.Raw R → CPolynomial.Raw R
  /-- The backend agrees with raw monic remainders for canonical raw inputs. -/
  modByMonic_eq_modByMonic :
    ∀ p q, p.trim = p → q.trim = q → modByMonic p q = CPolynomial.Raw.modByMonic p q

namespace MulContext

end MulContext

namespace ModContext

end ModContext

end Raw

end CPolynomial

end CompPoly
end
end

-- Module 120/1686: CompPoly.Univariate.Roots.Context
/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Valerii Huhnin
-/
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Finite-Field Root Contexts

Explicit contexts for executable univariate root finding over finite fields.
The algorithms use the cardinality carried here; downstream proofs use the
finite-field and splitter contracts without unfolding concrete implementations.
-/

public section

namespace CompPoly

namespace CPolynomial

namespace Roots

namespace FiniteField

/-- Finite-field facts needed by executable root extraction. -/
structure FiniteFieldContext (F : Type*) [Field F] where
  q : Nat
  finite : Finite F
  card_eq : Nat.card F = q
  frobenius_fixed : ∀ a : F, a ^ q = a

/-- A polynomial represented as a nonconstant linear factor. -/
def IsLinearFactor {F : Type*} [Field F] (factor : CPolynomial F) : Prop :=
  factor.val.size ≤ 2 ∧ factor.coeff 1 ≠ 0

/-- A linear factor whose extracted root is `a`. -/
def IsLinearRootFactorCandidate {F : Type*} [Field F]
    (factor : CPolynomial F) (a : F) : Prop :=
  IsLinearFactor factor ∧ factor.coeff 0 + factor.coeff 1 * a = 0

/-- A deterministic splitter for squarefree products of linear factors.

The executable function consumes the field cardinality and the current factor.
Completeness of the public root backend depends on splitter completeness for
every linear-factor product reached by the recursion.
-/
structure LinearFactorProductSplitter (F : Type*) [Field F] [BEq F] [LawfulBEq F] where
  splitLinearFactors : Nat → CPolynomial F → Array (CPolynomial F)
  /--
  The precondition under which `complete` is claimed for the splitter input.

  Root backends should establish this predicate for the field-root product they
  pass to the splitter. Executable splitters may remain defensive outside this
  predicate, but completeness is only part of the contract under it.
  -/
  validInput : Nat → CPolynomial F → Prop := fun _ _ ↦ True
  sound :
    ∀ q p factor,
      factor ∈ (splitLinearFactors q p).toList →
        IsLinearFactor factor
  complete :
    ∀ q p a,
      validInput q p →
        p ≠ 0 →
        CPolynomial.eval a p = 0 →
          ∃ factor,
            factor ∈ (splitLinearFactors q p).toList ∧
              IsLinearRootFactorCandidate factor a

end FiniteField

end Roots

end CPolynomial

end CompPoly
end
end

-- Module 121/1686: CompPoly.Univariate.Roots.Correctness
/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Valerii Huhnin
-/
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Finite-Field Root Correctness

Theorem statements and certified context constructors for the executable
finite-field root backend.
-/

public section

namespace CompPoly

namespace CPolynomial

private theorem Raw.toPoly_smul_m0120 {F : Type*} [Field F] [BEq F] [LawfulBEq F]
    (c : F) (p : CPolynomial.Raw F) :
    (CPolynomial.Raw.smul c p).toPoly = c • p.toPoly := by
  ext i
  rw [Polynomial.coeff_smul]
  rw [CPolynomial.Raw.coeff_toPoly, CPolynomial.Raw.coeff_toPoly]
  exact CPolynomial.Raw.smul_coeff c p i

private theorem Raw.eval_smul {F : Type*} [Field F] [BEq F] [LawfulBEq F]
    (c a : F) (p : CPolynomial.Raw F) :
    (CPolynomial.Raw.smul c p).eval a = c * p.eval a := by
  rw [← CPolynomial.Raw.eval_toPoly_eq_eval, Raw.toPoly_smul_m0120]
  rw [Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
    CPolynomial.Raw.eval_toPoly_eq_eval]

private theorem Raw.eval_mul {F : Type*} [Field F] [BEq F] [LawfulBEq F]
    (a : F) (p q : CPolynomial.Raw F) :
    (p * q).eval a = p.eval a * q.eval a := by
  rw [← CPolynomial.Raw.eval_toPoly_eq_eval, CPolynomial.Raw.toPoly_mul,
    Polynomial.eval_mul, CPolynomial.Raw.eval_toPoly_eq_eval,
    CPolynomial.Raw.eval_toPoly_eq_eval]

private theorem Raw.eval_C {F : Type*} [Field F] (a c : F) :
    (CPolynomial.Raw.C c).eval a = c := by
  rw [← CPolynomial.Raw.eval_toPoly_eq_eval]
  simp [CPolynomial.Raw.toPoly_C]

namespace Roots

namespace FiniteField

end FiniteField

end Roots

end CPolynomial

end CompPoly
end
end

-- Module 122/1686: Mathproof.Meta.Problem18CompPolySolver20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Executable finite-field root decision using the pinned CompPoly backend.
The conversion to Mathlib appears only in correctness theorems.
-/
namespace Mathproof.Problem18CompPolySolver20260930
open CompPoly
open scoped Polynomial
variable {K : Type*} [Field K] [BEq K] [LawfulBEq K] [DecidableEq K]

/-- Use the exact division identity: this CompPoly revision's mod function
returns a scaled remainder when the divisor is not monic. -/
def remainder (f p : CPolynomial K) : CPolynomial K := p - f * CPolynomial.div p f

theorem remainder_toPoly (f p : CPolynomial K) :
    (remainder f p).toPoly = p.toPoly % f.toPoly := by
  rw [remainder, CPolynomial.toPoly_sub, CPolynomial.toPoly_mul,
    CPolynomial.div_toPoly_eq_div, EuclideanDomain.mod_eq_sub_mul_div]

def modBits (f x : CPolynomial K) : List Bool → CPolynomial K × ℕ
  | [] => (remainder f 1, 0)
  | b :: bs =>
    let r := modBits f x bs
    let s := remainder f (r.1*r.1)
    if b then (remainder f (s * remainder f x), r.2+2) else (s,r.2+1)

def modularPower (f x : CPolynomial K) (n : ℕ) : CPolynomial K × ℕ :=
  modBits f x n.bits

theorem modBits_toPoly (f x : CPolynomial K) (bs : List Bool) :
    ((modBits f x bs).1.toPoly, (modBits f x bs).2) =
      Problem18UnivariateSolver20260930.modBits f.toPoly x.toPoly bs := by
  induction bs with
  | nil => simp only [modBits, Problem18UnivariateSolver20260930.modBits,
      remainder_toPoly, CPolynomial.toPoly_one]
  | cons b bs ih =>
    have ih1 := congrArg Prod.fst ih
    have ih2 := congrArg Prod.snd ih
    dsimp only at ih1 ih2
    cases b <;> simp only [modBits, Problem18UnivariateSolver20260930.modBits,
      Bool.false_eq_true, ↓reduceIte, remainder_toPoly, CPolynomial.toPoly_mul,
      ih1, ih2]

theorem modularPower_toPoly (f x : CPolynomial K) (n : ℕ) :
    (modularPower f x n).1.toPoly =
      (Problem18UnivariateSolver20260930.modularPower f.toPoly x.toPoly n).1 :=
  congrArg Prod.fst (modBits_toPoly f x n.bits)

end Mathproof.Problem18CompPolySolver20260930
end

