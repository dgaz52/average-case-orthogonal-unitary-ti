/-
Copyright (c) 2026 David Ganz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported to the module system in 2026. For third-party work see NOTICE.
-/
module
public import Mathlib

@[expose] public section
set_option linter.all false

-- Module 33/1686: Mathproof.Meta.Problem18OrthogonalAssembly20260929
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Full-row-rank rectangular orthogonal tensor recovery

An exact Gram criterion for every rectangular format and every field. This is
one algebraic recovery branch; no average-case density or runtime is claimed.
-/

namespace Problem18OrthogonalAssembly

open Matrix
variable {K : Type*} [Field K]
variable {a b c : ℕ}

def IsOrthogonal {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n K) : Prop := P.transpose * P = 1

private theorem orthogonal_mul_transpose {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n K} (hP : IsOrthogonal P) :
    P * P.transpose = 1 := mul_eq_one_comm.mp hP

private theorem orthogonal_transpose_m0032 {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n K) (hP : IsOrthogonal P) :
    IsOrthogonal P.transpose := by
  simpa only [IsOrthogonal, Matrix.transpose_transpose] using
    orthogonal_mul_transpose hP

private theorem matrix_rightInverse_exists_m0032
    {i j : Type*} [Fintype i] [Fintype j] [DecidableEq i] [DecidableEq j]
    (X : Matrix i j K) (hX : X.rank = Fintype.card i) :
    ∃ E : Matrix j i K, X * E = 1 := by
  have hr : (Matrix.toLin' X).range = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Matrix.toLin'_apply']
    change X.rank = Module.finrank K (i → K)
    simpa only [Module.finrank_pi] using hX
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective (Matrix.toLin' X) hr
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
  exact hg

private theorem gram_recovery_from_source_m0032
    {i j : Type*} [Fintype i] [Fintype j] [DecidableEq i]
    (X Y : Matrix i j K) (E : Matrix j i K)
    (hE : X * E = 1) (hg : X.transpose * X = Y.transpose * Y) :
    IsOrthogonal (Y * E) ∧ (Y * E) * X = Y := by
  have hQ : (Y * E).transpose * (Y * E) = 1 := by
    calc
      (Y * E).transpose * (Y * E) =
          E.transpose * (Y.transpose * Y) * E := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = E.transpose * (X.transpose * X) * E := by rw [hg]
      _ = (X * E).transpose * (X * E) := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hE]; simp
  have hF : Y * (E * (Y * E).transpose) = 1 := by
    rw [← Matrix.mul_assoc]
    exact mul_eq_one_comm.mp hQ
  have hFy : (E * (Y * E).transpose).transpose * Y.transpose = 1 := by
    rw [← Matrix.transpose_mul, hF, Matrix.transpose_one]
  have hy : Y = (E * (Y * E).transpose).transpose * (X.transpose * X) := by
    rw [hg, ← Matrix.mul_assoc, hFy, Matrix.one_mul]
  refine ⟨hQ, ?_⟩
  calc
    (Y * E) * X =
        (((E * (Y * E).transpose).transpose * (X.transpose * X)) * E) * X := by
          rw [← hy]
    _ = (E * (Y * E).transpose).transpose * X.transpose * (X * E) * X := by
      simp only [Matrix.mul_assoc]
    _ = (E * (Y * E).transpose).transpose * (X.transpose * X) := by
      rw [hE, Matrix.mul_one, Matrix.mul_assoc]
    _ = Y := hy.symm

abbrev RectTensor (a b c : ℕ) (K : Type*) :=
  Matrix (Fin c) (Fin a × Fin b) K

def rectAction (P : Matrix (Fin a) (Fin a) K)
    (Q : Matrix (Fin b) (Fin b) K)
    (R : Matrix (Fin c) (Fin c) K)
    (A : RectTensor a b c K) : RectTensor a b c K :=
  R * A * (Matrix.kronecker P Q).transpose

def RectOrthogonalEquivalent (A B : RectTensor a b c K) : Prop :=
  ∃ (P : Matrix (Fin a) (Fin a) K)
    (Q : Matrix (Fin b) (Fin b) K)
    (R : Matrix (Fin c) (Fin c) K),
    IsOrthogonal P ∧ IsOrthogonal Q ∧ IsOrthogonal R ∧ rectAction P Q R A = B

end Problem18OrthogonalAssembly
end

-- Module 35/1686: FormalConjecturesForMathlib.Computability.BitstringEncoding
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Bitstring encodings

This section provides a type`class`-inferrable version of
Mathlib's `Computability.Encoding`, specialized to the alphabet `Bool`.

Making it a `class` makes it easier to quickly ask if a function is computable in polynomial time,
without having to explicitly pass around the encoding (See `IsPolyTime`).

We set up instances for common types like Bool, ℕ, ℤ, ℚ,
and instance derivations for `Prod` and `List` types,
so that we obtain instances for many common types appearing in algorithms and complexity theory.

While different references may choose different encodings, generally our encodings should be
polytime-transcodable with any other reasonable binary encoding for a given type.
Thus, while it may not be obvious without further examination
which of several essentially equivalent encodings of a type is being used,
we can at least be sure that for functions between types with `BitstringEncoding` instances,
formalizations of questions of polynomial-time computability will capture the intended meaning.
-/

public section

open Computability

section BitstringEncodings

/-- A canonical encoding of a type as bitstrings (`List Bool`).

This is a class version of Mathlib's `Computability.Encoding`, specialized to the
alphabet `Bool`. -/
class BitstringEncoding α extends Computability.Encoding α Bool

namespace BitstringEncoding

variable {α β : Type*}

/-- The encoding function of the canonical `BitstringEncoding` of `α`. -/
def bitEncode [BitstringEncoding α] (a : α) : List Bool := toEncoding.encode a

/-- The decoding function of the canonical `BitstringEncoding` of `α`. -/
def bitDecode [BitstringEncoding α] (l : List Bool) : Option α := toEncoding.decode l

/-- Decoding is a left inverse of encoding. -/
@[simp]
theorem bitDecode_bitEncode [BitstringEncoding α] (a : α) : bitDecode (bitEncode a) = some a :=
  toEncoding.decode_encode a

/- ## Ground instances -/

/-- `ℕ` is encoded by its (little-endian) binary representation, as in
`Computability.encodeNat`. -/
instance : BitstringEncoding ℕ where
  encode := Computability.encodeNat
  decode l := some (Computability.decodeNat l)
  decode_encode n := congrArg some (Computability.decode_encodeNat n)

/-- `Bool` is encoded as a singleton bitstring. -/
instance : BitstringEncoding Bool where
  encode b := [b]
  decode l := match l with
    | [b] => some b
    | _ => none
  decode_encode _ := rfl

/- ## Self-delimiting blocks

To concatenate encodings of multipartite data structures,
we need each piece to announce its own end.
`delimit` writes each payload bit `b` as `true :: b :: ·` and terminates with `false`;
`undelimit` parses one such block off the front of the input. -/

/-- Make a bitstring self-delimiting: each payload bit `b` becomes the two bits
`[true, b]`, and the block is terminated by `false`. -/
def delimit : List Bool → List Bool
  | [] => [false]
  | b :: l => true :: b :: delimit l

/-- Parse one self-delimiting block from the front of the input, returning the payload
and the remaining input. -/
def undelimit : List Bool → Option (List Bool × List Bool)
  | false :: rest => some ([], rest)
  | true :: b :: input => (undelimit input).map fun p => (b :: p.1, p.2)
  | _ => none

@[simp]
theorem undelimit_delimit (l rest : List Bool) :
    undelimit (delimit l ++ rest) = some (l, rest) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimit, undelimit, ih]

@[simp]
theorem length_delimit (l : List Bool) : (delimit l).length = 2 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimit, ih, Nat.mul_succ, Nat.add_assoc]

/-- Parse a sequence of self-delimiting blocks, using `fuel` to bound the number of blocks.

This is the auxiliary, fuel-carrying implementation of `undelimitBlocks`; since every block
is nonempty, `input.length` is always enough fuel. -/
def undelimitBlocksAux : ℕ → List Bool → Option (List (List Bool))
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, input =>
    -- `p.1` is the parsed block and `p.2` the remaining input; using projections rather than a
    -- pattern-matching lambda keeps the body free of matchers.
    (undelimit input).bind fun p => (undelimitBlocksAux fuel p.2).map (p.1 :: ·)

/-- Parse a sequence of self-delimiting blocks off the front of the input.

Since every block is nonempty, `input.length` bounds the number of blocks, so it always
suffices as fuel for `undelimitBlocksAux`. -/
def undelimitBlocks (input : List Bool) : Option (List (List Bool)) :=
  undelimitBlocksAux input.length input

theorem length_le_length_flatten_delimit (l : List (List Bool)) :
    l.length ≤ ((l.map delimit).flatten).length := by
  induction l with
  | nil => simp
  | cons b t ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
      length_delimit]
    rw [Nat.add_comm t.length 1]
    exact Nat.add_le_add (Nat.le_add_left _ _) ih

theorem undelimitBlocksAux_flatten_delimit (l : List (List Bool)) (fuel : ℕ)
    (hfuel : l.length ≤ fuel) : undelimitBlocksAux fuel ((l.map delimit).flatten) = some l := by
  induction l generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons b t ih =>
    rw [List.length_cons] at hfuel
    cases fuel with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hfuel)
    | succ fuel =>
      rw [List.map_cons, List.flatten_cons]
      have step := ih fuel (Nat.le_of_succ_le_succ hfuel)
      have parse := undelimit_delimit b ((t.map delimit).flatten)
      have unfoldStep (x : Bool) (xs : List Bool) :
          undelimitBlocksAux (fuel + 1) (x :: xs) =
            (undelimit (x :: xs)).bind (fun p =>
              (undelimitBlocksAux fuel p.2).map (p.1 :: ·)) := rfl
      cases b <;> simp only [delimit, List.cons_append, List.nil_append] at parse ⊢ <;>
        rw [unfoldStep, parse] <;> simp [step]

theorem undelimitBlocks_flatten_delimit (l : List (List Bool)) :
    undelimitBlocks ((l.map delimit).flatten) = some l :=
  undelimitBlocksAux_flatten_delimit l _ (length_le_length_flatten_delimit l)

@[simp]
theorem mapM_bitDecode_map_bitEncode [BitstringEncoding α] (l : List α) :
    (l.map bitEncode).mapM bitDecode = some l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

/- ## Derived instances -/

/-- A list is encoded as the concatenation of self-delimiting blocks for its elements. -/
instance [BitstringEncoding α] : BitstringEncoding (List α) where
  encode l := ((l.map bitEncode).map delimit).flatten
  decode input := (undelimitBlocks input).bind (·.mapM bitDecode)
  decode_encode l := by
    rw [undelimitBlocks_flatten_delimit (l.map bitEncode)]
    exact mapM_bitDecode_map_bitEncode l

end BitstringEncoding

end BitstringEncodings
end
end

-- Module 36/1686: FormalConjecturesForMathlib.Computability.Complexity
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Complexity Classes

This file contains formal definitions of notions from complexity theory,
including the complexity classes P, NP, and coNP.

*References:*
- Sanjeev Arora and Boaz Barak. Computational Complexity: A Modern Approach.
  Cambridge University Press, 2009.
-/

public section

open Computability Turing

namespace ComplexityTheory

/--
The type of decision problems.

We define these as functions from lists of booleans to booleans,
implicitly assuming the usual encodings.
-/
abbrev DecisionProblem := List Bool → Bool

/--
The type of complexity classes. We define these as sets of decision problems.
-/
abbrev ComplexityClass := Set DecisionProblem

/--
`IsPolyTimeWithEncoding ea eb f` asserts that `f` is computable in polynomial time
when its input and output are encoded via the given `Encoding`s `ea` and `eb`.
-/
def IsPolyTimeWithEncoding {α β Γα Γβ : Type} (ea : Encoding α Γα) (eb : Encoding β Γβ)
    (f : α → β) :=
  Nonempty (TM2ComputableInPolyTime ea.encode eb.encode f)

/--
A function is polynomial-time computable when it is `IsPolyTimeWithEncoding`
for the canonical `Bool`-alphabet encodings of its domain and codomain
as given by the `BitstringEncoding` typeclass.
-/
def IsPolyTime {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (f : α → β) : Prop :=
  IsPolyTimeWithEncoding (BitstringEncoding.toEncoding (α := α)) (BitstringEncoding.toEncoding (α := β)) f

/- ## Class definitions -/

/--
The class P is the set of decision problems
decidable in polynomial time by a deterministic Turing machine.
-/
def P : ComplexityClass :=
  { L | IsPolyTime L }

end ComplexityTheory
end
end

-- Module 37/1686: Mathproof.Meta.Problem18OperationalMachine20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Concrete operational semantics for the open Problem 18 root contract.
A finite program chooses one of two finite stack-machine instructions per fair
coin. Time is the number of executed instructions, never a supplied annotation.
This module defines a target model; it does not implement tensor isomorphism. -/
namespace Mathproof.Problem18OperationalMachine20260930
open scoped BigOperators

structure CoinMachine extends Turing.TM2ComputableAux Bool Bool where
  program : Bool → tm.Λ → Turing.TM2.Stmt tm.Γ tm.Λ tm.σ
  alphabetFinite : ∀ k, Fintype (tm.Γ k)

def run (M : CoinMachine) (input : List Bool) (coins : List Bool) : M.tm.Cfg :=
  coins.foldl (fun c bit => (Turing.TM2.step (M.program bit) c).getD c)
    (Turing.initList M.tm (input.map M.inputAlphabet.symm))

def halted (M : CoinMachine) (input coins : List Bool) : Bool :=
  (run M input coins).l.isNone

def output (M : CoinMachine) (input coins : List Bool) : List Bool :=
  ((run M input coins).stk M.tm.k₁).map M.outputAlphabet

def encodeAnswer : Option Bool → List Bool
  | none => []
  | some b => [b]

/-- Every finite halting computation gives the specified answer. -/
def ZeroError (M : CoinMachine) (input : List Bool) (answer : Option Bool) : Prop :=
  ∀ coins, halted M input coins = true → output M input coins = encodeAnswer answer

/-- The exact probability of still running after n independent fair coins. -/
noncomputable def survival (M : CoinMachine) (input : List Bool) (n : ℕ) : ℝ :=
  ((Finset.univ.filter (fun coins : Fin n → Bool =>
    halted M input (List.ofFn coins) = false)).card : ℝ) / (2 : ℝ)^n

/-- Bounded finite partial sums of the survival series specify an expected
step bound, including almost-sure termination; no arbitrary time function occurs. -/
def ExpectedStepsLE (M : CoinMachine) (input : List Bool) (bound : ℝ) : Prop :=
  ∀ N : ℕ, (∑ n ∈ Finset.range N, survival M input n) ≤ bound

@[simp] theorem run_nil (M : CoinMachine) (input : List Bool) :
    run M input [] = Turing.initList M.tm (input.map M.inputAlphabet.symm) := rfl

end Mathproof.Problem18OperationalMachine20260930
end

section
namespace Mathproof.Problem18AllFormatRoot20260930
open scoped BigOperators Matrix
open Mathproof.Problem18OperationalMachine20260930
open Problem18OrthogonalAssembly

/-- A power-basis finite-field representation. The input contains only the
prime, degree, monic modulus coefficients and tensor coordinates, never an
operation table. All equations here validate representation data. -/
structure FieldPresentation (K : Type) [Field K] where
  p : ℕ
  e : ℕ
  prime : p.Prime
  degree_pos : 0 < e
  characteristic : CharP K p
  generator : K
  modulus : Fin e → Fin p
  coordinate : K ≃ (Fin e → Fin p)
  coordinate_spec : ∀ x : K,
    x = ∑ i : Fin e, ((coordinate x i).val : K) * generator ^ i.val
  modulus_spec : generator ^ e +
    ∑ i : Fin e, ((modulus i).val : K) * generator ^ i.val = 0

def tensorCoordinates {K : Type} [Field K] (F : FieldPresentation K)
    {a b c : ℕ} (A : RectTensor a b c K) : List ℕ :=
  (List.finRange c).flatMap fun k =>
    (List.finRange a).flatMap fun i =>
      (List.finRange b).flatMap fun j =>
        (List.finRange F.e).map fun t => (F.coordinate (A k (i,j)) t).val

def header {K : Type} [Field K] (F : FieldPresentation K)
    (unitary : Bool) (q a b c : ℕ) : List ℕ :=
  [unitary.toNat, q, F.p, F.e, a, b, c] ++ (List.finRange F.e).map (fun i => (F.modulus i).val)

def sourceBits {K : Type} [Field K] (F : FieldPresentation K)
    (unitary : Bool) (q : ℕ) {a b c : ℕ} (A : RectTensor a b c K) : List Bool :=
  BitstringEncoding.bitEncode (0 :: (header F unitary q a b c ++ tensorCoordinates F A))

def queryBits {K : Type} [Field K] (F : FieldPresentation K)
    (unitary : Bool) (q : ℕ) {a b c : ℕ} (A B : RectTensor a b c K) : List Bool :=
  BitstringEncoding.bitEncode
    (1 :: (header F unitary q a b c ++ tensorCoordinates F A ++ tensorCoordinates F B))

def isometry {K : Type} [Field K] {n : ℕ} (unitary : Bool) (q : ℕ)
    (P : Matrix (Fin n) (Fin n) K) : Prop :=
  if unitary then (P.map (fun x => x^q)).transpose * P = 1 else IsOrthogonal P

/-- Exact standard O_I action or the standard q-Frobenius unitary action. -/
def equivalent {K : Type} [Field K] {a b c : ℕ} (unitary : Bool) (q : ℕ)
    (A B : RectTensor a b c K) : Prop :=
  ∃ (P : Matrix (Fin a) (Fin a) K) (Q : Matrix (Fin b) (Fin b) K)
    (R : Matrix (Fin c) (Fin c) K),
    isometry unitary q P ∧ isometry unitary q Q ∧ isometry unitary q R ∧
    rectAction P Q R A = B

def validSize (K : Type) [Fintype K] (unitary : Bool) (q : ℕ) : Prop :=
  if unitary then
    (∃ p k : ℕ, p.Prime ∧ 0 < k ∧ q = p^k) ∧ Fintype.card K = q*q
  else q = Fintype.card K

def median (a b c : ℕ) : ℕ := a+b+c - min a (min b c) - max a (max b c)

noncomputable def goodDensity {K : Type} [Field K] [Fintype K]
    (F : FieldPresentation K) (recognize : List Bool → Bool)
    (unitary : Bool) (q a b c : ℕ) : ℝ := by
  classical
  exact ((Finset.univ.filter (fun A : RectTensor a b c K =>
    recognize (sourceBits F unitary q A) = true)).card : ℝ) /
      Fintype.card (RectTensor a b c K)

noncomputable def requiredAnswer {K : Type} [Field K]
    (F : FieldPresentation K) (recognize : List Bool → Bool)
    (unitary : Bool) (q : ℕ) {a b c : ℕ} (A B : RectTensor a b c K) : Option Bool := by
  classical
  exact if recognize (sourceBits F unitary q A) then
    some (decide (equivalent unitary q A B)) else none

/-- The uniform root conclusion for one represented field and format. -/
def FormatConclusion {K : Type} [Field K] [Fintype K]
    (F : FieldPresentation K) (recognize : List Bool → Bool) (M : CoinMachine)
    (c₀ C : ℝ) (B₀ timeConstant timeExponent : ℕ)
    (unitary : Bool) (q a b c : ℕ) : Prop :=
  (∀ A B : RectTensor a b c K, equivalent unitary q A B →
    recognize (sourceBits F unitary q A) = recognize (sourceBits F unitary q B)) ∧
  c₀ / q ≤ goodDensity F recognize unitary q a b c ∧
  (2 ≤ a → 2 ≤ b → 2 ≤ c →
    1 - goodDensity F recognize unitary q a b c ≤
      min 1 (C * (1 + Real.log (median a b c)) / Real.sqrt (median a b c))) ∧
  (median a b c < B₀ → ∀ A : RectTensor a b c K,
    recognize (sourceBits F unitary q A) = true) ∧
  (∀ A B : RectTensor a b c K,
    ZeroError M (queryBits F unitary q A B) (requiredAnswer F recognize unitary q A B) ∧
    ExpectedStepsLE M (queryBits F unitary q A B)
      (timeConstant * (((a*b*c+1)*(q.size+1)) : ℝ)^timeExponent))

/-- One machine and uniform constants, before quantifying over fields
or dimensions. All algorithms and runtime proofs are existential outputs. -/
def AllFormatRoot : Prop :=
  ∃ (recognize : List Bool → Bool) (M : CoinMachine) (c₀ C : ℝ)
    (B₀ timeConstant timeExponent : ℕ),
    0 < c₀ ∧ 0 < C ∧ 0 < B₀ ∧
    ComplexityTheory.IsPolyTime recognize ∧
    ∀ (K : Type) [Field K] [Fintype K],
      Nonempty (FieldPresentation K) ∧
      ∀ (F : FieldPresentation K) (unitary : Bool) (q a b c : ℕ),
        validSize K unitary q → 0 < a → 0 < b → 0 < c →
        FormatConclusion F recognize M c₀ C B₀ timeConstant timeExponent unitary q a b c

end Mathproof.Problem18AllFormatRoot20260930
end

