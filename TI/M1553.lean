/-
Copyright (c) 2026 David Ganz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported to the module system in 2026. For third-party work see NOTICE.
-/
module
public import TI.M1391
public import TI.M1457

import all Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Defs

@[expose] public section
set_option linter.all false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 160000

-- Module 1536/1686: Mathproof.Meta.Problem18PairLargeTape20261004
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# PAIR-LARGE: computable tape-safety checks

`noRead` and `Com.NoWrite` are propositions; these Boolean mirrors let large
fixed programs be certified tape-silent by kernel evaluation.
-/

set_option autoImplicit false

namespace Mathproof.Problem18PairLargeTape20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning Problem18IMPFieldLayout20261001

def readFree : Com → Bool
  | .read _ => false
  | .seq c d => readFree c && readFree d
  | .ite _ c d => readFree c && readFree d
  | .while _ c => readFree c
  | _ => true

def writeFree : Com → Bool
  | .write _ => false
  | .seq c d => writeFree c && writeFree d
  | .ite _ c d => writeFree c && writeFree d
  | .while _ c => writeFree c
  | _ => true

theorem noRead_of : ∀ c : Com, readFree c = true → noRead c
  | .skip, _ => trivial
  | .assign _ _, _ => trivial
  | .store _ _ _, _ => trivial
  | .read _, h => absurd h (by simp [readFree])
  | .write _, _ => trivial
  | .seq c d, h => by
    simp only [readFree, Bool.and_eq_true] at h
    exact ⟨noRead_of c h.1, noRead_of d h.2⟩
  | .ite _ c d, h => by
    simp only [readFree, Bool.and_eq_true] at h
    exact ⟨noRead_of c h.1, noRead_of d h.2⟩
  | .while _ c, h => noRead_of c h

theorem noWrite_of : ∀ c : Com, writeFree c = true → c.NoWrite
  | .skip, _ => trivial
  | .assign _ _, _ => trivial
  | .store _ _ _, _ => trivial
  | .read _, _ => trivial
  | .write _, h => absurd h (by simp [writeFree])
  | .seq c d, h => by
    simp only [writeFree, Bool.and_eq_true] at h
    exact ⟨noWrite_of c h.1, noWrite_of d h.2⟩
  | .ite _ c d, h => by
    simp only [writeFree, Bool.and_eq_true] at h
    exact ⟨noWrite_of c h.1, noWrite_of d h.2⟩
  | .while _ c, h => noWrite_of c h

/-- Tape frame of a run of a read-free, write-free command. -/
theorem tape_frame {B K : Nat} {c : Com} {σ τ : Env} (h : Run B c σ τ K)
    (hr : readFree c = true) (hw : writeFree c = true) : τ.inp = σ.inp ∧ τ.out = σ.out :=
  ⟨(run_frame h).2.2.2.1 (noRead_of c hr), (run_frame h).2.2.2.2 (noWrite_of c hw)⟩

end Mathproof.Problem18PairLargeTape20261004
end

-- Module 1550/1686: Mathproof.Meta.Problem18PairLargeSemantic20261004
section
/-!
# PAIR-LARGE: the certified large pair decision, in machine-ready form

* `pairAnswer_eq_sorted`: on every route-3 accepted P37 query the exact answer is
  `rawLargeCheck` on the sorted pair (the procedure certified by
  `Problem18LargeRootDecision20261001.rawLargeCheck_correct`).
* `first_gram`: the returned first intertwiner `X` satisfies `X^* X = dx • 1`,
  `dx ≠ 0`, hence `X⁻¹ = dx⁻¹ • X^*` (`first_inverse`), which is how the machine
  undoes the first factor without a matrix-inversion routine.
* `kernelLeCheck_iff_witness`: the row-space inclusion test is decided by the
  existing uniform kernel-witness machine: `v` lies in the row space of `P` iff the
  witness of the column matrix `[v | Pᵀ]` has nonzero first coordinate.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mathproof.Problem18PairLargeSemantic20261004

open Matrix
open Mathproof.Problem18AllFormatRoot20260930
open Problem18OrthogonalAssembly (RectTensor rectAction)
open Problem18TensorSorting20261001
open Problem18LargeRootPredicate20261001 Problem18LargeRootDecision20261001
open Problem18ExecutableIntertwiner20261001

/-! ## The route-3 answer is the certified sorted procedure -/

theorem sourceCheck_large {K : Type} [Field K] [Fintype K]
    [BEq K] [LawfulBEq K] [DecidableEq K]
    (cutoff : Nat) (u : Bool) (q : Nat) {a b c : Nat}
    (A : RectTensor a b c K)
    (hbranch : Problem18EncodedSourceCheck20261001.branch cutoff a b c = 3) :
    Mathproof.Problem18TypedSourceCheck20261001.sourceCheck cutoff u q A =
      rawCheck u q (tensorEquiv (sortOrder a b c) A) := by
  have hmiddle : ¬(shape (sortOrder a b c) a b c).2.1 < cutoff := by
    intro hm
    simp [Problem18EncodedSourceCheck20261001.branch,hm] at hbranch
  have hfirst : (shape (sortOrder a b c) a b c).1 ≠ 1 := by
    intro hf
    simp [Problem18EncodedSourceCheck20261001.branch,hmiddle,hf] at hbranch
  simp [Mathproof.Problem18TypedSourceCheck20261001.sourceCheck,
    Mathproof.Problem18TypedSourceCheck20261001.sortedCheck,hmiddle,hfirst]

open Mathproof.Problem18P37DispatchBridge20261004 Mathproof.Problem18P37BranchSlots20261004

/-- The sorted procedure on a P37 query (classical decidable equality). -/
noncomputable def sortedCheck (x : Query) : Bool := by
  classical
  have hp := shape_positive (sortOrder x.a x.b x.c) x.positiveA x.positiveB x.positiveC
  exact rawLargeCheck hp.1 hp.2.1 x.unitary x.fieldData.presentation.p x.q
    (tensorEquiv (sortOrder x.a x.b x.c) x.source)
    (tensorEquiv (sortOrder x.a x.b x.c) x.target)

theorem accepted_rawGood {B : Nat} (x : Query)
    (hbranch : Problem18EncodedSourceCheck20261001.branch B x.a x.b x.c = 3)
    (hacc : accepted B x = true) :
    RawGood x.unitary x.q (tensorEquiv (sortOrder x.a x.b x.c) x.source) := by
  classical
  letI : BEq x.fieldData.carrier := instBEqOfDecidableEq
  have h1 : Mathproof.Problem18TypedSourceCheck20261001.sourceCheck B x.unitary x.q
      x.source = true := by
    have := hacc
    unfold accepted at this
    convert this
  rw [sourceCheck_large B x.unitary x.q x.source hbranch] at h1
  exact (rawCheck_correct x.unitary x.q _).mp (by convert h1)

theorem pairAnswer_eq_sorted {B : Nat} (x : Query)
    (hbranch : Problem18EncodedSourceCheck20261001.branch B x.a x.b x.c = 3)
    (hacc : accepted B x = true) :
    pairAnswer x = some (sortedCheck x) := by
  classical
  have hg := accepted_rawGood x hbranch hacc
  have hp := shape_positive (sortOrder x.a x.b x.c) x.positiveA x.positiveB x.positiveC
  have hc := rawLargeCheck_correct x.fieldData.presentation hp.1 hp.2.1 x.unitary x.q x.valid
    (tensorEquiv (sortOrder x.a x.b x.c) x.source)
    (tensorEquiv (sortOrder x.a x.b x.c) x.target) hg
  rw [← tensorEquiv_equivalent] at hc
  unfold pairAnswer sortedCheck
  congr 1
  by_cases he : equivalent x.unitary x.q x.source x.target
  · rw [decide_eq_true he]; exact (hc.mpr he).symm.trans (by congr)
  · rw [decide_eq_false he]
    symm
    cases h : rawLargeCheck hp.1 hp.2.1 x.unitary x.fieldData.presentation.p x.q
        (tensorEquiv (sortOrder x.a x.b x.c) x.source)
        (tensorEquiv (sortOrder x.a x.b x.c) x.target) with
    | false => rfl
    | true => exact absurd (hc.mp h) he

/-! ## The first intertwiner is a scaled isometry -/

section Gram
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {a b c : Nat}

theorem first_gram (hb : 0 < b) (u : Bool) (q : Nat) (hv : validSize K u q)
    (A T : RectTensor a b c K) (hA : RawGood u q A) (X : Matrix (Fin b) (Fin b) K)
    (hX : intertwiner (rawFirst u q A) (rawFirst u q T) = some X) :
    rawAdjoint u q X * X = rawGram hb u q X • 1 ∧ rawGram hb u q X ≠ 0 := by
  cases u with
  | false =>
    letI : StarRing K := identityStar
    have hs : ∀ x : K, (if false then x^q else x) = star x := fun _ => rfl
    have hG := (rawGood_iff false q hs A).mp hA
    have hx : Problem18TwoIntertwinerRecovery20261001.firstSolution A T = some X := by
      rw [Problem18TwoIntertwinerRecovery20261001.firstSolution,
        ← rawFirst_eq false q hs A, ← rawFirst_eq false q hs T]
      exact hX
    have h := Problem18TwoIntertwinerRecovery20261001.firstSolution_correct hb A T hG X hx
    rw [rawAdjoint_eq false q hs, rawGram_eq false q hs]
    exact ⟨h.2.2.2, h.2.1⟩
  | true =>
    let d := Classical.choice (Problem18UnitaryRootField20260930.exists_unitaryFieldData q hv)
    letI : StarRing K := d.starRing
    have hs : ∀ x : K, (if true then x^q else x) = star x := fun x => (d.star_eq_power x).symm
    have hG := (rawGood_iff true q hs A).mp hA
    have hx : Problem18TwoIntertwinerRecovery20261001.firstSolution A T = some X := by
      rw [Problem18TwoIntertwinerRecovery20261001.firstSolution,
        ← rawFirst_eq true q hs A, ← rawFirst_eq true q hs T]
      exact hX
    have h := Problem18TwoIntertwinerRecovery20261001.firstSolution_correct hb A T hG X hx
    rw [rawAdjoint_eq true q hs, rawGram_eq true q hs]
    exact ⟨h.2.2.2, h.2.1⟩

theorem inverse_of_gram {n : Nat} (M X : Matrix (Fin n) (Fin n) K) (d : K)
    (h : M * X = d • 1) (hd : d ≠ 0) : X⁻¹ = d⁻¹ • M := by
  have h1 : (d⁻¹ • M) * X = 1 := by
    rw [Matrix.smul_mul, h, smul_smul, inv_mul_cancel₀ hd, one_smul]
  exact Matrix.inv_eq_left_inv h1

/-- The undo step as one row-major product with `M = dx⁻¹ • X^(exp)`. -/
theorem undoFirst_entry [StarRing K] (u : Bool) (q : Nat) (T : RectTensor a b c K)
    (X : Matrix (Fin b) (Fin b) K) (d : K) (hgram : rawAdjoint u q X * X = d • 1)
    (hd : d ≠ 0) (k : Fin c) (i : Fin a) (j : Fin b) :
    Problem18TwoIntertwinerRecovery20261001.undoFirst T X k (i,j) =
      ∑ j' : Fin b, T k (i,j') * (d⁻¹ * (if u then X j' j ^ q else X j' j)) := by
  have hinv := inverse_of_gram _ X d hgram hd
  simp only [Problem18TwoIntertwinerRecovery20261001.undoFirst,
    Problem18TwoIntertwinerRecovery20261001.computedInverse_eq, hinv, rectAction,
    Matrix.one_mul, Matrix.mul_apply, Matrix.transpose_apply, Matrix.kronecker_apply,
    Matrix.smul_apply, smul_eq_mul, rawAdjoint]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · apply Finset.sum_congr rfl
    intro j' _
    cases u <;> simp [Matrix.one_apply, Matrix.transpose_apply]
  · intro i' _ hi'
    apply Finset.sum_eq_zero
    intro j' _
    simp [Matrix.one_apply, Ne.symm hi']
  · intro h; exact absurd (Finset.mem_univ i) h

end Gram

/-! ## Row-space inclusion through the kernel witness -/

section Witness
variable {K : Type} [Field K] [DecidableEq K]

/-- The column matrix `[v | Pᵀ]`: column 0 is `v`, column `k+1` is row `k` of `P`. -/
def colMat {r N : Nat} (P : Matrix (Fin r) (Fin N) K) (v : Fin N → K) :
    Matrix (Fin N) (Fin (r+1)) K :=
  fun t i => Fin.cases (v t) (fun k => P k t) i

theorem colMat_mulVec {r N : Nat} (P : Matrix (Fin r) (Fin N) K) (v : Fin N → K)
    (x : Fin (r+1) → K) (t : Fin N) :
    (colMat P v *ᵥ x) t = v t * x 0 + ∑ k : Fin r, P k t * x k.succ := by
  simp [colMat, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem test_zero_iff {r N : Nat} (P : Matrix (Fin r) (Fin N) K) (v : Fin N → K) :
    Problem18EliminationKernelWitness20261001.test (colMat P v) 0 = true ↔
      ∃ y, Pᵀ *ᵥ y = v := by
  constructor
  · intro h
    obtain ⟨hm, h0⟩ := Problem18EliminationKernelWitness20261001.candidate_correct _ 0 h
    set x := Problem18EliminationKernelWitness20261001.candidate (colMat P v) 0
    refine ⟨fun k => -x k.succ, ?_⟩
    funext t
    have ht := congrFun hm t
    rw [colMat_mulVec, h0, mul_one] at ht
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at ht ⊢
    have : ∑ k : Fin r, P k t * -x k.succ = -∑ k : Fin r, P k t * x k.succ := by
      rw [← Finset.sum_neg_distrib]; congr 1; funext k; ring
    rw [this]
    linear_combination (-1 : K) * ht
  · rintro ⟨y, hy⟩
    apply Problem18EliminationKernelWitness20261001.test_complete _ 0
      (Fin.cons 1 (fun k => -y k))
    · funext t
      rw [colMat_mulVec]
      simp only [Fin.cons_zero, Fin.cons_succ, mul_one, Pi.zero_apply]
      have ht := congrFun hy t
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at ht
      rw [← ht, ← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro k _; ring
    · simp

theorem witness_zero_iff {r N : Nat} (M : Matrix (Fin N) (Fin (r+1)) K) :
    (∃ z, Problem18EliminationKernelWitness20261001.witness M = some z ∧ z 0 ≠ 0) ↔
      Problem18EliminationKernelWitness20261001.test M 0 = true := by
  constructor
  · rintro ⟨z, hz, h0⟩
    have hk := (Problem18EliminationKernelWitness20261001.witness_some M z hz).2
    apply Problem18EliminationKernelWitness20261001.test_complete M 0 ((z 0)⁻¹ • z)
    · rw [Matrix.mulVec_smul, hk, smul_zero]
    · simp [inv_mul_cancel₀ h0]
  · intro h
    refine ⟨Problem18EliminationKernelWitness20261001.candidate M 0, ?_, ?_⟩
    · unfold Problem18EliminationKernelWitness20261001.witness
      rw [List.finRange_succ, List.find?_cons_of_pos h]
      rfl
    · rw [(Problem18EliminationKernelWitness20261001.candidate_correct M 0 h).2]
      exact one_ne_zero

theorem rowCheck_iff {r N : Nat} (P : Matrix (Fin r) (Fin N) K) (v : Fin N → K) :
    (Problem18KernelBoolean20261001.rowCheck P v).1 = true ↔ ∃ y, Pᵀ *ᵥ y = v := by
  rw [Problem18KernelBoolean20261001.rowCheck_correct]
  have h := Problem18KernelBoolean20261001.dot_annihilates_kernel_iff P v
  constructor
  · intro hk
    obtain ⟨y, hy⟩ := h.mp (fun x hx => hk x hx)
    exact ⟨y, hy⟩
  · rintro ⟨y, hy⟩ x hx
    exact h.mpr ⟨y, hy⟩ x hx

/-- Exact machine form of `kernelLeCheck`: one kernel-witness call per row. -/
theorem kernelLeCheck_iff_witness {r s N : Nat} (P : Matrix (Fin r) (Fin N) K)
    (Q : Matrix (Fin s) (Fin N) K) :
    Problem18KernelBoolean20261001.kernelLeCheck P Q = true ↔
      ∀ i : Fin s, ∃ z, Problem18EliminationKernelWitness20261001.witness
        (colMat P (Q i)) = some z ∧ z 0 ≠ 0 := by
  simp only [Problem18KernelBoolean20261001.kernelLeCheck, List.all_eq_true,
    List.mem_finRange, forall_true_left, witness_zero_iff, test_zero_iff, rowCheck_iff]

end Witness

end Mathproof.Problem18PairLargeSemantic20261004
end

-- Module 1572/1686: Mathproof.Meta.Problem18PairLargeFinalAug20261004
section
/-!
# PAIR-LARGE-FINAL: the augmentation stage

`augCore`: from `c×N` values `vX` (row-major), a scalar `s` and the stored `1`, build the
`c×(N+w)` row-major matrix `[X*s | 1^w]` (`w ≤ 1`) in the work array with one field map
whose source slots are selected arithmetically (`z = t / N`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

namespace Mathproof.Problem18PairLargeFinalAug20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Problem18IMPFieldCircuit20261001
open Mathproof.Problem18PairLargeWords20261004 Mathproof.Problem18PairLargeBank20261004
open Mathproof.Problem18PairLargeStage20261004 Mathproof.Problem18PairLargeExpr20261004
open Mathproof.Problem18PairLargeFieldMap20261004
open Mathproof.Problem18PairLargeFinalLoop20261004 Mathproof.Problem18PairLargeFinalEval20261004
open Mathproof.Problem18PairLargeFinalOp20261004 Mathproof.Problem18PairLargeFinalScalar20261004
open Mathproof.Problem18PairLargeFinalNorm20261004 Mathproof.Problem18PairLargeFinalGram20261004
open Problem18ClaudeIMPSlots20261001

def aS : String := "P18.pair.final.aS"
def aSc : String := "P18.pair.final.aSc"
def aO : String := "P18.pair.final.aO"

def nwE : Expr := .add (.var rN) (.var rW)
def kE : Expr := .div (.var mIdx) nwE
def tE : Expr := .sub (.var mIdx) (.mul kE nwE)
def zE : Expr := .div tE (.var rN)
def faG : Expr := ph (.add (.mul (.sub (.lit 1) zE) (.add (.lit 2) (.add (.mul kE (.var rN)) tE))) zE)
def fbG : Expr := ph zE
def outA : Expr := ph (.add (.lit 2) cNe)
def augN : Expr := .mul (.var rC) nwE

def augCore : Com :=
  .seq reset <|
  .seq (copyBlock work canonical.mem (.var aSc) (ph (.lit 0)) (.var canonical.e)) <|
  .seq (copyBlock work canonical.mem (wo (.lit 7)) (ph (.lit 1)) (.var canonical.e)) <|
  .seq (copyBlock work canonical.mem (.var aS) (ph (.lit 2)) (wo cNe)) <|
  .seq (.assign mOut outA) <|
  .seq (.assign mCnt augN) <|
  .seq (mapLoop .multiply faG fbG) <|
    copyBlock canonical.mem work outA (.var aO) (wo augN)

section AugRun
variable {K : Type} [Field K] (F : FieldPresentation K)

/-- Entry `i` of `[X*s | 1^w]`, row-major with row length `N+w`. -/
def augF (w N : Nat) (s : K) (v : Nat → K) (i : Nat) : K :=
  if i % (N + w) < N then v (i / (N + w) * N + i % (N + w)) * s else 1

def augCost (Sn N c w x : Nat) : Nat :=
  20 * (1 + Sn * F.e) + 14 +
  (20 * (F.e * 1) + 13 + (Expr.var aSc).size + (ph (.lit 0)).size + (Expr.var canonical.e).size) +
  (20 * (F.e * 1) + 13 + (wo (.lit 7)).size + (ph (.lit 1)).size + (Expr.var canonical.e).size) +
  (20 * (F.e * (c * N)) + 13 + (Expr.var aS).size + (ph (.lit 2)).size + (wo cNe).size) +
  (1 + outA.size) + (1 + augN.size) + mapCost F .multiply faG fbG x (c * (N + w)) +
  (20 * (F.e * (c * (N + w))) + 13 + outA.size + (Expr.var aO).size + (wo augN).size)

theorem row_lt {k c t N : Nat} (hk : k < c) (ht : t < N) : k * N + t < c * N := by
  have := Nat.mul_le_mul_right N (Nat.succ_le_of_lt hk)
  rw [Nat.succ_mul] at this; omega

theorem div_lt_rows {i c n : Nat} (hn : 0 < n) (hi : i < c * n) : i / n < c := by
  rw [Nat.div_lt_iff_lt_mul hn]; exact hi

theorem aug_run {W Sn bankLen workLen N c w s sc o : Nat} {vX : Nat → K} {sv : K} {σ : Env}
    (hS : FState F W Sn bankLen workLen σ) (hN : σ.vars rN = N) (hc : σ.vars rC = c)
    (hw : σ.vars rW = w) (hw1 : w ≤ 1) (hs : σ.vars aS = s) (hsc : σ.vars aSc = sc)
    (ho : σ.vars aO = o) (hN1 : 1 ≤ N) (hc1 : 1 ≤ c)
    (hX : Vals F work σ s (c * N) vX) (hsv : Vals F work σ sc 1 (fun _ => sv))
    (hone : Vals F work σ (F.e * 7) 1 (fun _ => 1))
    (hsfit : s + F.e * (c * N) ≤ workLen) (hscfit : sc + F.e ≤ workLen) (h8 : F.e * 8 ≤ workLen)
    (hofit : o + F.e * (c * (N + w)) ≤ workLen) (hcap : 2 + c * N + c * (N + w) ≤ Sn)
    (hexp : σ.vars canonical.exp < W) :
    ∃ τ, Run W augCore σ τ (augCost F Sn N c w (σ.vars canonical.exp)) ∧
      FState F W Sn bankLen workLen τ ∧
      Vals F work τ o (c * (N + w)) (augF w N sv vX) ∧
      (∀ j, (j < o ∨ o + F.e * (c * (N + w)) ≤ j) →
        (τ.arrs work).getD j 0 = (σ.arrs work).getD j 0) ∧
      (∀ arr, arr ≠ canonical.mem → arr ≠ canonical.scratch → arr ≠ work →
        τ.arrs arr = σ.arrs arr) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have he := F.degree_pos
  have hG := hS.glob
  have hmemW := hS.mem_lt
  have hwW := hS.wword
  have hP1 : 1 ≤ c * N := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hQ : c * N ≤ c * (N + w) := Nat.mul_le_mul_left _ (by omega)
  have hcapE : F.e * (2 + c * N + c * (N + w)) ≤ Sn * F.e := by
    rw [Nat.mul_comm Sn]; exact Nat.mul_le_mul_left _ hcap
  have hsplit : F.e * (2 + c * N + c * (N + w)) = 2 * F.e + F.e * (c * N) + F.e * (c * (N + w)) := by
    ring
  have hPle : c * N ≤ F.e * (c * N) := Nat.le_mul_of_pos_left _ he
  have hQle : c * (N + w) ≤ F.e * (c * (N + w)) := Nat.le_mul_of_pos_left _ he
  have hNc : N ≤ c * N := Nat.le_mul_of_pos_left _ hc1
  have hcN : c ≤ c * N := Nat.le_mul_of_pos_right _ hN1
  have hNw : N + w ≤ c * (N + w) := Nat.le_mul_of_pos_left _ hc1
  -- reset
  obtain ⟨σ1, hr1, hG1, hV1, hz1, hv1, ha1, hi1, ho1⟩ := reset_run F hG hS.tail
  have hw1' : σ1.arrs work = σ.arrs work := ha1 _ work_ne_mem
  have k1 : ∀ x ∈ [rN, rC, rW, aS, aSc, aO, canonical.exp, memTail], σ1.vars x = σ.vars x :=
    fun x hx => hv1 x (by revert hx x; decide)
  have he1 : σ1.vars canonical.e = F.e := hG1.e_reg
  -- load s into slot 0
  have eA1 : (Expr.var aSc).evalB W σ1 = some sc := by
    rw [← hsc, ← k1 aSc (by simp)]; exact evalB_var (by rw [k1 aSc (by simp), hsc]; omega)
  have eD1 : (ph (.lit 0)).evalB W σ1 = some (F.e + 1 + F.e * 0) := by
    have := evalB_fine (B := W) (σ := σ1) (ph (.lit 0))
      (by simp only [Fine, ph, evalN, Bop.apply, he1]; omega)
    simpa [ph, evalN, he1] using this
  have eE1 : (Expr.var canonical.e).evalB W σ1 = some (F.e * 1) := by
    rw [Nat.mul_one, ← he1]; exact evalB_var (by rw [he1]; omega)
  obtain ⟨σ2, hr2, hG2, hV2, hM2, hf2, hv2, ha2, hi2, ho2⟩ := loadA_run F work work_ne_mem hG1 hV1
    (clean_of _ (by decide)) (clean_of _ (by decide)) (clean_of _ (by decide)) eA1 eD1 eE1
    (by rw [hw1']; exact hS.wlen) hwW (vals_frame F hsv hw1') (by omega) (by omega) (by omega)
  have hw2 : σ2.arrs work = σ.arrs work := (ha2 _ work_ne_mem).trans hw1'
  have k2 : ∀ x ∈ [rN, rC, rW, aS, aSc, aO, canonical.exp, memTail], σ2.vars x = σ.vars x :=
    fun x hx => (hv2 x (by revert hx x; decide)).trans (k1 x hx)
  have he2 : σ2.vars canonical.e = F.e := hG2.e_reg
  -- load 1 into slot 1
  have eA2 : (wo (.lit 7)).evalB W σ2 = some (F.e * 7) := by
    have := evalB_fine (B := W) (σ := σ2) (wo (.lit 7))
      (by simp only [Fine, wo, evalN, Bop.apply, he2]; omega)
    simpa [wo, evalN, he2] using this
  have eD2 : (ph (.lit 1)).evalB W σ2 = some (F.e + 1 + F.e * 1) := by
    have := evalB_fine (B := W) (σ := σ2) (ph (.lit 1))
      (by simp only [Fine, ph, evalN, Bop.apply, he2]; omega)
    simpa [ph, evalN, he2] using this
  have eE2 : (Expr.var canonical.e).evalB W σ2 = some (F.e * 1) := by
    rw [Nat.mul_one, ← he2]; exact evalB_var (by rw [he2]; omega)
  obtain ⟨σ3, hr3, hG3, hV3, hM3, hf3, hv3, ha3, hi3, ho3⟩ := loadA_run F work work_ne_mem hG2 hV2
    (clean_of _ (by decide)) (clean_of _ (by decide)) (clean_of _ (by decide)) eA2 eD2 eE2
    (by rw [hw2]; exact hS.wlen) hwW (vals_frame F hone hw2) (by omega) (by omega) (by omega)
  have hw3 : σ3.arrs work = σ.arrs work := (ha3 _ work_ne_mem).trans hw2
  have k3 : ∀ x ∈ [rN, rC, rW, aS, aSc, aO, canonical.exp, memTail], σ3.vars x = σ.vars x :=
    fun x hx => (hv3 x (by revert hx x; decide)).trans (k2 x hx)
  have he3 : σ3.vars canonical.e = F.e := hG3.e_reg
  -- load X into slots [2, 2+cN)
  have eA3 : (Expr.var aS).evalB W σ3 = some s := by
    rw [← hs, ← k3 aS (by simp)]; exact evalB_var (by rw [k3 aS (by simp), hs]; omega)
  have eD3 : (ph (.lit 2)).evalB W σ3 = some (F.e + 1 + F.e * 2) := by
    have := evalB_fine (B := W) (σ := σ3) (ph (.lit 2))
      (by simp only [Fine, ph, evalN, Bop.apply, he3]; omega)
    simpa [ph, evalN, he3] using this
  have eN3 : (wo cNe).evalB W σ3 = some (F.e * (c * N)) := by
    have h1 : σ3.vars rC = c := (k3 rC (by simp)).trans hc
    have h2 : σ3.vars rN = N := (k3 rN (by simp)).trans hN
    have := evalB_fine (B := W) (σ := σ3) (wo cNe)
      (by simp only [Fine, wo, cNe, evalN, Bop.apply, he3, h1, h2]
          repeat' apply And.intro
          all_goals omega)
    simpa [wo, cNe, evalN, he3, h1, h2] using this
  obtain ⟨σ4, hr4, hG4, hV4, hM4, hf4, hv4, ha4, hi4, ho4⟩ := loadA_run F work work_ne_mem hG3 hV3
    (clean_of _ (by decide)) (clean_of _ (by decide)) (clean_of _ (by decide)) eA3 eD3 eN3
    (by rw [hw3]; exact hS.wlen) hwW (vals_frame F hX hw3) hsfit (by omega) (by omega)
  have hw4 : σ4.arrs work = σ.arrs work := (ha4 _ work_ne_mem).trans hw3
  have k4 : ∀ x ∈ [rN, rC, rW, aS, aSc, aO, canonical.exp, memTail], σ4.vars x = σ.vars x :=
    fun x hx => (hv4 x (by revert hx x; decide)).trans (k3 x hx)
  have he4 : σ4.vars canonical.e = F.e := hG4.e_reg
  -- the s and 1 slots survive
  have hS0 : decode F (slice F σ4 canonical (F.e + 1 + F.e * 0)) = sv := by
    rw [slice_frame F hf4 (Or.inl (by omega)), slice_frame F hf3 (Or.inl (by omega))]
    have := hM2 0 (by omega); simpa using this
  have hS1 : decode F (slice F σ4 canonical (F.e + 1 + F.e * 1)) = 1 := by
    rw [slice_frame F hf4 (Or.inl (by omega))]
    have := hM3 0 (by omega); simpa using this
  -- map registers
  have h4c : σ4.vars rC = c := (k4 rC (by simp)).trans hc
  have h4n : σ4.vars rN = N := (k4 rN (by simp)).trans hN
  have h4w : σ4.vars rW = w := (k4 rW (by simp)).trans hw
  have eO4 : outA.evalB W σ4 = some (F.e + 1 + F.e * (2 + c * N)) := by
    have := evalB_fine (B := W) (σ := σ4) outA
      (by simp only [Fine, outA, ph, cNe, evalN, Bop.apply, he4, h4c, h4n]
          have := Nat.mul_le_mul_left F.e (show 2 + c * N ≤ 2 + c * N + c * (N + w) by omega)
          repeat' apply And.intro
          all_goals omega)
    simpa [outA, ph, cNe, evalN, he4, h4c, h4n] using this
  let σ5 := σ4.setVar mOut (F.e + 1 + F.e * (2 + c * N))
  have r5 : Run W (.assign mOut outA) σ4 σ5 (1 + outA.size) := Run.assign eO4
  have eC5 : augN.evalB W σ5 = some (c * (N + w)) := by
    have h1 : σ5.vars rC = c := by simp [σ5, show rC ≠ mOut by decide, h4c]
    have h2 : σ5.vars rN = N := by simp [σ5, show rN ≠ mOut by decide, h4n]
    have h3 : σ5.vars rW = w := by simp [σ5, show rW ≠ mOut by decide, h4w]
    have := evalB_fine (B := W) (σ := σ5) augN
      (by simp only [Fine, augN, nwE, evalN, Bop.apply, h1, h2, h3]
          repeat' apply And.intro
          all_goals omega)
    simpa [augN, nwE, evalN, h1, h2, h3] using this
  let σ6 := σ5.setVar mCnt (c * (N + w))
  have r6 : Run W (.assign mCnt augN) σ5 σ6 (1 + augN.size) := Run.assign eC5
  have hG6 : Glob F W Sn bankLen σ6 :=
    Glob.setVar F (Glob.setVar F hG4 _ _ (by decide) (by decide) (by decide)) _ _
      (by decide) (by decide) (by decide)
  have hV6 : ValidMemory F W σ6 :=
    Problem18IMPMatrixDot20261001.validMemory_setVar F
      (Problem18IMPMatrixDot20261001.validMemory_setVar F hV4 _ _ (by decide) (by decide)
        (by decide)) _ _ (by decide) (by decide) (by decide)
  have k6 : ∀ x ∈ [rN, rC, rW, aS, aSc, aO, canonical.exp, memTail], σ6.vars x = σ.vars x := by
    intro x hx
    have hx1 : x ≠ mCnt := by revert hx x; decide
    have hx2 : x ≠ mOut := by revert hx x; decide
    simp only [σ6, σ5, vars_setVar, if_neg hx1, if_neg hx2]
    exact k4 x hx
  have he6 : σ6.vars canonical.e = F.e := hG6.e_reg
  -- the selection map
  let slA : Nat → Nat := fun i =>
    if i % (N + w) < N then 2 + (i / (N + w) * N + i % (N + w)) else 1
  let slB : Nat → Nat := fun i => if i % (N + w) < N then 0 else 1
  have hslA : ∀ i < c * (N + w), slA i < 2 + c * N := by
    intro i hi
    by_cases h : i % (N + w) < N
    · simp only [slA, if_pos h]
      have := row_lt (div_lt_rows (show 0 < N + w by omega) hi) h
      omega
    · simp only [slA, if_neg h]; omega
  have hslB : ∀ i, slB i ≤ 1 := by intro i; simp only [slB]; split_ifs <;> omega
  have hsel : ∀ (ρ : Env), Agree σ6 ρ → ρ.vars mIdx < c * (N + w) →
      faG.evalB W ρ = some (F.e + 1 + F.e * slA (ρ.vars mIdx)) ∧
      fbG.evalB W ρ = some (F.e + 1 + F.e * slB (ρ.vars mIdx)) := by
    intro ρ hρ hi
    have hre : ρ.vars canonical.e = F.e := (hρ _ (by decide) (by decide)).trans he6
    have hrc : ρ.vars rC = c := (hρ _ (by decide) (by decide)).trans ((k6 rC (by simp)).trans hc)
    have hrn : ρ.vars rN = N := (hρ _ (by decide) (by decide)).trans ((k6 rN (by simp)).trans hN)
    have hrw : ρ.vars rW = w := (hρ _ (by decide) (by decide)).trans ((k6 rW (by simp)).trans hw)
    obtain ⟨i, hi_def⟩ : ∃ i, i = ρ.vars mIdx := ⟨_, rfl⟩
    rw [← hi_def] at hi ⊢
    have hpos : 0 < N + w := by omega
    have hk : i / (N + w) < c := by rw [Nat.div_lt_iff_lt_mul hpos]; exact hi
    have ht : i % (N + w) < N + w := Nat.mod_lt _ hpos
    have hsub : i - i / (N + w) * (N + w) = i % (N + w) := by
      have := Nat.div_add_mod' i (N + w); omega
    have hkm : i / (N + w) * (N + w) ≤ i := Nat.div_mul_le_self i (N + w)
    have hkd : i / (N + w) ≤ i := Nat.div_le_self _ _
    have hkN : i / (N + w) * N ≤ c * N := Nat.mul_le_mul_right _ hk.le
    have hkN' : i / (N + w) * N + N ≤ c * N := by
      have := Nat.mul_le_mul_right N (Nat.succ_le_of_lt hk); rw [Nat.succ_mul] at this; exact this
    have hbig : 2 + c * N + c * (N + w) ≤ Sn := hcap
    have hEb : ∀ m ≤ 2 + c * N + c * (N + w), F.e * m ≤ F.e * (2 + c * N + c * (N + w)) :=
      fun m hm => Nat.mul_le_mul_left _ hm
    by_cases htn : i % (N + w) < N
    · have hz : i % (N + w) / N = 0 := Nat.div_eq_of_lt htn
      have hA : slA i = 2 + (i / (N + w) * N + i % (N + w)) := by simp only [slA, if_pos htn]
      have hB : slB i = 0 := by simp only [slB, if_pos htn]
      have hm1 := hEb (2 + (i / (N + w) * N + i % (N + w))) (by omega)
      constructor
      · have := evalB_fine (B := W) (σ := ρ) faG
          (by simp only [Fine, faG, zE, tE, kE, nwE, ph, evalN, Bop.apply, hre, hrc, hrn, hrw,
                ← hi_def, hsub, hz, Nat.sub_zero, Nat.sub_self, one_mul, zero_mul, Nat.add_zero,
                Nat.zero_add]
              repeat' apply And.intro
              all_goals omega)
        simpa [faG, zE, tE, kE, nwE, ph, evalN, hre, hrc, hrn, hrw, ← hi_def, hsub, hz, hA] using this
      · have := evalB_fine (B := W) (σ := ρ) fbG
          (by simp only [Fine, fbG, zE, tE, kE, nwE, ph, evalN, Bop.apply, hre, hrc, hrn, hrw,
                ← hi_def, hsub, hz, Nat.sub_zero, Nat.sub_self, one_mul, zero_mul, Nat.add_zero,
                Nat.zero_add]
              repeat' apply And.intro
              all_goals omega)
        simpa [fbG, zE, tE, kE, nwE, ph, evalN, hre, hrc, hrn, hrw, ← hi_def, hsub, hz, hB] using this
    · have htN : i % (N + w) = N := by omega
      have hz : i % (N + w) / N = 1 := by rw [htN, Nat.div_self (by omega)]
      have hA : slA i = 1 := by simp only [slA, if_neg htn]
      have hB : slB i = 1 := by simp only [slB, if_neg htn]
      have hm1 := hEb (2 + (i / (N + w) * N + i % (N + w))) (by omega)
      constructor
      · have := evalB_fine (B := W) (σ := ρ) faG
          (by simp only [Fine, faG, zE, tE, kE, nwE, ph, evalN, Bop.apply, hre, hrc, hrn, hrw,
                ← hi_def, hsub, hz, Nat.sub_zero, Nat.sub_self, one_mul, zero_mul, Nat.add_zero,
                Nat.zero_add]
              repeat' apply And.intro
              all_goals omega)
        simpa [faG, zE, tE, kE, nwE, ph, evalN, hre, hrc, hrn, hrw, ← hi_def, hsub, hz, hA] using this
      · have := evalB_fine (B := W) (σ := ρ) fbG
          (by simp only [Fine, fbG, zE, tE, kE, nwE, ph, evalN, Bop.apply, hre, hrc, hrn, hrw,
                ← hi_def, hsub, hz, Nat.sub_zero, Nat.sub_self, one_mul, zero_mul, Nat.add_zero,
                Nat.zero_add]
              repeat' apply And.intro
              all_goals omega)
        simpa [fbG, zE, tE, kE, nwE, ph, evalN, hre, hrc, hrn, hrw, ← hi_def, hsub, hz, hB] using this
  have hEslA : ∀ i < c * (N + w), F.e * slA i + F.e ≤ F.e * (2 + c * N) := by
    intro i hi
    have := Nat.mul_le_mul_left F.e (Nat.succ_le_of_lt (hslA i hi))
    rw [Nat.mul_succ] at this; exact this
  have hEslB : ∀ i, F.e * slB i + F.e ≤ F.e * (2 + c * N) := by
    intro i
    have := Nat.mul_le_mul_left F.e (show slB i + 1 ≤ 2 + c * N by have := hslB i; omega)
    rw [Nat.mul_succ] at this; exact this
  have hsplitO : F.e * (2 + c * N) + F.e * (c * (N + w)) = F.e * (2 + c * N + c * (N + w)) := by
    ring
  obtain ⟨σ7, hr7, hG7, hV7, hv7, ha7, hi7, ho7, hf7, hval7⟩ := map_glob F .multiply faG fbG
    (A := fun i => F.e + 1 + F.e * slA i) (Bf := fun i => F.e + 1 + F.e * slB i)
    (n := c * (N + w)) (o := F.e + 1 + F.e * (2 + c * N)) hG6 hV6
    (by simp [σ6]) (by simp [σ6, σ5, show mOut ≠ mCnt by decide])
    (by rw [k6 _ (by simp)]; exact hexp) (by omega) (by omega)
    (fun i hi => by have := hEslA i hi; omega) (fun i _ => by have := hEslB i; omega)
    (fun i hi => Or.inl (by have := hEslA i hi; omega)) (fun i _ => Or.inl (by have := hEslB i; omega))
    (fun ρ hρ hi => (hsel ρ hρ hi).1) (fun ρ hρ hi => (hsel ρ hρ hi).2)
  have k7 : ∀ x ∈ [rN, rC, rW, aS, aSc, aO, canonical.exp, memTail], σ7.vars x = σ.vars x :=
    fun x hx => (hv7 x (by revert hx x; decide) (by revert hx x; decide)).trans (k6 x hx)
  have he7 : σ7.vars canonical.e = F.e := hG7.e_reg
  have hw7 : σ7.arrs work = σ.arrs work := (ha7 _ work_ne_mem work_ne_scratch).trans hw4
  -- output values
  have hOut : MemVals F σ7 (F.e + 1 + F.e * (2 + c * N)) (c * (N + w)) (augF w N sv vX) := by
    intro i hi
    rw [hval7 i hi]
    show decode F (slice F σ4 canonical _) * decode F (slice F σ4 canonical _) = _
    unfold augF
    by_cases htn : i % (N + w) < N
    · simp only [slA, slB, if_pos htn]
      rw [hS0]
      have hlt : i / (N + w) * N + i % (N + w) < c * N :=
        row_lt (div_lt_rows (show 0 < N + w by omega) hi) htn
      have h1 := hM4 _ hlt
      rw [show F.e + 1 + F.e * (2 + (i / (N + w) * N + i % (N + w))) =
        F.e + 1 + F.e * 2 + F.e * (i / (N + w) * N + i % (N + w)) by ring, h1]
    · simp only [slA, slB, if_neg htn]
      rw [hS1, one_mul]
  -- store
  have eS7 : outA.evalB W σ7 = some (F.e + 1 + F.e * (2 + c * N)) := by
    have h1 : σ7.vars rC = c := (k7 rC (by simp)).trans hc
    have h2 : σ7.vars rN = N := (k7 rN (by simp)).trans hN
    have := evalB_fine (B := W) (σ := σ7) outA
      (by simp only [Fine, outA, ph, cNe, evalN, Bop.apply, he7, h1, h2]
          have := Nat.mul_le_mul_left F.e (show 2 + c * N ≤ 2 + c * N + c * (N + w) by omega)
          repeat' apply And.intro
          all_goals omega)
    simpa [outA, ph, cNe, evalN, he7, h1, h2] using this
  have eO7 : (Expr.var aO).evalB W σ7 = some o := by
    rw [← ho, ← k7 aO (by simp)]; exact evalB_var (by rw [k7 aO (by simp), ho]; omega)
  have eN7 : (wo augN).evalB W σ7 = some (F.e * (c * (N + w))) := by
    have h1 : σ7.vars rC = c := (k7 rC (by simp)).trans hc
    have h2 : σ7.vars rN = N := (k7 rN (by simp)).trans hN
    have h3 : σ7.vars rW = w := (k7 rW (by simp)).trans hw
    have := evalB_fine (B := W) (σ := σ7) (wo augN)
      (by simp only [Fine, wo, augN, nwE, evalN, Bop.apply, he7, h1, h2, h3]
          repeat' apply And.intro
          all_goals omega)
    simpa [wo, augN, nwE, evalN, he7, h1, h2, h3] using this
  obtain ⟨σ8, r8, hG8, hW8, hf8, hl8, hv8, ha8, hi8, ho8⟩ := storeA_run F work work_ne_mem
    work_ne_bank hG7 (clean_of _ (by decide)) (clean_of _ (by decide)) (clean_of _ (by decide))
    eS7 eO7 eN7 hOut (fun j _ => hV7.coefficients _ (by rw [hG7.mem_len]; omega))
    (by omega) (by rw [hw7]; exact hS.wlen) hwW hofit
  have k8 : σ8.vars memTail = σ.vars memTail := (hv8 _ (by decide)).trans (k7 _ (by simp))
  have hexp6 : σ6.vars canonical.exp = σ.vars canonical.exp := k6 _ (by simp)
  refine ⟨σ8, ?_, FState.transfer F hS hG8 k8 (by rw [hl8, hS.wlen]), hW8, ?_, ?_, ?_, ?_⟩
  · have hall := hr1.seq (hr2.seq (hr3.seq (hr4.seq (r5.seq (r6.seq (hr7.seq r8))))))
    apply hall.mono
    rw [hexp6]
    simp only [augCost]
    omega
  · intro j hj
    rw [hf8 j hj, hw7]
  · intro arr h1 h2 h3
    rw [ha8 arr h3, ha7 arr h1 h2]
    show σ4.arrs arr = σ.arrs arr
    rw [ha4 arr h1, ha3 arr h1, ha2 arr h1, ha1 arr h1]
  · rw [hi8, hi7]; show σ4.inp = σ.inp; rw [hi4, hi3, hi2, hi1]
  · rw [ho8, ho7]; show σ4.out = σ.out; rw [ho4, ho3, ho2, ho1]

end AugRun

end Mathproof.Problem18PairLargeFinalAug20261004
end

-- Module 1573/1686: Mathproof.Meta.Problem18PairLargeFinalMath20261004
section
/-!
# PAIR-LARGE-FINAL: the final clause of the large decision, in machine form

* `finalClause`: the last step of `rawLargeCheck` as a standalone Bool, and
  `rawLargeCheck_eq_final` (definitional).
* `machineClause`: the same Bool on flattened `c × (a*b)` matrices, written with
  one uniform kernel-equality check on augmented matrices `[s•H | 1^w]`, `[B | 1^w]`
  and one Gram equality with exponent `ex = if u then q else 1`.
* `finalClause_eq`: the two agree.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Mathproof.Problem18PairLargeFinalMath20261004

open Matrix
open Problem18OrthogonalAssembly (RectTensor)
open Problem18LargeRootPredicate20261001 Problem18LargeRootDecision20261001
open Problem18LargeFinalChecks20261001 Problem18RectangularKernelChecks20261001
open Problem18ExecutableIntertwiner20261001 Problem18LargeRecoveryCriterion20261001
open Problem18TwoIntertwinerRecovery20261001 Problem18KernelBoolean20261001

variable {K : Type} [Field K] [DecidableEq K] {a b c : ℕ}

/-- The last clause of `rawLargeCheck`, verbatim. -/
def finalClause (u : Bool) (p q : ℕ) (H B : RectTensor a b c K) (dx dy : K) : Bool :=
  let card:=if u then q*q else q
  if u then check finProdFinEquiv.symm H B &&
    decide ((dy*dx)⁻¹ • (rawAdjoint u q H*H)=rawAdjoint u q B*B)
  else if p=2 then charTwoFinal card H B (dy*dx)
  else oddNormalizer card dy && oddNormalizer card dx && oddFinal card H B (dy*dx)

theorem rawLargeCheck_eq_final (ha : 0 < a) (hb : 0 < b) (u : Bool) (p q : ℕ)
    (A B : RectTensor a b c K) :
    rawLargeCheck ha hb u p q A B =
      match intertwiner (rawFirst u q A) (rawFirst u q B) with
      | none => false
      | some X =>
        match intertwiner (rawSecondIndexed u q A)
          (fun t => rawGram hb u q X • rawSecondIndexed u q (undoFirst B X) t) with
        | none => false
        | some Y => finalClause u p q (outerImage A Y X) B (rawGram hb u q X) (rawGram ha u q Y) :=
  rfl

/-- Flattening with column index `finProdFinEquiv (i,j) = i*b+j`. -/
def flat (H : RectTensor a b c K) : Matrix (Fin c) (Fin (a*b)) K :=
  H.submatrix id finProdFinEquiv.symm

/-- `[M | 1^w]`: columns `t < N` from `M`, the remaining `w` columns are `1`. -/
def augM {r N : ℕ} (w : ℕ) (M : Matrix (Fin r) (Fin N) K) : Matrix (Fin r) (Fin (N+w)) K :=
  fun k t => if h : t.val < N then M k ⟨t.val, h⟩ else 1

/-- `(M^ex)ᵀ`. -/
def adjF {r N : ℕ} (ex : ℕ) (M : Matrix (Fin r) (Fin N) K) : Matrix (Fin N) (Fin r) K :=
  (M.map (fun x => x^ex)).transpose

/-- Branch selectors, exactly as the machine computes them from registers. -/
def twoMode (u : Bool) (p : ℕ) : Bool := !u && p == 2
def oddMode (u : Bool) (p : ℕ) : Bool := !u && p != 2

def scaleOf (u : Bool) (p q : ℕ) (d : K) : K := if twoMode u p then d⁻¹^(q/2) else 1
def widthOf (u : Bool) (p : ℕ) : ℕ := if twoMode u p then 1 else 0
def expOf (u : Bool) (q : ℕ) : ℕ := if u then q else 1

def normOK (u : Bool) (p q : ℕ) (dx dy : K) : Bool :=
  if oddMode u p then
    decide (dy^(q/2)=1) && decide (dx^(q/2)=1) && decide ((dy*dx)⁻¹^(q/2)=1)
  else true

def gramOK {r N : ℕ} (ex : ℕ) (d : K) (H B : Matrix (Fin r) (Fin N) K) : Bool :=
  decide (d⁻¹ • (adjF ex H*H)=adjF ex B*B)

def kerOK {r N : ℕ} (w : ℕ) (s : K) (H B : Matrix (Fin r) (Fin N) K) : Bool :=
  kernelEqCheck (augM w (s • H)) (augM w B)

def machineClause {r N : ℕ} (u : Bool) (p q : ℕ) (H B : Matrix (Fin r) (Fin N) K)
    (dx dy : K) : Bool :=
  normOK u p q dx dy && kerOK (widthOf u p) (scaleOf u p q (dy*dx)) H B &&
    gramOK (expOf u q) (dy*dx) H B

theorem augM_zero {r N : ℕ} (M : Matrix (Fin r) (Fin N) K) : augM 0 M = M := by
  funext k t
  simp [augM, t.isLt]

theorem check_eq_kerOK (H B : RectTensor a b c K) :
    check finProdFinEquiv.symm H B = kerOK 0 1 (flat H) (flat B) := by
  unfold kerOK
  rw [one_smul, augM_zero, augM_zero]
  rfl

theorem marked_eq_aug (A : RectTensor a b c K) :
    (marked A (fun _ => (1 : K))).submatrix id
      (finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm (Equiv.refl (Fin 1)))) =
      augM 1 (flat A) := by
  funext k t
  refine Fin.addCases (fun t => ?_) (fun t => ?_) t
  · simp [augM, flat, marked, t.isLt]
  · have ht : t = 0 := Subsingleton.elim _ _
    subst ht
    simp [augM, marked]

theorem markedCheck_eq_kerOK (s : K) (H B : RectTensor a b c K) :
    markedCheck finProdFinEquiv.symm (s • H) B (fun _ => 1) = kerOK 1 s (flat H) (flat B) := by
  unfold markedCheck check kerOK
  rw [marked_eq_aug, marked_eq_aug]
  rfl

theorem gram_eq (u : Bool) (q : ℕ) (d : K) (H B : RectTensor a b c K) :
    decide (d⁻¹ • (rawAdjoint u q H*H)=rawAdjoint u q B*B) =
      gramOK (expOf u q) d (flat H) (flat B) := by
  unfold gramOK
  generalize d⁻¹ = x
  congr 1
  apply propext
  have hsub : ∀ (M : RectTensor a b c K), (x • (rawAdjoint u q M*M)).submatrix
      finProdFinEquiv.symm finProdFinEquiv.symm = x • (adjF (expOf u q) (flat M)*flat M) := by
    intro M
    funext s t
    cases u <;> simp [rawAdjoint, adjF, flat, expOf, Matrix.mul_apply]
  have hsub' : ∀ (M : RectTensor a b c K), (rawAdjoint u q M*M).submatrix
      finProdFinEquiv.symm finProdFinEquiv.symm = adjF (expOf u q) (flat M)*flat M := by
    intro M
    funext s t
    cases u <;> simp [rawAdjoint, adjF, flat, expOf, Matrix.mul_apply]
  constructor
  · intro h
    rw [← hsub, ← hsub', h]
  · intro h
    rw [← hsub, ← hsub'] at h
    funext s t
    have := congrFun (congrFun h (finProdFinEquiv s)) (finProdFinEquiv t)
    simpa using this

theorem finalClause_eq (u : Bool) (p q : ℕ) (H B : RectTensor a b c K) (dx dy : K) :
    finalClause u p q H B dx dy = machineClause u p q (flat H) (flat B) dx dy := by
  cases u with
  | true =>
    simp only [finalClause, machineClause, normOK, oddMode, scaleOf, twoMode, widthOf,
      if_true, Bool.not_true, Bool.false_and, Bool.true_and, gramOK]
    rw [check_eq_kerOK, gram_eq true q]
    simp only [Bool.false_eq_true, if_false, Bool.true_and, gramOK]
  | false =>
    by_cases hp : p = 2
    · subst hp
      simp only [finalClause, machineClause, normOK, oddMode, scaleOf, twoMode, widthOf,
        charTwoFinal, gramOK]
      rw [markedCheck_eq_kerOK]
      have hg := gram_eq false q (dy*dx) H B
      simp only [rawAdjoint, Bool.false_eq_true, if_false, gramOK] at hg
      simp only [Bool.false_eq_true, if_false, Bool.not_false, Bool.true_and, bne_self_eq_false,
        Bool.false_and, beq_self_eq_true, if_true, Bool.and_true]
      rw [hg]
    · have hb : (p == 2) = false := by simpa using hp
      have hb' : (p != 2) = true := by simpa using hp
      simp only [finalClause, machineClause, normOK, oddMode, scaleOf, twoMode, widthOf,
        oddFinal, oddNormalizer, gramOK, hb, hb', hp, Bool.not_false, Bool.true_and,
        Bool.and_false, if_false, if_true, Bool.false_eq_true]
      rw [check_eq_kerOK]
      have hg := gram_eq false q (dy*dx) H B
      simp only [rawAdjoint, Bool.false_eq_true, if_false, gramOK] at hg
      rw [hg]
      simp only [Bool.and_assoc]

end Mathproof.Problem18PairLargeFinalMath20261004
end

-- Module 1574/1686: Mathproof.Meta.Problem18PairLargeFinalKernel20261004
section
/-!
# PAIR-LARGE-FINAL: one row of the kernel-inclusion test

`kRow`: for row `i` of `Q` (`c × n`, row-major in the work array) and the matrix `P`
(`c × n`), load `[Q_i | Pᵀ]` column-major into slots `5..`, run the uniform certified
kernel-witness machine `Problem18IMPUniformKernelFromMatrix20261002.program`, and
multiply the flag `rKf` by `[witness exists with nonzero first coordinate]`, i.e. by
`[Q_i ∈ rowspace P]` (`PairLargeSemantic.test_zero_iff`, `witness_zero_iff`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

namespace Mathproof.Problem18PairLargeFinalKernel20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Problem18IMPFieldCircuit20261001
open Mathproof.Problem18PairLargeWords20261004 Mathproof.Problem18PairLargeBank20261004
open Mathproof.Problem18PairLargeStage20261004 Mathproof.Problem18PairLargeExpr20261004
open Mathproof.Problem18PairLargeFieldMap20261004
open Mathproof.Problem18PairLargeFinalLoop20261004 Mathproof.Problem18PairLargeFinalEval20261004
open Mathproof.Problem18PairLargeFinalOp20261004 Mathproof.Problem18PairLargeFinalScalar20261004
open Mathproof.Problem18PairLargeFinalNorm20261004 Mathproof.Problem18PairLargeFinalGram20261004
open Mathproof.Problem18PairLargeFinalAug20261004
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPUniformBanks20261002

noncomputable section

/-! ## The certified machine, with its flag bound -/

def kprog : Com := Problem18IMPUniformKernelFromMatrix20261002.program
def kflag : String := Problem18IMPIntertwinerScan20261001.flag
def kWS : String := Problem18IMPIntertwinerScan20261001.q.WS

section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem kernel_run' {n m B Sn : Nat} (A : Matrix (Fin n) (Fin m) K) {σ : Env}
    (hS : Slots F canonical kWS Sn B σ) (hn : σ.vars uw.nR = n) (hm : σ.vars uw.mR = m)
    (hcap : (m+1) * Problem18IMPIntertwinerScan20261001.blockSize n m ≤ Sn)
    (hA : ∀ t : Fin n, ∀ i : Fin m, val F canonical kWS σ (5 + i.val * n + t.val) = A t i) :
    ∃ τ, Run B kprog σ τ (Problem18IMPUniformKernelFromMatrix20261002.budget F n m) ∧
      Slots F canonical kWS Sn B τ ∧
      Problem18IMPKernelWitness20261001.decoded F n m τ =
        Problem18EliminationKernelWitness20261001.witness A ∧
      τ.vars kflag ≤ 1 ∧ τ.inp = σ.inp ∧ τ.out = σ.out := by
  obtain ⟨ξ, hr, hξ, hbanks, hdata, hmem, hN, hn', hm', hnR, hmR, hregs, harrays, hin, hout⟩ :=
    ubank_run_canonical F A hS hn hm hcap hA
  obtain ⟨τ, hk, hτ, he, hflag, hbank, hi, ho⟩ :=
    Problem18IMPKernelWitness20261001.kernel_run F hξ A hN hn' hm' hcap hbanks
  exact ⟨τ, hr.seq (hk.mono (Problem18IMPKernelWitness20261001.cost_le F n m)), hτ, he, hflag,
    hi.trans hin, ho.trans hout⟩

end

/-- Registers and arrays the certified machine never writes. -/
def keepRegs : List String :=
  [rN, rC, rW, rKf, pP, pQ, kI, memTail, canonical.e, canonical.p, canonical.modBase,
   rA, rB, rU, rQ, rH, rT, rDx, rDy, rRes, rEx, rSi, rNf, rGf, rNz, pSrc, pSc, pOut,
   cIdx, cS, cD, cCnt]

theorem kprog_keeps : ∀ x ∈ keepRegs, x ∉ scalarWrites kprog := by decide

theorem kprog_arrays : arrayWrites kprog ⊆ {canonical.mem, canonical.scratch} := by decide

/-! ## The row program -/

def qOff : Expr := .add (.var pQ) (wo (.mul (.var kI) nwE))
def cnE : Expr := .mul (.var rC) nwE
def LE : Expr := .add (.add nwE (.lit 1)) (.add (.var rC) (.lit 1))
def bsE : Expr := .add (.add (.lit 5) LE) (.mul (.add (.var rC) (.lit 1)) LE)

def kRegs : List (String × Expr) :=
  [(kWS, .add (.var canonical.e) (.lit 1)), (uw.nR, nwE), (uw.mR, .add (.var rC) (.lit 1))]

def nzTest : Com :=
  .seq (.assign rNz (.lit 0)) <| .seq (.assign cS (ph bsE)) <|
  .seq (.assign cCnt (.var canonical.e)) <|
  .seq (cmpLoop canonical.mem rNz (.lit 0) 1) <|
    .assign rKf (.mul (.var rKf) (.var rNz))

def kRow : Com :=
  .seq reset <|
  .seq (copyBlock work canonical.mem qOff (ph (.lit 5)) (wo nwE)) <|
  .seq (copyBlock work canonical.mem (.var pP) (ph (.add (.lit 5) nwE)) (wo cnE)) <|
  .seq (Problem18IMPAssignments20261002.program kRegs) <|
  .seq kprog <|
    .ite (.eq (.var kflag) (.lit 0)) nzTest (.assign rKf (.lit 0))

theorem kprog_keeps_ws : kWS ∉ scalarWrites kprog := by decide

section RowRun
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

/-- The `r × n` matrix stored row-major by `v`. -/
def matOf (r n : Nat) (v : Nat → K) : Matrix (Fin r) (Fin n) K := fun k t => v (k.val * n + t.val)

def kRowCost (Sn N c w : Nat) : Nat :=
  20 * (1 + Sn * F.e) + 14 +
  (20 * (F.e * (N + w)) + 13 + qOff.size + (ph (.lit 5)).size + (wo nwE).size) +
  (20 * (F.e * (c * (N + w))) + 13 + (Expr.var pP).size + (ph (.add (.lit 5) nwE)).size +
    (wo cnE).size) +
  Problem18IMPAssignments20261002.cost kRegs +
  Problem18IMPUniformKernelFromMatrix20261002.budget F (N + w) (c + 1) +
  (1 + 3 + (2 + (1 + (ph bsE).size) + 2 + ((1 + 16) * F.e + 6) + 4 + 4))

theorem vals_shift {arr : String} {σ : Env} {off m a b : Nat} {v : Nat → K}
    (hv : Vals F arr σ off m v) (hab : a + b ≤ m) :
    Vals F arr σ (off + F.e * a) b (fun t => v (a + t)) := by
  intro j hj t
  have := hv (a + j) (by pomega) t
  rw [show off + F.e * a + F.e * j + t.val = off + F.e * (a + j) + t.val by ring]
  exact this

theorem decode_zero_iff {w : Fin F.e → Nat} (hw : Canonical F w) :
    decode F w = 0 ↔ ∀ t, w t = 0 := by
  have hz : Canonical F (fun _ : Fin F.e => 0) := fun _ => F.prime.pos
  have h0 : decode F (fun _ : Fin F.e => 0) = (0 : K) := by simp [decode]
  constructor
  · intro h
    have := (decode_injective F hw hz).mp (h.trans h0.symm)
    intro t; exact congrFun this t
  · intro h
    have : w = fun _ => 0 := funext h
    rw [this, h0]

set_option maxHeartbeats 1000000 in
open Classical in
theorem kRow_run {W Sn bankLen workLen N c w pO qO i : Nat} {vP vQ : Nat → K} {ρ : Env}
    (hS : FState F W Sn bankLen workLen ρ) (hN : ρ.vars rN = N) (hc : ρ.vars rC = c)
    (hw : ρ.vars rW = w) (hp : ρ.vars pP = pO) (hq : ρ.vars pQ = qO) (hi : ρ.vars kI = i)
    (hic : i < c) (hw1 : w ≤ 1) (hN1 : 1 ≤ N)
    (hPv : Vals F work ρ pO (c * (N + w)) vP) (hQv : Vals F work ρ qO (c * (N + w)) vQ)
    (hpfit : pO + F.e * (c * (N + w)) ≤ workLen) (hqfit : qO + F.e * (c * (N + w)) ≤ workLen)
    (hcap : (c + 2) * Problem18IMPIntertwinerScan20261001.blockSize (N + w) (c + 1) ≤ Sn)
    (hexp : ρ.vars canonical.exp < W) (hKf : ρ.vars rKf ≤ 1) :
    ∃ τ, Run W kRow ρ τ (kRowCost F Sn N c w) ∧ FState F W Sn bankLen workLen τ ∧
      τ.arrs work = ρ.arrs work ∧
      (∀ a, a ≠ canonical.mem → a ≠ canonical.scratch → τ.arrs a = ρ.arrs a) ∧
      (∀ x ∈ [rN, rC, rW, pP, pQ, kI, memTail], τ.vars x = ρ.vars x) ∧
      τ.vars rKf = (if (∃ z, Problem18EliminationKernelWitness20261001.witness
          (Mathproof.Problem18PairLargeSemantic20261004.colMat (matOf c (N + w) vP)
            (matOf c (N + w) vQ ⟨i, hic⟩)) = some z ∧ z 0 ≠ 0) then ρ.vars rKf else 0) ∧
      τ.vars canonical.exp < W ∧ τ.inp = ρ.inp ∧ τ.out = ρ.out := by
  have he := F.degree_pos
  have hG := hS.glob
  have hmemW := hS.mem_lt
  have hwW := hS.wword
  have hpW := hS.p_lt
  set n := N + w with hn_def
  have hn1 : 1 ≤ n := by pomega
  have hcn : c * n ≤ F.e * (c * n) := Nat.le_mul_of_pos_left _ he
  have hbs : Problem18IMPIntertwinerScan20261001.blockSize n (c + 1) =
      5 + ((n + 1) + (c + 1)) + (c + 1) * ((n + 1) + (c + 1)) := rfl
  set bs := Problem18IMPIntertwinerScan20261001.blockSize n (c + 1) with hbs_def
  have hbsS : 2 * bs ≤ Sn := le_trans (Nat.mul_le_mul_right _ (by pomega)) hcap
  have hcnbs : 5 + n + c * n ≤ bs := by
    rw [hbs]; have := Nat.mul_le_mul_right (n + 1 + (c + 1)) (show c ≤ c + 1 by pomega)
    have : c * n ≤ c * (n + 1 + (c + 1)) := Nat.mul_le_mul_left _ (by pomega)
    nlinarith
  have hbsE : F.e * (2 * bs) ≤ Sn * F.e := by rw [Nat.mul_comm Sn]; exact Nat.mul_le_mul_left _ hbsS
  have hbsE' : F.e * (2 * bs) = F.e * bs + F.e * bs := by ring
  have hcnbsE : F.e * (5 + n + c * n) ≤ F.e * bs := Nat.mul_le_mul_left _ hcnbs
  have hsp1 : F.e * (5 + n + c * n) = 5 * F.e + F.e * n + F.e * (c * n) := by ring
  have hin : i * n + n ≤ c * n := by
    have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hic); rw [Nat.succ_mul] at this; exact this
  have hinE : F.e * (i * n) + F.e * n ≤ F.e * (c * n) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hin
  -- reset
  obtain ⟨σ1, hr1, hG1, hV1, hz1, hv1, ha1, hi1, ho1⟩ := reset_run F hG hS.tail
  have hw1' : σ1.arrs work = ρ.arrs work := ha1 _ work_ne_mem
  have k1 : ∀ x ∈ [rN, rC, rW, pP, pQ, kI, memTail, rKf, canonical.exp], σ1.vars x = ρ.vars x :=
    fun x hx => hv1 x (by revert hx x; decide)
  have he1 : σ1.vars canonical.e = F.e := hG1.e_reg
  have h1n : σ1.vars rN = N := (k1 rN (by simp)).trans hN
  have h1w : σ1.vars rW = w := (k1 rW (by simp)).trans hw
  have h1i : σ1.vars kI = i := (k1 kI (by simp)).trans hi
  have h1q : σ1.vars pQ = qO := (k1 pQ (by simp)).trans hq
  -- load Q row i into slots [5, 5+n)
  have hcle : c ≤ c * n := Nat.le_mul_of_pos_right _ hn1
  have hile : i * n ≤ F.e * (i * n) := Nat.le_mul_of_pos_left _ he
  have hinle : i * n ≤ c * n := by pomega
  have eS1 : qOff.evalB W σ1 = some (qO + F.e * (i * n)) := by
    have := evalB_fine (B := W) (σ := σ1) qOff
      (by simp only [Fine, qOff, wo, nwE, evalN, Bop.apply, he1, h1n, h1w, h1i, h1q, ← hn_def]
          have : i * n ≤ F.e * (i * n) := Nat.le_mul_of_pos_left _ he
          repeat' apply And.intro
          all_goals pomega)
    simpa [qOff, wo, nwE, evalN, he1, h1n, h1w, h1i, h1q, ← hn_def] using this
  have eD1 : (ph (.lit 5)).evalB W σ1 = some (F.e + 1 + F.e * 5) := by
    have := evalB_fine (B := W) (σ := σ1) (ph (.lit 5))
      (by simp only [Fine, ph, evalN, Bop.apply, he1]; pomega)
    simpa [ph, evalN, he1] using this
  have eN1 : (wo nwE).evalB W σ1 = some (F.e * n) := by
    have := evalB_fine (B := W) (σ := σ1) (wo nwE)
      (by simp only [Fine, wo, nwE, evalN, Bop.apply, he1, h1n, h1w, ← hn_def]
          have : n ≤ F.e * n := Nat.le_mul_of_pos_left _ he
          repeat' apply And.intro
          all_goals pomega)
    simpa [wo, nwE, evalN, he1, h1n, h1w, ← hn_def] using this
  obtain ⟨σ2, hr2, hG2, hV2, hM2, hf2, hv2, ha2, hi2, ho2⟩ := loadA_run F work work_ne_mem hG1 hV1
    (clean_of _ (by decide)) (clean_of _ (by decide)) (clean_of _ (by decide)) eS1 eD1 eN1
    (by rw [hw1']; exact hS.wlen) hwW (vals_shift F (vals_frame F hQv hw1') hin) (by pomega)
    (by pomega) (by pomega)
  have hw2 : σ2.arrs work = ρ.arrs work := (ha2 _ work_ne_mem).trans hw1'
  have k2 : ∀ x ∈ [rN, rC, rW, pP, pQ, kI, memTail, rKf, canonical.exp], σ2.vars x = ρ.vars x :=
    fun x hx => (hv2 x (by revert hx x; decide)).trans (k1 x hx)
  have he2 : σ2.vars canonical.e = F.e := hG2.e_reg
  have h2n : σ2.vars rN = N := (k2 rN (by simp)).trans hN
  have h2w : σ2.vars rW = w := (k2 rW (by simp)).trans hw
  have h2c : σ2.vars rC = c := (k2 rC (by simp)).trans hc
  have h2p : σ2.vars pP = pO := (k2 pP (by simp)).trans hp
  -- load P into slots [5+n, 5+n+cn)
  have eS2 : (Expr.var pP).evalB W σ2 = some pO := by
    rw [← h2p]; exact evalB_var (by rw [h2p]; pomega)
  have eD2 : (ph (.add (.lit 5) nwE)).evalB W σ2 = some (F.e + 1 + F.e * (5 + n)) := by
    have := evalB_fine (B := W) (σ := σ2) (ph (.add (.lit 5) nwE))
      (by simp only [Fine, ph, nwE, evalN, Bop.apply, he2, h2n, h2w, ← hn_def]
          have := Nat.mul_le_mul_left F.e (show 5 + n ≤ 5 + n + c * n by pomega)
          repeat' apply And.intro
          all_goals pomega)
    simpa [ph, nwE, evalN, he2, h2n, h2w, ← hn_def] using this
  have eN2 : (wo cnE).evalB W σ2 = some (F.e * (c * n)) := by
    have := evalB_fine (B := W) (σ := σ2) (wo cnE)
      (by simp only [Fine, wo, cnE, nwE, evalN, Bop.apply, he2, h2n, h2w, h2c, ← hn_def]
          have : n ≤ c * n := Nat.le_mul_of_pos_left _ (by pomega)
          have : c ≤ c * n := Nat.le_mul_of_pos_right _ (by pomega)
          repeat' apply And.intro
          all_goals pomega)
    simpa [wo, cnE, nwE, evalN, he2, h2n, h2w, h2c, ← hn_def] using this
  obtain ⟨σ3, hr3, hG3, hV3, hM3, hf3, hv3, ha3, hi3, ho3⟩ := loadA_run F work work_ne_mem hG2 hV2
    (clean_of _ (by decide)) (clean_of _ (by decide)) (clean_of _ (by decide)) eS2 eD2 eN2
    (by rw [hw2]; exact hS.wlen) hwW (vals_frame F hPv hw2) hpfit (by pomega) (by
      rw [Nat.mul_add F.e 5 n]; pomega)
  have hw3 : σ3.arrs work = ρ.arrs work := (ha3 _ work_ne_mem).trans hw2
  have k3 : ∀ x ∈ [rN, rC, rW, pP, pQ, kI, memTail, rKf, canonical.exp], σ3.vars x = ρ.vars x :=
    fun x hx => (hv3 x (by revert hx x; decide)).trans (k2 x hx)
  have he3 : σ3.vars canonical.e = F.e := hG3.e_reg
  have hM2' : MemVals F σ3 (F.e + 1 + F.e * 5) n (fun t => vQ (i * n + t)) := by
    intro t ht
    rw [slice_frame F hf3 (Or.inl ?_)]
    · exact hM2 t ht
    · have := Nat.mul_le_mul_left F.e (Nat.succ_le_of_lt ht)
      rw [Nat.mul_succ] at this
      rw [Nat.mul_add F.e 5 n]; pomega
  -- kernel registers
  have h3n : σ3.vars rN = N := (k3 rN (by simp)).trans hN
  have h3w : σ3.vars rW = w := (k3 rW (by simp)).trans hw
  have h3c : σ3.vars rC = c := (k3 rC (by simp)).trans hc
  have fine3 : ∀ p ∈ kRegs, Fine W σ3 p.2 := by
    intro p hp'
    simp only [kRegs, List.mem_cons, List.not_mem_nil, or_false] at hp'
    have : c ≤ c * n := Nat.le_mul_of_pos_right _ (by pomega)
    rcases hp' with rfl | rfl | rfl <;>
      simp only [Fine, nwE, evalN, Bop.apply, he3, h3n, h3w, h3c, ← hn_def] <;>
      (repeat' apply And.intro) <;> pomega
  have r4 := assigns_run kRegs σ3 (by decide) fine3
  set σ4 := Problem18IMPAssignments20261002.applyValues kRegs (evalN σ3) σ3 with hσ4
  have hnd : (kRegs.map Prod.fst).Nodup := by decide
  have v4 : ∀ x e, (x, e) ∈ kRegs → σ4.vars x = evalN σ3 e :=
    fun x e h => applyValues_of_mem kRegs (evalN σ3) σ3 hnd x e h
  have o4 : ∀ x, x ∉ kRegs.map Prod.fst → σ4.vars x = σ3.vars x :=
    fun x hx => Problem18IMPAssignments20261002.applyValues_vars kRegs (evalN σ3) σ3 x hx
  have a4 : σ4.arrs = σ3.arrs := Problem18IMPAssignments20261002.applyValues_arrs _ _ _
  have hG4 : Glob F W Sn bankLen σ4 := Glob.transfer F hG3 (o4 _ (by decide)) (o4 _ (by decide))
    (o4 _ (by decide)) (by intro i; rw [a4]) (by intro a; rw [a4])
  have hV4 : ValidMemory F W σ4 := hG4.valid F (by
    intro j hj; rw [a4] at hj ⊢; exact hV3.coefficients j hj)
  have ws4 : σ4.vars kWS = F.e + 1 := by
    rw [v4 _ (.add (.var canonical.e) (.lit 1)) (by simp [kRegs])]; simp [evalN, he3]
  have nR4 : σ4.vars uw.nR = n := by
    rw [v4 _ nwE (by simp [kRegs])]; simp [nwE, evalN, h3n, h3w, hn_def]
  have mR4 : σ4.vars uw.mR = c + 1 := by
    rw [v4 _ (.add (.var rC) (.lit 1)) (by simp [kRegs])]; simp [evalN, h3c]
  have k4 : ∀ x ∈ [rN, rC, rW, pP, pQ, kI, memTail, rKf, canonical.exp], σ4.vars x = ρ.vars x :=
    fun x hx => (o4 x (by revert hx x; decide)).trans (k3 x hx)
  have hS4 : Slots F canonical kWS Sn W σ4 :=
    slots_of_valid F hV4 hG4.mem_len ws4 hG4.mod_reg hG4.scratch_fit
      (by rw [k4 _ (by simp)]; exact hexp) (by
        have : Sn ≤ Sn * F.e := Nat.le_mul_of_pos_right _ he
        pomega) (by decide)
  -- the column matrix and its data
  let P := matOf c n vP
  let Qi : Fin n → K := matOf c n vQ ⟨i, hic⟩
  let A := Mathproof.Problem18PairLargeSemantic20261004.colMat P Qi
  have hA : ∀ t : Fin n, ∀ j : Fin (c + 1),
      val F canonical kWS σ4 (5 + j.val * n + t.val) = A t j := by
    intro t j
    unfold val
    rw [ws4]
    show decode F (slice F σ3 canonical _) = _
    refine Fin.cases ?_ (fun k => ?_) j
    · have h := hM2' t.val t.isLt
      simp only [Fin.val_zero, Nat.zero_mul, Nat.add_zero]
      rw [show F.e + 1 + (5 + t.val) * F.e = F.e + 1 + F.e * 5 + F.e * t.val by ring, h]
      simp [A, Mathproof.Problem18PairLargeSemantic20261004.colMat, Qi, matOf]
    · have hkt : k.val * n + t.val < c * n := row_lt k.isLt t.isLt
      have h := hM3 _ hkt
      simp only [Fin.val_succ]
      rw [show F.e + 1 + (5 + (k.val + 1) * n + t.val) * F.e =
        F.e + 1 + F.e * (5 + n) + F.e * (k.val * n + t.val) by ring, h]
      simp [A, Mathproof.Problem18PairLargeSemantic20261004.colMat, P, matOf]
  obtain ⟨σ5, r5, hS5, hdec, hflag, hi5, ho5⟩ := kernel_run' F A hS4 nR4 mR4
    (by rw [← hbs_def]; exact hcap) hA
  have hfr5 := run_frame r5
  have k5 : ∀ x ∈ [rN, rC, rW, pP, pQ, kI, memTail, rKf], σ5.vars x = ρ.vars x := by
    intro x hx
    rw [hfr5.1 x (kprog_keeps x (by revert hx x; decide))]
    exact k4 x (by revert hx x; decide)
  have hG5 : Glob F W Sn bankLen σ5 := by
    apply Glob.transfer F hG4 (hfr5.1 _ (kprog_keeps _ (by decide)))
      (hfr5.1 _ (kprog_keeps _ (by decide))) (hfr5.1 _ (kprog_keeps _ (by decide)))
    · intro i'
      have h1 := hS5.base.modulus_value i'
      rw [hfr5.1 _ (kprog_keeps _ (by decide)), hG4.mod_reg, Nat.zero_add] at h1
      rw [h1, hG4.modulus i']
    · exact hfr5.2.2.1
  have harr5 : ∀ a, a ≠ canonical.mem → a ≠ canonical.scratch → σ5.arrs a = σ4.arrs a := by
    intro a h1 h2
    apply hfr5.2.1
    intro hm
    have := kprog_arrays hm
    simp at this; rcases this with h | h <;> contradiction
  have hS5' : FState F W Sn bankLen workLen σ5 :=
    ⟨hG5, (k5 memTail (by simp)).trans hS.tail,
      by rw [harr5 _ work_ne_mem work_ne_scratch, a4, hw3]; exact hS.wlen, hS.wword⟩
  have hw5 : σ5.arrs work = ρ.arrs work := by rw [harr5 _ work_ne_mem work_ne_scratch, a4, hw3]
  have ws5 : σ5.vars kWS = F.e + 1 := by rw [hfr5.1 _ kprog_keeps_ws, ws4]
  have he5 : σ5.vars canonical.e = F.e := hG5.e_reg
  -- the row predicate in machine terms
  have ws5' : σ5.vars Problem18IMPIntertwinerScan20261001.q.WS = F.e + 1 := ws5
  have hrow : (∃ z, Problem18EliminationKernelWitness20261001.witness A = some z ∧ z 0 ≠ 0) ↔
      σ5.vars kflag = 0 ∧ decode F (slice F σ5 canonical (F.e + 1 + F.e * bs)) ≠ 0 := by
    rw [← hdec]
    unfold Problem18IMPKernelWitness20261001.decoded
    have hsl : (fun t : Fin (c + 1) => val F canonical Problem18IMPIntertwinerScan20261001.q.WS σ5
        (bs + t.val)) 0 = decode F (slice F σ5 canonical (F.e + 1 + F.e * bs)) := by
      simp only [val, ws5', Fin.val_zero, Nat.add_zero, Nat.mul_comm bs F.e]
    by_cases hf0 : σ5.vars Problem18IMPIntertwinerScan20261001.flag = 0
    · rw [if_pos hf0]
      constructor
      · rintro ⟨z, hz, hz0⟩
        cases hz
        exact ⟨hf0, fun h => hz0 (hsl.trans h)⟩
      · rintro ⟨-, h⟩
        exact ⟨_, rfl, fun h' => h (hsl.symm.trans h')⟩
    · rw [if_neg hf0]
      constructor
      · rintro ⟨z, hz, -⟩; cases hz
      · rintro ⟨h, -⟩; exact absurd h hf0
  -- the condition
  have hfW : σ5.vars kflag < W := by pomega
  have hcnd := evalB_condEq (B := W) (σ := σ5) (evalB_var (x := kflag) hfW)
    (evalB_lit (n := 0) (by pomega))
  have hbsW : F.e + 1 + F.e * bs + F.e ≤ F.e + 1 + Sn * F.e := by pomega
  by_cases hf0 : σ5.vars kflag = 0
  · -- nonzero test
    have hcT : (Cond.eq (.var kflag) (.lit 0)).evalB W σ5 = some true := by rw [hcnd, hf0]; rfl
    let σ6 := σ5.setVar rNz 0
    have r6 : Run W (.assign rNz (.lit 0)) σ5 σ6 2 := Run.assign (evalB_lit (by pomega))
    have h6c : σ6.vars rC = c := by simp [σ6, show rC ≠ rNz by decide, k5 rC (by simp), hc]
    have h6n : σ6.vars rN = N := by simp [σ6, show rN ≠ rNz by decide, k5 rN (by simp), hN]
    have h6w : σ6.vars rW = w := by simp [σ6, show rW ≠ rNz by decide, k5 rW (by simp), hw]
    have h6e : σ6.vars canonical.e = F.e := by simp [σ6, show canonical.e ≠ rNz by decide, he5]
    have hL1 : n + 1 + (c + 1) ≤ bs := by rw [hbs]; pomega
    have hL2 : (c + 1) * (n + 1 + (c + 1)) ≤ bs := by rw [hbs]; pomega
    have hbsle : bs ≤ F.e * bs := Nat.le_mul_of_pos_left _ he
    have eB6 : (ph bsE).evalB W σ6 = some (F.e + 1 + F.e * bs) := by
      have := evalB_fine (B := W) (σ := σ6) (ph bsE)
        (by simp only [Fine, ph, bsE, LE, nwE, evalN, Bop.apply, h6e, h6c, h6n, h6w, ← hn_def,
              ← hbs]
            repeat' apply And.intro
            all_goals pomega)
      simpa [ph, bsE, LE, nwE, evalN, h6e, h6c, h6n, h6w, ← hn_def, ← hbs] using this
    let σ7 := σ6.setVar cS (F.e + 1 + F.e * bs)
    have r7 : Run W (.assign cS (ph bsE)) σ6 σ7 (1 + (ph bsE).size) := Run.assign eB6
    have eE7 : (Expr.var canonical.e).evalB W σ7 = some F.e := by
      have h : σ7.vars canonical.e = F.e := by simp [σ7, show canonical.e ≠ cS by decide, h6e]
      rw [← h]; exact evalB_var (by rw [h]; pomega)
    let σ8 := σ7.setVar cCnt F.e
    have r8 : Run W (.assign cCnt (.var canonical.e)) σ7 σ8 2 := Run.assign eE7
    have hlen8 : (σ8.arrs canonical.mem).length = F.e + 1 + Sn * F.e := hG5.mem_len
    have h8 : ∀ x, x ≠ rNz → x ≠ cS → x ≠ cCnt → σ8.vars x = σ5.vars x := by
      intro x h1 h2 h3
      simp only [σ8, σ7, σ6, vars_setVar, if_neg h1, if_neg h2, if_neg h3]
    have hcan5 := hS5.canon bs (by pomega)
    rw [ws5] at hcan5
    obtain ⟨σ9, r9, hfl9, hvars9, harr9, hi9, ho9⟩ := cmpLoop_run (B := W) (n := F.e)
      (s := F.e + 1 + F.e * bs) canonical.mem rNz (.lit 0) 1 (σ := σ8)
      (by decide) (by decide) (by decide) (by simp [σ8, σ7, show cS ≠ cCnt by decide])
      (by simp [σ8]) (by rw [hlen8]; pomega) (by rw [hlen8]; pomega)
      (by
        intro j hj
        have := hcan5 ⟨j, hj⟩
        simp only [slice, Nat.mul_comm bs F.e] at this
        show (σ5.arrs canonical.mem).getD (F.e + 1 + F.e * bs + j) 0 < W
        pomega)
      (by pomega) (fun _ => 0) (by intro ρ' _ _ _; exact evalB_lit (by pomega))
    have h9nz : σ9.vars rNz =
        (if ∀ j < F.e, (σ5.arrs canonical.mem).getD (F.e + 1 + F.e * bs + j) 0 = 0 then 0 else 1) := by
      rw [hfl9]
      simp only [σ8, σ7, σ6, vars_setVar, if_neg (show rNz ≠ cCnt by decide),
        if_neg (show rNz ≠ cS by decide), if_true, arrs_setVar]
    have h9k : σ9.vars rKf = ρ.vars rKf := by
      rw [hvars9 rKf (by decide) (by decide), h8 _ (by decide) (by decide) (by decide)]
      exact k5 rKf (by simp)
    have hnzle : σ9.vars rNz ≤ 1 := by rw [h9nz]; split_ifs <;> pomega
    have eM9 : (Expr.mul (.var rKf) (.var rNz)).evalB W σ9 =
        some (ρ.vars rKf * σ9.vars rNz) := by
      have := evalB_bin (op := Bop.mul) (evalB_var (σ := σ9) (x := rKf) (B := W)
        (by rw [h9k]; pomega)) (evalB_var (σ := σ9) (x := rNz) (B := W) (by pomega))
        (by
          show σ9.vars rKf * σ9.vars rNz < W
          rw [h9k]
          have := Nat.mul_le_mul hKf hnzle
          pomega)
      simpa [h9k] using this
    let τ := σ9.setVar rKf (ρ.vars rKf * σ9.vars rNz)
    have r10 : Run W (.assign rKf (.mul (.var rKf) (.var rNz))) σ9 τ 4 := Run.assign eM9
    have rnz : Run W nzTest σ5 τ (2 + (1 + (ph bsE).size) + 2 + ((1 + 16) * F.e + 6) + 4) := by
      have := r6.seq (r7.seq (r8.seq (r9.seq r10)))
      apply this.mono
      simp only [Expr.size]; pomega
    have hτarr : τ.arrs = σ5.arrs := harr9
    have hτv : ∀ x ∈ [rN, rC, rW, pP, pQ, kI, memTail], τ.vars x = ρ.vars x := by
      intro x hx
      have hx1 : x ≠ rKf := by revert hx x; decide
      simp only [τ, vars_setVar, if_neg hx1]
      rw [hvars9 x (by revert hx x; decide) (by revert hx x; decide)]
      simp only [σ8, σ7, σ6, vars_setVar, if_neg (show x ≠ cCnt by revert hx x; decide),
        if_neg (show x ≠ cS by revert hx x; decide), if_neg (show x ≠ rNz by revert hx x; decide)]
      exact k5 x (by revert hx x; decide)
    have hτG : Glob F W Sn bankLen τ := by
      apply Glob.transfer F hG5
      · simp only [τ, vars_setVar, if_neg (show canonical.e ≠ rKf by decide)]
        rw [hvars9 _ (by decide) (by decide)]; exact h8 _ (by decide) (by decide) (by decide)
      · simp only [τ, vars_setVar, if_neg (show canonical.p ≠ rKf by decide)]
        rw [hvars9 _ (by decide) (by decide)]; exact h8 _ (by decide) (by decide) (by decide)
      · simp only [τ, vars_setVar, if_neg (show canonical.modBase ≠ rKf by decide)]
        rw [hvars9 _ (by decide) (by decide)]; exact h8 _ (by decide) (by decide) (by decide)
      · intro i'; rw [hτarr]
      · intro a; rw [hτarr]
    have hτexp : τ.vars canonical.exp = σ5.vars canonical.exp := by
      simp only [τ, vars_setVar, if_neg (show canonical.exp ≠ rKf by decide)]
      rw [hvars9 _ (by decide) (by decide)]; exact h8 _ (by decide) (by decide) (by decide)
    refine ⟨τ, ?_, ⟨hτG, (hτv memTail (by simp)).trans hS.tail, by rw [hτarr, hw5]; exact hS.wlen,
      hS.wword⟩, by rw [hτarr, hw5], ?_, hτv, ?_, ?_, ?_, ?_⟩
    · have hall := hr1.seq (hr2.seq (hr3.seq (r4.seq (r5.seq (Run.ite_true (d := .assign rKf (.lit 0)) hcT rnz)))))
      apply hall.mono
      simp only [kRowCost, Cond.size, Expr.size, ← hn_def]
      pomega
    · intro a h1 h2
      rw [hτarr, harr5 a h1 h2, a4, ha3 a h1, ha2 a h1, ha1 a h1]
    · simp only [τ, vars_setVar, if_true]
      rw [h9nz]
      have hiff := hrow
      simp only [hf0, true_and] at hiff
      have hz := decode_zero_iff F hcan5
      have hwz : (∀ j < F.e, (σ5.arrs canonical.mem).getD (F.e + 1 + F.e * bs + j) 0 = 0) ↔
          decode F (slice F σ5 canonical (F.e + 1 + F.e * bs)) = 0 := by
        rw [show F.e + 1 + bs * F.e = F.e + 1 + F.e * bs by ring] at hz
        rw [hz]
        constructor
        · intro h t; exact h t.val t.isLt
        · intro h j hj; exact h ⟨j, hj⟩
      by_cases hd : decode F (slice F σ5 canonical (F.e + 1 + F.e * bs)) = 0
      · rw [if_pos (hwz.mpr hd), if_neg (fun h => (hiff.mp h) hd)]; simp
      · rw [if_neg (fun h => hd (hwz.mp h)), if_pos (hiff.mpr hd)]; simp
    · rw [hτexp]; exact hS5.base.exp_word
    · show σ9.inp = ρ.inp
      rw [hi9]; show σ5.inp = ρ.inp; rw [hi5]
      show σ3.inp = ρ.inp
      rw [hi3, hi2, hi1]
    · show σ9.out = ρ.out
      rw [ho9]; show σ5.out = ρ.out; rw [ho5]
      show σ3.out = ρ.out
      rw [ho3, ho2, ho1]
  · have hcF : (Cond.eq (.var kflag) (.lit 0)).evalB W σ5 = some false := by
      rw [hcnd]; simp [hf0]
    let τ := σ5.setVar rKf 0
    have r6 : Run W (.assign rKf (.lit 0)) σ5 τ 2 := Run.assign (evalB_lit (by pomega))
    have hτv : ∀ x ∈ [rN, rC, rW, pP, pQ, kI, memTail], τ.vars x = ρ.vars x := by
      intro x hx
      have hx1 : x ≠ rKf := by revert hx x; decide
      simp only [τ, vars_setVar, if_neg hx1]
      exact k5 x (by revert hx x; decide)
    have hτG : Glob F W Sn bankLen τ := Glob.setVar F hG5 _ _ (by decide) (by decide) (by decide)
    refine ⟨τ, ?_, ⟨hτG, (hτv memTail (by simp)).trans hS.tail, by
      show (σ5.arrs work).length = workLen; rw [hw5]; exact hS.wlen, hS.wword⟩, hw5, ?_, hτv,
      ?_, ?_, ?_, ?_⟩
    · have hall := hr1.seq (hr2.seq (hr3.seq (r4.seq (r5.seq (Run.ite_false (c := nzTest) hcF r6)))))
      apply hall.mono
      simp only [kRowCost, Cond.size, Expr.size, ← hn_def]
      pomega
    · intro a h1 h2
      show σ5.arrs a = ρ.arrs a
      rw [harr5 a h1 h2, a4, ha3 a h1, ha2 a h1, ha1 a h1]
    · simp only [τ, vars_setVar, if_true]
      rw [if_neg (fun h => hf0 (hrow.mp h).1)]
    · show (σ5.setVar rKf 0).vars canonical.exp < W
      simp only [vars_setVar, if_neg (show canonical.exp ≠ rKf by decide)]
      exact hS5.base.exp_word
    · show σ5.inp = ρ.inp
      rw [hi5]; show σ3.inp = ρ.inp; rw [hi3, hi2, hi1]
    · show σ5.out = ρ.out
      rw [ho5]; show σ3.out = ρ.out; rw [ho3, ho2, ho1]

end RowRun

end

end Mathproof.Problem18PairLargeFinalKernel20261004
end

-- Module 1575/1686: Mathproof.Meta.Problem18PairLargeFinalKle20261004
section
/-!
# PAIR-LARGE-FINAL: the kernel-inclusion stage

`kleStage`: `rKf := 1`, then for every row `i < c` of `Q` run `kRow`.  At the end
`rKf = [kernelLeCheck P Q]` (`PairLargeSemantic.kernelLeCheck_iff_witness`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

namespace Mathproof.Problem18PairLargeFinalKle20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Mathproof.Problem18PairLargeWords20261004 Mathproof.Problem18PairLargeBank20261004
open Mathproof.Problem18PairLargeStage20261004 Mathproof.Problem18PairLargeExpr20261004
open Mathproof.Problem18PairLargeFinalLoop20261004 Mathproof.Problem18PairLargeFinalEval20261004
open Mathproof.Problem18PairLargeFinalOp20261004 Mathproof.Problem18PairLargeFinalScalar20261004
open Mathproof.Problem18PairLargeFinalNorm20261004 Mathproof.Problem18PairLargeFinalGram20261004
open Mathproof.Problem18PairLargeFinalAug20261004 Mathproof.Problem18PairLargeFinalKernel20261004

noncomputable section

def kleStage : Com := .seq (.assign rKf (.lit 1)) (forLoop kI rC kRow)

section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

def kleCost (Sn N c w : Nat) : Nat := 2 + ((kRowCost F Sn N c w + 8) * c + 6)

open Classical in
theorem kle_run {W Sn bankLen workLen N c w pO qO : Nat} {vP vQ : Nat → K} {σ : Env}
    (hS : FState F W Sn bankLen workLen σ) (hN : σ.vars rN = N) (hc : σ.vars rC = c)
    (hw : σ.vars rW = w) (hp : σ.vars pP = pO) (hq : σ.vars pQ = qO)
    (hw1 : w ≤ 1) (hN1 : 1 ≤ N)
    (hPv : Vals F work σ pO (c * (N + w)) vP) (hQv : Vals F work σ qO (c * (N + w)) vQ)
    (hpfit : pO + F.e * (c * (N + w)) ≤ workLen) (hqfit : qO + F.e * (c * (N + w)) ≤ workLen)
    (hcap : (c + 2) * Problem18IMPIntertwinerScan20261001.blockSize (N + w) (c + 1) ≤ Sn)
    (hexp : σ.vars canonical.exp < W) :
    ∃ τ, Run W kleStage σ τ (kleCost F Sn N c w) ∧ FState F W Sn bankLen workLen τ ∧
      τ.arrs work = σ.arrs work ∧
      (∀ a, a ≠ canonical.mem → a ≠ canonical.scratch → τ.arrs a = σ.arrs a) ∧
      τ.vars rKf = (if Problem18KernelBoolean20261001.kernelLeCheck (matOf c (N + w) vP)
        (matOf c (N + w) vQ) then 1 else 0) ∧
      (∀ x, x ∉ scalarWrites kleStage → τ.vars x = σ.vars x) ∧
      τ.vars canonical.exp < W ∧ τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hcW : c < W := by
    have := hS.mem_lt
    have h1 : c ≤ (c + 2) * Problem18IMPIntertwinerScan20261001.blockSize (N + w) (c + 1) := by
      have : 1 ≤ Problem18IMPIntertwinerScan20261001.blockSize (N + w) (c + 1) := by
        unfold Problem18IMPIntertwinerScan20261001.blockSize Problem18ClaudeIMPPivot20261001.rowStart
        omega
      nlinarith
    have : Sn ≤ Sn * F.e := Nat.le_mul_of_pos_right _ F.degree_pos
    omega
  let rowP : Nat → Prop := fun i => ∀ h : i < c,
    ∃ z, Problem18EliminationKernelWitness20261001.witness
      (Mathproof.Problem18PairLargeSemantic20261004.colMat (matOf c (N + w) vP)
        (matOf c (N + w) vQ ⟨i, h⟩)) = some z ∧ z 0 ≠ 0
  have hW2 : 1 < W := by have := hS.mem_lt; have := F.degree_pos; omega
  let σ0 := σ.setVar rKf 1
  have r0 : Run W (.assign rKf (.lit 1)) σ σ0 2 := Run.assign (evalB_lit (by omega))
  have hS0 : FState F W Sn bankLen workLen σ0 :=
    FState.setVar F hS _ _ (by decide) (by decide) (by decide) (by decide)
  let I : Nat → Env → Prop := fun i ρ =>
    FState F W Sn bankLen workLen ρ ∧ ρ.arrs work = σ.arrs work ∧
    (∀ a, a ≠ canonical.mem → a ≠ canonical.scratch → ρ.arrs a = σ.arrs a) ∧
    (∀ x ∈ [rN, rC, rW, pP, pQ, memTail], ρ.vars x = σ.vars x) ∧
    ρ.vars canonical.exp < W ∧
    ρ.vars rKf = (if ∀ i' < i, rowP i' then 1 else 0) ∧ ρ.inp = σ.inp ∧ ρ.out = σ.out
  have hI0 : I 0 (σ0.setVar kI 0) := by
    refine ⟨FState.setVar F hS0 _ _ (by decide) (by decide) (by decide) (by decide), rfl,
      fun _ _ _ => rfl, ?_, ?_, ?_, rfl, rfl⟩
    · intro x hx
      have h1 : x ≠ kI := by revert hx x; decide
      have h2 : x ≠ rKf := by revert hx x; decide
      simp [σ0, h1, h2]
    · simp [σ0, show canonical.exp ≠ kI by decide, show canonical.exp ≠ rKf by decide]; exact hexp
    · simp [σ0, show rKf ≠ kI by decide]
  have hcnt : σ0.vars rC = c := by simp [σ0, show rC ≠ rKf by decide, hc]
  obtain ⟨τ, hr, hIτ, hkτ⟩ := forLoop_run (B := W) (n := c) (P := kRowCost F Sn N c w) kI rC kRow
    (by decide) I hcnt hcW hI0 (by
      intro i hi ρ hρ hix hcx
      obtain ⟨hSρ, hwρ, haρ, hkρ, hexρ, hfρ, hiρ, hoρ⟩ := hρ
      obtain ⟨τ, r, hSτ, hwτ, haτ, hkτ, hfτ, hexτ, hiτ, hoτ⟩ := kRow_run F (i := i) (pO := pO)
        (qO := qO) hSρ ((hkρ rN (by simp)).trans hN) hcx ((hkρ rW (by simp)).trans hw)
        ((hkρ pP (by simp)).trans hp) ((hkρ pQ (by simp)).trans hq) hix hi hw1 hN1
        (vals_eq F hPv hwρ) (vals_eq F hQv hwρ) hpfit hqfit hcap hexρ
        (by rw [hfρ]; split_ifs <;> omega)
      refine ⟨τ, r, (hkτ kI (by simp)).trans hix, (hkτ rC (by simp)).trans hcx, ?_⟩
      refine ⟨FState.setVar F hSτ _ _ (by decide) (by decide) (by decide) (by decide),
        hwτ.trans hwρ, fun a h1 h2 => (haτ a h1 h2).trans (haρ a h1 h2), ?_, ?_, ?_, hiτ.trans hiρ,
        hoτ.trans hoρ⟩
      · intro x hx
        have h1 : x ≠ kI := by revert hx x; decide
        simp only [vars_setVar, if_neg h1]
        rw [hkτ x (by revert hx x; decide)]
        exact hkρ x hx
      · simp only [vars_setVar, if_neg (show canonical.exp ≠ kI by decide)]; exact hexτ
      · simp only [vars_setVar, if_neg (show rKf ≠ kI by decide)]
        rw [hfτ, hfρ]
        by_cases hall : ∀ i' < i, rowP i'
        · by_cases hrow : ∃ z, Problem18EliminationKernelWitness20261001.witness
              (Mathproof.Problem18PairLargeSemantic20261004.colMat (matOf c (N + w) vP)
                (matOf c (N + w) vQ ⟨i, hi⟩)) = some z ∧ z 0 ≠ 0
          · have hall' : ∀ i' < i + 1, rowP i' := by
              intro i' hi' hc'
              rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with h | h
              · exact hall i' h hc'
              · subst h; exact hrow
            rw [if_pos hall, if_pos hrow, if_pos hall']
          · have hall' : ¬ ∀ i' < i + 1, rowP i' := fun h => hrow (h i (by omega) hi)
            rw [if_pos hall, if_neg hrow, if_neg hall']
        · have hall' : ¬ ∀ i' < i + 1, rowP i' := fun h => hall (fun i' hi' => h i' (by omega))
          rw [if_neg hall, if_neg hall']
          split_ifs <;> rfl)
  obtain ⟨hSτ, hwτ, haτ, hkτ', hexτ, hfτ, hiτ, hoτ⟩ := hIτ
  have hrun := r0.seq hr
  refine ⟨τ, hrun.mono (by simp only [kleCost]; omega), hSτ, hwτ, haτ, ?_, (run_frame hrun).1,
    hexτ, hiτ, hoτ⟩
  have hiff : (∀ i' < c, rowP i') ↔ Problem18KernelBoolean20261001.kernelLeCheck
      (matOf c (N + w) vP) (matOf c (N + w) vQ) = true := by
    rw [Problem18PairLargeSemantic20261004.kernelLeCheck_iff_witness]
    constructor
    · intro h i
      exact h i.val i.isLt i.isLt
    · intro h i _ hc'
      exact h ⟨i, hc'⟩
  rw [hfτ]
  by_cases h : ∀ i' < c, rowP i'
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]

end

end

end Mathproof.Problem18PairLargeFinalKle20261004
end

-- Module 1576/1686: Mathproof.Meta.Problem18PairLargeFinalBridge20261004
section
/-!
# PAIR-LARGE-FINAL: the stored vectors are the matrices of `machineClause`

Pure algebra connecting the row-major vectors computed by the stages (`gramF`, `augF`,
`matOf`) with `FinalMath.machineClause`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mathproof.Problem18PairLargeFinalBridge20261004

open Matrix
open Problem18OrthogonalAssembly (RectTensor)
open Mathproof.Problem18PairLargeFinalMath20261004
open Mathproof.Problem18PairLargeFinalGram20261004 Mathproof.Problem18PairLargeFinalAug20261004
open Mathproof.Problem18PairLargeFinalKernel20261004

variable {K : Type} [Field K] [DecidableEq K] {a b c : ℕ}

/-- Row-major flat storage of a tensor. -/
def FlatSpec (H : RectTensor a b c K) (v : ℕ → K) : Prop :=
  ∀ (k : Fin c) (i : Fin a) (j : Fin b), v (k.val * (a * b) + i.val * b + j.val) = H k (i, j)

theorem matOf_flat (H : RectTensor a b c K) (v : ℕ → K) (h : FlatSpec H v) :
    matOf c (a * b) v = flat H := by
  funext k t
  simp only [matOf, flat, Matrix.submatrix_apply, id]
  have hb : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · subst h0; exact absurd t.isLt (by simp)
    · exact h0
  set ij := finProdFinEquiv.symm t with hij
  have ht : t = finProdFinEquiv ij := by rw [hij, Equiv.apply_symm_apply]
  rw [ht, finProdFinEquiv_apply_val, ← h k ij.1 ij.2]
  congr 1
  ring

theorem matOf_aug (w N : ℕ) (s : K) (v : ℕ → K) (M : Matrix (Fin c) (Fin N) K)
    (hM : matOf c N v = M) :
    matOf c (N + w) (augF w N s v) = augM w (s • M) := by
  funext k t
  have hpos : 0 < N + w := Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt
  have hmod : (k.val * (N + w) + t.val) % (N + w) = t.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt t.isLt]
  have hdiv : (k.val * (N + w) + t.val) / (N + w) = k.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt t.isLt, Nat.zero_add]
  simp only [matOf, augF, augM, hmod, hdiv]
  by_cases ht : t.val < N
  · rw [if_pos ht, dif_pos ht, ← hM]
    simp [matOf, Matrix.smul_apply, mul_comm]
  · rw [if_neg ht, dif_neg ht]

theorem gramF_eq (ex N : ℕ) (v : ℕ → K) (M : Matrix (Fin c) (Fin N) K)
    (hM : matOf c N v = M) (s t : Fin N) :
    gramF ex c N v (s.val * N + t.val) = (adjF ex M * M) s t := by
  have hpos : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt
  have hmod : (s.val * N + t.val) % N = t.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt t.isLt]
  have hdiv : (s.val * N + t.val) / N = s.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt t.isLt, Nat.zero_add]
  rw [gramF, hmod, hdiv, Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  rw [← hM]
  simp [adjF, matOf]

theorem gram_iff (ex N : ℕ) (d : K) (vH vB : ℕ → K) (H B : Matrix (Fin c) (Fin N) K)
    (hH : matOf c N vH = H) (hB : matOf c N vB = B) :
    (∀ idx < N * N, gramF ex c N vH idx * d = gramF ex c N vB idx) ↔
      d • (adjF ex H * H) = adjF ex B * B := by
  constructor
  · intro h
    funext s t
    have hlt : s.val * N + t.val < N * N := by
      have := Nat.mul_le_mul_right N (Nat.succ_le_of_lt s.isLt)
      rw [Nat.succ_mul] at this; have := t.isLt; omega
    have := h _ hlt
    rw [gramF_eq ex N vH H hH, gramF_eq ex N vB B hB] at this
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [← this, mul_comm]
  · intro h idx hidx
    have hpos : 0 < N := by
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · subst h0; simp at hidx
      · exact h0
    have hs : idx / N < N := by rw [Nat.div_lt_iff_lt_mul hpos]; exact hidx
    have ht : idx % N < N := Nat.mod_lt _ hpos
    have hidx' : idx = (⟨idx / N, hs⟩ : Fin N).val * N + (⟨idx % N, ht⟩ : Fin N).val := by
      simp [Nat.div_add_mod']
    rw [hidx', gramF_eq ex N vH H hH, gramF_eq ex N vB B hB]
    have := congrFun (congrFun h ⟨idx / N, hs⟩) ⟨idx % N, ht⟩
    simp only [Matrix.smul_apply, smul_eq_mul] at this
    rw [← this, mul_comm]

end Mathproof.Problem18PairLargeFinalBridge20261004
end

-- Module 1605/1686: Mathproof.Meta.Problem18IMPSubfieldArithmetic20261001
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18IMPSubfieldArithmetic20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930
open Problem18IMPFieldLayout20261001 Problem18IMPFieldAddition20261001
open Problem18IMPFieldPresentation20261001 Problem18IMPFieldPowerInitialization20261001
open Problem18IMPFieldPrimitives20261001
variable {K : Type} [Field K]

theorem primitive_value_coe (S : Subfield K) (op : Primitive) (q : Nat) (a b : S) :
    ((op.value q a b : S) : K)=op.value q (a : K) (b : K) := by
  cases op with
  | point op=>cases op <;> simp [Primitive.value,fieldValue]
  | multiply=>simp [Primitive.value]
  | power=>simp [Primitive.value]
  | inverse=>simp [Primitive.value]

end Mathproof.Problem18IMPSubfieldArithmetic20261001
end

-- Module 1606/1686: Mathproof.Meta.Problem18IMPFieldRamProgram20261001
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
namespace Mathproof.Problem18IMPFieldRamProgram20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning Lax13Proofs.Compile
open Problem18AllFormatRoot20260930
open Problem18IMPFieldLayout20261001 Problem18IMPFieldAddition20261001
open Problem18IMPFieldPower20261001 Problem18IMPFieldPowerInitialization20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFixedCoordinates20261001
open Problem18IMPFieldIO20261001 Problem18IMPFieldProgram20261001
open Problem18IMPFieldLoadedMemory20261001 Problem18IMPFieldBitBounds20261001
open Problem18IMPFieldExecution20261001 Problem18IMPFieldCompilerLayout20261001
open Problem18IMPPartialCompiler20261001
open Lax51.BinaryWordEncoding

variable {K : Type} [Field K] (F : FieldPresentation K)

theorem field_program_ok (op : Operation) : Com.Ok fieldLayout (fieldProgram op) := by
  have hc : Com.Ok fieldLayout (compute op) := by
    cases op with
    | primitive p=>exact primitive_ok p
    | equality=>exact equality_ok
    | coordinates=>exact coordinate_ok
  have hf : Com.Ok fieldLayout (finish op) := by
    cases op <;>
      simp [finish,outputCount,writeBlock,writeBody,outputNames,Com.Ok,Cond.Ok,Expr.Ok,condExpr,
        address,Expr.add,Expr.mul,fieldLayout,scalarNames,callWrites,cardNames,canonical,coordinateNames]
  simp only [fieldProgram,Com.Ok]
  refine ⟨?_,?_,?_,hc,hf⟩
  · simp [readHeader,Com.Ok,fieldLayout,scalarNames,callWrites,cardNames,canonical,coordinateNames]
  · simp [initializePointers,pointerExpr,Com.Ok,Expr.Ok,Expr.add,Expr.mul,
      fieldLayout,scalarNames,callWrites,cardNames,canonical,coordinateNames]
  · simp [loadCoefficients,readBlock,readBody,blockNames,Com.Ok,Cond.Ok,Expr.Ok,condExpr,
      address,Expr.add,fieldLayout,scalarNames,callWrites,cardNames,canonical,coordinateNames]

theorem primitive_program_ok (op : Primitive) : Com.Ok fieldLayout (fieldProgram (.primitive op)) :=
  field_program_ok (.primitive op)

noncomputable def fieldWordPolynomial : Polynomial Nat := 100*(Polynomial.X+1)^2

noncomputable def fieldTimePolynomial : Polynomial Nat := 2000000*(Polynomial.X+1)^4

/-- The code and two polynomials are literal common objects before quantification
of the supplied field. This uniform operational statement is the compiler-facing contract. -/
theorem primitive_imp_uniform_run (op : Primitive) (a b : K) (q : Nat) :
    let xs:=fieldInput F a b q
    ∃τ,Run (2^(fieldWordPolynomial.eval (bitSize xs)+bitSize xs+1))
      (fieldProgram (.primitive op)) (initialState F a b q) τ
      (fieldTimePolynomial.eval (bitSize xs)) ∧ τ.out=coefficients F (op.value q a b) := by
  let L:=bitSize (fieldInput F a b q)
  let B:=2^(100*(L+1)^2+L+1)
  obtain ⟨hmem,hq,harith,hinv⟩:=input_word_conditions F a b q
  obtain ⟨τ,hr,hout⟩:=primitive_program_run F op a b q B hmem hq harith hinv
  obtain ⟨he,hp,hqsize⟩:=input_parameters_le F a b q
  have hc:=primitive_cost_le F op he hp hqsize
  refine ⟨τ,?_,hout⟩
  simp only [fieldWordPolynomial,fieldTimePolynomial,Polynomial.eval_mul,Polynomial.eval_ofNat,
    Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
  apply hr.mono
  have hL4 : L+1≤(L+1)^4 := by
    have hh : (L+1)^1≤(L+1)^4 := Nat.pow_le_pow_right (by omega) (by decide)
    simpa only [pow_one] using hh
  change 230*(F.e+1)+op.cost F q≤2000000*(L+1)^4
  nlinarith only [hc,he,hL4]

/-- The actual common RAM program, independent of the field presentation. -/
def primitiveRamProgram (op : Primitive) : Lax13.Ram.Program :=
  compileProgram fieldLayout (fieldProgram (.primitive op))

noncomputable def primitiveRamWords : Polynomial Nat :=
  Problem18IMPUniformCompiler20261001.wordBound fieldLayout fieldWordPolynomial

noncomputable def primitiveRamTime : Polynomial Nat :=
  Problem18IMPUniformCompiler20261001.timeBound fieldLayout fieldTimePolynomial

/-- One fixed RAM machine and two fixed polynomials work for every supplied field. -/
theorem primitive_common_ram (op : Primitive) (a b : K) (q : Nat) :
    let xs:=fieldInput F a b q
    let ys:=coefficients F (op.value q a b)
    Lax51.RamPolytime.FitsInWords (primitiveRamWords.eval (bitSize xs)) ((xs.length::xs)++ys) ∧
      ∀w,primitiveRamWords.eval (bitSize xs)≤w →
        ∃t≤primitiveRamTime.eval (bitSize xs),
          Lax13.Ram.RunsTo w (primitiveRamProgram op) (xs.length::xs) ys t := by
  apply Problem18IMPUniformCompiler20261001.compileProgram_runs_polynomial fieldLayout
    (fieldProgram (.primitive op)) fieldWordPolynomial fieldTimePolynomial
    (primitive_program_ok op)
  obtain ⟨τ,hr,hout⟩:=primitive_imp_uniform_run F op a b q
  exact ⟨extents F.e,τ,hr,hout⟩

def equalityRamProgram : Lax13.Ram.Program := compileProgram fieldLayout (fieldProgram .equality)

/-- A single comparison program also works uniformly across all supplied presentations. -/
theorem equality_common_ram [DecidableEq K] (a b : K) (q : Nat) :
    let xs:=fieldInput F a b q
    let ys:=[if a=b then 1 else 0]
    Lax51.RamPolytime.FitsInWords (primitiveRamWords.eval (bitSize xs)) ((xs.length::xs)++ys) ∧
      ∀w,primitiveRamWords.eval (bitSize xs)≤w →
        ∃t≤primitiveRamTime.eval (bitSize xs),
          Lax13.Ram.RunsTo w equalityRamProgram (xs.length::xs) ys t := by
  apply Problem18IMPUniformCompiler20261001.compileProgram_runs_polynomial fieldLayout
    (fieldProgram .equality) fieldWordPolynomial fieldTimePolynomial (field_program_ok .equality)
  obtain ⟨hmem,hq,harith,hinv⟩:=input_word_conditions F a b q
  obtain ⟨τ,hr,hout⟩:=equality_program_run F a b q _ hmem harith hinv
  obtain ⟨he,hp,hqsize⟩:=input_parameters_le F a b q
  refine ⟨extents F.e,τ,?_,hout⟩
  simp only [fieldWordPolynomial,fieldTimePolynomial,Polynomial.eval_mul,Polynomial.eval_ofNat,
    Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
  apply hr.mono
  have hL4 : bitSize (fieldInput F a b q)+1≤(bitSize (fieldInput F a b q)+1)^4 := by
    have hh : (bitSize (fieldInput F a b q)+1)^1≤(bitSize (fieldInput F a b q)+1)^4 :=
      Nat.pow_le_pow_right (by omega) (by decide)
    simpa only [pow_one] using hh
  nlinarith only [he,hL4]

/-- Subfield arithmetic reuses the same common RAM program and ambient coordinate encoding. -/
theorem subfield_common_ram (S : Subfield K) (op : Primitive) (a b : S) (q : Nat) :
    let xs:=fieldInput F (a:K) (b:K) q
    let ys:=coefficients F ((op.value q a b:S):K)
    Lax51.RamPolytime.FitsInWords (primitiveRamWords.eval (bitSize xs)) ((xs.length::xs)++ys) ∧
      ∀w,primitiveRamWords.eval (bitSize xs)≤w →
        ∃t≤primitiveRamTime.eval (bitSize xs),
          Lax13.Ram.RunsTo w (primitiveRamProgram op) (xs.length::xs) ys t := by
  simpa only [Problem18IMPSubfieldArithmetic20261001.primitive_value_coe] using
    primitive_common_ram F op (a:K) (b:K) q

end Mathproof.Problem18IMPFieldRamProgram20261001
end

-- Module 1607/1686: Mathproof.Meta.Problem18IMPFieldCoordinateProgram20261001
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
namespace Mathproof.Problem18IMPFieldCoordinateProgram20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18UnitaryRootField20260930
open Problem18ExplicitFixedCoordinates20261001
open Problem18IMPFieldLayout20261001 Problem18IMPFieldAddition20261001
open Problem18IMPFieldPresentation20261001 Problem18IMPFieldPowerInitialization20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldIO20261001
open Problem18IMPFieldProgram20261001 Problem18IMPFieldLoadedMemory20261001
open Problem18IMPFieldExecution20261001 Problem18IMPFixedCoordinates20261001
open Problem18IMPFieldCircuit20261001 Problem18IMPFieldBitBounds20261001
open Lax51.BinaryWordEncoding
open Problem18IMPFieldRamProgram20261001 Problem18IMPFieldCompilerLayout20261001

variable {K : Type} [Field K] (F : FieldPresentation K)

theorem fieldState_coordinate_layout (a b : K) (q : Nat) :
    Layout F (coordinateLocations coordinateNames) (preparedState (fieldState F a b q)) := by
  have hv:=fieldState_vars F a b q
  have hl:=fieldState_lengths F a b q
  have hmlen : ((fieldState F a b q).arrs "P18.mem").length=13*F.e+1:=hl.1
  have hp:=F.degree_pos
  have he : (fieldState F a b q).vars "P18.e"=F.e:=hv.2.1
  have ha : (fieldState F a b q).vars "P18.aBase"=F.e+1:=hv.2.2.2.2.1
  have ho : (fieldState F a b q).vars "P18.outBase"=3*F.e+1:=hv.2.2.2.2.2.2.1
  have hw : (fieldState F a b q).vars "P18.workBase"=5*F.e+1:=hv.2.2.2.2.2.2.2
  have hm : (fieldState F a b q).vars "P18.modBase"=0:=hv.2.2.2.1
  refine ⟨coordinateLocations_safe,?_,?_,?_⟩
  · intro i
    fin_cases i <;>
      simp [Fits,coordinateLocations,Location.address,preparedState,savedState,
        coordinateNames,canonical,he,ha,ho,hw,hmlen] <;> omega
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [Problem18IMPFieldPrimitives20261001.Disjoint,coordinateLocations,Location.address,preparedState,savedState,
        coordinateNames,canonical,he,ha,ho,hw] at hij ⊢ <;> omega
  · intro i
    fin_cases i <;>
      simp [Problem18IMPFieldPrimitives20261001.Disjoint,coordinateLocations,Location.address,preparedState,savedState,
        coordinateNames,canonical,he,ha,ho,hw,hm] <;> omega

/-- The supplied ambient presentation suffices for the coordinate macro's workspace layout. -/
theorem coordinate_loaded_run [Fintype K] {q : Nat} (d : UnitaryFieldData (K:=K) q)
    (a b : K) (B : Nat) (hmem : 16*(F.e+1)<B) (hq : q<B)
    (harith : (F.p+1)^2<B) (hinverse : (F.p+1)^(F.e+1)<B) :
    ∃τ,Run B coordinateRoutine (fieldState F a b q) τ (coordinateCost F q) ∧
      ValidMemory F B τ ∧
      (decode F (slice F τ canonical (3*F.e+1)),
       decode F (slice F τ canonical (4*F.e+1)))=
        (((rootCoordinates F d a).1:K),((rootCoordinates F d a).2:K)) ∧
      τ.vars canonical.outBase=3*F.e+1 ∧
      τ.out=[] ∧ (τ.arrs canonical.mem).length=13*F.e+1 := by
  have hv:=fieldState_vars F a b q
  have hl:=fieldState_lengths F a b q
  have hvalid:=fieldState_valid F a b q B hmem harith hinverse
  obtain ⟨τ,hr,hτ,hvalue,hargs,hframe,hinput,hpreserves⟩:=coordinateRoutine_correct F d
    (fieldState F a b q) hvalid (fieldState_coordinate_layout F a b q) (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl
      · rw [hv.2.2.2.2.1]; omega
      · rw [hv.2.2.2.2.2.1]; omega
      · rw [hv.2.2.2.2.2.2.1]; omega) hv.2.2.1 hq
  refine ⟨τ,hr,hτ,?_,?_,?_,?_⟩
  · rw [hv.2.2.2.2.2.2.1,hv.2.2.2.2.1,(fieldState_decodes F a b q).1] at hvalue
    have hn : 3*F.e+1+F.e=4*F.e+1 := by omega
    simpa only [hn] using hvalue
  · exact (hargs _ (by simp)).trans hv.2.2.2.2.2.2.1
  · exact hpreserves.2.2.2.2.trans (fieldState_tapes F a b q).2
  · exact (hpreserves.2.2.1 _).trans hl.1

theorem finish_pair_run {B : Nat} (σ : Env) (x y : K)
    (h : ValidMemory F B σ)
    (ho : σ.vars canonical.outBase+2*F.e≤(σ.arrs canonical.mem).length)
    (hx : decode F (slice F σ canonical (σ.vars canonical.outBase))=x)
    (hy : decode F (slice F σ canonical (σ.vars canonical.outBase+F.e))=y) :
    ∃τ,Run B (finish .coordinates) σ τ (60*(F.e+1)) ∧
      τ.out=σ.out++(coefficients F x++coefficients F y) := by
  let ξ:=σ.setVar canonical.flag (2*F.e)
  have hpB : F.p<B := by have hh:=h.arithmetic_word; nlinarith only [hh]
  have heB:=h.degree_word
  have htwo : 2*F.e<B := by have hh:=h.memory_word; omega
  have hv : (Expr.var canonical.e).evalB B σ=some F.e := by
    simpa only [h.degree] using evalB_var (σ:=σ) (x:=canonical.e) (by rw [h.degree]; exact heB)
  have heval : (Expr.mul (.lit 2) (.var canonical.e)).evalB B σ=some (2*F.e) := by
    simpa [Bop.apply] using evalB_bin (op:=Bop.mul) (evalB_lit (by have he:=F.degree_pos; omega : 2<B)) hv
      (by change 2*F.e<B; exact htwo)
  have hcA : slice F σ canonical (σ.vars canonical.outBase)=fun i=>(F.coordinate x i).val :=
    (decode_injective F (h.slice_canonical _ (by unfold Fits; omega)) (fun i=>(F.coordinate x i).isLt)).mp
      (hx.trans (decode_coordinates F x).symm)
  have hcB : slice F σ canonical (σ.vars canonical.outBase+F.e)=fun i=>(F.coordinate y i).val :=
    (decode_injective F (h.slice_canonical _ (by unfold Fits; omega)) (fun i=>(F.coordinate y i).isLt)).mp
      (hy.trans (decode_coordinates F y).symm)
  have hwrite:=writeBlock_run outputNames (by unfold Names.Valid outputNames canonical; decide) ξ (coefficients F x++coefficients F y)
    (by simpa [coefficients,two_mul] using htwo)
    (by simp [ξ,outputNames,canonical,coefficients,two_mul])
    (by simpa [ξ,outputNames,canonical,coefficients,two_mul] using ho)
    (by simpa [ξ,outputNames] using h.memory_word)
    (by intro v hv; rcases List.mem_append.mp hv with hv|hv
        · exact (coefficients_bound F x v hv).trans hpB
        · exact (coefficients_bound F y v hv).trans hpB) (by
      intro j hj
      have hj' : j<2*F.e := by simpa [coefficients,two_mul] using hj
      by_cases hfirst:j<F.e
      · rw [List.getD_append _ _ _ _ (by simpa [coefficients] using hfirst),
          coefficients_get F x ⟨j,hfirst⟩]
        simpa [slice,ξ,outputNames,canonical] using congrFun hcA ⟨j,hfirst⟩
      · have hjsecond : j-F.e<F.e := by omega
        rw [List.getD_append_right _ _ _ _ (by simpa [coefficients] using (show F.e≤j by omega))]
        simp only [coefficients,List.length_ofFn]
        change (ξ.arrs outputNames.array).getD (ξ.vars outputNames.base+j) 0=
          (coefficients F y).getD (j-F.e) 0
        rw [coefficients_get F y ⟨j-F.e,hjsecond⟩]
        have hh:=congrFun hcB ⟨j-F.e,hjsecond⟩
        have hn : σ.vars canonical.outBase+F.e+(j-F.e)=σ.vars canonical.outBase+j := by omega
        change (σ.arrs canonical.mem).getD (σ.vars canonical.outBase+F.e+(j-F.e)) 0 =
          (F.coordinate y ⟨j-F.e,hjsecond⟩).val at hh
        rw [hn] at hh
        simpa [ξ,outputNames,canonical] using hh)
  refine ⟨_,((Run.assign (x:=canonical.flag) heval).seq hwrite.1).mono ?_,?_⟩
  · simp [Expr.size,Expr.mul,coefficients]; omega
  · simpa [ξ] using hwrite.2

/-- Complete serialized fixed-field conversion; both result coordinates remain in the ambient encoding. -/
theorem coordinate_program_run [Fintype K] {q : Nat} (d : UnitaryFieldData (K:=K) q)
    (a b : K) (B : Nat) (hmem : 16*(F.e+1)<B) (hq : q<B)
    (harith : (F.p+1)^2<B) (hinverse : (F.p+1)^(F.e+1)<B) :
    ∃τ,Run B (fieldProgram .coordinates) (initialState F a b q) τ
        (260*(F.e+1)+coordinateCost F q) ∧
      τ.out=coefficients F ((rootCoordinates F d a).1:K)++
        coefficients F ((rootCoordinates F d a).2:K) := by
  have hp : F.p<B := by nlinarith only [harith]
  have hload:=load_run F a b q B hmem hp
  obtain ⟨μ,hr,hvalid,hvalue,hptr,hout,hlen⟩:=coordinate_loaded_run F d a b B hmem hq harith hinverse
  have hx:=congrArg Prod.fst hvalue
  have hy:=congrArg Prod.snd hvalue
  obtain ⟨τ,hfinish,hresult⟩:=finish_pair_run F μ
    ((rootCoordinates F d a).1:K) ((rootCoordinates F d a).2:K) hvalid
    (by rw [hptr,hlen]; omega)
    (by rw [hptr]; exact hx)
    (by rw [hptr]; convert hy using 1 <;> congr 2 <;> omega)
  refine ⟨τ,(append_loader hload (hr.seq hfinish)).mono (by omega),?_⟩
  simpa only [hout,List.nil_append] using hresult

theorem coordinate_program_cost_le [Fintype K] {L q : Nat}
    (he : F.e≤L) (hp : F.p.size≤L) (hq : q.size≤L) :
    260*(F.e+1)+coordinateCost F q≤20000000*(L+1)^4 := by
  have hpow:=primitive_cost_le F .power he hp hq
  have hinv:=primitive_cost_le F .inverse he hp hq
  have hmul:=primitive_cost_le F .multiply he hp hq
  have hcopy:=primitive_cost_le F (.point .copy) he hp hq
  have hL4 : L+1≤(L+1)^4 := by
    have hh : (L+1)^1≤(L+1)^4 := Nat.pow_le_pow_right (by omega) (by decide)
    simpa only [pow_one] using hh
  rw [coordinateCost_formula]
  simp only [Primitive.cost] at hpow hinv hmul hcopy
  nlinarith only [hpow,hinv,hmul,hcopy,he,hL4]

/-- One literal serialized coordinate program and fixed polynomial bounds for all supplied fields. -/
theorem coordinate_imp_uniform_run [Fintype K] {q : Nat} (d : UnitaryFieldData (K:=K) q)
    (a b : K) :
    let xs:=fieldInput F a b q
    let L:=bitSize xs
    ∃τ,Run (2^(100*(L+1)^2+L+1)) (fieldProgram .coordinates)
      (initialState F a b q) τ (20000000*(L+1)^4) ∧
      τ.out=coefficients F ((rootCoordinates F d a).1:K)++
        coefficients F ((rootCoordinates F d a).2:K) := by
  obtain ⟨hmem,hq,harith,hinv⟩:=input_word_conditions F a b q
  obtain ⟨τ,hr,hout⟩:=coordinate_program_run F d a b _ hmem hq harith hinv
  obtain ⟨he,hp,hqsize⟩:=input_parameters_le F a b q
  exact ⟨τ,hr.mono (coordinate_program_cost_le F he hp hqsize),hout⟩

noncomputable def coordinateTimePolynomial : Polynomial Nat := 20000000*(Polynomial.X+1)^4

def coordinateRamProgram : Lax13.Ram.Program :=
  Lax13Proofs.Compile.compileProgram fieldLayout (fieldProgram .coordinates)

noncomputable def coordinateRamTime : Polynomial Nat :=
  Problem18IMPUniformCompiler20261001.timeBound fieldLayout coordinateTimePolynomial

/-- One concrete RAM coordinate converter, with polynomials independent of the supplied field. -/
theorem coordinate_common_ram [Fintype K] {q : Nat} (d : UnitaryFieldData (K:=K) q) (a b : K) :
    let xs:=fieldInput F a b q
    let ys:=coefficients F ((rootCoordinates F d a).1:K)++coefficients F ((rootCoordinates F d a).2:K)
    Lax51.RamPolytime.FitsInWords (primitiveRamWords.eval (bitSize xs)) ((xs.length::xs)++ys) ∧
      ∀w,primitiveRamWords.eval (bitSize xs)≤w →
        ∃t≤ coordinateRamTime.eval (bitSize xs),
          Lax13.Ram.RunsTo w coordinateRamProgram (xs.length::xs) ys t := by
  apply Problem18IMPUniformCompiler20261001.compileProgram_runs_polynomial fieldLayout
    (fieldProgram .coordinates) fieldWordPolynomial coordinateTimePolynomial (field_program_ok .coordinates)
  obtain ⟨τ,hr,hout⟩:=coordinate_imp_uniform_run F d a b
  refine ⟨extents F.e,τ,?_,hout⟩
  simpa [fieldWordPolynomial,coordinateTimePolynomial,
    Problem18IMPFieldLoadedMemory20261001.initialState] using hr

end Mathproof.Problem18IMPFieldCoordinateProgram20261001
end

-- Module 1608/1686: Mathproof.Meta.Problem18UniformFieldMachines20261001
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18UniformFieldMachines20261001
open Turing
open Problem18IMPFieldLayout20261001

open Problem18AllFormatRoot20260930 Problem18UnitaryRootField20260930
open Problem18ExplicitFixedCoordinates20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldProgram20261001
open Problem18IMPFieldRamProgram20261001 Problem18IMPFieldCoordinateProgram20261001
open Problem18IMPFixedCoordinates20261001 Problem18RAMUniformCompiler20261001

/-- Every supplied finite field is a semantic index, never a machine parameter. -/
structure SuppliedField where
  carrier : Type
  field : Field carrier
  finite : Fintype carrier
  presentation : @FieldPresentation carrier field

instance (s : SuppliedField) : Field s.carrier := s.field
instance (s : SuppliedField) : Fintype s.carrier := s.finite

structure Input where
  field : SuppliedField
  first : field.carrier
  second : field.carrier
  exponent : Nat

def inputWords (x : Input) : List Nat :=
  fieldInput x.field.presentation x.first x.second x.exponent

def primitiveWords (op : Primitive) (x : Input) : List Nat :=
  coefficients x.field.presentation (op.value x.exponent x.first x.second)

def frobeniusWords (x : Input) : List Nat :=
  coefficients x.field.presentation (x.first^x.exponent)

noncomputable def equalityWords (x : Input) : List Nat := by
  classical
  exact [if x.first=x.second then 1 else 0]

/-- Fixed subfields keep their ambient presentation and representation. -/
structure SubfieldInput where
  field : SuppliedField
  subfield : Subfield field.carrier
  first : subfield
  second : subfield
  exponent : Nat

def subfieldInputWords (x : SubfieldInput) : List Nat :=
  fieldInput x.field.presentation (x.first:x.field.carrier) (x.second:x.field.carrier) x.exponent

def subfieldOutputWords (op : Primitive) (x : SubfieldInput) : List Nat :=
  coefficients x.field.presentation ((op.value x.exponent x.first x.second:x.subfield):x.field.carrier)

structure CoordinateInput extends Input where
  data : UnitaryFieldData (K:=field.carrier) exponent

def coordinateWords (x : CoordinateInput) : List Nat :=
  coefficients x.field.presentation ((rootCoordinates x.field.presentation x.data x.first).1:x.field.carrier) ++
    coefficients x.field.presentation ((rootCoordinates x.field.presentation x.data x.first).2:x.field.carrier)

/-- One actual finite-alphabet machine for each primitive, uniformly over all
fields, presentations, operands and exponents. Its polynomial is machine data. -/
theorem primitive_machine (op : Primitive) :
    ∃M : IndexedTM2ComputableInPolyTime
      (fun x : Input=>BitstringEncoding.bitEncode (inputWords x))
      BitstringEncoding.bitEncode (primitiveWords op), ∀k,Finite (M.tm.Γ k) := by
  apply indexed_root_machine inputWords (primitiveWords op)
    (primitiveRamProgram op) primitiveRamWords primitiveRamTime
  intro x
  exact primitive_common_ram x.field.presentation op x.first x.second x.exponent

/-- The same static powering machine implements the literal q-power Frobenius. -/
theorem frobenius_machine :
    ∃M : IndexedTM2ComputableInPolyTime
      (fun x : Input=>BitstringEncoding.bitEncode (inputWords x))
      BitstringEncoding.bitEncode frobeniusWords, ∀k,Finite (M.tm.Γ k) := by
  obtain ⟨M,hM⟩:=primitive_machine .power
  refine ⟨{toTM2ComputableAux:=M.toTM2ComputableAux,time:=M.time,outputsFun:=?_},hM⟩
  intro x
  exact M.outputsFun x

/-- Subfield arithmetic needs no new presentation: the same literal RAM code
operates on the ambient coefficient vectors, uniformly over all subfields. -/
theorem subfield_machine (op : Primitive) :
    ∃M : IndexedTM2ComputableInPolyTime
      (fun x : SubfieldInput=>BitstringEncoding.bitEncode (subfieldInputWords x))
      BitstringEncoding.bitEncode (subfieldOutputWords op), ∀k,Finite (M.tm.Γ k) := by
  apply indexed_root_machine subfieldInputWords (subfieldOutputWords op)
    (primitiveRamProgram op) primitiveRamWords primitiveRamTime
  intro x
  exact subfield_common_ram x.field.presentation x.subfield op x.first x.second x.exponent

/-- The comparison machine is likewise selected before all supplied fields. -/
theorem equality_machine :
    ∃M : IndexedTM2ComputableInPolyTime
      (fun x : Input=>BitstringEncoding.bitEncode (inputWords x))
      BitstringEncoding.bitEncode equalityWords, ∀k,Finite (M.tm.Γ k) := by
  classical
  apply indexed_root_machine inputWords equalityWords
    equalityRamProgram primitiveRamWords primitiveRamTime
  intro x
  exact equality_common_ram x.field.presentation x.first x.second x.exponent

/-- A single coordinate converter returns two ambient-encoded fixed-field
coordinates for every valid supplied unitary field. It searches for no presentation. -/
theorem coordinate_machine :
    ∃M : IndexedTM2ComputableInPolyTime
      (fun x : CoordinateInput=>BitstringEncoding.bitEncode (inputWords x.toInput))
      BitstringEncoding.bitEncode coordinateWords, ∀k,Finite (M.tm.Γ k) := by
  apply indexed_root_machine (fun x : CoordinateInput=>inputWords x.toInput)
    coordinateWords coordinateRamProgram primitiveRamWords coordinateRamTime
  intro x
  exact coordinate_common_ram x.field.presentation x.data x.first x.second

/-- The complete p32 contract: concrete solver macros and fixed encoded
machines whose correctness ranges over every supplied presentation. -/
structure Package : Prop where
  macros : ∀s : SuppliedField, Nonempty
    (Problem18ClaudeFieldMacros20261001.FieldMacros s.presentation canonical)
  primitive : ∀op : Primitive, ∃M : IndexedTM2ComputableInPolyTime
    (fun x : Input=>BitstringEncoding.bitEncode (inputWords x))
    BitstringEncoding.bitEncode (primitiveWords op), ∀k,Finite (M.tm.Γ k)
  frobenius : ∃M : IndexedTM2ComputableInPolyTime
    (fun x : Input=>BitstringEncoding.bitEncode (inputWords x))
    BitstringEncoding.bitEncode frobeniusWords, ∀k,Finite (M.tm.Γ k)
  comparison : ∃M : IndexedTM2ComputableInPolyTime
    (fun x : Input=>BitstringEncoding.bitEncode (inputWords x))
    BitstringEncoding.bitEncode equalityWords, ∀k,Finite (M.tm.Γ k)
  coordinates : ∃M : IndexedTM2ComputableInPolyTime
    (fun x : CoordinateInput=>BitstringEncoding.bitEncode (inputWords x.toInput))
    BitstringEncoding.bitEncode coordinateWords, ∀k,Finite (M.tm.Γ k)
  subfield : ∀op : Primitive, ∃M : IndexedTM2ComputableInPolyTime
    (fun x : SubfieldInput=>BitstringEncoding.bitEncode (subfieldInputWords x))
    BitstringEncoding.bitEncode (subfieldOutputWords op), ∀k,Finite (M.tm.Γ k)

/-- No arithmetic, time, machine, or macro supplier is assumed here. -/
theorem complete : Package :=
  ⟨fun s=>⟨Problem18ClaudeFieldMacrosInstancePow20261001.fieldMacros s.presentation⟩,
    primitive_machine,frobenius_machine,equality_machine,coordinate_machine,subfield_machine⟩

end Mathproof.Problem18UniformFieldMachines20261001
end

-- Module 1609/1686: Mathproof.Meta.Problem18P33RuntimeClosure20261003
section
/-!
# Problem 18, package 33: runtime and frame closure

This file is deliberately a broad, unoptimised import-and-bundle layer. It does
not replace any matrix or polynomial correctness proof. It records that the
literal programs used at the package-33 call sites already have concrete field
machines, bounded IMP executions, protected-memory frames, loaders, workspaces,
and a uniform finite-machine compiler. Thus the final package-33 assembly may
reuse these certificates without introducing a runtime, arithmetic, allocation,
or oracle hypothesis.
-/

namespace Mathproof.Problem18P33RuntimeClosure20261003

open Mathproof.Problem18AllFormatRoot20260930
open Turing Lax51.RamPolytime Lax51.BinaryWordEncoding

/-- The field-machine and compiler part of P33. The compiler field is stated
at the exact generality needed by all concrete call-site programs: once their
literal RAM trace and word/time polynomials are supplied, one fixed finite TM2
is obtained, uniformly over the semantic input family. -/
structure Package : Prop where
  fieldMachines : Mathproof.Problem18UniformFieldMachines20261001.Package
  finiteCompiler :
    ∀ {ι : Type} (input output : ι → List Nat)
      (p : Lax13.Ram.Program) (W T : Polynomial Nat),
      (∀ i, FitsInWords (W.eval (bitSize (input i)))
        (((input i).length :: input i) ++ output i) ∧
        ∀ w, W.eval (bitSize (input i)) ≤ w →
          ∃ t ≤ T.eval (bitSize (input i)),
            Lax13.Ram.RunsTo w p ((input i).length :: input i) (output i) t) →
      ∃ M : TM2ComputableInPolyTime
          (fun i => BitstringEncoding.bitEncode (input i))
          BitstringEncoding.bitEncode output,
        ∀ k, Finite (M.tm.Γ k)

/-- No supplier or machine oracle is assumed: both fields are existing concrete
certificates. -/
theorem complete : Package := by
  refine ⟨Mathproof.Problem18UniformFieldMachines20261001.complete, ?_⟩
  intro ι input output p W T h
  exact Mathproof.Problem18RAMUniformCompiler20261001.uniform_root_machine
    input output p W T h

/- The remaining declarations are exact aliases. Keeping their inferred
types prevents this integration layer from weakening a precondition or losing
a frame conjunct while avoiding copies of the very large verified proofs. -/

abbrev first_dependence_annihilator_run :=
  @Mathproof.Problem18IMPBoundaryAnnihilator20261002.annihilator_run

abbrev algebra_generation_run :=
  @Mathproof.Problem18IMPAlgebraGeneration20261002.generation_run

abbrev dense_algebra_generation_run :=
  @Mathproof.Problem18IMPAlgebraDenseGeneration20261002.dense_generation_run

end Mathproof.Problem18P33RuntimeClosure20261003
end

-- Module 1610/1686: Mathproof.Meta.Problem18P33Closure20261003
section
/-!
# Problem 18, package 33: complete machine matrix/polynomial closure

This is the deliberately broad final facade for package 33.  Its three fields
are the literal matrix-program inventory, the literal polynomial-program
inventory, and the concrete field-machine/finite-compiler package.  Their
modules export the already proved `Run`, semantic-refinement, protected-memory,
word/workspace, and polynomial-cost certificates.  No program, arithmetic
routine, execution trace, solver, or compiler is supplied as a hypothesis.
-/

namespace Mathproof.Problem18P33Closure20261003

/-- A dependent proof token lets the final package retain the complete inferred
type of a very large imported certificate without copying or weakening it. -/
structure Certificate where
  contract : Prop
  certified : contract

/-- The complete concrete implementation inventory required by package 33. -/
structure Package where
  matrix : Problem18P33MatrixClosure20261003.Package
  polynomial : Problem18P33PolynomialClosure20261003.Programs
  runtime : Problem18P33RuntimeClosure20261003.Package
  matrixProductRun : Certificate
  matrixProductFrame : Certificate
  matrixTransposeRun : Certificate
  matrixRankRun : Certificate
  matrixRankPolynomial : Certificate
  matrixSpanRun : Certificate
  matrixSpanPolynomial : Certificate
  coordinateRun : Certificate
  kernelWitnessRun : Certificate
  coordinateFrame : Certificate
  inverseByCoordinatesRun : Certificate
  nativeCharacteristicRun : Certificate
  firstDependenceRun : Certificate
  algebraGenerationRun : Certificate
  denseAlgebraGenerationRun : Certificate

/-- All components are the already verified literal implementations. -/
noncomputable def package : Package where
  matrix := Problem18P33MatrixClosure20261003.package
  polynomial := Problem18P33PolynomialClosure20261003.programs
  runtime := Problem18P33RuntimeClosure20261003.complete
  matrixProductRun := ⟨_, @Problem18P33MatrixClosure20261003.product_machine_run⟩
  matrixProductFrame := ⟨_, @Problem18P33MatrixClosure20261003.product_machine_memory_frame⟩
  matrixTransposeRun := ⟨_, @Problem18P33MatrixClosure20261003.transpose_machine_run⟩
  matrixRankRun := ⟨_, @Problem18P33MatrixClosure20261003.rank_machine_run⟩
  matrixRankPolynomial := ⟨_, @Problem18P33MatrixClosure20261003.rank_machine_polynomial⟩
  matrixSpanRun := ⟨_, @Problem18P33MatrixClosure20261003.span_machine_run⟩
  matrixSpanPolynomial := ⟨_, @Problem18P33MatrixClosure20261003.span_machine_polynomial⟩
  coordinateRun := ⟨_, @Problem18P33MatrixClosure20261003.coordinates_machine_run⟩
  kernelWitnessRun := ⟨_, @Problem18P33MatrixClosure20261003.kernel_witness_machine_run⟩
  coordinateFrame := ⟨_, @Problem18P33MatrixClosure20261003.coordinates_machine_framed_polynomial⟩
  inverseByCoordinatesRun := ⟨_, @Problem18P33MatrixClosure20261003.inverse_by_coordinates_machine_run⟩
  nativeCharacteristicRun := ⟨_, @Problem18P33MatrixClosure20261003.characteristic_machine_run⟩
  firstDependenceRun := ⟨_, @Problem18P33RuntimeClosure20261003.first_dependence_annihilator_run⟩
  algebraGenerationRun := ⟨_, @Problem18P33RuntimeClosure20261003.algebra_generation_run⟩
  denseAlgebraGenerationRun := ⟨_, @Problem18P33RuntimeClosure20261003.dense_algebra_generation_run⟩

/-- Frozen package-33 proposition. -/
def P33 : Prop := Nonempty Package

/-- Package 33 is closed by the concrete program inventories and their exact
certificates; it contains no callback or assumed implementation field. -/
theorem p33 : P33 := ⟨package⟩

end Mathproof.Problem18P33Closure20261003
end

-- Module 1612/1686: Mathproof.Meta.Problem18CountedPolynomialBird20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18CountedPolynomialBird20261001
open Matrix Polynomial CompPoly
open Mathproof.Problem18ArrayBirdCharpoly20260930

open Mathproof.Problem18CountedPolynomialArithmetic20261001
variable {K : Type*} [Field K] [BEq K] [LawfulBEq K] [DecidableEq K]

def sum (n lo : ℕ) (f : ℕ → CPolynomial K×ℕ) : CPolynomial K×ℕ :=
  if lo<n then
    let a := f lo
    let r := sum n (lo+1) f
    let s := add a.1 r.1
    (s.1,a.2+r.2+s.2)
  else (0,0)
termination_by n-lo

def step (n : ℕ) (A F : Array (CPolynomial K)) (i j : ℕ) : CPolynomial K×ℕ :=
  let d := sum n (i+1) (fun k => (BirdDet.get n F k k,0))
  let e := neg d.1
  let a := mul e.1 (BirdDet.get n A i j)
  let r := sum n (i+1) (fun k => mul (BirdDet.get n F i k) (BirdDet.get n A k j))
  let s := add a.1 r.1
  (s.1,d.2+e.2+a.2+r.2+s.2)

def stepBudget (n D : ℕ) := 20*(n+1)*(D+2)*(D+2)

def stage (n : ℕ) (A F : Array (CPolynomial K)) : Array (CPolynomial K)×ℕ :=
  let es := Array.ofFn fun ij:Fin (n*n) => step n A F ij.divNat.val ij.modNat.val
  (es.map Prod.fst,∑ij:Fin (n*n),(es[ij.val]'(by simpa [es] using ij.isLt)).2)

def stages (n : ℕ) (A : Array (CPolynomial K)) : ℕ → Array (CPolynomial K)×ℕ
  | 0 => (A,0)
  | t+1 =>
    let r := stages n A t
    let s := stage n A r.1
    (s.1,r.2+s.2)

def sign : ℕ → CPolynomial K×ℕ
  | 0 => (1,0)
  | t+1 =>
    let r := sign t
    let a := neg r.1
    (a.1,r.2+a.2)

def determinant (n : ℕ) (A : Array (CPolynomial K)) : CPolynomial K×ℕ :=
  match n with
  | 0 => (1,0)
  | t+1 =>
    let r := stages (t+1) A t
    let s := sign t
    let m := mul s.1 (BirdDet.get (t+1) r.1 0 0)
    (m.1,r.2+s.2+m.2)

def determinantBudget (n : ℕ) := n*(n*n*stepBudget n (n+1))+n+2*(n+1)*(n+1)

def inputEntry (n : ℕ) (A : Array K) (i j : Fin n) : CPolynomial K×ℕ :=
  sub (if i=j then CPolynomial.X else 0) (CPolynomial.C (BirdDet.get n A i.val j.val))

def input (n : ℕ) (A : Array K) : Array (CPolynomial K)×ℕ :=
  let es := Array.ofFn fun ij:Fin (n*n) => inputEntry n A ij.divNat ij.modNat
  (es.map Prod.fst,∑ij:Fin (n*n),(es[ij.val]'(by simpa [es] using ij.isLt)).2)

def characteristic (n : ℕ) (A : Array K) : CPolynomial K×ℕ :=
  let p := input n A
  let d := determinant n p.1
  (d.1,p.2+d.2)

end Mathproof.Problem18CountedPolynomialBird20261001
end

-- Module 1613/1686: Mathproof.Meta.Problem18CountedPolynomialDerivative20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18CountedPolynomialDerivative20261001
open CompPoly Polynomial
open Mathproof.Problem18CountedPolynomialArithmetic20261001
variable {K : Type*} [Field K] [BEq K] [LawfulBEq K] [DecidableEq K]

def natScale (x : K) : ℕ→K×ℕ
  | 0 => (0,0)
  | n+1 => let r:=natScale x n; (r.1+x,r.2+1)

def derivative (p : CPolynomial K) : CPolynomial K×ℕ :=
  tabulate (p.natDegree+1) fun i => natScale (p.coeff (i.val+1)) (i.val+1)

end Mathproof.Problem18CountedPolynomialDerivative20261001
end

-- Module 1614/1686: Mathproof.Meta.Problem18CountedKrylov20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18CountedKrylov20261001
open Matrix
open Mathproof.Problem18ArrayBirdCharpoly20260930
open Mathproof.Problem18ArrayPolynomialEval20260930
open Mathproof.Problem18CountedBoundaryMatrices20261001
variable {K : Type*} [Field K] [Fintype K] [BEq K] [LawfulBEq K] [DecidableEq K]

def entry (n : ℕ) (A : Array K) (v : Fin n→K) (i j : Fin n) : K×ℕ :=
  let r := power n A j.val
  let d := Mathproof.Problem18CountedMatrixProducts20261001.dot (matrix n r.1 i) v
  (d.1,r.2+d.2)

def krylov (n : ℕ) (A : Array K) (v : Fin n→K) : Array K×ℕ :=
  store n (entry n A v)

def krylovBudget (n : ℕ) : ℕ := n*n*(n.size*(4*n*n*n)+2*n)

def cyclicCheck {n : ℕ} (S : Matrix (Fin n) (Fin n) K) (v : Fin n→K) : Bool×ℕ :=
  let r := krylov n (arrayOf S) v
  let d := Mathproof.Problem18CountedBirdArithmetic20261001.determinant n r.1
  (decide (d.1≠0),r.2+d.2)

def candidate (n : ℕ) (A B : Array K) (v w : Fin n→K) : Array K×ℕ :=
  let X := krylov n A v
  let Y := krylov n B w
  let I := Mathproof.Problem18CountedBoundaryMatrices20261001.inverse n X.1
  let M := multiply n Y.1 I.1
  (M.1,X.2+Y.2+I.2+M.2)

end Mathproof.Problem18CountedKrylov20261001
end

-- Module 1615/1686: Mathproof.Meta.Problem18CountedBoundaryTrial20261001
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18CountedBoundaryTrial20261001
open Matrix CompPoly
open Mathproof.Problem18ArrayPolynomialEval20260930 (matrix matrix_arrayOf)
open Mathproof.Problem18ArrayBirdCharpoly20260930 (arrayOf)
variable {K : Type} [Field K] [Fintype K] [BEq K] [LawfulBEq K] [DecidableEq K]

/-- Coefficient equality executes a finite list of field comparisons. -/
def coefficientEq (p q : CPolynomial K) : Bool×ℕ :=
  let es:=List.ofFn fun i:Fin (max p.natDegree q.natDegree+1) => p.coeff i.val==q.coeff i.val
  (es.all id,es.length)

def regularCheck (p : CPolynomial K) : Bool×ℕ :=
  let d := Mathproof.Problem18CountedPolynomialDerivative20261001.derivative p
  let g := Mathproof.Problem18CountedPolynomialLoops20261001.gcd p d.1
  (Mathproof.Problem18CompPolyBoundaryRecognizer20260930.unitCheck g.1 && !(p.coeff 0==0),d.2+g.2+3)

def regularBudget (n : ℕ) := (n+1)*(n+1)+(n+1)*Mathproof.Problem18CountedPolynomialLoops20261001.remainderBudget n+3

/-- Every intermediate is materialized once. The test eagerly performs the bounded
polynomial checks even when the early recognizer would already reject. -/
def trial {b c : ℕ} (q : ℕ) (A B : Matrix (Fin c) (Fin b) K) (v w : Fin b→K) : Option Bool×ℕ :=
  let SA := Mathproof.Problem18CountedMatrixProducts20261001.mul A.transpose A
  let SB := Mathproof.Problem18CountedMatrixProducts20261001.mul B.transpose B
  let fA := Mathproof.Problem18CountedPolynomialBird20261001.characteristic b (arrayOf SA.1)
  let fB := Mathproof.Problem18CountedPolynomialBird20261001.characteristic b (arrayOf SB.1)
  let regular := regularCheck fB.1
  let eq := coefficientEq fA.1 fB.1
  let cv := Mathproof.Problem18CountedKrylov20261001.cyclicCheck SA.1 v
  let cw := Mathproof.Problem18CountedKrylov20261001.cyclicCheck SB.1 w
  let Q := Mathproof.Problem18CountedKrylov20261001.candidate b (arrayOf SA.1) (arrayOf SB.1) v w
  let D := Mathproof.Problem18CountedMatrixProducts20261001.mul (matrix b Q.1).transpose (matrix b Q.1)
  let checks := Mathproof.Problem18CountedBoundaryDegreeTests20261001.allChecks b (arrayOf SA.1) (arrayOf D.1) fA.1 q
  (if regular.1 && eq.1 then if cv.1 && cw.1 then some checks.1 else none else some false,
    SA.2+SB.2+fA.2+fB.2+regular.2+eq.2+cv.2+cw.2+Q.2+D.2+checks.2+6)

def trialBudget (b c q : ℕ) :=
  4*b*c*b+2*(3*b*b+Mathproof.Problem18CountedPolynomialBird20261001.determinantBudget b)+regularBudget b+
  2*(Mathproof.Problem18CountedKrylov20261001.krylovBudget b+Mathproof.Problem18CountedBoundaryMatrices20261001.detBudget b)+
  (2*Mathproof.Problem18CountedKrylov20261001.krylovBudget b+Mathproof.Problem18CountedBoundaryMatrices20261001.detBudget b+1+
    b*b*(Mathproof.Problem18CountedBoundaryMatrices20261001.detBudget b+1)+2*b*b*b)+2*b*b*b+
  b*Mathproof.Problem18CountedBoundaryDegreeTests20261001.degreeBudget b q b+(b+1)+6

end Mathproof.Problem18CountedBoundaryTrial20261001
end

-- Module 1616/1686: Mathproof.Meta.Problem18BoundaryTrialPolynomial20261001
section
set_option backward.isDefEq.respectTransparency false

namespace Mathproof.Problem18BoundaryTrialPolynomial20261001
open Polynomial
open Mathproof.Problem18CountedBoundaryTrial20261001

/-- The same literal arithmetic expression can be evaluated in naturals or
in the polynomial semiring. This keeps the envelope faithful to every counter. -/
def workFormula {R : Type*} [CommSemiring R] (b c qs bs : R) : R :=
  let rem := b+2+2*(b+1)*(b+1)
  let mod := 100*(b+2)*(b+2)
  let scalarDet := b*(b*b*(3*b+3))+b+1
  let polyDet := b*(b*b*(20*(b+1)*(b+1+2)*(b+1+2)))+b+2*(b+1)*(b+1)
  let krylov := b*b*(bs*(4*b*b*b)+2*b)
  let regular := (b+1)*(b+1)+(b+1)*rem+3
  let frob := 2*bs+(b*qs+2)*mod+2*(b+1)+(b+1)*rem
  let division := (b+1)+(b+1)*(3*(b+1)+1)+(b+1)+2
  let degree := frob+division+(b+1)*(2*b*b*b+b*b)+2*bs+(b*qs+1)*(4*b*b*b)+1+b*b+2*b*b*b+b*b
  4*b*c*b+2*(3*b*b+polyDet)+regular+2*(krylov+scalarDet)+
    (2*krylov+scalarDet+1+b*b*(scalarDet+1)+2*b*b*b)+2*b*b*b+b*degree+(b+1)+6

theorem trialBudget_eq_formula (b c q : ℕ) :
    trialBudget b c q=workFormula b c q.size b.size := rfl

end Mathproof.Problem18BoundaryTrialPolynomial20261001
end

-- Module 1617/1686: Mathproof.Meta.Problem18DeterministicBoundary20261001
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18DeterministicBoundary20261001
open Matrix CompPoly
open Problem18ArrayElimination20260929
open Problem18BoundaryBooleanChecks20260930
open Problem18DimensionOneBoundary20260930
variable {K:Type} [Field K] [Fintype K] [BEq K] [LawfulBEq K] [DecidableEq K]
variable {b c:ℕ}

/-- Literal deterministic cyclic vectors followed by the existing decision trial.
No fair bits, field enumeration, irreducible factorization, or root extraction occurs. -/
def query (q:ℕ) (A B:Matrix (Fin c) (Fin b) K) : Bool×ℕ :=
  let SA:=Problem18CountedMatrixProducts20261001.mul A.transpose A
  let SB:=Problem18CountedMatrixProducts20261001.mul B.transpose B
  let v:=Problem18CountedCyclicSweep20261001.cyclicVector SA.1
  let w:=Problem18CountedCyclicSweep20261001.cyclicVector SB.1
  let t:=Problem18CountedBoundaryTrial20261001.trial q A B (read v.1) (read w.1)
  (t.1.getD false,SA.2+SB.2+v.2+w.2+t.2+1)

open Problem18BoundaryUniformDensity20261001 Problem18DimensionOnePermutation20260930
open Problem18OrthogonalAssembly Problem18AllFormatRoot20260930

end Mathproof.Problem18DeterministicBoundary20261001
end

-- Module 1618/1686: Mathproof.Meta.Problem18P35BoundaryClosure20261003
section
/-!
# Package 35 boundary implementation inventory

This file freezes every boundary component that is currently an actual verified
implementation.  The native controller initializes its workspace, performs the
full cyclic sweep, computes the final annihilator and squarefree test, and
writes the source-recognizer result.  The full pair decision is the existing
counted deterministic algorithm with its explicit polynomial operation bound.
The latter is intentionally kept separate from the native `Com`: no theorem in
this file pretends that the counted functional query has already been lowered
to IMP.
-/

namespace Mathproof.Problem18P35BoundaryClosure20261003

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001
open Problem18IMPBoundarySizeExpressions20261002
open Problem18IMPBoundaryCyclicLayout20261002
open Problem18IMPBoundarySweepState20261002
open Problem18IMPBoundarySweepStep20261002
open Problem18ClaudeIMPSlots20261001
open Problem18TensorSorting20261001 Problem18TypedSourceCheck20261001
open Problem18IMPBoundaryDispatchAdapter20261002

variable {K : Type} [Field K] [Fintype K] [BEq K] [LawfulBEq K]
  [DecidableEq K] (F : FieldPresentation K)

/-- A dependent token preserves the exact type of each certificate. -/
structure Certificate where
  contract : Prop
  proof : contract

/-- Every completed boundary component.  This is deliberately not the final
P35 proposition: lowering `firstQuery`/`secondQuery`/`thirdQuery` to one native
`Com` remains a separate machine theorem. -/
structure ImplementedBoundaryComponents where
  wordBound : Certificate
  nativeExecution : Certificate
  singularCase : Certificate
  regularCase : Certificate
  zeroCase : Certificate
  allOrientations : Certificate
  firstDecision : Certificate
  secondDecision : Certificate
  thirdDecision : Certificate

end Mathproof.Problem18P35BoundaryClosure20261003
end

-- Module 1619/1686: Mathproof.Meta.Problem18P35LargeGramLeaf20261003
section
/-!
# Problem 18 package 35: literal large-branch Gram-scalar leaf

The large controller needs the scalar in the upper-left entry of `X†X` after
each intertwiner.  This file exposes the existing literal IMP matrix programs
as exactly that leaf, with their actual `Run` costs.  No evaluator or program
implementation is supplied as a hypothesis.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

namespace Mathproof.Problem18P35LargeGramLeaf20261003

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930
open Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001
open Problem18ClaudeIMPSlots20261001
open Problem18P34AssemblyMatrixGramSetup20261003
open Problem18IMPMatrixMemory20261001

def unitaryCost (e exponent n : Nat) : Nat :=
  ((Problem18IMPMatrixPowerMap20261001.stepCost e exponent + 4) * (n*n) + 6) +
    (15 + Problem18IMPMatrixProductLoop20261001.cost e n n n)

variable {K : Type} [Field K] [Fintype K]

end Mathproof.Problem18P35LargeGramLeaf20261003
end

-- Module 1620/1686: Mathproof.Meta.Problem18P35LargeClosure20261003
section
/-!
# Problem 18 package 35: exact large-branch semantic endpoint and concrete inventory

This file freezes the already verified deterministic large query and the exact
compiled components currently available for it.  It intentionally does not
identify the component inventory with a composed IMP query: that final
composition requires concrete tensor-to-covariant materializers and the
post-intertwiner Gram/final-test controller.
-/

namespace Mathproof.Problem18P35LargeClosure20261003

open Mathproof.Problem18AllFormatRoot20260930
open Problem18OrthogonalAssembly (RectTensor)

/-- The literal deterministic large-format query already proved correct in the
project.  This is definitionally the root-facing `rawLargeCheck`. -/
def largeQuery {K : Type} [Field K] [DecidableEq K] {a b c : Nat}
    (ha : 0 < a) (hb : 0 < b) (u : Bool) (p q : Nat)
    (A B : RectTensor a b c K) : Bool :=
  Mathproof.Problem18LargeRootDecision20261001.rawLargeCheck ha hb u p q A B

theorem largeQuery_eq {K : Type} [Field K] [DecidableEq K] {a b c : Nat}
    (ha : 0 < a) (hb : 0 < b) (u : Bool) (p q : Nat)
    (A B : RectTensor a b c K) :
    largeQuery ha hb u p q A B =
      Mathproof.Problem18LargeRootDecision20261001.rawLargeCheck ha hb u p q A B := rfl

/-- A dependent proof token retains an imported certificate at its complete
inferred type, without restating or weakening any of its preconditions. -/
structure Certificate where
  contract : Prop
  certified : contract

/-- Literal compiled programs which the final composed large controller may
reuse wholesale.  There are no program, execution, or arithmetic callbacks in
this inventory. -/
structure MachineInventory where
  matrix : Mathproof.Problem18P33MatrixClosure20261003.Package
  algebraProgram : Lax13Proofs.Imp.Com
  algebraProgram_eq : algebraProgram =
    Mathproof.Problem18IMPAlgebraDenseGeneration20261002.program
  intertwinerProgram : Lax13Proofs.Imp.Com
  intertwinerProgram_eq : intertwinerProgram =
    Mathproof.Problem18IMPDenseIntertwiner20261002.program
  algebraRun : Certificate
  algebraCorrect : Certificate
  intertwinerRun : Certificate
  matrixProductRun : Certificate
  matrixProductFrame : Certificate
  matrixPowerRun : Certificate
  matrixTransposeRun : Certificate
  ordinaryGramLeafRun : Certificate
  unitaryGramLeafRun : Certificate

end Mathproof.Problem18P35LargeClosure20261003
end

-- Module 1632/1686: Mathproof.Meta.Problem18PairBoundaryModeCompare20261004
section
/-!
# Pair boundary modes: a runtime word-segment equality test

`segEq arr idx cnt o1 o2 flag` sets `flag` to `1` iff
`arr[o1+k] = arr[o2+k]` for every `k < cnt`, and to `0` otherwise.
All four quantities are runtime registers; the syntax is fixed.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mathproof.Problem18PairBoundaryModeCompare20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18IMPFieldLayout20261001

def segEqBody (arr idx o1 o2 flag : String) : Com :=
  .seq (.ite (.eq (.get arr (.bin .add (.var o1) (.var idx)))
      (.get arr (.bin .add (.var o2) (.var idx))))
      .skip (.assign flag (.lit 0)))
    (.assign idx (.bin .add (.var idx) (.lit 1)))

def segEq (arr idx cnt o1 o2 flag : String) : Com :=
  .seq (.assign flag (.lit 1)) <| .seq (.assign idx (.lit 0))
    (.while (.lt (.var idx) (.var cnt)) (segEqBody arr idx o1 o2 flag))

theorem getElem?_of_getD {l : List Nat} {k : Nat} (h : k<l.length) :
    l[k]?=some (l.getD k 0) := by
  simp [List.getD,List.getElem?_eq_getElem h]

theorem segEq_run {arr idx cnt o1 o2 flag : String}
    (hic : idx≠cnt) (hi1 : idx≠o1) (hi2 : idx≠o2) (hif : idx≠flag)
    (hfc : flag≠cnt) (hf1 : flag≠o1) (hf2 : flag≠o2)
    {B n b1 b2 : Nat} (sigma : Env)
    (hB1 : 1<B) (hn : n<B) (hcount : sigma.vars cnt=n)
    (h1 : sigma.vars o1=b1) (h2 : sigma.vars o2=b2)
    (h1B : b1+n<B) (h2B : b2+n<B)
    (hfit1 : b1+n≤(sigma.arrs arr).length) (hfit2 : b2+n≤(sigma.arrs arr).length)
    (hword : ∀k<n,(sigma.arrs arr).getD (b1+k) 0<B ∧ (sigma.arrs arr).getD (b2+k) 0<B) :
    ∃tau,Run B (segEq arr idx cnt o1 o2 flag) sigma tau (20*n+8) ∧
      (tau.vars flag=0 ∨ tau.vars flag=1) ∧
      (tau.vars flag=1 ↔ ∀k<n,(sigma.arrs arr).getD (b1+k) 0=(sigma.arrs arr).getD (b2+k) 0) ∧
      tau.arrs=sigma.arrs ∧
      (∀x,x≠idx→x≠flag→tau.vars x=sigma.vars x) ∧
      tau.inp=sigma.inp ∧ tau.out=sigma.out := by
  let w : Nat→Nat→Prop:=fun k _=>(sigma.arrs arr).getD (b1+k) 0=(sigma.arrs arr).getD (b2+k) 0
  let I : Env→Prop:=fun rho=>rho.vars idx≤n ∧ rho.vars cnt=n ∧
    rho.vars o1=b1 ∧ rho.vars o2=b2 ∧ rho.arrs=sigma.arrs ∧
    ((rho.vars flag=1 ∧ ∀k< rho.vars idx,w k 0) ∨
     (rho.vars flag=0 ∧ ∃k< rho.vars idx,¬w k 0))
  let V : Env→Nat:=fun rho=>n-rho.vars idx
  have hdef : ∀rho,I rho →
      ∃v,(Cond.lt (.var idx) (.var cnt)).evalB B rho=some v := by
    intro rho h
    exact evalB_condLt_vars (by have:=h.1;omega) (by rw [h.2.1];exact hn)
  have hstep : ∀rho,I rho →
      (Cond.lt (.var idx) (.var cnt)).evalB B rho=some true →
      ∃tau,Run B (segEqBody arr idx o1 o2 flag) rho tau 16 ∧ I tau ∧ V tau<V rho := by
    intro rho h hc
    obtain ⟨hidx,hcnt,ho1,ho2,harr,hflag⟩:=h
    have htest:=evalB_condLt
      (evalB_var (by omega : rho.vars idx<B))
      (evalB_var (by rw [hcnt];exact hn : rho.vars cnt<B))
    rw [hc,hcnt] at htest
    have hi : rho.vars idx<n:=by simpa using htest.symm
    have ha1 : (Expr.bin .add (.var o1) (.var idx)).evalB B rho=some (b1+rho.vars idx) := by
      have := evalB_bin (op:=.add) (evalB_var (σ:=rho) (x:=o1) (B:=B) (by rw [ho1];omega))
        (evalB_var (σ:=rho) (x:=idx) (B:=B) (by omega)) (by simp [Bop.apply,ho1];omega)
      simpa [Bop.apply,ho1] using this
    have ha2 : (Expr.bin .add (.var o2) (.var idx)).evalB B rho=some (b2+rho.vars idx) := by
      have := evalB_bin (op:=.add) (evalB_var (σ:=rho) (x:=o2) (B:=B) (by rw [ho2];omega))
        (evalB_var (σ:=rho) (x:=idx) (B:=B) (by omega)) (by simp [Bop.apply,ho2];omega)
      simpa [Bop.apply,ho2] using this
    have hl1 : b1+rho.vars idx<(sigma.arrs arr).length := by omega
    have hl2 : b2+rho.vars idx<(sigma.arrs arr).length := by omega
    have hg1 : (Expr.get arr (.bin .add (.var o1) (.var idx))).evalB B rho=
        some ((sigma.arrs arr).getD (b1+rho.vars idx) 0) :=
      evalB_get ha1 (by rw [harr];exact getElem?_of_getD hl1) (hword _ hi).1
    have hg2 : (Expr.get arr (.bin .add (.var o2) (.var idx))).evalB B rho=
        some ((sigma.arrs arr).getD (b2+rho.vars idx) 0) :=
      evalB_get ha2 (by rw [harr];exact getElem?_of_getD hl2) (hword _ hi).2
    have hcond:=evalB_condEq hg1 hg2
    -- the conditional
    have hite : ∃rho1,Run B (.ite (.eq (.get arr (.bin .add (.var o1) (.var idx)))
        (.get arr (.bin .add (.var o2) (.var idx)))) .skip (.assign flag (.lit 0))) rho rho1 12 ∧
        rho1.vars idx=rho.vars idx ∧ rho1.vars cnt=n ∧ rho1.vars o1=b1 ∧ rho1.vars o2=b2 ∧
        rho1.arrs=sigma.arrs ∧
        ((rho1.vars flag=1 ∧ ∀k< rho.vars idx+1,w k 0) ∨
         (rho1.vars flag=0 ∧ ∃k< rho.vars idx+1,¬w k 0)) := by
      by_cases heq : w (rho.vars idx) 0
      · have hb : ((sigma.arrs arr).getD (b1+rho.vars idx) 0==
            (sigma.arrs arr).getD (b2+rho.vars idx) 0)=true := by
          exact beq_iff_eq.mpr heq
        refine ⟨rho,(Run.ite_true (hcond.trans (by rw [hb])) Run.skip).mono (by simp),
          rfl,hcnt,ho1,ho2,harr,?_⟩
        rcases hflag with ⟨hf,hall⟩|⟨hf,hex⟩
        · left
          refine ⟨hf,fun k hk=>?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk|hk
          · exact hall k hk
          · rw [hk];exact heq
        · right
          obtain ⟨k,hk,hn⟩:=hex
          exact ⟨hf,k,by omega,hn⟩
      · have hb : ((sigma.arrs arr).getD (b1+rho.vars idx) 0==
            (sigma.arrs arr).getD (b2+rho.vars idx) 0)=false := by
          exact beq_eq_false_iff_ne.mpr heq
        refine ⟨rho.setVar flag 0,
          (Run.ite_false (hcond.trans (by rw [hb]))
            (Run.assign (x:=flag) (evalB_lit (by omega : 0<B)))).mono (by simp),
          by simp [hif],by simp [hfc.symm,hcnt],by simp [hf1.symm,ho1],by simp [hf2.symm,ho2],
          by simp [harr],?_⟩
        right
        exact ⟨by simp,rho.vars idx,by omega,heq⟩
    obtain ⟨rho1,hr1,hidx1,hcnt1,ho11,ho21,harr1,hflag1⟩:=hite
    have hinc : (Expr.bin .add (.var idx) (.lit 1)).evalB B rho1=
        some (rho.vars idx+1) := by
      have := evalB_bin (op:=.add) (evalB_var (σ:=rho1) (x:=idx) (B:=B) (by rw [hidx1];omega))
        (evalB_lit (σ:=rho1) (B:=B) (n:=1) (by omega)) (by simp [Bop.apply,hidx1];omega)
      simpa [Bop.apply,hidx1] using this
    refine ⟨rho1.setVar idx (rho.vars idx+1),
      (hr1.seq (Run.assign (x:=idx) hinc)).mono (by simp),?_,?_⟩
    · refine ⟨by simp;omega,by simp [hic.symm,hcnt1],by simp [hi1.symm,ho11],
        by simp [hi2.symm,ho21],by simp [harr1],?_⟩
      simpa [Ne.symm hif] using hflag1
    · show n-(rho1.setVar idx (rho.vars idx+1)).vars idx<n-rho.vars idx
      simp;omega
  have hI : I ((sigma.setVar flag 1).setVar idx 0) := by
    refine ⟨by simp,?_,?_,?_,rfl,?_⟩
    · simp [hic.symm,hfc.symm,hcount]
    · simp [hi1.symm,hf1.symm,h1]
    · simp [hi2.symm,hf2.symm,h2]
    · left;simp [Ne.symm hif]
  obtain ⟨tau,hr,hτ,hfalse⟩:=Run.while_count I V 16 hdef hstep hI
  obtain ⟨hidx,hcnt,-,-,harr,hflag⟩:=hτ
  have ht:=evalB_condLt
    (evalB_var (by omega : tau.vars idx<B))
    (evalB_var (by rw [hcnt];exact hn : tau.vars cnt<B))
  rw [hfalse,hcnt] at ht
  have hiN:tau.vars idx=n:=by
    have hh:¬tau.vars idx<n:=by simpa using ht.symm
    omega
  have hrun:Run B (segEq arr idx cnt o1 o2 flag) sigma tau (20*n+8) := by
    have hh:=(Run.assign (σ:=sigma) (x:=flag) (evalB_lit (by omega : 1<B))).seq
      ((Run.assign (σ:=sigma.setVar flag 1) (x:=idx) (evalB_lit (by omega : 0<B))).seq hr)
    apply hh.mono
    simp [V,Cond.size,Expr.size]
    omega
  refine ⟨tau,hrun,?_,?_,harr,?_,?_,?_⟩
  · rcases hflag with ⟨h,_⟩|⟨h,_⟩
    · exact Or.inr h
    · exact Or.inl h
  · rw [hiN] at hflag
    rcases hflag with ⟨h,hall⟩|⟨h,hex⟩
    · exact ⟨fun _=>hall,fun _=>h⟩
    · constructor
      · intro h';omega
      · intro hall
        obtain ⟨k,hk,hn⟩:=hex
        exact absurd (hall k hk) hn
  · intro x hx hy
    apply (run_frame hrun).1 x
    simp [segEq,segEqBody,scalarWrites,hx,hy]
  · exact (run_frame hrun).2.2.2.1 (by simp [segEq,segEqBody,noRead])
  · exact (run_frame hrun).2.2.2.2 (by simp [segEq,segEqBody,Com.NoWrite])

end Mathproof.Problem18PairBoundaryModeCompare20261004
end

-- Module 1637/1686: Mathproof.Meta.Problem18PairBoundaryModeC2Base20261004
section
/-!
# Pair boundary modes, characteristic two: runtime size expressions and basics

`Sz` is fixed size syntax over the three runtime dimensions `n` (register
`cols`), `d` (register `dimC`), `e` (register `P18.e`) and a side base register
`sb`. The layout of the private mode bank is written in it.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mathproof.Problem18PairBoundaryModeC2Base20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001
open Problem18IMPFieldPresentation20261001

abbrev nR : String := Problem18IMPTensorGather20261002.cols
abbrev dR : String := Problem18P36LargeCovariantController20261003.dimC
abbrev eR : String := canonical.e
def sbR : String := "P18.pairBoundary.mode.sb"

inductive Sz where
  | lit : Nat → Sz
  | vn : Sz
  | vd : Sz
  | ve : Sz
  | vsb : Sz
  | add : Sz → Sz → Sz
  | mul : Sz → Sz → Sz

namespace Sz

def value : Sz → Nat → Nat → Nat → Nat → Nat
  | .lit c, _, _, _, _ => c
  | .vn, x, _, _, _ => x
  | .vd, _, x, _, _ => x
  | .ve, _, _, x, _ => x
  | .vsb, _, _, _, x => x
  | .add a b, x1, x2, x3, x4 => value a x1 x2 x3 x4 + value b x1 x2 x3 x4
  | .mul a b, x1, x2, x3, x4 => value a x1 x2 x3 x4 * value b x1 x2 x3 x4

def majorant : Sz → Nat → Nat → Nat → Nat → Nat
  | .lit c, _, _, _, _ => c+1
  | .vn, x, _, _, _ => x+1
  | .vd, _, x, _, _ => x+1
  | .ve, _, _, x, _ => x+1
  | .vsb, _, _, _, x => x+1
  | .add a b, x1, x2, x3, x4 => majorant a x1 x2 x3 x4 + majorant b x1 x2 x3 x4
  | .mul a b, x1, x2, x3, x4 => majorant a x1 x2 x3 x4 * majorant b x1 x2 x3 x4

def expr : Sz → Expr
  | .lit c => .lit c
  | .vn => .var nR
  | .vd => .var dR
  | .ve => .var eR
  | .vsb => .var sbR
  | .add a b => .bin .add (expr a) (expr b)
  | .mul a b => .bin .mul (expr a) (expr b)

theorem majorant_pos (s : Sz) (n d e b : Nat) : 0 < majorant s n d e b := by
  induction s with
  | add a c ha hc => simp only [majorant]; omega
  | mul a c ha hc => simp only [majorant]; exact Nat.mul_pos ha hc
  | _ => simp only [majorant]; omega

theorem value_lt (s : Sz) (n d e b : Nat) : value s n d e b < majorant s n d e b := by
  induction s with
  | add a c ha hc => simp only [value,majorant]; omega
  | mul a c ha hc =>
    simp only [value,majorant]
    exact (Nat.mul_le_mul_left _ (Nat.le_of_lt hc)).trans_lt
      (Nat.mul_lt_mul_of_pos_right ha (majorant_pos c n d e b))
  | _ => simp only [value,majorant]; omega

theorem expr_eval (s : Sz) {B n d e b : Nat} {σ : Env}
    (hn : σ.vars nR = n) (hd : σ.vars dR = d) (he : σ.vars eR = e) (hb : σ.vars sbR = b)
    (hB : majorant s n d e b < B) :
    (expr s).evalB B σ = some (value s n d e b) := by
  induction s with
  | lit c => exact evalB_lit (by simp only [majorant] at hB; omega)
  | vn => simpa only [expr,value,hn] using
      evalB_var (B:=B) (σ:=σ) (x:=nR) (by rw [hn]; simp only [majorant] at hB; omega)
  | vd => simpa only [expr,value,hd] using
      evalB_var (B:=B) (σ:=σ) (x:=dR) (by rw [hd]; simp only [majorant] at hB; omega)
  | ve => simpa only [expr,value,he] using
      evalB_var (B:=B) (σ:=σ) (x:=eR) (by rw [he]; simp only [majorant] at hB; omega)
  | vsb => simpa only [expr,value,hb] using
      evalB_var (B:=B) (σ:=σ) (x:=sbR) (by rw [hb]; simp only [majorant] at hB; omega)
  | add a c ha hc =>
    have h1 : majorant a n d e b < B := by simp only [majorant] at hB; omega
    have h2 : majorant c n d e b < B := by simp only [majorant] at hB; omega
    have hv := (value_lt (.add a c) n d e b).trans hB
    simp only [value] at hv
    have := evalB_bin (op:=.add) (ha h1) (hc h2) (by simpa [Bop.apply] using hv)
    simpa [expr,value,Bop.apply] using this
  | mul a c ha hc =>
    have hpa := majorant_pos a n d e b
    have hpc := majorant_pos c n d e b
    simp only [majorant] at hB
    have h1 : majorant a n d e b < B := (Nat.le_mul_of_pos_right _ hpc).trans_lt hB
    have h2 : majorant c n d e b < B := (Nat.le_mul_of_pos_left _ hpa).trans_lt hB
    have hv := (value_lt (.mul a c) n d e b).trans (by simpa only [majorant] using hB)
    simp only [value] at hv
    have := evalB_bin (op:=.mul) (ha h1) (hc h2) (by simpa [Bop.apply] using hv)
    simpa [expr,value,Bop.apply] using this

/-- Registers read by size syntax. -/
def reads : List String := [nR,dR,eR,sbR]

end Sz

local infixl:65 " +ₛ " => Sz.add
local infixl:70 " *ₛ " => Sz.mul
local notation "Cₛ" => Sz.lit

/-! ## Layout of one side (slot offsets from the side base) -/

def oOne : Sz := Cₛ 0
def oXT : Sz := Sz.vd
def oX : Sz := Sz.vd +ₛ Sz.vn *ₛ Sz.vd
def oS : Sz := oX +ₛ Sz.vd *ₛ Sz.vn
def oW : Sz := oS +ₛ Sz.vn *ₛ Sz.vn
def oU : Sz := oW +ₛ Sz.vn
def oK1 : Sz := oU +ₛ (Sz.vn +ₛ Cₛ 1) *ₛ Sz.vn
def oUT : Sz := oK1 +ₛ Cₛ 3
def oG : Sz := oUT +ₛ Sz.vn *ₛ (Sz.vn +ₛ Cₛ 1)
def oT : Sz := oG +ₛ (Sz.vn +ₛ Cₛ 1) *ₛ (Sz.vn +ₛ Cₛ 1)
def oK2 : Sz := oT +ₛ (Sz.vn +ₛ Cₛ 1)
def sideLen : Sz := oK2 +ₛ Cₛ 3

/-- Word address of a region: `sb + e * offset`. -/
def atW (o : Sz) : Sz := Sz.vsb +ₛ Sz.ve *ₛ o

def xtN (n d : Nat) : Nat := d
def xN (n d : Nat) : Nat := d+n*d
def sN (n d : Nat) : Nat := xN n d+d*n
def wN (n d : Nat) : Nat := sN n d+n*n
def uN (n d : Nat) : Nat := wN n d+n
def k1N (n d : Nat) : Nat := uN n d+(n+1)*n
def utN (n d : Nat) : Nat := k1N n d+3
def gN (n d : Nat) : Nat := utN n d+n*(n+1)
def tN (n d : Nat) : Nat := gN n d+(n+1)*(n+1)
def k2N (n d : Nat) : Nat := tN n d+(n+1)
def sideN (n d : Nat) : Nat := k2N n d+3

theorem value_oXT (n d e b : Nat) : Sz.value oXT n d e b = xtN n d := rfl
theorem value_oX (n d e b : Nat) : Sz.value oX n d e b = xN n d := rfl
theorem value_oS (n d e b : Nat) : Sz.value oS n d e b = sN n d := rfl
theorem value_oW (n d e b : Nat) : Sz.value oW n d e b = wN n d := rfl
theorem value_oU (n d e b : Nat) : Sz.value oU n d e b = uN n d := rfl
theorem value_oK1 (n d e b : Nat) : Sz.value oK1 n d e b = k1N n d := rfl
theorem value_oUT (n d e b : Nat) : Sz.value oUT n d e b = utN n d := rfl
theorem value_oG (n d e b : Nat) : Sz.value oG n d e b = gN n d := rfl
theorem value_oT (n d e b : Nat) : Sz.value oT n d e b = tN n d := rfl
theorem value_oK2 (n d e b : Nat) : Sz.value oK2 n d e b = k2N n d := rfl
theorem value_sideLen (n d e b : Nat) : Sz.value sideLen n d e b = sideN n d := rfl
theorem value_atW (o : Sz) (n d e b : Nat) :
    Sz.value (atW o) n d e b = b + e * Sz.value o n d e b := rfl

/-! ## Private banks -/

def modeMem : String := "P18.pairBoundary.mode.mem"
def spanMem : String := "P18.pairBoundary.mode.span"

/-- Required length of the private matrix bank: modulus, gap word, two sides. -/
def charTwoMemLen (n d e : Nat) : Nat := e+1+2*(e*sideN n d)

/-- Required length of the private span bank: modulus, gap word, span slots. -/
def charTwoSpanLen (n d e : Nat) : Nat := e+1+e*(5+d+n*d)

/-! ## Bounded register values -/

/-! ## Field-level memory facts -/

variable {K : Type} [Field K] (F : FieldPresentation K)

theorem matrix_congr {σ τ : Env} {base m n : Nat}
    (h : ∀ j, base ≤ j → j < base + F.e*(m*n) →
      (τ.arrs canonical.mem).getD j 0 = (σ.arrs canonical.mem).getD j 0) :
    Problem18IMPMatrixMemory20261001.matrix F τ base m n =
      Problem18IMPMatrixMemory20261001.matrix F σ base m n := by
  funext i j
  unfold Problem18IMPMatrixMemory20261001.matrix
  congr 1
  funext t
  unfold slice Problem18IMPMatrixMemory20261001.address
  apply h
  · omega
  · have h1 := Problem18IMPMatrixMemory20261001.index_lt i j
    have h2 : i.val*n+j.val+1 ≤ m*n := h1
    have h3 := Nat.mul_le_mul_left F.e h2
    have := t.isLt
    nlinarith

theorem decode_unit : decode F (fun i : Fin F.e => if i.val = 0 then 1 else 0) = 1 := by
  unfold decode
  have he := F.degree_pos
  rw [Finset.sum_eq_single ⟨0,he⟩]
  · simp
  · intro b _ hb
    have : b.val ≠ 0 := fun h => hb (Fin.ext h)
    simp [this]
  · simp

theorem decode_zero_digits : decode F (fun _ : Fin F.e => 0) = 0 := by
  simp [decode]

end Mathproof.Problem18PairBoundaryModeC2Base20261004
end

-- Module 1638/1686: Mathproof.Meta.Problem18PairBoundaryModeC2Fill20261004
section
/-!
# Pair boundary modes, characteristic two: writing a block of field ones

`fill` writes the canonical digits of `1` (`1,0,…,0`) into `cnt` consecutive
words of `P18.mem` from `base`; `cnt`, `base` and `e` are runtime registers.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mathproof.Problem18PairBoundaryModeC2Fill20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001
open Problem18IMPFieldPresentation20261001
open Mathproof.Problem18PairBoundaryModeC2Base20261004

def fj : String := "P18.pairBoundary.mode.fill.j"
def fcnt : String := "P18.pairBoundary.mode.fill.cnt"
def fbase : String := "P18.pairBoundary.mode.fill.base"

def digitIsZero : Cond :=
  .eq (.bin .sub (.var fj) (.bin .mul (.bin .div (.var fj) (.var eR)) (.var eR))) (.lit 0)

def fillBody : Com :=
  .seq (.ite digitIsZero
      (.store canonical.mem (.bin .add (.var fbase) (.var fj)) (.lit 1))
      (.store canonical.mem (.bin .add (.var fbase) (.var fj)) (.lit 0)))
    (.assign fj (.bin .add (.var fj) (.lit 1)))

def fill : Com :=
  .seq (.assign fj (.lit 0)) (.while (.lt (.var fj) (.var fcnt)) fillBody)

theorem vsn {σ : Env} {x y : String} {v : Nat} (h : y ≠ x) :
    (σ.setVar x v).vars y = σ.vars y := by simp [h]

def unitDigit (e j : Nat) : Nat := if j % e = 0 then 1 else 0

theorem fill_run {B N b e : Nat} (σ : Env) (he0 : 0 < e)
    (hB1 : 1 < B) (hN : σ.vars fcnt = N) (hb : σ.vars fbase = b) (he : σ.vars eR = e)
    (hNB : N < B) (hbB : b + N < B) (heB : e < B)
    (hfit : b + N ≤ (σ.arrs canonical.mem).length) :
    ∃ τ, Run B fill σ τ (30*N+8) ∧
      (∀ k < N, (τ.arrs canonical.mem).getD (b+k) 0 = unitDigit e k) ∧
      (∀ j, (j < b ∨ b + N ≤ j) →
        (τ.arrs canonical.mem).getD j 0 = (σ.arrs canonical.mem).getD j 0) ∧
      (τ.arrs canonical.mem).length = (σ.arrs canonical.mem).length ∧
      (∀ a, a ≠ canonical.mem → τ.arrs a = σ.arrs a) ∧
      (∀ x, x ≠ fj → τ.vars x = σ.vars x) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  let I : Env → Prop := fun ρ => ρ.vars fj ≤ N ∧ ρ.vars fcnt = N ∧ ρ.vars fbase = b ∧
    ρ.vars eR = e ∧
    (ρ.arrs canonical.mem).length = (σ.arrs canonical.mem).length ∧
    (∀ a, a ≠ canonical.mem → ρ.arrs a = σ.arrs a) ∧
    (∀ k < ρ.vars fj, (ρ.arrs canonical.mem).getD (b+k) 0 = unitDigit e k) ∧
    (∀ j, (j < b ∨ b + ρ.vars fj ≤ j) →
      (ρ.arrs canonical.mem).getD j 0 = (σ.arrs canonical.mem).getD j 0)
  let V : Env → Nat := fun ρ => N - ρ.vars fj
  have hdef : ∀ ρ, I ρ → ∃ v, (Cond.lt (.var fj) (.var fcnt)).evalB B ρ = some v := by
    intro ρ h
    exact evalB_condLt_vars (by have := h.1; omega) (by rw [h.2.1]; exact hNB)
  have hstep : ∀ ρ, I ρ → (Cond.lt (.var fj) (.var fcnt)).evalB B ρ = some true →
      ∃ τ, Run B fillBody ρ τ 26 ∧ I τ ∧ V τ < V ρ := by
    intro ρ h hc
    obtain ⟨hj,hcnt,hbase,hee,hlen,harr,hin,hout⟩ := h
    have htest := evalB_condLt (evalB_var (by omega : ρ.vars fj < B))
      (evalB_var (by rw [hcnt]; exact hNB : ρ.vars fcnt < B))
    rw [hc,hcnt] at htest
    have hi : ρ.vars fj < N := by simpa using htest.symm
    obtain ⟨j,hjeq⟩ : ∃ j, ρ.vars fj = j := ⟨_,rfl⟩
    rw [hjeq] at hi hj
    have hjB : j < B := by omega
    have hdiv : (Expr.bin .div (.var fj) (.var eR)).evalB B ρ = some (j / e) := by
      have := evalB_bin (op:=.div) (evalB_var (σ:=ρ) (x:=fj) (B:=B) (by rw [hjeq]; exact hjB))
        (evalB_var (σ:=ρ) (x:=eR) (B:=B) (by rw [hee]; exact heB))
        (by simp only [Bop.apply, hee]; rw [hjeq]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hjB)
      simpa [Bop.apply, hee, hjeq] using this
    have hmul : (Expr.bin .mul (.bin .div (.var fj) (.var eR)) (.var eR)).evalB B ρ =
        some (j / e * e) := by
      have := evalB_bin (op:=.mul) hdiv (evalB_var (σ:=ρ) (x:=eR) (B:=B) (by rw [hee]; exact heB))
        (by simp only [Bop.apply, hee]; exact lt_of_le_of_lt (Nat.div_mul_le_self _ _) hjB)
      simpa [Bop.apply, hee, hjeq] using this
    have hsub : (Expr.bin .sub (.var fj) (.bin .mul (.bin .div (.var fj) (.var eR)) (.var eR))).evalB
        B ρ = some (j % e) := by
      have := evalB_bin (op:=.sub) (evalB_var (σ:=ρ) (x:=fj) (B:=B) (by rw [hjeq]; exact hjB)) hmul
        (by simp only [Bop.apply]; omega)
      have hm : j - j / e * e = j % e := by
        have := Nat.div_add_mod j e
        rw [Nat.mul_comm] at this
        omega
      simpa [Bop.apply, hm, hjeq, hee] using this
    have hcond := evalB_condEq hsub (evalB_lit (σ:=ρ) (B:=B) (n:=0) (by omega))
    have haddr : (Expr.bin .add (.var fbase) (.var fj)).evalB B ρ = some (b + j) := by
      have := evalB_bin (op:=.add) (evalB_var (σ:=ρ) (x:=fbase) (B:=B) (by rw [hbase]; omega))
        (evalB_var (σ:=ρ) (x:=fj) (B:=B) (by rw [hjeq]; exact hjB)) (by simp only [Bop.apply, hbase]; omega)
      simpa [Bop.apply, hbase, hjeq] using this
    have hidx : b + j < (ρ.arrs canonical.mem).length := by rw [hlen]; omega
    let ρ1 := ρ.setArr canonical.mem (b + j) (unitDigit e j)
    have hr1 : Run B (.ite digitIsZero
        (.store canonical.mem (.bin .add (.var fbase) (.var fj)) (.lit 1))
        (.store canonical.mem (.bin .add (.var fbase) (.var fj)) (.lit 0))) ρ ρ1 20 := by
      by_cases hz : j % e = 0
      · have hb' : (j % e == 0) = true := by simp [hz]
        have := Run.ite_true (c:=(.store canonical.mem (.bin .add (.var fbase) (.var fj)) (.lit 1)))
          (d:=(.store canonical.mem (.bin .add (.var fbase) (.var fj)) (.lit 0)))
          (hcond.trans (by rw [hb']))
          (Run.store haddr (evalB_lit (σ:=ρ) (B:=B) (n:=1) hB1) hidx)
        have hu : unitDigit e j = 1 := by simp [unitDigit, hz]
        simpa [ρ1, hu, digitIsZero, Cond.size, Expr.size] using this.mono (by simp [digitIsZero])
      · have hb' : (j % e == 0) = false := by simp [hz]
        have := Run.ite_false (c:=(.store canonical.mem (.bin .add (.var fbase) (.var fj)) (.lit 1)))
          (d:=(.store canonical.mem (.bin .add (.var fbase) (.var fj)) (.lit 0)))
          (hcond.trans (by rw [hb']))
          (Run.store haddr (evalB_lit (σ:=ρ) (B:=B) (n:=0) (by omega)) hidx)
        have hu : unitDigit e j = 0 := by simp [unitDigit, hz]
        simpa [ρ1, hu, digitIsZero, Cond.size, Expr.size] using this.mono (by simp [digitIsZero])
    have hinc : (Expr.bin .add (.var fj) (.lit 1)).evalB B ρ1 = some (j + 1) := by
      have := evalB_bin (op:=.add) (evalB_var (σ:=ρ1) (x:=fj) (B:=B) (by simp [ρ1, hjeq]; omega))
        (evalB_lit (σ:=ρ1) (B:=B) (n:=1) hB1) (by simp [Bop.apply, ρ1, hjeq]; omega)
      simpa [Bop.apply, ρ1, hjeq] using this
    refine ⟨ρ1.setVar fj (j+1), (hr1.seq (Run.assign (x:=fj) hinc)).mono (by simp), ?_, ?_⟩
    · refine ⟨by simp; omega, (vsn (by decide)).trans hcnt, (vsn (by decide)).trans hbase,
        (vsn (by decide)).trans hee, by simp [ρ1, hlen], ?_, ?_, ?_⟩
      · intro a ha; simp [ρ1, ha, harr a ha]
      · intro k hk
        simp only [vars_setVar, ↓reduceIte] at hk
        simp only [ρ1, arrs_setVar, arrs_setArr, ↓reduceIte]
        by_cases hkj : k = j
        · subst hkj; exact Mathproof.Problem18PairBoundaryCopy20261004.getD_set_self hidx
        · rw [Mathproof.Problem18PairBoundaryCopy20261004.getD_set_ne (by omega)]
          exact hin k (by rw [hjeq]; omega)
      · intro i hi'
        simp only [vars_setVar, ↓reduceIte] at hi'
        simp only [ρ1, arrs_setVar, arrs_setArr, ↓reduceIte]
        rw [Mathproof.Problem18PairBoundaryCopy20261004.getD_set_ne (by omega)]
        exact hout i (by rw [hjeq]; omega)
    · show N - (ρ1.setVar fj (j+1)).vars fj < N - ρ.vars fj
      simp; omega
  have hI : I (σ.setVar fj 0) := by
    refine ⟨by simp, (vsn (by decide)).trans hN, (vsn (by decide)).trans hb, (vsn (by decide)).trans he,
      rfl, fun _ _ => rfl, by simp, fun _ _ => rfl⟩
  obtain ⟨τ, hr, hτ, hfalse⟩ := Run.while_count I V 26 hdef hstep hI
  obtain ⟨hj, hcnt, -, -, hlen, harr, hin, hout⟩ := hτ
  have ht := evalB_condLt (evalB_var (by omega : τ.vars fj < B))
    (evalB_var (by rw [hcnt]; exact hNB : τ.vars fcnt < B))
  rw [hfalse, hcnt] at ht
  have hjN : τ.vars fj = N := by
    have hh : ¬ τ.vars fj < N := by simpa using ht.symm
    omega
  have hrun : Run B fill σ τ (30*N+8) := by
    have hh := (Run.assign (σ:=σ) (x:=fj) (evalB_lit (by omega : 0 < B))).seq hr
    apply hh.mono
    simp [V, Cond.size, Expr.size]
    omega
  refine ⟨τ, hrun, fun k hk => hin k (by omega), fun j hj' => hout j (by omega), hlen, harr, ?_, ?_, ?_⟩
  · intro x hx
    apply (run_frame hrun).1 x
    simp [fill, fillBody, scalarWrites, hx]
  · exact (run_frame hrun).2.2.2.1 (by simp [fill, fillBody, noRead])
  · exact (run_frame hrun).2.2.2.2 (by simp [fill, fillBody, Com.NoWrite])

variable {K : Type} [Field K] (F : FieldPresentation K)

/-- A filled block decodes to the all-ones matrix. -/
theorem fill_matrix {σ : Env} {b m c : Nat}
    (h : ∀ k < F.e*(m*c), (σ.arrs canonical.mem).getD (b+k) 0 = unitDigit F.e k) :
    Problem18IMPMatrixMemory20261001.matrix F σ b m c = fun _ _ => 1 := by
  funext i j
  unfold Problem18IMPMatrixMemory20261001.matrix
  rw [← decode_unit F]
  congr 1
  funext t
  unfold slice Problem18IMPMatrixMemory20261001.address
  have h1 := Problem18IMPMatrixMemory20261001.index_lt i j
  have hk : F.e*(i.val*c+j.val) + t.val < F.e*(m*c) := by
    have h2 : i.val*c+j.val+1 ≤ m*c := h1
    have h3 := Nat.mul_le_mul_left F.e h2
    have := t.isLt
    nlinarith
  rw [Nat.add_assoc, h _ hk]
  unfold unitDigit
  have he := F.degree_pos
  have : (F.e*(i.val*c+j.val) + t.val) % F.e = t.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt t.isLt]
  rw [this]

end Mathproof.Problem18PairBoundaryModeC2Fill20261004
end

-- Module 1660/1686: Mathproof.Meta.Problem18PairBoundaryMatrixPower20261004
section
/-!
# Pair boundary: a dimension-uniform binary matrix power

This is `Problem18P351ClaudeMatrixPower20261003` with every layout literal
replaced by a runtime register: the dimension `n`, `n*n`, `n+1` and the six
slot numbers are read from registers. The program text is therefore one fixed
`Com`, independent of the dimension, the layout and the field.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Mathproof.Problem18PairBoundaryMatrixPower20261004
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18ClaudeIMPSlots20261001
open Problem18IMPFieldPresentation20261001
open Problem18P34AssemblyMatrixGramSetup20261003
open Mathproof.Problem18P351ClaudeMatrixPower20261003
  (step_invariant size_half decode_unit decode_zeros getD_set_self getD_set_ne getElem_some
   diag_iff Apart apart_scale fit_scale entry_bound getD_frame invariant_step evalB_var_eq)

/-! ## Program -/

def exponentReg : String := "P18.pairBoundary.pow.exponent"
def halfReg : String := "P18.pairBoundary.pow.half"
def indexReg : String := "P18.pairBoundary.pow.index"
def nReg : String := "P18.pairBoundary.pow.n"
def nnReg : String := "P18.pairBoundary.pow.nn"
def n1Reg : String := "P18.pairBoundary.pow.n1"
def inR : String := "P18.pairBoundary.pow.input"
def accR : String := "P18.pairBoundary.pow.acc"
def baseR : String := "P18.pairBoundary.pow.base"
def copyR : String := "P18.pairBoundary.pow.copy"
def outR : String := "P18.pairBoundary.pow.out"
def workR : String := "P18.pairBoundary.pow.work"

/-- Slot numbers (relative to the workspace register `ws`) used by the program. -/
structure Layout where
  n : Nat
  input : Nat
  acc : Nat
  base : Nat
  copy : Nat
  out : Nat
  work : Nat

def layoutRegs : List String := [nReg,nnReg,n1Reg,inR,accR,baseR,copyR,outR,workR]

/-- The layout registers hold the layout. -/
structure Regs (L : Layout) (σ : Env) : Prop where
  n : σ.vars nReg=L.n
  nn : σ.vars nnReg=L.n*L.n
  n1 : σ.vars n1Reg=L.n+1
  input : σ.vars inR=L.input
  acc : σ.vars accR=L.acc
  base : σ.vars baseR=L.base
  copy : σ.vars copyR=L.copy
  out : σ.vars outR=L.out
  work : σ.vars workR=L.work

theorem Regs.transfer {L : Layout} {σ τ : Env} (h : Regs L σ)
    (hx : ∀x∈layoutRegs,τ.vars x=σ.vars x) : Regs L τ :=
  ⟨by rw [hx _ (by simp [layoutRegs])];exact h.n,by rw [hx _ (by simp [layoutRegs])];exact h.nn,
   by rw [hx _ (by simp [layoutRegs])];exact h.n1,by rw [hx _ (by simp [layoutRegs])];exact h.input,
   by rw [hx _ (by simp [layoutRegs])];exact h.acc,by rw [hx _ (by simp [layoutRegs])];exact h.base,
   by rw [hx _ (by simp [layoutRegs])];exact h.copy,by rw [hx _ (by simp [layoutRegs])];exact h.out,
   by rw [hx _ (by simp [layoutRegs])];exact h.work⟩

def slotAddr (x : String) : Expr := .bin .add (.var ws) (.bin .mul (.var x) (.var canonical.e))
def cellAddr (x : String) : Expr := .bin .add (slotAddr x) (.var indexReg)
def wordCount : Expr := .bin .mul (.var nnReg) (.var canonical.e)
def stride : Expr := .bin .mul (.var n1Reg) (.var canonical.e)

def copyBody (s d : String) : Com :=
  .seq (.store canonical.mem (cellAddr d) (.get canonical.mem (cellAddr s)))
    (.assign indexReg (.bin .add (.var indexReg) (.lit 1)))

/-- Copy the `n*n` field elements of slot block `s` onto slot block `d`. -/
def copyMatrix (s d : String) : Com :=
  .seq (.assign indexReg (.lit 0))
    (.while (.lt (.var indexReg) wordCount) (copyBody s d))

def diagonalTest : Cond :=
  .eq (.var indexReg) (.bin .mul (.bin .div (.var indexReg) stride) stride)

def identityBody (a : String) : Com :=
  .seq (.ite diagonalTest (.store canonical.mem (cellAddr a) (.lit 1))
      (.store canonical.mem (cellAddr a) (.lit 0)))
    (.assign indexReg (.bin .add (.var indexReg) (.lit 1)))

def identityMatrix (a : String) : Com :=
  .seq (.assign indexReg (.lit 0))
    (.while (.lt (.var indexReg) wordCount) (identityBody a))

/-- Native product `slot o := slot l * slot r`, workspace at slot `w`. -/
def productCall (l r o w : String) : Com :=
  .seq (.assign adj (slotAddr l)) <| .seq (.assign src (slotAddr r)) <|
  .seq (.assign dst (slotAddr o)) <| .seq (.assign work (slotAddr w)) <|
  .seq (.assign height (.var nReg)) <| .seq (.assign width (.var nReg))
    Problem18P34AssemblyMatrixMultiply20261003.program

def multiplyStep : Com :=
  .seq (productCall accR baseR outR workR) (copyMatrix outR accR)

def squareStep : Com :=
  .seq (copyMatrix baseR copyR) <|
  .seq (productCall baseR copyR outR workR)
    (copyMatrix outR baseR)

def body : Com :=
  .seq (.assign halfReg (.bin .div (.var exponentReg) (.lit 2))) <|
  .seq (.ite (.eq (.var exponentReg) (.bin .mul (.var halfReg) (.lit 2))) .skip multiplyStep) <|
  .seq (.assign exponentReg (.var halfReg))
    (.ite (.lt (.lit 0) (.var exponentReg)) squareStep .skip)

def loop : Com := .while (.lt (.lit 0) (.var exponentReg)) body

/-- The fixed uniform program: `acc := input ^ exponent`. -/
def program : Com :=
  .seq (copyMatrix inR baseR) (.seq (identityMatrix accR) loop)

/-! ## Write sets of the native product -/

def savedScalars : List String :=
  [exponentReg,halfReg,indexReg,ws,canonical.modBase,nReg,nnReg,n1Reg,inR,accR,baseR,copyR,
   outR,workR]

theorem product_saved : ∀x∈savedScalars,
    x∉scalarWrites Problem18P34AssemblyMatrixMultiply20261003.program := by decide

theorem product_arrays : ∀a∈arrayWrites Problem18P34AssemblyMatrixMultiply20261003.program,
    a=canonical.mem ∨ a=canonical.scratch := by decide

theorem ws_ne_index : ws≠indexReg := by decide
theorem e_ne_index : canonical.e≠indexReg := by decide
theorem layout_saved : ∀x∈layoutRegs,x∈savedScalars := by decide
theorem layout_ne_index : ∀x∈layoutRegs,x≠indexReg := by decide

/-! ## Addresses -/

theorem slotAddr_evalB {B s W E : Nat} {x : String} {ρ : Env} (hx : ρ.vars x=s)
    (hw : ρ.vars ws=W) (he : ρ.vars canonical.e=E) (hE : 0<E) (hEB : E<B) (hb : W+s*E<B) :
    (slotAddr x).evalB B ρ=some (W+s*E) := by
  have hs : s ≤ s*E := Nat.le_mul_of_pos_right s hE
  have h1 : (Expr.var ws).evalB B ρ=some W := by rw [← hw]; exact evalB_var (by omega)
  have h2 : (Expr.var canonical.e).evalB B ρ=some E := by rw [← he]; exact evalB_var (by omega)
  have h0 : (Expr.var x).evalB B ρ=some s := by rw [← hx]; exact evalB_var (by omega)
  have h3 := evalB_bin (op:=.mul) h0 h2 (by show s*E<B; omega)
  exact evalB_bin (op:=.add) h1 h3 (by show W+s*E<B; omega)

theorem cellAddr_evalB {B s W E : Nat} {x : String} {ρ : Env} (hx : ρ.vars x=s)
    (hw : ρ.vars ws=W) (he : ρ.vars canonical.e=E) (hE : 0<E) (hEB : E<B)
    (hb : W+s*E+ρ.vars indexReg<B) :
    (cellAddr x).evalB B ρ=some (W+s*E+ρ.vars indexReg) := by
  exact evalB_bin (op:=.add) (slotAddr_evalB hx hw he hE hEB (by omega)) (evalB_var (by omega))
    (by show W+s*E+ρ.vars indexReg<B; omega)

theorem wordCount_evalB {B n E : Nat} {ρ : Env} (hn : ρ.vars nnReg=n*n)
    (he : ρ.vars canonical.e=E) (hE : 0<E)
    (hEB : E<B) (hN : n*n*E<B) : wordCount.evalB B ρ=some (n*n*E) := by
  have hn' : n*n ≤ n*n*E := Nat.le_mul_of_pos_right _ hE
  have h2 : (Expr.var canonical.e).evalB B ρ=some E := by rw [← he]; exact evalB_var (by omega)
  have h1 : (Expr.var nnReg).evalB B ρ=some (n*n) := by rw [← hn]; exact evalB_var (by omega)
  exact evalB_bin (op:=.mul) h1 h2 (by show n*n*E<B; omega)

/-! ## A generic cell-filling loop -/

theorem fill_loop {B : Nat} (n : Nat) (body : Com) (σ : Env) {W E dv P : Nat} (f : Nat → Nat)
    (hw : σ.vars ws=W) (he : σ.vars canonical.e=E) (hnn : σ.vars nnReg=n*n)
    (hE : 0<E) (hEB : E<B)
    (hdst : dv+n*n*E ≤ (σ.arrs canonical.mem).length)
    (hlen : (σ.arrs canonical.mem).length<B)
    (hbody : ∀ρ : Env, ρ.vars indexReg<n*n*E → (∀x,x≠indexReg → ρ.vars x=σ.vars x) →
      (ρ.arrs canonical.mem).length=(σ.arrs canonical.mem).length →
      (∀k,k<dv ∨ dv+ρ.vars indexReg ≤ k →
        (ρ.arrs canonical.mem).getD k 0=(σ.arrs canonical.mem).getD k 0) →
      Run B body ρ ((ρ.setArr canonical.mem (dv+ρ.vars indexReg) (f (ρ.vars indexReg))).setVar
        indexReg (ρ.vars indexReg+1)) P) :
    ∃τ, Run B (.seq (.assign indexReg (.lit 0))
        (.while (.lt (.var indexReg) wordCount) body)) σ τ ((6+P)*(n*n*E)+8) ∧
      (∀k<n*n*E,(τ.arrs canonical.mem).getD (dv+k) 0=f k) ∧
      (∀k,k<dv ∨ dv+n*n*E ≤ k →
        (τ.arrs canonical.mem).getD k 0=(σ.arrs canonical.mem).getD k 0) ∧
      (∀a,a≠canonical.mem → τ.arrs a=σ.arrs a) ∧
      (τ.arrs canonical.mem).length=(σ.arrs canonical.mem).length ∧
      (∀x,x≠indexReg → τ.vars x=σ.vars x) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hNB : n*n*E<B := by omega
  let I : Env → Prop := fun ρ => ρ.vars indexReg ≤ n*n*E ∧
    (∀x,x≠indexReg → ρ.vars x=σ.vars x) ∧
    (∀a,a≠canonical.mem → ρ.arrs a=σ.arrs a) ∧
    (ρ.arrs canonical.mem).length=(σ.arrs canonical.mem).length ∧
    (∀k<ρ.vars indexReg,(ρ.arrs canonical.mem).getD (dv+k) 0=f k) ∧
    (∀k,k<dv ∨ dv+ρ.vars indexReg ≤ k →
      (ρ.arrs canonical.mem).getD k 0=(σ.arrs canonical.mem).getD k 0) ∧
    ρ.inp=σ.inp ∧ ρ.out=σ.out
  let V : Env → Nat := fun ρ => n*n*E-ρ.vars indexReg
  have hwc : ∀ρ, I ρ → wordCount.evalB B ρ=some (n*n*E) := by
    intro ρ h
    exact wordCount_evalB (by rw [h.2.1 _ (by decide), hnn]) (by rw [h.2.1 _ e_ne_index, he])
      hE hEB hNB
  have hdef : ∀ρ, I ρ → ∃v, (Cond.lt (.var indexReg) wordCount).evalB B ρ=some v := by
    intro ρ h
    exact ⟨_, evalB_condLt (evalB_var (by have := h.1; omega)) (hwc ρ h)⟩
  have hstep : ∀ρ, I ρ → (Cond.lt (.var indexReg) wordCount).evalB B ρ=some true →
      ∃τ, Run B body ρ τ P ∧ I τ ∧ V τ<V ρ := by
    intro ρ h ht
    obtain ⟨hi,hv,ha,hl,hpre,hout,hin,hou⟩ := h
    have htest := evalB_condLt (evalB_var (by omega : ρ.vars indexReg<B))
      (hwc ρ ⟨hi,hv,ha,hl,hpre,hout,hin,hou⟩)
    rw [ht] at htest
    have hlt : ρ.vars indexReg<n*n*E := by simpa using htest.symm
    refine ⟨_, hbody ρ hlt hv hl hout, ?_, ?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
      · simp only [vars_setVar, if_pos rfl, eq_self_iff_true, if_true, ite_true]; omega
      · intro x hx
        simp only [vars_setVar, if_neg hx, vars_setArr]
        exact hv x hx
      · intro a hne
        simp only [arrs_setVar, arrs_setArr, if_neg hne]
        exact ha a hne
      · simp only [arrs_setVar, length_arrs_setArr]; exact hl
      · intro k hk
        simp only [vars_setVar, if_pos rfl, eq_self_iff_true, if_true, ite_true] at hk
        simp only [arrs_setVar, arrs_setArr, if_pos rfl, eq_self_iff_true, if_true, ite_true]
        by_cases hkk : k=ρ.vars indexReg
        · subst hkk
          exact getD_set_self (by omega)
        · rw [getD_set_ne (by omega)]
          exact hpre k (by omega)
      · intro k hk
        simp only [vars_setVar, if_pos rfl, eq_self_iff_true, if_true, ite_true] at hk
        simp only [arrs_setVar, arrs_setArr, if_pos rfl, eq_self_iff_true, if_true, ite_true]
        rw [getD_set_ne (by omega)]
        exact hout k (by omega)
      · simpa using hin
      · simpa using hou
    · simp only [V, vars_setVar, if_pos rfl, eq_self_iff_true, if_true, ite_true]; omega
  have hI : I (σ.setVar indexReg 0) := by
    refine ⟨by simp, ?_, fun _ _ => rfl, rfl, by simp, ?_, rfl, rfl⟩
    · intro x hx; simp [hx]
    · intro k _; rfl
  obtain ⟨τ,hr,hτ,hfalse⟩ := Run.while_count I V P hdef hstep hI
  obtain ⟨hi,hv,ha,hl,hpre,hout,hin,hou⟩ := hτ
  have ht := evalB_condLt (evalB_var (by omega : τ.vars indexReg<B))
    (hwc τ ⟨hi,hv,ha,hl,hpre,hout,hin,hou⟩)
  rw [hfalse] at ht
  have hdone : τ.vars indexReg=n*n*E := by
    have hh : ¬τ.vars indexReg<n*n*E := by simpa using ht.symm
    omega
  have hrun := (Run.assign (σ:=σ) (x:=indexReg) (evalB_lit (show 0<B by omega))).seq hr
  refine ⟨τ, hrun.mono ?_, ?_, ?_, ha, hl, ?_, hin, hou⟩
  · simp only [V, vars_setVar, if_pos rfl, eq_self_iff_true, if_true, ite_true, Nat.sub_zero,
      Cond.size, Expr.size, wordCount]
    nlinarith
  · intro k hk; exact hpre k (by omega)
  · intro k hk; exact hout k (by omega)
  · intro x hx
    exact hv x hx

/-! ## Resources after a memory-only update -/

variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

theorem resources_of_mem {B S : Nat} {σ τ : Env}
    (hv : ValidMemory F B σ) (hs : Slots F canonical ws S B σ)
    (he : τ.vars canonical.e=σ.vars canonical.e) (hp : τ.vars canonical.p=σ.vars canonical.p)
    (hm : τ.vars canonical.modBase=σ.vars canonical.modBase)
    (hx : τ.vars canonical.exp=σ.vars canonical.exp) (hw : τ.vars ws=σ.vars ws)
    (hscr : τ.arrs canonical.scratch=σ.arrs canonical.scratch)
    (hlen : (τ.arrs canonical.mem).length=(σ.arrs canonical.mem).length)
    (hmod : ∀i<F.e,(τ.arrs canonical.mem).getD (σ.vars canonical.modBase+i) 0=
      (σ.arrs canonical.mem).getD (σ.vars canonical.modBase+i) 0)
    (hcoef : ∀j<(τ.arrs canonical.mem).length,(τ.arrs canonical.mem).getD j 0<F.p) :
    ValidMemory F B τ ∧ Slots F canonical ws S B τ :=
  Mathproof.Problem18P351ClaudeMatrixPower20261003.resources_of_mem F hv hs he hp hm hx hw hscr
    hlen hmod hcoef

theorem p_lt {B : Nat} {σ : Env} (hv : ValidMemory F B σ) : F.p<B := by
  have h := hv.arithmetic_word
  nlinarith

theorem matrix_of_cells {n base base' : Nat} {σ τ : Env}
    (h : ∀k<n*n*F.e,(τ.arrs canonical.mem).getD (base+k) 0=
      (σ.arrs canonical.mem).getD (base'+k) 0) :
    Problem18IMPMatrixMemory20261001.matrix F τ base n n=
      Problem18IMPMatrixMemory20261001.matrix F σ base' n n :=
  Mathproof.Problem18P351ClaudeMatrixPower20261003.matrix_of_cells F h

theorem copy_run {B S : Nat} (n s d : Nat) (sR dR : String) (σ : Env)
    (hsR : σ.vars sR=s) (hdR : σ.vars dR=d) (hnn : σ.vars nnReg=n*n)
    (hsi : sR≠indexReg) (hdi : dR≠indexReg)
    (hv : ValidMemory F B σ) (hs : Slots F canonical ws S B σ)
    (hmb : σ.vars canonical.modBase+F.e ≤ σ.vars ws)
    (hsS : s+n*n ≤ S) (hdS : d+n*n ≤ S) (hsep : Apart s d (n*n) (n*n)) :
    ∃τ, Run B (copyMatrix sR dR) σ τ (26*(n*n*F.e)+8) ∧
      ValidMemory F B τ ∧ Slots F canonical ws S B τ ∧
      Problem18IMPMatrixMemory20261001.matrix F τ (σ.vars ws+d*F.e) n n=
        Problem18IMPMatrixMemory20261001.matrix F σ (σ.vars ws+s*F.e) n n ∧
      (∀k,k<σ.vars ws+d*F.e ∨ σ.vars ws+d*F.e+n*n*F.e ≤ k →
        (τ.arrs canonical.mem).getD k 0=(σ.arrs canonical.mem).getD k 0) ∧
      (∀a,a≠canonical.mem → τ.arrs a=σ.arrs a) ∧
      (∀x,x≠indexReg → τ.vars x=σ.vars x) ∧
      (τ.arrs canonical.mem).length=(σ.arrs canonical.mem).length ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hE := F.degree_pos
  have hEB : F.e<B := hv.degree_word
  have hlen := hv.memory_word
  have hfit := hs.fit
  have hpB := p_lt F hv
  have hsE := fit_scale F.e hsS
  have hdE := fit_scale F.e hdS
  have hsep' := apart_scale F.e (σ.vars ws) hsep
  obtain ⟨τ,hr,hcopy,hout,ha,hl,hvars,hin,hou⟩ := fill_loop n (copyBody sR dR) σ
    (W:=σ.vars ws) (E:=F.e) (dv:=σ.vars ws+d*F.e) (P:=20)
    (fun k => (σ.arrs canonical.mem).getD (σ.vars ws+s*F.e+k) 0)
    rfl hv.degree hnn hE hEB (by omega) hlen (by
      intro ρ hi hx hl' hfr
      have hw : ρ.vars ws=σ.vars ws := hx _ ws_ne_index
      have he : ρ.vars canonical.e=F.e := by rw [hx _ e_ne_index];exact hv.degree
      have hsrc : (ρ.arrs canonical.mem).getD (σ.vars ws+s*F.e+ρ.vars indexReg) 0=
          (σ.arrs canonical.mem).getD (σ.vars ws+s*F.e+ρ.vars indexReg) 0 :=
        hfr _ (by omega)
      have hvB : (σ.arrs canonical.mem).getD (σ.vars ws+s*F.e+ρ.vars indexReg) 0<B :=
        lt_trans (hv.coefficients _ (by omega)) hpB
      have hget : (ρ.arrs canonical.mem)[σ.vars ws+s*F.e+ρ.vars indexReg]?=
          some ((σ.arrs canonical.mem).getD (σ.vars ws+s*F.e+ρ.vars indexReg) 0) := by
        rw [getElem_some (by omega), hsrc]
      have h1 := Run.store (a:=canonical.mem)
        (cellAddr_evalB (s:=d) (x:=dR) (by rw [hx _ hdi,hdR]) hw he hE hEB (by omega))
        (evalB_get (cellAddr_evalB (s:=s) (x:=sR) (by rw [hx _ hsi,hsR]) hw he hE hEB (by omega))
          hget hvB) (by omega)
      have he1 : (Expr.bin .add (.var indexReg) (.lit 1)).evalB B
          (ρ.setArr canonical.mem (σ.vars ws+d*F.e+ρ.vars indexReg)
            ((σ.arrs canonical.mem).getD (σ.vars ws+s*F.e+ρ.vars indexReg) 0))=
          some (ρ.vars indexReg+1) :=
        evalB_bin (evalB_var (show ρ.vars indexReg<B by omega)) (evalB_lit (show 1<B by omega))
          (show ρ.vars indexReg+1<B by omega)
      exact (h1.seq (Run.assign he1)).mono (by simp only [cellAddr, slotAddr, Expr.size]; omega))
  have hkeep : ∀x,x≠indexReg → τ.vars x=σ.vars x := hvars
  have hres := resources_of_mem F hv hs (hkeep _ (by decide)) (hkeep _ (by decide))
    (hkeep _ (by decide)) (hkeep _ (by decide)) (hkeep _ ws_ne_index)
    (ha _ (by decide)) hl (by intro i hi; exact hout _ (by omega)) (by
      intro j hj
      by_cases hd : σ.vars ws+d*F.e ≤ j ∧ j<σ.vars ws+d*F.e+n*n*F.e
      · obtain ⟨k,rfl⟩ : ∃k,j=σ.vars ws+d*F.e+k := ⟨j-(σ.vars ws+d*F.e),by omega⟩
        rw [hcopy k (by omega)]
        exact hv.coefficients _ (by omega)
      · rw [hout j (by omega)]
        exact hv.coefficients _ (by omega))
  exact ⟨τ,hr.mono (by omega),hres.1,hres.2,matrix_of_cells F hcopy,hout,ha,hkeep,hl,hin,hou⟩

theorem identity_run {B S : Nat} (n a : Nat) (aR : String) (σ : Env)
    (haR : σ.vars aR=a) (hnn : σ.vars nnReg=n*n) (hn1 : σ.vars n1Reg=n+1) (hai : aR≠indexReg)
    (hv : ValidMemory F B σ) (hs : Slots F canonical ws S B σ)
    (hmb : σ.vars canonical.modBase+F.e ≤ σ.vars ws)
    (haS : a+n*n ≤ S) (hstride : (n+1)*F.e<B) :
    ∃τ, Run B (identityMatrix aR) σ τ (31*(n*n*F.e)+8) ∧
      ValidMemory F B τ ∧ Slots F canonical ws S B τ ∧
      Problem18IMPMatrixMemory20261001.matrix F τ (σ.vars ws+a*F.e) n n=1 ∧
      (∀k,k<σ.vars ws+a*F.e ∨ σ.vars ws+a*F.e+n*n*F.e ≤ k →
        (τ.arrs canonical.mem).getD k 0=(σ.arrs canonical.mem).getD k 0) ∧
      (∀a',a'≠canonical.mem → τ.arrs a'=σ.arrs a') ∧
      (∀x,x≠indexReg → τ.vars x=σ.vars x) ∧
      (τ.arrs canonical.mem).length=(σ.arrs canonical.mem).length ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hE := F.degree_pos
  have hEB : F.e<B := hv.degree_word
  have hlen := hv.memory_word
  have hfit := hs.fit
  have hpB := p_lt F hv
  have hp2 := F.prime.two_le
  have haE := fit_scale F.e haS
  obtain ⟨τ,hr,hfill,hout,ha,hl,hvars,hin,hou⟩ := fill_loop n (identityBody aR) σ
    (W:=σ.vars ws) (E:=F.e) (dv:=σ.vars ws+a*F.e) (P:=25)
    (fun k => if k%((n+1)*F.e)=0 then 1 else 0)
    rfl hv.degree hnn hE hEB (by omega) hlen (by
      intro ρ hi hx hl' hfr
      have hw : ρ.vars ws=σ.vars ws := hx _ ws_ne_index
      have he : ρ.vars canonical.e=F.e := by rw [hx _ e_ne_index];exact hv.degree
      have hn1' : ρ.vars n1Reg=n+1 := by rw [hx _ (by decide)];exact hn1
      have hM : stride.evalB B ρ=some ((n+1)*F.e) := by
        have h2 : (Expr.var canonical.e).evalB B ρ=some F.e := by
          rw [← he]; exact evalB_var (by omega)
        have h1 : (Expr.var n1Reg).evalB B ρ=some (n+1) := by
          rw [← hn1']; exact evalB_var (by rw [hn1'];have := Nat.le_mul_of_pos_right (n+1) hE; omega)
        exact evalB_bin (op:=.mul) h1 h2 (show (n+1)*F.e<B by omega)
      have hdivle : ρ.vars indexReg/((n+1)*F.e) ≤ ρ.vars indexReg := Nat.div_le_self _ _
      have hmulle : ρ.vars indexReg/((n+1)*F.e)*((n+1)*F.e) ≤ ρ.vars indexReg :=
        Nat.div_mul_le_self _ _
      have hq : (Expr.bin .mul (.bin .div (.var indexReg) stride) stride).evalB B ρ=
          some (ρ.vars indexReg/((n+1)*F.e)*((n+1)*F.e)) :=
        evalB_bin (op:=.mul) (evalB_bin (op:=.div) (evalB_var (show ρ.vars indexReg<B by omega)) hM
          (show ρ.vars indexReg/((n+1)*F.e)<B by omega)) hM (show ρ.vars indexReg/((n+1)*F.e)*((n+1)*F.e)<B by omega)
      have htest := evalB_condEq (evalB_var (show ρ.vars indexReg<B by omega)) hq
      have hD := cellAddr_evalB (s:=a) (x:=aR) (by rw [hx _ hai,haR]) hw he hE hEB
        (show σ.vars ws+a*F.e+ρ.vars indexReg<B by omega)
      have hmd := Nat.mod_add_div (ρ.vars indexReg) ((n+1)*F.e)
      have hcomm : ρ.vars indexReg/((n+1)*F.e)*((n+1)*F.e)=
          (n+1)*F.e*(ρ.vars indexReg/((n+1)*F.e)) := Nat.mul_comm _ _
      by_cases hz : ρ.vars indexReg%((n+1)*F.e)=0
      · have hb : (ρ.vars indexReg==ρ.vars indexReg/((n+1)*F.e)*((n+1)*F.e))=true := by
          simp only [beq_iff_eq]; omega
        rw [hb] at htest
        have h1 := Run.ite_true (c:=.store canonical.mem (cellAddr aR) (.lit 1))
          (d:=.store canonical.mem (cellAddr aR) (.lit 0)) htest
          (Run.store (a:=canonical.mem) hD (evalB_lit (show 1<B by omega)) (by omega))
        have he1 : (Expr.bin .add (.var indexReg) (.lit 1)).evalB B
            (ρ.setArr canonical.mem (σ.vars ws+a*F.e+ρ.vars indexReg) 1)=
            some (ρ.vars indexReg+1) :=
          evalB_bin (evalB_var (show ρ.vars indexReg<B by omega)) (evalB_lit (show 1<B by omega))
            (show ρ.vars indexReg+1<B by omega)
        simp only [hz, eq_self_iff_true, if_true, ite_true]
        exact (h1.seq (Run.assign he1)).mono
          (by simp only [diagonalTest, stride, cellAddr, slotAddr, Expr.size, Cond.size]; omega)
      · have hb : (ρ.vars indexReg==ρ.vars indexReg/((n+1)*F.e)*((n+1)*F.e))=false := by
          simp only [beq_eq_false_iff_ne]; omega
        rw [hb] at htest
        have h1 := Run.ite_false (c:=.store canonical.mem (cellAddr aR) (.lit 1))
          (d:=.store canonical.mem (cellAddr aR) (.lit 0)) htest
          (Run.store (a:=canonical.mem) hD (evalB_lit (show 0<B by omega)) (by omega))
        have he1 : (Expr.bin .add (.var indexReg) (.lit 1)).evalB B
            (ρ.setArr canonical.mem (σ.vars ws+a*F.e+ρ.vars indexReg) 0)=
            some (ρ.vars indexReg+1) :=
          evalB_bin (evalB_var (show ρ.vars indexReg<B by omega)) (evalB_lit (show 1<B by omega))
            (show ρ.vars indexReg+1<B by omega)
        simp only [hz, if_false, ite_false]
        exact (h1.seq (Run.assign he1)).mono
          (by simp only [diagonalTest, stride, cellAddr, slotAddr, Expr.size, Cond.size]; omega))
  have hkeep : ∀x,x≠indexReg → τ.vars x=σ.vars x := hvars
  have hres := resources_of_mem F hv hs (hkeep _ (by decide)) (hkeep _ (by decide))
    (hkeep _ (by decide)) (hkeep _ (by decide)) (hkeep _ ws_ne_index)
    (ha _ (by decide)) hl (by intro i hi; exact hout _ (by omega)) (by
      intro j hj
      by_cases hd : σ.vars ws+a*F.e ≤ j ∧ j<σ.vars ws+a*F.e+n*n*F.e
      · obtain ⟨k,rfl⟩ : ∃k,j=σ.vars ws+a*F.e+k := ⟨j-(σ.vars ws+a*F.e),by omega⟩
        rw [hfill k (by omega)]
        split <;> omega
      · rw [hout j (by omega)]
        exact hv.coefficients _ (by omega))
  refine ⟨τ,hr.mono (by nlinarith),hres.1,hres.2,?_,hout,ha,hkeep,hl,hin,hou⟩
  funext i j
  unfold Problem18IMPMatrixMemory20261001.matrix
  have hcell : ∀t : Fin F.e, slice F τ canonical
      (Problem18IMPMatrixMemory20261001.address F (σ.vars ws+a*F.e) n i.val j.val) t=
      if (F.e*(i.val*n+j.val)+t.val)%((n+1)*F.e)=0 then 1 else 0 := by
    intro t
    have := hfill _ (entry_bound i j t)
    simp only [slice, Problem18IMPMatrixMemory20261001.address, Nat.add_assoc] at this ⊢
    exact this
  by_cases hij : i=j
  · subst hij
    rw [Matrix.one_apply_eq]
    have hs' : slice F τ canonical
        (Problem18IMPMatrixMemory20261001.address F (σ.vars ws+a*F.e) n i.val i.val)=
        fun t => if t.val=0 then 1 else 0 := by
      funext t
      rw [hcell t]
      have hd := diag_iff (n:=n) (E:=F.e) (i:=i.val) (j:=i.val) (t:=t.val) hE i.isLt i.isLt t.isLt
      by_cases ht : t.val=0
      · rw [if_pos (hd.2 ⟨rfl, ht⟩), if_pos ht]
      · rw [if_neg (fun h => ht (hd.1 h).2), if_neg ht]
    rw [hs']
    exact decode_unit F
  · rw [Matrix.one_apply_ne hij]
    have hs' : slice F τ canonical
        (Problem18IMPMatrixMemory20261001.address F (σ.vars ws+a*F.e) n i.val j.val)=
        fun _ => 0 := by
      funext t
      rw [hcell t]
      have hd := diag_iff (n:=n) (E:=F.e) (i:=i.val) (j:=j.val) (t:=t.val) hE i.isLt j.isLt t.isLt
      rw [if_neg (fun h => hij (Fin.ext (hd.1 h).1))]
    rw [hs']
    exact decode_zeros F

/-! ## The native product call -/

def setupNames : List String := [adj,src,dst,work,height,width]

theorem saved_not_setup : ∀x∈savedScalars, x∉setupNames := by decide

def setupState (n A R O Wk : Nat) (σ : Env) : Env :=
  (((((σ.setVar adj A).setVar src R).setVar dst O).setVar work Wk).setVar height n).setVar width n

theorem setupState_other {σ : Env} {n A R O Wk : Nat} {x : String} (hx : x∉setupNames) :
    (setupState n A R O Wk σ).vars x=σ.vars x := by
  simp only [setupNames, List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hx
  simp only [setupState, vars_setVar, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5,
    if_neg h6]

theorem res_setVar {B S : Nat} {σ : Env} (hv : ValidMemory F B σ)
    (hs : Slots F canonical ws S B σ) (x : String) (v : Nat)
    (hx : x∉[canonical.e,canonical.p,canonical.modBase,canonical.exp,ws]) :
    ValidMemory F B (σ.setVar x v) ∧ Slots F canonical ws S B (σ.setVar x v) :=
  Mathproof.Problem18P351ClaudeMatrixPower20261003.res_setVar F hv hs x v hx

def productCost (E n : Nat) : Nat := 43+Problem18IMPMatrixProductLoop20261001.cost E n n n

theorem layout_not_setup : ∀x∈layoutRegs,x∉setupNames := by decide

theorem product_call_run {B S : Nat} (n l r o w : Nat) (lR rR oR wR : String) (σ : Env)
    (hlR : σ.vars lR=l) (hrR : σ.vars rR=r) (hoR : σ.vars oR=o) (hwR : σ.vars wR=w)
    (hnR : σ.vars nReg=n)
    (hlL : lR∈layoutRegs) (hrL : rR∈layoutRegs) (hoL : oR∈layoutRegs) (hwL : wR∈layoutRegs)
    (hv : ValidMemory F B σ) (hs : Slots F canonical ws S B σ)
    (hmb : σ.vars canonical.modBase+F.e ≤ σ.vars ws)
    (hn : 0<n) (hlr : l+n*n ≤ r) (hro : r+n*n ≤ o) (how : o+n*n ≤ w) (hwS : w+3 ≤ S) :
    ∃τ, Run B (productCall lR rR oR wR) σ τ (productCost F.e n) ∧
      ValidMemory F B τ ∧ Slots F canonical ws S B τ ∧
      Problem18IMPMatrixMemory20261001.matrix F τ (σ.vars ws+o*F.e) n n=
        Problem18IMPMatrixMemory20261001.matrix F σ (σ.vars ws+l*F.e) n n *
          Problem18IMPMatrixMemory20261001.matrix F σ (σ.vars ws+r*F.e) n n ∧
      (∀k,(k<σ.vars ws+o*F.e ∨ σ.vars ws+o*F.e+n*n*F.e ≤ k) →
        (k<σ.vars ws+w*F.e ∨ σ.vars ws+w*F.e+3*F.e ≤ k) →
        (τ.arrs canonical.mem).getD k 0=(σ.arrs canonical.mem).getD k 0) ∧
      (∀x∈savedScalars,τ.vars x=σ.vars x) ∧
      (∀a,a≠canonical.mem → a≠canonical.scratch → τ.arrs a=σ.arrs a) ∧
      (∀a,(τ.arrs a).length=(σ.arrs a).length) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hE := F.degree_pos
  have hEB : F.e<B := hv.degree_word
  have hlen := hv.memory_word
  have hfit := hs.fit
  have hlE := fit_scale F.e hlr
  have hrE := fit_scale F.e hro
  have hoE := fit_scale F.e how
  have hwE := fit_scale F.e hwS
  have hnn : n ≤ n*n := Nat.le_mul_of_pos_right n hn
  have hnE : n*n ≤ n*n*F.e := Nat.le_mul_of_pos_right _ hE
  have hcomm : F.e*(n*n)=n*n*F.e := by ring
  have hlS := layout_not_setup lR hlL
  have hrS := layout_not_setup rR hrL
  have hoS := layout_not_setup oR hoL
  have hwS' := layout_not_setup wR hwL
  have hnS := layout_not_setup nReg (by simp [layoutRegs])
  simp only [setupNames,List.mem_cons,List.not_mem_nil,or_false,not_or] at hlS hrS hoS hwS' hnS
  let σ1 := σ.setVar adj (σ.vars ws+l*F.e)
  let σ2 := σ1.setVar src (σ.vars ws+r*F.e)
  let σ3 := σ2.setVar dst (σ.vars ws+o*F.e)
  let σ4 := σ3.setVar work (σ.vars ws+w*F.e)
  let σ5 := σ4.setVar height n
  let ζ := σ5.setVar width n
  have hζ : ζ=setupState n (σ.vars ws+l*F.e) (σ.vars ws+r*F.e) (σ.vars ws+o*F.e)
      (σ.vars ws+w*F.e) σ := rfl
  have w1 : σ1.vars ws=σ.vars ws := by simp only [σ1, vars_setVar, if_neg (by decide : ws≠adj)]
  have w2 : σ2.vars ws=σ.vars ws := by simp only [σ2, vars_setVar, if_neg (by decide : ws≠src)]; exact w1
  have w3 : σ3.vars ws=σ.vars ws := by simp only [σ3, vars_setVar, if_neg (by decide : ws≠dst)]; exact w2
  have e1 : σ1.vars canonical.e=F.e := by
    simp only [σ1, vars_setVar, if_neg (by decide : canonical.e≠adj)]; exact hv.degree
  have e2 : σ2.vars canonical.e=F.e := by
    simp only [σ2, vars_setVar, if_neg (by decide : canonical.e≠src)]; exact e1
  have e3 : σ3.vars canonical.e=F.e := by
    simp only [σ3, vars_setVar, if_neg (by decide : canonical.e≠dst)]; exact e2
  have x1 : σ1.vars rR=r := by simp only [σ1, vars_setVar, if_neg hrS.1]; exact hrR
  have x2 : σ2.vars oR=o := by simp only [σ2, σ1, vars_setVar, if_neg hoS.1, if_neg hoS.2.1]; exact hoR
  have x3 : σ3.vars wR=w := by
    simp only [σ3, σ2, σ1, vars_setVar, if_neg hwS'.1, if_neg hwS'.2.1, if_neg hwS'.2.2.1]; exact hwR
  have x4 : σ4.vars nReg=n := by
    simp only [σ4, σ3, σ2, σ1, vars_setVar, if_neg hnS.1, if_neg hnS.2.1, if_neg hnS.2.2.1,
      if_neg hnS.2.2.2.1]; exact hnR
  have x5 : σ5.vars nReg=n := by
    simp only [σ5, vars_setVar, if_neg hnS.2.2.2.2.1]; exact x4
  have h1 : Run B (.assign adj (slotAddr lR)) σ σ1 (1+(slotAddr lR).size) :=
    Run.assign (slotAddr_evalB hlR rfl hv.degree hE hEB (by omega))
  have h2 : Run B (.assign src (slotAddr rR)) σ1 σ2 (1+(slotAddr rR).size) :=
    Run.assign (slotAddr_evalB x1 w1 e1 hE hEB (by omega))
  have h3 : Run B (.assign dst (slotAddr oR)) σ2 σ3 (1+(slotAddr oR).size) :=
    Run.assign (slotAddr_evalB x2 w2 e2 hE hEB (by omega))
  have h4 : Run B (.assign work (slotAddr wR)) σ3 σ4 (1+(slotAddr wR).size) :=
    Run.assign (slotAddr_evalB x3 w3 e3 hE hEB (by omega))
  have h5 : Run B (.assign height (.var nReg)) σ4 σ5 (1+(Expr.var nReg).size) :=
    Run.assign (by rw [evalB_var (by rw [x4];omega),x4])
  have h6 : Run B (.assign width (.var nReg)) σ5 ζ (1+(Expr.var nReg).size) :=
    Run.assign (by rw [evalB_var (by rw [x5];omega),x5])
  have r1 := res_setVar F hv hs adj (σ.vars ws+l*F.e) (by decide)
  have r2 := res_setVar F r1.1 r1.2 src (σ.vars ws+r*F.e) (by decide)
  have r3 := res_setVar F r2.1 r2.2 dst (σ.vars ws+o*F.e) (by decide)
  have r4 := res_setVar F r3.1 r3.2 work (σ.vars ws+w*F.e) (by decide)
  have r5 := res_setVar F r4.1 r4.2 height n (by decide)
  have r6 := res_setVar F r5.1 r5.2 width n (by decide)
  have vadj : ζ.vars adj=σ.vars ws+l*F.e := by simp [ζ, σ5, σ4, σ3, σ2, σ1, adj, src, dst, work, height, width]
  have vsrc : ζ.vars src=σ.vars ws+r*F.e := by simp [ζ, σ5, σ4, σ3, σ2, adj, src, dst, work, height, width]
  have vdst : ζ.vars dst=σ.vars ws+o*F.e := by simp [ζ, σ5, σ4, σ3, adj, src, dst, work, height, width]
  have vwork : ζ.vars work=σ.vars ws+w*F.e := by simp [ζ, σ5, σ4, adj, src, dst, work, height, width]
  have vheight : ζ.vars height=n := by simp [ζ, σ5, height, width]
  have vwidth : ζ.vars width=n := by simp [ζ]
  have vmod : ζ.vars canonical.modBase=σ.vars canonical.modBase := by
    rw [hζ]; exact setupState_other (by decide)
  have hin : Problem18P34AssemblyMatrixMultiply20261003.Input F B S n n ζ := {
    valid := r6.1
    slots := r6.2
    height_eq := vheight
    width_eq := vwidth
    height_pos := hn
    width_pos := hn
    height_word := by omega
    width_word := by omega
    square_word := by omega
    modulus_before := by rw [vmod, vadj]; omega
    adj_before := by rw [vadj, vsrc, hcomm]; omega
    source_before := by rw [vsrc, vdst, hcomm]; omega
    output_before := by rw [vdst, vwork, hcomm]; omega
    work_fit := by rw [vwork]; show σ.vars ws+w*F.e+3*F.e ≤ (σ.arrs canonical.mem).length; omega }
  obtain ⟨τ,hr,hv',hs',hprod,hframe,hlens,hi,ho⟩ :=
    Problem18P34AssemblyMatrixMultiply20261003.run F ζ hin
  refine ⟨τ,?_,hv',hs',?_,?_,?_,?_,hlens,hi,ho⟩
  · have hall := h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq hr)))))
    exact hall.mono (by simp only [productCost, slotAddr, Expr.size]; omega)
  · rw [vdst, vadj, vsrc] at hprod
    exact hprod
  · intro k hk1 hk2
    exact getD_frame (hlens canonical.mem)
      (fun hkl => hframe k hkl (by rw [vdst, hcomm]; exact hk1) (by rw [vwork]; exact hk2))
  · intro x hx
    rw [(run_frame hr).1 x (product_saved x hx), hζ]
    exact setupState_other (saved_not_setup x hx)
  · intro a ha hsc
    have hw := (run_frame hr).2.1 a (fun hm => by
      rcases product_arrays a hm with h|h
      · exact ha h
      · exact hsc h)
    exact hw

/-! ## Loop invariant -/

def Outside (L : Layout) (W E k : Nat) : Prop :=
  (k<W+L.acc*E ∨ W+L.acc*E+L.n*L.n*E ≤ k) ∧ (k<W+L.base*E ∨ W+L.base*E+L.n*L.n*E ≤ k) ∧
  (k<W+L.copy*E ∨ W+L.copy*E+L.n*L.n*E ≤ k) ∧ (k<W+L.out*E ∨ W+L.out*E+L.n*L.n*E ≤ k) ∧
  (k<W+L.work*E ∨ W+L.work*E+3*E ≤ k)

structure Layout.Ok (L : Layout) (S : Nat) : Prop where
  n_pos : 0<L.n
  acc_base : L.acc+L.n*L.n ≤ L.base
  base_copy : L.base+L.n*L.n ≤ L.copy
  copy_out : L.copy+L.n*L.n ≤ L.out
  out_work : L.out+L.n*L.n ≤ L.work
  work_fit : L.work+3 ≤ S
  input_fit : L.input+L.n*L.n ≤ S
  input_acc : Apart L.input L.acc (L.n*L.n) (L.n*L.n)
  input_base : Apart L.input L.base (L.n*L.n) (L.n*L.n)
  input_copy : Apart L.input L.copy (L.n*L.n) (L.n*L.n)
  input_out : Apart L.input L.out (L.n*L.n) (L.n*L.n)
  input_work : Apart L.input L.work (L.n*L.n) 3

structure Good (L : Layout) (S B : Nat) (σ0 ρ : Env) : Prop where
  valid : ValidMemory F B ρ
  slots : Slots F canonical ws S B ρ
  ws_eq : ρ.vars ws=σ0.vars ws
  mod_eq : ρ.vars canonical.modBase=σ0.vars canonical.modBase
  regs : ∀x∈layoutRegs,ρ.vars x=σ0.vars x
  frame : ∀k,Outside L (σ0.vars ws) F.e k →
    (ρ.arrs canonical.mem).getD k 0=(σ0.arrs canonical.mem).getD k 0
  arrays : ∀a,a≠canonical.mem → a≠canonical.scratch → ρ.arrs a=σ0.arrs a
  lengths : ∀a,(ρ.arrs a).length=(σ0.arrs a).length
  inp : ρ.inp=σ0.inp
  out : ρ.out=σ0.out

theorem Good.setVar {L : Layout} {S B : Nat} {σ0 ρ : Env} (h : Good F L S B σ0 ρ)
    (x : String) (v : Nat) (hx : x∉[canonical.e,canonical.p,canonical.modBase,canonical.exp,ws])
    (hxl : x∉layoutRegs) :
    Good F L S B σ0 (ρ.setVar x v) := by
  have hr := res_setVar F h.valid h.slots x v hx
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
  refine ⟨hr.1,hr.2,?_,?_,?_,h.frame,h.arrays,h.lengths,h.inp,h.out⟩
  · simp only [vars_setVar, if_neg (Ne.symm hx.2.2.2.2)]; exact h.ws_eq
  · simp only [vars_setVar, if_neg (Ne.symm hx.2.2.1)]; exact h.mod_eq
  · intro y hy
    have : y≠x := fun e => hxl (e ▸ hy)
    simp only [vars_setVar, if_neg this]; exact h.regs y hy

noncomputable abbrev mat (L : Layout) (W s : Nat) (ρ : Env) : Matrix (Fin L.n) (Fin L.n) K :=
  Problem18IMPMatrixMemory20261001.matrix F ρ (W+s*F.e) L.n L.n

theorem Good.after_copy {L : Layout} {S B : Nat} {σ0 ρ τ : Env} (h : Good F L S B σ0 ρ)
    (d : Nat) (hd : ∀k,Outside L (σ0.vars ws) F.e k →
      k<σ0.vars ws+d*F.e ∨ σ0.vars ws+d*F.e+L.n*L.n*F.e ≤ k)
    (hv : ValidMemory F B τ) (hs : Slots F canonical ws S B τ)
    (hout : ∀k,k<ρ.vars ws+d*F.e ∨ ρ.vars ws+d*F.e+L.n*L.n*F.e ≤ k →
      (τ.arrs canonical.mem).getD k 0=(ρ.arrs canonical.mem).getD k 0)
    (ha : ∀a,a≠canonical.mem → τ.arrs a=ρ.arrs a)
    (hx : ∀x,x≠indexReg → τ.vars x=ρ.vars x)
    (hl : (τ.arrs canonical.mem).length=(ρ.arrs canonical.mem).length)
    (hi : τ.inp=ρ.inp) (ho : τ.out=ρ.out) : Good F L S B σ0 τ := by
  refine ⟨hv,hs,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hx _ ws_ne_index]; exact h.ws_eq
  · rw [hx canonical.modBase (by decide)]; exact h.mod_eq
  · intro y hy; rw [hx y (layout_ne_index y hy)]; exact h.regs y hy
  · intro k hk
    rw [hout k (by rw [h.ws_eq]; exact hd k hk)]
    exact h.frame k hk
  · intro a ham has
    rw [ha a ham]; exact h.arrays a ham has
  · intro a
    by_cases ham : a=canonical.mem
    · subst ham; rw [hl]; exact h.lengths _
    · rw [ha a ham]; exact h.lengths a
  · rw [hi]; exact h.inp
  · rw [ho]; exact h.out

theorem Good.after_product {L : Layout} {S B : Nat} {σ0 ρ τ : Env} (h : Good F L S B σ0 ρ)
    (hv : ValidMemory F B τ) (hs : Slots F canonical ws S B τ)
    (hout : ∀k,(k<ρ.vars ws+L.out*F.e ∨ ρ.vars ws+L.out*F.e+L.n*L.n*F.e ≤ k) →
      (k<ρ.vars ws+L.work*F.e ∨ ρ.vars ws+L.work*F.e+3*F.e ≤ k) →
      (τ.arrs canonical.mem).getD k 0=(ρ.arrs canonical.mem).getD k 0)
    (hx : ∀x∈savedScalars,τ.vars x=ρ.vars x)
    (ha : ∀a,a≠canonical.mem → a≠canonical.scratch → τ.arrs a=ρ.arrs a)
    (hl : ∀a,(τ.arrs a).length=(ρ.arrs a).length)
    (hi : τ.inp=ρ.inp) (ho : τ.out=ρ.out) : Good F L S B σ0 τ := by
  refine ⟨hv,hs,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hx ws (by decide)]; exact h.ws_eq
  · rw [hx canonical.modBase (by decide)]; exact h.mod_eq
  · intro y hy
    rw [hx y (layout_saved y hy)]
    exact h.regs y hy
  · intro k hk
    rw [hout k (by rw [h.ws_eq]; exact hk.2.2.2.1) (by rw [h.ws_eq]; exact hk.2.2.2.2)]
    exact h.frame k hk
  · intro a ham has
    rw [ha a ham has]; exact h.arrays a ham has
  · intro a; rw [hl a]; exact h.lengths a
  · rw [hi]; exact h.inp
  · rw [ho]; exact h.out

theorem Layout.Ok.scaled {L : Layout} {S : Nat} (h : L.Ok S) (E : Nat) :
    L.acc*E+L.n*L.n*E ≤ L.base*E ∧ L.base*E+L.n*L.n*E ≤ L.copy*E ∧
    L.copy*E+L.n*L.n*E ≤ L.out*E ∧ L.out*E+L.n*L.n*E ≤ L.work*E ∧
    L.work*E+3*E ≤ S*E ∧ L.input*E+L.n*L.n*E ≤ S*E :=
  ⟨fit_scale E h.acc_base, fit_scale E h.base_copy, fit_scale E h.copy_out,
    fit_scale E h.out_work, fit_scale E h.work_fit, fit_scale E h.input_fit⟩

def copyCost (E n : Nat) : Nat := 26*(n*n*E)+8

theorem Good.regsL {L : Layout} {S B : Nat} {σ0 ρ : Env} (h : Good F L S B σ0 ρ)
    (hR : Regs L σ0) : Regs L ρ := hR.transfer h.regs

theorem multiply_step_run {B S : Nat} (L : Layout) (σ0 ρ : Env) (hok : L.Ok S)
    (hR : Regs L σ0)
    (hmb : σ0.vars canonical.modBase+F.e ≤ σ0.vars ws) (hg : Good F L S B σ0 ρ) :
    ∃τ, Run B multiplyStep ρ τ (productCost F.e L.n+copyCost F.e L.n) ∧
      Good F L S B σ0 τ ∧
      mat F L (σ0.vars ws) L.acc τ=mat F L (σ0.vars ws) L.acc ρ * mat F L (σ0.vars ws) L.base ρ ∧
      mat F L (σ0.vars ws) L.base τ=mat F L (σ0.vars ws) L.base ρ ∧
      τ.vars exponentReg=ρ.vars exponentReg ∧ τ.vars halfReg=ρ.vars halfReg := by
  have hsc := hok.scaled F.e
  have hRρ := hg.regsL F hR
  have hmb' : ρ.vars canonical.modBase+F.e ≤ ρ.vars ws := by rw [hg.ws_eq, hg.mod_eq]; exact hmb
  obtain ⟨τ1,hr1,hv1,hs1,hp1,hf1,hx1,ha1,hl1,hi1,ho1⟩ := product_call_run F L.n L.acc L.base L.out
    L.work accR baseR outR workR ρ hRρ.acc hRρ.base hRρ.out hRρ.work hRρ.n
    (by simp [layoutRegs]) (by simp [layoutRegs]) (by simp [layoutRegs]) (by simp [layoutRegs])
    hg.valid hg.slots hmb' hok.n_pos hok.acc_base (by have := hok.base_copy; have := hok.copy_out; omega)
    hok.out_work hok.work_fit
  have hg1 := hg.after_product F hv1 hs1 hf1 hx1 ha1 hl1 hi1 ho1
  have hR1 := hg1.regsL F hR
  have hw1 : τ1.vars ws=ρ.vars ws := hx1 ws (by decide)
  have hm1 : τ1.vars canonical.modBase+F.e ≤ τ1.vars ws := by
    rw [hx1 canonical.modBase (by decide), hw1]; exact hmb'
  obtain ⟨τ2,hr2,hv2,hs2,hc2,hf2,ha2,hx2,hl2,hi2,ho2⟩ := copy_run F L.n L.out L.acc outR accR τ1
    hR1.out hR1.acc hR1.nn (by decide) (by decide) hv1 hs1 hm1
    (by have := hok.out_work; have := hok.work_fit; omega)
    (by have := hok.acc_base; have := hok.base_copy; have := hok.copy_out; have := hok.out_work;
        have := hok.work_fit; omega)
    (Or.inr (by have := hok.acc_base; have := hok.base_copy; have := hok.copy_out; omega))
  have hg2 := hg1.after_copy F L.acc (fun k hk => hk.1) hv2 hs2 hf2 ha2 hx2 hl2 hi2 ho2
  have hw0 : ρ.vars ws=σ0.vars ws := hg.ws_eq
  refine ⟨τ2,(hr1.seq hr2).mono (by simp only [copyCost]; omega),hg2,?_,?_,?_,?_⟩
  · simp only [mat]
    rw [← hw0]
    rw [hw1] at hc2
    rw [hc2, hp1]
  · simp only [mat]
    rw [← hw0]
    apply matrix_of_cells
    intro k hk
    have hb1 := hsc.1
    have hb2 := hsc.2.1
    have hb3 := hsc.2.2.1
    have hb4 := hsc.2.2.2.1
    have e2 : (τ2.arrs canonical.mem).getD (ρ.vars ws+L.base*F.e+k) 0=
        (τ1.arrs canonical.mem).getD (ρ.vars ws+L.base*F.e+k) 0 :=
      hf2 _ (by rw [hw1]; right; omega)
    have e1 : (τ1.arrs canonical.mem).getD (ρ.vars ws+L.base*F.e+k) 0=
        (ρ.arrs canonical.mem).getD (ρ.vars ws+L.base*F.e+k) 0 :=
      getD_frame (hl1 _) (fun _ => hf1 _ (by left; omega) (by left; omega))
    rw [e2, e1]
  · rw [hx2 exponentReg (by decide), hx1 exponentReg (by decide)]
  · rw [hx2 halfReg (by decide), hx1 halfReg (by decide)]

theorem square_step_run {B S : Nat} (L : Layout) (σ0 ρ : Env) (hok : L.Ok S)
    (hR : Regs L σ0)
    (hmb : σ0.vars canonical.modBase+F.e ≤ σ0.vars ws) (hg : Good F L S B σ0 ρ) :
    ∃τ, Run B squareStep ρ τ (productCost F.e L.n+2*copyCost F.e L.n) ∧
      Good F L S B σ0 τ ∧
      mat F L (σ0.vars ws) L.acc τ=mat F L (σ0.vars ws) L.acc ρ ∧
      mat F L (σ0.vars ws) L.base τ=mat F L (σ0.vars ws) L.base ρ * mat F L (σ0.vars ws) L.base ρ ∧
      τ.vars exponentReg=ρ.vars exponentReg ∧ τ.vars halfReg=ρ.vars halfReg := by
  have hsc := hok.scaled F.e
  have hRρ := hg.regsL F hR
  have hw0 : ρ.vars ws=σ0.vars ws := hg.ws_eq
  have hmb' : ρ.vars canonical.modBase+F.e ≤ ρ.vars ws := by rw [hg.ws_eq, hg.mod_eq]; exact hmb
  obtain ⟨τ1,hr1,hv1,hs1,hc1,hf1,ha1,hx1,hl1,hi1,ho1⟩ := copy_run F L.n L.base L.copy baseR copyR ρ
    hRρ.base hRρ.copy hRρ.nn (by decide) (by decide) hg.valid hg.slots hmb'
    (by have := hok.base_copy; have := hok.copy_out; have := hok.out_work; have := hok.work_fit; omega)
    (by have := hok.copy_out; have := hok.out_work; have := hok.work_fit; omega)
    (Or.inl hok.base_copy)
  have hg1 := hg.after_copy F L.copy (fun k hk => hk.2.2.1) hv1 hs1 hf1 ha1 hx1 hl1 hi1 ho1
  have hR1 := hg1.regsL F hR
  have hw1 : τ1.vars ws=ρ.vars ws := hx1 _ ws_ne_index
  have hm1 : τ1.vars canonical.modBase+F.e ≤ τ1.vars ws := by
    rw [hx1 canonical.modBase (by decide), hw1]; exact hmb'
  obtain ⟨τ2,hr2,hv2,hs2,hp2,hf2,hx2,ha2,hl2,hi2,ho2⟩ := product_call_run F L.n L.base L.copy L.out
    L.work baseR copyR outR workR τ1 hR1.base hR1.copy hR1.out hR1.work hR1.n
    (by simp [layoutRegs]) (by simp [layoutRegs]) (by simp [layoutRegs]) (by simp [layoutRegs])
    hv1 hs1 hm1 hok.n_pos hok.base_copy hok.copy_out hok.out_work hok.work_fit
  have hg2 := hg1.after_product F hv2 hs2 hf2 hx2 ha2 hl2 hi2 ho2
  have hR2 := hg2.regsL F hR
  have hw2 : τ2.vars ws=τ1.vars ws := hx2 ws (by decide)
  have hm2 : τ2.vars canonical.modBase+F.e ≤ τ2.vars ws := by
    rw [hx2 canonical.modBase (by decide), hw2]; exact hm1
  obtain ⟨τ3,hr3,hv3,hs3,hc3,hf3,ha3,hx3,hl3,hi3,ho3⟩ := copy_run F L.n L.out L.base outR baseR τ2
    hR2.out hR2.base hR2.nn (by decide) (by decide) hv2 hs2 hm2
    (by have := hok.out_work; have := hok.work_fit; omega)
    (by have := hok.base_copy; have := hok.copy_out; have := hok.out_work; have := hok.work_fit; omega)
    (Or.inr (by have := hok.base_copy; have := hok.copy_out; omega))
  have hg3 := hg2.after_copy F L.base (fun k hk => hk.2.1) hv3 hs3 hf3 ha3 hx3 hl3 hi3 ho3
  have hcopyX : Problem18IMPMatrixMemory20261001.matrix F τ1 (ρ.vars ws+L.copy*F.e) L.n L.n=
      Problem18IMPMatrixMemory20261001.matrix F ρ (ρ.vars ws+L.base*F.e) L.n L.n := hc1
  have hbaseX : Problem18IMPMatrixMemory20261001.matrix F τ1 (ρ.vars ws+L.base*F.e) L.n L.n=
      Problem18IMPMatrixMemory20261001.matrix F ρ (ρ.vars ws+L.base*F.e) L.n L.n := by
    apply matrix_of_cells
    intro k hk
    have hb2 := hsc.2.1
    exact hf1 _ (by left; omega)
  refine ⟨τ3,(hr1.seq (hr2.seq hr3)).mono (by simp only [copyCost]; omega),hg3,?_,?_,?_,?_⟩
  · simp only [mat]
    rw [← hw0]
    apply matrix_of_cells
    intro k hk
    have hb1 := hsc.1
    have hb2 := hsc.2.1
    have hb3 := hsc.2.2.1
    have hb4 := hsc.2.2.2.1
    have e3 : (τ3.arrs canonical.mem).getD (ρ.vars ws+L.acc*F.e+k) 0=
        (τ2.arrs canonical.mem).getD (ρ.vars ws+L.acc*F.e+k) 0 :=
      hf3 _ (by rw [hw2, hw1]; left; omega)
    have e2 : (τ2.arrs canonical.mem).getD (ρ.vars ws+L.acc*F.e+k) 0=
        (τ1.arrs canonical.mem).getD (ρ.vars ws+L.acc*F.e+k) 0 :=
      getD_frame (hl2 _) (fun _ => hf2 _ (by rw [hw1]; left; omega) (by rw [hw1]; left; omega))
    have e1 : (τ1.arrs canonical.mem).getD (ρ.vars ws+L.acc*F.e+k) 0=
        (ρ.arrs canonical.mem).getD (ρ.vars ws+L.acc*F.e+k) 0 :=
      hf1 _ (by left; omega)
    rw [e3, e2, e1]
  · simp only [mat]
    rw [← hw0]
    rw [hw2, hw1] at hc3
    rw [hc3]
    rw [hw1] at hp2
    rw [hp2, hcopyX, hbaseX]
  · rw [hx3 exponentReg (by decide), hx2 exponentReg (by decide), hx1 exponentReg (by decide)]
  · rw [hx3 halfReg (by decide), hx2 halfReg (by decide), hx1 halfReg (by decide)]

def bodyCost (E n : Nat) : Nat := 20+2*productCost E n+3*copyCost E n

theorem body_run {B S : Nat} (L : Layout) (σ0 ρ : Env) (hok : L.Ok S) (hR : Regs L σ0)
    (hmb : σ0.vars canonical.modBase+F.e ≤ σ0.vars ws) (hg : Good F L S B σ0 ρ)
    (hvB : ρ.vars exponentReg<B) :
    ∃τ, Run B body ρ τ (bodyCost F.e L.n) ∧ Good F L S B σ0 τ ∧
      τ.vars exponentReg=ρ.vars exponentReg/2 ∧
      mat F L (σ0.vars ws) L.acc τ=(if ρ.vars exponentReg%2=1 then
        mat F L (σ0.vars ws) L.acc ρ * mat F L (σ0.vars ws) L.base ρ
        else mat F L (σ0.vars ws) L.acc ρ) ∧
      (ρ.vars exponentReg/2=0 ∨ mat F L (σ0.vars ws) L.base τ=
        mat F L (σ0.vars ws) L.base ρ * mat F L (σ0.vars ws) L.base ρ) := by
  have hB2 : 2<B := by have := p_lt F hg.valid; have := F.prime.two_le; omega
  have hhalf : (Expr.bin .div (.var exponentReg) (.lit 2)).evalB B ρ=
      some (ρ.vars exponentReg/2) :=
    evalB_bin (evalB_var hvB) (evalB_lit hB2) (show ρ.vars exponentReg/2<B by omega)
  have r1 : Run B (.assign halfReg (.bin .div (.var exponentReg) (.lit 2))) ρ
      (ρ.setVar halfReg (ρ.vars exponentReg/2)) 4 := (Run.assign hhalf).mono (by simp)
  have hg1 : Good F L S B σ0 (ρ.setVar halfReg (ρ.vars exponentReg/2)) :=
    hg.setVar F halfReg _ (by decide) (by decide)
  have hx1 : (ρ.setVar halfReg (ρ.vars exponentReg/2)).vars exponentReg=ρ.vars exponentReg := by
    simp only [vars_setVar, if_neg (by decide : exponentReg≠halfReg)]
  have hh1 : (ρ.setVar halfReg (ρ.vars exponentReg/2)).vars halfReg=ρ.vars exponentReg/2 := by
    simp only [vars_setVar, if_pos rfl, eq_self_iff_true, if_true, ite_true]
  obtain ⟨ρ2,r2,hg2,hacc2,hbase2,hx2,hh2⟩ : ∃ρ2, Run B
      (.ite (.eq (.var exponentReg) (.bin .mul (.var halfReg) (.lit 2))) .skip multiplyStep)
      (ρ.setVar halfReg (ρ.vars exponentReg/2)) ρ2 (6+(productCost F.e L.n+copyCost F.e L.n)) ∧
      Good F L S B σ0 ρ2 ∧
      mat F L (σ0.vars ws) L.acc ρ2=(if ρ.vars exponentReg%2=1 then
        mat F L (σ0.vars ws) L.acc ρ * mat F L (σ0.vars ws) L.base ρ
        else mat F L (σ0.vars ws) L.acc ρ) ∧
      mat F L (σ0.vars ws) L.base ρ2=mat F L (σ0.vars ws) L.base ρ ∧
      ρ2.vars exponentReg=ρ.vars exponentReg ∧ ρ2.vars halfReg=ρ.vars exponentReg/2 := by
    have htest := evalB_condEq (evalB_var_eq hx1 hvB)
      (evalB_bin (op:=.mul) (evalB_var_eq hh1 (show ρ.vars exponentReg/2<B by omega))
        (evalB_lit hB2) (show ρ.vars exponentReg/2*2<B by omega))
    by_cases hpar : ρ.vars exponentReg%2=1
    · have hb : (ρ.vars exponentReg==Bop.apply .mul (ρ.vars exponentReg/2) 2)=false := by
        simp only [Bop.apply, beq_eq_false_iff_ne]; omega
      rw [hb] at htest
      obtain ⟨τ,hr,hgτ,hacc,hbase,hx,hh⟩ := multiply_step_run F L σ0 _ hok hR hmb hg1
      refine ⟨τ,(Run.ite_false htest hr).mono ?_,hgτ,?_,?_,?_,?_⟩
      · simp only [Cond.size, Expr.size]; omega
      · rw [if_pos hpar, hacc]; rfl
      · rw [hbase]; rfl
      · rw [hx, hx1]
      · rw [hh, hh1]
    · have hb : (ρ.vars exponentReg==Bop.apply .mul (ρ.vars exponentReg/2) 2)=true := by
        simp only [Bop.apply, beq_iff_eq]; omega
      rw [hb] at htest
      refine ⟨_,(Run.ite_true htest Run.skip).mono ?_,hg1,?_,rfl,hx1,hh1⟩
      · simp only [Cond.size, Expr.size, productCost, copyCost]; omega
      · rw [if_neg hpar]; rfl
  have r3 : Run B (.assign exponentReg (.var halfReg)) ρ2
      (ρ2.setVar exponentReg (ρ.vars exponentReg/2)) 2 :=
    (Run.assign (evalB_var_eq hh2 (show ρ.vars exponentReg/2<B by omega))).mono (by simp)
  have hg3 : Good F L S B σ0 (ρ2.setVar exponentReg (ρ.vars exponentReg/2)) :=
    hg2.setVar F exponentReg _ (by decide) (by decide)
  have hx3 : (ρ2.setVar exponentReg (ρ.vars exponentReg/2)).vars exponentReg=
      ρ.vars exponentReg/2 := by
    simp only [vars_setVar, if_pos rfl, eq_self_iff_true, if_true, ite_true]
  have htest4 := evalB_condLt (evalB_lit (σ:=ρ2.setVar exponentReg (ρ.vars exponentReg/2))
    (show 0<B by omega)) (evalB_var_eq hx3 (show ρ.vars exponentReg/2<B by omega))
  by_cases hpos : 0<ρ.vars exponentReg/2
  · have hb : decide (0<ρ.vars exponentReg/2)=true := by simp [hpos]
    rw [hb] at htest4
    obtain ⟨τ,hr,hgτ,hacc,hbase,hx,_⟩ := square_step_run F L σ0 _ hok hR hmb hg3
    refine ⟨τ,?_,hgτ,?_,?_,Or.inr ?_⟩
    · have hall := r1.seq (r2.seq (r3.seq (Run.ite_true (d:=.skip) htest4 hr)))
      exact hall.mono (by simp only [bodyCost, Cond.size, Expr.size]; omega)
    · rw [hx, hx3]
    · rw [hacc]; exact hacc2
    · rw [hbase]; rw [show mat F L (σ0.vars ws) L.base (ρ2.setVar exponentReg (ρ.vars exponentReg/2))=
        mat F L (σ0.vars ws) L.base ρ2 from rfl, hbase2]
  · have hb : decide (0<ρ.vars exponentReg/2)=false := by simp [hpos]
    rw [hb] at htest4
    refine ⟨_,?_,hg3,hx3,?_,Or.inl (by omega)⟩
    · have hall := r1.seq (r2.seq (r3.seq (Run.ite_false (c:=squareStep) htest4 Run.skip)))
      exact hall.mono (by simp only [bodyCost, Cond.size, Expr.size]; omega)
    · exact hacc2

theorem loop_run {B S : Nat} (L : Layout) (σ0 : Env) (hok : L.Ok S) (hR : Regs L σ0)
    (hmb : σ0.vars canonical.modBase+F.e ≤ σ0.vars ws)
    (D : Matrix (Fin L.n) (Fin L.n) K) (total : Nat) (ρ : Env)
    (hg : Good F L S B σ0 ρ) (hvB : ρ.vars exponentReg<B)
    (hinv : mat F L (σ0.vars ws) L.acc ρ * (mat F L (σ0.vars ws) L.base ρ)^(ρ.vars exponentReg)=
      D^total) :
    ∃τ K, Run B loop ρ τ K ∧ K ≤ (4+bodyCost F.e L.n)*Nat.size (ρ.vars exponentReg)+4 ∧
      Good F L S B σ0 τ ∧ τ.vars exponentReg=0 ∧ mat F L (σ0.vars ws) L.acc τ=D^total := by
  let I : Env → Prop := fun ρ => Good F L S B σ0 ρ ∧ ρ.vars exponentReg<B ∧
    mat F L (σ0.vars ws) L.acc ρ * (mat F L (σ0.vars ws) L.base ρ)^(ρ.vars exponentReg)=D^total
  let Φ : Env → Nat := fun ρ => (4+bodyCost F.e L.n)*Nat.size (ρ.vars exponentReg)
  have hdef : ∀ρ, I ρ → ∃v, (Cond.lt (.lit 0) (.var exponentReg)).evalB B ρ=some v := by
    intro ρ h
    exact ⟨_, evalB_condLt (evalB_lit (show 0<B by have := h.2.1; omega)) (evalB_var h.2.1)⟩
  have hstep : ∀ρ, I ρ → (Cond.lt (.lit 0) (.var exponentReg)).evalB B ρ=some true →
      ∃τ K, Run B body ρ τ K ∧ I τ ∧
        1+(Cond.lt (.lit 0) (.var exponentReg)).size+K+Φ τ ≤ Φ ρ := by
    intro ρ h ht
    obtain ⟨hgρ,hvρ,hiρ⟩ := h
    have htest := evalB_condLt (evalB_lit (σ:=ρ) (show 0<B by omega)) (evalB_var hvρ)
    rw [ht] at htest
    have hpos : 0<ρ.vars exponentReg := by simpa using htest.symm
    obtain ⟨τ,hr,hgτ,hx,hacc,hbase⟩ := body_run F L σ0 ρ hok hR hmb hgρ hvρ
    refine ⟨τ,_,hr,⟨hgτ,by rw [hx]; omega,?_⟩,?_⟩
    · rw [hx, hacc]
      rw [← hiρ]
      exact invariant_step _ _ _ _ hbase
    · simp only [Φ, Cond.size, Expr.size]
      rw [hx, ← size_half hpos, Nat.mul_add, Nat.mul_one]
      omega
  obtain ⟨τ,K,hr,⟨hgτ,hvτ,hiτ⟩,hfalse,hK⟩ := Run.while_potential I Φ hdef hstep ⟨hg,hvB,hinv⟩
  have htest := evalB_condLt (evalB_lit (σ:=τ) (show 0<B by omega)) (evalB_var hvτ)
  rw [hfalse] at htest
  have hzero : τ.vars exponentReg=0 := by
    have hh : ¬0<τ.vars exponentReg := by simpa using htest.symm
    omega
  refine ⟨τ,K,hr,?_,hgτ,hzero,?_⟩
  · simp only [Φ, Cond.size, Expr.size] at hK
    omega
  · rw [hzero, pow_zero, mul_one] at hiτ
    exact hiτ

def controlNames : List String := [exponentReg,halfReg,indexReg]++setupNames

theorem program_writes (x : String)
    (h1 : x∉scalarWrites Problem18P34AssemblyMatrixMultiply20261003.program)
    (h2 : x∉controlNames) : x∉scalarWrites program := by
  simp only [controlNames, setupNames, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, not_or] at h2
  obtain ⟨⟨n1,n2,n3⟩,n4,n5,n6,n7,n8,n9⟩ := h2
  simp [program, loop, body, multiplyStep, squareStep, productCall, copyMatrix, copyBody,
    identityMatrix, identityBody, scalarWrites, h1, n1, n2, n3, n4, n5, n6, n7, n8, n9]

theorem Good.refl {L : Layout} {S B : Nat} {σ : Env} (hv : ValidMemory F B σ)
    (hs : Slots F canonical ws S B σ) : Good F L S B σ σ :=
  ⟨hv,hs,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ => rfl,fun _ => rfl,rfl,rfl⟩

def programCost (E n s : Nat) : Nat :=
  copyCost E n+(31*(n*n*E)+8)+((4+bodyCost E n)*s+4)

theorem input_outside {L : Layout} {S : Nat} (hok : L.Ok S) (W E k : Nat)
    (hk : k<L.n*L.n*E) : Outside L W E (W+L.input*E+k) := by
  have h1 := apart_scale E W hok.input_acc
  have h2 := apart_scale E W hok.input_base
  have h3 := apart_scale E W hok.input_copy
  have h4 := apart_scale E W hok.input_out
  have h5 := apart_scale E W hok.input_work
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

/-- **Uniform matrix power.** With the layout registers holding `L`, the fixed
program leaves `D^e` in the accumulator block. -/
theorem program_run {B S : Nat} (L : Layout) (σ : Env) (hok : L.Ok S) (hR : Regs L σ)
    (hv : ValidMemory F B σ) (hs : Slots F canonical ws S B σ)
    (hmb : σ.vars canonical.modBase+F.e ≤ σ.vars ws) (hexp : σ.vars exponentReg<B) :
    ∃τ, Run B program σ τ (programCost F.e L.n (Nat.size (σ.vars exponentReg))) ∧
      Problem18IMPMatrixMemory20261001.matrix F τ (σ.vars ws+L.acc*F.e) L.n L.n=
        (Problem18IMPMatrixMemory20261001.matrix F σ (σ.vars ws+L.input*F.e) L.n L.n)^
          (σ.vars exponentReg) ∧
      Problem18IMPMatrixMemory20261001.matrix F τ (σ.vars ws+L.input*F.e) L.n L.n=
        Problem18IMPMatrixMemory20261001.matrix F σ (σ.vars ws+L.input*F.e) L.n L.n ∧
      ValidMemory F B τ ∧ Slots F canonical ws S B τ ∧
      τ.vars ws=σ.vars ws ∧ τ.vars canonical.modBase=σ.vars canonical.modBase ∧
      τ.vars exponentReg=0 ∧
      (∀k,Outside L (σ.vars ws) F.e k →
        (τ.arrs canonical.mem).getD k 0=(σ.arrs canonical.mem).getD k 0) ∧
      (∀x,x∉scalarWrites Problem18P34AssemblyMatrixMultiply20261003.program →
        x∉controlNames → τ.vars x=σ.vars x) ∧
      (∀a,a≠canonical.mem → a≠canonical.scratch → τ.arrs a=σ.arrs a) ∧
      (∀a,(τ.arrs a).length=(σ.arrs a).length) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hE := F.degree_pos
  have hsc := hok.scaled F.e
  have hlen := hv.memory_word
  have hfit := hs.fit
  have hn := hok.n_pos
  have hnn : L.n ≤ L.n*L.n := Nat.le_mul_of_pos_right _ hn
  have hstride : (L.n+1)*F.e<B := by
    have h1 : L.n+1 ≤ S := by
      have := hok.acc_base; have := hok.base_copy; have := hok.copy_out; have := hok.out_work
      have := hok.work_fit; omega
    have h2 := Nat.mul_le_mul_right F.e h1
    omega
  obtain ⟨τ1,hr1,hv1,hs1,hc1,hf1,ha1,hx1,hl1,hi1,ho1⟩ := copy_run F L.n L.input L.base inR baseR σ
    hR.input hR.base hR.nn (by decide) (by decide) hv hs hmb
    hok.input_fit
    (by have := hok.base_copy; have := hok.copy_out; have := hok.out_work; have := hok.work_fit; omega)
    hok.input_base
  have hg1 := (Good.refl (L:=L) F hv hs).after_copy F L.base (fun k hk => hk.2.1)
    hv1 hs1 hf1 ha1 hx1 hl1 hi1 ho1
  have hR1 := hg1.regsL F hR
  have hw1 : τ1.vars ws=σ.vars ws := hx1 _ ws_ne_index
  have hm1 : τ1.vars canonical.modBase+F.e ≤ τ1.vars ws := by
    rw [hx1 canonical.modBase (by decide), hw1]; exact hmb
  obtain ⟨τ2,hr2,hv2,hs2,hc2,hf2,ha2,hx2,hl2,hi2,ho2⟩ := identity_run F L.n L.acc accR τ1
    hR1.acc hR1.nn hR1.n1 (by decide) hv1 hs1 hm1
    (by have := hok.acc_base; have := hok.base_copy; have := hok.copy_out; have := hok.out_work;
        have := hok.work_fit; omega) hstride
  have hg2 := hg1.after_copy F L.acc (fun k hk => hk.1) hv2 hs2 hf2 ha2 hx2 hl2 hi2 ho2
  have hw2 : τ2.vars ws=σ.vars ws := by rw [hx2 _ ws_ne_index, hw1]
  have he2 : τ2.vars exponentReg=σ.vars exponentReg := by
    rw [hx2 exponentReg (by decide), hx1 exponentReg (by decide)]
  have hacc2 : mat F L (σ.vars ws) L.acc τ2=1 := by
    simp only [mat]; rw [← hw1]; exact hc2
  have hbase2 : mat F L (σ.vars ws) L.base τ2=
      Problem18IMPMatrixMemory20261001.matrix F σ (σ.vars ws+L.input*F.e) L.n L.n := by
    simp only [mat]
    rw [← hc1]
    apply matrix_of_cells
    intro k hk
    have hb1 := hsc.1
    exact hf2 _ (by rw [hw1]; right; omega)
  obtain ⟨τ,K,hr3,hK,hg,hzero,hacc⟩ := loop_run F L σ hok hR hmb
    (Problem18IMPMatrixMemory20261001.matrix F σ (σ.vars ws+L.input*F.e) L.n L.n)
    (σ.vars exponentReg) τ2 hg2 (by rw [he2]; exact hexp)
    (by rw [hacc2, hbase2, he2, one_mul])
  have hrun : Run B program σ τ (programCost F.e L.n (Nat.size (σ.vars exponentReg))) := by
    have hall := hr1.seq (hr2.seq hr3)
    refine hall.mono ?_
    rw [he2] at hK
    simp only [programCost, copyCost]
    omega
  refine ⟨τ,hrun,hacc,?_,hg.valid,hg.slots,hg.ws_eq,hg.mod_eq,hzero,hg.frame,?_,hg.arrays,
    hg.lengths,hg.inp,hg.out⟩
  · apply matrix_of_cells
    intro k hk
    exact hg.frame _ (input_outside hok _ _ k hk)
  · intro x h1 h2
    exact (run_frame hrun).1 x (program_writes x h1 h2)

end Mathproof.Problem18PairBoundaryMatrixPower20261004
end

-- Module 1661/1686: Mathproof.Meta.Problem18PairBoundaryEntrywise20261004
section
/-!
# Pair boundary: an entrywise field-macro loop

`entrywise c` applies a binary field macro `c` to `N` consecutive field
elements: `O[t] := f A[t] B[t]` for `t < N`, where `A`, `B`, `O`, `N` are runtime
registers. Used with the subtraction macro for `S^E - S` and `D^k - 1`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace Mathproof.Problem18PairBoundaryEntrywise20261004
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Mathproof.Problem18ClaudeFieldMacros20261001

def ewI : String := "P18.pairBoundary.ew.i"
def ewN : String := "P18.pairBoundary.ew.n"
def ewA : String := "P18.pairBoundary.ew.a"
def ewB : String := "P18.pairBoundary.ew.b"
def ewO : String := "P18.pairBoundary.ew.o"

def argExpr (x : String) : Expr := .bin .add (.var x) (.bin .mul (.var ewI) (.var canonical.e))

def entryBody (c : Com) : Com :=
  .seq (call canonical (argExpr ewA) (argExpr ewB) (argExpr ewO) c)
    (.assign ewI (.bin .add (.var ewI) (.lit 1)))

def entrywise (c : Com) : Com :=
  .seq (.assign ewI (.lit 0)) (.while (.lt (.var ewI) (.var ewN)) (entryBody c))

/-- The fixed subtraction macro (its syntax does not depend on the field). -/
noncomputable def subMacro : Com :=
  Problem18IMPFieldAddition20261001.pointRoutine canonical .sub

theorem fixed_fresh : ∀x∈[canonical.e,canonical.p,canonical.modBase,canonical.exp],
    x∉clobbered canonical ∧ x≠canonical.aBase ∧ x≠canonical.bBase ∧ x≠canonical.outBase ∧
    x≠ewI := by decide

variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

theorem sub_spec : BinarySpec F canonical subMacro (fun x y => x-y)
    (1000*(F.e+1)) :=
  (Problem18ClaudeFieldMacrosInstancePow20261001.fieldMacros F).sub_spec

abbrev frameVars (x : String) : Prop :=
  x∉clobbered canonical ∧ x≠canonical.aBase ∧ x≠canonical.bBase ∧ x≠canonical.outBase ∧ x≠ewI

/-- The loop invariant. -/
structure Inv (B N A Bp O : Nat) (f : K → K → K) (σ ρ : Env) : Prop where
  index_le : ρ.vars ewI ≤ N
  vars : ∀x,frameVars x → ρ.vars x=σ.vars x
  arrays : ∀a,a≠canonical.mem → a≠canonical.scratch → ρ.arrs a=σ.arrs a
  mem_length : (ρ.arrs canonical.mem).length=(σ.arrs canonical.mem).length
  scratch_length : (ρ.arrs canonical.scratch).length=(σ.arrs canonical.scratch).length
  valid : ValidMemory F B ρ
  outside : ∀k,(k<O ∨ O+ρ.vars ewI*F.e ≤ k) →
    (ρ.arrs canonical.mem).getD k 0=(σ.arrs canonical.mem).getD k 0
  done : ∀t<ρ.vars ewI,decode F (slice F ρ canonical (O+t*F.e))=
    f (decode F (slice F σ canonical (A+t*F.e))) (decode F (slice F σ canonical (Bp+t*F.e)))
  done_canon : ∀t<ρ.vars ewI,Canonical F (slice F ρ canonical (O+t*F.e))
  inp : ρ.inp=σ.inp
  out : ρ.out=σ.out

theorem frameVars_of {x : String} (h : x∈[canonical.e,canonical.p,canonical.modBase,canonical.exp]) :
    frameVars x := by
  obtain ⟨h1,h2,h3,h4,h5⟩:=fixed_fresh x h
  exact ⟨h1,h2,h3,h4,h5⟩

theorem argExpr_eval {B X t : Nat} {x : String} {ρ : Env} (hx : ρ.vars x=X)
    (hi : ρ.vars ewI=t) (he : ρ.vars canonical.e=F.e) (hEB : F.e<B) (hb : X+t*F.e<B) :
    (argExpr x).evalB B ρ=some (X+t*F.e) := by
  have hE := F.degree_pos
  have ht : t ≤ t*F.e := Nat.le_mul_of_pos_right t hE
  have hEt : F.e ≤ t*F.e ∨ t=0 := by
    rcases Nat.eq_zero_or_pos t with h0|h0
    · exact Or.inr h0
    · exact Or.inl (Nat.le_mul_of_pos_left _ h0)
  have h1 : (Expr.var x).evalB B ρ=some X := by rw [← hx];exact evalB_var (by omega)
  have h2 : (Expr.var ewI).evalB B ρ=some t := by rw [← hi];exact evalB_var (by omega)
  have h3 : (Expr.var canonical.e).evalB B ρ=some F.e := by
    rw [← he];exact evalB_var (by rw [he];exact hEB)
  exact evalB_bin (op:=.add) h1 (evalB_bin (op:=.mul) h2 h3 (by show t*F.e<B;omega))
    (by show X+t*F.e<B;omega)

theorem entrywise_run {c : Com} {f : K → K → K} {cost : Nat}
    (hspec : BinarySpec F canonical c f cost) {B N A Bp O : Nat} (σ : Env)
    (hv : ValidMemory F B σ) (hscr : 16*(F.e+1) ≤ (σ.arrs canonical.scratch).length)
    (hexp : σ.vars canonical.exp<B)
    (hN : σ.vars ewN=N) (hA : σ.vars ewA=A) (hB : σ.vars ewB=Bp) (hO : σ.vars ewO=O)
    (hAfit : A+N*F.e ≤ (σ.arrs canonical.mem).length)
    (hBfit : Bp+N*F.e ≤ (σ.arrs canonical.mem).length)
    (hOfit : O+N*F.e ≤ (σ.arrs canonical.mem).length)
    (hAO : O+N*F.e ≤ A ∨ A+N*F.e ≤ O) (hBO : O+N*F.e ≤ Bp ∨ Bp+N*F.e ≤ O)
    (hmodO : σ.vars canonical.modBase+F.e+1 ≤ O) :
    ∃τ, Run B (entrywise c) σ τ ((cost+50)*N+10) ∧ ValidMemory F B τ ∧
      (∀t<N,decode F (slice F τ canonical (O+t*F.e))=
        f (decode F (slice F σ canonical (A+t*F.e))) (decode F (slice F σ canonical (Bp+t*F.e)))) ∧
      (∀k,(k<O ∨ O+N*F.e ≤ k) →
        (τ.arrs canonical.mem).getD k 0=(σ.arrs canonical.mem).getD k 0) ∧
      (∀x,frameVars x → τ.vars x=σ.vars x) ∧
      (∀a,a≠canonical.mem → a≠canonical.scratch → τ.arrs a=σ.arrs a) ∧
      (τ.arrs canonical.mem).length=(σ.arrs canonical.mem).length ∧
      (τ.arrs canonical.scratch).length=(σ.arrs canonical.scratch).length ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hE := F.degree_pos
  have hlenB := hv.memory_word
  have hEB := hv.degree_word
  have hpB : F.p<B := by have h := hv.arithmetic_word; nlinarith
  have hNB : N<B := by
    have : N ≤ N*F.e := Nat.le_mul_of_pos_right N hE
    omega
  let I : Env → Prop := fun ρ => Inv F B N A Bp O f σ ρ
  let V : Env → Nat := fun ρ => N-ρ.vars ewI
  have hNv : ∀ρ,I ρ → ρ.vars ewN=N := fun ρ h => (h.vars _ (by decide)).trans hN
  have hdef : ∀ρ,I ρ → ∃v,(Cond.lt (.var ewI) (.var ewN)).evalB B ρ=some v := by
    intro ρ h
    exact evalB_condLt_vars (by have:=h.index_le;omega) (by rw [hNv ρ h];exact hNB)
  have hstep : ∀ρ,I ρ → (Cond.lt (.var ewI) (.var ewN)).evalB B ρ=some true →
      ∃τ,Run B (entryBody c) ρ τ (cost+40) ∧ I τ ∧ V τ<V ρ := by
    intro ρ h ht
    have htest:=evalB_condLt (evalB_var (by have:=h.index_le;omega : ρ.vars ewI<B))
      (evalB_var (by rw [hNv ρ h];exact hNB : ρ.vars ewN<B))
    rw [ht,hNv ρ h] at htest
    have hi : ρ.vars ewI<N := by simpa using htest.symm
    set t:=ρ.vars ewI with htdef
    have hvρ:=h.valid
    have heρ : ρ.vars canonical.e=F.e := hvρ.degree
    have hAρ : ρ.vars ewA=A := (h.vars _ (by decide)).trans hA
    have hBρ : ρ.vars ewB=Bp := (h.vars _ (by decide)).trans hB
    have hOρ : ρ.vars ewO=O := (h.vars _ (by decide)).trans hO
    have hlenρ := h.mem_length
    have htN : (t+1)*F.e ≤ N*F.e := Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul,Nat.one_mul] at htN
    obtain ⟨av,hav⟩ : ∃v,v=A+t*F.e := ⟨_,rfl⟩
    obtain ⟨bv,hbv⟩ : ∃v,v=Bp+t*F.e := ⟨_,rfl⟩
    obtain ⟨ov,hov⟩ : ∃v,v=O+t*F.e := ⟨_,rfl⟩
    have ha : (argExpr ewA).evalB B ρ=some av := by rw [hav];exact argExpr_eval F hAρ rfl heρ hEB (by omega)
    have hb : (argExpr ewB).evalB B (ρ.setVar canonical.aBase av)=some bv := by
      have h1 : (ρ.setVar canonical.aBase av).vars ewB=Bp := by
        rw [vars_setVar,if_neg (show ewB≠canonical.aBase by decide)];exact hBρ
      have h2 : (ρ.setVar canonical.aBase av).vars ewI=t := by
        rw [vars_setVar,if_neg (show ewI≠canonical.aBase by decide)]
      have h3 : (ρ.setVar canonical.aBase av).vars canonical.e=F.e := by
        rw [vars_setVar,if_neg (show canonical.e≠canonical.aBase by decide)];exact heρ
      rw [hbv];exact argExpr_eval F h1 h2 h3 hEB (by omega)
    have ho : (argExpr ewO).evalB B ((ρ.setVar canonical.aBase av).setVar canonical.bBase bv)=
        some ov := by
      have h1 : ((ρ.setVar canonical.aBase av).setVar canonical.bBase bv).vars ewO=O := by
        rw [vars_setVar,vars_setVar,if_neg (show ewO≠canonical.bBase by decide),
          if_neg (show ewO≠canonical.aBase by decide)];exact hOρ
      have h2 : ((ρ.setVar canonical.aBase av).setVar canonical.bBase bv).vars ewI=t := by
        rw [vars_setVar,vars_setVar,if_neg (show ewI≠canonical.bBase by decide),
          if_neg (show ewI≠canonical.aBase by decide)]
      have h3 : ((ρ.setVar canonical.aBase av).setVar canonical.bBase bv).vars canonical.e=F.e := by
        rw [vars_setVar,vars_setVar,if_neg (show canonical.e≠canonical.bBase by decide),
          if_neg (show canonical.e≠canonical.aBase by decide)];exact heρ
      rw [hov];exact argExpr_eval F h1 h2 h3 hEB (by omega)
    let ω:=withArgs canonical ρ av bv ov
    have hωv : ∀x,x≠canonical.aBase → x≠canonical.bBase → x≠canonical.outBase →
        ω.vars x=ρ.vars x := by
      intro x h1 h2 h3
      simp only [ω,withArgs,vars_setVar,if_neg h1,if_neg h2,if_neg h3]
    have hωa : ω.vars canonical.aBase=av := by
      simp only [ω,withArgs];rw [vars_setVar,vars_setVar,vars_setVar,
        if_neg (show canonical.aBase≠canonical.outBase by decide),
        if_neg (show canonical.aBase≠canonical.bBase by decide),if_pos rfl]
    have hωb : ω.vars canonical.bBase=bv := by
      simp only [ω,withArgs];rw [vars_setVar,vars_setVar,
        if_neg (show canonical.bBase≠canonical.outBase by decide),if_pos rfl]
    have hωo : ω.vars canonical.outBase=ov := by
      simp only [ω,withArgs];rw [vars_setVar,if_pos rfl]
    have hωarr : ω.arrs=ρ.arrs := rfl
    have hmodρ : ρ.vars canonical.modBase=σ.vars canonical.modBase :=
      h.vars _ (frameVars_of (by simp))
    have hin : MacroInput F canonical B ω := {
      names:=canonical_valid
      degree:=by rw [hωv _ (by decide) (by decide) (by decide)];exact heρ
      prime:=by rw [hωv _ (by decide) (by decide) (by decide)];exact hvρ.prime
      arithmetic_word:=hv.arithmetic_word
      inverse_word:=hv.inverse_word
      memory_word:=by rw [hωarr];exact hvρ.memory_word
      scratch_word:=by rw [hωarr];exact hvρ.scratch_word
      scratch_fit:=by rw [hωarr,h.scratch_length];exact hscr
      modulus_fit:=by
        rw [hωv _ (by decide) (by decide) (by decide),hωarr,hlenρ,hmodρ];omega
      modulus_value:=by
        intro i
        rw [hωv _ (by decide) (by decide) (by decide),hωarr]
        exact hvρ.modulus_value i
      first_fit:=by rw [hωa,hωarr,hlenρ];omega
      second_fit:=by rw [hωb,hωarr,hlenρ];omega
      output_fit:=by rw [hωo,hωarr,hlenρ];omega
      first_disjoint:=by rw [hωo,hωa];omega
      second_disjoint:=by rw [hωo,hωb];omega
      modulus_disjoint:=by
        rw [hωo,hωv _ (by decide) (by decide) (by decide),hmodρ];omega
      first_canonical:=by
        rw [hωa];intro i
        unfold slice;rw [hωarr]
        exact hvρ.coefficients _ (by rw [hlenρ];omega)
      second_canonical:=by
        rw [hωb];intro i
        unfold slice;rw [hωarr]
        exact hvρ.coefficients _ (by rw [hlenρ];omega)
      exp_word:=by
        rw [hωv _ (by decide) (by decide) (by decide),h.vars _ (frameVars_of (by simp))]
        exact hexp }
    obtain ⟨τ1,hr1,hval1,hcan1,hfr1⟩:=hspec B ω hin
    have hcall : Run B (call canonical (argExpr ewA) (argExpr ewB) (argExpr ewO) c) ρ τ1
        (3+(argExpr ewA).size+(argExpr ewB).size+(argExpr ewO).size+cost) :=
      call_run canonical _ _ _ c ha hb ho hr1
    have hτ1i : τ1.vars ewI=t := by
      rw [hfr1.vars _ (by decide),hωv _ (by decide) (by decide) (by decide)]
    let τ:=τ1.setVar ewI (t+1)
    have hvarI : (Expr.var ewI).evalB B τ1=some t := by
      rw [← hτ1i];exact evalB_var (by rw [hτ1i];omega)
    have hinc : (Expr.bin .add (.var ewI) (.lit 1)).evalB B τ1=some (t+1) :=
      evalB_bin hvarI (evalB_lit (by omega)) (by show t+1<B;omega)
    have hrun : Run B (entryBody c) ρ τ (cost+40) := by
      have := hcall.seq (Run.assign (x:=ewI) hinc)
      exact this.mono (by simp only [argExpr,Expr.size];omega)
    -- slices of inputs at ω equal those of σ
    have hinA : ∀s,s<N → slice F ρ canonical (A+s*F.e)=slice F σ canonical (A+s*F.e) := by
      intro s hs
      funext i;unfold slice
      apply h.outside
      have : (s+1)*F.e ≤ N*F.e := Nat.mul_le_mul_right _ hs
      rw [Nat.add_mul,Nat.one_mul] at this
      have := i.isLt
      have hiN : t*F.e ≤ N*F.e := Nat.mul_le_mul_right _ (le_of_lt hi)
      try rw [← htdef]
      omega
    have hinB : ∀s,s<N → slice F ρ canonical (Bp+s*F.e)=slice F σ canonical (Bp+s*F.e) := by
      intro s hs
      funext i;unfold slice
      apply h.outside
      have : (s+1)*F.e ≤ N*F.e := Nat.mul_le_mul_right _ hs
      rw [Nat.add_mul,Nat.one_mul] at this
      have := i.isLt
      have hiN : t*F.e ≤ N*F.e := Nat.mul_le_mul_right _ (le_of_lt hi)
      try rw [← htdef]
      omega
    have hmemOut : ∀k,(k<ov ∨ ov+F.e ≤ k) →
        (τ1.arrs canonical.mem).getD k 0=(ρ.arrs canonical.mem).getD k 0 := by
      intro k hk
      by_cases hkl : k<(ω.arrs canonical.mem).length
      · have := hfr1.mem_outside k hkl (by rw [hωo];exact hk)
        rwa [hωarr] at this
      · have h1 : (τ1.arrs canonical.mem).length ≤ k := by
          rw [hfr1.mem_length];omega
        have h2 : (ρ.arrs canonical.mem).length ≤ k := by rw [← hωarr];omega
        simp [List.getD,List.getElem?_eq_none h1,List.getElem?_eq_none h2]
    have hval1' : ValidMemory F B τ1 := {
      degree:=by rw [hfr1.vars _ (by decide),hωv _ (by decide) (by decide) (by decide)];exact heρ
      prime:=by rw [hfr1.vars _ (by decide),hωv _ (by decide) (by decide) (by decide)];exact hvρ.prime
      arithmetic_word:=hv.arithmetic_word
      inverse_word:=hv.inverse_word
      memory_word:=by rw [hfr1.mem_length,hωarr];exact hvρ.memory_word
      scratch_word:=by rw [hfr1.scratch_length,hωarr];exact hvρ.scratch_word
      scratch_fit:=by rw [hfr1.scratch_length,hωarr];exact hvρ.scratch_fit
      modulus_fit:=by
        rw [hfr1.vars _ (by decide),hωv _ (by decide) (by decide) (by decide),hfr1.mem_length,hωarr]
        exact hvρ.modulus_fit
      modulus_value:=by
        intro i
        unfold Problem18IMPFieldMultiplication20261001.sourceCoeff
        rw [hfr1.vars _ (by decide),hωv _ (by decide) (by decide) (by decide),
          hmemOut _ (Or.inl (by rw [hmodρ];have:=i.isLt;omega))]
        exact hvρ.modulus_value i
      coefficients:=by
        intro j hj
        by_cases hjo : ov ≤ j ∧ j<ov+F.e
        · have := hcan1 ⟨j-ov,by omega⟩
          unfold slice at this
          rw [hωo] at this
          simpa [show ov+(j-ov)=j by omega] using this
        · rw [hmemOut j (by omega)]
          exact hvρ.coefficients j (by rw [hfr1.mem_length,hωarr] at hj;exact hj) }
    have hvτ : ValidMemory F B τ :=
      Problem18IMPMatrixDot20261001.validMemory_setVar F hval1' ewI (t+1) (by decide)
        (by decide) (by decide)
    refine ⟨τ,hrun,?_,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,hvτ,?_,?_,?_,?_,?_⟩
      · simp [τ];omega
      · intro x hx
        have hne : x≠ewI := hx.2.2.2.2
        simp only [τ,vars_setVar,if_neg hne]
        rw [hfr1.vars x hx.1,hωv x hx.2.1 hx.2.2.1 hx.2.2.2.1]
        exact h.vars x hx
      · intro a h1 h2
        simp only [τ,arrs_setVar]
        rw [hfr1.arrays a h1 h2,hωarr];exact h.arrays a h1 h2
      · simp only [τ,arrs_setVar];rw [hfr1.mem_length,hωarr];exact hlenρ
      · simp only [τ,arrs_setVar];rw [hfr1.scratch_length,hωarr];exact h.scratch_length
      · intro k hk
        simp only [τ,vars_setVar,if_pos rfl,if_true,ite_true,arrs_setVar] at hk ⊢
        rw [Nat.add_mul,Nat.one_mul] at hk
        rw [hmemOut k (by omega)]
        exact h.outside k (by rw [← htdef];omega)
      · intro s hs
        simp only [τ,vars_setVar,if_pos rfl,if_true,ite_true] at hs
        simp only [τ]
        unfold slice
        simp only [arrs_setVar]
        by_cases hst : s=t
        · subst hst
          have hv1 := hval1
          rw [hωo,hωa,hωb,hov,hav,hbv] at hv1
          unfold slice at hv1
          simp only [hωarr] at hv1
          rw [hv1]
          congr 1
          · have := hinA _ hi;unfold slice at this;rw [this]
          · have := hinB _ hi;unfold slice at this;rw [this]
        · have hsl : s<t := by omega
          have hd := h.done s hsl
          unfold slice at hd
          rw [← hd]
          congr 1;funext i
          apply hmemOut
          have : (s+1)*F.e ≤ t*F.e := Nat.mul_le_mul_right _ hsl
          rw [Nat.add_mul,Nat.one_mul] at this
          have:=i.isLt
          omega
      · intro s hs
        simp only [τ,vars_setVar,if_pos rfl,if_true,ite_true] at hs
        intro i
        unfold slice
        simp only [τ,arrs_setVar]
        by_cases hst : s=t
        · subst hst
          have := hcan1 i
          unfold slice at this
          rw [hωo,hov] at this
          exact this
        · have hsl : s<t := by omega
          have hd := h.done_canon s hsl i
          unfold slice at hd
          rw [hmemOut _ (by
            have : (s+1)*F.e ≤ t*F.e := Nat.mul_le_mul_right _ hsl
            rw [Nat.add_mul,Nat.one_mul] at this
            have:=i.isLt
            omega)]
          exact hd
      · exact hfr1.inp.trans h.inp
      · exact hfr1.out.trans h.out
    · simp only [V,τ,vars_setVar,if_pos rfl,if_true,ite_true];omega
  have hI0 : I (σ.setVar ewI 0) := by
    refine ⟨by simp,?_,fun _ _ _=>rfl,rfl,rfl,
      Problem18IMPMatrixDot20261001.validMemory_setVar F hv ewI 0 (by decide) (by decide) (by decide),
      ?_,?_,?_,rfl,rfl⟩
    · intro x hx;simp [hx.2.2.2.2]
    · intro k _;rfl
    · intro t ht;simp at ht
    · intro t ht;simp at ht
  obtain ⟨τ,hr,hτ,hfalse⟩:=Run.while_count I V (cost+40) hdef hstep hI0
  have ht:=evalB_condLt (evalB_var (by have:=hτ.index_le;omega : τ.vars ewI<B))
    (evalB_var (by rw [hNv τ hτ];exact hNB : τ.vars ewN<B))
  rw [hfalse,hNv τ hτ] at ht
  have hdone : τ.vars ewI=N := by
    have hh : ¬τ.vars ewI<N := by simpa using ht.symm
    have := hτ.index_le
    omega
  have hrun := (Run.assign (σ:=σ) (x:=ewI) (evalB_lit (show 0<B by omega))).seq hr
  refine ⟨τ,hrun.mono ?_,hτ.valid,?_,?_,?_,hτ.arrays,hτ.mem_length,hτ.scratch_length,hτ.inp,hτ.out⟩
  · simp only [V,vars_setVar,if_pos rfl,if_true,ite_true,Nat.sub_zero,Cond.size,Expr.size]
    nlinarith
  · intro t ht
    exact hτ.done t (by rw [hdone];exact ht)
  · intro k hk
    exact hτ.outside k (by rw [hdone];exact hk)
  · intro x hx
    have := hτ.vars x hx
    rw [this]

end Mathproof.Problem18PairBoundaryEntrywise20261004
end

-- Module 1662/1686: Mathproof.Meta.Problem18PairBoundaryOddTools20261004
section
/-!
# Pair boundary: same-array segment copy and word fill

`segCopySame a idx cnt sb db` copies `a[sb+k]` to `a[db+k]` for `k < cnt` when the
two ranges are disjoint; `fillWords a idx cnt db v` writes the literal `v` over
`a[db+k]`, `k < cnt`. All four quantities are runtime registers.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mathproof.Problem18PairBoundaryOddTools20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18IMPFieldLayout20261001
open Mathproof.Problem18PairBoundaryCopy20261004 (segBody segCopy getD_set_self getD_set_ne)

/-- Generic same-array segment copy between disjoint ranges. -/
theorem segCopySame_run {a idx cnt sb db : String}
    (hic : idx≠cnt) (his : idx≠sb) (hid : idx≠db)
    {B n sourceBase targetBase : Nat} (sigma : Env)
    (hn : n<B) (hcount : sigma.vars cnt=n)
    (hsource : sigma.vars sb=sourceBase)
    (htarget : sigma.vars db=targetBase)
    (hsourceB : sourceBase+n<B) (htargetB : targetBase+n<B)
    (hfitSource : sourceBase+n≤(sigma.arrs a).length)
    (hfitTarget : targetBase+n≤(sigma.arrs a).length)
    (hdisj : sourceBase+n ≤ targetBase ∨ targetBase+n ≤ sourceBase)
    (hword : ∀k<n,(sigma.arrs a).getD (sourceBase+k) 0<B) :
    ∃tau,Run B (segCopy a a idx cnt sb db) sigma tau (20*n+6) ∧
      (∀k<n,(tau.arrs a).getD (targetBase+k) 0=
        (sigma.arrs a).getD (sourceBase+k) 0) ∧
      (∀k,(k<targetBase ∨ targetBase+n≤k) →
        (tau.arrs a).getD k 0=(sigma.arrs a).getD k 0) ∧
      (∀b,b≠a→ tau.arrs b=sigma.arrs b) ∧
      ((tau.arrs a).length=(sigma.arrs a).length) ∧
      (∀x,x≠idx→ tau.vars x=sigma.vars x) ∧
      tau.inp=sigma.inp ∧ tau.out=sigma.out := by
  let I : Env→ Prop:=fun rho=>rho.vars idx≤n ∧ rho.vars cnt=n ∧
    rho.vars sb=sourceBase ∧ rho.vars db=targetBase ∧
    (∀b,b≠a→  rho.arrs b=sigma.arrs b) ∧
    (rho.arrs a).length=(sigma.arrs a).length ∧
    (∀k< rho.vars idx,
      (rho.arrs a).getD (targetBase+k) 0=
        (sigma.arrs a).getD (sourceBase+k) 0) ∧
    (∀k,(k<targetBase ∨ targetBase+rho.vars idx≤k)→
      (rho.arrs a).getD k 0=(sigma.arrs a).getD k 0) ∧
    (∀x,x≠idx→  rho.vars x=sigma.vars x) ∧ rho.inp=sigma.inp ∧ rho.out=sigma.out
  let V : Env→ Nat:=fun rho=>n-rho.vars idx
  have hdef : ∀rho,I rho →
      ∃v,(Cond.lt (.var idx) (.var cnt)).evalB B rho=some v := by
    intro rho h
    exact evalB_condLt_vars (by have:=h.1;omega) (by rw [h.2.1];exact hn)
  have hstep : ∀rho,I rho →
      (Cond.lt (.var idx) (.var cnt)).evalB B rho=some true →
      ∃tau,Run B (segBody a a idx sb db) rho tau 12 ∧ I tau ∧ V tau<V rho := by
    intro rho h hc
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩:=h
    have htest:=evalB_condLt
      (evalB_var (by omega : rho.vars idx<B))
      (evalB_var (by rw [h2];exact hn : rho.vars cnt<B))
    rw [hc,h2] at htest
    have hi : rho.vars idx<n:=by simpa using htest.symm
    let sourceAddress:=sourceBase+rho.vars idx
    let targetAddress:=targetBase+rho.vars idx
    let value:Nat:=(sigma.arrs a).getD sourceAddress 0
    have hv:value<B:=hword _ hi
    have hsa : (Expr.bin .add (.var sb) (.var idx)).evalB B rho=
        some sourceAddress := by
      apply evalB_bin
      · simpa [h3] using (evalB_var (by omega : rho.vars sb<B))
      · exact evalB_var (by omega)
      · dsimp [sourceAddress];omega
    have hta : (Expr.bin .add (.var db) (.var idx)).evalB B rho=
        some targetAddress := by
      apply evalB_bin
      · simpa [h4] using (evalB_var (by omega : rho.vars db<B))
      · exact evalB_var (by omega)
      · dsimp [targetAddress];omega
    have hget : (rho.arrs a)[sourceAddress]?=some value := by
      have hs : sourceAddress<(rho.arrs a).length := by
        rw [h6];dsimp [sourceAddress];omega
      have hsv : (rho.arrs a).getD sourceAddress 0=value :=
        h8 _ (by rcases hdisj with hd|hd <;> dsimp [sourceAddress] <;> omega)
      rw [← hsv]
      simp [List.getD,List.getElem?_eq_getElem hs]
    have hread : (Expr.get a
        (.bin .add (.var sb) (.var idx))).evalB B rho=some value :=
      evalB_get hsa hget hv
    have hr1:=Run.store (a:=a) hta hread
      (by rw [h6];change targetBase+rho.vars idx < _;omega)
    let rho1:=rho.setArr a targetAddress value
    let tau:=rho1.setVar idx (rho.vars idx+1)
    have hinc : (Expr.bin .add (.var idx) (.lit 1)).evalB B rho1=
        some (rho.vars idx+1) :=
      evalB_bin (evalB_var (by change rho.vars idx<B;omega))
        (evalB_lit (by omega)) (by change rho.vars idx+1<B;omega)
    have htv : tau.vars idx=rho.vars idx+1 := by simp [tau]
    refine ⟨tau,?_,?_,?_⟩
    · simpa only [segBody,rho1,tau,Expr.size,Nat.reduceAdd] using
        hr1.seq (Run.assign (x:=idx) hinc)
    · refine ⟨by rw [htv];omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · simpa [tau,rho1,Ne.symm hic] using h2
      · simpa [tau,rho1,Ne.symm his] using h3
      · simpa [tau,rho1,Ne.symm hid] using h4
      · intro b hb
        simp only [tau,rho1,arrs_setVar,arrs_setArr,if_neg hb]
        exact h5 b hb
      · simpa [tau,rho1] using h6
      · intro k hk
        rw [htv] at hk
        by_cases heq:k=rho.vars idx
        · subst k
          simp only [tau,rho1,arrs_setVar,arrs_setArr,if_pos rfl,ite_true]
          rw [getD_set_self (by rw [h6];omega)]
        · rw [show (tau.arrs a).getD (targetBase+k) 0=
              (rho.arrs a).getD (targetBase+k) 0 by
            simp only [tau,rho1,arrs_setVar,arrs_setArr,if_pos rfl,ite_true]
            rw [getD_set_ne (by dsimp [targetAddress];omega)]]
          exact h7 k (by omega)
      · intro k hk
        rw [htv] at hk
        have hne:targetAddress≠k:=by
          rcases hk with hk|hk <;> dsimp [targetAddress] <;> omega
        rw [show (tau.arrs a).getD k 0=
              (rho.arrs a).getD k 0 by
            simp only [tau,rho1,arrs_setVar,arrs_setArr,if_pos rfl,ite_true]
            rw [getD_set_ne hne]]
        apply h8
        rcases hk with hk|hk
        · exact Or.inl hk
        · exact Or.inr (by omega)
      · intro x hx
        simp only [tau,rho1,vars_setVar,if_neg hx,vars_setArr]
        exact h9 x hx
      · simpa [tau,rho1] using h10
      · simpa [tau,rho1] using h11
    · show n-tau.vars idx<n-rho.vars idx
      rw [htv];omega
  have hI : I (sigma.setVar idx 0) := by
    refine ⟨by simp,?_,?_,?_,fun _ _=>rfl,rfl,by simp,fun _ _=>rfl,?_,rfl,rfl⟩
    · simpa [Ne.symm hic] using hcount
    · simpa [Ne.symm his] using hsource
    · simpa [Ne.symm hid] using htarget
    · intro x hx;simp [hx]
  obtain ⟨tau,hr,hτ,hfalse⟩:=Run.while_count I V 12 hdef hstep hI
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩:=hτ
  have ht:=evalB_condLt
    (evalB_var (by omega : tau.vars idx<B))
    (evalB_var (by rw [h2];exact hn : tau.vars cnt<B))
  rw [hfalse,h2] at ht
  have hi:tau.vars idx=n:=by
    have hh:¬tau.vars idx<n:=by simpa using ht.symm
    omega
  have hrun:Run B (segCopy a a idx cnt sb db) sigma tau (20*n+6) := by
    have hh:=(Run.assign (σ:=sigma) (x:=idx)
      (evalB_lit (by omega : 0<B))).seq hr
    apply hh.mono
    simp only [V,vars_setVar,if_pos rfl,ite_true,Cond.size,Expr.size]
    omega
  refine ⟨tau,hrun,?_,?_,h5,h6,h9,h10,h11⟩
  · intro k hk
    exact h7 k (by omega)
  · intro k hk
    exact h8 k (by rw [hi];exact hk)

def fillBody (a idx db : String) (v : Nat) : Com :=
  .seq (.store a (.bin .add (.var db) (.var idx)) (.lit v))
    (.assign idx (.bin .add (.var idx) (.lit 1)))

def fillWords (a idx cnt db : String) (v : Nat) : Com :=
  .seq (.assign idx (.lit 0))
    (.while (.lt (.var idx) (.var cnt)) (fillBody a idx db v))

/-- Fill `n` words with the literal `v`. -/
theorem fillWords_run {a idx cnt db : String} (hic : idx≠cnt) (hid : idx≠db)
    {B n targetBase v : Nat} (sigma : Env)
    (hn : n<B) (hvB : v<B) (hcount : sigma.vars cnt=n)
    (htarget : sigma.vars db=targetBase) (htargetB : targetBase+n<B)
    (hfitTarget : targetBase+n≤(sigma.arrs a).length) :
    ∃tau,Run B (fillWords a idx cnt db v) sigma tau (20*n+6) ∧
      (∀k<n,(tau.arrs a).getD (targetBase+k) 0=v) ∧
      (∀k,(k<targetBase ∨ targetBase+n≤k) →
        (tau.arrs a).getD k 0=(sigma.arrs a).getD k 0) ∧
      (∀b,b≠a→ tau.arrs b=sigma.arrs b) ∧
      ((tau.arrs a).length=(sigma.arrs a).length) ∧
      (∀x,x≠idx→ tau.vars x=sigma.vars x) ∧
      tau.inp=sigma.inp ∧ tau.out=sigma.out := by
  let I : Env→ Prop:=fun rho=>rho.vars idx≤n ∧ rho.vars cnt=n ∧ rho.vars db=targetBase ∧
    (∀b,b≠a→  rho.arrs b=sigma.arrs b) ∧
    (rho.arrs a).length=(sigma.arrs a).length ∧
    (∀k< rho.vars idx,(rho.arrs a).getD (targetBase+k) 0=v) ∧
    (∀k,(k<targetBase ∨ targetBase+rho.vars idx≤k)→
      (rho.arrs a).getD k 0=(sigma.arrs a).getD k 0) ∧
    (∀x,x≠idx→  rho.vars x=sigma.vars x) ∧ rho.inp=sigma.inp ∧ rho.out=sigma.out
  let V : Env→ Nat:=fun rho=>n-rho.vars idx
  have hdef : ∀rho,I rho →
      ∃w,(Cond.lt (.var idx) (.var cnt)).evalB B rho=some w := by
    intro rho h
    exact evalB_condLt_vars (by have:=h.1;omega) (by rw [h.2.1];exact hn)
  have hstep : ∀rho,I rho →
      (Cond.lt (.var idx) (.var cnt)).evalB B rho=some true →
      ∃tau,Run B (fillBody a idx db v) rho tau 12 ∧ I tau ∧ V tau<V rho := by
    intro rho h hc
    obtain ⟨h1,h2,h4,h5,h6,h7,h8,h9,h10,h11⟩:=h
    have htest:=evalB_condLt
      (evalB_var (by omega : rho.vars idx<B))
      (evalB_var (by rw [h2];exact hn : rho.vars cnt<B))
    rw [hc,h2] at htest
    have hi : rho.vars idx<n:=by simpa using htest.symm
    let targetAddress:=targetBase+rho.vars idx
    have hta : (Expr.bin .add (.var db) (.var idx)).evalB B rho=
        some targetAddress := by
      apply evalB_bin
      · simpa [h4] using (evalB_var (by omega : rho.vars db<B))
      · exact evalB_var (by omega)
      · dsimp [targetAddress];omega
    have hr1:=Run.store (a:=a) hta (evalB_lit (σ:=rho) hvB)
      (by rw [h6];change targetBase+rho.vars idx < _;omega)
    let rho1:=rho.setArr a targetAddress v
    let tau:=rho1.setVar idx (rho.vars idx+1)
    have hinc : (Expr.bin .add (.var idx) (.lit 1)).evalB B rho1=
        some (rho.vars idx+1) :=
      evalB_bin (evalB_var (by change rho.vars idx<B;omega))
        (evalB_lit (by omega)) (by change rho.vars idx+1<B;omega)
    have htv : tau.vars idx=rho.vars idx+1 := by simp [tau]
    refine ⟨tau,?_,?_,?_⟩
    · have hh : Run B (fillBody a idx db v) rho tau 9 := by
        simpa only [fillBody,rho1,tau,Expr.size,Nat.reduceAdd] using
          hr1.seq (Run.assign (x:=idx) hinc)
      exact hh.mono (by omega)
    · refine ⟨by rw [htv];omega,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · simpa [tau,rho1,Ne.symm hic] using h2
      · simpa [tau,rho1,Ne.symm hid] using h4
      · intro b hb
        simp only [tau,rho1,arrs_setVar,arrs_setArr,if_neg hb]
        exact h5 b hb
      · simpa [tau,rho1] using h6
      · intro k hk
        rw [htv] at hk
        by_cases heq:k=rho.vars idx
        · subst k
          simp only [tau,rho1,arrs_setVar,arrs_setArr,if_pos rfl,ite_true]
          rw [getD_set_self (by rw [h6];omega)]
        · rw [show (tau.arrs a).getD (targetBase+k) 0=
              (rho.arrs a).getD (targetBase+k) 0 by
            simp only [tau,rho1,arrs_setVar,arrs_setArr,if_pos rfl,ite_true]
            rw [getD_set_ne (by dsimp [targetAddress];omega)]]
          exact h7 k (by omega)
      · intro k hk
        rw [htv] at hk
        have hne:targetAddress≠k:=by
          rcases hk with hk|hk <;> dsimp [targetAddress] <;> omega
        rw [show (tau.arrs a).getD k 0=
              (rho.arrs a).getD k 0 by
            simp only [tau,rho1,arrs_setVar,arrs_setArr,if_pos rfl,ite_true]
            rw [getD_set_ne hne]]
        apply h8
        rcases hk with hk|hk
        · exact Or.inl hk
        · exact Or.inr (by omega)
      · intro x hx
        simp only [tau,rho1,vars_setVar,if_neg hx,vars_setArr]
        exact h9 x hx
      · simpa [tau,rho1] using h10
      · simpa [tau,rho1] using h11
    · show n-tau.vars idx<n-rho.vars idx
      rw [htv];omega
  have hI : I (sigma.setVar idx 0) := by
    refine ⟨by simp,?_,?_,fun _ _=>rfl,rfl,by simp,fun _ _=>rfl,?_,rfl,rfl⟩
    · simpa [Ne.symm hic] using hcount
    · simpa [Ne.symm hid] using htarget
    · intro x hx;simp [hx]
  obtain ⟨tau,hr,hτ,hfalse⟩:=Run.while_count I V 12 hdef hstep hI
  obtain ⟨h1,h2,h4,h5,h6,h7,h8,h9,h10,h11⟩:=hτ
  have ht:=evalB_condLt
    (evalB_var (by omega : tau.vars idx<B))
    (evalB_var (by rw [h2];exact hn : tau.vars cnt<B))
  rw [hfalse,h2] at ht
  have hi:tau.vars idx=n:=by
    have hh:¬tau.vars idx<n:=by simpa using ht.symm
    omega
  have hrun:Run B (fillWords a idx cnt db v) sigma tau (20*n+6) := by
    have hh:=(Run.assign (σ:=sigma) (x:=idx)
      (evalB_lit (by omega : 0<B))).seq hr
    apply hh.mono
    simp only [V,vars_setVar,if_pos rfl,ite_true,Cond.size,Expr.size]
    omega
  refine ⟨tau,hrun,?_,?_,h5,h6,h9,h10,h11⟩
  · intro k hk
    exact h7 k (by omega)
  · intro k hk
    exact h8 k (by rw [hi];exact hk)

end Mathproof.Problem18PairBoundaryOddTools20261004
end

