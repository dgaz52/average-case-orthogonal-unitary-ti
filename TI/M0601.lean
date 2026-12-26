/-
Copyright (c) 2026 David Ganz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported to the module system in 2026. For third-party work see NOTICE.
-/
module
public import TI.M0501
public import TI.M0821

import all Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Defs

@[expose] public section
set_option linter.all false

-- Module 723/1686: Mathproof.Meta.Problem18FiniteRecordAdapter20260929
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
A narrow executable adapter for the seven finite tensor basis-record fields.
It takes the already defined covariant matrices and column Gram matrix as
inputs. The original project's source, SHA-256
f82e7184a06949d1d219d2d72a43dabf27b17ce42da645d57aee936b6cc4c4ea,
defines the product basis at lines 4723–4728 and tensor record at 5063–5084.
This module transcribes those finite record formulas without importing that
resource-heavy historical artifact. It does not assert equivalence with its
separate declarations or polynomial running time.
-/

namespace Problem18FiniteRecordAdapter20260929



variable {K t u : Type*} [Field K] [Fintype K] [DecidableEq K]
variable [Fintype t] [DecidableEq t] [Fintype u] [DecidableEq u]
variable {n : ℕ}

@[ext]
structure FiniteTensorRecordData (K : Type*) [Field K] (n : ℕ) (t u : Type*) where
  leftIdentity : t →₀ K
  leftMultiplication : t → t → t →₀ K
  leftMarked : Fin n → t →₀ K
  rightIdentity : u →₀ K
  rightMultiplication : u → u → u →₀ K
  rightMarked : Fin n → u →₀ K
  columnCoordinates : (t × u) →₀ K

end Problem18FiniteRecordAdapter20260929
end

-- Module 724/1686: Mathproof.Meta.Problem18EliminationRecord20260929
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Problem18EliminationRecord20260929
open Problem18ArrayElimination20260929 Problem18EliminationCoordinates20260929
open Problem18FiniteRecordAdapter20260929
variable {K M t : Type*} [Field K] [DecidableEq K]
  [AddCommGroup M] [Module K M] {N m : ℕ}

/-- An explicit finite coordinate encoding avoids any enumeration of K. -/
def coordinateFunction (E : M ≃ₗ[K] (Fin N → K)) (e : Fin m ≃ t)
    (v : t → M) (x : M) : t → K :=
  let a := coordinates (fun j => E (v (e j))) (E x)
  fun j => read a (e.symm j)

variable [Fintype t] [DecidableEq t]

/-- Row-major scalar encoding of a matrix, with explicit index enumerations. -/
def matrixEncoding {a b : Type*} {r s : ℕ} (ea : Fin r ≃ a) (eb : Fin s ≃ b) :
    Matrix a b K ≃ₗ[K] (Fin (r * s) → K) where
  toFun A k := A (ea (finProdFinEquiv.symm k).1) (eb (finProdFinEquiv.symm k).2)
  invFun x i j := x (finProdFinEquiv (ea.symm i, eb.symm j))
  left_inv A := by ext i j; simp
  right_inv x := by
    funext k
    simp only [Equiv.symm_apply_apply]
    exact congrArg x (finProdFinEquiv.apply_symm_apply k)
  map_add' A B := rfl
  map_smul' c A := rfl

variable {u : Type*} [Fintype u] [DecidableEq u] {l n : ℕ}

variable [Fintype K]

end Problem18EliminationRecord20260929
end

-- Module 725/1686: Mathproof.Meta.Problem18ComputableWordCore20260929
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
A finite-field executable replacement for the transcribed historical greedy word selector.
The coefficient enumeration is finite but exponential; this module makes no
polynomial-time claim.
-/

namespace Problem18ComputableWordCore20260929

/-!
Provenance: the five abstract definitions below are transcribed from
Mathproof.Meta.FiniteFieldOrthogonalUnitaryTI.lean, SHA-256
f82e7184a06949d1d219d2d72a43dabf27b17ce42da645d57aee936b6cc4c4ea,
lines 5221–5223, 5541–5550, 5671–5672, and 5694–5696.
This module does not import that large historical artifact; its theorems
refer to these transcribed declarations, not to the original constants.
-/

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {m n : ℕ}

section HistoricalCore
variable {i t : Type*} [Fintype i] [DecidableEq i]

def matrixWord (S : t → Matrix i i K) : List t → Matrix i i K
  | [] => 1
  | a :: w => S a * matrixWord S w

def selectedWordSpan (S : t → Matrix i i K) (ws : List (List t)) :
    Submodule K (Matrix i i K) :=
  Submodule.span K (matrixWord S '' {w | w ∈ ws})

noncomputable def selectWords (S : t → Matrix i i K)
    (chosen : List (List t)) : List (List t) → List (List t) := by
  classical
  exact fun candidates => candidates.foldl (fun ws w =>
    if matrixWord S w ∈ selectedWordSpan S ws then ws else w :: ws) chosen
end HistoricalCore

def generatorWordCandidates (ws : List (List (Fin m))) : List (List (Fin m)) :=
  ws.flatMap (fun w => List.ofFn (fun a : Fin m => a :: w))

section SearchRounds
variable {i : Type*} [Fintype i] [DecidableEq i]

noncomputable def wordBasisSearch (S : Fin m → Matrix i i K) :
    ℕ → List (List (Fin m))
  | 0 => selectWords S [] [[]]
  | k + 1 =>
      selectWords S (wordBasisSearch S k)
        (generatorWordCandidates (wordBasisSearch S k))
end SearchRounds

end Problem18ComputableWordCore20260929
end

-- Module 810/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudePolyExprCom20261001
section
/-!
# Field-independent compilation of integer polynomial expressions over slots

`polyExprCom M q ci X O T e` evaluates `e : PolyExpr (Fin c) ℤ` on the data slots
`xv + i` (`X ↦ xv`) into the output slot `ov` (`O ↦ ov`), using the scratch slots
`tv + j`, `j < polyDepth e` (`T ↦ tv`).  The program does not depend on the field
presentation: an integer constant `c` is reduced modulo the register `p` at run time
(`resExpr`).  Claude lane, 2026-10-02.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 40000

namespace Mathproof.Problem18ClaudePolyExprCom20261001

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18IMPFieldPresentation20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeFieldMacros20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ClaudeIMPAxpy20261001
open Mathproof.Problem18ClaudeIMPConst20261001

variable {K : Type} [Field K] [Fintype K] {F : FieldPresentation K} {r : FieldNames}

/-! ## Loading a run-time constant -/

/-- Write the value of the expression `V` (a residue `< p`) into slot `S`. -/
def constLoadE (r : FieldNames) (q : RNames) (ci : String) (S V : Expr) : Com :=
  .seq (.assign ci (.lit 0))
    (.seq (.while (.lt (.var ci) (.var r.e)) (constBody r q ci S))
      (.store r.mem (addr r q.WS S) V))

def constCostE (S V : Expr) (e : ℕ) : ℕ := 2 + (4 + (S.size + 12)) * e + 4 + (S.size + 5 + V.size)

/-- **Loading a run-time constant.** -/
theorem constE_run (q : RNames) (ci : String) (hciS : ci ∉ regNames r) (hciW : ci ≠ q.WS)
    (l : List String) (hl : ∀ x ∈ l, x ≠ ci) (S : Expr) (hSp : VarsIn l S)
    {B Sn : ℕ} {σ : Env} (hS : Slots F r q.WS Sn B σ) {sv v : ℕ}
    (hSv : S.evalB B σ = some sv) (hsv : sv < Sn) (V : Expr) (lV : List String)
    (hlV : ∀ x ∈ lV, x ≠ ci) (hVp : VarsIn lV V) (hVv : V.evalB B σ = some v) (hv : v < F.p) :
    ∃ τ, Run B (constLoadE r q ci S V) σ τ (constCostE S V F.e) ∧ Slots F r q.WS Sn B τ ∧
      val F r q.WS τ sv = (v : K) ∧ (∀ s < Sn, s ≠ sv → val F r q.WS τ s = val F r q.WS σ s) ∧
      (∀ x, x ≠ ci → τ.vars x = σ.vars x) ∧ (∀ a, a ≠ r.mem → τ.arrs a = σ.arrs a) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  classical
  have hb := hS.base
  have heB := e_lt F r hb
  have hSB := hS.slots_word
  have hlenB := hb.memory_word
  have hfit := hS.fit
  set W := σ.vars q.WS with hWdef
  set len := (σ.arrs r.mem).length with hlen
  set base := W + sv * F.e with hbase
  have hsv' : sv * F.e + F.e ≤ Sn * F.e := by
    have := Nat.mul_le_mul_right F.e (Nat.succ_le_of_lt hsv); rw [Nat.succ_mul] at this; exact this
  have hbl : base + F.e ≤ len := by omega
  have hce : ci ≠ r.e := fun h => hciS (h ▸ by simp [regNames, scalarNames])
  have hcp : ci ≠ r.p := fun h => hciS (h ▸ by simp [regNames, scalarNames])
  have hcm : ci ≠ r.modBase := fun h => hciS (h ▸ by simp [regNames, scalarNames])
  have hcx : ci ≠ r.exp := fun h => hciS (h ▸ by simp [regNames, scalarNames])
  have hmS : r.mem ≠ r.scratch := hb.names.2
  let I : Env → Prop := fun τ =>
    τ.vars ci ≤ F.e ∧ (∀ x, x ≠ ci → τ.vars x = σ.vars x) ∧ (τ.arrs r.mem).length = len ∧
    (∀ j, (τ.arrs r.mem).getD j 0 =
      if base ≤ j ∧ j < base + τ.vars ci then 0 else (σ.arrs r.mem).getD j 0) ∧
    (∀ a, a ≠ r.mem → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧ τ.out = σ.out
  have hI0 : I (σ.setVar ci 0) := by
    refine ⟨by simp, fun x hx => by simp [hx], by simp [len], fun j => by simp, fun a _ => rfl,
      rfl, rfl⟩
  have heτ : ∀ τ, I τ → τ.vars r.e = F.e := fun τ hτ => by
    rw [hτ.2.1 r.e (Ne.symm hce)]; exact hb.degree
  have hWτ : ∀ τ, I τ → τ.vars q.WS = W := fun τ hτ => hτ.2.1 q.WS (Ne.symm hciW)
  have hSτ : ∀ τ, I τ → S.evalB B τ = some sv := fun τ hτ => by
    rw [evalB_congr_varsIn (fun x hx => hτ.2.1 x (hl x hx)) S hSp]; exact hSv
  have hdef : ∀ τ, I τ → ∃ b, (Cond.lt (.var ci) (.var r.e)).evalB B τ = some b := by
    intro τ hτ
    exact evalB_condLt_vars (by have := hτ.1; omega) (by rw [heτ τ hτ]; exact heB)
  have hstep : ∀ τ, I τ → (Cond.lt (.var ci) (.var r.e)).evalB B τ = some true →
      ∃ τ', Run B (constBody r q ci S) τ τ' (S.size + 12) ∧ I τ' ∧
        F.e - τ'.vars ci < F.e - τ.vars ci := by
    intro τ hτ hc
    have he' := heτ τ hτ
    obtain ⟨hcle, hregs, hlenτ, hcells, harr, hinp, hout⟩ := hτ
    have hilt : τ.vars ci < F.e := by
      rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by rw [he']; exact heB))] at hc
      simp only [Option.some.injEq, decide_eq_true_eq] at hc
      rw [he'] at hc; exact hc
    have hA := evalB_addr_reg (F := F) (r := r) q (hregs q.WS (Ne.symm hciW)) he'
      (hSτ τ ⟨hcle, hregs, hlenτ, hcells, harr, hinp, hout⟩) (by omega) heB
    have hidx : (plus (addr r q.WS S) (.var ci)).evalB B τ = some (base + τ.vars ci) :=
      evalB_plus_var hA rfl (by omega)
    have hst := Run.store (a := r.mem) hidx (evalB_lit (σ := τ) (B := B) (by omega : 0 < B))
      (by rw [hlenτ]; omega)
    set τ1 := τ.setArr r.mem (base + τ.vars ci) 0 with hτ1
    have hinc : (plus (.var ci) (.lit 1)).evalB B τ1 = some (τ.vars ci + 1) := by
      unfold plus
      exact evalB_bin (evalB_var (σ := τ1) (by simp only [hτ1, vars_setArr]; omega))
        (evalB_lit (by omega)) (by change τ1.vars ci + 1 < B; simp only [hτ1, vars_setArr]; omega)
    refine ⟨τ1.setVar ci (τ.vars ci + 1), ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · refine (hst.seq (Run.assign hinc)).mono ?_
      have e1 : (plus (addr r q.WS S) (Expr.var ci)).size = S.size + 6 := by
        simp only [plus, addr, Expr.size]; omega
      have e2 : (plus (Expr.var ci) (Expr.lit 1)).size = 3 := rfl
      rw [e1, e2]; simp only [Expr.size]; omega
    · simp only [vars_setVar, if_true]; omega
    · intro x hx
      simp only [vars_setVar, if_neg hx, hτ1, vars_setArr]
      exact hregs x hx
    · simp only [arrs_setVar, hτ1, arrs_setArr, if_true, List.length_set]; exact hlenτ
    · intro j
      simp only [arrs_setVar, hτ1, arrs_setArr, if_true, vars_setVar, eq_self_iff_true]
      rw [getD_set, hcells j]
      by_cases hj : j = base + τ.vars ci
      · simp [hj, hlenτ]; omega
      · have : ¬ (j = base + τ.vars ci ∧ base + τ.vars ci < (τ.arrs r.mem).length) :=
          fun h => hj h.1
        rw [if_neg this]
        by_cases hr : base ≤ j ∧ j < base + τ.vars ci
        · rw [if_pos hr, if_pos ⟨hr.1, by omega⟩]
        · rw [if_neg hr, if_neg (by omega)]
    · intro a ha
      simp only [arrs_setVar, hτ1, arrs_setArr, if_neg ha]; exact harr a ha
    · simp only [inp_setVar, hτ1, inp_setArr]; exact hinp
    · simp only [out_setVar, hτ1, out_setArr]; exact hout
    · simp only [vars_setVar, if_true]; omega
  obtain ⟨τw, hrw, hIw, hcw⟩ := Run.while_count I (fun τ => F.e - τ.vars ci) (S.size + 12) hdef
    hstep hI0
  have he' := heτ τw hIw
  obtain ⟨hcle, hregs, hlenτ, hcells, harr, hinp, hout⟩ := hIw
  have hceq : τw.vars ci = F.e := by
    rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by rw [he']; exact heB))] at hcw
    simp only [Option.some.injEq, decide_eq_false_iff_not, not_lt] at hcw
    rw [he'] at hcw; omega
  have hAw := evalB_addr_reg (F := F) (r := r) q (hregs q.WS (Ne.symm hciW)) he'
    (hSτ τw ⟨hcle, hregs, hlenτ, hcells, harr, hinp, hout⟩) (by omega) heB
  have hVw : V.evalB B τw = some v := by
    rw [evalB_congr_varsIn (fun x hx => hregs x (hlV x hx)) V hVp]; exact hVv
  have hfin := Run.store (a := r.mem) hAw hVw (by rw [hlenτ]; have := F.degree_pos; omega)
  set τf := τw.setArr r.mem base v with hτf
  have hcellsf : ∀ j, (τf.arrs r.mem).getD j 0 =
      if j = base then v else if base ≤ j ∧ j < base + F.e then 0 else (σ.arrs r.mem).getD j 0 := by
    intro j
    simp only [hτf, arrs_setArr, if_true]
    rw [getD_set, hcells j, hceq]
    by_cases hj : j = base
    · have := F.degree_pos; simp [hj, hlenτ]; omega
    · simp [hj]
  have hlenf : (τf.arrs r.mem).length = len := by
    simp only [hτf, arrs_setArr, if_true, List.length_set]; exact hlenτ
  have hregsf : ∀ x, x ≠ ci → τf.vars x = σ.vars x := fun x hx => by
    simp only [hτf, vars_setArr]; exact hregs x hx
  have harrf : ∀ a, a ≠ r.mem → τf.arrs a = σ.arrs a := fun a ha => by
    simp only [hτf, arrs_setArr, if_neg ha]; exact harr a ha
  have hWf : τf.vars q.WS = W := hregsf q.WS (Ne.symm hciW)
  -- slices
  have hslice_other : ∀ s < Sn, s ≠ sv →
      slice F τf r (W + s * F.e) = slice F σ r (W + s * F.e) := by
    intro s hs hne
    funext i
    simp only [slice]
    rw [hcellsf]
    have hi := i.isLt
    have hs' : s * F.e + F.e ≤ Sn * F.e := by
      have := Nat.mul_le_mul_right F.e (Nat.succ_le_of_lt hs); rw [Nat.succ_mul] at this; exact this
    rcases slot_disjoint hne W (e := F.e) with h | h
    · rw [if_neg (by omega), if_neg (by omega)]
    · rw [if_neg (by omega), if_neg (by omega)]
  have hslice_sv : slice F τf r base = fun i => if i.val = 0 then v else 0 := by
    funext i
    simp only [slice]
    rw [hcellsf]
    by_cases hi : i.val = 0
    · simp [hi]
    · rw [if_neg (by omega), if_pos ⟨by omega, by have := i.isLt; omega⟩, if_neg hi]
  have hmodv : ∀ i : Fin F.e, (τf.arrs r.mem).getD (σ.vars r.modBase + i.val) 0 =
      (σ.arrs r.mem).getD (σ.vars r.modBase + i.val) 0 := by
    intro i
    rw [hcellsf]
    have hi := i.isLt
    rcases hS.modulus_apart with h | h
    · rw [if_neg (by omega), if_neg (by omega)]
    · rw [if_neg (by omega), if_neg (by omega)]
  refine ⟨τf, ?_, ⟨⟨hb.names, ?_, ?_, hb.arithmetic_word, hb.inverse_word, ?_, ?_, ?_, ?_, ?_, ?_, hb.priv⟩,
    hS.ws_reg, ?_, ?_, ?_, hSB⟩, ?_, ?_, hregsf, harrf, ?_, ?_⟩
  · refine ((Run.assign (x := ci) (evalB_lit (σ := σ) (B := B) (by omega : 0 < B))).seq
      (hrw.seq hfin)).mono ?_
    simp only [vars_setVar, eq_self_iff_true, if_true, ite_true, Nat.sub_zero]
    have e1 : (addr r q.WS S).size = S.size + 4 := addr_size r q.WS S
    have e2 : (Cond.lt (Expr.var ci) (Expr.var r.e)).size = 3 := rfl
    rw [e1, e2]; simp only [Expr.size]; unfold constCostE; ring_nf; try omega
  · rw [hregsf r.e (Ne.symm hce)]; exact hb.degree
  · rw [hregsf r.p (Ne.symm hcp)]; exact hb.prime
  · rw [hlenf]; exact hlenB
  · rw [harrf r.scratch (Ne.symm hmS)]; exact hb.scratch_word
  · rw [harrf r.scratch (Ne.symm hmS)]; exact hb.scratch_fit
  · rw [hlenf, hregsf r.modBase (Ne.symm hcm)]; exact hb.modulus_fit
  · intro i; rw [hregsf r.modBase (Ne.symm hcm), hmodv]; exact hb.modulus_value i
  · rw [hregsf r.exp (Ne.symm hcx)]; exact hb.exp_word
  · rw [hWf, hlenf]; exact hfit
  · rw [hWf, hregsf r.modBase (Ne.symm hcm)]; exact hS.modulus_apart
  · intro s hs
    rw [hWf]
    by_cases hss : s = sv
    · rw [hss, hslice_sv]
      intro i
      by_cases hi : i.val = 0
      · simp only [hi, if_true]; exact hv
      · simp only [hi, if_false]; exact F.prime.pos
    · rw [hslice_other s hs hss]; exact hS.canon s hs
  · unfold val; rw [hWf, hslice_sv]; exact decode_const v
  · intro s hs hne; unfold val; rw [hWf, hslice_other s hs hne]
  · simp only [hτf, inp_setArr]; exact hinp
  · simp only [hτf, out_setArr]; exact hout

/-! ## Run-time residues of integer constants -/

/-- `A mod P` from division and truncated subtraction. -/
def modE (A P : Expr) : Expr := .bin .sub A (.bin .mul (.bin .div A P) P)

/-- The residue of the integer `c` modulo the value of `P`, as an expression. -/
def resExpr (P : Expr) : ℤ → Expr
  | .ofNat n => modE (.lit n) P
  | .negSucc m => modE (.bin .sub P (modE (.lit (m + 1)) P)) P

/-- The value of `resExpr` at modulus `p`. -/
def resVal (p : ℕ) : ℤ → ℕ
  | .ofNat n => n % p
  | .negSucc m => (p - (m + 1) % p) % p

theorem modE_eval {B : ℕ} {σ : Env} {A P : Expr} {a p : ℕ} (hA : A.evalB B σ = some a)
    (hP : P.evalB B σ = some p) (haB : a < B) :
    (modE A P).evalB B σ = some (a % p) := by
  have h1 : (Expr.bin .div A P).evalB B σ = some (a / p) :=
    evalB_bin hA hP (by change a / p < B; exact lt_of_le_of_lt (Nat.div_le_self a p) haB)
  have h2 : (Expr.bin .mul (.bin .div A P) P).evalB B σ = some (a / p * p) :=
    evalB_bin h1 hP (by change a / p * p < B; exact lt_of_le_of_lt (Nat.div_mul_le_self a p) haB)
  have hdm := Nat.div_add_mod a p
  rw [Nat.mul_comm] at hdm
  have h3 := evalB_bin (op := .sub) hA h2 (by change a - a / p * p < B; omega)
  have he : Bop.apply .sub a (a / p * p) = a % p := by change a - a / p * p = a % p; omega
  rw [he] at h3
  exact h3

theorem resExpr_eval {B : ℕ} {σ : Env} {P : Expr} {p : ℕ} (hP : P.evalB B σ = some p)
    (hpB : p < B) (c : ℤ) (hc : c.natAbs < B) :
    (resExpr P c).evalB B σ = some (resVal p c) := by
  cases c with
  | ofNat n =>
    exact modE_eval (evalB_lit (by simpa using hc)) hP (by simpa using hc)
  | negSucc m =>
    have hm : m + 1 < B := by simpa [Int.natAbs_negSucc] using hc
    have h1 := modE_eval (σ := σ) (evalB_lit hm) hP hm
    have h2 : (Expr.bin .sub P (modE (.lit (m + 1)) P)).evalB B σ = some (p - (m + 1) % p) :=
      evalB_bin hP h1 (by change p - (m + 1) % p < B; omega)
    exact modE_eval h2 hP (by omega)

theorem resVal_lt {p : ℕ} (hp : 0 < p) (c : ℤ) : resVal p c < p := by
  cases c with
  | ofNat n => exact Nat.mod_lt _ hp
  | negSucc m => exact Nat.mod_lt _ hp

theorem resVal_cast {L : Type*} [Field L] (p : ℕ) [CharP L p] (hp : 0 < p) (c : ℤ) :
    ((resVal p c : ℕ) : L) = (c : L) := by
  cases c with
  | ofNat n =>
    simp only [resVal, Int.ofNat_eq_natCast, Int.cast_natCast]
    exact (CharP.cast_eq_mod L p n).symm
  | negSucc m =>
    simp only [resVal]
    rw [← CharP.cast_eq_mod L p, Nat.cast_sub (Nat.mod_lt _ hp).le, CharP.cast_eq_zero,
      ← CharP.cast_eq_mod L p, Int.cast_negSucc, zero_sub]

/-- The literal-free residue of every constant: a run-time value `< p` whose cast is `c`. -/
theorem resExpr_spec {B : ℕ} {σ : Env} (r : FieldNames) (hb : Base F r B σ) (c : ℤ)
    (hc : c.natAbs < B) :
    (resExpr (.var r.p) c).evalB B σ = some (resVal F.p c) ∧ resVal F.p c < F.p ∧
      ((resVal F.p c : ℕ) : K) = (c : K) := by
  haveI := F.characteristic
  have hp0 : 0 < F.p := F.prime.pos
  have hpB : F.p < B := by
    have := hb.arithmetic_word; nlinarith
  have hP : (Expr.var r.p).evalB B σ = some F.p := by
    rw [← hb.prime]; exact evalB_var (by rw [hb.prime]; exact hpB)
  exact ⟨resExpr_eval hP hpB c hc, resVal_lt hp0 c, resVal_cast F.p hp0 c⟩

/-! ## The compiler -/

open Mathproof.Problem18BoundedEncoding20260930 (PolyExpr)
open Mathproof.Problem18SpecializationSafeElimination20261001 (interpret)

section Compiler
variable {c : ℕ}

/-- Scratch slots used: one per constant and per operation. -/
def polyDepth : PolyExpr (Fin c) ℤ → ℕ
  | .const _ => 1
  | .var _ => 0
  | .add a b => polyDepth a + polyDepth b + 1
  | .mul a b => polyDepth a + polyDepth b + 1

/-- The largest absolute value of a constant. -/
def constBound : PolyExpr (Fin c) ℤ → ℕ
  | .const z => z.natAbs
  | .var _ => 0
  | .add a b => max (constBound a) (constBound b)
  | .mul a b => max (constBound a) (constBound b)

/-- The slot holding the value of `e`, compiled with scratch offset `k`. -/
def opSlot (xv tv : ℕ) : PolyExpr (Fin c) ℤ → ℕ → ℕ
  | .var i, _ => xv + i.val
  | .const _, k => tv + k
  | .add a b, k => tv + (k + polyDepth a + polyDepth b)
  | .mul a b, k => tv + (k + polyDepth a + polyDepth b)

/-- The slot expression of `opSlot`. -/
def opExpr (X T : Expr) : PolyExpr (Fin c) ℤ → ℕ → Expr
  | .var i, _ => plus X (.lit i.val)
  | .const _, k => plus T (.lit k)
  | .add a b, k => plus T (.lit (k + polyDepth a + polyDepth b))
  | .mul a b, k => plus T (.lit (k + polyDepth a + polyDepth b))

/-- The code computing the operand `e` into `opSlot e k`. -/
def opCode (M : FieldMacros F r) (q : RNames) (ci : String) (X T : Expr) :
    PolyExpr (Fin c) ℤ → ℕ → Com
  | .var _, _ => .skip
  | .const z, k => constLoadE r q ci (plus T (.lit k)) (resExpr (.var r.p) z)
  | .add a b, k => .seq (opCode M q ci X T a k) (.seq (opCode M q ci X T b (k + polyDepth a))
      (mcall r q M.add (opExpr X T a k) (opExpr X T b (k + polyDepth a))
        (plus T (.lit (k + polyDepth a + polyDepth b)))))
  | .mul a b, k => .seq (opCode M q ci X T a k) (.seq (opCode M q ci X T b (k + polyDepth a))
      (mcall r q M.mul (opExpr X T a k) (opExpr X T b (k + polyDepth a))
        (plus T (.lit (k + polyDepth a + polyDepth b)))))

/-- Its cost. -/
def opCost (M : FieldMacros F r) (X T : Expr) : PolyExpr (Fin c) ℤ → ℕ → ℕ
  | .var _, _ => 1
  | .const z, k => constCostE (plus T (.lit k)) (resExpr (.var r.p) z) F.e
  | .add a b, k => opCost M X T a k + (opCost M X T b (k + polyDepth a) +
      (15 + (opExpr X T a k).size + (opExpr X T b (k + polyDepth a)).size +
        (plus T (.lit (k + polyDepth a + polyDepth b))).size + M.costPoint))
  | .mul a b, k => opCost M X T a k + (opCost M X T b (k + polyDepth a) +
      (15 + (opExpr X T a k).size + (opExpr X T b (k + polyDepth a)).size +
        (plus T (.lit (k + polyDepth a + polyDepth b))).size + M.costMul))

theorem opSlot_cases (xv tv : ℕ) (e : PolyExpr (Fin c) ℤ) (k : ℕ) :
    (∃ i : Fin c, opSlot xv tv e k = xv + i.val) ∨
      (tv + k ≤ opSlot xv tv e k ∧ opSlot xv tv e k < tv + k + polyDepth e) := by
  cases e with
  | var i => exact Or.inl ⟨i, rfl⟩
  | const z => right; simp only [opSlot, polyDepth]; omega
  | add a b => right; simp only [opSlot, polyDepth]; omega
  | mul a b => right; simp only [opSlot, polyDepth]; omega

theorem opExpr_varsIn {X T : Expr} {l : List String} (hX : VarsIn l X) (hT : VarsIn l T)
    (e : PolyExpr (Fin c) ℤ) (k : ℕ) : VarsIn l (opExpr X T e k) := by
  cases e <;> exact ⟨by assumption, trivial⟩

theorem plus_lit_eval {B : ℕ} {σ : Env} {X : Expr} {xv i : ℕ} (hX : X.evalB B σ = some xv)
    (h : xv + i < B) : (plus X (.lit i)).evalB B σ = some (xv + i) :=
  evalB_bin hX (evalB_lit (by omega)) h

theorem opExpr_eval {B : ℕ} {σ : Env} {X T : Expr} {xv tv : ℕ} (hX : X.evalB B σ = some xv)
    (hT : T.evalB B σ = some tv) (e : PolyExpr (Fin c) ℤ) (k : ℕ) (h : opSlot xv tv e k < B) :
    (opExpr X T e k).evalB B σ = some (opSlot xv tv e k) := by
  cases e <;> exact plus_lit_eval (by assumption) h

theorem varsIn_resExpr (p : String) (z : ℤ) : VarsIn [p] (resExpr (.var p) z) := by
  cases z <;> simp [resExpr, modE, VarsIn]

end Compiler

/-! ## Correctness -/

section Run
variable {c : ℕ}

/-- **Operand correctness**, by induction on the expression. -/
theorem op_run (M : FieldMacros F r) (q : RNames) (ci : String) (hciS : ci ∉ regNames r)
    (hciW : ci ≠ q.WS) (X T : Expr) (l : List String) (hl : ∀ x ∈ l, x ∉ regNames r ∧ x ≠ ci)
    (hXp : VarsIn l X) (hTp : VarsIn l T) {B Sn xv tv D : ℕ} (hxfit : xv + c ≤ Sn)
    (htfit : tv + D ≤ Sn) (hdis : ∀ i < c, ∀ j < D, xv + i ≠ tv + j) :
    ∀ (e : PolyExpr (Fin c) ℤ) (k : ℕ) (σ : Env), Slots F r q.WS Sn B σ →
      X.evalB B σ = some xv → T.evalB B σ = some tv → k + polyDepth e ≤ D → constBound e < B →
      ∃ τ, Run B (opCode M q ci X T e k) σ τ (opCost M X T e k) ∧ Slots F r q.WS Sn B τ ∧
        val F r q.WS τ (opSlot xv tv e k) =
          interpret (Int.castRingHom K) (fun i => val F r q.WS σ (xv + i.val)) e ∧
        (∀ s < Sn, (s < tv + k ∨ tv + k + polyDepth e ≤ s) →
          val F r q.WS τ s = val F r q.WS σ s) ∧
        (∀ x, x ∉ regNames r → x ≠ ci → τ.vars x = σ.vars x) ∧
        (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hpreg : r.p ∈ regNames r := by simp [regNames, scalarNames]
  have hlv : ∀ x ∈ l, x ≠ ci := fun x hx => (hl x hx).2
  have hnoA : r.aBase ∉ l := fun h => (hl _ h).1 (by simp [regNames, scalarNames])
  have hnoB : r.bBase ∉ l := fun h => (hl _ h).1 (by simp [regNames, scalarNames])
  -- the binary step, shared by `add` and `mul`
  have hbin : ∀ (cm : Com) (f : K → K → K) (cost : ℕ), BinarySpec F r cm f cost →
      ∀ (a b : PolyExpr (Fin c) ℤ) (k : ℕ) (σ : Env),
      (∀ (σ : Env), Slots F r q.WS Sn B σ → X.evalB B σ = some xv → T.evalB B σ = some tv →
        k + polyDepth a ≤ D → constBound a < B →
        ∃ τ, Run B (opCode M q ci X T a k) σ τ (opCost M X T a k) ∧ Slots F r q.WS Sn B τ ∧
          val F r q.WS τ (opSlot xv tv a k) =
            interpret (Int.castRingHom K) (fun i => val F r q.WS σ (xv + i.val)) a ∧
          (∀ s < Sn, (s < tv + k ∨ tv + k + polyDepth a ≤ s) →
            val F r q.WS τ s = val F r q.WS σ s) ∧
          (∀ x, x ∉ regNames r → x ≠ ci → τ.vars x = σ.vars x) ∧
          (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧
          τ.out = σ.out) →
      (∀ (σ : Env), Slots F r q.WS Sn B σ → X.evalB B σ = some xv → T.evalB B σ = some tv →
        k + polyDepth a + polyDepth b ≤ D → constBound b < B →
        ∃ τ, Run B (opCode M q ci X T b (k + polyDepth a)) σ τ (opCost M X T b (k + polyDepth a)) ∧
          Slots F r q.WS Sn B τ ∧
          val F r q.WS τ (opSlot xv tv b (k + polyDepth a)) =
            interpret (Int.castRingHom K) (fun i => val F r q.WS σ (xv + i.val)) b ∧
          (∀ s < Sn, (s < tv + (k + polyDepth a) ∨ tv + (k + polyDepth a) + polyDepth b ≤ s) →
            val F r q.WS τ s = val F r q.WS σ s) ∧
          (∀ x, x ∉ regNames r → x ≠ ci → τ.vars x = σ.vars x) ∧
          (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧
          τ.out = σ.out) →
      Slots F r q.WS Sn B σ → X.evalB B σ = some xv → T.evalB B σ = some tv →
      k + polyDepth a + polyDepth b + 1 ≤ D → constBound a < B → constBound b < B →
      ∃ τ, Run B (.seq (opCode M q ci X T a k) (.seq (opCode M q ci X T b (k + polyDepth a))
          (mcall r q cm (opExpr X T a k) (opExpr X T b (k + polyDepth a))
            (plus T (.lit (k + polyDepth a + polyDepth b)))))) σ τ
          (opCost M X T a k + (opCost M X T b (k + polyDepth a) +
            (15 + (opExpr X T a k).size + (opExpr X T b (k + polyDepth a)).size +
              (plus T (.lit (k + polyDepth a + polyDepth b))).size + cost))) ∧
        Slots F r q.WS Sn B τ ∧
        val F r q.WS τ (tv + (k + polyDepth a + polyDepth b)) =
          f (interpret (Int.castRingHom K) (fun i => val F r q.WS σ (xv + i.val)) a)
            (interpret (Int.castRingHom K) (fun i => val F r q.WS σ (xv + i.val)) b) ∧
        (∀ s < Sn, (s < tv + k ∨ tv + k + (polyDepth a + polyDepth b + 1) ≤ s) →
          val F r q.WS τ s = val F r q.WS σ s) ∧
        (∀ x, x ∉ regNames r → x ≠ ci → τ.vars x = σ.vars x) ∧
        (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧
        τ.out = σ.out := by
    intro cm f cost hspec a b k σ iha ihb hS hX hT hD hca hcb
    obtain ⟨τ1, hr1, hS1, hv1, hf1, hx1, har1, hi1, ho1⟩ := iha σ hS hX hT (by omega) hca
    have hX1 : X.evalB B τ1 = some xv := by
      rw [evalB_congr_varsIn (fun x hx => hx1 x (hl x hx).1 (hl x hx).2) X hXp]; exact hX
    have hT1 : T.evalB B τ1 = some tv := by
      rw [evalB_congr_varsIn (fun x hx => hx1 x (hl x hx).1 (hl x hx).2) T hTp]; exact hT
    obtain ⟨τ2, hr2, hS2, hv2, hf2, hx2, har2, hi2, ho2⟩ := ihb τ1 hS1 hX1 hT1 (by omega) hcb
    have hX2 : X.evalB B τ2 = some xv := by
      rw [evalB_congr_varsIn (fun x hx => hx2 x (hl x hx).1 (hl x hx).2) X hXp]; exact hX1
    have hT2 : T.evalB B τ2 = some tv := by
      rw [evalB_congr_varsIn (fun x hx => hx2 x (hl x hx).1 (hl x hx).2) T hTp]; exact hT1
    have hSB := hS.slots_word
    set sa := opSlot xv tv a k with hsa
    set sb := opSlot xv tv b (k + polyDepth a) with hsb
    set so := tv + (k + polyDepth a + polyDepth b) with hso
    have hca' := opSlot_cases xv tv a k
    have hcb' := opSlot_cases xv tv b (k + polyDepth a)
    have hsaS : sa < Sn := by
      rcases hca' with ⟨i, hi⟩ | ⟨_, h2⟩
      · rw [hsa, hi]; have := i.isLt; omega
      · omega
    have hsbS : sb < Sn := by
      rcases hcb' with ⟨i, hi⟩ | ⟨_, h2⟩
      · rw [hsb, hi]; have := i.isLt; omega
      · omega
    have hsoS : so < Sn := by omega
    have hne1 : so ≠ sa := by
      rcases hca' with ⟨i, hi⟩ | ⟨_, h2⟩
      · rw [hso, hsa, hi]; exact (hdis i.val i.isLt _ (by omega)).symm
      · omega
    have hne2 : so ≠ sb := by
      rcases hcb' with ⟨i, hi⟩ | ⟨_, h2⟩
      · rw [hso, hsb, hi]; exact (hdis i.val i.isLt _ (by omega)).symm
      · omega
    have hea := opExpr_eval hX2 hT2 a k (by omega)
    have heb := opExpr_eval hX2 hT2 b (k + polyDepth a) (by omega)
    have heo : (plus T (.lit (k + polyDepth a + polyDepth b))).evalB B τ2 = some so :=
      plus_lit_eval hT2 (by omega)
    have hvb : NoVar r.aBase (opExpr X T b (k + polyDepth a)) :=
      noVar_of_varsIn hnoA _ (opExpr_varsIn hXp hTp b _)
    have hTo : VarsIn l (plus T (.lit (k + polyDepth a + polyDepth b))) := ⟨hTp, trivial⟩
    obtain ⟨τ3, hr3, hv3, hc3⟩ := slot_call F r hspec hS2 _ _ _ hea heb heo hvb
      (noVar_of_varsIn hnoA _ hTo) (noVar_of_varsIn hnoB _ hTo) hsaS hsbS hsoS hne1 hne2
    -- values of the operands at the call
    have hdata : ∀ i : Fin c, val F r q.WS τ1 (xv + i.val) = val F r q.WS σ (xv + i.val) := by
      intro i
      apply hf1 _ (by have := i.isLt; omega)
      by_contra hcon
      push Not at hcon
      exact hdis i.val i.isLt (xv + i.val - tv) (by omega) (by omega)
    have hva : val F r q.WS τ2 sa = val F r q.WS τ1 sa := by
      apply hf2 _ hsaS
      rcases hca' with ⟨i, hi⟩ | ⟨_, h2⟩
      · rw [hsa, hi]
        by_contra hcon
        push Not at hcon
        exact hdis i.val i.isLt (xv + i.val - tv) (by omega) (by omega)
      · left; omega
    refine ⟨τ3, (hr1.seq (hr2.seq hr3)), hc3.slots, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hv3, hva, hv1, hv2,
        show (fun i : Fin c => val F r q.WS τ1 (xv + i.val)) =
          fun i => val F r q.WS σ (xv + i.val) from funext hdata]
    · intro s hs hout
      rw [call_val hc3 hs (by omega), hf2 s hs (by omega), hf1 s hs (by omega)]
    · intro x hx hxc
      rw [call_regs_all hc3 x hx, hx2 x hx hxc, hx1 x hx hxc]
    · intro a' h1 h2
      rw [hc3.arrays a' h1 h2, har2 a' h1 h2, har1 a' h1 h2]
    · rw [hc3.inp, hi2, hi1]
    · rw [hc3.out, ho2, ho1]
  intro e
  induction e with
  | var i =>
    intro k σ hS _ _ _ _
    exact ⟨σ, Run.skip, hS, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
  | const z =>
    intro k σ hS hX hT hD hcB
    have hSB := hS.slots_word
    simp only [polyDepth] at hD
    have hSv : (plus T (.lit k)).evalB B σ = some (tv + k) := plus_lit_eval hT (by omega)
    obtain ⟨hVv, hvp, hcast⟩ := resExpr_spec (F := F) r hS.base z hcB
    obtain ⟨τ, hr, hS', hv, hoth, hvars, harr, hinp, hout⟩ :=
      constE_run q ci hciS hciW l hlv (plus T (.lit k)) ⟨hTp, trivial⟩ hS hSv (by omega)
        (resExpr (.var r.p) z) [r.p]
        (fun x hx => by
          simp only [List.mem_singleton] at hx
          subst hx; exact fun h => hciS (h ▸ hpreg))
        (varsIn_resExpr r.p z) hVv hvp
    refine ⟨τ, hr, hS', ?_, ?_, fun x _ hx => hvars x hx, fun a h1 _ => harr a h1, hinp, hout⟩
    · change val F r q.WS τ (tv + k) = Int.castRingHom K z
      rw [hv, hcast]; rfl
    · intro s hs hout'
      simp only [polyDepth] at hout'
      exact hoth s hs (by omega)
  | add a b iha ihb =>
    intro k σ hS hX hT hD hcB
    simp only [constBound] at hcB
    simp only [polyDepth] at hD ⊢
    obtain ⟨τ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hbin M.add (fun x y => x + y) M.costPoint
      M.add_spec a b k σ (iha k) (ihb (k + polyDepth a)) hS hX hT (by omega)
      (lt_of_le_of_lt (le_max_left _ _) hcB) (lt_of_le_of_lt (le_max_right _ _) hcB)
    exact ⟨τ, h1, h2, h3, h4, h5, h6, h7, h8⟩
  | mul a b iha ihb =>
    intro k σ hS hX hT hD hcB
    simp only [constBound] at hcB
    simp only [polyDepth] at hD ⊢
    obtain ⟨τ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hbin M.mul (fun x y => x * y) M.costMul
      M.mul_spec a b k σ (iha k) (ihb (k + polyDepth a)) hS hX hT (by omega)
      (lt_of_le_of_lt (le_max_left _ _) hcB) (lt_of_le_of_lt (le_max_right _ _) hcB)
    exact ⟨τ, h1, h2, h3, h4, h5, h6, h7, h8⟩

end Run

/-! ## Into an output slot, and a list of expressions into consecutive slots -/

section Top
variable {c : ℕ}

/-- Evaluate `e` into the slot `O`. -/
def polyExprCom (M : FieldMacros F r) (q : RNames) (ci : String) (X O T : Expr)
    (e : PolyExpr (Fin c) ℤ) : Com :=
  .seq (opCode M q ci X T e 0) (mcall r q M.copy (opExpr X T e 0) (opExpr X T e 0) O)

def polyExprCost (M : FieldMacros F r) (X O T : Expr) (e : PolyExpr (Fin c) ℤ) : ℕ :=
  opCost M X T e 0 + (15 + (opExpr X T e 0).size + (opExpr X T e 0).size + O.size + M.costPoint)

/-- **Correctness of `polyExprCom`.** -/
theorem polyExpr_run (M : FieldMacros F r) (q : RNames) (ci : String) (hciS : ci ∉ regNames r)
    (hciW : ci ≠ q.WS) (X O T : Expr) (l : List String) (hl : ∀ x ∈ l, x ∉ regNames r ∧ x ≠ ci)
    (hXp : VarsIn l X) (hOp : VarsIn l O) (hTp : VarsIn l T) {B Sn xv ov tv : ℕ} {σ : Env}
    (hS : Slots F r q.WS Sn B σ) (hX : X.evalB B σ = some xv) (hO : O.evalB B σ = some ov)
    (hT : T.evalB B σ = some tv) (e : PolyExpr (Fin c) ℤ) (hxfit : xv + c ≤ Sn) (hov : ov < Sn)
    (htfit : tv + polyDepth e ≤ Sn) (hdis : ∀ i < c, ∀ j < polyDepth e, xv + i ≠ tv + j)
    (hox : ∀ i < c, xv + i ≠ ov) (hot : ∀ j < polyDepth e, tv + j ≠ ov) (hcB : constBound e < B) :
    ∃ τ, Run B (polyExprCom M q ci X O T e) σ τ (polyExprCost M X O T e) ∧
      Slots F r q.WS Sn B τ ∧
      val F r q.WS τ ov = interpret (Int.castRingHom K) (fun i => val F r q.WS σ (xv + i.val)) e ∧
      (∀ s < Sn, s ≠ ov → (s < tv ∨ tv + polyDepth e ≤ s) → val F r q.WS τ s = val F r q.WS σ s) ∧
      (∀ x, x ∉ regNames r → x ≠ ci → τ.vars x = σ.vars x) ∧
      (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hnoA : r.aBase ∉ l := fun h => (hl _ h).1 (by simp [regNames, scalarNames])
  have hnoB : r.bBase ∉ l := fun h => (hl _ h).1 (by simp [regNames, scalarNames])
  obtain ⟨τ1, hr1, hS1, hv1, hf1, hx1, har1, hi1, ho1⟩ :=
    op_run M q ci hciS hciW X T l hl hXp hTp hxfit htfit hdis e 0 σ hS hX hT (by omega) hcB
  have hcong : ∀ E : Expr, VarsIn l E → E.evalB B τ1 = E.evalB B σ := fun E hE =>
    evalB_congr_varsIn (fun x hx => hx1 x (hl x hx).1 (hl x hx).2) E hE
  have hX1 : X.evalB B τ1 = some xv := by rw [hcong X hXp]; exact hX
  have hT1 : T.evalB B τ1 = some tv := by rw [hcong T hTp]; exact hT
  have hO1 : O.evalB B τ1 = some ov := by rw [hcong O hOp]; exact hO
  have hSB := hS.slots_word
  have hcs := opSlot_cases xv tv e 0
  have hsaS : opSlot xv tv e 0 < Sn := by
    rcases hcs with ⟨i, hi⟩ | ⟨_, h2⟩
    · rw [hi]; have := i.isLt; omega
    · omega
  have hne : ov ≠ opSlot xv tv e 0 := by
    rcases hcs with ⟨i, hi⟩ | ⟨h1, h2⟩
    · rw [hi]; exact (hox i.val i.isLt).symm
    · intro h; exact hot (opSlot xv tv e 0 - tv) (by omega) (by omega)
  have hea := opExpr_eval hX1 hT1 e 0 (by omega)
  obtain ⟨τ, hr, hv, hc⟩ := slot_call F r M.copy_spec hS1 _ _ _ hea hea hO1
    (noVar_of_varsIn hnoA _ (opExpr_varsIn hXp hTp e 0)) (noVar_of_varsIn hnoA _ hOp)
    (noVar_of_varsIn hnoB _ hOp) hsaS hsaS hov hne hne
  refine ⟨τ, hr1.seq hr, hc.slots, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hv]; exact hv1
  · intro s hs hso hout
    rw [call_val hc hs hso, hf1 s hs (by omega)]
  · intro x hx hxc
    rw [call_regs_all hc x hx, hx1 x hx hxc]
  · intro a h1 h2
    rw [hc.arrays a h1 h2, har1 a h1 h2]
  · rw [hc.inp, hi1]
  · rw [hc.out, ho1]

/-- The list of expressions into the consecutive slots `O, O+1, …`. -/
def polyVecCom (M : FieldMacros F r) (q : RNames) (ci : String) (X T : Expr) :
    Expr → List (PolyExpr (Fin c) ℤ) → Com
  | _, [] => .skip
  | O, e :: v => .seq (polyExprCom M q ci X O T e) (polyVecCom M q ci X T (plus O (.lit 1)) v)

def polyVecCost (M : FieldMacros F r) (X T : Expr) :
    Expr → List (PolyExpr (Fin c) ℤ) → ℕ
  | _, [] => 1
  | O, e :: v => polyExprCost M X O T e + polyVecCost M X T (plus O (.lit 1)) v

/-- **Correctness of `polyVecCom`.**  The scratch region `[tv, tv + D)` serves every entry. -/
theorem polyVec_run (M : FieldMacros F r) (q : RNames) (ci : String) (hciS : ci ∉ regNames r)
    (hciW : ci ≠ q.WS) (X T : Expr) (l : List String) (hl : ∀ x ∈ l, x ∉ regNames r ∧ x ≠ ci)
    (hXp : VarsIn l X) (hTp : VarsIn l T) {B Sn xv tv D : ℕ} (hxfit : xv + c ≤ Sn)
    (htfit : tv + D ≤ Sn) (hdis : ∀ i < c, ∀ j < D, xv + i ≠ tv + j) :
    ∀ (v : List (PolyExpr (Fin c) ℤ)) (O : Expr) (ov : ℕ) (σ : Env), VarsIn l O →
      Slots F r q.WS Sn B σ → X.evalB B σ = some xv → O.evalB B σ = some ov →
      T.evalB B σ = some tv → ov + v.length ≤ Sn →
      (∀ i < c, ∀ j < v.length, xv + i ≠ ov + j) → (∀ k < D, ∀ j < v.length, tv + k ≠ ov + j) →
      (∀ e ∈ v, polyDepth e ≤ D ∧ constBound e < B) →
      ∃ τ, Run B (polyVecCom M q ci X T O v) σ τ (polyVecCost M X T O v) ∧
        Slots F r q.WS Sn B τ ∧
        (∀ j (hj : j < v.length), val F r q.WS τ (ov + j) =
          interpret (Int.castRingHom K) (fun i => val F r q.WS σ (xv + i.val)) (v[j]'hj)) ∧
        (∀ s < Sn, (s < ov ∨ ov + v.length ≤ s) → (s < tv ∨ tv + D ≤ s) →
          val F r q.WS τ s = val F r q.WS σ s) ∧
        (∀ x, x ∉ regNames r → x ≠ ci → τ.vars x = σ.vars x) ∧
        (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧
        τ.out = σ.out := by
  intro v
  induction v with
  | nil =>
    intro O ov σ _ hS _ _ _ _ _ _ _
    refine ⟨σ, Run.skip, hS, fun j hj => absurd hj (by simp), fun _ _ _ _ => rfl,
      fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
  | cons e v ih =>
    intro O ov σ hOp hS hX hO hT hfit hox hot he
    simp only [List.length_cons] at hfit hox hot ⊢
    obtain ⟨hdE, hcE⟩ := he e List.mem_cons_self
    obtain ⟨τ1, hr1, hS1, hv1, hf1, hx1, har1, hi1, ho1⟩ :=
      polyExpr_run M q ci hciS hciW X O T l hl hXp hOp hTp hS hX hO hT e hxfit (by omega)
        (by omega) (fun i hi j hj => hdis i hi j (by omega))
        (fun i hi => by have := hox i hi 0 (by omega); simpa using this)
        (fun j hj => by have := hot j (by omega) 0 (by omega); simpa using this) hcE
    have hcong : ∀ E : Expr, VarsIn l E → E.evalB B τ1 = E.evalB B σ := fun E hE =>
      evalB_congr_varsIn (fun x hx => hx1 x (hl x hx).1 (hl x hx).2) E hE
    have hSB := hS.slots_word
    have hO' : (plus O (.lit 1)).evalB B τ1 = some (ov + 1) := by
      rw [hcong (plus O (.lit 1)) ⟨hOp, trivial⟩]; exact plus_lit_eval hO (by omega)
    obtain ⟨τ, hr, hS', hvals, hf, hx, har, hi, ho⟩ :=
      ih (plus O (.lit 1)) (ov + 1) τ1 ⟨hOp, trivial⟩ hS1
        (by rw [hcong X hXp]; exact hX) hO' (by rw [hcong T hTp]; exact hT) (by omega)
        (fun i hi j hj => by have := hox i hi (j + 1) (by omega); omega)
        (fun k hk j hj => by have := hot k hk (j + 1) (by omega); omega)
        (fun e' he' => he e' (List.mem_cons_of_mem _ he'))
    -- the data slots survive the first entry
    have hdata : ∀ i : Fin c, val F r q.WS τ1 (xv + i.val) = val F r q.WS σ (xv + i.val) := by
      intro i
      apply hf1 _ (by have := i.isLt; omega) (hox i.val i.isLt 0 (by omega))
      by_contra hcon
      push Not at hcon
      exact hdis i.val i.isLt (xv + i.val - tv) (by omega) (by omega)
    refine ⟨τ, hr1.seq hr, hS', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj
      cases j with
      | zero =>
        simp only [Nat.add_zero, List.getElem_cons_zero]
        rw [hf (ov) (by omega) (Or.inl (by omega)) (by
          by_contra hcon
          push Not at hcon
          exact hot (ov - tv) (by omega) 0 (by omega) (by omega)), hv1]
      | succ j =>
        simp only [List.getElem_cons_succ]
        rw [show ov + (j + 1) = ov + 1 + j by omega, hvals j (by simpa using hj),
          show (fun i : Fin c => val F r q.WS τ1 (xv + i.val)) =
            fun i => val F r q.WS σ (xv + i.val) from funext hdata]
    · intro s hs hout htv
      rw [hf s hs (by omega) htv, hf1 s hs (by omega) (by omega)]
    · intro x hx' hxc
      rw [hx x hx' hxc, hx1 x hx' hxc]
    · intro a h1 h2
      rw [har a h1 h2, har1 a h1 h2]
    · rw [hi, hi1]
    · rw [ho, ho1]

end Top

end Mathproof.Problem18ClaudePolyExprCom20261001
end

-- Module 811/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeIMPFrobenius20261001
section
/-!
# The Frobenius residue `X^Q mod m` as a program

`frobCom` computes `(frobeniusResidue cs Q).1` for `Q` held in a register: `x := X mod m`,
`A := 1`, count the binary digits `s` of `Q`, and for `k = s-1, …, 0` square `A` and multiply by
`x` when bit `k` of `Q` is set.  The invariant is `A = powP cs x (Q / 2^k)`
(`Problem18ClaudeIMPFrobMath20261001`).  Claude lane, 2026-10-02.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 40000

namespace Mathproof.Problem18ClaudeIMPFrobenius20261001

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18IMPFieldPresentation20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeFieldMacros20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ClaudeIMPAxpy20261001
open Mathproof.Problem18ClaudeIMPCopy20261001
open Mathproof.Problem18ClaudeIMPGather20261001
open Mathproof.Problem18ClaudeIMPMulX20261001
open Mathproof.Problem18ClaudeIMPResidue20261001
open Mathproof.Problem18ClaudeIMPHalve20261001
open Mathproof.Problem18ClaudeIMPFrobMath20261001
open Mathproof.Problem18ClaudePolyExprCom20261001
open Mathproof.Problem18FiniteParameterDecision20261001

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {F : FieldPresentation K}
  {r : FieldNames}

/-! ## Loading the residue `1` -/

/-- `A := oneVec D`: zero the region from slot `0`, then store `1` into its first slot. -/
def oneCom (M : FieldMacros F r) (q : RNames) (ci : String) (A : Expr) (D : ℕ) : Com :=
  .seq (gatherCom M q (.lit 0) A (List.replicate D none) 0) (constLoadE r q ci A (.lit 1))

def oneCost (M : FieldMacros F r) (A : Expr) (D : ℕ) : ℕ :=
  gatherCost M (.lit 0) A D + constCostE A (.lit 1) F.e

theorem one_run (M : FieldMacros F r) (q : RNames) (ci : String) (hciS : ci ∉ regNames r)
    (hciW : ci ≠ q.WS) (l : List String) (hl : ∀ x ∈ l, x ∉ regNames r ∧ x ≠ ci)
    (A : Expr) (hA : VarsIn l A) {B Sn : ℕ} {σ : Env} (hS : Slots F r q.WS Sn B σ) {av D : ℕ}
    (eav : A.evalB B σ = some av) (hD : 1 ≤ D) (hz : val F r q.WS σ 0 = 0) (h1 : 1 ≤ av)
    (hfit : av + D ≤ Sn) :
    ∃ τ, Run B (oneCom M q ci A D) σ τ (oneCost M A D) ∧ Slots F r q.WS Sn B τ ∧
      SlotVec (val F r q.WS τ) av (oneVec (k := K) D) ∧
      (∀ s < Sn, (s < av ∨ av + D ≤ s) → val F r q.WS τ s = val F r q.WS σ s) ∧
      (∀ x, x ∉ regNames r → x ≠ ci → τ.vars x = σ.vars x) ∧
      (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧
      τ.out = σ.out := by
  have hSB := hS.slots_word
  have hB1 : 1 < B := by
    have := hS.base.arithmetic_word; have := F.prime.two_le; nlinarith
  obtain ⟨τ1, hr1, hS1, hv1, hf1, hx1, ha1, hi1, ho1⟩ :=
    gather_run M q l (fun x hx => (hl x hx).1) (.lit 0) A trivial hA (List.replicate D none) 0 σ
      hS (evalB_lit (by omega)) eav hz (by omega) (by simp; omega) (by simp)
  have eav1 : A.evalB B τ1 = some av := by
    rw [evalB_congr_varsIn (fun x hx => hx1 x (hl x hx).1) A hA]; exact eav
  obtain ⟨τ, hr, hS', hv, hoth, hvars, harr, hinp, hout⟩ :=
    constE_run q ci hciS hciW l (fun x hx => (hl x hx).2) A hA hS1 eav1 (by omega) (.lit 1) []
      (fun _ h => absurd h (by simp)) trivial (evalB_lit hB1) F.prime.one_lt
  refine ⟨τ, (hr1.seq hr).mono (by simp [oneCost]), hS', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    simp only [oneVec, Vector.getElem_ofFn]
    by_cases h0 : k = 0
    · subst h0; simp only [Nat.add_zero, if_true]; rw [hv]; simp
    · rw [if_neg h0, hoth (av + k) (by omega) (by omega)]
      have := hv1 k (by simp; omega)
      simp only [Nat.add_zero, List.getElem_replicate] at this
      rw [this]; rfl
  · intro s hs hout'
    rw [hoth s hs (by omega), hf1 s hs (by simpa using hout')]
  · intro x hx hxc
    rw [hvars x hxc, hx1 x hx]
  · intro a h1 h2
    rw [harr a h1, ha1 a h1 h2]
  · rw [hinp, hi1]
  · rw [hout, ho1]

/-! ## Names -/

/-- The scalar registers of the Frobenius routine. -/
structure FNames where
  mj : String
  xj : String
  ci : String
  t : String
  s : String
  k : String
  b : String

def FNames.list (fn : FNames) : List String := [fn.mj, fn.xj, fn.ci, fn.t, fn.s, fn.k, fn.b]

/-- The registers are distinct, avoid the macro registers and the control registers in use. -/
structure FNames.Valid (r : FieldNames) (q : RNames) (fn : FNames) : Prop where
  nodup : fn.list.Nodup
  reg : ∀ x ∈ fn.list, x ∉ regNames r
  ws : ∀ x ∈ fn.list, x ≠ q.WS
  j : ∀ x ∈ fn.list, x ≠ q.j
  N : ∀ x ∈ fn.list, x ≠ q.N

theorem nodup_ne {L : List String} (h : L.Nodup) (i j : ℕ) (hi : i < L.length)
    (hj : j < L.length) (hij : i ≠ j) : L[i] ≠ L[j] := fun e => hij ((h.getElem_inj_iff).mp e)

/-- Two routine registers at different positions differ. -/
theorem FNames.Valid.ne {q : RNames} {fn : FNames} (hfn : fn.Valid r q) (i j : ℕ) (hi : i < 7)
    (hj : j < 7) (hij : i ≠ j) :
    fn.list[i]'(by simp [FNames.list]; omega) ≠ fn.list[j]'(by simp [FNames.list]; omega) :=
  nodup_ne hfn.nodup i j _ _ hij

theorem FNames.mem (fn : FNames) (i : ℕ) (hi : i < 7) :
    fn.list[i]'(by simp [FNames.list]; omega) ∈ fn.list := List.getElem_mem _

/-! ## Square, then multiply on a set bit -/

/-- `A := A²`; if `b = 1` then `A := A·x`. -/
def sqmulCom (M : FieldMacros F r) (q : RNames) (fn : FNames) (C Xv A S X1 X2 : Expr) (D : ℕ) :
    Com :=
  .seq (mulModCom M q fn.mj fn.xj C A A S X1 X2 D)
  (.seq (copyLoop M q A S)
    (.ite (.eq (.var fn.b) (.lit 1))
      (.seq (mulModCom M q fn.mj fn.xj C A Xv S X1 X2 D) (copyLoop M q A S)) .skip))

def sqmulCost (M : FieldMacros F r) (C Xv A S X1 X2 : Expr) (D : ℕ) : ℕ :=
  mulModCost M C A A S X1 X2 D + (copyCost M A S D +
    (4 + (mulModCost M C A Xv S X1 X2 D + copyCost M A S D)))

/-- The result of `sqmulCom`. -/
def sqmulVal {D : ℕ} (cs xx pa : Vector K D) (bq : ℕ) : Vector K D :=
  if bq = 1 then (mulMod cs (mulMod cs pa pa).1 xx).1 else (mulMod cs pa pa).1

theorem sqmul_run (M : FieldMacros F r) (q : RNames) (hq : q.Valid r) (fn : FNames)
    (hfn : fn.Valid r q) (l : List String)
    (hl : ∀ x ∈ l, x ∉ regNames r ∧ x ≠ q.j ∧ x ≠ q.N ∧ x ∉ fn.list)
    (C Xv A S X1 X2 : Expr) (hC : VarsIn l C) (hXv : VarsIn l Xv) (hA : VarsIn l A)
    (hSe : VarsIn l S) (hX1 : VarsIn l X1) (hX2 : VarsIn l X2)
    {B Sn : ℕ} {σ : Env} (hS : Slots F r q.WS Sn B σ) {cv xv av sv x1 x2 D : ℕ}
    (ecv : C.evalB B σ = some cv) (exv : Xv.evalB B σ = some xv) (eav : A.evalB B σ = some av)
    (esv : S.evalB B σ = some sv) (ex1 : X1.evalB B σ = some x1) (ex2 : X2.evalB B σ = some x2)
    (hD : 1 ≤ D) (hz : val F r q.WS σ 0 = 0)
    (h5 : 5 ≤ cv) (hcx : cv + D ≤ xv) (hxa : xv + D ≤ av) (has : av + D ≤ sv)
    (hs1 : sv + D ≤ x1) (h12 : x1 + D ≤ x2) (hfit : x2 + D ≤ Sn)
    (cs xx pa : Vector K D) (hcs : SlotVec (val F r q.WS σ) cv cs)
    (hxx : SlotVec (val F r q.WS σ) xv xx) (hpa : SlotVec (val F r q.WS σ) av pa)
    {bq : ℕ} (hb : σ.vars fn.b = bq) (hbB : bq < B) :
    ∃ τ, Run B (sqmulCom M q fn C Xv A S X1 X2 D) σ τ (sqmulCost M C Xv A S X1 X2 D) ∧
      Slots F r q.WS Sn B τ ∧ SlotVec (val F r q.WS τ) av (sqmulVal cs xx pa bq) ∧
      (∀ s < Sn, s ≠ 1 → s ≠ 2 → s ≠ 3 → s ≠ 4 → (s < av ∨ av + D ≤ s) →
        (s < sv ∨ sv + D ≤ s) → (s < x1 ∨ x1 + D ≤ s) → (s < x2 ∨ x2 + D ≤ s) →
        val F r q.WS τ s = val F r q.WS σ s) ∧
      (∀ x, x ∉ regNames r → x ≠ q.j → x ≠ q.N → x ≠ fn.mj → x ≠ fn.xj →
        τ.vars x = σ.vars x) ∧
      (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧
      τ.out = σ.out := by
  have hSB := hS.slots_word
  have hmS : fn.mj ∉ regNames r := hfn.reg _ (fn.mem 0 (by omega))
  have hxS : fn.xj ∉ regNames r := hfn.reg _ (fn.mem 1 (by omega))
  have hbS : fn.b ∉ regNames r := hfn.reg _ (fn.mem 6 (by omega))
  have hmW : fn.mj ≠ q.WS := hfn.ws _ (fn.mem 0 (by omega))
  have hxW : fn.xj ≠ q.WS := hfn.ws _ (fn.mem 1 (by omega))
  have hmJ : fn.mj ≠ q.j := hfn.j _ (fn.mem 0 (by omega))
  have hxJ : fn.xj ≠ q.j := hfn.j _ (fn.mem 1 (by omega))
  have hbJ : fn.b ≠ q.j := hfn.j _ (fn.mem 6 (by omega))
  have hmN : fn.mj ≠ q.N := hfn.N _ (fn.mem 0 (by omega))
  have hxN : fn.xj ≠ q.N := hfn.N _ (fn.mem 1 (by omega))
  have hbN : fn.b ≠ q.N := hfn.N _ (fn.mem 6 (by omega))
  have hmx : fn.mj ≠ fn.xj := hfn.ne 0 1 (by omega) (by omega) (by omega)
  have hbm : fn.b ≠ fn.mj := hfn.ne 6 0 (by omega) (by omega) (by omega)
  have hbx : fn.b ≠ fn.xj := hfn.ne 6 1 (by omega) (by omega) (by omega)
  have hNS : q.N ∉ regNames r := hq.2 _ q.N_mem
  have hNj : q.N ≠ q.j := hq.ne_of (by intro h; simp [RNames.list, h])
  have hlm : ∀ x ∈ l, x ∉ regNames r ∧ x ≠ q.j ∧ x ≠ fn.mj ∧ x ≠ fn.xj ∧ x ≠ q.N := by
    intro x hx
    obtain ⟨h1, h2, h3, h4⟩ := hl x hx
    exact ⟨h1, h2, fun e => h4 (e ▸ fn.mem 0 (by omega)), fun e => h4 (e ▸ fn.mem 1 (by omega)), h3⟩
  have hlc : ∀ x ∈ l, x ∉ regNames r ∧ x ≠ q.j := fun x hx => ⟨(hl x hx).1, (hl x hx).2.1⟩
  -- the square
  obtain ⟨τ1, hr1, hS1, hv1, hf1, hx1, hN1, ha1, hi1, ho1⟩ :=
    mulMod_run M q hq fn.mj fn.xj hmS hxS hmW hxW hmx hmJ hxJ hmN hxN l hlm C A A S X1 X2 hC hA
      hA hSe hX1 hX2 hS ecv eav eav esv ex1 ex2 hD hz
      ⟨h5, by omega, by omega, by omega, by omega, by omega⟩
      ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      ⟨by omega, has, has, hs1, h12⟩ cs pa pa hcs hpa hpa
  have hcg1 : ∀ E : Expr, VarsIn l E → E.evalB B τ1 = E.evalB B σ := fun E hE =>
    evalB_congr_varsIn (fun x hx => hx1 x (hlm x hx).1 (hlm x hx).2.1 (hlm x hx).2.2.2.2
      (hlm x hx).2.2.1 (hlm x hx).2.2.2.1) E hE
  obtain ⟨τ2, hr2, hS2, hv2, hf2, hx2, _, ha2, hi2, ho2⟩ :=
    copy_run M q hq l hlc A S hA hSe hS1 (by rw [hcg1 A hA]; exact eav)
      (by rw [hcg1 S hSe]; exact esv) hN1 (by omega) (by omega) (Or.inl has)
  have hcg2 : ∀ E : Expr, VarsIn l E → E.evalB B τ2 = E.evalB B σ := fun E hE => by
    rw [evalB_congr_varsIn (fun x hx => hx2 x (hlc x hx).1 (hlc x hx).2) E hE, hcg1 E hE]
  -- slots outside the written regions survive both calls
  have keep2 : ∀ s < Sn, s ≠ 1 → s ≠ 2 → s ≠ 3 → s ≠ 4 → (s < av ∨ av + D ≤ s) →
      (s < sv ∨ sv + D ≤ s) → (s < x1 ∨ x1 + D ≤ s) → (s < x2 ∨ x2 + D ≤ s) →
      val F r q.WS τ2 s = val F r q.WS σ s := by
    intro s hs n1 n2 n3 n4 oa os o1 o2
    rw [hf2 s hs oa, hf1 s hs n1 n2 n3 n4 os o1 o2]
  have hsq : SlotVec (val F r q.WS τ2) av (mulMod cs pa pa).1 := by
    intro k hk; rw [hv2 k hk]; exact hv1 k hk
  have hb2 : τ2.vars fn.b = bq := by
    rw [hx2 fn.b hbS hbJ, hx1 fn.b hbS hbJ hbN hbm hbx, hb]
  have hN2 : τ2.vars q.N = D := by rw [hx2 q.N hNS hNj, hN1]
  have hbB1 : (1 : ℕ) < B := by
    have := hS.base.arithmetic_word; have := F.prime.two_le; nlinarith
  have hcond : (Cond.eq (.var fn.b) (.lit 1)).evalB B τ2 = some (bq == 1) :=
    evalB_condEq (by rw [← hb2]; exact evalB_var (by rw [hb2]; exact hbB)) (evalB_lit hbB1)
  by_cases hb1 : bq = 1
  · -- the multiplication by `x`
    have hcond' : (Cond.eq (.var fn.b) (.lit 1)).evalB B τ2 = some true := by
      rw [hcond, hb1]; rfl
    have hz2 : val F r q.WS τ2 0 = 0 := by
      rw [keep2 0 (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]; exact hz
    have hcs2 : SlotVec (val F r q.WS τ2) cv cs := by
      intro k hk
      rw [keep2 (cv + k) (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
      exact hcs k hk
    have hxx2 : SlotVec (val F r q.WS τ2) xv xx := by
      intro k hk
      rw [keep2 (xv + k) (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
      exact hxx k hk
    obtain ⟨τ3, hr3, hS3, hv3, hf3, hx3, hN3, ha3, hi3, ho3⟩ :=
      mulMod_run M q hq fn.mj fn.xj hmS hxS hmW hxW hmx hmJ hxJ hmN hxN l hlm C A Xv S X1 X2 hC
        hA hXv hSe hX1 hX2 hS2 (by rw [hcg2 C hC]; exact ecv) (by rw [hcg2 A hA]; exact eav)
        (by rw [hcg2 Xv hXv]; exact exv) (by rw [hcg2 S hSe]; exact esv)
        (by rw [hcg2 X1 hX1]; exact ex1) (by rw [hcg2 X2 hX2]; exact ex2) hD hz2
        ⟨h5, by omega, by omega, by omega, by omega, by omega⟩
        ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
        ⟨by omega, has, by omega, hs1, h12⟩ cs (mulMod cs pa pa).1 xx hcs2 hsq hxx2
    have hcg3 : ∀ E : Expr, VarsIn l E → E.evalB B τ3 = E.evalB B σ := fun E hE => by
      rw [evalB_congr_varsIn (fun x hx => hx3 x (hlm x hx).1 (hlm x hx).2.1 (hlm x hx).2.2.2.2
        (hlm x hx).2.2.1 (hlm x hx).2.2.2.1) E hE, hcg2 E hE]
    obtain ⟨τ4, hr4, hS4, hv4, hf4, hx4, _, ha4, hi4, ho4⟩ :=
      copy_run M q hq l hlc A S hA hSe hS3 (by rw [hcg3 A hA]; exact eav)
        (by rw [hcg3 S hSe]; exact esv) hN3 (by omega) (by omega) (Or.inl has)
    refine ⟨τ4, ?_, hS4, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hr1.seq (hr2.seq (Run.ite_true hcond' (hr3.seq hr4)))).mono (by simp [sqmulCost])
    · intro k hk
      rw [hv4 k hk, hv3 k hk, sqmulVal, if_pos hb1]
    · intro s hs n1 n2 n3 n4 oa os o1 o2
      rw [hf4 s hs oa, hf3 s hs n1 n2 n3 n4 os o1 o2, keep2 s hs n1 n2 n3 n4 oa os o1 o2]
    · intro x hxs hxj hxn hxm hxx'
      rw [hx4 x hxs hxj, hx3 x hxs hxj hxn hxm hxx', hx2 x hxs hxj, hx1 x hxs hxj hxn hxm hxx']
    · intro a h1 h2
      rw [ha4 a h1 h2, ha3 a h1 h2, ha2 a h1 h2, ha1 a h1 h2]
    · rw [hi4, hi3, hi2, hi1]
    · rw [ho4, ho3, ho2, ho1]
  · have hcond' : (Cond.eq (.var fn.b) (.lit 1)).evalB B τ2 = some false := by
      rw [hcond]; simp [hb1]
    refine ⟨τ2, ?_, hS2, ?_, keep2, ?_, ?_, ?_, ?_⟩
    · refine (hr1.seq (hr2.seq (Run.ite_false hcond' Run.skip))).mono ?_
      simp only [sqmulCost, Cond.size, Expr.size]
      have : 1 ≤ mulModCost M C A Xv S X1 X2 D + copyCost M A S D := by
        simp only [copyCost]; omega
      omega
    · intro k hk
      rw [sqmulVal, if_neg hb1]; exact hsq k hk
    · intro x hxs hxj hxn hxm hxx'
      rw [hx2 x hxs hxj, hx1 x hxs hxj hxn hxm hxx']
    · intro a h1 h2
      rw [ha2 a h1 h2, ha1 a h1 h2]
    · rw [hi2, hi1]
    · rw [ho2, ho1]

/-! ## The loop over the bits of `Q` -/

/-- `k := k-1`; `t := Q >>> k`; `b := t mod 2`; square-and-multiply. -/
def stepBody (M : FieldMacros F r) (q : RNames) (fn : FNames) (qr : String)
    (C Xv A S X1 X2 : Expr) (D : ℕ) : Com :=
  .seq (.assign fn.k (.bin .sub (.var fn.k) (.lit 1)))
  (.seq (.assign fn.t (.bin .shiftr (.var qr) (.var fn.k)))
  (.seq (.assign fn.b (.bin .sub (.var fn.t) (.bin .mul (.bin .div (.var fn.t) (.lit 2)) (.lit 2))))
    (sqmulCom M q fn C Xv A S X1 X2 D)))

def stepCost (M : FieldMacros F r) (C Xv A S X1 X2 : Expr) (D : ℕ) : ℕ :=
  4 + (4 + (8 + sqmulCost M C Xv A S X1 X2 D))

def loopCom (M : FieldMacros F r) (q : RNames) (fn : FNames) (qr : String)
    (C Xv A S X1 X2 : Expr) (D : ℕ) : Com :=
  .while (.lt (.lit 0) (.var fn.k)) (stepBody M q fn qr C Xv A S X1 X2 D)

theorem loop_run (M : FieldMacros F r) (q : RNames) (hq : q.Valid r) (fn : FNames)
    (hfn : fn.Valid r q) (qr : String)
    (hqr : qr ∉ regNames r ∧ qr ≠ q.j ∧ qr ≠ q.N ∧ qr ∉ fn.list) (l : List String)
    (hl : ∀ x ∈ l, x ∉ regNames r ∧ x ≠ q.j ∧ x ≠ q.N ∧ x ∉ fn.list)
    (C Xv A S X1 X2 : Expr) (hC : VarsIn l C) (hXv : VarsIn l Xv) (hA : VarsIn l A)
    (hSe : VarsIn l S) (hX1 : VarsIn l X1) (hX2 : VarsIn l X2)
    {B Sn : ℕ} {σ : Env} (hS : Slots F r q.WS Sn B σ) {cv xv av sv x1 x2 D : ℕ}
    (ecv : C.evalB B σ = some cv) (exv : Xv.evalB B σ = some xv) (eav : A.evalB B σ = some av)
    (esv : S.evalB B σ = some sv) (ex1 : X1.evalB B σ = some x1) (ex2 : X2.evalB B σ = some x2)
    (hD : 1 ≤ D) (hz : val F r q.WS σ 0 = 0)
    (h5 : 5 ≤ cv) (hcx : cv + D ≤ xv) (hxa : xv + D ≤ av) (has : av + D ≤ sv)
    (hs1 : sv + D ≤ x1) (h12 : x1 + D ≤ x2) (hfit : x2 + D ≤ Sn)
    (cs xx : Vector K D) (hcs : SlotVec (val F r q.WS σ) cv cs)
    (hxx : SlotVec (val F r q.WS σ) xv xx) {Q k0 : ℕ} (hQ : σ.vars qr = Q) (hQB : Q < B)
    (hk : σ.vars fn.k = k0) (hkQ : ∀ j < k0, Q / 2 ^ j ≠ 0) (hkB : k0 < B)
    (hpa : SlotVec (val F r q.WS σ) av (powP cs xx (Q / 2 ^ k0))) :
    ∃ τ, Run B (loopCom M q fn qr C Xv A S X1 X2 D) σ τ
        ((4 + stepCost M C Xv A S X1 X2 D) * k0 + 4) ∧
      Slots F r q.WS Sn B τ ∧ SlotVec (val F r q.WS τ) av (powP cs xx Q) ∧
      (∀ s < Sn, s ≠ 1 → s ≠ 2 → s ≠ 3 → s ≠ 4 → (s < av ∨ av + D ≤ s) →
        (s < sv ∨ sv + D ≤ s) → (s < x1 ∨ x1 + D ≤ s) → (s < x2 ∨ x2 + D ≤ s) →
        val F r q.WS τ s = val F r q.WS σ s) ∧
      (∀ x, x ∉ regNames r → x ≠ q.j → x ≠ q.N → x ∉ fn.list → τ.vars x = σ.vars x) ∧
      (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧
      τ.out = σ.out := by
  have hSB := hS.slots_word
  have hB1 : (2 : ℕ) < B := by
    have := hS.base.arithmetic_word; have := F.prime.two_le; nlinarith
  have hkS : fn.k ∉ regNames r := hfn.reg _ (fn.mem 5 (by omega))
  have htS : fn.t ∉ regNames r := hfn.reg _ (fn.mem 3 (by omega))
  have hbS : fn.b ∉ regNames r := hfn.reg _ (fn.mem 6 (by omega))
  have hkW : fn.k ≠ q.WS := hfn.ws _ (fn.mem 5 (by omega))
  have htW : fn.t ≠ q.WS := hfn.ws _ (fn.mem 3 (by omega))
  have hbW : fn.b ≠ q.WS := hfn.ws _ (fn.mem 6 (by omega))
  have hkJ : fn.k ≠ q.j := hfn.j _ (fn.mem 5 (by omega))
  have hkN : fn.k ≠ q.N := hfn.N _ (fn.mem 5 (by omega))
  have hkm : fn.k ≠ fn.mj := hfn.ne 5 0 (by omega) (by omega) (by omega)
  have hkx : fn.k ≠ fn.xj := hfn.ne 5 1 (by omega) (by omega) (by omega)
  have hkt : fn.k ≠ fn.t := hfn.ne 5 3 (by omega) (by omega) (by omega)
  have hkb : fn.k ≠ fn.b := hfn.ne 5 6 (by omega) (by omega) (by omega)
  have htb : fn.t ≠ fn.b := hfn.ne 3 6 (by omega) (by omega) (by omega)
  have hnl : ∀ x, x ∉ fn.list → x ≠ fn.k ∧ x ≠ fn.t ∧ x ≠ fn.b ∧ x ≠ fn.mj ∧ x ≠ fn.xj :=
    fun x hx => ⟨fun e => hx (e ▸ fn.mem 5 (by omega)), fun e => hx (e ▸ fn.mem 3 (by omega)),
      fun e => hx (e ▸ fn.mem 6 (by omega)), fun e => hx (e ▸ fn.mem 0 (by omega)),
      fun e => hx (e ▸ fn.mem 1 (by omega))⟩
  -- the invariant
  let I : Env → Prop := fun τ =>
    Slots F r q.WS Sn B τ ∧ τ.vars fn.k ≤ k0 ∧
    SlotVec (val F r q.WS τ) av (powP cs xx (Q / 2 ^ τ.vars fn.k)) ∧
    (∀ s < Sn, s ≠ 1 → s ≠ 2 → s ≠ 3 → s ≠ 4 → (s < av ∨ av + D ≤ s) →
      (s < sv ∨ sv + D ≤ s) → (s < x1 ∨ x1 + D ≤ s) → (s < x2 ∨ x2 + D ≤ s) →
      val F r q.WS τ s = val F r q.WS σ s) ∧
    (∀ x, x ∉ regNames r → x ≠ q.j → x ≠ q.N → x ∉ fn.list → τ.vars x = σ.vars x) ∧
    (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧ τ.out = σ.out
  have hI0 : I σ := ⟨hS, by omega, by rw [hk]; exact hpa, fun _ _ _ _ _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
  have hdef : ∀ τ, I τ → ∃ v, (Cond.lt (.lit 0) (.var fn.k)).evalB B τ = some v := by
    intro τ hτ
    exact ⟨_, evalB_condLt (evalB_lit (by omega)) (evalB_var (by have := hτ.2.1; omega))⟩
  have hstep : ∀ τ, I τ → (Cond.lt (.lit 0) (.var fn.k)).evalB B τ = some true →
      ∃ τ', Run B (stepBody M q fn qr C Xv A S X1 X2 D) τ τ' (stepCost M C Xv A S X1 X2 D) ∧
        I τ' ∧ τ'.vars fn.k < τ.vars fn.k := by
    intro τ hτ hc
    obtain ⟨hSτ, hkτ, hpτ, hfτ, hxτ, haτ, hiτ, hoτ⟩ := hτ
    have hpos : 0 < τ.vars fn.k := by
      rw [evalB_condLt (evalB_lit (by omega)) (evalB_var (by omega))] at hc
      simpa using hc
    obtain ⟨k1, hk1⟩ : ∃ k1, τ.vars fn.k = k1 + 1 := ⟨τ.vars fn.k - 1, by omega⟩
    have hqτ : τ.vars qr = Q := by rw [hxτ qr hqr.1 hqr.2.1 hqr.2.2.1 hqr.2.2.2, hQ]
    set tq := Q / 2 ^ k1 with htq
    have htqB : tq ≤ Q := Nat.div_le_self _ _
    have htq0 : tq ≠ 0 := hkQ k1 (by omega)
    -- the three assignments
    have e1 : (Expr.bin .sub (.var fn.k) (.lit 1)).evalB B τ = some k1 := by
      have := evalB_bin (op := .sub) (evalB_var (σ := τ) (x := fn.k) (lt_of_le_of_lt hkτ hkB))
        (evalB_lit (σ := τ) (n := 1) (by omega)) (by simp only [Bop.apply]; omega)
      simpa [Bop.apply, hk1] using this
    set τa := τ.setVar fn.k k1 with hτa
    have e2 : (Expr.bin .shiftr (.var qr) (.var fn.k)).evalB B τa = some tq := by
      have hq' : τa.vars qr = Q := by
        have hqk : qr ≠ fn.k := fun e => hqr.2.2.2 (by rw [e]; exact fn.mem 5 (by omega))
        simp only [hτa, vars_setVar, if_neg hqk]
        exact hqτ
      have hk' : τa.vars fn.k = k1 := by simp [hτa]
      have h := evalB_bin (op := .shiftr) (evalB_var (σ := τa) (x := qr) (by rw [hq']; omega))
        (evalB_var (σ := τa) (x := fn.k) (by rw [hk']; omega))
        (by rw [hq', hk']; exact lt_of_le_of_lt (Nat.div_le_self _ _) hQB)
      rw [hq', hk'] at h
      exact h
    set τb := τa.setVar fn.t tq with hτb
    have hbq : tq - tq / 2 * 2 = tq % 2 := by omega
    have e3 : (Expr.bin .sub (.var fn.t) (.bin .mul (.bin .div (.var fn.t) (.lit 2)) (.lit 2))).evalB
        B τb = some (tq % 2) := by
      have ht' : τb.vars fn.t = tq := by simp [hτb]
      have h1 := evalB_bin (op := .div) (evalB_var (σ := τb) (x := fn.t) (by rw [ht']; exact lt_of_le_of_lt htqB hQB))
        (evalB_lit (σ := τb) (n := 2) (by omega))
        (by simp only [Bop.apply, ht']; exact lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_le_of_lt htqB hQB))
      have h2 := evalB_bin (op := .mul) h1 (evalB_lit (σ := τb) (n := 2) (by omega))
        (by simp only [Bop.apply, ht']; exact lt_of_le_of_lt (Nat.div_mul_le_self _ _) (lt_of_le_of_lt htqB hQB))
      have h3 := evalB_bin (op := .sub) (evalB_var (σ := τb) (x := fn.t) (by rw [ht']; exact lt_of_le_of_lt htqB hQB)) h2
        (by simp only [Bop.apply, ht']; exact lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_le_of_lt htqB hQB))
      simp only [Bop.apply, ht'] at h3
      rw [hbq] at h3
      exact h3
    set τc := τb.setVar fn.b (tq % 2) with hτc
    have hSc : Slots F r q.WS Sn B τc :=
      Slots.setVar F r (Slots.setVar F r (Slots.setVar F r hSτ hkS hkW k1) htS htW tq) hbS hbW
        (tq % 2)
    have hvc : ∀ s, val F r q.WS τc s = val F r q.WS τ s := fun s => by
      rw [hτc, val_setVar F r hbW, hτb, val_setVar F r htW, hτa, val_setVar F r hkW]
    have hxc : ∀ x, x ≠ fn.k → x ≠ fn.t → x ≠ fn.b → τc.vars x = τ.vars x := fun x h1 h2 h3 => by
      simp [hτc, hτb, hτa, vars_setVar, h1, h2, h3]
    have hlc : ∀ x ∈ l, τc.vars x = σ.vars x := fun x hx => by
      obtain ⟨n1, n2, n3, n4⟩ := hl x hx
      obtain ⟨a1, a2, a3, -, -⟩ := hnl x n4
      rw [hxc x a1 a2 a3, hxτ x n1 n2 n3 n4]
    have hcg : ∀ E : Expr, VarsIn l E → E.evalB B τc = E.evalB B σ := fun E hE =>
      evalB_congr_varsIn hlc E hE
    have keepσ : ∀ s < Sn, s ≠ 1 → s ≠ 2 → s ≠ 3 → s ≠ 4 → (s < av ∨ av + D ≤ s) →
        (s < sv ∨ sv + D ≤ s) → (s < x1 ∨ x1 + D ≤ s) → (s < x2 ∨ x2 + D ≤ s) →
        val F r q.WS τc s = val F r q.WS σ s := by
      intro s hs n1 n2 n3 n4 oa os o1 o2
      rw [hvc s, hfτ s hs n1 n2 n3 n4 oa os o1 o2]
    have hzc : val F r q.WS τc 0 = 0 := by
      rw [keepσ 0 (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]; exact hz
    have hcsc : SlotVec (val F r q.WS τc) cv cs := by
      intro j hj
      rw [keepσ (cv + j) (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
      exact hcs j hj
    have hxxc : SlotVec (val F r q.WS τc) xv xx := by
      intro j hj
      rw [keepσ (xv + j) (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
      exact hxx j hj
    have hpac : SlotVec (val F r q.WS τc) av (powP cs xx (Q / 2 ^ (k1 + 1))) := by
      intro j hj; rw [hvc, ← hk1]; exact hpτ j hj
    obtain ⟨τ', hr', hS', hv', hf', hx', ha', hi', ho'⟩ :=
      sqmul_run M q hq fn hfn l hl C Xv A S X1 X2 hC hXv hA hSe hX1 hX2 hSc
        (by rw [hcg C hC]; exact ecv) (by rw [hcg Xv hXv]; exact exv)
        (by rw [hcg A hA]; exact eav) (by rw [hcg S hSe]; exact esv)
        (by rw [hcg X1 hX1]; exact ex1) (by rw [hcg X2 hX2]; exact ex2) hD hzc h5 hcx hxa has
        hs1 h12 hfit cs xx _ hcsc hxxc hpac (bq := tq % 2) (by simp [hτc]) (by omega)
    have hk' : τ'.vars fn.k = k1 := by
      rw [hx' fn.k hkS hkJ hkN hkm hkx]; simp [hτc, hτb, hτa, hkt, hkb]
    refine ⟨τ', ?_, ⟨hS', by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
    · refine ((Run.assign e1).seq ((Run.assign e2).seq ((Run.assign e3).seq hr'))).mono ?_
      simp only [stepCost, Expr.size]; omega
    · rw [hk']
      intro j hj
      rw [hv' j hj, sqmulVal, powP_ne_zero cs xx htq0, htq, div_pow_succ]
    · intro s hs n1 n2 n3 n4 oa os o1 o2
      rw [hf' s hs n1 n2 n3 n4 oa os o1 o2, keepσ s hs n1 n2 n3 n4 oa os o1 o2]
    · intro x n1 n2 n3 n4
      obtain ⟨a1, a2, a3, a4, a5⟩ := hnl x n4
      rw [hx' x n1 n2 n3 a4 a5, hxc x a1 a2 a3, hxτ x n1 n2 n3 n4]
    · intro a h1 h2
      rw [ha' a h1 h2, ← haτ a h1 h2]; simp [hτc, hτb, hτa]
    · rw [hi', ← hiτ]; simp [hτc, hτb, hτa]
    · rw [ho', ← hoτ]; simp [hτc, hτb, hτa]
  obtain ⟨τ, hr, hI, hc⟩ := Run.while_count I (fun τ => τ.vars fn.k)
    (stepCost M C Xv A S X1 X2 D) hdef hstep hI0
  obtain ⟨hSτ, hkτ, hpτ, hfτ, hxτ, haτ, hiτ, hoτ⟩ := hI
  have hk0' : τ.vars fn.k = 0 := by
    rw [evalB_condLt (evalB_lit (by omega)) (evalB_var (by omega))] at hc
    simpa using hc
  refine ⟨τ, hr.mono ?_, hSτ, ?_, hfτ, hxτ, haτ, hiτ, hoτ⟩
  · apply le_of_eq; simp only [hk, Cond.size, Expr.size]; try ring
  · intro j hj
    have := hpτ j hj
    rw [hk0', pow_zero, Nat.div_one] at this
    exact this

/-! ## The Frobenius residue -/

/-- `S := 1`; `Xv := X·S`; `A := 1`; count the digits of `Q`; run the bit loop. -/
def frobCom (M : FieldMacros F r) (q : RNames) (fn : FNames) (qr : String)
    (C Xv A S X1 X2 : Expr) (D : ℕ) : Com :=
  .seq (oneCom M q fn.ci S D)
  (.seq (mulXCom M q fn.xj C S Xv D 1)
  (.seq (oneCom M q fn.ci A D)
  (.seq (.assign fn.t (.var qr))
  (.seq (.assign fn.s (.lit 0))
  (.seq (halveCom fn.t fn.s)
  (.seq (.assign fn.k (.var fn.s))
    (loopCom M q fn qr C Xv A S X1 X2 D)))))))

/-- The cost, for `Q` of binary size at most `sz`; monotone in `sz`. -/
def frobCost (M : FieldMacros F r) (C Xv A S X1 X2 : Expr) (D sz : ℕ) : ℕ :=
  oneCost M S D + (mulXCost M C S Xv D + (oneCost M A D + (2 + (2 + (12 * sz + 4 +
    (2 + ((4 + stepCost M C Xv A S X1 X2 D) * sz + 4)))))))

/-- **The Frobenius residue `X^Q mod m`.** -/
theorem frob_run (M : FieldMacros F r) (q : RNames) (hq : q.Valid r) (fn : FNames)
    (hfn : fn.Valid r q) (qr : String)
    (hqr : qr ∉ regNames r ∧ qr ≠ q.j ∧ qr ≠ q.N ∧ qr ∉ fn.list) (l : List String)
    (hl : ∀ x ∈ l, x ∉ regNames r ∧ x ≠ q.j ∧ x ≠ q.N ∧ x ∉ fn.list)
    (C Xv A S X1 X2 : Expr) (hC : VarsIn l C) (hXv : VarsIn l Xv) (hA : VarsIn l A)
    (hSe : VarsIn l S) (hX1 : VarsIn l X1) (hX2 : VarsIn l X2)
    {B Sn : ℕ} {σ : Env} (hS : Slots F r q.WS Sn B σ) {cv xv av sv x1 x2 D : ℕ}
    (ecv : C.evalB B σ = some cv) (exv : Xv.evalB B σ = some xv) (eav : A.evalB B σ = some av)
    (esv : S.evalB B σ = some sv) (ex1 : X1.evalB B σ = some x1) (ex2 : X2.evalB B σ = some x2)
    (hD : 1 ≤ D) (hz : val F r q.WS σ 0 = 0)
    (h5 : 5 ≤ cv) (hcx : cv + D ≤ xv) (hxa : xv + D ≤ av) (has : av + D ≤ sv)
    (hs1 : sv + D ≤ x1) (h12 : x1 + D ≤ x2) (hfit : x2 + D ≤ Sn)
    {Q : ℕ} (hQ : σ.vars qr = Q) (hQB : Q < B)
    (cs : Vector K D) (hcs : SlotVec (val F r q.WS σ) cv cs) :
    ∃ τ, Run B (frobCom M q fn qr C Xv A S X1 X2 D) σ τ
        (frobCost M C Xv A S X1 X2 D (Nat.size Q)) ∧
      Slots F r q.WS Sn B τ ∧ SlotVec (val F r q.WS τ) av (frobeniusResidue cs Q).1 ∧
      (∀ s < Sn, s ≠ 1 → s ≠ 2 → s ≠ 3 → s ≠ 4 → (s < xv ∨ xv + D ≤ s) →
        (s < av ∨ av + D ≤ s) → (s < sv ∨ sv + D ≤ s) → (s < x1 ∨ x1 + D ≤ s) →
        (s < x2 ∨ x2 + D ≤ s) → val F r q.WS τ s = val F r q.WS σ s) ∧
      (∀ x, x ∉ regNames r → x ≠ q.j → x ≠ q.N → x ∉ fn.list → τ.vars x = σ.vars x) ∧
      (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧
      τ.out = σ.out := by
  have hSB := hS.slots_word
  have hB2 : (2 : ℕ) < B := by
    have := hS.base.arithmetic_word; have := F.prime.two_le; nlinarith
  have hciS : fn.ci ∉ regNames r := hfn.reg _ (fn.mem 2 (by omega))
  have hxS : fn.xj ∉ regNames r := hfn.reg _ (fn.mem 1 (by omega))
  have htS : fn.t ∉ regNames r := hfn.reg _ (fn.mem 3 (by omega))
  have hsS : fn.s ∉ regNames r := hfn.reg _ (fn.mem 4 (by omega))
  have hkS : fn.k ∉ regNames r := hfn.reg _ (fn.mem 5 (by omega))
  have hciW : fn.ci ≠ q.WS := hfn.ws _ (fn.mem 2 (by omega))
  have hxW : fn.xj ≠ q.WS := hfn.ws _ (fn.mem 1 (by omega))
  have htW : fn.t ≠ q.WS := hfn.ws _ (fn.mem 3 (by omega))
  have hsW : fn.s ≠ q.WS := hfn.ws _ (fn.mem 4 (by omega))
  have hkW : fn.k ≠ q.WS := hfn.ws _ (fn.mem 5 (by omega))
  have hts : fn.t ≠ fn.s := hfn.ne 3 4 (by omega) (by omega) (by omega)
  have hks : fn.k ≠ fn.s := hfn.ne 5 4 (by omega) (by omega) (by omega)
  have hkt : fn.k ≠ fn.t := hfn.ne 5 3 (by omega) (by omega) (by omega)
  have hnl : ∀ x, x ∉ fn.list → x ≠ fn.ci ∧ x ≠ fn.xj ∧ x ≠ fn.t ∧ x ≠ fn.s ∧ x ≠ fn.k :=
    fun x hx => ⟨fun e => hx (e ▸ fn.mem 2 (by omega)), fun e => hx (e ▸ fn.mem 1 (by omega)),
      fun e => hx (e ▸ fn.mem 3 (by omega)), fun e => hx (e ▸ fn.mem 4 (by omega)),
      fun e => hx (e ▸ fn.mem 5 (by omega))⟩
  have hl1 : ∀ x ∈ l, x ∉ regNames r ∧ x ≠ fn.ci := fun x hx =>
    ⟨(hl x hx).1, (hnl x (hl x hx).2.2.2).1⟩
  have hlx : ∀ x ∈ l, x ∉ regNames r ∧ x ≠ fn.xj := fun x hx =>
    ⟨(hl x hx).1, (hnl x (hl x hx).2.2.2).2.1⟩
  -- `S := 1`
  obtain ⟨τ1, hr1, hS1, hv1, hf1, hx1, ha1, hi1, ho1⟩ :=
    one_run M q fn.ci hciS hciW l hl1 S hSe hS esv hD hz (by omega) (by omega)
  have hcg1 : ∀ E : Expr, VarsIn l E → E.evalB B τ1 = E.evalB B σ := fun E hE =>
    evalB_congr_varsIn (fun x hx => hx1 x (hl1 x hx).1 (hl1 x hx).2) E hE
  have hz1 : val F r q.WS τ1 0 = 0 := by rw [hf1 0 (by omega) (Or.inl (by omega))]; exact hz
  have hcs1 : SlotVec (val F r q.WS τ1) cv cs := fun k hk => by
    rw [hf1 (cv + k) (by omega) (Or.inl (by omega))]; exact hcs k hk
  -- `Xv := X · S`
  obtain ⟨τ2, hr2, hS2, hv2, hf2, hx2, ha2, hi2, ho2⟩ :=
    mulX_run M q fn.xj hxS hxW l hlx C S Xv hC hSe hXv hS1 (by rw [hcg1 C hC]; exact ecv)
      (by rw [hcg1 S hSe]; exact esv) (by rw [hcg1 Xv hXv]; exact exv) (T := 1) hD hz1
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inr hcx) (Or.inl (by omega))
  set xx := (mulX cs (oneVec (k := K) D)).1 with hxxdef
  have hxx2 : SlotVec (val F r q.WS τ2) xv xx := fun k hk => by
    rw [hv2 k hk]; exact mulX_entry hD _ cs (oneVec D) hcs1 hv1 k hk
  have hcg2 : ∀ E : Expr, VarsIn l E → E.evalB B τ2 = E.evalB B σ := fun E hE => by
    rw [evalB_congr_varsIn (fun x hx => hx2 x (hlx x hx).1 (hlx x hx).2) E hE, hcg1 E hE]
  have keep2 : ∀ s < Sn, s ≠ 1 → (s < xv ∨ xv + D ≤ s) → (s < sv ∨ sv + D ≤ s) →
      val F r q.WS τ2 s = val F r q.WS σ s := fun s hs n1 ox os => by
    rw [hf2 s hs n1 ox, hf1 s hs os]
  -- `A := 1`
  obtain ⟨τ3, hr3, hS3, hv3, hf3, hx3, ha3, hi3, ho3⟩ :=
    one_run M q fn.ci hciS hciW l hl1 A hA hS2 (by rw [hcg2 A hA]; exact eav) hD
      (by rw [keep2 0 (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega))]; exact hz)
      (by omega) (by omega)
  have hcg3 : ∀ E : Expr, VarsIn l E → E.evalB B τ3 = E.evalB B σ := fun E hE => by
    rw [evalB_congr_varsIn (fun x hx => hx3 x (hl1 x hx).1 (hl1 x hx).2) E hE, hcg2 E hE]
  have hqv : ∀ τ : Env, (∀ x, x ∉ regNames r → x ≠ q.j → x ≠ q.N → x ∉ fn.list →
      τ.vars x = σ.vars x) → τ.vars qr = Q := fun τ h => by
    rw [h qr hqr.1 hqr.2.1 hqr.2.2.1 hqr.2.2.2, hQ]
  have hq3 : τ3.vars qr = Q := by
    have n := hnl qr hqr.2.2.2
    rw [hx3 qr hqr.1 n.1, hx2 qr hqr.1 n.2.1, hx1 qr hqr.1 n.1, hQ]
  -- the digit count
  have ea4 : (Expr.var qr).evalB B τ3 = some Q := by rw [← hq3]; exact evalB_var (by omega)
  set τ4 := τ3.setVar fn.t Q with hτ4
  set τ5 := τ4.setVar fn.s 0 with hτ5
  have hS5 : Slots F r q.WS Sn B τ5 :=
    Slots.setVar F r (Slots.setVar F r hS3 htS htW Q) hsS hsW 0
  obtain ⟨τ6, sv0, hr6, hS6, hs6, hQ0, hQne, hsz, hx6, hv6, ha6, hi6, ho6⟩ :=
    halve_run q fn.t fn.s htS hsS htW hsW hts hS5 (by simp [hτ5, hτ4, hts])
      (by simp [hτ5]) hQB hB2
  have hsvB : sv0 < B := lt_of_le_of_lt (hsz.trans (size_le_self Q)) hQB
  have ea7 : (Expr.var fn.s).evalB B τ6 = some sv0 := by rw [← hs6]; exact evalB_var (by omega)
  set τ7 := τ6.setVar fn.k sv0 with hτ7
  have hS7 : Slots F r q.WS Sn B τ7 := Slots.setVar F r hS6 hkS hkW sv0
  -- what the loop starts from
  have hv7 : ∀ u, val F r q.WS τ7 u = val F r q.WS τ3 u := fun u => by
    rw [hτ7, val_setVar F r hkW, hv6 u, hτ5, val_setVar F r hsW, hτ4, val_setVar F r htW]
  have hx7 : ∀ x, x ≠ fn.t → x ≠ fn.s → x ≠ fn.k → τ7.vars x = τ3.vars x := fun x a b c => by
    rw [hτ7, vars_setVar, if_neg c, hx6 x a b]; simp [hτ5, hτ4, a, b]
  have hcg7 : ∀ E : Expr, VarsIn l E → E.evalB B τ7 = E.evalB B σ := fun E hE => by
    rw [evalB_congr_varsIn (fun x hx => by
      obtain ⟨-, -, a, b, c⟩ := hnl x (hl x hx).2.2.2
      exact hx7 x a b c) E hE, hcg3 E hE]
  have keep3 : ∀ s < Sn, s ≠ 1 → (s < xv ∨ xv + D ≤ s) → (s < av ∨ av + D ≤ s) →
      (s < sv ∨ sv + D ≤ s) → val F r q.WS τ7 s = val F r q.WS σ s := fun s hs n1 ox oa os => by
    rw [hv7 s, hf3 s hs oa, keep2 s hs n1 ox os]
  have hq7 : τ7.vars qr = Q := by
    have n := hnl qr hqr.2.2.2
    rw [hx7 qr n.2.2.1 n.2.2.2.1 n.2.2.2.2, hq3]
  obtain ⟨τ, hr, hSτ, hvτ, hfτ, hxτ, haτ, hiτ, hoτ⟩ :=
    loop_run M q hq fn hfn qr hqr l hl C Xv A S X1 X2 hC hXv hA hSe hX1 hX2 hS7
      (by rw [hcg7 C hC]; exact ecv) (by rw [hcg7 Xv hXv]; exact exv)
      (by rw [hcg7 A hA]; exact eav) (by rw [hcg7 S hSe]; exact esv)
      (by rw [hcg7 X1 hX1]; exact ex1) (by rw [hcg7 X2 hX2]; exact ex2) hD
      (by rw [keep3 0 (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega))]; exact hz) h5 hcx hxa has hs1 h12 hfit cs xx
      (fun k hk => by
        rw [keep3 (cv + k) (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega))]; exact hcs k hk)
      (fun k hk => by rw [hv7, hf3 (xv + k) (by omega) (Or.inl (by omega))]; exact hxx2 k hk)
      hq7 hQB (by simp [hτ7]) hQne hsvB
      (fun k hk => by rw [hv7, hQ0, powP_zero]; exact hv3 k hk)
  refine ⟨τ, ?_, hSτ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (hr1.seq (hr2.seq (hr3.seq ((Run.assign ea4).seq ((Run.assign
      (evalB_lit (σ := τ4) (n := 0) (by omega))).seq (hr6.seq ((Run.assign ea7).seq
        hr))))))).mono ?_
    unfold frobCost
    simp only [Expr.size]
    have := Nat.mul_le_mul_left (4 + stepCost M C Xv A S X1 X2 D) hsz
    omega
  · intro k hk
    rw [frobeniusResidue_powP]; exact hvτ k hk
  · intro s hs n1 n2 n3 n4 ox oa os o1 o2
    rw [hfτ s hs n1 n2 n3 n4 oa os o1 o2, keep3 s hs n1 ox oa os]
  · intro x n1 n2 n3 n4
    obtain ⟨a1, a2, a3, a4, a5⟩ := hnl x n4
    rw [hxτ x n1 n2 n3 n4, hx7 x a3 a4 a5, hx3 x n1 a1, hx2 x n1 a2, hx1 x n1 a1]
  · intro a h1 h2
    have e6 : τ7.arrs = τ3.arrs := by
      rw [hτ7, arrs_setVar, ha6, hτ5, arrs_setVar, hτ4, arrs_setVar]
    rw [haτ a h1 h2, e6, ha3 a h1 h2, ha2 a h1 h2, ha1 a h1 h2]
  · have e6 : τ7.inp = τ3.inp := by rw [hτ7, inp_setVar, hi6, hτ5, inp_setVar, hτ4, inp_setVar]
    rw [hiτ, e6, hi3, hi2, hi1]
  · have e6 : τ7.out = τ3.out := by rw [hτ7, out_setVar, ho6, hτ5, out_setVar, hτ4, out_setVar]
    rw [hoτ, e6, ho3, ho2, ho1]

end Mathproof.Problem18ClaudeIMPFrobenius20261001
end

-- Module 816/1686: Mathproof.Meta.Problem18Claude.Problem18ComponentParameters20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Item 6, part 1: formula toolkit and the canonical component-parameter template

A component of a system of degree `≤ d` in `n` variables is encoded by a pivot list
`S : Fin k → Fin c_E` and a matrix `U : Fin k → Fin c_E → L` of coefficient vectors over the
monomial box of degree `E = componentSep n d`, normalised by `U i (S j) = δ_ij`.  The template
`psi` is a `Formula ℤ` whose free variables are the input coefficients followed by the entries of
`U`; its exact semantics over every field is `IsParam` below.  The geometric meaning of `IsParam`
(bijection with components, Frobenius rationality) is proved in the companion module.
-/

namespace Mathproof.Problem18ComponentParameters20261001

open MvPolynomial
open Mathproof.Problem18BoundedEncoding20260930
open Mathproof.Problem18SpecializationSafeElimination20261001
open Mathproof.Problem18QuantifiedFormulaElimination20261001
open Mathproof.Problem18DenseMonomialEnumeration20260930
open Mathproof.Problem18PolynomialCompression20261001

/-! ### Connectives -/

section Connectives

variable {R : Type*} [CommRing R] {L : Type*} [Field L] (f : R →+* L)

def fTrue {m : ℕ} : Formula R m := .neg .falsum
def fAnd {m : ℕ} (φ ψ : Formula R m) : Formula R m := .neg (.disj (.neg φ) (.neg ψ))
def fOr {m : ℕ} (φ ψ : Formula R m) : Formula R m := .disj φ ψ
def fImp {m : ℕ} (φ ψ : Formula R m) : Formula R m := .disj (.neg φ) ψ
def fAll {m : ℕ} (φ : Formula R (m+1)) : Formula R m := .neg (.ex (.neg φ))
def fEq {m : ℕ} (p : PolyExpr (Fin m) R) : Formula R m := .zero p
def fNe {m : ℕ} (p : PolyExpr (Fin m) R) : Formula R m := .neg (.zero p)

def fConj {m : ℕ} : List (Formula R m) → Formula R m
  | [] => fTrue
  | φ :: l => fAnd φ (fConj l)

theorem holds_true {m : ℕ} (x : Fin m → L) : (fTrue : Formula R m).Holds f x := by
  simp only [fTrue, Formula.Holds, not_false_eq_true]

theorem holds_and {m : ℕ} (φ ψ : Formula R m) (x : Fin m → L) :
    (fAnd φ ψ).Holds f x ↔ φ.Holds f x ∧ ψ.Holds f x := by
  simp only [fAnd, Formula.Holds]
  tauto

theorem holds_or {m : ℕ} (φ ψ : Formula R m) (x : Fin m → L) :
    (fOr φ ψ).Holds f x ↔ φ.Holds f x ∨ ψ.Holds f x := by
  simp only [fOr, Formula.Holds]

theorem holds_imp {m : ℕ} (φ ψ : Formula R m) (x : Fin m → L) :
    (fImp φ ψ).Holds f x ↔ (φ.Holds f x → ψ.Holds f x) := by
  simp only [fImp, Formula.Holds]
  tauto

theorem holds_all {m : ℕ} (φ : Formula R (m+1)) (x : Fin m → L) :
    (fAll φ).Holds f x ↔ ∀ a : L, φ.Holds f (Fin.cons a x) := by
  simp only [fAll, Formula.Holds, not_exists, not_not]

theorem holds_eq {m : ℕ} (p : PolyExpr (Fin m) R) (x : Fin m → L) :
    (fEq p).Holds f x ↔ interpret f x p = 0 := by
  simp only [fEq, Formula.Holds]

theorem holds_ne {m : ℕ} (p : PolyExpr (Fin m) R) (x : Fin m → L) :
    (fNe p).Holds f x ↔ interpret f x p ≠ 0 := by
  simp only [fNe, Formula.Holds]

theorem holds_conj {m : ℕ} (l : List (Formula R m)) (x : Fin m → L) :
    (fConj l).Holds f x ↔ ∀ φ ∈ l, φ.Holds f x := by
  induction l with
  | nil => simp only [fConj, List.not_mem_nil, false_imp_iff, implies_true, iff_true]
           exact holds_true f x
  | cons φ l ih => simp only [fConj, holds_and, ih, List.mem_cons, forall_eq_or_imp]

theorem holds_conj_ofFn {m k : ℕ} (g : Fin k → Formula R m) (x : Fin m → L) :
    (fConj (List.ofFn g)).Holds f x ↔ ∀ i, (g i).Holds f x := by
  rw [holds_conj]
  simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]

end Connectives

/-! ### Quantifier blocks -/

section Blocks

variable {R : Type*} [CommRing R] {L : Type*} [Field L] (f : R →+* L)

/-- Environment after a block of `k` quantified variables. -/
def extEnv {m : ℕ} (x : Fin m → L) : (k : ℕ) → (Fin k → L) → Fin (m + k) → L
  | 0, _ => x
  | k+1, y => Fin.cons (y (Fin.last k)) (extEnv x k (Fin.init y))

def exBlock {m : ℕ} : (k : ℕ) → Formula R (m + k) → Formula R m
  | 0, φ => φ
  | k+1, φ => exBlock k (.ex φ)

def allBlock {m : ℕ} : (k : ℕ) → Formula R (m + k) → Formula R m
  | 0, φ => φ
  | k+1, φ => allBlock k (fAll φ)

/-- Index of an outer variable inside a block. -/
def oldIdx {m : ℕ} : (k : ℕ) → Fin m → Fin (m + k)
  | 0, i => i
  | k+1, i => (oldIdx k i).succ

/-- Index of a block variable. -/
def newIdx {m : ℕ} : (k : ℕ) → Fin k → Fin (m + k)
  | 0, j => j.elim0
  | k+1, j => if h : (j : ℕ) = k then ⟨0, Nat.succ_pos _⟩ else (newIdx k ⟨j, by omega⟩).succ

theorem extEnv_oldIdx {m : ℕ} (x : Fin m → L) :
    ∀ (k : ℕ) (y : Fin k → L) (i : Fin m), extEnv x k y (oldIdx k i) = x i := by
  intro k
  induction k with
  | zero => intro y i; rfl
  | succ k ih =>
    intro y i
    simp only [extEnv, oldIdx, Fin.cons_succ]
    exact ih _ i

theorem extEnv_newIdx {m : ℕ} (x : Fin m → L) :
    ∀ (k : ℕ) (y : Fin k → L) (j : Fin k), extEnv x k y (newIdx k j) = y j := by
  intro k
  induction k with
  | zero => intro y j; exact j.elim0
  | succ k ih =>
    intro y j
    by_cases h : (j : ℕ) = k
    · have hj : j = Fin.last k := Fin.ext h
      subst hj
      simp only [newIdx, Fin.val_last, dite_true]
      rfl
    · simp only [newIdx, h, dite_false, extEnv, Fin.cons_succ]
      rw [ih]
      simp only [Fin.init]
      congr 1

theorem holds_exBlock {m : ℕ} :
    ∀ (k : ℕ) (φ : Formula R (m + k)) (x : Fin m → L),
      (exBlock k φ).Holds f x ↔ ∃ y : Fin k → L, φ.Holds f (extEnv x k y) := by
  intro k
  induction k with
  | zero =>
    intro φ x
    exact ⟨fun h => ⟨Fin.elim0, h⟩, fun ⟨_, h⟩ => h⟩
  | succ k ih =>
    intro φ x
    rw [exBlock, ih]
    constructor
    · rintro ⟨y, hy⟩
      simp only [Formula.Holds] at hy
      obtain ⟨a, ha⟩ := hy
      refine ⟨Fin.snoc y a, ?_⟩
      simp only [extEnv, Fin.snoc_last, Fin.init_snoc]
      exact ha
    · rintro ⟨y, hy⟩
      refine ⟨Fin.init y, ?_⟩
      simp only [Formula.Holds]
      exact ⟨y (Fin.last k), hy⟩

theorem holds_allBlock {m : ℕ} :
    ∀ (k : ℕ) (φ : Formula R (m + k)) (x : Fin m → L),
      (allBlock k φ).Holds f x ↔ ∀ y : Fin k → L, φ.Holds f (extEnv x k y) := by
  intro k
  induction k with
  | zero =>
    intro φ x
    exact ⟨fun h _ => h, fun h => h Fin.elim0⟩
  | succ k ih =>
    intro φ x
    rw [allBlock, ih]
    constructor
    · intro h y
      have := (holds_all f φ _).mp (h (Fin.init y)) (y (Fin.last k))
      exact this
    · intro h y
      rw [holds_all]
      intro a
      have := h (Fin.snoc y a)
      simp only [extEnv, Fin.snoc_last, Fin.init_snoc] at this
      exact this

end Blocks

/-! ### Polynomial expressions over the monomial box -/

section Expressions

variable {R : Type*} [CommRing R] {L : Type*} [Field L] (f : R →+* L)

/-- Size of the monomial box of degree `E` in `n` variables. -/
abbrev boxSize (n E : ℕ) : ℕ := (boundedExponents n E).length

def powExpr {σ : Type*} (v : σ) : ℕ → PolyExpr σ R
  | 0 => .const 1
  | e+1 => .mul (.var v) (powExpr v e)

def monExpr {σ : Type*} {n : ℕ} (xv : Fin n → σ) (a : Fin n →₀ ℕ) : PolyExpr σ R :=
  (List.finRange n).foldr (fun i acc => .mul (powExpr (xv i) (a i)) acc) (.const 1)

/-- The polynomial with coefficient variables `cv` over the box, evaluated at variables `xv`. -/
def boxExpr {σ : Type*} (n E : ℕ) (cv : Fin (boxSize n E) → σ) (xv : Fin n → σ) : PolyExpr σ R :=
  PolyExpr.sum ((List.finRange (boxSize n E)).map fun j =>
    .mul (.var (cv j)) (monExpr xv ((boundedExponents n E)[j.val])))

theorem interpret_powExpr {σ : Type*} (x : σ → L) (v : σ) :
    ∀ e : ℕ, interpret f x (powExpr v e : PolyExpr σ R) = x v ^ e := by
  intro e
  induction e with
  | zero => simp [powExpr, interpret]
  | succ e ih => simp only [powExpr, interpret, ih]; ring

theorem interpret_foldr {σ : Type*} {n : ℕ} (x : σ → L) (xv : Fin n → σ) (a : Fin n →₀ ℕ)
    (l : List (Fin n)) :
    interpret f x (l.foldr (fun i acc => .mul (powExpr (xv i) (a i)) acc) (.const 1) :
      PolyExpr σ R) = (l.map fun i => x (xv i) ^ a i).prod := by
  induction l with
  | nil => simp [interpret]
  | cons i l ih =>
    simp only [List.foldr_cons, interpret, interpret_powExpr, List.map_cons, List.prod_cons, ih]

theorem interpret_monExpr {σ : Type*} {n : ℕ} (x : σ → L) (xv : Fin n → σ) (a : Fin n →₀ ℕ) :
    interpret f x (monExpr xv a : PolyExpr σ R) = ∏ i : Fin n, x (xv i) ^ a i := by
  rw [monExpr, interpret_foldr, Fin.prod_univ_def]

theorem interpret_sum {σ : Type*} (x : σ → L) (ps : List (PolyExpr σ R)) :
    interpret f x (PolyExpr.sum ps) = (ps.map (interpret f x)).sum := by
  induction ps with
  | nil => simp [PolyExpr.sum, PolyExpr.zero, interpret]
  | cons p ps ih => simp [PolyExpr.sum, interpret, ih]

theorem denseEval_apply {n E : ℕ} (y : Fin n → L) (v : Fin (boxSize n E) → L) :
    denseEval y v = ∑ i, (∏ j, y j ^ ((boundedExponents n E)[i.val]) j) * v i := by
  simp only [denseEval, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    smul_eq_mul]

theorem interpret_boxExpr {σ : Type*} (n E : ℕ) (x : σ → L) (cv : Fin (boxSize n E) → σ)
    (xv : Fin n → σ) :
    interpret f x (boxExpr n E cv xv : PolyExpr σ R) = denseEval (x ∘ xv) (x ∘ cv) := by
  rw [boxExpr, interpret_sum, List.map_map, ← Fin.sum_univ_def, denseEval_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Function.comp_apply, interpret, interpret_monExpr]
  ring

end Expressions

/-! ### Sub-formulas with their semantics -/

section Pieces

variable {L : Type*} [Field L]

/-- All rows `U i` vanish at the point `xv`. -/
def rowsZero {m k : ℕ} (n E : ℕ) (Uv : Fin k → Fin (boxSize n E) → Fin m) (xv : Fin n → Fin m) :
    Formula ℤ m :=
  fConj (List.ofFn fun i => fEq (boxExpr n E (Uv i) xv))

theorem holds_rowsZero {m k : ℕ} (n E : ℕ) (Uv : Fin k → Fin (boxSize n E) → Fin m)
    (xv : Fin n → Fin m) (env : Fin m → L) :
    (rowsZero n E Uv xv).Holds (Int.castRingHom L) env ↔
      ∀ i, denseEval (fun t => env (xv t)) (fun j => env (Uv i j)) = 0 := by
  rw [rowsZero, holds_conj_ofFn]
  simp only [holds_eq, interpret_boxExpr]
  rfl

/-- The polynomial `p` vanishes on the common zeros of the rows `U`. -/
def vanishY {m k : ℕ} (n E E' : ℕ) (Uv : Fin k → Fin (boxSize n E) → Fin m)
    (pv : Fin (boxSize n E') → Fin m) : Formula ℤ m :=
  allBlock n (fImp (rowsZero n E (fun i j => oldIdx n (Uv i j)) (newIdx n))
    (fEq (boxExpr n E' (fun j => oldIdx n (pv j)) (newIdx n))))

theorem holds_vanishY {m k : ℕ} (n E E' : ℕ) (Uv : Fin k → Fin (boxSize n E) → Fin m)
    (pv : Fin (boxSize n E') → Fin m) (env : Fin m → L) :
    (vanishY n E E' Uv pv).Holds (Int.castRingHom L) env ↔
      ∀ x : Fin n → L, (∀ i, denseEval x (fun j => env (Uv i j)) = 0) →
        denseEval x (fun j => env (pv j)) = 0 := by
  rw [vanishY, holds_allBlock]
  refine forall_congr' fun x => ?_
  rw [holds_imp, holds_rowsZero, holds_eq, interpret_boxExpr]
  simp only [Function.comp_def, extEnv_oldIdx, extEnv_newIdx]

/-- The product `p q` vanishes on the common zeros of the rows `U`. -/
def prodVanishY {m k : ℕ} (n E E' : ℕ) (Uv : Fin k → Fin (boxSize n E) → Fin m)
    (pv qv : Fin (boxSize n E') → Fin m) : Formula ℤ m :=
  allBlock n (fImp (rowsZero n E (fun i j => oldIdx n (Uv i j)) (newIdx n))
    (fEq (.mul (boxExpr n E' (fun j => oldIdx n (pv j)) (newIdx n))
      (boxExpr n E' (fun j => oldIdx n (qv j)) (newIdx n)))))

theorem holds_prodVanishY {m k : ℕ} (n E E' : ℕ) (Uv : Fin k → Fin (boxSize n E) → Fin m)
    (pv qv : Fin (boxSize n E') → Fin m) (env : Fin m → L) :
    (prodVanishY n E E' Uv pv qv).Holds (Int.castRingHom L) env ↔
      ∀ x : Fin n → L, (∀ i, denseEval x (fun j => env (Uv i j)) = 0) →
        denseEval x (fun j => env (pv j)) * denseEval x (fun j => env (qv j)) = 0 := by
  rw [prodVanishY, holds_allBlock]
  refine forall_congr' fun x => ?_
  rw [holds_imp, holds_rowsZero, holds_eq]
  simp only [interpret, interpret_boxExpr, Function.comp_def, extEnv_oldIdx, extEnv_newIdx]

/-- Normalisation `U i (S j) = δ_ij`. -/
def pivotCond {m k : ℕ} (c : ℕ) (Uv : Fin k → Fin c → Fin m) (S : Fin k → Fin c) :
    Formula ℤ m :=
  fConj (List.ofFn fun i => fConj (List.ofFn fun j =>
    fEq (.add (.var (Uv i (S j))) (.const (if i = j then -1 else 0)))))

theorem holds_pivotCond {m k : ℕ} (c : ℕ) (Uv : Fin k → Fin c → Fin m) (S : Fin k → Fin c)
    (env : Fin m → L) :
    (pivotCond c Uv S).Holds (Int.castRingHom L) env ↔
      ∀ i j, env (Uv i (S j)) = if i = j then 1 else 0 := by
  rw [pivotCond, holds_conj_ofFn]
  refine forall_congr' fun i => ?_
  rw [holds_conj_ofFn]
  refine forall_congr' fun j => ?_
  rw [holds_eq]
  simp only [interpret]
  split_ifs <;> simp [add_neg_eq_zero]

/-- Closedness: every box polynomial vanishing on the zeros of `U` is in the span of `U`. -/
def closedCond {m k : ℕ} (n E : ℕ) (Uv : Fin k → Fin (boxSize n E) → Fin m)
    (S : Fin k → Fin (boxSize n E)) : Formula ℤ m :=
  allBlock (boxSize n E) (fImp
    (vanishY n E E (fun i j => oldIdx (boxSize n E) (Uv i j)) (newIdx (boxSize n E)))
    (fConj (List.ofFn fun j => fEq (PolyExpr.sub (.var (newIdx (boxSize n E) j))
      (PolyExpr.sum (List.ofFn fun i =>
        .mul (.var (newIdx (boxSize n E) (S i))) (.var (oldIdx (boxSize n E) (Uv i j)))))))))

theorem interpret_sum_ofFn {σ : Type*} {k : ℕ} (x : σ → L) (g : Fin k → PolyExpr σ ℤ) :
    interpret (Int.castRingHom L) x (PolyExpr.sum (List.ofFn g)) =
      ∑ i, interpret (Int.castRingHom L) x (g i) := by
  rw [interpret_sum, List.map_ofFn, List.sum_ofFn]
  rfl

theorem holds_closedCond {m k : ℕ} (n E : ℕ) (Uv : Fin k → Fin (boxSize n E) → Fin m)
    (S : Fin k → Fin (boxSize n E)) (env : Fin m → L) :
    (closedCond n E Uv S).Holds (Int.castRingHom L) env ↔
      ∀ v : Fin (boxSize n E) → L,
        (∀ x : Fin n → L, (∀ i, denseEval x (fun j => env (Uv i j)) = 0) → denseEval x v = 0) →
          ∀ j, v j = ∑ i, v (S i) * env (Uv i j) := by
  rw [closedCond, holds_allBlock]
  refine forall_congr' fun v => ?_
  rw [holds_imp, holds_vanishY, holds_conj_ofFn]
  simp only [holds_eq, interpret_sub, interpret_sum_ofFn, interpret, extEnv_oldIdx,
    extEnv_newIdx, sub_eq_zero]

/-- The zeros of `U` lie in the zeros of the input rows `F`. -/
def containCond {m k s : ℕ} (n d E : ℕ) (Fv : Fin s → Fin (boxSize n d) → Fin m)
    (Uv : Fin k → Fin (boxSize n E) → Fin m) : Formula ℤ m :=
  allBlock n (fImp (rowsZero n E (fun i j => oldIdx n (Uv i j)) (newIdx n))
    (rowsZero n d (fun r j => oldIdx n (Fv r j)) (newIdx n)))

theorem holds_containCond {m k s : ℕ} (n d E : ℕ) (Fv : Fin s → Fin (boxSize n d) → Fin m)
    (Uv : Fin k → Fin (boxSize n E) → Fin m) (env : Fin m → L) :
    (containCond n d E Fv Uv).Holds (Int.castRingHom L) env ↔
      ∀ x : Fin n → L, (∀ i, denseEval x (fun j => env (Uv i j)) = 0) →
        ∀ r, denseEval x (fun j => env (Fv r j)) = 0 := by
  rw [containCond, holds_allBlock]
  refine forall_congr' fun x => ?_
  rw [holds_imp, holds_rowsZero, holds_rowsZero]
  simp only [extEnv_oldIdx, extEnv_newIdx]

/-- Irreducibility test in degree `T`. -/
def irredCond {m k : ℕ} (n E T : ℕ) (Uv : Fin k → Fin (boxSize n E) → Fin m) : Formula ℤ m :=
  allBlock (boxSize n T) (allBlock (boxSize n T) (fImp
    (prodVanishY n E T (fun i j => oldIdx (boxSize n T) (oldIdx (boxSize n T) (Uv i j)))
      (fun j => oldIdx (boxSize n T) (newIdx (boxSize n T) j)) (newIdx (boxSize n T)))
    (fOr (vanishY n E T (fun i j => oldIdx (boxSize n T) (oldIdx (boxSize n T) (Uv i j)))
        (fun j => oldIdx (boxSize n T) (newIdx (boxSize n T) j)))
      (vanishY n E T (fun i j => oldIdx (boxSize n T) (oldIdx (boxSize n T) (Uv i j)))
        (newIdx (boxSize n T))))))

theorem holds_irredCond {m k : ℕ} (n E T : ℕ) (Uv : Fin k → Fin (boxSize n E) → Fin m)
    (env : Fin m → L) :
    (irredCond n E T Uv).Holds (Int.castRingHom L) env ↔
      ∀ p q : Fin (boxSize n T) → L,
        (∀ x : Fin n → L, (∀ i, denseEval x (fun j => env (Uv i j)) = 0) →
          denseEval x p * denseEval x q = 0) →
        (∀ x : Fin n → L, (∀ i, denseEval x (fun j => env (Uv i j)) = 0) → denseEval x p = 0) ∨
        (∀ x : Fin n → L, (∀ i, denseEval x (fun j => env (Uv i j)) = 0) → denseEval x q = 0) := by
  rw [irredCond, holds_allBlock]
  refine forall_congr' fun p => ?_
  rw [holds_allBlock]
  refine forall_congr' fun q => ?_
  rw [holds_imp, holds_prodVanishY, holds_or, holds_vanishY, holds_vanishY]
  simp only [extEnv_oldIdx, extEnv_newIdx]

/-- The zeros of `U` are not in the closure of the rest of the zeros of `F`: some `h` of
degree `D` vanishes on the zeros of `F` off the zeros of `U` but not on all zeros of `U`. -/
def isolCond {m k s : ℕ} (n d E D : ℕ) (Fv : Fin s → Fin (boxSize n d) → Fin m)
    (Uv : Fin k → Fin (boxSize n E) → Fin m) : Formula ℤ m :=
  exBlock (boxSize n D) (fAnd
    (allBlock n (fImp
      (rowsZero n d (fun r j => oldIdx n (oldIdx (boxSize n D) (Fv r j))) (newIdx n))
      (fOr (rowsZero n E (fun i j => oldIdx n (oldIdx (boxSize n D) (Uv i j))) (newIdx n))
        (fEq (boxExpr n D (fun j => oldIdx n (newIdx (boxSize n D) j)) (newIdx n))))))
    (exBlock n (fAnd
      (rowsZero n E (fun i j => oldIdx n (oldIdx (boxSize n D) (Uv i j))) (newIdx n))
      (fNe (boxExpr n D (fun j => oldIdx n (newIdx (boxSize n D) j)) (newIdx n))))))

theorem holds_isolCond {m k s : ℕ} (n d E D : ℕ) (Fv : Fin s → Fin (boxSize n d) → Fin m)
    (Uv : Fin k → Fin (boxSize n E) → Fin m) (env : Fin m → L) :
    (isolCond n d E D Fv Uv).Holds (Int.castRingHom L) env ↔
      ∃ h : Fin (boxSize n D) → L,
        (∀ x : Fin n → L, (∀ r, denseEval x (fun j => env (Fv r j)) = 0) →
          (∀ i, denseEval x (fun j => env (Uv i j)) = 0) ∨ denseEval x h = 0) ∧
        ∃ y : Fin n → L, (∀ i, denseEval y (fun j => env (Uv i j)) = 0) ∧ denseEval y h ≠ 0 := by
  rw [isolCond, holds_exBlock]
  refine exists_congr fun h => ?_
  rw [holds_and, holds_allBlock, holds_exBlock]
  apply and_congr
  · refine forall_congr' fun x => ?_
    rw [holds_imp, holds_or, holds_rowsZero, holds_rowsZero, holds_eq, interpret_boxExpr]
    simp only [Function.comp_def, extEnv_oldIdx, extEnv_newIdx]
  · refine exists_congr fun y => ?_
    rw [holds_and, holds_rowsZero, holds_ne, interpret_boxExpr]
    simp only [Function.comp_def, extEnv_oldIdx, extEnv_newIdx]

end Pieces

/-! ### The parameter template -/

section Template

variable {L : Type*} [Field L]

/-- Semantic content of the template. -/
def IsParam {s k : ℕ} (n d E T D : ℕ) (F : Fin s → Fin (boxSize n d) → L)
    (S : Fin k → Fin (boxSize n E)) (U : Fin k → Fin (boxSize n E) → L) : Prop :=
  (∀ i j, U i (S j) = if i = j then 1 else 0) ∧
  (∀ v : Fin (boxSize n E) → L,
    (∀ x : Fin n → L, (∀ i, denseEval x (U i) = 0) → denseEval x v = 0) →
      ∀ j, v j = ∑ i, v (S i) * U i j) ∧
  (∀ x : Fin n → L, (∀ i, denseEval x (U i) = 0) → ∀ r, denseEval x (F r) = 0) ∧
  (∀ p q : Fin (boxSize n T) → L,
    (∀ x : Fin n → L, (∀ i, denseEval x (U i) = 0) → denseEval x p * denseEval x q = 0) →
    (∀ x : Fin n → L, (∀ i, denseEval x (U i) = 0) → denseEval x p = 0) ∨
    (∀ x : Fin n → L, (∀ i, denseEval x (U i) = 0) → denseEval x q = 0)) ∧
  (∃ h : Fin (boxSize n D) → L,
    (∀ x : Fin n → L, (∀ r, denseEval x (F r) = 0) → (∀ i, denseEval x (U i) = 0) ∨ denseEval x h = 0) ∧
    ∃ y : Fin n → L, (∀ i, denseEval y (U i) = 0) ∧ denseEval y h ≠ 0)

/-- Data variable `(r, j)` and parameter variable `(i, j)` in the template's environment. -/
def dataVar {s c k c' : ℕ} (r : Fin s) (j : Fin c) : Fin (s * c + k * c') :=
  Fin.castAdd (k * c') (finProdFinEquiv (r, j))

def parVar {s c k c' : ℕ} (i : Fin k) (j : Fin c') : Fin (s * c + k * c') :=
  Fin.natAdd (s * c) (finProdFinEquiv (i, j))

/-- The canonical component-parameter template for pivot list `S`. -/
def psi {k : ℕ} (n d E T D s : ℕ) (S : Fin k → Fin (boxSize n E)) :
    Formula ℤ (s * boxSize n d + k * boxSize n E) :=
  fConj [pivotCond (boxSize n E) (fun i j => parVar (s := s) (c := boxSize n d) i j) S,
    closedCond n E (fun i j => parVar (s := s) (c := boxSize n d) i j) S,
    containCond n d E (fun r j => dataVar (k := k) (c' := boxSize n E) r j)
      (fun i j => parVar (s := s) (c := boxSize n d) i j),
    irredCond n E T (fun i j => parVar (s := s) (c := boxSize n d) i j),
    isolCond n d E D (fun r j => dataVar (k := k) (c' := boxSize n E) r j)
      (fun i j => parVar (s := s) (c := boxSize n d) i j)]

/-- Unflatten data and parameters. -/
def unflat {a b : ℕ} (w : Fin (a * b) → L) : Fin a → Fin b → L :=
  fun i j => w (finProdFinEquiv (i, j))

theorem append_dataVar {s c k c' : ℕ} (a : Fin (s * c) → L) (u : Fin (k * c') → L)
    (r : Fin s) (j : Fin c) : Fin.append a u (dataVar (k := k) (c' := c') r j) = unflat a r j := by
  simp [dataVar, unflat, Fin.append_left]

theorem append_parVar {s c k c' : ℕ} (a : Fin (s * c) → L) (u : Fin (k * c') → L)
    (i : Fin k) (j : Fin c') : Fin.append a u (parVar (s := s) (c := c) i j) = unflat u i j := by
  simp [parVar, unflat, Fin.append_right]

/-- **Template semantics.** Over every field the template holds exactly for the parameters
satisfying `IsParam`. -/
theorem holds_psi {k : ℕ} (n d E T D s : ℕ) (S : Fin k → Fin (boxSize n E))
    (a : Fin (s * boxSize n d) → L) (u : Fin (k * boxSize n E) → L) :
    (psi n d E T D s S).Holds (Int.castRingHom L) (Fin.append a u) ↔
      IsParam n d E T D (unflat a) S (unflat u) := by
  rw [psi, holds_conj]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  rw [holds_pivotCond, holds_closedCond, holds_containCond, holds_irredCond, holds_isolCond]
  simp only [append_dataVar, append_parVar, IsParam]

end Template

end Mathproof.Problem18ComponentParameters20261001
end

-- Module 817/1686: Mathproof.Meta.Problem18Claude.Problem18ComponentParametersGeom20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Item 6, part 2: geometric meaning of the component-parameter template

Over an algebraically closed field, with `E = componentSep n d` and the item-5 constants
`cpT`, `cpD`, the parameters satisfying `IsParam` for a fixed pivot list correspond injectively
to geometric components of the input system (`isParam_component`, `isParam_unique`), every
component has a parameter (`component_param`), and each parameter locus is finite
(`isParam_finite`).
-/

namespace Mathproof.Problem18ComponentParametersGeom20261001

open MvPolynomial
open Mathproof.Problem18DenseMonomialEnumeration20260930
open Mathproof.Problem18PolynomialCompression20261001
open Mathproof.Problem18ProjectionDegree20261001
open Mathproof.Problem18ComponentParameters20261001
open Mathproof.Problem18ExpressionCoefficientBackend20261001 (boundedExponents_nodup)

/-! ### Reduced bases of subspaces -/

section Linear

variable {L : Type*} [Field L]

/-- Every subspace of `L^c` has a basis reduced with respect to some pivot list. -/
theorem exists_reduced_basis : ∀ (c : ℕ) (W : Submodule L (Fin c → L)),
    ∃ (k : ℕ) (S : Fin k → Fin c) (U : Fin k → Fin c → L),
      (∀ i, U i ∈ W) ∧ (∀ i j, U i (S j) = if i = j then 1 else 0) ∧
      ∀ v ∈ W, ∀ j, v j = ∑ i, v (S i) * U i j := by
  intro c
  induction c with
  | zero =>
    intro W
    exact ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun _ _ j => j.elim0⟩
  | succ c ih =>
    intro W
    let tl : (Fin (c+1) → L) →ₗ[L] (Fin c → L) := LinearMap.funLeft L L Fin.succ
    let W' : Submodule L (Fin c → L) := (W ⊓ LinearMap.ker (LinearMap.proj 0)).map tl
    obtain ⟨k, S, U, hUW, hpiv, hred⟩ := ih W'
    have hlift : ∀ i, (Fin.cons 0 (U i) : Fin (c+1) → L) ∈ W := by
      intro i
      obtain ⟨w, ⟨hwW, hw0⟩, hwU⟩ := hUW i
      have hw : w = Fin.cons 0 (U i) := by
        funext t
        induction t using Fin.cases with
        | zero => simpa using hw0
        | succ t => rw [Fin.cons_succ, ← hwU]; rfl
      rw [← hw]
      exact hwW
    have htail : ∀ v ∈ W, v 0 = 0 → ∀ j : Fin c,
        v j.succ = ∑ i, v (S i).succ * U i j := by
      intro v hv hv0 j
      have hmem : tl v ∈ W' := ⟨v, ⟨hv, by simpa using hv0⟩, rfl⟩
      have := hred (tl v) hmem j
      simpa [tl, LinearMap.funLeft_apply] using this
    by_cases h0 : ∀ v ∈ W, v 0 = 0
    · refine ⟨k, fun i => (S i).succ, fun i => Fin.cons 0 (U i), hlift, ?_, ?_⟩
      · intro i j
        simp only [Fin.cons_succ]
        exact hpiv i j
      · intro v hv j
        induction j using Fin.cases with
        | zero => simp [h0 v hv]
        | succ j =>
          simp only [Fin.cons_succ]
          exact htail v hv (h0 v hv) j
    · push Not at h0
      obtain ⟨w0, hw0W, hw00⟩ := h0
      let w1 : Fin (c+1) → L := (w0 0)⁻¹ • w0
      have hw1W : w1 ∈ W := W.smul_mem _ hw0W
      have hw10 : w1 0 = 1 := by simp [w1, inv_mul_cancel₀ hw00]
      let w : Fin (c+1) → L := w1 - ∑ i, w1 (S i).succ • (Fin.cons 0 (U i) : Fin (c+1) → L)
      have hwW : w ∈ W :=
        W.sub_mem hw1W (W.sum_mem fun i _ => W.smul_mem _ (hlift i))
      have hw0 : w 0 = 1 := by simp [w, hw10]
      have hwS : ∀ j, w (S j).succ = 0 := by
        intro j
        simp only [w, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, Fin.cons_succ, smul_eq_mul,
          hpiv, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_self]
      refine ⟨k+1, Fin.cons 0 (fun i => (S i).succ), Fin.cons w (fun i => Fin.cons 0 (U i)),
        ?_, ?_, ?_⟩
      · intro i
        induction i using Fin.cases with
        | zero => simpa using hwW
        | succ i => simpa using hlift i
      · intro i j
        induction i using Fin.cases with
        | zero =>
          induction j using Fin.cases with
          | zero => simpa using hw0
          | succ j =>
            simp only [Fin.cons_zero, Fin.cons_succ, if_neg (Fin.succ_ne_zero j).symm]
            exact hwS j
        | succ i =>
          induction j using Fin.cases with
          | zero => simp
          | succ j =>
            simp only [Fin.cons_succ, hpiv i j, Fin.succ_inj]
      · intro v hv j
        let v' : Fin (c+1) → L := v - v 0 • w
        have hv'W : v' ∈ W := W.sub_mem hv (W.smul_mem _ hwW)
        have hv'0 : v' 0 = 0 := by simp [v', hw0]
        have hv'S : ∀ i, v' (S i).succ = v (S i).succ := by
          intro i
          simp [v', hwS i]
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        induction j using Fin.cases with
        | zero => simp [hw0]
        | succ j =>
          simp only [Fin.cons_succ]
          have h1 := htail v' hv'W hv'0 j
          simp only [hv'S] at h1
          have h2 : v' j.succ = v j.succ - v 0 * w j.succ := by simp [v']
          rw [h2] at h1
          linear_combination h1

end Linear

/-! ### Box polynomials -/

section Box

variable {L : Type*} [Field L]

/-- The box-coefficient map as a linear map. -/
noncomputable def boxLin (n E : ℕ) : (Fin (boxSize n E) → L) →ₗ[L] MvPolynomial (Fin n) L :=
  ∑ j, (monomial ((boundedExponents n E)[j.val])).comp (LinearMap.proj j)

/-- The polynomial with box coefficients `v`. -/
noncomputable def boxPoly (n E : ℕ) (v : Fin (boxSize n E) → L) : MvPolynomial (Fin n) L :=
  boxLin n E v

theorem boxPoly_eq (n E : ℕ) (v : Fin (boxSize n E) → L) :
    boxPoly n E v = ∑ j, monomial ((boundedExponents n E)[j.val]) (v j) := by
  simp [boxPoly, boxLin, LinearMap.sum_apply]

theorem eval_boxPoly (n E : ℕ) (x : Fin n → L) (v : Fin (boxSize n E) → L) :
    eval x (boxPoly n E v) = denseEval x v := by
  rw [boxPoly_eq, map_sum, denseEval_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero (x i)), mul_comm]

theorem boxPoly_coeffs (n E : ℕ) (p : MvPolynomial (Fin n) L)
    (hp : ∀ a ∈ p.support, a ∈ boundedExponents n E) :
    boxPoly n E (fun j => p.coeff ((boundedExponents n E)[j.val])) = p := by
  classical
  have hs : p.support ⊆ (boundedExponents n E).toFinset := fun a ha =>
    List.mem_toFinset.mpr (hp a ha)
  have he : (∑ a ∈ (boundedExponents n E).toFinset, monomial a (p.coeff a)) = p := by
    calc
      _ = ∑ a ∈ p.support, monomial a (p.coeff a) := (Finset.sum_subset hs (by
        intro a _ hn
        have hz : p.coeff a = 0 := by simpa only [mem_support_iff, not_not] using hn
        simp only [hz, monomial_zero])).symm
      _ = p := support_sum_monomial_coeff p
  rw [boxPoly_eq]
  conv_rhs => rw [← he]
  rw [List.sum_toFinset _ (boundedExponents_nodup n E)]
  exact Fin.sum_univ_fun_getElem (boundedExponents n E) (fun a => monomial a (p.coeff a))

theorem boxPoly_of_totalDegree (n E : ℕ) (p : MvPolynomial (Fin n) L) (hp : p.totalDegree ≤ E) :
    boxPoly n E (fun j => p.coeff ((boundedExponents n E)[j.val])) = p :=
  boxPoly_coeffs n E p fun _ ha => bounded_support_mem p hp ha

theorem boxPoly_map {K : Type*} [Field K] (g : K →+* L) (n E : ℕ) (v : Fin (boxSize n E) → K) :
    MvPolynomial.map g (boxPoly n E v) = boxPoly n E (fun j => g (v j)) := by
  simp only [boxPoly_eq, map_sum, map_monomial]

theorem totalDegree_boxPoly_le (n E : ℕ) (v : Fin (boxSize n E) → L) :
    (boxPoly n E v).totalDegree ≤ n * E := by
  rw [boxPoly_eq]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
  refine (totalDegree_monomial_le _ _).trans ?_
  have hmem := (mem_boundedExponents_iff _).mp (List.getElem_mem (l := boundedExponents n E) j.isLt)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  calc ∑ i, id (((boundedExponents n E)[j.val]) i) ≤ ∑ _i : Fin n, E :=
        Finset.sum_le_sum fun i _ => hmem i
    _ = n * E := by simp

end Box

/-! ### Zero sets -/

section ZeroSets

variable {L : Type*} [Field L] [IsAlgClosed L] {n : ℕ}

theorem mem_zeroLocus_eval (I : Ideal (MvPolynomial (Fin n) L)) (x : Fin n → L) :
    x ∈ zeroLocus L I ↔ ∀ f ∈ I, eval x f = 0 := by
  rw [mem_zeroLocus_iff]
  rfl

theorem mem_zeroLocus_span (G : Set (MvPolynomial (Fin n) L)) (x : Fin n → L) :
    x ∈ zeroLocus L (Ideal.span G) ↔ ∀ g ∈ G, eval x g = 0 := by
  rw [mem_zeroLocus_eval]
  constructor
  · exact fun h g hg => h g (Ideal.subset_span hg)
  · intro h f hf
    induction hf using Submodule.span_induction with
    | mem g hg => exact h g hg
    | zero => simp
    | add a b _ _ ha hb => simp [ha, hb]
    | smul c a _ ha => simp [ha]

theorem mem_radical_iff_vanish (I : Ideal (MvPolynomial (Fin n) L)) (f : MvPolynomial (Fin n) L) :
    f ∈ I.radical ↔ ∀ x ∈ zeroLocus L I, eval x f = 0 := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := L) I, mem_vanishingIdeal_iff]
  rfl

theorem prime_eq_vanish (P : Ideal (MvPolynomial (Fin n) L)) (hP : P.IsPrime)
    (f : MvPolynomial (Fin n) L) : f ∈ P ↔ ∀ x ∈ zeroLocus L P, eval x f = 0 := by
  rw [← mem_radical_iff_vanish, hP.radical]

theorem prime_point (P : Ideal (MvPolynomial (Fin n) L)) (hP : P.IsPrime)
    (g : MvPolynomial (Fin n) L) (hg : g ∉ P) : ∃ q ∈ zeroLocus L P, eval q g ≠ 0 := by
  by_contra hall
  push Not at hall
  exact hg ((prime_eq_vanish P hP g).mpr hall)

theorem point_in_component (I : Ideal (MvPolynomial (Fin n) L)) (x : Fin n → L)
    (hx : x ∈ zeroLocus L I) : ∃ Q ∈ I.minimalPrimes, x ∈ zeroLocus L Q := by
  have hmax : (vanishingIdeal L ({x} : Set (Fin n → L))).IsMaximal :=
    isMaximal_iff_eq_vanishingIdeal_singleton.mpr ⟨x, rfl⟩
  haveI := hmax.isPrime
  have hle : I ≤ vanishingIdeal L ({x} : Set (Fin n → L)) := by
    intro f hf
    rw [mem_vanishingIdeal_singleton_iff]
    exact (mem_zeroLocus_iff.mp hx) f hf
  obtain ⟨Q, hQ, hQle⟩ := Ideal.exists_minimalPrimes_le hle
  refine ⟨Q, hQ, ?_⟩
  rw [mem_zeroLocus_iff]
  intro f hf
  exact (mem_vanishingIdeal_singleton_iff x f).mp (hQle hf)

theorem avoid_point (I : Ideal (MvPolynomial (Fin n) L)) (P : Ideal (MvPolynomial (Fin n) L))
    (hP : P ∈ I.minimalPrimes) (O : Finset (Ideal (MvPolynomial (Fin n) L))) (hPO : P ∉ O)
    (hO : ∀ Q ∈ O, Q ∈ I.minimalPrimes) :
    ∃ q ∈ zeroLocus L P, ∀ Q ∈ O, q ∉ zeroLocus L Q := by
  classical
  have hPp : P.IsPrime := hP.1.1
  have hnotle : ¬ (∏ Q ∈ O, Q) ≤ P := by
    intro hle
    obtain ⟨Q, hQ, hQP⟩ := (Ideal.IsPrime.prod_le hPp).mp hle
    have hPQ : P ≤ Q := hP.2 (hO Q hQ).1 hQP
    exact hPO (le_antisymm hPQ hQP ▸ hQ)
  obtain ⟨g0, hg0, hg0P⟩ := Set.not_subset.mp hnotle
  obtain ⟨q, hqP, hqg⟩ := prime_point P hPp g0 hg0P
  refine ⟨q, hqP, fun Q hQ hqQ => hqg ?_⟩
  have hg0Q : g0 ∈ Q := Ideal.prod_le_inf.trans (Finset.inf_le hQ) hg0
  exact (mem_zeroLocus_eval Q q).mp hqQ g0 hg0Q

end ZeroSets

/-! ### The parameter correspondence -/

section Geometry

variable {L : Type*} [Field L] [IsAlgClosed L]

/-- The degree of the parameter rows. -/
def cpE (n d : ℕ) : ℕ := componentSep n d

/-- The irreducibility-test degree. -/
def cpT (n d : ℕ) : ℕ := componentCount n (n * cpE n d) * componentSep n (n * cpE n d)

/-- The isolation-test degree. -/
def cpD (n d : ℕ) : ℕ := componentCount n d * componentSep n d

/-- `IsParam` with the item-5 constants. -/
abbrev IsP {s k : ℕ} (n d : ℕ) (F : Fin s → Fin (boxSize n d) → L)
    (S : Fin k → Fin (boxSize n (cpE n d))) (U : Fin k → Fin (boxSize n (cpE n d)) → L) : Prop :=
  IsParam n d (cpE n d) (cpT n d) (cpD n d) F S U

/-- Coefficient vector of a polynomial on the box. -/
noncomputable def vecOf (n T : ℕ) (p : MvPolynomial (Fin n) L) : Fin (boxSize n T) → L :=
  fun j => p.coeff ((boundedExponents n T)[j.val])

theorem denseEval_vecOf (n T : ℕ) (p : MvPolynomial (Fin n) L) (hp : p.totalDegree ≤ T)
    (x : Fin n → L) : denseEval x (vecOf n T p) = eval x p := by
  rw [← eval_boxPoly]
  unfold vecOf
  rw [boxPoly_of_totalDegree n T p hp]

/-- The rows of a coefficient family, as a finite set of polynomials. -/
noncomputable def rowSys {k : ℕ} (n E : ℕ) (U : Fin k → Fin (boxSize n E) → L) :
    Finset (MvPolynomial (Fin n) L) := by
  classical
  exact Finset.univ.image fun i => boxPoly n E (U i)

theorem coe_rowSys {k : ℕ} (n E : ℕ) (U : Fin k → Fin (boxSize n E) → L) :
    (rowSys n E U : Set (MvPolynomial (Fin n) L)) = Set.range fun i => boxPoly n E (U i) := by
  classical
  simp [rowSys]

theorem rowSys_degree {k : ℕ} (n E : ℕ) (U : Fin k → Fin (boxSize n E) → L) :
    ∀ g ∈ rowSys n E U, g.totalDegree ≤ n * E := by
  classical
  intro g hg
  simp only [rowSys, Finset.mem_image, Finset.mem_univ, true_and] at hg
  obtain ⟨i, rfl⟩ := hg
  exact totalDegree_boxPoly_le n E (U i)

theorem mem_zeroLocus_rowSys {k : ℕ} (n E : ℕ) (U : Fin k → Fin (boxSize n E) → L)
    (x : Fin n → L) :
    x ∈ zeroLocus L (Ideal.span (rowSys n E U : Set (MvPolynomial (Fin n) L))) ↔
      ∀ i, denseEval x (U i) = 0 := by
  rw [mem_zeroLocus_span, coe_rowSys]
  simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff, eval_boxPoly]

theorem minimalPrimes_card_le {k : ℕ} (n E : ℕ) (U : Fin k → Fin (boxSize n E) → L)
    (O : Finset (Ideal (MvPolynomial (Fin n) L)))
    (hO : ∀ Q ∈ O, Q ∈ (Ideal.span (rowSys n E U : Set (MvPolynomial (Fin n) L))).minimalPrimes) :
    O.card ≤ componentCount n (n * E) := by
  classical
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing _
    (Ideal.span (rowSys n E U : Set (MvPolynomial (Fin n) L)))
  have h1 := minimalPrimes_ncard_le (rowSys n E U) (n * E) (rowSys_degree n E U)
  rw [Set.ncard_eq_toFinset_card _ hfin] at h1
  refine le_trans (Finset.card_le_card fun Q hQ => ?_) h1
  rw [Set.Finite.mem_toFinset]
  exact hO Q hQ

/-- **A parameter determines a component.** -/
theorem isParam_component {s k : ℕ} (n d : ℕ) (F : Fin s → Fin (boxSize n d) → L)
    (S : Fin k → Fin (boxSize n (cpE n d))) (U : Fin k → Fin (boxSize n (cpE n d)) → L)
    (h : IsP n d F S U) :
    (Ideal.span (rowSys n (cpE n d) U : Set (MvPolynomial (Fin n) L))).radical ∈
      (Ideal.span (rowSys n d F : Set (MvPolynomial (Fin n) L))).minimalPrimes := by
  classical
  obtain ⟨_, _, hcont, hirr, hv, hrest, y, hyU, hyH⟩ := h
  set I0 := Ideal.span (rowSys n (cpE n d) U : Set (MvPolynomial (Fin n) L)) with hI0
  set J := I0.radical with hJ
  have hJmem : ∀ f, f ∈ J ↔ ∀ x, (∀ i, denseEval x (U i) = 0) → eval x f = 0 := by
    intro f
    rw [hJ, mem_radical_iff_vanish]
    exact forall_congr' fun x => by rw [mem_zeroLocus_rowSys]
  have hyI0 : y ∈ zeroLocus L I0 := (mem_zeroLocus_rowSys n (cpE n d) U y).mpr hyU
  have hJne : J ≠ ⊤ := by
    intro htop
    have h1 := (hJmem 1).mp (htop ▸ Submodule.mem_top) y hyU
    simp at h1
  have hI0ne : I0 ≠ ⊤ := fun h0 => hJne (by rw [hJ, h0, Ideal.radical_top])
  -- primality from the irreducibility clause
  have hprime : J.IsPrime := by
    by_contra hnp
    have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing _ I0
    obtain ⟨⟨Q1, hQ1⟩⟩ := Ideal.nonempty_minimalPrimes hI0ne
    have hex : ∃ Q2 ∈ I0.minimalPrimes, Q2 ≠ Q1 := by
      by_contra hall
      push Not at hall
      apply hnp
      have hJQ : J = Q1 := by
        rw [hJ, ← Ideal.sInf_minimalPrimes]
        refine le_antisymm (sInf_le hQ1) (le_sInf fun Q hQ => ?_)
        rw [hall Q hQ]
      rw [hJQ]
      exact hQ1.1.1
    obtain ⟨Q2, hQ2, hne⟩ := hex
    set O := hfin.toFinset.erase Q1 with hO
    have hOmin : ∀ Q ∈ O, Q ∈ I0.minimalPrimes := by
      intro Q hQ
      rw [hO, Finset.mem_erase, Set.Finite.mem_toFinset] at hQ
      exact hQ.2
    obtain ⟨q1, hq1P, hq1O⟩ := avoid_point I0 Q1 hQ1 O (by simp [hO]) hOmin
    obtain ⟨p, hpO, hpdeg, hpq1⟩ := union_separator (rowSys n (cpE n d) U) (n * cpE n d) (rowSys_degree n (cpE n d) U)
      O hOmin q1 hq1O
    have hQ12 : ¬ Q1 ≤ Q2 := fun hle => hne (le_antisymm (hQ2.2 hQ1.1 hle) hle)
    obtain ⟨g, hgQ1, hgQ2⟩ := Set.not_subset.mp hQ12
    obtain ⟨q2, hq2Q2, hq2g⟩ := prime_point Q2 hQ2.1.1 g hgQ2
    have hq2Q1 : q2 ∉ zeroLocus L Q1 := fun hm => hq2g ((mem_zeroLocus_eval Q1 q2).mp hm g hgQ1)
    obtain ⟨p', hp'Q1, hp'deg, hp'q2⟩ := minimalPrime_separator' (rowSys n (cpE n d) U) (n * cpE n d)
      (rowSys_degree n (cpE n d) U) Q1 hQ1 q2 hq2Q1
    -- degree bounds
    have hcnt2 : 2 ≤ componentCount n (n * cpE n d) := by
      have := minimalPrimes_card_le n (cpE n d) U {Q1, Q2} (by
        intro Q hQ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
        rcases hQ with rfl | rfl
        · exact hQ1
        · exact hQ2)
      rwa [Finset.card_pair hne.symm] at this
    have hpT : p.totalDegree ≤ cpT n d :=
      hpdeg.trans (Nat.mul_le_mul_right _ (minimalPrimes_card_le n (cpE n d) U O hOmin))
    have hp'T : p'.totalDegree ≤ cpT n d := by
      refine hp'deg.trans ?_
      calc componentSep n (n * cpE n d) = 1 * componentSep n (n * cpE n d) := (one_mul _).symm
        _ ≤ componentCount n (n * cpE n d) * componentSep n (n * cpE n d) :=
          Nat.mul_le_mul_right _ (by omega)
    have hzI0 : ∀ Q ∈ I0.minimalPrimes, I0 ≤ Q := fun Q hQ => hQ.1.2
    have hprod : ∀ x : Fin n → L, (∀ i, denseEval x (U i) = 0) →
        denseEval x (vecOf n (cpT n d) p) * denseEval x (vecOf n (cpT n d) p') = 0 := by
      intro x hx
      rw [denseEval_vecOf n _ p hpT, denseEval_vecOf n _ p' hp'T]
      obtain ⟨Q, hQ, hxQ⟩ := point_in_component I0 x ((mem_zeroLocus_rowSys n (cpE n d) U x).mpr hx)
      by_cases hQ1' : Q = Q1
      · subst hQ1'
        rw [(mem_zeroLocus_eval Q x).mp hxQ p' hp'Q1, mul_zero]
      · have hQO : Q ∈ O := by
          rw [hO, Finset.mem_erase, Set.Finite.mem_toFinset]
          exact ⟨hQ1', hQ⟩
        have hpQ : p ∈ Q := by
          have h1 := (Submodule.mem_iInf _).mp hpO Q
          exact (Submodule.mem_iInf _).mp h1 hQO
        rw [(mem_zeroLocus_eval Q x).mp hxQ p hpQ, zero_mul]
    have hq1U : ∀ i, denseEval q1 (U i) = 0 := by
      rw [← mem_zeroLocus_rowSys]
      exact zeroLocus_anti_mono (hzI0 Q1 hQ1) hq1P
    have hq2U : ∀ i, denseEval q2 (U i) = 0 := by
      rw [← mem_zeroLocus_rowSys]
      exact zeroLocus_anti_mono (hzI0 Q2 hQ2) hq2Q2
    rcases hirr _ _ hprod with h1 | h1
    · have := h1 q1 hq1U
      rw [denseEval_vecOf n _ p hpT] at this
      exact hpq1 this
    · have := h1 q2 hq2U
      rw [denseEval_vecOf n _ p' hp'T] at this
      exact hp'q2 this
  -- the input ideal is contained in `J`
  have hle : Ideal.span (rowSys n d F : Set (MvPolynomial (Fin n) L)) ≤ J := by
    rw [Ideal.span_le, coe_rowSys]
    rintro _ ⟨r, rfl⟩
    rw [SetLike.mem_coe, hJmem]
    intro x hx
    rw [eval_boxPoly]
    exact hcont x hx r
  refine ⟨⟨hprime, hle⟩, fun P hP hPJ => ?_⟩
  intro g hg
  have hHg : boxPoly n (cpD n d) hv * g ∈ P := by
    have hmem : boxPoly n (cpD n d) hv * g ∈
        (Ideal.span (rowSys n d F : Set (MvPolynomial (Fin n) L))).radical := by
      rw [mem_radical_iff_vanish]
      intro x hx
      rw [mem_zeroLocus_rowSys] at hx
      rw [map_mul]
      rcases hrest x hx with hxU | hxH
      · rw [(hJmem g).mp hg x hxU, mul_zero]
      · rw [eval_boxPoly, hxH, zero_mul]
    exact (hP.1.radical_le_iff.mpr hP.2) hmem
  rcases hP.1.mem_or_mem hHg with hH | hgP
  · exfalso
    have := (hJmem _).mp (hPJ hH) y hyU
    rw [eval_boxPoly] at this
    exact hyH this
  · exact hgP

/-- **The parameter is determined by its component.** -/
theorem isParam_unique {s k : ℕ} (n d : ℕ) (F : Fin s → Fin (boxSize n d) → L)
    (S : Fin k → Fin (boxSize n (cpE n d))) (U U' : Fin k → Fin (boxSize n (cpE n d)) → L)
    (h1 : IsP n d F S U) (h2 : IsP n d F S U')
    (heq : (Ideal.span (rowSys n (cpE n d) U : Set (MvPolynomial (Fin n) L))).radical =
      (Ideal.span (rowSys n (cpE n d) U' : Set (MvPolynomial (Fin n) L))).radical) : U = U' := by
  have hY : ∀ x : Fin n → L, (∀ i, denseEval x (U i) = 0) → ∀ i, denseEval x (U' i) = 0 := by
    intro x hx i
    have hmem : boxPoly n (cpE n d) (U' i) ∈
        (Ideal.span (rowSys n (cpE n d) U' : Set (MvPolynomial (Fin n) L))).radical :=
      Ideal.le_radical (Ideal.subset_span (by rw [coe_rowSys]; exact ⟨i, rfl⟩))
    rw [← heq, mem_radical_iff_vanish] at hmem
    rw [← eval_boxPoly]
    exact hmem x ((mem_zeroLocus_rowSys _ _ U x).mpr hx)
  obtain ⟨_, hclosed, _⟩ := h1
  obtain ⟨hpiv', _⟩ := h2
  funext i j
  have := hclosed (U' i) (fun x hx => hY x hx i) j
  rw [this]
  simp only [hpiv', ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- **Every component has a parameter.** -/
theorem component_param {s : ℕ} (n d : ℕ) (F : Fin s → Fin (boxSize n d) → L)
    (hF : ∀ r, (boxPoly n d (F r)).totalDegree ≤ d) (P : Ideal (MvPolynomial (Fin n) L))
    (hP : P ∈ (Ideal.span (rowSys n d F : Set (MvPolynomial (Fin n) L))).minimalPrimes) :
    ∃ (k : ℕ) (S : Fin k → Fin (boxSize n (cpE n d)))
      (U : Fin k → Fin (boxSize n (cpE n d)) → L),
      IsP n d F S U ∧
      (Ideal.span (rowSys n (cpE n d) U : Set (MvPolynomial (Fin n) L))).radical = P ∧
      (∀ i, boxPoly n (cpE n d) (U i) ∈ P) ∧
      ∀ v, boxPoly n (cpE n d) v ∈ P → ∀ j, v j = ∑ i, v (S i) * U i j := by
  classical
  have hPp : P.IsPrime := hP.1.1
  have hdegIn : ∀ g ∈ rowSys n d F, g.totalDegree ≤ d := by
    intro g hg
    simp only [rowSys, Finset.mem_image, Finset.mem_univ, true_and] at hg
    obtain ⟨r, rfl⟩ := hg
    exact hF r
  let W : Submodule L (Fin (boxSize n (cpE n d)) → L) := (P.restrictScalars L).comap (boxLin n (cpE n d))
  obtain ⟨k, S, U, hUW, hpiv, hred⟩ := exists_reduced_basis _ W
  have hUP : ∀ i, boxPoly n (cpE n d) (U i) ∈ P := hUW
  have hredP : ∀ v, boxPoly n (cpE n d) v ∈ P → ∀ j, v j = ∑ i, v (S i) * U i j := fun v hv => hred v hv
  -- the zeros of the rows are the zeros of `P`
  have hY : ∀ x : Fin n → L, (∀ i, denseEval x (U i) = 0) ↔ x ∈ zeroLocus L P := by
    intro x
    constructor
    · intro hx
      by_contra hxP
      obtain ⟨sp, hsP, hsdeg, hsx⟩ := minimalPrime_separator' (rowSys n d F) d hdegIn P hP x hxP
      have hvP : boxPoly n (cpE n d) (vecOf n (cpE n d) sp) ∈ P := by
        unfold vecOf
        rw [boxPoly_of_totalDegree n (cpE n d) sp hsdeg]
        exact hsP
      have hvec : vecOf n (cpE n d) sp = ∑ i, (vecOf n (cpE n d) sp (S i)) • U i := by
        funext j
        rw [hredP _ hvP j]
        simp [Finset.sum_apply]
      apply hsx
      rw [← denseEval_vecOf n (cpE n d) sp hsdeg, hvec, map_sum]
      simp [hx]
    · intro hx i
      rw [← eval_boxPoly]
      exact (mem_zeroLocus_eval P x).mp hx _ (hUP i)
  -- the other components and the isolating polynomial
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing _
    (Ideal.span (rowSys n d F : Set (MvPolynomial (Fin n) L)))
  set O := hfin.toFinset.erase P with hO
  have hOmin : ∀ Q ∈ O, Q ∈ (Ideal.span (rowSys n d F : Set (MvPolynomial (Fin n) L))).minimalPrimes := by
    intro Q hQ
    rw [hO, Finset.mem_erase, Set.Finite.mem_toFinset] at hQ
    exact hQ.2
  obtain ⟨q, hqP, hqO⟩ := avoid_point _ P hP O (by simp [hO]) hOmin
  obtain ⟨hp, hpO, hpdeg, hpq⟩ := union_separator (rowSys n d F) d hdegIn O hOmin q hqO
  have hcardO : O.card ≤ componentCount n d := by
    have h1 := minimalPrimes_ncard_le (rowSys n d F) d hdegIn
    rw [Set.ncard_eq_toFinset_card _ hfin] at h1
    exact (Finset.card_erase_le).trans h1
  have hpD : hp.totalDegree ≤ cpD n d :=
    hpdeg.trans (Nat.mul_le_mul_right _ hcardO)
  refine ⟨k, S, U, ⟨hpiv, ?_, ?_, ?_, vecOf n (cpD n d) hp, ?_, q, (hY q).mpr hqP, ?_⟩, ?_, hUP, hredP⟩
  · intro v hv
    apply hredP
    rw [prime_eq_vanish P hPp]
    intro x hx
    rw [eval_boxPoly]
    exact hv x ((hY x).mpr hx)
  · intro x hx r
    have hxP := (hY x).mp hx
    have hFP : boxPoly n d (F r) ∈ P :=
      hP.1.2 (Ideal.subset_span (by rw [coe_rowSys]; exact ⟨r, rfl⟩))
    rw [← eval_boxPoly]
    exact (mem_zeroLocus_eval P x).mp hxP _ hFP
  · intro p1 p2 hprod
    have hmem : boxPoly n (cpT n d) p1 * boxPoly n (cpT n d) p2 ∈ P := by
      rw [prime_eq_vanish P hPp]
      intro x hx
      rw [map_mul, eval_boxPoly, eval_boxPoly]
      exact hprod x ((hY x).mpr hx)
    rcases hPp.mem_or_mem hmem with h1 | h1
    · left
      intro x hx
      rw [← eval_boxPoly]
      exact (mem_zeroLocus_eval P x).mp ((hY x).mp hx) _ h1
    · right
      intro x hx
      rw [← eval_boxPoly]
      exact (mem_zeroLocus_eval P x).mp ((hY x).mp hx) _ h1
  · intro x hx
    obtain ⟨Q, hQ, hxQ⟩ := point_in_component _ x ((mem_zeroLocus_rowSys n d F x).mpr hx)
    by_cases hQP : Q = P
    · subst hQP
      exact Or.inl ((hY x).mpr hxQ)
    · right
      have hQO : Q ∈ O := by
        rw [hO, Finset.mem_erase, Set.Finite.mem_toFinset]
        exact ⟨hQP, hQ⟩
      have hpQ : hp ∈ Q := by
        have h1 := (Submodule.mem_iInf _).mp hpO Q
        exact (Submodule.mem_iInf _).mp h1 hQO
      rw [denseEval_vecOf n _ hp hpD]
      exact (mem_zeroLocus_eval Q x).mp hxQ hp hpQ
  · rw [denseEval_vecOf n _ hp hpD]
    exact hpq
  · apply le_antisymm
    · intro f hf
      rw [mem_radical_iff_vanish] at hf
      rw [prime_eq_vanish P hPp]
      intro x hx
      exact hf x ((mem_zeroLocus_rowSys n (cpE n d) U x).mpr ((hY x).mpr hx))
    · intro f hf
      rw [mem_radical_iff_vanish]
      intro x hx
      rw [mem_zeroLocus_rowSys] at hx
      exact (mem_zeroLocus_eval P x).mp ((hY x).mp hx) f hf

/-- **Each parameter locus is finite.** -/
theorem isParam_finite {s k : ℕ} (n d : ℕ) (F : Fin s → Fin (boxSize n d) → L)
    (S : Fin k → Fin (boxSize n (cpE n d))) :
    {U : Fin k → Fin (boxSize n (cpE n d)) → L | IsP n d F S U}.Finite := by
  refine Set.Finite.of_finite_image (f := fun U =>
      (Ideal.span (rowSys n (cpE n d) U : Set (MvPolynomial (Fin n) L))).radical)
    ((Ideal.finite_minimalPrimes_of_isNoetherianRing _
      (Ideal.span (rowSys n d F : Set (MvPolynomial (Fin n) L)))).subset ?_) ?_
  · rintro _ ⟨U, hU, rfl⟩
    exact isParam_component n d F S U hU
  · intro U hU U' hU' heq
    exact isParam_unique n d F S U U' hU hU' heq

end Geometry

end Mathproof.Problem18ComponentParametersGeom20261001
end

-- Module 818/1686: Mathproof.Meta.Problem18FrobeniusComponentCollision20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Solution-preserving collision recursion on the actual geometric components.
The components are minimal prime ideals, not an assumed decomposition oracle. -/
namespace Mathproof.Problem18FrobeniusComponentCollision20260930
open MvPolynomial

section Ring
variable {R : Type*} [CommRing R]

/-- The ideal defining the union of pairwise distinct component intersections. -/
def collisionIdeal (I : Ideal R) : Ideal R :=
  sInf {J | ∃ P ∈ I.minimalPrimes, ∃ Q ∈ I.minimalPrimes, P ≠ Q ∧ J = P ⊔ Q}

theorem comap_minimalPrime (e : R ≃+* R) {I P : Ideal R}
    (hI : I.comap e = I) (hP : P ∈ I.minimalPrimes) :
    P.comap e ∈ I.minimalPrimes := by
  letI : P.IsPrime := hP.isPrime
  have hImap : I.map e = I := by
    have h := congrArg (fun J : Ideal R => J.map e) hI
    simpa only [Ideal.map_comap_eq_self_of_equiv] using h.symm
  refine ⟨⟨inferInstance, ?_⟩, ?_⟩
  · simpa only [hI] using Ideal.comap_mono (f := e) hP.le
  · intro Q hQ hQP
    letI : Q.IsPrime := hQ.1
    have hIQ : I ≤ Q.map e := hImap ▸ Ideal.map_mono hQ.2
    have hPQ : P ≤ Q.map e :=
      hP.2 ⟨inferInstance,hIQ⟩ (Ideal.map_le_iff_le_comap.mpr hQP)
    simpa only [Ideal.comap_map_of_bijective _ e.bijective] using
      Ideal.comap_mono (f := e) hPQ

theorem le_collisionIdeal (I : Ideal R) : I ≤ collisionIdeal I := by
  apply le_sInf
  rintro J ⟨P,hP,Q,hQ,hne,rfl⟩
  exact hP.le.trans le_sup_left

theorem exists_component_collision (e : R ≃+* R) {I M : Ideal R}
    [M.IsPrime] (hI : I.comap e = I) (hM : M.comap e = M)
    (hno : ∀ P ∈ I.minimalPrimes, P.comap e ≠ P) (hIM : I ≤ M) :
    ∃ P ∈ I.minimalPrimes, ∃ Q ∈ I.minimalPrimes, P ≠ Q ∧ P ⊔ Q ≤ M := by
  obtain ⟨P,hP,hPM⟩ := Ideal.exists_minimalPrimes_le hIM
  refine ⟨P,hP,P.comap e,comap_minimalPrime e hI hP,(hno P hP).symm,?_⟩
  exact sup_le hPM (by simpa only [hM] using Ideal.comap_mono (f := e) hPM)

theorem collision_preserves_fixed_prime (e : R ≃+* R) {I M : Ideal R}
    [M.IsPrime] (hI : I.comap e = I) (hM : M.comap e = M)
    (hno : ∀ P ∈ I.minimalPrimes, P.comap e ≠ P) :
    collisionIdeal I ≤ M ↔ I ≤ M := by
  constructor
  · exact (le_collisionIdeal I).trans
  · intro hIM
    obtain ⟨P,hP,Q,hQ,hne,hPQ⟩ := exists_component_collision e hI hM hno hIM
    exact (show collisionIdeal I ≤ P ⊔ Q from sInf_le ⟨P,hP,Q,hQ,hne,rfl⟩).trans hPQ

theorem component_collision_strict {I P Q : Ideal R}
    (hP : P ∈ I.minimalPrimes) (hQ : Q ∈ I.minimalPrimes) (hne : P ≠ Q) :
    P < P ⊔ Q ∧ Q < P ⊔ Q := by
  constructor
  · refine lt_of_le_of_ne le_sup_left ?_
    intro heq
    have hQP : Q ≤ P := heq ▸ le_sup_right
    exact hne (le_antisymm (hP.2 hQ.1 hQP) hQP)
  · refine lt_of_le_of_ne le_sup_right ?_
    intro heq
    have hPQ : P ≤ Q := heq ▸ le_sup_left
    exact hne (le_antisymm hPQ (hQ.2 hP.1 hPQ))

theorem collision_family_finite [IsNoetherianRing R] (I : Ideal R) :
    {J | ∃ P ∈ I.minimalPrimes, ∃ Q ∈ I.minimalPrimes, P ≠ Q ∧ J = P ⊔ Q}.Finite := by
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing R I
  apply ((hfin.prod hfin).image (fun pq => pq.1 ⊔ pq.2)).subset
  rintro J ⟨P,hP,Q,hQ,hne,rfl⟩
  exact ⟨(P,Q),⟨hP,hQ⟩,rfl⟩

theorem span_comap_fixed (e : R ≃+* R) (S : Set R) (hS : ∀ f ∈ S, e f = f) :
    (Ideal.span S).comap e = Ideal.span S := by
  have hmap : (Ideal.span S).map e = Ideal.span S := by
    rw [Ideal.map_span]
    congr 1
    ext f
    constructor
    · rintro ⟨g,hg,rfl⟩
      simpa only [hS g hg] using hg
    · intro hf
      exact ⟨f,hf,hS f hf⟩
  have h := congrArg (fun J : Ideal R => J.comap e) hmap
  simpa only [Ideal.comap_map_of_bijective _ e.bijective] using h.symm
end Ring

section Geometric
variable {N : Nat} {K L : Type*} [Field K] [Field L] [Algebra K L]

noncomputable def coefficientAutomorphism (g : L ≃ₐ[K] L) :
    MvPolynomial (Fin N) L ≃+* MvPolynomial (Fin N) L :=
  MvPolynomial.mapEquiv (Fin N) g.toRingEquiv

/-- Extension of the displayed equations to the geometric coefficient field. -/
noncomputable def geometricIdeal (F : Set (MvPolynomial (Fin N) K)) : Ideal (MvPolynomial (Fin N) L) :=
  Ideal.span (MvPolynomial.map (algebraMap K L) '' F)

theorem geometricIdeal_fixed (g : L ≃ₐ[K] L) (F : Set (MvPolynomial (Fin N) K)) :
    (geometricIdeal (L := L) F).comap (coefficientAutomorphism g) = geometricIdeal F := by
  apply span_comap_fixed
  rintro f ⟨p,hp,rfl⟩
  ext a
  simp [coefficientAutomorphism,coeff_map,AlgEquiv.commutes]

noncomputable def rationalPointKernel (x : Fin N → K) : Ideal (MvPolynomial (Fin N) L) :=
  RingHom.ker (MvPolynomial.eval (fun i => algebraMap K L (x i)))

instance rationalPointKernel_isPrime (x : Fin N → K) :
    (rationalPointKernel (L := L) x).IsPrime := RingHom.ker_isPrime _

theorem rationalPointKernel_fixed (g : L ≃ₐ[K] L) (x : Fin N → K) :
    (rationalPointKernel (L := L) x).comap (coefficientAutomorphism g) =
      rationalPointKernel x := by
  ext p
  change eval (fun i => algebraMap K L (x i)) (map g.toRingHom p) = 0 ↔
    eval (fun i => algebraMap K L (x i)) p = 0
  have hx : g.toRingHom ∘ (fun i => algebraMap K L (x i)) =
      (fun i => algebraMap K L (x i)) := by
    funext i
    exact g.commutes (x i)
  have he := map_eval g.toRingHom (fun i => algebraMap K L (x i)) p
  rw [hx] at he
  rw [← he]
  exact map_eq_zero g

/-- Rational solutions are exactly preserved by passing to component collisions
when no component is fixed by the coefficient automorphism. -/
theorem rational_collision_equivalence (g : L ≃ₐ[K] L)
    (F : Set (MvPolynomial (Fin N) K))
    (hno : ∀ P ∈ (geometricIdeal (L := L) F).minimalPrimes,
      P.comap (coefficientAutomorphism g) ≠ P) (x : Fin N → K) :
    collisionIdeal (geometricIdeal (L := L) F) ≤ rationalPointKernel x ↔
      ∀ f ∈ F, eval x f = 0 := by
  rw [collision_preserves_fixed_prime (coefficientAutomorphism g)
    (geometricIdeal_fixed g F) (rationalPointKernel_fixed g x) hno]
  rw [geometricIdeal,Ideal.span_le]
  constructor
  · intro h f hf
    have hz := h (Set.mem_image_of_mem (map (algebraMap K L)) hf)
    change eval (fun i => algebraMap K L (x i)) (map (algebraMap K L) f) = 0 at hz
    have he := map_eval (algebraMap K L) x f
    simp only [Function.comp_def] at he
    rw [← he] at hz
    exact (algebraMap K L).injective (by simpa using hz)
  · intro h f hf
    obtain ⟨p,hp,rfl⟩ := hf
    change eval (fun i => algebraMap K L (x i)) (map (algebraMap K L) p) = 0
    have he := map_eval (algebraMap K L) x p
    simp only [Function.comp_def] at he
    rw [← he]
    simp [h p hp]

end Geometric
end Mathproof.Problem18FrobeniusComponentCollision20260930
end

-- Module 819/1686: Mathproof.Meta.Problem18ComponentCollisionDepth20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18ComponentCollisionDepth20260930
open Mathproof.Problem18FrobeniusComponentCollision20260930
variable {R : Type*} [CommRing R] [IsNoetherianRing R]

theorem exists_pair_below_prime {I M : Ideal R} [M.IsPrime]
    (h : collisionIdeal I ≤ M) :
    ∃ P ∈ I.minimalPrimes, ∃ Q ∈ I.minimalPrimes, P ≠ Q ∧ P ⊔ Q ≤ M := by
  classical
  have hfin := collision_family_finite I
  have hinf : hfin.toFinset.inf id ≤ M := by
    simpa only [Finset.inf_id_eq_sInf,hfin.coe_toFinset,collisionIdeal] using h
  obtain ⟨J,hJ,hJM⟩ := (Ideal.IsPrime.inf_le' (inferInstance : M.IsPrime)).mp hinf
  obtain ⟨P,hP,Q,hQ,hne,rfl⟩ := hfin.mem_toFinset.mp hJ
  exact ⟨P,hP,Q,hQ,hne,hJM⟩

/-- Collision recursion decreases actual scheme dimension, including empty loci. -/
theorem collision_dimension_succ_le (I : Ideal R) :
    ringKrullDim (R ⧸ collisionIdeal I) + 1 ≤ ringKrullDim (R ⧸ I) := by
  classical
  by_cases ht : collisionIdeal I = ⊤
  · rw [ht,ringKrullDim_eq_bot_of_subsingleton]
    simp
  have hI : I ≠ ⊤ := by
    intro he
    exact ht (top_le_iff.mp (he ▸ le_collisionIdeal I))
  have : Nonempty (PrimeSpectrum.zeroLocus (R := R) (collisionIdeal I)) := by
    rwa [Set.nonempty_coe_sort,Set.nonempty_iff_ne_empty,ne_eq,
      PrimeSpectrum.zeroLocus_empty_iff_eq_top]
  have : Nonempty (PrimeSpectrum.zeroLocus (R := R) I) := by
    rwa [Set.nonempty_coe_sort,Set.nonempty_iff_ne_empty,ne_eq,
      PrimeSpectrum.zeroLocus_empty_iff_eq_top]
  let lift : PrimeSpectrum.zeroLocus (R := R) (collisionIdeal I) →
      PrimeSpectrum.zeroLocus (R := R) I :=
    fun x => ⟨x.1,(le_collisionIdeal I).trans x.2⟩
  have hlift : StrictMono lift := fun _ _ h => h
  rw [ringKrullDim_quotient,ringKrullDim_quotient,Order.krullDim_eq_iSup_length,
    Order.krullDim_eq_iSup_length,← WithBot.coe_one,← WithBot.coe_add,
    ENat.iSup_add,WithBot.coe_le_coe,iSup_le_iff]
  intro l
  obtain ⟨P,hP,Q,hQ,hne,hPQ⟩ := exists_pair_below_prime l.head.2
  let p : PrimeSpectrum.zeroLocus (R := R) I := ⟨⟨P,hP.isPrime⟩,hP.le⟩
  have hlt : p < lift l.head :=
    (component_collision_strict hP hQ hne).1.trans_le hPQ
  refine le_trans ?_ (le_iSup _ ((l.map lift hlift).cons p hlt))
  simp only [RelSeries.cons_length,LTSeries.map_length,Nat.cast_add,Nat.cast_one,le_refl]

theorem polynomial_quotient_dimension_bound {N : Nat} {K : Type*} [Field K]
    (I : Ideal (MvPolynomial (Fin N) K)) :
    ringKrullDim (MvPolynomial (Fin N) K ⧸ I) ≤ N := by
  calc
    _ ≤ ringKrullDim (MvPolynomial (Fin N) K) := ringKrullDim_quotient_le I
    _ = N := by simp [MvPolynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_field]

end Mathproof.Problem18ComponentCollisionDepth20260930
end

-- Module 820/1686: Mathproof.Meta.Problem18ComponentCollisionRecursion20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18ComponentCollisionRecursion20260930
open Mathproof.Problem18FrobeniusComponentCollision20260930
open Mathproof.Problem18ComponentCollisionDepth20260930
section Ring
variable {R : Type*} [CommRing R]

variable [IsNoetherianRing R]

end Ring

section Rational
open MvPolynomial
variable {N : Nat} {K L : Type*} [Field K] [Field L] [Algebra K L]

theorem geometricIdeal_le_rationalPointKernel_iff
    (F : Set (MvPolynomial (Fin N) K)) (x : Fin N → K) :
    geometricIdeal (L := L) F ≤ rationalPointKernel x ↔ ∀ f ∈ F, eval x f = 0 := by
  rw [geometricIdeal,Ideal.span_le]
  constructor
  · intro h f hf
    have hz := h (Set.mem_image_of_mem (map (algebraMap K L)) hf)
    change eval (fun i => algebraMap K L (x i)) (map (algebraMap K L) f) = 0 at hz
    have he := map_eval (algebraMap K L) x f
    simp only [Function.comp_def] at he
    rw [← he] at hz
    exact (algebraMap K L).injective (by simpa using hz)
  · intro h f hf
    obtain ⟨p,hp,rfl⟩ := hf
    change eval (fun i => algebraMap K L (x i)) (map (algebraMap K L) p) = 0
    have he := map_eval (algebraMap K L) x p
    simp only [Function.comp_def] at he
    rw [← he]
    simp [h p hp]

end Rational

end Mathproof.Problem18ComponentCollisionRecursion20260930
end

-- Module 822/1686: Mathproof.Meta.Problem18ConstantFieldDegree20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

section ConstantPort0
/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-!
# Minimal polynomials over a relatively algebraically closed base field

Let `F / k` be a field extension in which `k` is relatively algebraically closed, that is,
`IsIntegrallyClosedIn k F` — equivalently `algebraicClosure k F = ⊥` — and let `E` be a further
commutative `F`-algebra.  An element `x` of `E` algebraic over `k` then has the same minimal
polynomial over `F` as over `k`: the coefficients of `minpoly F x` are integral over `k`, because
that polynomial divides the monic polynomial `(minpoly k x).map (algebraMap k F)`, and relative
algebraic closedness puts them back into `k`.

Consequently, for `E` a field, `F⟮x⟯ / F` and `k⟮x⟯ / k` have the same degree.  This is the
mechanism behind the degree behaviour of a constant field extension: adjoining constants to `F`
costs exactly what adjoining them to `k` costs.

## Main results

* `Mathproof.Problem18ConstantFieldDegree20260930.minpoly.map_algebraMap_of_isIntegrallyClosedIn`: `minpoly F x` is the image of
  `minpoly k x`.
* `Mathproof.Problem18ConstantFieldDegree20260930.IntermediateField.finrank_adjoin_simple_eq_finrank_adjoin_simple_of_isIntegrallyClosedIn`
  : `[F⟮x⟯ : F] = [k⟮x⟯ : k]`.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section III.6.  This is the field theory behind the persistence of linear independence under a
  constant field extension (Proposition 3.6.1(b)); it is stated here for an arbitrary extension
  `F / k` with `k` relatively algebraically closed, with no function field involved.
-/

open IntermediateField Polynomial

namespace Mathproof.Problem18ConstantFieldDegree20260930

universe u v w

variable {k : Type u} {F : Type v} {E : Type w} [Field k] [Field F] [Algebra k F]

section CommRing

variable [CommRing E] [Algebra k E] [Algebra F E] [IsScalarTower k F E]

/-- If `k` is relatively algebraically closed in `F`, then an element of an extension of `F` that
is algebraic over `k` has the same minimal polynomial over `F` as over `k`.

Without the hypothesis only the divisibility `minpoly F x ∣ (minpoly k x).map (algebraMap k F)`
holds; the content is that the coefficients of the left-hand factor, being integral over `k` and
lying in `F`, are constants. -/
theorem minpoly.map_algebraMap_of_isIntegrallyClosedIn (hex : IsIntegrallyClosedIn k F) {x : E}
    (hx : IsIntegral k x) : (minpoly k x).map (algebraMap k F) = minpoly F x := by
  -- make the exactness hypothesis available to instance search
  have := hex
  -- the coefficients of `minpoly F x` are integral over `k`, hence constants
  refine minpoly.map_algebraMap hx ((Polynomial.lifts_iff_coeff_lifts _).2 fun n ↦
    IsIntegrallyClosedIn.isIntegral_iff.1 ?_)
  exact Polynomial.isIntegral_coeff_of_dvd _ _ (minpoly.monic hx) (minpoly.monic hx.tower_top)
    (minpoly.dvd_map_of_isScalarTower k F x) n

end CommRing

section Field

variable [Field E] [Algebra k E] [Algebra F E] [IsScalarTower k F E]

/-- If `k` is relatively algebraically closed in `F`, then adjoining an element algebraic over `k`
to `F` raises the degree by exactly as much as adjoining it to `k` does. -/
theorem IntermediateField.finrank_adjoin_simple_eq_finrank_adjoin_simple_of_isIntegrallyClosedIn
    (hex : IsIntegrallyClosedIn k F) {x : E} (hx : IsIntegral k x) :
    Module.finrank F F⟮x⟯ = Module.finrank k k⟮x⟯ := by
  rw [adjoin.finrank hx.tower_top, adjoin.finrank hx,
    ← minpoly.map_algebraMap_of_isIntegrallyClosedIn hex hx,
    Polynomial.natDegree_map_eq_of_injective (algebraMap k F).injective]

end Field

end Mathproof.Problem18ConstantFieldDegree20260930
end ConstantPort0

section ConstantPort1
/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-!
# The geometric degree of an extension of function fields

Let `F' / k'` be a finite extension of an algebraic function field `F / k`, so that `k'` is the
constant field upstairs and `k` the constant field downstairs.  The two degrees `[F' : F]` and
`[k' : k]` are related through the **compositum** `F · k'`, formed inside `F'`: the tower
`F ⊆ F·k' ⊆ F'` splits `[F' : F]` as `[F·k' : F] · [F' : F·k']`, and the second factor is the
**geometric degree** `n(F'/F)`, the degree of the extension after the constants have been
absorbed.

When `F` and `k'` are linearly disjoint over `k` this reads `[F' : F] = n(F'/F) · [k' : k]`.  The
hypothesis is carried here in the degree form `[F·k' : F] = [k' : k]`; that equality is equivalent
to linear disjointness when `k' / k` is finite and `k` sits in both `F` and `k'` compatibly with
the two routes into `F'`, and without those provisos it can hold for want of content, both sides
being `0`.  In particular `[k' : k]` divides `[F' : F]`, which is what turns the cross-multiplied
degree identity `[k' : k] · deg (Con D) = [F' : F] · deg D` for the conorm into
`deg (Con D) = n(F'/F) · deg D`.

Linear disjointness is not automatic; it is what an inseparable constant field extension can
destroy.  It does hold whenever `k' / k` is finite separable and `k` is the exact constant field
of `F`, and that is proved here from
`Mathproof.Problem18ConstantFieldDegree20260930.IntermediateField.finrank_adjoin_simple_eq_finrank_adjoin_simple_of_isIntegrallyClosedIn`.
Mathlib's predicate `IntermediateField.LinearDisjoint` also supplies the degree equality, through
`Mathproof.Problem18ConstantFieldDegree20260930.finrank_constantCompositum_eq_finrank_of_linearDisjoint`.

## Main definitions

* `Mathproof.Problem18ConstantFieldDegree20260930.constantCompositum`: the compositum `F · k'` inside `F'`.
* `Mathproof.Problem18ConstantFieldDegree20260930.geometricDegree`: the geometric degree `n(F'/F) = [F' : F·k']`.

## Main results

* `Mathproof.Problem18ConstantFieldDegree20260930.finrank_constantCompositum_mul_geometricDegree`: the tower law
  `[F·k' : F] · n(F'/F) = [F' : F]`.
* `Mathproof.Problem18ConstantFieldDegree20260930.finrank_eq_geometricDegree_mul_finrank_of_finrank_constantCompositum_eq`:
  `[F' : F] = n(F'/F) · [k' : k]` when adjoining the constants to `F` costs `[k' : k]`, and
  `Mathproof.Problem18ConstantFieldDegree20260930.finrank_dvd_finrank_of_finrank_constantCompositum_eq` for the divisibility it contains.
* `Mathproof.Problem18ConstantFieldDegree20260930.finrank_constantCompositum_eq_finrank_of_isSeparable`: that degree equality holds for a
  finite separable constant field extension over an exact constant field.
* `Mathproof.Problem18ConstantFieldDegree20260930.finrank_constantCompositum_eq_finrank_of_linearDisjoint`: it also follows from
  `IntermediateField.LinearDisjoint`.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section III.6: the degree form `[F·k' : F] = [k' : k]` extracted from Proposition 3.6.1(b) (whose
  own statement, the persistence over `k'` of linear independence over `k`, is not formalized here)
  is `Mathproof.Problem18ConstantFieldDegree20260930.finrank_constantCompositum_eq_finrank_of_isSeparable`, the geometric degree
  `[F' : F·k']` is the factor appearing in Corollary 3.6.4, and the splitting
  `[F' : F] = n(F'/F) · [k' : k]` is the companion of Proposition 3.6.6.  Section III.1
  (Corollary 3.1.14) is the cross-multiplied conorm identity this feeds, in
  `Mathproof.Problem18ConstantFieldDegree20260930.FieldTheory.FunctionField.Divisor.Conorm`.

## Implementation notes

The two lemmas that *use* the hypothesis `[F·k' : F] = [k' : k]`,
`Mathproof.Problem18ConstantFieldDegree20260930.finrank_eq_geometricDegree_mul_finrank_of_finrank_constantCompositum_eq` and
`Mathproof.Problem18ConstantFieldDegree20260930.finrank_dvd_finrank_of_finrank_constantCompositum_eq`, are arithmetic in the tower
`F ⊆ F·k' ⊆ F'` and assume no relation between `k` and `F`, because Lean's `unusedSectionVars`
linter — which this repository enforces and does not disable — rejects a statement carrying
instances that appear neither in it nor in its proof.  The remaining three declarations of that
section — `Mathproof.Problem18ConstantFieldDegree20260930.constantCompositum_eq_adjoin_simple`,
`Mathproof.Problem18ConstantFieldDegree20260930.finrank_constantCompositum_eq_finrank_of_linearDisjoint` and
`Mathproof.Problem18ConstantFieldDegree20260930.finrank_constantCompositum_eq_finrank_of_isSeparable`, where linear disjointness is
*established* — are stated over the compatible tower `k → F → F'`, `k → k' → F'`, as is the
consumer `Mathproof.Problem18ConstantFieldDegree20260930.Divisor.degree_conorm`.
-/

open IntermediateField Mathproof.Problem18ConstantFieldDegree20260930.IntermediateField

namespace Mathproof.Problem18ConstantFieldDegree20260930

universe u u' v v'

variable {k : Type u} {F : Type v} {k' : Type u'} {F' : Type v'}
variable [Field k] [Field F] [Field k'] [Field F']

section Compositum

variable [Algebra k' F'] [Algebra F F'] (F k' F')

/-- The **compositum** `F · k'` of the lower function field `F` with the constant field `k'` of
the upper function field, formed inside `F'`: the smallest intermediate field of `F' / F`
containing the constants. -/
def constantCompositum : IntermediateField F F' :=
  IntermediateField.adjoin F (Set.range (algebraMap k' F'))

/-- Every constant of `F'` lies in the compositum `F · k'`. -/
@[simp]
theorem algebraMap_mem_constantCompositum (c : k') :
    algebraMap k' F' c ∈ constantCompositum F k' F' :=
  IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩

/-
Proved by `(rfl)`, not `rfl`: the body of `constantCompositum` is not `@[expose]`d, so the equation
is definitional only inside this module, and downstream consumers need this lemma to connect the
compositum to `IntermediateField.adjoin`.
-/
/-- The defining equation of the compositum `F · k'`: it is `F` with the constants of `F'`
adjoined. -/
theorem constantCompositum_def :
    constantCompositum F k' F' = IntermediateField.adjoin F (Set.range (algebraMap k' F')) :=
  (rfl)

/-- The universal property of the compositum `F · k'`: it is the least intermediate field of
`F' / F` containing every constant. -/
@[simp]
theorem constantCompositum_le_iff {K : IntermediateField F F'} :
    constantCompositum F k' F' ≤ K ↔ ∀ c : k', algebraMap k' F' c ∈ K := by
  simp [constantCompositum_def, IntermediateField.adjoin_le_iff, Set.range_subset_iff]

/-- The **geometric degree** `n(F'/F)` of a finite extension `F' / k'` of the function field
`F / k`: the degree of `F'` over the compositum `F · k'`, that is, the degree of the extension
once the constants of `F'` have been adjoined to `F`.

Under linear disjointness of `F` and `k'` over `k` it is the quotient `[F' : F] / [k' : k]`; see
`Mathproof.Problem18ConstantFieldDegree20260930.finrank_eq_geometricDegree_mul_finrank_of_finrank_constantCompositum_eq`.  It is the
factor `[F' : F·k']` by which the conorm multiplies degrees in Stichtenoth's Corollary 3.6.4. -/
noncomputable def geometricDegree : ℕ :=
  Module.finrank (constantCompositum F k' F') F'

/-
Proved by `(rfl)`, not `rfl`: the body of `geometricDegree` is not `@[expose]`d, so the equation is
definitional only inside this module, and downstream consumers need this lemma to pin the value.
-/
/-- The defining equation of the geometric degree: `n(F'/F)` is the degree of `F'` over the
compositum `F · k'`. -/
theorem geometricDegree_def :
    geometricDegree F k' F' = Module.finrank (constantCompositum F k' F') F' :=
  (rfl)

end Compositum

/-! ### Linear disjointness from the constant field -/

section LinearDisjoint

variable [Algebra k k'] [Algebra k' F'] [Algebra F F'] (F k' F')

variable [Algebra k F] [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F']

/-- **The compositum is generated by a primitive element of the constant field extension**: if `β`
generates `k' / k`, then `F · k'` is `F` with the image of `β` adjoined. -/
theorem constantCompositum_eq_adjoin_simple {β : k'} (hβ : k⟮β⟯ = ⊤) :
    constantCompositum F k' F' = F⟮algebraMap k' F' β⟯ := by
  set α := algebraMap k' F' β with hα
  have hrange : Set.range (algebraMap k' F') = (k⟮α⟯ : IntermediateField k F') := by
    rw [← IsScalarTower.toAlgHom_fieldRange k k' F', AlgHom.fieldRange_eq_map, ← hβ,
      IntermediateField.adjoin_map]
    simp [hα]
  have hle : k⟮α⟯ ≤ (F⟮α⟯).restrictScalars k :=
    adjoin_simple_le_iff.2 ((mem_restrictScalars k).2 (mem_adjoin_simple_self F α))
  refine le_antisymm ((constantCompositum_le_iff F k' F').2 fun c ↦ ?_)
    (adjoin_simple_le_iff.2 (algebraMap_mem_constantCompositum F k' F' β))
  have hc : algebraMap k' F' c ∈ k⟮α⟯ := hrange.le (Set.mem_range_self c)
  exact (mem_restrictScalars k).1 (hle hc)

/-- **Adjoining a finite separable constant field extension to the lower function field costs
exactly its degree**, provided the constant field downstairs is exact: `[F·k' : F] = [k' : k]`,
which is the degree form of linear disjointness of `F` and `k'` over `k`.

This is the degree consequence of Stichtenoth's Proposition 3.6.1(b); that proposition's own
statement — the persistence over `k'` of linear independence over `k` — is stronger and is not
formalized here.

This is the statement in which that condition has content, and it is stated over the full
compatible tower: `k` embeds in `F` and in `k'`, and the two routes `k → F → F'` and `k → k' → F'`
agree.  Both hypotheses are used: exactness of `k` in `F` keeps the minimal polynomial of a
constant irreducible over `F` (`Mathproof.Problem18ConstantFieldDegree20260930.minpoly.map_algebraMap_of_isIntegrallyClosedIn`), and
separability makes `k' / k` simple, so that a single such minimal polynomial computes the whole
degree. -/
theorem finrank_constantCompositum_eq_finrank_of_isSeparable (hex : IsIntegrallyClosedIn k F)
    [FiniteDimensional k k'] [Algebra.IsSeparable k k'] :
    Module.finrank F (constantCompositum F k' F') = Module.finrank k k' := by
  -- separability makes `k' / k` simple: let `β` generate it, and work with its image in `F'`
  obtain ⟨β, hβ⟩ := Field.exists_primitive_element k k'
  have hβint : IsIntegral k β := Algebra.IsIntegral.isIntegral β
  have hαint : IsIntegral k (algebraMap k' F' β) := hβint.map (IsScalarTower.toAlgHom k k' F')
  have hminpoly : minpoly k (algebraMap k' F' β) = minpoly k β :=
    minpoly.algebraMap_eq (algebraMap k' F').injective β
  calc Module.finrank F (constantCompositum F k' F')
      -- the compositum is `F` with the image of the generator adjoined
      = Module.finrank F F⟮algebraMap k' F' β⟯ := by
        rw [constantCompositum_eq_adjoin_simple F k' F' hβ]
      -- exactness of `k` in `F`: adjoining a constant costs the same over `F` as over `k`
    _ = Module.finrank k k⟮algebraMap k' F' β⟯ :=
        finrank_adjoin_simple_eq_finrank_adjoin_simple_of_isIntegrallyClosedIn hex hαint
      -- both degrees are the degree of the minimal polynomial of the generator, which the
      -- embedding `k' → F'` does not change
    _ = (minpoly k β).natDegree := by rw [adjoin.finrank hαint, hminpoly]
    _ = Module.finrank k k⟮β⟯ := (adjoin.finrank hβint).symm
      -- and `β` generates `k'`
    _ = Module.finrank k k' := by rw [hβ, IntermediateField.finrank_top']

end LinearDisjoint

end Mathproof.Problem18ConstantFieldDegree20260930
end ConstantPort1

namespace Mathproof.Problem18ConstantFieldDegree20260930
/-- Our Riemann--Roch constant-field hypothesis supplies actual relative integral closure. -/
theorem full_constant_integrallyClosed (k F : Type*) [Field k] [Field F] [Algebra k F]
    [FunctionField.IsFullConstantField k F] : IsIntegrallyClosedIn k F := by
  apply isIntegrallyClosedIn_iff.mpr
  refine ⟨(algebraMap k F).injective,?_⟩
  intro x hx
  obtain ⟨c,hc⟩ := FunctionField.IsFullConstantField.algebraic_mem x hx.isAlgebraic
  exact ⟨c,hc.symm⟩

/-- Finite separable constants have their full degree over an actual full-constant function field. -/
theorem full_constant_extension_degree (k F k' L : Type*)
    [Field k] [Field F] [Field k'] [Field L]
    [Algebra k F] [Algebra k k'] [Algebra k L] [Algebra F L] [Algebra k' L]
    [IsScalarTower k F L] [IsScalarTower k k' L]
    [FunctionField.IsFullConstantField k F] [FiniteDimensional k k'] [Algebra.IsSeparable k k'] :
    Module.finrank F (constantCompositum F k' L) = Module.finrank k k' :=
  finrank_constantCompositum_eq_finrank_of_isSeparable F k' L (full_constant_integrallyClosed k F)
end Mathproof.Problem18ConstantFieldDegree20260930
end

-- Module 823/1686: Mathproof.Meta.Problem18ConstantTensorTwist20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Actual constant-extension tensor coordinates and lifted field automorphisms. -/
noncomputable section
namespace Mathproof.Problem18ConstantTensorTwist20260930
open IntermediateField Module Problem18ConstantFieldDegree20260930
open scoped TensorProduct

variable (k F E L : Type*) [Field k] [Field F] [Field E] [Field L]
  [Algebra k F] [Algebra k E] [Algebra k L] [Algebra F L] [Algebra E L]
  [IsScalarTower k F L] [IsScalarTower k E L]

/-- Multiplication from the actual tensor product into the common field. -/
def constantTensorMap : F ⊗[k] E →ₐ[F] L :=
  AlgHom.liftEquiv k F E L (IsScalarTower.toAlgHom k E L)

@[simp] theorem constantTensorMap_tmul (a : F) (b : E) :
    constantTensorMap k F E L (a ⊗ₜ[k] b) = algebraMap F L a * algebraMap E L b := by
  simp [constantTensorMap, Algebra.smul_def]

variable [FiniteDimensional k E] [Algebra.IsSeparable k E]
  [FunctionField.IsFullConstantField k F]

/-- The tensor multiplication map is onto when the displayed field is the compositum. -/
theorem constantTensorMap_surjective (hgen : constantCompositum F E L = ⊤) :
    Function.Surjective (constantTensorMap k F E L) := by
  have hAlg : ∀ x ∈ Set.range (algebraMap E L), IsAlgebraic F x := by
    rintro _ ⟨e, rfl⟩
    exact ((Algebra.IsIntegral.isIntegral (R := k) e).map
      (IsScalarTower.toAlgHom k E L)).isAlgebraic.tower_top F
  have htop : Algebra.adjoin F (Set.range (algebraMap E L)) = ⊤ :=
    (IntermediateField.adjoin_eq_top_iff_of_isAlgebraic hAlg).mp hgen
  apply (AlgHom.range_eq_top (constantTensorMap k F E L)).mp
  apply top_unique
  rw [← htop]
  apply Algebra.adjoin_le
  rintro _ ⟨e, rfl⟩
  exact ⟨1 ⊗ₜ[k] e, by simp⟩

/-- Exact constant degrees make multiplication injective as well as surjective. -/
theorem constantTensorMap_bijective (hgen : constantCompositum F E L = ⊤) :
    Function.Bijective (constantTensorMap k F E L) := by
  have hd := full_constant_extension_degree k F E L
  rw [hgen, IntermediateField.finrank_top'] at hd
  letI : FiniteDimensional F L := Module.finite_of_finrank_pos (hd.symm ▸ finrank_pos)
  have hdim : finrank F (F ⊗[k] E) = finrank F L := by
    rw [Module.finrank_baseChange, hd]
  have hs := constantTensorMap_surjective k F E L hgen
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hs, hs⟩

/-- The actual tensor-product presentation of the constant extension. -/
def constantTensorEquiv (hgen : constantCompositum F E L = ⊤) :
    F ⊗[k] E ≃ₐ[F] L :=
  AlgEquiv.ofBijective (constantTensorMap k F E L) (constantTensorMap_bijective k F E L hgen)

@[simp] theorem constantTensorEquiv_tmul (hgen : constantCompositum F E L = ⊤)
    (a : F) (b : E) :
    constantTensorEquiv k F E L hgen (a ⊗ₜ[k] b) =
      algebraMap F L a * algebraMap E L b := constantTensorMap_tmul k F E L a b

/-- Simultaneous, independently specified automorphisms of the function field and constants
lift to a genuine automorphism of their compositum. -/
def tensorTwist (hgen : constantCompositum F E L = ⊤)
    (σ : F ≃ₐ[k] F) (τ : E ≃ₐ[k] E) : L ≃ₐ[k] L :=
  let e := (constantTensorEquiv k F E L hgen).restrictScalars k
  e.symm.trans ((Algebra.TensorProduct.congr σ τ).trans e)

@[simp] theorem tensorTwist_mul (hgen : constantCompositum F E L = ⊤)
    (σ : F ≃ₐ[k] F) (τ : E ≃ₐ[k] E) (a : F) (b : E) :
    tensorTwist k F E L hgen σ τ (algebraMap F L a * algebraMap E L b) =
      algebraMap F L (σ a) * algebraMap E L (τ b) := by
  rw [← constantTensorEquiv_tmul k F E L hgen a b]
  change (constantTensorEquiv k F E L hgen)
    ((Algebra.TensorProduct.congr σ τ)
      ((constantTensorEquiv k F E L hgen).symm
        ((constantTensorEquiv k F E L hgen) (a ⊗ₜ[k] b)))) = _
  rw [AlgEquiv.symm_apply_apply]
  exact constantTensorEquiv_tmul k F E L hgen (σ a) (τ b)

@[simp] theorem tensorTwist_left (hgen : constantCompositum F E L = ⊤)
    (σ : F ≃ₐ[k] F) (τ : E ≃ₐ[k] E) (a : F) :
    tensorTwist k F E L hgen σ τ (algebraMap F L a) = algebraMap F L (σ a) := by
  simpa using tensorTwist_mul k F E L hgen σ τ a 1

@[simp] theorem tensorTwist_right (hgen : constantCompositum F E L = ⊤)
    (σ : F ≃ₐ[k] F) (τ : E ≃ₐ[k] E) (b : E) :
    tensorTwist k F E L hgen σ τ (algebraMap E L b) = algebraMap E L (τ b) := by
  simpa using tensorTwist_mul k F E L hgen σ τ 1 b

end Mathproof.Problem18ConstantTensorTwist20260930
end
end

-- Module 824/1686: Mathproof.Meta.Problem18TensorTwistOrder20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Finite-order identities for the actual constant-extension twist. -/
noncomputable section
namespace Mathproof.Problem18TensorTwistOrder20260930
open Problem18ConstantFieldDegree20260930 Problem18ConstantTensorTwist20260930
open scoped TensorProduct
variable (k F E L : Type*) [Field k] [Field F] [Field E] [Field L]
  [Algebra k F] [Algebra k E] [Algebra k L] [Algebra F L] [Algebra E L]
  [IsScalarTower k F L] [IsScalarTower k E L]
  [FiniteDimensional k E] [Algebra.IsSeparable k E]
  [FunctionField.IsFullConstantField k F]

/-- Tensoring automorphisms is a genuine group homomorphism. -/
def tensorAutHom : (F ≃ₐ[k] F) × (E ≃ₐ[k] E) →* (F ⊗[k] E ≃ₐ[k] F ⊗[k] E) where
  toFun p := Algebra.TensorProduct.congr p.1 p.2
  map_one' := Algebra.TensorProduct.congr_refl
  map_mul' p q := Algebra.TensorProduct.congr_trans q.1 p.1 q.2 p.2

/-- The simultaneous twist construction respects multiplication and powers. -/
def tensorTwistHom (hgen : constantCompositum F E L = ⊤) :
    (F ≃ₐ[k] F) × (E ≃ₐ[k] E) →* (L ≃ₐ[k] L) :=
  ((constantTensorEquiv k F E L hgen).restrictScalars k).autCongr.toMonoidHom.comp
    (tensorAutHom k F E)

@[simp] theorem tensorTwistHom_apply (hgen : constantCompositum F E L = ⊤)
    (σ : F ≃ₐ[k] F) (τ : E ≃ₐ[k] E) :
    tensorTwistHom k F E L hgen (σ,τ) = tensorTwist k F E L hgen σ τ := rfl

end Mathproof.Problem18TensorTwistOrder20260930
end
end

-- Module 825/1686: Mathproof.Meta.Problem18ConstantExtensionExact20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Full constants are preserved by actual finite constant extension over a perfect field. -/
noncomputable section
namespace Mathproof.Problem18ConstantExtensionExact20260930
open IntermediateField Module Problem18ConstantFieldDegree20260930

variable (k F E L : Type*) [Field k] [Field F] [Field E] [Field L]
  [Algebra k F] [Algebra k E] [Algebra k L] [Algebra F L] [Algebra E L]
  [IsScalarTower k F L] [IsScalarTower k E L]
  [PerfectField k] [FiniteDimensional k E] [FunctionField.IsFullConstantField k F]

include k in
/-- An actual compositum with finite constants has exactly those constants. -/
theorem full_constant_extension_exact (hgen : constantCompositum F E L = ⊤) :
    FunctionField.IsFullConstantField E L := by
  constructor
  intro x hx
  let C : IntermediateField E L := E⟮x⟯
  have hxint : IsIntegral E x := isAlgebraic_iff_isIntegral.mp hx
  letI : FiniteDimensional E C := IntermediateField.adjoin.finiteDimensional hxint
  letI : FiniteDimensional k C := Module.Finite.trans E C
  letI : IsScalarTower k C L := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply k E C, ← IsScalarTower.algebraMap_apply E C L]
    exact IsScalarTower.algebraMap_apply k E L a
  have hgenC : constantCompositum F C L = ⊤ := by
    apply top_unique
    rw [← hgen]
    apply (constantCompositum_le_iff F E L).mpr
    intro c
    have hc := algebraMap_mem_constantCompositum F C L (algebraMap E C c)
    simpa only [← IsScalarTower.algebraMap_apply E C L] using hc
  have hE := full_constant_extension_degree k F E L
  have hC := full_constant_extension_degree k F C L
  rw [hgen, IntermediateField.finrank_top'] at hE
  rw [hgenC, IntermediateField.finrank_top'] at hC
  have hkc : finrank k C = finrank k E := hC.symm.trans hE
  have hec : finrank E C = 1 := by
    have ht := finrank_mul_finrank k E C
    rw [hkc] at ht
    exact Nat.eq_of_mul_eq_mul_left (finrank_pos (R := k) (M := E)) (by simpa using ht)
  have hbot : C = ⊥ := IntermediateField.finrank_eq_one_iff.mp hec
  have hxbot : x ∈ (⊥ : IntermediateField E L) := hbot ▸ mem_adjoin_simple_self E x
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hxbot
  exact ⟨c, hc.symm⟩

end Mathproof.Problem18ConstantExtensionExact20260930
end
end

-- Module 826/1686: Mathproof.Meta.Problem18FixedConstantDescent20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Actual fixed-field descent of constants, used for finite-field twists. -/
noncomputable section
namespace Mathproof.Problem18FixedConstantDescent20260930

variable (k L G : Type*) [Field k] [Field L] [Group G]
  [Algebra k L] [MulSemiringAction G L] [SMulCommClass G k L]

/-- The actual fixed field, retaining its base-field embedding. -/
def fixedIntermediate : IntermediateField k L where
  __ := FixedPoints.subfield G L
  algebraMap_mem' c g := smul_algebraMap g c

@[simp] theorem mem_fixedIntermediate (x : L) :
    x ∈ fixedIntermediate k L G ↔ ∀ g : G, g • x = x := Iff.rfl

/-- Artin's degree theorem for this actual intermediate field. -/
theorem fixedIntermediate_finrank [Fintype G] [FaithfulSMul G L] :
    Module.finrank (fixedIntermediate k L G) L = Fintype.card G :=
  FixedPoints.finrank_eq_card G L

variable (E : Type*) [Field E] [Algebra k E] [Algebra E L]
  [IsScalarTower k E L] [MulSemiringAction G E]
  [Algebra.IsInvariant k E G] [FunctionField.IsFullConstantField E L]

end Mathproof.Problem18FixedConstantDescent20260930
end
end

-- Module 827/1686: Mathproof.Meta.Problem18FrobeniusTwistField20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Construction and constant-field descent of actual finite-field Frobenius twists. -/
noncomputable section
namespace Mathproof.Problem18FrobeniusTwistField20260930
open IntermediateField Module Problem18ConstantFieldDegree20260930
  Problem18ConstantTensorTwist20260930 Problem18TensorTwistOrder20260930
  Problem18ConstantExtensionExact20260930 Problem18FixedConstantDescent20260930

variable (k E : Type*) [Field k] [Field E] [Fintype k] [Finite E] [Algebra k E]

/-- The elements fixed by relative Frobenius are precisely the original constants. -/
theorem frobenius_fixed_mem_range (c : E)
    (hc : FiniteField.frobeniusAlgEquivOfAlgebraic k E c = c) :
    c ∈ Set.range (algebraMap k E) := by
  apply (IsGalois.mem_range_algebraMap_iff_fixed c).mpr
  intro φ
  obtain ⟨i,rfl⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k E).surjective φ
  rw [AlgEquiv.coe_pow]
  exact Function.IsFixedPt.iterate hc i

variable (F L : Type*) [Field F] [Field L]
  [Algebra k F] [Algebra k L] [Algebra F L] [Algebra E L]
  [IsScalarTower k F L] [IsScalarTower k E L]
  [FunctionField.IsFullConstantField k F]

/-- The actual simultaneous function-field automorphism and constant Frobenius. -/
def frobeniusTwist (hgen : constantCompositum F E L = ⊤) (σ : F ≃ₐ[k] F) : L ≃ₐ[k] L :=
  tensorTwist k F E L hgen σ (FiniteField.frobeniusAlgEquivOfAlgebraic k E)

/-- Its cyclic subgroup acts on the original extended field. -/
def twistGroup (hgen : constantCompositum F E L = ⊤) (σ : F ≃ₐ[k] F) :
    Subgroup (L ≃ₐ[k] L) := Subgroup.zpowers (frobeniusTwist k E F L hgen σ)

/-- The descended twisted field is a concrete fixed intermediate field. -/
def twistField (hgen : constantCompositum F E L = ⊤) (σ : F ≃ₐ[k] F) :
    IntermediateField k L := fixedIntermediate k L (twistGroup k E F L hgen σ)

/-- Twisting by Frobenius gives exactly the original finite constant field. -/
theorem twistField_full_constants (hgen : constantCompositum F E L = ⊤) (σ : F ≃ₐ[k] F) :
    FunctionField.IsFullConstantField k (twistField k E F L hgen σ) := by
  letI := full_constant_extension_exact k F E L hgen
  constructor
  intro x hx
  have hxL : IsAlgebraic k (x : L) :=
    (isAlgebraic_iff_isIntegral.mp hx).map (twistField k E F L hgen σ).val |>.isAlgebraic
  obtain ⟨c,hc⟩ := FunctionField.IsFullConstantField.algebraic_mem (x : L) (hxL.tower_top E)
  have hfix : frobeniusTwist k E F L hgen σ (x : L) = x :=
    x.property ⟨_, Subgroup.mem_zpowers _⟩
  have hcfix : FiniteField.frobeniusAlgEquivOfAlgebraic k E c = c := by
    apply (algebraMap E L).injective
    rw [← tensorTwist_right k F E L hgen σ]
    change frobeniusTwist k E F L hgen σ (algebraMap E L c) = algebraMap E L c
    rw [← hc, hfix]
  obtain ⟨a,ha⟩ := frobenius_fixed_mem_range k E c hcfix
  refine ⟨a,?_⟩
  apply Subtype.ext
  change (x : L) = algebraMap k L a
  rw [hc, ← ha, IsScalarTower.algebraMap_apply k E L]

end Mathproof.Problem18FrobeniusTwistField20260930
end
end

-- Module 828/1686: Mathproof.Meta.Problem18Claude.Problem18ZeroDimFixedComponent20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! # Zero-dimensional Frobenius-fixed components are rational points (item 10, part (d))

A maximal ideal of `L[x]` (`L` algebraically closed) fixed by the coefficient Frobenius is the
kernel of evaluation at a rational point.  Lead module (Claude), 2026-10-01. -/

namespace Mathproof.Problem18ZeroDimFixedComponent20261001
open MvPolynomial
open Mathproof.Problem18FrobeniusComponentCollision20260930
open Mathproof.Problem18ComponentCollisionRecursion20260930
open Mathproof.Problem18FrobeniusTwistField20260930

variable {N : Nat} {K L : Type*} [Field K] [Fintype K] [Field L] [Algebra K L]
  [Algebra.IsAlgebraic K L]

theorem coefficientAutomorphism_X_sub_C (g : L ≃ₐ[K] L) (i : Fin N) (a : L) :
    coefficientAutomorphism (N := N) g (X i - C a) = X i - C (g a) := by
  simp [coefficientAutomorphism]

/-- The rational-point kernel is the vanishing ideal of the embedded point. -/
theorem rationalPointKernel_eq_vanishingIdeal (x : Fin N → K) :
    rationalPointKernel (L := L) x = vanishingIdeal L {fun i => algebraMap K L (x i)} := by
  ext p
  rw [mem_vanishingIdeal_singleton_iff]
  exact Iff.rfl

/-- An element of any field extension fixed by `x ↦ x^|K|` lies in the image of `K`
(root count of `X^|K| - X`); no finiteness of `L` is needed. -/
theorem pow_card_fixed_mem_range (x : L) (hx : x ^ Fintype.card K = x) :
    ∃ c : K, algebraMap K L c = x := by
  classical
  have hq1 : 1 < Fintype.card K := Fintype.one_lt_card
  let f : Polynomial L := Polynomial.X ^ Fintype.card K - Polynomial.X
  have hf0 : f ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero hq1
  have hdeg : f.natDegree = Fintype.card K := FiniteField.X_pow_card_sub_X_natDegree_eq hq1
  let S : Finset L := (Finset.univ : Finset K).image (algebraMap K L)
  have hS : S.card = Fintype.card K := by
    rw [Finset.card_image_of_injective _ (algebraMap K L).injective, Finset.card_univ]
  have hsub : S ⊆ f.roots.toFinset := by
    intro y hy
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hy
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf0]
    simp [f, Polynomial.IsRoot, ← map_pow, FiniteField.pow_card]
  have hcard : f.roots.toFinset.card ≤ Fintype.card K := by
    calc f.roots.toFinset.card ≤ f.roots.card := Multiset.toFinset_card_le _
      _ ≤ f.natDegree := Polynomial.card_roots' f
      _ = Fintype.card K := hdeg
  have heq : S = f.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hS]; exact hcard)
  have hx' : x ∈ f.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf0]
    simp [f, Polynomial.IsRoot, hx]
  rw [← heq] at hx'
  obtain ⟨c, -, hc⟩ := Finset.mem_image.mp hx'
  exact ⟨c, hc⟩

/-- A Frobenius-fixed maximal ideal of `L[x]` is a rational point. -/
theorem fixed_maximal_is_rational [IsAlgClosed L] (P : Ideal (MvPolynomial (Fin N) L))
    (hP : P.IsMaximal)
    (hfix : P.comap (coefficientAutomorphism (FiniteField.frobeniusAlgEquivOfAlgebraic K L)) = P) :
    ∃ x : Fin N → K, P = rationalPointKernel x := by
  obtain ⟨a, rfl⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.mp hP
  set g := FiniteField.frobeniusAlgEquivOfAlgebraic K L with hg
  have hfixa : ∀ i, a i ^ Fintype.card K = a i := by
    intro i
    have hmem : X i - C (a i) ∈ vanishingIdeal L {a} := by
      rw [mem_vanishingIdeal_singleton_iff]
      simp
    have h2 : X i - C (a i) ∈ (vanishingIdeal L {a}).comap (coefficientAutomorphism g) := by
      rw [hfix]
      exact hmem
    rw [Ideal.mem_comap, coefficientAutomorphism_X_sub_C, mem_vanishingIdeal_singleton_iff] at h2
    simp only [map_sub, aeval_X, aeval_C, Algebra.algebraMap_self_apply, sub_eq_zero] at h2
    exact (h2.symm : g (a i) = a i)
  choose x hx using fun i => pow_card_fixed_mem_range (K := K) (a i) (hfixa i)
  refine ⟨x, ?_⟩
  rw [rationalPointKernel_eq_vanishingIdeal]
  congr 2
  funext i
  exact (hx i).symm

/-- A zero-dimensional (maximal) geometric component of the displayed system that is individually
Frobenius-fixed yields a rational solution of every displayed equation. -/
theorem fixed_zero_dim_component_rational_point [IsAlgClosed L]
    (F : Set (MvPolynomial (Fin N) K)) (P : Ideal (MvPolynomial (Fin N) L))
    (hP : P ∈ (geometricIdeal (L := L) F).minimalPrimes) (hmax : P.IsMaximal)
    (hfix : P.comap (coefficientAutomorphism (FiniteField.frobeniusAlgEquivOfAlgebraic K L)) = P) :
    ∃ x : Fin N → K, ∀ f ∈ F, eval x f = 0 := by
  obtain ⟨x, rfl⟩ := fixed_maximal_is_rational P hmax hfix
  exact ⟨x, (geometricIdeal_le_rationalPointKernel_iff (L := L) F x).mp hP.1.2⟩

end Mathproof.Problem18ZeroDimFixedComponent20261001
end

-- Module 839/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeIMPBankLoad20261001
section
/-!
# A generic augmented Gaussian bank loader

`loadCom` writes, at the destination slot `bb` (register `bank`), the augmented elimination bank
for vectors `v : Fin m → Fin n → K` and a query `x : Fin n → K` held in dense source buffers
(`x t` at slot `xb + t`, `v i t` at slot `vb + i·n + t`):

* slots `bb + 0 … bb + 4` are zero;
* slots `bb + 5 + t` hold `x t` for `t < n`, and zero for `n ≤ t < n + m`;
* row `i < m` starts at `bb + rowStart (n+m) i`, with prefix `v i` and suffix the unit vector `e_i`.

Only literal stores of `0`, `1` (`constLoadE`), slot copies (`copyLoop`) and counted loops are used.
Claude lane, 2026-10-01.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace Mathproof.Problem18ClaudeIMPBankLoad20261001

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18IMPFieldPresentation20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeFieldMacros20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ClaudeIMPAxpy20261001
open Mathproof.Problem18ClaudeIMPCopy20261001
open Mathproof.Problem18ClaudeIMPPivot20261001
open Mathproof.Problem18ClaudeIMPReduce20261001
open Mathproof.Problem18ClaudePolyExprCom20261001

variable {K : Type} [Field K] [Fintype K] {F : FieldPresentation K} {r : FieldNames}

/-! ## Registers -/

/-- Inputs `bank xs vs nr mr`; work registers `Nr Lr k i ra sa ci`. -/
structure LNames where
  bank : String
  xs : String
  vs : String
  nr : String
  mr : String
  Nr : String
  Lr : String
  k : String
  i : String
  ra : String
  sa : String
  ci : String

def LNames.list (L : LNames) : List String :=
  [L.bank, L.xs, L.vs, L.nr, L.mr, L.Nr, L.Lr, L.k, L.i, L.ra, L.sa, L.ci]

/-- The registers the loader overwrites (besides `q.j`, `q.N` and the macro registers). -/
def LNames.work (L : LNames) : List String := [L.Nr, L.Lr, L.k, L.i, L.ra, L.sa, L.ci]

structure LNames.Valid (r : FieldNames) (q : RNames) (L : LNames) : Prop where
  nodup : L.list.Nodup
  reg : ∀ x ∈ L.list, x ∉ regNames r
  ws : ∀ x ∈ L.list, x ≠ q.WS
  j : ∀ x ∈ L.list, x ≠ q.j
  N : ∀ x ∈ L.list, x ≠ q.N

theorem LNames.Valid.ne {q : RNames} {L : LNames} (hL : L.Valid r q) (a b : ℕ) (ha : a < 12)
    (hb : b < 12) (hab : a ≠ b) :
    L.list[a]'(by simp [LNames.list]; omega) ≠ L.list[b]'(by simp [LNames.list]; omega) :=
  fun e => hab ((hL.nodup.getElem_inj_iff).mp e)

theorem LNames.mem (L : LNames) (a : ℕ) (ha : a < 12) :
    L.list[a]'(by simp [LNames.list]; omega) ∈ L.list := List.getElem_mem _

theorem evalB_var_eqB {B : ℕ} {σ : Env} {x : String} {v : ℕ} (h : σ.vars x = v) (hv : v < B) :
    (Expr.var x).evalB B σ = some v := by
  have := evalB_var (σ := σ) (x := x) (by rw [h]; exact hv)
  rw [h] at this; exact this

theorem evalB_plus {B : ℕ} {σ : Env} {e f : Expr} {a b : ℕ} (he : e.evalB B σ = some a)
    (hf : f.evalB B σ = some b) (h : a + b < B) : (plus e f).evalB B σ = some (a + b) := by
  have := evalB_bin (op := .add) he hf h
  simpa [plus, Bop.apply] using this

theorem evalB_mul {B : ℕ} {σ : Env} {e f : Expr} {a b : ℕ} (he : e.evalB B σ = some a)
    (hf : f.evalB B σ = some b) (h : a * b < B) : (Expr.bin .mul e f).evalB B σ = some (a * b) := by
  have := evalB_bin (op := .mul) he hf h
  simpa [Bop.apply] using this

/-! ## Zero fill -/

def fillBody (r : FieldNames) (q : RNames) (L : LNames) : Com :=
  .seq (constLoadE r q L.ci (plus (.var L.bank) (.var L.k)) (.lit 0))
    (.assign L.k (plus (.var L.k) (.lit 1)))

def fillCom (r : FieldNames) (q : RNames) (L : LNames) : Com :=
  .seq (.assign L.k (.lit 0)) (.while (.lt (.var L.k) (.var L.Lr)) (fillBody r q L))

def fillStep (e : ℕ) : ℕ := 19 * e + 19

def fillCost (e Lv : ℕ) : ℕ := 2 + ((4 + fillStep e) * Lv + 4)

theorem fill_run (q : RNames) (L : LNames) (hkS : L.k ∉ regNames r) (hkW : L.k ≠ q.WS)
    (hciS : L.ci ∉ regNames r) (hciW : L.ci ≠ q.WS) (hkc : L.k ≠ L.ci) (hbk : L.bank ≠ L.k)
    (hbc : L.bank ≠ L.ci) (hLk : L.Lr ≠ L.k) (hLc : L.Lr ≠ L.ci)
    {B Sn : ℕ} {σ : Env} (hS : Slots F r q.WS Sn B σ) {bb Lv : ℕ}
    (hb : σ.vars L.bank = bb) (hLv : σ.vars L.Lr = Lv) (hfit : bb + Lv ≤ Sn) :
    ∃ τ, Run B (fillCom r q L) σ τ (fillCost F.e Lv) ∧ Slots F r q.WS Sn B τ ∧
      (∀ s < Lv, val F r q.WS τ (bb + s) = 0) ∧
      (∀ s < Sn, (s < bb ∨ bb + Lv ≤ s) → val F r q.WS τ s = val F r q.WS σ s) ∧
      (∀ y, y ≠ L.k → y ≠ L.ci → τ.vars y = σ.vars y) ∧
      (∀ a, a ≠ r.mem → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hSB := hS.slots_word
  have hp1 : (0 : ℕ) < F.p := by have := F.prime.two_le; omega
  set σ0 := σ.setVar L.k 0 with hσ0
  have hS0 : Slots F r q.WS Sn B σ0 := Slots.setVar F r hS hkS hkW 0
  let I : Env → Prop := fun τ =>
    Slots F r q.WS Sn B τ ∧ τ.vars L.k ≤ Lv ∧ τ.vars L.bank = bb ∧ τ.vars L.Lr = Lv ∧
    (∀ s < τ.vars L.k, val F r q.WS τ (bb + s) = 0) ∧
    (∀ s < Sn, (s < bb ∨ bb + τ.vars L.k ≤ s) → val F r q.WS τ s = val F r q.WS σ s) ∧
    (∀ y, y ≠ L.k → y ≠ L.ci → τ.vars y = σ.vars y) ∧
    (∀ a, a ≠ r.mem → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧ τ.out = σ.out
  have hI0 : I σ0 := by
    refine ⟨hS0, by simp [hσ0], by simp [hσ0, hbk, hb], by simp [hσ0, hLk, hLv], ?_, ?_, ?_, ?_,
      ?_, ?_⟩
    · intro s hs; simp [hσ0] at hs
    · intro s _ _; exact val_setVar F r hkW σ 0 s
    · intro y hy _; simp [hσ0, hy]
    · intro a _; simp [hσ0]
    · simp [hσ0]
    · simp [hσ0]
  have hdef : ∀ τ, I τ → ∃ v, (Cond.lt (.var L.k) (.var L.Lr)).evalB B τ = some v := by
    intro τ hτ
    exact ⟨_, evalB_condLt (evalB_var (by have := hτ.2.1; omega))
      (evalB_var (by rw [hτ.2.2.2.1]; omega))⟩
  have hstep : ∀ τ, I τ → (Cond.lt (.var L.k) (.var L.Lr)).evalB B τ = some true →
      ∃ τ', Run B (fillBody r q L) τ τ' (fillStep F.e) ∧ I τ' ∧
        Lv - τ'.vars L.k < Lv - τ.vars L.k := by
    intro τ hτ hc
    obtain ⟨hSτ, hkτ, hbτ, hLτ, hzτ, hfτ, hxτ, haτ, hiτ, hoτ⟩ := hτ
    set kv := τ.vars L.k with hkv
    have hlt : kv < Lv := by
      rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by rw [hLτ]; omega)), hLτ] at hc
      simpa using hc
    have eS : (plus (.var L.bank) (.var L.k)).evalB B τ = some (bb + kv) :=
      evalB_plus (evalB_var_eqB hbτ (by omega)) (evalB_var (by omega)) (by omega)
    obtain ⟨τ1, hr1, hS1, hv1, hoth1, hvars1, harr1, hinp1, hout1⟩ :=
      constE_run q L.ci hciS hciW [L.bank, L.k]
        (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact hbc
            · exact hkc)
        (plus (.var L.bank) (.var L.k)) (by simp [plus, VarsIn]) hSτ eS (by omega) (.lit 0) []
        (by simp) trivial (evalB_lit (by omega)) hp1
    have hk1 : τ1.vars L.k = kv := hvars1 L.k hkc
    have eK : (plus (.var L.k) (.lit 1)).evalB B τ1 = some (kv + 1) :=
      evalB_plus (evalB_var_eqB hk1 (by omega)) (evalB_lit (by omega)) (by omega)
    refine ⟨τ1.setVar L.k (kv + 1), ?_, ⟨Slots.setVar F r hS1 hkS hkW _, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩, ?_⟩
    · refine (hr1.seq (Run.assign eK)).mono ?_
      simp only [constCostE, plus, Expr.size, fillStep]; omega
    · simp; omega
    · simp [hbk, hvars1 L.bank hbc, hbτ]
    · simp [hLk, hvars1 L.Lr hLc, hLτ]
    · intro s hs
      simp only [vars_setVar, if_true] at hs
      rw [val_setVar F r hkW]
      by_cases hsk : s = kv
      · subst hsk; rw [hv1]; simp
      · rw [hoth1 (bb + s) (by omega) (by omega)]; exact hzτ s (by omega)
    · intro s hs ho
      simp only [vars_setVar, if_true] at ho
      rw [val_setVar F r hkW, hoth1 s hs (by omega)]
      exact hfτ s hs (by omega)
    · intro y hy1 hy2
      simp only [vars_setVar, if_neg hy1]
      rw [hvars1 y hy2, hxτ y hy1 hy2]
    · intro a ha
      simp only [arrs_setVar]
      rw [harr1 a ha, haτ a ha]
    · simp only [inp_setVar]; rw [hinp1, hiτ]
    · simp only [out_setVar]; rw [hout1, hoτ]
    · simp; omega
  obtain ⟨τ, hr, hI, hc⟩ := Run.while_count I (fun τ => Lv - τ.vars L.k) (fillStep F.e)
    hdef hstep hI0
  obtain ⟨hSτ, hkτ, hbτ, hLτ, hzτ, hfτ, hxτ, haτ, hiτ, hoτ⟩ := hI
  have hkL : τ.vars L.k = Lv := by
    rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by rw [hLτ]; omega)), hLτ] at hc
    simp at hc; omega
  refine ⟨τ, ?_, hSτ, fun s hs => hzτ s (by omega), fun s hs ho => hfτ s hs (by omega),
    hxτ, haτ, hiτ, hoτ⟩
  refine ((Run.assign (x := L.k) (evalB_lit (σ := σ) (n := 0) (by omega))).seq hr).mono ?_
  apply le_of_eq
  simp only [fillCost, Cond.size, Expr.size, hσ0, vars_setVar, if_true, Nat.sub_zero]
  try ring

/-! ## The rows `v_i ‖ e_i` -/

theorem rs_succ (N a : ℕ) : rowStart N (a + 1) = rowStart N a + N := by
  unfold rowStart; ring

theorem rs_le {N a b : ℕ} (h : a + 1 ≤ b) : rowStart N a + N ≤ rowStart N b := by
  rw [← rs_succ]; unfold rowStart; have := Nat.mul_le_mul_right N h; omega

theorem rs_mono {N a b : ℕ} (h : a ≤ b) : rowStart N a ≤ rowStart N b := by
  unfold rowStart; have := Nat.mul_le_mul_right N h; omega

theorem mul_add_leB {n a m : ℕ} (h : a + 1 ≤ m) : a * n + n ≤ m * n := by
  have := Nat.mul_le_mul_right n h; rw [Nat.add_mul, Nat.one_mul] at this; exact this

def raE (L : LNames) : Expr :=
  plus (plus (plus (.var L.bank) (.lit 5)) (.var L.Nr)) (.bin .mul (.var L.i) (.var L.Nr))

def saE (L : LNames) : Expr := plus (.var L.vs) (.bin .mul (.var L.i) (.var L.nr))

def oneE (L : LNames) : Expr := plus (plus (.var L.ra) (.var L.nr)) (.var L.i)

def rowBody (M : FieldMacros F r) (q : RNames) (L : LNames) : Com :=
  .seq (.assign L.ra (raE L))
  (.seq (.assign L.sa (saE L))
  (.seq (copyLoop M q (.var L.ra) (.var L.sa))
  (.seq (constLoadE r q L.ci (oneE L) (.lit 1))
    (.assign L.i (plus (.var L.i) (.lit 1))))))

def rowLoop (M : FieldMacros F r) (q : RNames) (L : LNames) : Com :=
  .seq (.assign L.i (.lit 0)) (.while (.lt (.var L.i) (.var L.mr)) (rowBody M q L))

def rowStep (cp e n : ℕ) : ℕ := 10 + (6 + ((2 + (37 + cp) * n + 4) + (21 * e + 17 + 4)))

def rowCost (cp e n m : ℕ) : ℕ := 2 + ((4 + rowStep cp e n) * m + 4)

theorem row_run (M : FieldMacros F r) (q : RNames) (hq : q.Valid r) (L : LNames)
    (hL : L.Valid r q) {B Sn : ℕ} {σ : Env} (hS : Slots F r q.WS Sn B σ) {bb vb n m : ℕ}
    (hb : σ.vars L.bank = bb) (hvb : σ.vars L.vs = vb) (hn : σ.vars L.nr = n)
    (hm : σ.vars L.mr = m) (hNr : σ.vars L.Nr = n + m) (hN : σ.vars q.N = n)
    (hfit : bb + rowStart (n + m) m ≤ Sn) (hvfit : vb + m * n ≤ Sn)
    (hdisj : vb + m * n ≤ bb ∨ bb + rowStart (n + m) m ≤ vb)
    (hzero : ∀ s, rowStart (n + m) 0 ≤ s → s < rowStart (n + m) m →
      val F r q.WS σ (bb + s) = 0)
    (v : Fin m → Fin n → K)
    (hv : ∀ (a : Fin m) (t : Fin n), val F r q.WS σ (vb + a.val * n + t.val) = v a t) :
    ∃ τ, Run B (rowLoop M q L) σ τ (rowCost M.costPoint F.e n m) ∧ Slots F r q.WS Sn B τ ∧
      (∀ (a : Fin m) (t : Fin n),
        val F r q.WS τ (bb + rowStart (n + m) a.val + t.val) = v a t) ∧
      (∀ (a u : Fin m), val F r q.WS τ (bb + rowStart (n + m) a.val + n + u.val) =
        if u = a then 1 else 0) ∧
      (∀ s < Sn, (s < bb + rowStart (n + m) 0 ∨ bb + rowStart (n + m) m ≤ s) →
        val F r q.WS τ s = val F r q.WS σ s) ∧
      (∀ y, y ∉ regNames r → y ≠ q.j → y ≠ L.i → y ≠ L.ra → y ≠ L.sa → y ≠ L.ci →
        τ.vars y = σ.vars y) ∧
      (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧
      τ.out = σ.out := by
  have hSB := hS.slots_word
  have hp1 : (1 : ℕ) < F.p := F.prime.one_lt
  set N := n + m with hNdef
  -- names
  have mem : ∀ {y : String}, y ∈ L.list → y ∉ regNames r ∧ y ≠ q.WS ∧ y ≠ q.j ∧ y ≠ q.N :=
    fun hy => ⟨hL.reg _ hy, hL.ws _ hy, hL.j _ hy, hL.N _ hy⟩
  have hiS : L.i ∉ regNames r := (mem (by simp [LNames.list])).1
  have hraS : L.ra ∉ regNames r := (mem (by simp [LNames.list])).1
  have hsaS : L.sa ∉ regNames r := (mem (by simp [LNames.list])).1
  have hciS : L.ci ∉ regNames r := (mem (by simp [LNames.list])).1
  have hiW : L.i ≠ q.WS := (mem (by simp [LNames.list])).2.1
  have hraW : L.ra ≠ q.WS := (mem (by simp [LNames.list])).2.1
  have hsaW : L.sa ≠ q.WS := (mem (by simp [LNames.list])).2.1
  have hciW : L.ci ≠ q.WS := (mem (by simp [LNames.list])).2.1
  have hiJ : L.i ≠ q.j := (mem (by simp [LNames.list])).2.2.1
  have hraJ : L.ra ≠ q.j := (mem (by simp [LNames.list])).2.2.1
  have hsaJ : L.sa ≠ q.j := (mem (by simp [LNames.list])).2.2.1
  have hNS : q.N ∉ regNames r := hq.avoid _ q.N_mem
  have hNj : q.N ≠ q.j := hq.ne_of (by intro h; simp [RNames.list, h])
  -- the tracked registers are kept by the body
  have keepReg : ∀ y, y ∈ [L.bank, L.vs, L.nr, L.mr, L.Nr, q.N] →
      y ∉ regNames r ∧ y ≠ q.j ∧ y ≠ L.i ∧ y ≠ L.ra ∧ y ≠ L.sa ∧ y ≠ L.ci := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨(mem (by simp [LNames.list])).1, (mem (by simp [LNames.list])).2.2.1, hL.ne 0 8 (by omega) (by omega)
        (by omega), hL.ne 0 9 (by omega) (by omega) (by omega), hL.ne 0 10 (by omega) (by omega)
        (by omega), hL.ne 0 11 (by omega) (by omega) (by omega)⟩
    · exact ⟨(mem (by simp [LNames.list])).1, (mem (by simp [LNames.list])).2.2.1, hL.ne 2 8 (by omega) (by omega)
        (by omega), hL.ne 2 9 (by omega) (by omega) (by omega), hL.ne 2 10 (by omega) (by omega)
        (by omega), hL.ne 2 11 (by omega) (by omega) (by omega)⟩
    · exact ⟨(mem (by simp [LNames.list])).1, (mem (by simp [LNames.list])).2.2.1, hL.ne 3 8 (by omega) (by omega)
        (by omega), hL.ne 3 9 (by omega) (by omega) (by omega), hL.ne 3 10 (by omega) (by omega)
        (by omega), hL.ne 3 11 (by omega) (by omega) (by omega)⟩
    · exact ⟨(mem (by simp [LNames.list])).1, (mem (by simp [LNames.list])).2.2.1, hL.ne 4 8 (by omega) (by omega)
        (by omega), hL.ne 4 9 (by omega) (by omega) (by omega), hL.ne 4 10 (by omega) (by omega)
        (by omega), hL.ne 4 11 (by omega) (by omega) (by omega)⟩
    · exact ⟨(mem (by simp [LNames.list])).1, (mem (by simp [LNames.list])).2.2.1, hL.ne 5 8 (by omega) (by omega)
        (by omega), hL.ne 5 9 (by omega) (by omega) (by omega), hL.ne 5 10 (by omega) (by omega)
        (by omega), hL.ne 5 11 (by omega) (by omega) (by omega)⟩
    · exact ⟨hNS, hNj, fun e => (mem (y := L.i) (by simp [LNames.list])).2.2.2 e.symm,
        fun e => (mem (y := L.ra) (by simp [LNames.list])).2.2.2 e.symm,
        fun e => (mem (y := L.sa) (by simp [LNames.list])).2.2.2 e.symm,
        fun e => (mem (y := L.ci) (by simp [LNames.list])).2.2.2 e.symm⟩
  have hira : L.i ≠ L.ra := hL.ne 8 9 (by omega) (by omega) (by omega)
  have hisa : L.i ≠ L.sa := hL.ne 8 10 (by omega) (by omega) (by omega)
  have hici : L.i ≠ L.ci := hL.ne 8 11 (by omega) (by omega) (by omega)
  have hrasa : L.ra ≠ L.sa := hL.ne 9 10 (by omega) (by omega) (by omega)
  have hraci : L.ra ≠ L.ci := hL.ne 9 11 (by omega) (by omega) (by omega)
  have hsaci : L.sa ≠ L.ci := hL.ne 10 11 (by omega) (by omega) (by omega)
  have hnrci : L.nr ≠ L.ci := (keepReg L.nr (by simp)).2.2.2.2.2
  -- the invariant
  let I : Env → Prop := fun τ =>
    Slots F r q.WS Sn B τ ∧ τ.vars L.i ≤ m ∧
    (∀ y, y ∉ regNames r → y ≠ q.j → y ≠ L.i → y ≠ L.ra → y ≠ L.sa → y ≠ L.ci →
      τ.vars y = σ.vars y) ∧
    (∀ (a : Fin m), a.val < τ.vars L.i → ∀ t : Fin n,
      val F r q.WS τ (bb + rowStart N a.val + t.val) = v a t) ∧
    (∀ (a : Fin m), a.val < τ.vars L.i → ∀ u : Fin m,
      val F r q.WS τ (bb + rowStart N a.val + n + u.val) = if u = a then 1 else 0) ∧
    (∀ s < Sn, (s < bb + rowStart N 0 ∨ bb + rowStart N (τ.vars L.i) ≤ s) →
      val F r q.WS τ s = val F r q.WS σ s) ∧
    (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧ τ.out = σ.out
  set σ0 := σ.setVar L.i 0 with hσ0
  have hI0 : I σ0 := by
    refine ⟨Slots.setVar F r hS hiS hiW 0, by simp [hσ0], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro y _ _ hy _ _ _; simp [hσ0, hy]
    · intro a ha; simp [hσ0] at ha
    · intro a ha; simp [hσ0] at ha
    · intro s _ _; exact val_setVar F r hiW σ 0 s
    · intro a _ _; simp [hσ0]
    · simp [hσ0]
    · simp [hσ0]
  have hdef : ∀ τ, I τ → ∃ w, (Cond.lt (.var L.i) (.var L.mr)).evalB B τ = some w := by
    intro τ hτ
    have hmτ : τ.vars L.mr = m := by
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := keepReg L.mr (by simp)
      rw [hτ.2.2.1 _ a1 a2 a3 a4 a5 a6, hm]
    have : m ≤ rowStart N m := by unfold rowStart; omega
    exact ⟨_, evalB_condLt (evalB_var (by have := hτ.2.1; omega))
      (evalB_var (by rw [hmτ]; omega))⟩
  have hstep : ∀ τ, I τ → (Cond.lt (.var L.i) (.var L.mr)).evalB B τ = some true →
      ∃ τ', Run B (rowBody M q L) τ τ' (rowStep M.costPoint F.e n) ∧ I τ' ∧
        m - τ'.vars L.i < m - τ.vars L.i := by
    intro τ hτ hc
    obtain ⟨hSτ, hiτ, hxτ, hpτ, hsτ, hfτ, haτ, hinτ, houτ⟩ := hτ
    have kr : ∀ y, y ∈ [L.bank, L.vs, L.nr, L.mr, L.Nr, q.N] → τ.vars y = σ.vars y := by
      intro y hy
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := keepReg y hy
      exact hxτ y a1 a2 a3 a4 a5 a6
    have hbτ : τ.vars L.bank = bb := by rw [kr _ (by simp), hb]
    have hvτ : τ.vars L.vs = vb := by rw [kr _ (by simp), hvb]
    have hnτ : τ.vars L.nr = n := by rw [kr _ (by simp), hn]
    have hmτ : τ.vars L.mr = m := by rw [kr _ (by simp), hm]
    have hNrτ : τ.vars L.Nr = N := by rw [kr _ (by simp), hNr]
    have hNτ : τ.vars q.N = n := by rw [kr _ (by simp), hN]
    set iv := τ.vars L.i with hivdef
    have hlt : iv < m := by
      have hmB : m < B := by
        have : m ≤ rowStart N m := by unfold rowStart; omega
        omega
      rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by rw [hmτ]; omega)), hmτ] at hc
      simpa using hc
    have hRle : rowStart N iv + N ≤ rowStart N m := rs_le (by omega)
    have hR0 : rowStart N 0 ≤ rowStart N iv := rs_mono (by omega)
    have hRiv : rowStart N iv = 5 + N + iv * N := rfl
    have hRm : rowStart N m = 5 + N + m * N := rfl
    set R := bb + rowStart N iv with hRdef
    -- `ra`
    have eRa : (raE L).evalB B τ = some R := by
      have h1 : (plus (plus (.var L.bank) (.lit 5)) (.var L.Nr)).evalB B τ = some (bb + 5 + N) :=
        evalB_plus (evalB_plus (evalB_var_eqB hbτ (by omega)) (evalB_lit (by omega)) (by omega))
          (evalB_var_eqB hNrτ (by omega)) (by omega)
      have h2 : (Expr.bin .mul (.var L.i) (.var L.Nr)).evalB B τ = some (iv * N) :=
        evalB_mul (evalB_var (by omega)) (evalB_var_eqB hNrτ (by omega)) (by omega)
      have h3 := evalB_plus h1 h2 (by omega)
      rw [show bb + 5 + N + iv * N = R by omega] at h3
      exact h3
    set τ1 := τ.setVar L.ra R with hτ1
    have v1 : ∀ y, y ≠ L.ra → τ1.vars y = τ.vars y := fun y hy => by simp [hτ1, hy]
    -- `sa`
    have hmn : iv * n + n ≤ m * n := mul_add_leB (by omega)
    have eSa : (saE L).evalB B τ1 = some (vb + iv * n) := by
      have hi1 : τ1.vars L.i = iv := v1 _ hira
      have hn1 : τ1.vars L.nr = n := by rw [v1 _ (keepReg L.nr (by simp)).2.2.2.1, hnτ]
      have hv1' : τ1.vars L.vs = vb := by rw [v1 _ (keepReg L.vs (by simp)).2.2.2.1, hvτ]
      have h2 : (Expr.bin .mul (.var L.i) (.var L.nr)).evalB B τ1 = some (iv * n) :=
        evalB_mul (evalB_var_eqB hi1 (by omega)) (evalB_var_eqB hn1 (by omega)) (by omega)
      exact evalB_plus (evalB_var_eqB hv1' (by omega)) h2 (by omega)
    set τ2 := τ1.setVar L.sa (vb + iv * n) with hτ2
    have v2 : ∀ y, y ≠ L.ra → y ≠ L.sa → τ2.vars y = τ.vars y := fun y h1 h2 => by
      simp [hτ2, h2, v1 y h1]
    have hS2 : Slots F r q.WS Sn B τ2 :=
      Slots.setVar F r (Slots.setVar F r hSτ hraS hraW R) hsaS hsaW _
    have val2 : ∀ s, val F r q.WS τ2 s = val F r q.WS τ s := fun s => by
      rw [hτ2, val_setVar F r hsaW, hτ1, val_setVar F r hraW]
    -- the copy of `v_i`
    have eR2 : (Expr.var L.ra).evalB B τ2 = some R :=
      evalB_var_eqB (v := R) (by simp [hτ2, hτ1, hrasa]) (by omega)
    have eS2 : (Expr.var L.sa).evalB B τ2 = some (vb + iv * n) :=
      evalB_var_eqB (v := vb + iv * n) (by simp [hτ2]) (by omega)
    have hN2 : τ2.vars q.N = n := by
      rw [v2 _ (keepReg q.N (by simp)).2.2.2.1 (keepReg q.N (by simp)).2.2.2.2.1, hNτ]
    obtain ⟨τ3, hr3, hS3, hv3, hf3, hx3, -, ha3, hi3, ho3⟩ :=
      copy_run M q hq [L.ra, L.sa]
        (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact ⟨hraS, hraJ⟩
            · exact ⟨hsaS, hsaJ⟩)
        (.var L.ra) (.var L.sa) (by simp [VarsIn]) (by simp [VarsIn]) hS2 eR2 eS2 hN2
        (by omega) (by omega) (by rcases hdisj with h | h <;> [right; left] <;> omega)
    -- the one
    have v3 : ∀ y, y ∉ regNames r → y ≠ q.j → τ3.vars y = τ2.vars y := hx3
    have eOne : (oneE L).evalB B τ3 = some (R + n + iv) := by
      have er : τ3.vars L.ra = R := by rw [v3 _ hraS hraJ]; simp [hτ2, hτ1, hrasa]
      have en : τ3.vars L.nr = n := by
        obtain ⟨a1, a2, _, a4, a5, _⟩ := keepReg L.nr (by simp)
        rw [v3 _ a1 a2, v2 _ a4 a5, hnτ]
      have ei : τ3.vars L.i = iv := by
        rw [v3 _ hiS hiJ, v2 _ hira hisa]
      exact evalB_plus (evalB_plus (evalB_var_eqB er (by omega)) (evalB_var_eqB en (by omega))
        (by omega)) (evalB_var_eqB ei (by omega)) (by omega)
    obtain ⟨τ4, hr4, hS4, hv4, hoth4, hvars4, harr4, hinp4, hout4⟩ :=
      constE_run q L.ci hciS hciW [L.ra, L.nr, L.i]
        (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl
            · exact hraci
            · exact hnrci
            · exact hici)
        (oneE L) (by simp [oneE, plus, VarsIn]) hS3 eOne (by omega) (.lit 1) [] (by simp) trivial
        (evalB_lit (by omega)) hp1
    have ei4 : τ4.vars L.i = iv := by
      rw [hvars4 _ hici, v3 _ hiS hiJ, v2 _ hira hisa]
    have eI : (plus (.var L.i) (.lit 1)).evalB B τ4 = some (iv + 1) :=
      evalB_plus (evalB_var_eqB ei4 (by omega)) (evalB_lit (by omega)) (by omega)
    set τ5 := τ4.setVar L.i (iv + 1) with hτ5
    -- what the step does to the slots
    have keep : ∀ s < Sn, s ≠ R + n + iv → (s < R ∨ R + n ≤ s) →
        val F r q.WS τ5 s = val F r q.WS τ s := by
      intro s hs h1 h2
      rw [hτ5, val_setVar F r hiW, hoth4 s hs h1, hf3 s hs h2, val2]
    have copied : ∀ t : Fin n, val F r q.WS τ5 (R + t.val) = v ⟨iv, hlt⟩ t := by
      intro t
      have ht := t.isLt
      rw [hτ5, val_setVar F r hiW, hoth4 (R + t.val) (by omega) (by omega), hv3 t.val ht,
        val2]
      rw [hfτ (vb + iv * n + t.val) (by omega) (by
        rcases hdisj with h | h
        · left; omega
        · right; omega)]
      exact hv ⟨iv, hlt⟩ t
    have one : val F r q.WS τ5 (R + n + iv) = 1 := by
      rw [hτ5, val_setVar F r hiW, hv4]; simp
    refine ⟨τ5, ?_, ⟨Slots.setVar F r hS4 hiS hiW _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · refine ((Run.assign eRa).seq ((Run.assign eSa).seq (hr3.seq (hr4.seq
        (Run.assign eI))))).mono (le_of_eq ?_)
      simp only [rowStep, raE, saE, oneE, plus, Expr.size, copyCost, copyStep, constCostE]
      try ring
    · simp [hτ5]; omega
    · intro y y1 y2 y3 y4 y5 y6
      rw [hτ5, vars_setVar, if_neg y3, hvars4 _ y6, v3 _ y1 y2, v2 _ y4 y5, hxτ y y1 y2 y3 y4 y5 y6]
    · intro a ha t
      have ht := t.isLt
      simp only [hτ5, vars_setVar, if_true] at ha
      by_cases hai : a.val = iv
      · have hae : a = ⟨iv, hlt⟩ := Fin.ext hai
        subst hae
        exact copied t
      · have hle : rowStart N a.val + N ≤ rowStart N iv := rs_le (by omega)
        rw [keep _ (by omega) (by omega) (Or.inl (by omega))]
        exact hpτ a (by omega) t
    · intro a ha u
      have hu := u.isLt
      simp only [hτ5, vars_setVar, if_true] at ha
      by_cases hai : a.val = iv
      · by_cases hu' : u.val = iv
        · have hue : u = a := Fin.ext (hu'.trans hai.symm)
          rw [if_pos hue, hai, hu']
          exact one
        · rw [if_neg (fun e => hu' (by rw [e]; exact hai)), hai,
            keep _ (by omega) (by omega) (Or.inr (by omega)),
            hfτ _ (by omega) (Or.inr (by omega))]
          have hz := hzero (rowStart N iv + n + u.val) (by omega) (by omega)
          rw [show bb + (rowStart N iv + n + u.val) = R + n + u.val by omega] at hz
          exact hz
      · have hle : rowStart N a.val + N ≤ rowStart N iv := rs_le (by omega)
        rw [keep _ (by omega) (by omega) (Or.inl (by omega))]
        exact hsτ a (by omega) u
    · intro s hs ho
      simp only [hτ5, vars_setVar, if_true, rs_succ] at ho
      rcases ho with ho | ho
      · rw [keep s hs (by omega) (Or.inl (by omega))]
        exact hfτ s hs (Or.inl ho)
      · rw [keep s hs (by omega) (Or.inr (by omega))]
        exact hfτ s hs (Or.inr (by omega))
    · intro a h1 h2
      rw [hτ5, arrs_setVar, harr4 a h1, ha3 a h1 h2, hτ2, arrs_setVar, hτ1, arrs_setVar,
        haτ a h1 h2]
    · rw [hτ5, inp_setVar, hinp4, hi3, hτ2, inp_setVar, hτ1, inp_setVar, hinτ]
    · rw [hτ5, out_setVar, hout4, ho3, hτ2, out_setVar, hτ1, out_setVar, houτ]
    · simp [hτ5]; omega
  obtain ⟨τ, hr, hI, hc⟩ := Run.while_count I (fun τ => m - τ.vars L.i)
    (rowStep M.costPoint F.e n) hdef hstep hI0
  obtain ⟨hSτ, hiτ, hxτ, hpτ, hsτ, hfτ, haτ, hinτ, houτ⟩ := hI
  have hmτ : τ.vars L.mr = m := by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := keepReg L.mr (by simp)
    rw [hxτ _ a1 a2 a3 a4 a5 a6, hm]
  have him : τ.vars L.i = m := by
    have : m ≤ rowStart N m := by unfold rowStart; omega
    rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by rw [hmτ]; omega)), hmτ] at hc
    simp at hc; omega
  refine ⟨τ, ?_, hSτ, fun a t => hpτ a (by omega) t, fun a u => hsτ a (by omega) u,
    fun s hs ho => hfτ s hs (by rw [him]; exact ho), hxτ, haτ, hinτ, houτ⟩
  refine ((Run.assign (x := L.i) (evalB_lit (σ := σ) (n := 0) (by omega))).seq hr).mono
    (le_of_eq ?_)
  simp only [rowCost, Cond.size, Expr.size, hσ0, vars_setVar, if_true, Nat.sub_zero]
  try ring

/-! ## The loader -/

/-- `Nr := n+m; Lr := rowStart (n+m) m`; zero `[bank, bank+Lr)`; copy `x` to `bank+5`;
write the rows `v_i ‖ e_i`; finally `q.N := n+m`. -/
def loadCom (M : FieldMacros F r) (q : RNames) (L : LNames) : Com :=
  .seq (.assign L.Nr (plus (.var L.nr) (.var L.mr)))
  (.seq (.assign L.Lr (plus (plus (.lit 5) (.var L.Nr)) (.bin .mul (.var L.mr) (.var L.Nr))))
  (.seq (fillCom r q L)
  (.seq (.assign q.N (.var L.nr))
  (.seq (copyLoop M q (plus (.var L.bank) (.lit 5)) (.var L.xs))
  (.seq (rowLoop M q L)
    (.assign q.N (.var L.Nr)))))))

/-- The cost: `cp = M.costPoint`, `e = F.e`.  Quadratic in `n + m`, linear in `e` and `cp`. -/
def loadCost (cp e n m : ℕ) : ℕ :=
  4 + (8 + (fillCost e (rowStart (n + m) m) + (2 + ((2 + (39 + cp) * n + 4) +
    (rowCost cp e n m + 2)))))

set_option maxHeartbeats 1600000 in
/-- **The augmented Gaussian bank loader.** -/
theorem load_run (M : FieldMacros F r) (q : RNames) (hq : q.Valid r) (L : LNames)
    (hL : L.Valid r q) {B Sn : ℕ} {σ : Env} (hS : Slots F r q.WS Sn B σ) {bb xb vb n m : ℕ}
    (hb : σ.vars L.bank = bb) (hxb : σ.vars L.xs = xb) (hvb : σ.vars L.vs = vb)
    (hn : σ.vars L.nr = n) (hm : σ.vars L.mr = m)
    (hfit : bb + rowStart (n + m) m ≤ Sn) (hxfit : xb + n ≤ Sn) (hvfit : vb + m * n ≤ Sn)
    (hxdisj : xb + n ≤ bb ∨ bb + rowStart (n + m) m ≤ xb)
    (hvdisj : vb + m * n ≤ bb ∨ bb + rowStart (n + m) m ≤ vb)
    (x : Fin n → K) (v : Fin m → Fin n → K)
    (hx : ∀ t : Fin n, val F r q.WS σ (xb + t.val) = x t)
    (hv : ∀ (a : Fin m) (t : Fin n), val F r q.WS σ (vb + a.val * n + t.val) = v a t) :
    ∃ τ, Run B (loadCom M q L) σ τ (loadCost M.costPoint F.e n m) ∧ Slots F r q.WS Sn B τ ∧
      (∀ s < 5, val F r q.WS τ (bb + s) = 0) ∧
      (∀ t : Fin n, val F r q.WS τ (bb + 5 + t.val) = x t) ∧
      (∀ u < m, val F r q.WS τ (bb + 5 + n + u) = 0) ∧
      (∀ (a : Fin m) (t : Fin n),
        val F r q.WS τ (bb + rowStart (n + m) a.val + t.val) = v a t) ∧
      (∀ (a u : Fin m), val F r q.WS τ (bb + rowStart (n + m) a.val + n + u.val) =
        if u = a then 1 else 0) ∧
      (∀ s < Sn, (s < bb ∨ bb + rowStart (n + m) m ≤ s) →
        val F r q.WS τ s = val F r q.WS σ s) ∧
      (∀ y, y ∉ regNames r → y ≠ q.j → y ≠ q.N → y ∉ L.work → τ.vars y = σ.vars y) ∧
      τ.vars q.N = n + m ∧
      (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧
      τ.out = σ.out := by
  have hSB := hS.slots_word
  set N := n + m with hNdef
  set Lv := rowStart N m with hLv
  have hLvE : Lv = 5 + N + m * N := rfl
  have mem : ∀ {y : String}, y ∈ L.list → y ∉ regNames r ∧ y ≠ q.WS ∧ y ≠ q.j ∧ y ≠ q.N :=
    fun hy => ⟨hL.reg _ hy, hL.ws _ hy, hL.j _ hy, hL.N _ hy⟩
  have hNrS : L.Nr ∉ regNames r := (mem (by simp [LNames.list])).1
  have hLrS : L.Lr ∉ regNames r := (mem (by simp [LNames.list])).1
  have hkS : L.k ∉ regNames r := (mem (by simp [LNames.list])).1
  have hciS : L.ci ∉ regNames r := (mem (by simp [LNames.list])).1
  have hNrW : L.Nr ≠ q.WS := (mem (by simp [LNames.list])).2.1
  have hLrW : L.Lr ≠ q.WS := (mem (by simp [LNames.list])).2.1
  have hkW : L.k ≠ q.WS := (mem (by simp [LNames.list])).2.1
  have hciW : L.ci ≠ q.WS := (mem (by simp [LNames.list])).2.1
  have hbS : L.bank ∉ regNames r := (mem (by simp [LNames.list])).1
  have hxS : L.xs ∉ regNames r := (mem (by simp [LNames.list])).1
  have hbJ : L.bank ≠ q.j := (mem (by simp [LNames.list])).2.2.1
  have hxJ : L.xs ≠ q.j := (mem (by simp [LNames.list])).2.2.1
  have hNS : q.N ∉ regNames r := hq.avoid _ q.N_mem
  have hNW : q.N ≠ q.WS := hq.ne_of (by intro h; simp [RNames.list, h])
  have hNj : q.N ≠ q.j := hq.ne_of (by intro h; simp [RNames.list, h])
  -- distinctness by position: bank 0, xs 1, vs 2, nr 3, mr 4, Nr 5, Lr 6, k 7, i 8, ra 9, sa 10, ci 11
  have n_bank_Nr : L.bank ≠ L.Nr := hL.ne 0 5 (by omega) (by omega) (by omega)
  have n_bank_Lr : L.bank ≠ L.Lr := hL.ne 0 6 (by omega) (by omega) (by omega)
  have n_bank_k : L.bank ≠ L.k := hL.ne 0 7 (by omega) (by omega) (by omega)
  have n_bank_ci : L.bank ≠ L.ci := hL.ne 0 11 (by omega) (by omega) (by omega)
  have n_xs_Nr : L.xs ≠ L.Nr := hL.ne 1 5 (by omega) (by omega) (by omega)
  have n_xs_Lr : L.xs ≠ L.Lr := hL.ne 1 6 (by omega) (by omega) (by omega)
  have n_xs_k : L.xs ≠ L.k := hL.ne 1 7 (by omega) (by omega) (by omega)
  have n_xs_ci : L.xs ≠ L.ci := hL.ne 1 11 (by omega) (by omega) (by omega)
  have n_nr_Nr : L.nr ≠ L.Nr := hL.ne 3 5 (by omega) (by omega) (by omega)
  have n_nr_Lr : L.nr ≠ L.Lr := hL.ne 3 6 (by omega) (by omega) (by omega)
  have n_nr_k : L.nr ≠ L.k := hL.ne 3 7 (by omega) (by omega) (by omega)
  have n_nr_ci : L.nr ≠ L.ci := hL.ne 3 11 (by omega) (by omega) (by omega)
  have n_mr_Nr : L.mr ≠ L.Nr := hL.ne 4 5 (by omega) (by omega) (by omega)
  have n_Nr_Lr : L.Nr ≠ L.Lr := hL.ne 5 6 (by omega) (by omega) (by omega)
  have n_Nr_k : L.Nr ≠ L.k := hL.ne 5 7 (by omega) (by omega) (by omega)
  have n_Nr_i : L.Nr ≠ L.i := hL.ne 5 8 (by omega) (by omega) (by omega)
  have n_Nr_ra : L.Nr ≠ L.ra := hL.ne 5 9 (by omega) (by omega) (by omega)
  have n_Nr_sa : L.Nr ≠ L.sa := hL.ne 5 10 (by omega) (by omega) (by omega)
  have n_Nr_ci : L.Nr ≠ L.ci := hL.ne 5 11 (by omega) (by omega) (by omega)
  have n_Lr_k : L.Lr ≠ L.k := hL.ne 6 7 (by omega) (by omega) (by omega)
  have n_Lr_ci : L.Lr ≠ L.ci := hL.ne 6 11 (by omega) (by omega) (by omega)
  have n_k_ci : L.k ≠ L.ci := hL.ne 7 11 (by omega) (by omega) (by omega)
  have hNrJ : L.Nr ≠ q.j := (mem (by simp [LNames.list])).2.2.1
  have hNrN : L.Nr ≠ q.N := (mem (by simp [LNames.list])).2.2.2
  have hkc : L.k ≠ L.ci := n_k_ci
  have hbk : L.bank ≠ L.k := n_bank_k
  have hbc : L.bank ≠ L.ci := n_bank_ci
  have hLk : L.Lr ≠ L.k := n_Lr_k
  have hLc : L.Lr ≠ L.ci := n_Lr_ci
  -- inputs are kept by everything the loader runs
  have inN : ∀ y ∈ [L.bank, L.xs, L.vs, L.nr, L.mr],
      y ∉ regNames r ∧ y ≠ q.j ∧ y ≠ q.N ∧ y ∉ L.work := by
    intro y hy
    have hyl : y ∈ L.list := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl <;> simp [LNames.list]
    refine ⟨(mem hyl).1, (mem hyl).2.2.1, (mem hyl).2.2.2, ?_⟩
    have hnd := hL.nodup
    simp only [LNames.list, LNames.work, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, not_or] at hnd ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl <;> tauto
  have hworkS : ∀ y ∈ L.work, y ∉ regNames r ∧ y ≠ q.WS := fun y hy => by
    have : y ∈ L.list := by simp only [LNames.work] at hy; simp only [LNames.list]; aesop
    exact ⟨(mem this).1, (mem this).2.1⟩
  -- `Nr` and `Lr`
  have hNB : N < B := by omega
  have e1 : (plus (.var L.nr) (.var L.mr)).evalB B σ = some N :=
    evalB_plus (evalB_var_eqB hn (by omega)) (evalB_var_eqB hm (by omega)) (by omega)
  set σ1 := σ.setVar L.Nr N with hσ1
  have hNr1 : σ1.vars L.Nr = N := by simp only [hσ1, vars_setVar, if_true]
  have keep1 : ∀ y, y ≠ L.Nr → σ1.vars y = σ.vars y := fun y hy => by
    simp only [hσ1, vars_setVar, if_neg hy]
  have hmN : m * N ≤ Lv := by omega
  have e2 : (plus (plus (.lit 5) (.var L.Nr)) (.bin .mul (.var L.mr) (.var L.Nr))).evalB B σ1 =
      some Lv := by
    have hm1 : σ1.vars L.mr = m := by
      rw [keep1 _ (n_mr_Nr), hm]
    have h1 := evalB_plus (evalB_lit (σ := σ1) (n := 5) (by omega)) (evalB_var_eqB hNr1 hNB)
      (by omega)
    have h2 : (Expr.bin .mul (.var L.mr) (.var L.Nr)).evalB B σ1 = some (m * N) :=
      evalB_mul (evalB_var_eqB hm1 (by omega)) (evalB_var_eqB hNr1 hNB) (by omega)
    have h3 := evalB_plus h1 h2 (by omega)
    rw [show 5 + N + m * N = Lv by omega] at h3
    exact h3
  set σ2 := σ1.setVar L.Lr Lv with hσ2
  have keep2 : ∀ y, y ≠ L.Nr → y ≠ L.Lr → σ2.vars y = σ.vars y := fun y h1 h2 => by
    simp only [hσ2, vars_setVar, if_neg h2]; exact keep1 y h1
  have hS2 : Slots F r q.WS Sn B σ2 :=
    Slots.setVar F r (Slots.setVar F r hS hNrS hNrW N) hLrS hLrW Lv
  have val2 : ∀ s, val F r q.WS σ2 s = val F r q.WS σ s := fun s => by
    rw [hσ2, val_setVar F r hLrW, hσ1, val_setVar F r hNrW]
  -- zero fill
  obtain ⟨τ3, hr3, hS3, hz3, hf3, hx3, ha3, hi3, ho3⟩ :=
    fill_run q L hkS hkW hciS hciW hkc hbk hbc hLk hLc hS2 (bb := bb) (Lv := Lv)
      (by rw [keep2 _ (n_bank_Nr)
        (n_bank_Lr), hb])
      (by simp only [hσ2, vars_setVar, if_true]) (by omega)
  have keep3 : ∀ y, y ≠ L.Nr → y ≠ L.Lr → y ≠ L.k → y ≠ L.ci → τ3.vars y = σ.vars y :=
    fun y h1 h2 h3 h4 => by rw [hx3 y h3 h4, keep2 y h1 h2]
  -- `q.N := n`, copy `x`
  have hn3 : τ3.vars L.nr = n := by
    rw [keep3 _ (n_nr_Nr) (n_nr_Lr)
      (n_nr_k) (n_nr_ci), hn]
  set σ4 := τ3.setVar q.N n with hσ4
  have hS4 : Slots F r q.WS Sn B σ4 := Slots.setVar F r hS3 hNS hNW n
  have keep4 : ∀ y, y ≠ q.N → σ4.vars y = τ3.vars y := fun y hy => by
    simp only [hσ4, vars_setVar, if_neg hy]
  have hbank4 : σ4.vars L.bank = bb := by
    rw [keep4 _ (inN L.bank (by simp)).2.2.1, keep3 _ (n_bank_Nr)
      (n_bank_Lr) hbk hbc, hb]
  have hxs4 : σ4.vars L.xs = xb := by
    rw [keep4 _ (inN L.xs (by simp)).2.2.1, keep3 _ (n_xs_Nr)
      (n_xs_Lr) (n_xs_k)
      (n_xs_ci), hxb]
  obtain ⟨τ5, hr5, hS5, hv5, hf5, hx5, -, ha5, hi5, ho5⟩ :=
    copy_run M q hq [L.bank, L.xs]
      (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl
          · exact ⟨hbS, hbJ⟩
          · exact ⟨hxS, hxJ⟩)
      (plus (.var L.bank) (.lit 5)) (.var L.xs) (by simp [plus, VarsIn]) (by simp [VarsIn]) hS4
      (evalB_plus (evalB_var_eqB hbank4 (by omega)) (evalB_lit (by omega)) (by omega))
      (evalB_var_eqB hxs4 (by omega)) (by simp [hσ4]) (by omega) hxfit
      (by rcases hxdisj with h | h <;> [right; left] <;> omega)
  have keep5 : ∀ y, y ∉ regNames r → y ≠ q.j → y ≠ q.N → y ≠ L.Nr → y ≠ L.Lr → y ≠ L.k →
      y ≠ L.ci → τ5.vars y = σ.vars y := fun y a1 a2 a3 a4 a5 a6 a7 => by
    rw [hx5 y a1 a2, keep4 y a3, keep3 y a4 a5 a6 a7]
  have hN5 : τ5.vars q.N = n := by rw [hx5 _ hNS hNj]; simp only [hσ4, vars_setVar, if_true]
  have hNr5 : τ5.vars L.Nr = N := by
    rw [hx5 _ hNrS hNrJ, keep4 _ hNrN, hx3 _ (n_Nr_k)
      (n_Nr_ci)]
    simp only [hσ2, vars_setVar, if_neg n_Nr_Lr, hσ1, if_true]
  have inp5 : ∀ y ∈ [L.bank, L.xs, L.vs, L.nr, L.mr], τ5.vars y = σ.vars y := by
    intro y hy
    obtain ⟨a1, a2, a3, a4⟩ := inN y hy
    have hw : ∀ z ∈ L.work, y ≠ z := fun z hz e => a4 (e ▸ hz)
    exact keep5 y a1 a2 a3 (hw _ (by simp [LNames.work])) (hw _ (by simp [LNames.work]))
      (hw _ (by simp [LNames.work])) (hw _ (by simp [LNames.work]))
  -- slot facts after the copy
  have val5 : ∀ s < Sn, (s < bb + 5 ∨ bb + 5 + n ≤ s) →
      val F r q.WS τ5 s = val F r q.WS τ3 s := fun s hs h => by
    rw [hf5 s hs h, hσ4, val_setVar F r hNW]
  have outside : ∀ s < Sn, (s < bb ∨ bb + Lv ≤ s) → val F r q.WS τ5 s = val F r q.WS σ s := by
    intro s hs h
    rw [val5 s hs (by omega), hf3 s hs h, val2]
  have hx5' : ∀ t : Fin n, val F r q.WS τ5 (bb + 5 + t.val) = x t := by
    intro t
    have ht := t.isLt
    rw [hv5 t.val ht, hσ4, val_setVar F r hNW, hf3 _ (by omega) (by omega), val2]
    exact hx t
  -- the rows
  obtain ⟨τ6, hr6, hS6, hp6, hs6, hf6, hx6, ha6, hi6, ho6⟩ :=
    row_run M q hq L hL hS5 (bb := bb) (vb := vb) (n := n) (m := m)
      (by rw [inp5 _ (by simp), hb]) (by rw [inp5 _ (by simp), hvb])
      (by rw [inp5 _ (by simp), hn]) (by rw [inp5 _ (by simp), hm]) hNr5 hN5 hfit hvfit hvdisj
      (by
        intro s h1 h2
        rw [← hNdef] at h1 h2
        have h1' : 5 + N ≤ s := by unfold rowStart at h1; omega
        rw [val5 _ (by omega) (Or.inr (by omega))]
        exact hz3 s (by omega))
      v (by
        intro a t
        have := mul_add_leB (n := n) (a := a.val) (m := m) (by omega)
        rw [outside _ (by omega) (by rcases hvdisj with h | h <;> [left; right] <;> omega)]
        exact hv a t)
  rw [← hNdef] at hp6 hs6 hf6
  -- `q.N := n + m`
  have hNr6 : τ6.vars L.Nr = N := by
    rw [hx6 _ hNrS hNrJ (n_Nr_i)
      (n_Nr_ra) (n_Nr_sa)
      (n_Nr_ci), hNr5]
  have e7 : (Expr.var L.Nr).evalB B τ6 = some N := evalB_var_eqB hNr6 hNB
  set τ := τ6.setVar q.N N with hτ
  have val7 : ∀ s, val F r q.WS τ s = val F r q.WS τ6 s := fun s => by
    rw [hτ, val_setVar F r hNW]
  have hR0 : rowStart N 0 = 5 + N := by unfold rowStart; omega
  refine ⟨τ, ?_, Slots.setVar F r hS6 hNS hNW N, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ((Run.assign e1).seq ((Run.assign e2).seq (hr3.seq ((Run.assign
      (evalB_var_eqB hn3 (by omega))).seq (hr5.seq (hr6.seq (Run.assign e7))))))).mono
        (le_of_eq ?_)
    simp only [loadCost, plus, Expr.size, copyCost, copyStep]
    try ring
  · intro s hs
    rw [val7, hf6 _ (by omega) (Or.inl (by omega)), val5 _ (by omega) (Or.inl (by omega))]
    exact hz3 s (by omega)
  · intro t
    have ht := t.isLt
    rw [val7, hf6 _ (by omega) (Or.inl (by omega))]
    exact hx5' t
  · intro u hu
    rw [val7, hf6 _ (by omega) (Or.inl (by omega)), val5 _ (by omega) (Or.inr (by omega))]
    have hz := hz3 (5 + n + u) (by omega)
    rw [show bb + (5 + n + u) = bb + 5 + n + u by omega] at hz
    exact hz
  · intro a t; rw [val7]; exact hp6 a t
  · intro a u; rw [val7]; exact hs6 a u
  · intro s hs h
    rw [val7, hf6 s hs (by rcases h with h | h <;> [left; right] <;> omega)]
    exact outside s hs h
  · intro y a1 a2 a3 a4
    have hw : ∀ z ∈ L.work, y ≠ z := fun z hz e => a4 (e ▸ hz)
    rw [hτ, vars_setVar, if_neg a3, hx6 y a1 a2 (hw _ (by simp [LNames.work]))
      (hw _ (by simp [LNames.work])) (hw _ (by simp [LNames.work]))
      (hw _ (by simp [LNames.work]))]
    exact keep5 y a1 a2 a3 (hw _ (by simp [LNames.work])) (hw _ (by simp [LNames.work]))
      (hw _ (by simp [LNames.work])) (hw _ (by simp [LNames.work]))
  · simp only [hτ, vars_setVar, if_true]
  · intro a h1 h2
    rw [hτ, arrs_setVar, ha6 a h1 h2, ha5 a h1 h2, hσ4, arrs_setVar, ha3 a h1, hσ2, arrs_setVar,
      hσ1, arrs_setVar]
  · rw [hτ, inp_setVar, hi6, hi5, hσ4, inp_setVar, hi3, hσ2, inp_setVar, hσ1, inp_setVar]
  · rw [hτ, out_setVar, ho6, ho5, hσ4, out_setVar, ho3, hσ2, out_setVar, hσ1, out_setVar]

/-! ## The form consumed by `IMPIntertwinerTrialBank.bank_trial_run` -/

section Consumer

open Problem18ArrayElimination20260929 Problem18EliminationCoordinates20260929

variable [DecidableEq K]

omit [Fintype K] [DecidableEq K] in
/-- A slot valuation holding the rows `v_a ‖ e_a` at `rowStart (n+m) a` is the augmented
row list of the elimination. -/
theorem bank_rows {n m : ℕ} (g : ℕ → K) (v : Fin m → Fin n → K)
    (hp : ∀ (a : Fin m) (t : Fin n), g (rowStart (n + m) a.val + t.val) = v a t)
    (hs : ∀ (a u : Fin m), g (rowStart (n + m) a.val + n + u.val) = if u = a then 1 else 0) :
    restRows g (n + m) m 0 = (rows v).map Problem18ArrayElimination20260929.read := by
  have key : ∀ (k : ℕ) (J : Fin m), J.val = k →
      rowVec g (rowStart (n + m) (0 + k)) (n + m) = Problem18ArrayElimination20260929.read (augmented v J) := by
    intro k J hJ
    subst hJ
    funext i
    induction i using Fin.addCases with
    | left a =>
      simp [rowVec, Problem18ArrayElimination20260929.read, augmented, hp]
      show v J a = Fin.addCases (v J) (Pi.single J 1) (Fin.castAdd m a)
      rw [Fin.addCases_left (motive := fun _ => K)]
    | right u =>
      simp [rowVec, Problem18ArrayElimination20260929.read, augmented, ← Nat.add_assoc, hs]
      show (if u = J then (1 : K) else 0) =
        Fin.addCases (motive := fun _ => K) (v J) (Pi.single J 1) (Fin.natAdd n u)
      rw [Fin.addCases_right (motive := fun _ => K), Pi.single_apply]
  unfold restRows rows
  rw [List.map_map]
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
  exact key k _ (by simp)

omit [Fintype K] [DecidableEq K] in
/-- A slot valuation holding `x ‖ 0` at `5` is the augmented query. -/
theorem bank_query {n m : ℕ} (g : ℕ → K) (x : Fin n → K)
    (hx : ∀ t : Fin n, g (5 + t.val) = x t) (hz : ∀ u < m, g (5 + n + u) = 0) :
    rowVec g 5 (n + m) = Problem18ArrayElimination20260929.read (query (m := m) x) := by
  funext i
  induction i using Fin.addCases with
  | left a =>
    simp [rowVec, Problem18ArrayElimination20260929.read, query, hx]
    show x a = Fin.addCases x 0 (Fin.castAdd m a)
    rw [Fin.addCases_left (motive := fun _ => K)]
  | right u =>
    have := hz u.val u.isLt
    simp [rowVec, Problem18ArrayElimination20260929.read, query, ← Nat.add_assoc, this]
    show (0 : K) = Fin.addCases x (0 : Fin m → K) (Fin.natAdd n u)
    rw [Fin.addCases_right (motive := fun _ => K)]; rfl

/-- **The loader supplies `bank_trial_run`.**  After `loadCom`, the bank at `bb` satisfies
exactly the premises `hz`, `hrows`, `hx` of `IMPIntertwinerTrialBank.bank_trial_run`, and
`q.N = n + m`. -/
theorem load_bank_trial (M : FieldMacros F r) (q : RNames) (hq : q.Valid r) (L : LNames)
    (hL : L.Valid r q) {B Sn : ℕ} {σ : Env} (hS : Slots F r q.WS Sn B σ) {bb xb vb n m : ℕ}
    (hb : σ.vars L.bank = bb) (hxb : σ.vars L.xs = xb) (hvb : σ.vars L.vs = vb)
    (hn : σ.vars L.nr = n) (hm : σ.vars L.mr = m)
    (hfit : bb + rowStart (n + m) m ≤ Sn) (hxfit : xb + n ≤ Sn) (hvfit : vb + m * n ≤ Sn)
    (hxdisj : xb + n ≤ bb ∨ bb + rowStart (n + m) m ≤ xb)
    (hvdisj : vb + m * n ≤ bb ∨ bb + rowStart (n + m) m ≤ vb)
    (x : Fin n → K) (v : Fin m → Fin n → K)
    (hx : ∀ t : Fin n, val F r q.WS σ (xb + t.val) = x t)
    (hv : ∀ (a : Fin m) (t : Fin n), val F r q.WS σ (vb + a.val * n + t.val) = v a t) :
    ∃ τ, Run B (loadCom M q L) σ τ (loadCost M.costPoint F.e n m) ∧ Slots F r q.WS Sn B τ ∧
      val F r q.WS τ bb = 0 ∧
      restRows (fun s => val F r q.WS τ (bb + s)) (n + m) m 0 = (rows v).map Problem18ArrayElimination20260929.read ∧
      rowVec (fun s => val F r q.WS τ (bb + s)) 5 (n + m) = Problem18ArrayElimination20260929.read (query (m := m) x) ∧
      τ.vars q.N = n + m ∧ τ.vars L.bank = bb ∧
      (∀ s < Sn, (s < bb ∨ bb + rowStart (n + m) m ≤ s) →
        val F r q.WS τ s = val F r q.WS σ s) ∧
      (∀ y, y ∉ regNames r → y ≠ q.j → y ≠ q.N → y ∉ L.work → τ.vars y = σ.vars y) ∧
      (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧
      τ.out = σ.out := by
  obtain ⟨τ, hr, hSτ, ha, hbq, hc, hd, he, hf, hvars, hN, harr, hi, ho⟩ :=
    load_run M q hq L hL hS hb hxb hvb hn hm hfit hxfit hvfit hxdisj hvdisj x v hx hv
  have hbank : L.bank ∈ L.list := by simp [LNames.list]
  have hbw : L.bank ∉ L.work := by
    have hnd := hL.nodup
    simp only [LNames.list, LNames.work, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, not_or] at hnd ⊢
    tauto
  refine ⟨τ, hr, hSτ, ?_, ?_, ?_, hN, ?_, hf, hvars, harr, hi, ho⟩
  · have := ha 0 (by omega); rwa [Nat.add_zero] at this
  · apply bank_rows
    · intro a t; show val F r q.WS τ (bb + (rowStart (n + m) a.val + t.val)) = v a t
      rw [← Nat.add_assoc]; exact hd a t
    · intro a u; show val F r q.WS τ (bb + (rowStart (n + m) a.val + n + u.val)) = _
      rw [← Nat.add_assoc, ← Nat.add_assoc]; exact he a u
  · apply bank_query
    · intro t; show val F r q.WS τ (bb + (5 + t.val)) = x t
      rw [← Nat.add_assoc]; exact hbq t
    · intro u hu; show val F r q.WS τ (bb + (5 + n + u)) = 0
      rw [← Nat.add_assoc, ← Nat.add_assoc]; exact hc u hu
  · rw [hvars _ (hL.reg _ hbank) (hL.j _ hbank) (hL.N _ hbank) hbw, hb]

end Consumer

end Mathproof.Problem18ClaudeIMPBankLoad20261001
end

-- Module 910/1686: Mathproof.Meta.Problem18CountedMatrixProducts20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18CountedMatrixProducts20261001
open Matrix
open Mathproof.Problem18BinaryPower20260930
variable {K : Type*} [Semiring K]

/-- Each recursive step executes one multiplication and one addition. -/
def dot : {n : ℕ} → (Fin n→K) → (Fin n→K) → K×ℕ
  | 0,_,_ => (0,0)
  | n+1,x,y =>
    let r := dot (fun i:Fin n => x i.succ) (fun i:Fin n => y i.succ)
    (x 0*y 0+r.1,r.2+2)

theorem dot_correct {n : ℕ} (x y : Fin n→K) : (dot x y).1=∑i,x i*y i := by
  induction n with
  | zero => simp [dot]
  | succ n ih => simp only [dot,ih,Fin.sum_univ_succ]

theorem dot_cost {n : ℕ} (x y : Fin n→K) : (dot x y).2=2*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [dot,ih]; omega

/-- All output entries are materialized once with their dot-product traces. -/
def mulEntries {m k n : ℕ} (A : Matrix (Fin m) (Fin k) K)
    (B : Matrix (Fin k) (Fin n) K) : Array (K×ℕ) :=
  Array.ofFn fun ij:Fin (m*n) => dot (A (finProdFinEquiv.symm ij).1) (fun t => B t (finProdFinEquiv.symm ij).2)

def mul {m k n : ℕ} (A : Matrix (Fin m) (Fin k) K)
    (B : Matrix (Fin k) (Fin n) K) : Matrix (Fin m) (Fin n) K × ℕ :=
  let entries := mulEntries A B
  ((fun i j => (entries[(finProdFinEquiv (i,j)).val]'(by simpa [entries,mulEntries] using (finProdFinEquiv (i,j)).isLt)).1),
   ∑ij:Fin (m*n), (entries[ij.val]'(by simpa [entries,mulEntries] using ij.isLt)).2)

def mulValue {m k n : ℕ} (A : Matrix (Fin m) (Fin k) K)
    (B : Matrix (Fin k) (Fin n) K) := (mul A B).1

def mulCost {m k n : ℕ} (A : Matrix (Fin m) (Fin k) K)
    (B : Matrix (Fin k) (Fin n) K) := (mul A B).2

theorem mulValue_correct {m k n : ℕ} (A : Matrix (Fin m) (Fin k) K)
    (B : Matrix (Fin k) (Fin n) K) : mulValue A B=A*B := by
  ext i j
  simp only [mulValue,mul,mulEntries,Array.getElem_ofFn,Fin.eta,Equiv.symm_apply_apply,dot_correct,Matrix.mul_apply]

theorem mulCost_eq {m k n : ℕ} (A : Matrix (Fin m) (Fin k) K)
    (B : Matrix (Fin k) (Fin n) K) : mulCost A B=2*m*k*n := by
  simp [mulCost,mul,mulEntries,dot_cost]
  ring

/-- Binary Frobenius powers are materialized before matrix multiplication. -/
def powerEntries {m n : ℕ} (q : ℕ) (A : Matrix (Fin m) (Fin n) K) : Array (K×ℕ) :=
  Array.ofFn fun ij:Fin (m*n) => binaryPower (A (finProdFinEquiv.symm ij).1 (finProdFinEquiv.symm ij).2) q

def power {m n : ℕ} (q : ℕ) (A : Matrix (Fin m) (Fin n) K) :
    Matrix (Fin m) (Fin n) K × ℕ :=
  let entries := powerEntries q A
  ((fun i j => (entries[(finProdFinEquiv (i,j)).val]'(by simpa [entries,powerEntries] using (finProdFinEquiv (i,j)).isLt)).1),
   ∑ij:Fin (m*n), (entries[ij.val]'(by simpa [entries,powerEntries] using ij.isLt)).2)

def powerValue {m n : ℕ} (q : ℕ) (A : Matrix (Fin m) (Fin n) K) := (power q A).1

def powerCost {m n : ℕ} (q : ℕ) (A : Matrix (Fin m) (Fin n) K) := (power q A).2

theorem powerValue_correct {m n : ℕ} (q : ℕ) (A : Matrix (Fin m) (Fin n) K) :
    powerValue q A=A.map (·^q) := by
  ext i j
  simp only [powerValue,power,powerEntries,Array.getElem_ofFn,Fin.eta,Equiv.symm_apply_apply,binaryPower_correct,Matrix.map_apply]

theorem powerCost_le {m n : ℕ} (q : ℕ) (A : Matrix (Fin m) (Fin n) K) :
    powerCost q A≤2*m*n*q.size := by
  dsimp only [powerCost,power]
  calc
    _ ≤ ∑_ij:Fin (m*n),2*q.size := by
      apply Finset.sum_le_sum
      intro i hi
      simpa only [powerEntries,Array.getElem_ofFn] using binaryPower_cost (A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) q
    _ = _ := by simp; ring

def gram {c b : ℕ} (unitary : Bool) (q : ℕ) (A : Matrix (Fin c) (Fin b) K) :
    Matrix (Fin b) (Fin b) K×ℕ :=
  if unitary then
    let S := power q A
    let R := mul S.1.transpose A
    (R.1,S.2+R.2)
  else mul A.transpose A

theorem gram_correct {c b : ℕ} (u : Bool) (q : ℕ) (A : Matrix (Fin c) (Fin b) K) :
    (gram u q A).1=(if u then (A.map (·^q)).transpose*A else A.transpose*A) := by
  cases u <;> simp only [gram, Bool.false_eq_true, Bool.true_eq, ↓reduceIte]
  · exact mulValue_correct _ _
  · change mulValue (powerValue q A).transpose A = _
    rw [mulValue_correct,powerValue_correct]

theorem gram_cost {c b : ℕ} (u : Bool) (q : ℕ) (A : Matrix (Fin c) (Fin b) K) :
    (gram u q A).2≤2*c*b*b+2*c*b*q.size := by
  cases u <;> simp only [gram,Bool.false_eq_true,↓reduceIte,Bool.true_eq]
  · change mulCost A.transpose A ≤ _
    rw [mulCost_eq]
    have he : 2*b*c*b=2*c*b*b := by ring
    rw [he]
    omega
  · change powerCost q A + mulCost (powerValue q A).transpose A ≤ _
    rw [mulCost_eq]
    have h := powerCost_le q A
    have he : 2*b*c*b=2*c*b*b := by ring
    rw [he]
    omega

end Mathproof.Problem18CountedMatrixProducts20261001
end

-- Module 917/1686: Mathproof.Meta.Problem18VectorAnnihilator20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18VectorAnnihilator20261001
open Polynomial
open scoped BigOperators
open Problem18ArrayElimination20260929 Problem18EliminationCoordinates20260929
variable {K : Type*} [Field K] [DecidableEq K] {n : ℕ}

/-- The executable orbit family; matrix wrappers refine these finite powers. -/
def orbit (S : Module.End K (Fin n→K)) (z : Fin n→K) (i : ℕ) : Fin n→K := (S^i) z

def dependence (S : Module.End K (Fin n→K)) (z : Fin n→K) (d : ℕ) : Bool :=
  (spanCheck ((List.finRange d).map (fun j=>Vector.ofFn (orbit S z j.val)))
    (Vector.ofFn (orbit S z d))).1

theorem dependence_iff (S : Module.End K (Fin n→K)) (z : Fin n→K) (d : ℕ) :
    dependence S z d=true ↔ orbit S z d∈Submodule.span K (Set.range (fun j:Fin d=>orbit S z j.val)) := by
  rw [dependence,spanCheck_iff]
  simp only [read_ofFn,Problem18Elimination20260929.rowSpan,List.map_map,Function.comp_def]
  have he : {v | v ∈ List.map (fun x : Fin d => orbit S z x.val) (List.finRange d)} =
      Set.range (fun j : Fin d => orbit S z j.val) := by ext y; simp
  rw [he]

theorem independent_before (S : Module.End K (Fin n→K)) (z : Fin n→K) (d : ℕ)
    (h : ∀j<d,dependence S z j≠true) : LinearIndependent K (fun j:Fin d=>orbit S z j.val) := by
  induction d with
  | zero=>exact linearIndependent_empty_type
  | succ d ih=>
    rw [linearIndependent_finSucc']
    refine ⟨?_,?_⟩
    · exact ih (fun j hj=>h j (by omega))
    · exact fun hz=>h d (by omega) ((dependence_iff S z d).mpr hz)

theorem exists_dependence (S : Module.End K (Fin n→K)) (z : Fin n→K) :
    ∃d:Fin (n+1),dependence S z d.val=true := by
  by_contra h
  have hi:=independent_before S z (n+1) (by
    intro j hj he; exact h ⟨⟨j,hj⟩,he⟩)
  have hd:=hi.fintype_card_le_finrank
  simp only [Module.finrank_pi,Fintype.card_fin] at hd
  omega

/-- At most n+1 Gaussian queries, with an explicit default for total execution. -/
def firstDegree (S : Module.End K (Fin n→K)) (z : Fin n→K) : Fin (n+1) :=
  (((List.ofFn (fun j:Fin (n+1)=>j)).find? (fun j=>dependence S z j.val))).getD (Fin.last n)

theorem firstDegree_spec (S : Module.End K (Fin n→K)) (z : Fin n→K) :
    dependence S z (firstDegree S z).val=true ∧
      ∀j<(firstDegree S z).val,dependence S z j≠true := by
  obtain ⟨d,hd⟩:=exists_dependence S z
  cases hh : (List.ofFn (fun j:Fin (n+1)=>j)).find? (fun j=>dependence S z j.val) with
  | none=>
    have hno:=List.find?_eq_none.mp hh d (List.mem_ofFn.mpr ⟨d,rfl⟩)
    simp [hd] at hno
  | some k=>
    have hk:=List.find?_ofFn_eq_some_of_injective Function.injective_id |>.mp hh
    simp only [firstDegree,hh,Option.getD_some]
    refine ⟨hk.1,?_⟩
    intro j hj
    exact hk.2 ⟨j,by omega⟩ hj

def coefficients (S : Module.End K (Fin n→K)) (z : Fin n→K) (d : ℕ) : Fin d→K :=
  read (coordinates (fun j:Fin d=>orbit S z j.val) (orbit S z d))

noncomputable def relation (S : Module.End K (Fin n→K)) (z : Fin n→K) (d : ℕ) : K[X] :=
  X^d - ∑j:Fin d,C (coefficients S z d j)*X^j.val

noncomputable def vectorAnnihilator (S : Module.End K (Fin n→K)) (z : Fin n→K) : K[X] :=
  relation S z (firstDegree S z).val

/-- Specification of a vector annihilator, without a chosen witness in the algorithm. -/
def IsVectorAnnihilator (S : Module.End K (Fin n→K)) (z : Fin n→K) (f : K[X]) : Prop :=
  f.Monic ∧ ∀p:K[X],(aeval S p) z=0 ↔ f∣p

theorem relation_monic (S : Module.End K (Fin n→K)) (z : Fin n→K) (d : ℕ) :
    (relation S z d).Monic := monic_X_pow_sub (degree_sum_fin_lt _)

theorem relation_degree (S : Module.End K (Fin n→K)) (z : Fin n→K) (d : ℕ) :
    (relation S z d).degree=d := by
  unfold relation
  rw [degree_sub_eq_left_of_degree_lt (by simpa using degree_sum_fin_lt (coefficients S z d))]
  simp

theorem relation_annihilates (S : Module.End K (Fin n→K)) (z : Fin n→K) (d : ℕ)
    (hd:dependence S z d=true) : (aeval S (relation S z d)) z=0 := by
  have hc:=coordinates_solution (fun j:Fin d=>orbit S z j.val) (orbit S z d)
    ((dependence_iff S z d).mp hd)
  simp only [relation,map_sub,map_sum,map_mul,map_pow,aeval_X,aeval_C,
    LinearMap.sub_apply,LinearMap.sum_apply,Module.End.mul_apply,Module.algebraMap_end_apply]
  change orbit S z d - ∑j:Fin d,coefficients S z d j • orbit S z j.val=0
  exact sub_eq_zero.mpr hc.symm

theorem small_annihilator_zero (S : Module.End K (Fin n→K)) (z : Fin n→K) (d : ℕ)
    (hi:LinearIndependent K (fun j:Fin d=>orbit S z j.val))
    (p:K[X]) (hd:p.degree<d) (hp:(aeval S p) z=0) : p=0 := by
  by_cases hz:p=0
  · exact hz
  have hnat:p.natDegree<d:=by exact_mod_cast (show (p.natDegree : WithBot ℕ) < d by simpa only [degree_eq_natDegree hz] using hd)
  have he : ∑j:Fin d,p.coeff j.val • orbit S z j.val=0 := by
    rw [aeval_eq_sum_range' hnat S] at hp
    simpa only [LinearMap.sum_apply,LinearMap.smul_apply,← Fin.sum_univ_eq_sum_range,orbit] using hp
  have hc:∀j:Fin d,p.coeff j.val=0:=(Fintype.linearIndependent_iff.mp hi) _ he
  ext j
  by_cases hj:j<d
  · simpa using hc ⟨j,hj⟩
  · simp only [coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem relation_isVectorAnnihilator (S : Module.End K (Fin n→K)) (z : Fin n→K) (d : ℕ)
    (hd:dependence S z d=true) (hi:LinearIndependent K (fun j:Fin d=>orbit S z j.val)) :
    IsVectorAnnihilator S z (relation S z d) := by
  let f:=relation S z d
  have hm:f.Monic:=relation_monic S z d
  have hf:(aeval S f) z=0:=relation_annihilates S z d hd
  refine ⟨hm,fun p=>⟨?_,?_⟩⟩
  · intro hp
    apply (modByMonic_eq_zero_iff_dvd hm).mp
    apply small_annihilator_zero S z d hi
    · simpa only [f,relation_degree] using degree_modByMonic_lt p hm
    · rw [modByMonic_eq_sub_mul_div,mul_comm f,map_sub,map_mul,LinearMap.sub_apply,
        Module.End.mul_apply,hf,map_zero,hp,sub_self]
  · rintro ⟨q,rfl⟩
    rw [mul_comm f,map_mul,Module.End.mul_apply,hf,map_zero]

theorem vectorAnnihilator_correct (S : Module.End K (Fin n→K)) (z : Fin n→K) :
    IsVectorAnnihilator S z (vectorAnnihilator S z) :=
  relation_isVectorAnnihilator S z _ (firstDegree_spec S z).1
    (independent_before S z _ (firstDegree_spec S z).2)

theorem vectorAnnihilator_degree_le (S : Module.End K (Fin n→K)) (z : Fin n→K) :
    (vectorAnnihilator S z).natDegree≤n := by
  have hd:=relation_degree S z (firstDegree S z).val
  rw [degree_eq_natDegree (relation_monic S z _).ne_zero] at hd
  have he:(vectorAnnihilator S z).natDegree=(firstDegree S z).val:=by exact_mod_cast hd
  rw [he]
  exact Nat.le_of_lt_succ (firstDegree S z).isLt

end Mathproof.Problem18VectorAnnihilator20261001
end

-- Module 918/1686: Mathproof.Meta.Problem18DeterministicCyclicSweep20261001
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace Mathproof.Problem18DeterministicCyclicSweep20261001
open Polynomial
open Problem18VectorAnnihilator20261001
open Problem18CyclicPrimaryVectors20260930 Problem18KrylovBoundary20260930
open Problem18PfaffianSimplePrimary20260930
variable {K : Type*} [Field K] [DecidableEq K] {n : ℕ}

/-- Jev round84: selected before its first Lean execution. -/
theorem product_reassociate (d h u k : K[X]) : (h*u)*(d*k)=(d*h)*(u*k) := by
  ac_rfl

/-- Computable Euclid followed by leading-coefficient normalization. -/
noncomputable def monicGcd (f g : K[X]) : K[X] := normalize (EuclideanDomain.gcd f g)

theorem monicGcd_eq (f g : K[X]) : monicGcd f g=GCDMonoid.gcd f g := by
  symm
  exact gcd_eq_normalize
    (EuclideanDomain.dvd_gcd (gcd_dvd_left _ _) (gcd_dvd_right _ _))
    (dvd_gcd (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _))

noncomputable def newFactor (f g : K[X]) : K[X] := g/monicGcd f g

theorem newFactor_monic {f g : K[X]} (hg:g.Monic) : (newFactor f g).Monic := by
  have hd : (monicGcd f g).Monic := by
    rw [monicGcd_eq]
    simpa only [normalize_gcd] using monic_normalize (gcd_ne_zero_of_right hg.ne_zero)
  apply hd.of_mul_monic_left
  unfold newFactor
  rw [EuclideanDomain.mul_div_cancel' hd.ne_zero (by rw [monicGcd_eq]; exact gcd_dvd_right _ _)]
  exact hg

theorem newFactor_dvd_iff {f g p : K[X]} (hg:g≠0) : newFactor f g∣p ↔ g∣p*f := by
  rw [newFactor,monicGcd_eq]
  let d:=GCDMonoid.gcd f g
  have hd:d≠0:=gcd_ne_zero_of_right hg
  have hdf:d*(f/d)=f:=EuclideanDomain.mul_div_cancel' hd (gcd_dvd_left _ _)
  have hdg:d*(g/d)=g:=EuclideanDomain.mul_div_cancel' hd (gcd_dvd_right _ _)
  have hc:IsCoprime (g/d) (f/d):=(isCoprime_div_gcd_div_gcd hg).symm
  change g/d∣p ↔ g∣p*f
  constructor
  · intro hp
    rw [←hdg,←hdf]
    obtain ⟨u,hu⟩:=hp
    refine ⟨u*(f/d),?_⟩
    rw [hu]
    exact product_reassociate d (g/d) u (f/d)
  · intro hp
    apply hc.dvd_of_dvd_mul_right
    apply (mul_dvd_mul_iff_left hd).mp
    rw [hdg]
    have he : d*(p*(f/d))=p*f := by
      calc
        _=p*(d*(f/d)):=by ring
        _=p*f:=by rw [hdf]
    simpa only [he] using hp

theorem newFactor_coprime {f g χ : K[X]} (hs:Squarefree χ) (hf:f∣χ) (hg:g∣χ)
    (hg0:g≠0) : IsCoprime f (newFactor f g) := by
  rw [newFactor,monicGcd_eq]
  let d:=GCDMonoid.gcd f g
  have hd:d≠0:=gcd_ne_zero_of_right hg0
  have hdf:d*(f/d)=f:=EuclideanDomain.mul_div_cancel' hd (gcd_dvd_left _ _)
  have hdg:d*(g/d)=g:=EuclideanDomain.mul_div_cancel' hd (gcd_dvd_right _ _)
  have hsq:Squarefree (d*(g/d)):=by
    rw [hdg]
    exact hs.squarefree_of_dvd hg
  have hdh:IsCoprime d (g/d):=isRelPrime_iff_isCoprime.mp (squarefree_mul_iff.mp hsq).1
  have hch:IsCoprime (f/d) (g/d):=isCoprime_div_gcd_div_gcd hg0
  have hc : IsCoprime (d*(f/d)) (g/d):=hdh.mul_left hch
  rwa [hdf] at hc

theorem annihilator_action (S : Module.End K (Fin n→K)) (z : Fin n→K) {g:K[X]}
    (hg:IsVectorAnnihilator S z g) (f:K[X]) :
    IsVectorAnnihilator S ((aeval S f) z) (newFactor f g) := by
  refine ⟨newFactor_monic hg.1,?_⟩
  intro p
  rw [←Module.End.mul_apply,←map_mul,hg.2,newFactor_dvd_iff hg.1.ne_zero]

theorem eval_comm_apply (S : Module.End K (Fin n→K)) (p q:K[X]) (z:Fin n→K) :
    (aeval S p) ((aeval S q) z)=(aeval S q) ((aeval S p) z) := by
  rw [←Module.End.mul_apply,←map_mul,mul_comm,map_mul,Module.End.mul_apply]

theorem annihilator_coprime_add (S : Module.End K (Fin n→K)) (v w:Fin n→K)
    {f h:K[X]} (hf:IsVectorAnnihilator S v f) (hh:IsVectorAnnihilator S w h)
    (hc:IsCoprime f h) : IsVectorAnnihilator S (v+w) (f*h) := by
  have hfv:(aeval S f) v=0:=(hf.2 f).mpr (dvd_refl _)
  have hhw:(aeval S h) w=0:=(hh.2 h).mpr (dvd_refl _)
  obtain ⟨a,b,hab⟩:=hc
  have hv:(aeval S (b*h)) (v+w)=v := by
    have he:=congrArg (fun p:K[X]=>(aeval S p) v) hab
    simp only [map_add,map_mul,map_one,LinearMap.add_apply,Module.End.mul_apply,
      Module.End.one_apply,hfv,map_zero,zero_add] at he
    simp only [map_add,map_mul,LinearMap.add_apply,Module.End.mul_apply,hhw,map_zero,add_zero]
    exact he
  have hw:(aeval S (a*f)) (v+w)=w := by
    have he:=congrArg (fun p:K[X]=>(aeval S p) w) hab
    simp only [map_add,map_mul,map_one,LinearMap.add_apply,Module.End.mul_apply,
      Module.End.one_apply,hhw,map_zero,add_zero] at he
    simp only [map_add,map_mul,LinearMap.add_apply,Module.End.mul_apply,hfv,map_zero,zero_add]
    exact he
  refine ⟨hf.1.mul hh.1,fun p=>⟨?_,?_⟩⟩
  · intro hp
    apply (show IsCoprime f h from ⟨a,b,hab⟩).mul_dvd
    · apply (hf.2 p).mp
      rw [←hv,eval_comm_apply,hp,map_zero]
    · apply (hh.2 p).mp
      rw [←hw,eval_comm_apply,hp,map_zero]
  · intro hp
    have hpv:=(hf.2 p).mpr ((dvd_mul_right f h).trans hp)
    have hpw:=(hh.2 p).mpr ((dvd_mul_left h f).trans hp)
    simp only [map_add,hpv,hpw,add_zero]

/-- One literal update. Both the action and quotient use the old polynomial. -/
noncomputable def update (S : Module.End K (Fin n→K)) (z:Fin n→K)
    (state:(Fin n→K)×K[X]) : (Fin n→K)×K[X] :=
  let g:=vectorAnnihilator S z
  (state.1+(aeval S state.2) z,state.2*newFactor state.2 g)

theorem update_correct (S : Module.End K (Fin n→K)) (hs:Squarefree S.charpoly)
    (z v:Fin n→K) (f:K[X]) (hf:IsVectorAnnihilator S v f) :
    IsVectorAnnihilator S (update S z (v,f)).1 (update S z (v,f)).2 ∧
      f∣(update S z (v,f)).2 ∧ vectorAnnihilator S z∣(update S z (v,f)).2 := by
  have hg:=vectorAnnihilator_correct S z
  have hfc:f∣S.charpoly:=(hf.2 _).mp (by rw [S.aeval_self_charpoly]; rfl)
  have hgc:vectorAnnihilator S z∣S.charpoly:=(hg.2 _).mp (by rw [S.aeval_self_charpoly]; rfl)
  have hc:=newFactor_coprime hs hfc hgc hg.1.ne_zero
  refine ⟨annihilator_coprime_add S v _ hf (annihilator_action S z hg f) hc,dvd_mul_right _ _,?_⟩
  change vectorAnnihilator S z∣f*newFactor f (vectorAnnihilator S z)
  rw [mul_comm]
  exact (newFactor_dvd_iff hg.1.ne_zero).mp (dvd_refl _)

/-- Exactly one update for each standard basis vector, with a bounded fallback past n. -/
noncomputable def sweep (S : Module.End K (Fin n→K)) : ℕ→((Fin n→K)×K[X])
  | 0=>(0,1)
  | i+1=>if hi:i < n then update S (Pi.single ⟨i,hi⟩ 1) (sweep S i) else sweep S i

noncomputable def cyclicVector (S : Module.End K (Fin n→K)) : Fin n→K := (sweep S n).1

theorem sweep_invariant (S : Module.End K (Fin n→K)) (hs:Squarefree S.charpoly) (i:ℕ) :
    IsVectorAnnihilator S (sweep S i).1 (sweep S i).2 ∧
      ∀j:Fin n,j.val < i → vectorAnnihilator S (Pi.single j 1)∣(sweep S i).2 := by
  induction i with
  | zero=>
    refine ⟨⟨monic_one,?_⟩,?_⟩
    · intro p
      change (aeval S p) 0=0 ↔ (1:K[X])∣p
      simp only [map_zero,one_dvd,iff_true]
    · intro j hj; omega
  | succ i ih=>
    by_cases hi:i < n
    · rw [sweep,dif_pos hi]
      have hu:=update_correct S hs (Pi.single ⟨i,hi⟩ 1) (sweep S i).1 (sweep S i).2 ih.1
      refine ⟨hu.1,?_⟩
      intro j hj
      by_cases hji:j.val < i
      · exact (ih.2 j hji).trans hu.2.1
      · have he:j=⟨i,hi⟩:=Fin.ext (by change j.val=i; omega)
        simpa only [he] using hu.2.2
    · rw [sweep,dif_neg hi]
      exact ⟨ih.1,fun j _=>ih.2 j (by omega)⟩

theorem final_annihilates_operator (S : Module.End K (Fin n→K)) (hs:Squarefree S.charpoly) :
    aeval S (sweep S n).2=0 := by
  apply (Pi.basisFun K (Fin n)).ext
  intro j
  have hj:=(vectorAnnihilator_correct S (Pi.single j 1)).2 (sweep S n).2
  have he:=hj.mpr ((sweep_invariant S hs n).2 j j.isLt)
  simpa only [Pi.basisFun_apply,LinearMap.zero_apply] using he

/-- The coarse size envelope holds on all genuine-field matrices, even when the
characteristic polynomial is not squarefree. -/
theorem newFactor_dvd_right {f g:K[X]} (hg:g≠0) : newFactor f g∣g := by
  have hd:monicGcd f g≠0:=by rw [monicGcd_eq]; exact gcd_ne_zero_of_right hg
  refine ⟨monicGcd f g,?_⟩
  rw [mul_comm]
  exact (EuclideanDomain.mul_div_cancel' hd (by rw [monicGcd_eq]; exact gcd_dvd_right _ _)).symm

theorem update_degree_le (S : Module.End K (Fin n→K)) (z:Fin n→K)
    (s:(Fin n→K)×K[X]) : (update S z s).2.natDegree ≤ s.2.natDegree+n := by
  have hg:=vectorAnnihilator_correct S z
  have hd: (newFactor s.2 (vectorAnnihilator S z)).natDegree ≤ n :=
    (natDegree_le_of_dvd (newFactor_dvd_right hg.1.ne_zero) hg.1.ne_zero).trans
      (vectorAnnihilator_degree_le S z)
  exact natDegree_mul_le.trans (Nat.add_le_add_left hd _)

theorem sweep_degree_le (S : Module.End K (Fin n→K)) (i:ℕ) :
    (sweep S i).2.natDegree ≤ i*n := by
  induction i with
  | zero=>simp [sweep]
  | succ i ih=>
    rw [sweep]
    split_ifs with hi
    · exact (update_degree_le S _ _).trans (by nlinarith)
    · exact ih.trans (by nlinarith)

section FiniteField
variable [Fintype K]

theorem exists_cyclic_of_squarefree (S : Module.End K (Fin n→K)) (hs:Squarefree S.charpoly) :
    ∃z,PolynomiallyCyclic S z := by
  classical
  have h:=Problem18UniversalCyclicDensity20260930.squarefree_cyclic_fraction_polynomial S hs
  have hp:0<(Nat.card {z:Fin n→K // PolynomiallyCyclic S z}:ℝ)/(Nat.card (Fin n→K):ℝ):=
    lt_of_lt_of_le (by positivity) h
  have hn:0<Nat.card {z:Fin n→K // PolynomiallyCyclic S z}:=by
    by_contra hn
    have hz:Nat.card {z:Fin n→K // PolynomiallyCyclic S z}=0:=by omega
    simp only [hz,Nat.cast_zero,zero_div,lt_self_iff_false] at hp
  obtain ⟨z,hz⟩ := Classical.choice (Nat.card_pos_iff.mp hn).1
  exact ⟨z,hz⟩

theorem final_polynomial_eq_charpoly (S : Module.End K (Fin n→K)) (hs:Squarefree S.charpoly) :
    (sweep S n).2=S.charpoly := by
  have hf:=(sweep_invariant S hs n).1
  have hfc:(sweep S n).2∣S.charpoly:=(hf.2 _).mp (by rw [S.aeval_self_charpoly]; rfl)
  obtain ⟨z,hz⟩:=exists_cyclic_of_squarefree S hs
  have hcf:S.charpoly∣(sweep S n).2:=by
    let p:K[X]:=(sweep S n).2
    have hd:p %ₘ S.charpoly∈Polynomial.degreeLT K (Module.finrank K (Fin n→K)):=by
      rw [Polynomial.mem_degreeLT]
      simpa only [degree_eq_natDegree S.charpoly_monic.ne_zero,S.charpoly_natDegree] using
        degree_modByMonic_lt p S.charpoly_monic
    let r:Polynomial.degreeLT K (Module.finrank K (Fin n→K)):=⟨p %ₘ S.charpoly,hd⟩
    have hr:cyclicEvalMap S z (Module.finrank K (Fin n→K)) r=
        cyclicEvalMap S z (Module.finrank K (Fin n→K)) 0:=by
      change (aeval S (p %ₘ S.charpoly)) z=(aeval S 0) z
      rw [aeval_modByMonic_eq_self_of_root S.aeval_self_charpoly,
        show aeval S p=0 from final_annihilates_operator S hs,map_zero]
    have he:=((polynomiallyCyclic_iff_cyclicEvalMap_bijective S z).mp hz).injective hr
    apply (modByMonic_eq_zero_iff_dvd S.charpoly_monic).mp
    exact congrArg Subtype.val he
  exact dvd_antisymm_of_normalize_eq hf.1.normalize_eq_self S.charpoly_monic.normalize_eq_self hfc hcf

/-- The output of the literal n-step sweep is cyclic; existence is used only in the proof. -/
theorem cyclicVector_correct (S : Module.End K (Fin n→K)) (hs:Squarefree S.charpoly) :
    PolynomiallyCyclic S (cyclicVector S) := by
  have hf:=(sweep_invariant S hs n).1
  rw [final_polynomial_eq_charpoly S hs] at hf
  rw [polynomiallyCyclic_iff_cyclicEvalMap_surjective]
  have hdim : Module.finrank K (Polynomial.degreeLT K (Module.finrank K (Fin n→K)))=
      Module.finrank K (Fin n→K) := by
    rw [Module.finrank_eq_card_basis (Polynomial.degreeLT.basis K _),Fintype.card_fin]
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp
  intro p q he
  apply Subtype.ext
  apply sub_eq_zero.mp
  have hz:(aeval S (p.val-q.val)) (cyclicVector S)=0 := by
    simp only [map_sub,LinearMap.sub_apply]
    exact sub_eq_zero.mpr he
  apply eq_zero_of_dvd_of_degree_lt ((hf.2 _).mp hz)
  have hd: (p.val-q.val).degree<Module.finrank K (Fin n→K):=
    Polynomial.mem_degreeLT.mp (p-q).property
  simpa only [degree_eq_natDegree S.charpoly_monic.ne_zero,S.charpoly_natDegree] using hd
end FiniteField

end Mathproof.Problem18DeterministicCyclicSweep20261001
end

-- Module 919/1686: Mathproof.Meta.Problem18CountedBirdArithmetic20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18CountedBirdArithmetic20261001
open Mathproof.Problem18ArrayBirdCharpoly20260930
variable {R : Type*} [CommRing R]

/-- Shared value/counter summation; each step counts the executed addition. -/
def sumCount (n lo : ℕ) (f : ℕ→R×ℕ) : R×ℕ :=
  if lo<n then
    let a := f lo
    let r := sumCount n (lo+1) f
    (a.1+r.1,a.2+r.2+1)
  else (0,0)
termination_by n-lo

theorem sumCount_correct (n lo : ℕ) (f : ℕ→R×ℕ) :
    (sumCount n lo f).1=BirdDet.sumFrom n lo (fun i => (f i).1) := by
  induction lo using BirdDet.sumFrom_induct n with
  | step lo hlo ih => rw [sumCount,BirdDet.sumFrom_step _ _ _ hlo]; simp only [hlo,↓reduceIte,ih]
  | stop lo hlo => rw [sumCount,BirdDet.sumFrom_stop _ _ _ hlo]; simp only [hlo,↓reduceIte]

/-- Literal scalar Bird recurrence with addition, multiplication and negation counters. -/
def step (n : ℕ) (A F : Array R) (i j : ℕ) : R×ℕ :=
  let d := sumCount n (i+1) (fun k => (BirdDet.get n F k k,0))
  let r := sumCount n (i+1) (fun k => (BirdDet.get n F i k*BirdDet.get n A k j,1))
  (-d.1*BirdDet.get n A i j+r.1,d.2+r.2+3)

theorem step_correct (n : ℕ) (A F : Array R) (i j : ℕ) :
    (step n A F i j).1=BirdDet.stepEntry n A (BirdDet.get n F) i j := by
  simp only [step,sumCount_correct,BirdDet.stepEntry]

def stageEntries (n : ℕ) (A F : Array R) : Array (R×ℕ) :=
  Array.ofFn fun ij:Fin (n*n) => step n A F ij.divNat.val ij.modNat.val

def stage (n : ℕ) (A F : Array R) : Array R×ℕ :=
  let entries := stageEntries n A F
  (entries.map Prod.fst,∑ij:Fin (n*n),(entries[ij.val]'(by simpa [entries,stageEntries] using ij.isLt)).2)

theorem stage_correct (n : ℕ) (A F : Array R) :
    (stage n A F).1=Mathproof.Problem18ArrayBirdCharpoly20260930.stage n A F := by
  simp only [stage,stageEntries,Mathproof.Problem18ArrayBirdCharpoly20260930.stage,
    arrayOf,Array.map_ofFn]
  apply congrArg Array.ofFn
  funext ij
  exact step_correct n A F ij.divNat.val ij.modNat.val

def stages (n : ℕ) (A : Array R) : ℕ→Array R×ℕ
  | 0 => (A,0)
  | t+1 =>
    let r := stages n A t
    let s := stage n A r.1
    (s.1,r.2+s.2)

theorem stages_correct (n t : ℕ) (A : Array R) :
    (stages n A t).1=Mathproof.Problem18ArrayBirdCharpoly20260930.stages n A t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [stages,stage_correct,ih,Mathproof.Problem18ArrayBirdCharpoly20260930.stages]

def sign : ℕ→R×ℕ
  | 0 => (1,0)
  | t+1 => let r := sign t; (-r.1,r.2+1)

theorem sign_correct (t : ℕ) : (sign (R:=R) t).1=(-1:R)^t := by
  induction t with
  | zero => simp [sign]
  | succ t ih => simp [sign,ih,pow_succ]

def determinant : (n : ℕ)→Array R→R×ℕ
  | 0,_ => (1,0)
  | t+1,A =>
    let r := stages (t+1) A t
    let s := sign (R:=R) t
    (s.1*BirdDet.get (t+1) r.1 0 0,r.2+s.2+1)

theorem determinant_correct (n : ℕ) (A : Array R) :
    (determinant n A).1=Mathproof.Problem18ArrayBirdCharpoly20260930.determinant n A := by
  cases n with
  | zero => rfl
  | succ t => simp only [determinant,stages_correct,sign_correct,
      Mathproof.Problem18ArrayBirdCharpoly20260930.determinant]

end Mathproof.Problem18CountedBirdArithmetic20261001
end

-- Module 921/1686: Mathproof.Meta.Problem18CompPolyProjectedGcd20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18CompPolyProjectedGcd20261001
open CompPoly Polynomial

variable {K : Type*} [Field K] [BEq K] [LawfulBEq K] [DecidableEq K]

/-- The executed projection of extended Euclid drops both unused cofactors.
The counter records each polynomial zero-test, division, product and subtraction. -/
def gcdLoop : ℕ→ CPolynomial K→ CPolynomial K→ CPolynomial K×ℕ
  | 0,_,r' => (r',0)
  | n+1,r,r' =>
    if r==0 then (r',1)
    else
      let q := CPolynomial.div r' r
      let rem := r'-q*r
      let out := gcdLoop n rem r
      (out.1,out.2+4)

theorem gcdLoop_projection (fuel : ℕ) (r s t r' s' t' : CPolynomial K) :
    (gcdLoop fuel r r').1=(CPolynomial.xgcdAux 0 fuel r s t r' s' t').1 := by
  induction fuel generalizing r s t r' s' t' with
  | zero => rfl
  | succ fuel ih =>
    simp only [gcdLoop,CPolynomial.xgcdAux,Nat.not_lt_zero,↓reduceIte]
    split_ifs
    · rfl
    · rw [show r' / r = CPolynomial.div r' r from rfl]
      exact ih _ _ _ _ _ _

/-- This executable routine returns exactly the gcd already consumed by the
certified source and Frobenius tests, without computing discarded coefficients. -/
def gcd (p q : CPolynomial K) : CPolynomial K×ℕ := gcdLoop p.val.size p q

theorem gcd_eq_xgcd (p q : CPolynomial K) : (gcd p q).1=(CPolynomial.xgcd p q).1 :=
  gcdLoop_projection p.val.size p 1 0 q 0 1

end Mathproof.Problem18CompPolyProjectedGcd20261001
end

-- Module 923/1686: Mathproof.Meta.Problem18CountedPolynomialRemainder20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18CountedPolynomialRemainder20261001
open CompPoly Polynomial
variable {K : Type*} [Field K] [BEq K] [LawfulBEq K] [DecidableEq K]

def scaledShift (p q : CPolynomial.Raw K) (a : K) (shift : ℕ) : CPolynomial.Raw K×ℕ :=
  let es := Array.ofFn fun i:Fin p.size =>
    let t := if shift ≤ i.val ∧ i.val-shift < q.size then (a*q.coeff (i.val-shift),1) else (0,0)
    (p.coeff i.val-t.1,t.2+1)
  (CPolynomial.Raw.trim (es.map Prod.fst),∑i:Fin p.size,(es[i.val]'(by simpa [es] using i.isLt)).2)

theorem scaledShift_value (p q : CPolynomial.Raw K) (a : K) (shift : ℕ) :
    (scaledShift p q a shift).1=CPolynomial.Raw.subScaledShift p q a shift := by
  simp only [scaledShift,CPolynomial.Raw.subScaledShift,CPolynomial.Raw.mk,Array.map_ofFn]
  congr 2
  funext i
  dsimp only [Function.comp_apply]
  split_ifs <;> rfl

theorem scaledShift_size (p q : CPolynomial.Raw K) (a : K) (shift : ℕ) :
    (scaledShift p q a shift).1.size≤p.size := by
  rw [scaledShift_value]
  simpa only [CPolynomial.Raw.subScaledShift,CPolynomial.Raw.mk,Array.size_ofFn] using
    CPolynomial.Raw.Trim.size_le_size (Array.ofFn fun i:Fin p.size =>
      p.coeff i.val-(if shift ≤ i.val ∧ i.val-shift < q.size then a*q.coeff (i.val-shift) else 0))

theorem scaledShift_cost (p q : CPolynomial.Raw K) (a : K) (shift : ℕ) :
    (scaledShift p q a shift).2≤2*p.size := by
  dsimp only [scaledShift]
  calc
    _ ≤ ∑_i:Fin p.size,2 := by
      apply Finset.sum_le_sum
      intro i hi
      simp only [Array.getElem_ofFn]
      split_ifs <;> omega
    _ = _ := by simp; omega

def loop : ℕ → CPolynomial.Raw K → CPolynomial.Raw K → CPolynomial.Raw K×ℕ
  | 0,p,_ => (p,0)
  | fuel+1,p,q =>
    if p.size<q.size then (p,0)
    else
      let s := scaledShift p q p.leadingCoeff (p.size-q.size)
      let r := loop fuel s.1 q
      (r.1,s.2+r.2)

theorem loop_value (fuel : ℕ) (p q : CPolynomial.Raw K) :
    (loop fuel p q).1=CPolynomial.Raw.modByMonicRemainderOnly.go fuel p q := by
  induction fuel generalizing p with
  | zero => rfl
  | succ fuel ih =>
    simp only [loop,CPolynomial.Raw.modByMonicRemainderOnly.go]
    split_ifs
    · rfl
    · rw [ih,scaledShift_value]

theorem loop_cost (fuel : ℕ) (p q : CPolynomial.Raw K) :
    (loop fuel p q).2≤fuel*(2*p.size) := by
  induction fuel generalizing p with
  | zero => simp [loop]
  | succ fuel ih =>
    simp only [loop]
    split_ifs
    · simp
    · have hs := scaledShift_cost p q p.leadingCoeff (p.size-q.size)
      have hn := scaledShift_size p q p.leadingCoeff (p.size-q.size)
      have hr := (ih (scaledShift p q p.leadingCoeff (p.size-q.size)).1).trans
        (Nat.mul_le_mul_left fuel (Nat.mul_le_mul_left 2 hn))
      rw [Nat.add_mul,Nat.one_mul]
      omega

def monicRemainder (p q : CPolynomial K) : CPolynomial K×ℕ :=
  let r := loop p.val.size p.val q.val
  (CPolynomial.ofArray r.1,r.2)

theorem monicRemainder_value (p q : CPolynomial K) :
    (monicRemainder p q).1=CPolynomial.modByMonic p q := by
  apply CPolynomial.ext
  simp only [monicRemainder,loop_value,CPolynomial.ofArray,CPolynomial.modByMonic]
  change (CPolynomial.Raw.modByMonicRemainderOnly p.val q.val).trim=CPolynomial.Raw.modByMonic p.val q.val
  rw [CPolynomial.Raw.modByMonicRemainderOnly_eq_modByMonic,
    CPolynomial.Raw.modByMonic_canonical (CPolynomial.trim_eq p)]

def scale (a : K) (p : CPolynomial K) : CPolynomial K×ℕ :=
  let es := p.val.map fun x => (a*x,(1:ℕ))
  (CPolynomial.ofArray (es.map Prod.fst),∑i:Fin p.val.size,(es[i.val]'(by simpa [es] using i.isLt)).2)

theorem scale_value (a : K) (p : CPolynomial K) : (scale a p).1=a • p := by
  apply CPolynomial.ext
  simp only [scale,CPolynomial.ofArray,Array.map_map]
  rfl

def remainder (p q : CPolynomial K) : CPolynomial K×ℕ :=
  if q==0 then (p,0)
  else
    let s := scale q.leadingCoeff⁻¹ q
    let r := monicRemainder p s.1
    (r.1,s.2+1+r.2)

theorem remainder_value (p q : CPolynomial K) :
    (remainder p q).1=Mathproof.Problem18CompPolySolver20260930.remainder q p := by
  apply CPolynomial.toPolyLinearEquiv.injective
  change (remainder p q).1.toPoly=(Mathproof.Problem18CompPolySolver20260930.remainder q p).toPoly
  rw [Mathproof.Problem18CompPolySolver20260930.remainder_toPoly]
  unfold remainder
  split_ifs with hq
  · have hz:q=0 := by simpa only [beq_iff_eq] using hq
    simp [hz,CPolynomial.toPoly_zero]
  · have hn:q≠0 := by simpa only [beq_iff_eq] using hq
    simp only [monicRemainder_value,scale_value]
    rw [CPolynomial.modByMonic_toPoly_eq_modByMonic _ _ (CPolynomial.leadingCoeff_inv_smul_monic q hn),
      CPolynomial.toPoly_smul,CPolynomial.leadingCoeff_toPoly,Polynomial.mod_def,Polynomial.smul_eq_C_mul]
    rw [mul_comm (C q.toPoly.leadingCoeff⁻¹)]

end Mathproof.Problem18CountedPolynomialRemainder20261001
end

