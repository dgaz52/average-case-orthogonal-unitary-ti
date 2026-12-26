/-
Copyright (c) 2026 David Ganz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported to the module system in 2026. For third-party work see NOTICE.
-/
module
public import TI.M0815

public meta import Lean

@[expose] public section
set_option linter.all false

-- Module 882/1686: Mathproof.Meta.Problem18P34AssemblyMatrixSetup20261003
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18P34AssemblyMatrixSetup20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001
variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

/-- Pointer registers may be changed: Slots only fixes the field presentation,
exponent bound, and workspace pointer, rather than every macro register. -/
theorem slots_set {WS : String} {S B : Nat} {σ : Env} (h : Slots F canonical WS S B σ)
    (x : String) (v : Nat) (he : canonical.e≠x) (hp : canonical.p≠x)
    (hm : canonical.modBase≠x) (hex : canonical.exp≠x) (hw : WS≠x) :
    Slots F canonical WS S B (σ.setVar x v) := by
  obtain ⟨⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩,hws,hfit,hmod,hcan,hsw⟩:=h
  refine ⟨⟨h1,?_,?_,h4,h5,h6,h7,h8,?_,?_,?_,h12⟩,hws,?_,?_,?_,hsw⟩ <;>
    simp only [vars_setVar,arrs_setVar,if_neg he,if_neg hp,if_neg hm,if_neg hex,if_neg hw] <;>
    first | assumption | (intro i;exact h10 i) | (intro s hs;exact hcan s hs)

def copies : List (String×String) → Com
  | []=>.skip
  | (x,y)::xs=>.seq (.assign x (.var y)) (copies xs)

def copied : List (String×String) → Env → Env
  | [],σ=>σ
  | (x,y)::xs,σ=>copied xs (σ.setVar x (σ.vars y))

theorem copies_run {B : Nat} (xs : List (String×String)) (σ : Env)
    (hb : ∀p∈xs,σ.vars p.2<B)
    (hd : ∀p∈xs,∀q∈xs,p.1≠q.2) :
    Run B (copies xs) σ (copied xs σ) (2*xs.length+1) := by
  induction xs generalizing σ with
  | nil=>simpa [copies,copied] using (Run.skip (B:=B) (σ:=σ))
  | cons p xs ih=>
    rcases p with ⟨x,y⟩
    have hr:=Run.assign (x:=x) (evalB_var (hb (x,y) (by simp)))
    have htail:=ih (σ.setVar x (σ.vars y))
      (fun q hq=>by
        have hxy:x≠q.2:=hd (x,y) (by simp) q (by simp [hq])
        simpa [vars_setVar,Ne.symm hxy] using hb q (by simp [hq]))
      (fun p hp q hq=>hd p (by simp [hp]) q (by simp [hq]))
    exact (hr.seq htail).mono (by simp only [Expr.size,List.length_cons];omega)

theorem copied_slots {WS : String} {S B : Nat} (xs : List (String×String)) (σ : Env)
    (hs : Slots F canonical WS S B σ)
    (hf : ∀p∈xs,canonical.e≠p.1 ∧ canonical.p≠p.1 ∧ canonical.modBase≠p.1 ∧
      canonical.exp≠p.1 ∧ WS≠p.1) : Slots F canonical WS S B (copied xs σ) := by
  induction xs generalizing σ with
  | nil=>exact hs
  | cons p xs ih=>
    have h:=hf p (by simp)
    exact ih _ (slots_set F hs p.1 (σ.vars p.2) h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
      (fun p hp=>hf p (by simp [hp]))

theorem copied_valid {B : Nat} (xs : List (String×String)) (σ : Env)
    (hv : Problem18IMPFieldPrimitives20261001.ValidMemory F B σ)
    (hf : ∀p∈xs,canonical.e≠p.1 ∧ canonical.p≠p.1 ∧ canonical.modBase≠p.1) :
    Problem18IMPFieldPrimitives20261001.ValidMemory F B (copied xs σ) := by
  induction xs generalizing σ with
  | nil=>exact hv
  | cons p xs ih=>
    have h:=hf p (by simp)
    exact ih _ (Problem18IMPMatrixDot20261001.validMemory_setVar F hv p.1 (σ.vars p.2) h.1 h.2.1 h.2.2)
      (fun p hp=>hf p (by simp [hp]))

end Mathproof.Problem18P34AssemblyMatrixSetup20261003
end

-- Module 883/1686: Mathproof.Meta.Problem18IMPMatrixTranspose20261001
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Mathproof.Problem18IMPMatrixTranspose20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18IMPFieldLayout20261001 Problem18IMPFieldAddition20261001
open Problem18IMPFieldMultiplication20261001 Problem18IMPModularArithmetic20261001
open Problem18AllFormatRoot20260930

def rowCount : String := "P18.rows"
def colCount : String := "P18.cols"
def index : String := "P18.matrix.transposeIndex"
def total : String := "P18.matrix.transposeCells"
def names : FieldNames := {canonical with i:=index,e:=total}

def modExpr' (x y : Expr) : Expr := .sub x (.mul (.div x y) y)
def entryExpr : Expr := .div (.var index) (.var canonical.e)
def sourceExpr : Expr := .get canonical.mem
  (.add (.var canonical.aBase)
    (.add (.mul (.var canonical.e)
      (.add (.mul (modExpr' entryExpr (.var rowCount)) (.var colCount))
        (.div entryExpr (.var rowCount))))
      (modExpr' (.var index) (.var canonical.e))))

def body : Com := .seq (.store canonical.mem (address canonical.outBase index) sourceExpr)
  (.assign index (.add (.var index) (.lit 1)))
def routine : Com := .seq (.assign index (.lit 0))
  (.while (.lt (.var index) (.var total)) body)

def sourceIndex (base e m n j : Nat) : Nat := base+e*((j/e%m)*n+j/e/m)+j%e

def value (σ : Env) (e m n j : Nat) : Nat :=
  (σ.arrs canonical.mem).getD (sourceIndex (σ.vars canonical.aBase) e m n j) 0

def state (σ : Env) (e m n j : Nat) : Env := pointState σ names (value σ e m n) j

/-- The actual permutation of coefficient cells stays in the original matrix,
including every coefficient of the final entry. -/
theorem sourceIndex_lt {base e m n j : Nat} (he:0<e) (hj:j<e*(m*n)) :
    sourceIndex base e m n j<base+e*(m*n) := by
  have hm : 0 < m := by
    by_contra h
    have hh : m = 0 := by omega
    simp [hh] at hj
  have hd:j/e< m*n:=by apply (Nat.div_lt_iff_lt_mul he).mpr; simpa [Nat.mul_comm] using hj
  have hr:j/e%m< m:=Nat.mod_lt _ hm
  have hc:j/e/m<n:=by apply (Nat.div_lt_iff_lt_mul hm).mpr;simpa [Nat.mul_comm] using hd
  have hi:=Problem18IMPMatrixMemory20261001.index_lt (⟨j/e%m,hr⟩:Fin m) (⟨j/e/m,hc⟩:Fin n)
  have hmul:=Nat.mul_le_mul_left e (Nat.succ_le_of_lt hi)
  have hk:=Nat.mod_lt j he
  unfold sourceIndex
  simp only [Nat.mul_succ] at hmul
  omega

/-- Every arithmetic subexpression in the literal address computation is
bounded by the source cell or the input counter. -/
theorem sourceExpr_eval {B e m n j : Nat} {σ : Env}
    (he:σ.vars canonical.e=e) (hm:σ.vars rowCount=m) (hn:σ.vars colCount=n)
    (hj:σ.vars index=j) (hepos:0<e)
    (heB:e<B) (hmB:m<B) (hnB:n<B) (hjB:j<B)
    (haddr:sourceIndex (σ.vars canonical.aBase) e m n j<B)
    {v : Nat} (hread:(σ.arrs canonical.mem)[sourceIndex (σ.vars canonical.aBase) e m n j]?=some v)
    (hv:v<B) : sourceExpr.evalB B σ=some v := by
  have hb:σ.vars canonical.aBase<B:=by unfold sourceIndex at haddr;omega
  have hx:j/e<B:=(Nat.div_le_self j e).trans_lt hjB
  have hy:j/e/m<B:=(Nat.div_le_self (j/e) m).trans_lt hx
  have hf:e*((j/e%m)*n+j/e/m)<B:=by unfold sourceIndex at haddr;omega
  have hs:(j/e%m)*n+j/e/m<B:=by nlinarith only [hf,hepos]
  have hp:(j/e%m)*n<B:= (Nat.le_add_right ((j/e%m)*n) (j/e/m)).trans_lt hs
  have hd:e*((j/e%m)*n+j/e/m)+j%e<B:=by unfold sourceIndex at haddr;omega
  have ee:(Expr.var canonical.e).evalB B σ=some e:=by simpa only [he] using (evalB_var (σ:=σ) (x:=canonical.e) (by rw [he];exact heB))
  have em:(Expr.var rowCount).evalB B σ=some m:=by simpa only [hm] using (evalB_var (σ:=σ) (x:=rowCount) (by rw [hm];exact hmB))
  have en:(Expr.var colCount).evalB B σ=some n:=by simpa only [hn] using (evalB_var (σ:=σ) (x:=colCount) (by rw [hn];exact hnB))
  have ej:(Expr.var index).evalB B σ=some j:=by simpa only [hj] using (evalB_var (σ:=σ) (x:=index) (by rw [hj];exact hjB))
  have ex:entryExpr.evalB B σ=some (j/e):=evalB_bin (op:=.div) ej ee hx
  have er:(modExpr' entryExpr (.var rowCount)).evalB B σ=some (j/e%m):=modExpr_evalB ex em
  have ec:(Expr.div entryExpr (.var rowCount)).evalB B σ=some (j/e/m):=evalB_bin (op:=.div) ex em hy
  have ep:=evalB_bin (op:=Bop.mul) er en (by change (j/e%m)*n<B;exact hp)
  have es:=evalB_bin (op:=Bop.add) ep ec (by change (j/e%m)*n+j/e/m<B;exact hs)
  have ef:=evalB_bin (op:=Bop.mul) ee es (by change e*((j/e%m)*n+j/e/m)<B;exact hf)
  have ek:(modExpr' (.var index) (.var canonical.e)).evalB B σ=some (j%e):=modExpr_evalB ej ee
  have ed:=evalB_bin (op:=Bop.add) ef ek (by change e*((j/e%m)*n+j/e/m)+j%e<B;exact hd)
  have ea:=evalB_bin (op:=Bop.add) (evalB_var (σ:=σ) (x:=canonical.aBase) hb) ed
    (by change σ.vars canonical.aBase+(e*((j/e%m)*n+j/e/m)+j%e)<B
        simpa only [sourceIndex,Nat.add_assoc] using haddr)
  apply evalB_get ea
  · simpa only [sourceIndex,Nat.add_assoc,Bop.apply] using hread
  · exact hv
/-- One literal coefficient-copy step. Input and output blocks are disjoint;
only the prescribed destination cell and counter are written. -/
theorem body_run {B e m n j : Nat} (σ : Env)
    (he:σ.vars canonical.e=e) (hm:σ.vars rowCount=m) (hn:σ.vars colCount=n)
    (hepos:0<e) (heB:e<B) (hmB:m<B) (hnB:n<B) (hNB:e*(m*n)<B)
    (hin:σ.vars canonical.aBase+e*(m*n)≤(σ.arrs canonical.mem).length)
    (hout:σ.vars canonical.outBase+e*(m*n)≤(σ.arrs canonical.mem).length)
    (hword:(σ.arrs canonical.mem).length<B)
    (hvalues:∀k<(σ.arrs canonical.mem).length,(σ.arrs canonical.mem).getD k 0<B)
    (hsep:σ.vars canonical.aBase+e*(m*n)≤σ.vars canonical.outBase ∨
      σ.vars canonical.outBase+e*(m*n)≤σ.vars canonical.aBase)
    (hj:j<e*(m*n)) :
    Run B body (state σ e m n j) (state σ e m n (j+1)) 1000 := by
  let ξ:=state σ e m n j
  have reg (x:String) (hx:x≠index) : ξ.vars x=σ.vars x:=by
    simp [ξ,state,pointState,names,hx]
  have hi:ξ.vars index=j:=by simp [ξ,state,pointState,names]
  have hl:(ξ.arrs canonical.mem).length=(σ.arrs canonical.mem).length:=by
    simp [ξ,state,pointState,names,writeValues_length]
  have hb:ξ.vars canonical.aBase=σ.vars canonical.aBase:=reg _ (by decide)
  have ho:ξ.vars canonical.outBase=σ.vars canonical.outBase:=reg _ (by decide)
  have ha:=sourceIndex_lt (base:=σ.vars canonical.aBase) hepos hj
  have hsrc:sourceIndex (σ.vars canonical.aBase) e m n j<(σ.arrs canonical.mem).length:=ha.trans_le hin
  have hsource:(ξ.arrs canonical.mem).getD (sourceIndex (σ.vars canonical.aBase) e m n j) 0=value σ e m n j:=by
    change (writeValues (σ.arrs canonical.mem) (σ.vars canonical.outBase)
      (value σ e m n) j).getD (sourceIndex (σ.vars canonical.aBase) e m n j) 0=_
    apply writeValues_outside _ _ _ _ _ hsrc
    have hbase:σ.vars canonical.aBase ≤ sourceIndex (σ.vars canonical.aBase) e m n j:=by
      unfold sourceIndex;omega
    rcases hsep with hs|hs <;> omega
  have hread:(ξ.arrs canonical.mem)[sourceIndex (ξ.vars canonical.aBase) e m n j]?=
      some (value σ e m n j):=by
    rw [hb,List.getElem?_eq_getElem (by rw [hl];exact hsrc)]
    rw [List.getD_eq_getElem _ _ (by rw [hl];exact hsrc)] at hsource
    exact congrArg some hsource
  have hvB:value σ e m n j<B:=hvalues _ hsrc
  have es:=sourceExpr_eval
    ((reg _ (by decide)).trans he) ((reg _ (by decide)).trans hm)
    ((reg _ (by decide)).trans hn) hi hepos heB hmB hnB (hj.trans hNB)
    (by rw [hb];exact hsrc.trans hword) hread hvB
  have hdest:σ.vars canonical.outBase+j<(σ.arrs canonical.mem).length:=by omega
  have hdestB:σ.vars canonical.outBase+j<B:=hdest.trans hword
  have ed:(address canonical.outBase index).evalB B ξ=some (σ.vars canonical.outBase+j):=by
    exact evalB_bin (op:=Bop.add)
      (by simpa only [ho] using (evalB_var (σ:=ξ) (x:=canonical.outBase) (by rw [ho];omega)))
      (by simpa only [hi] using (evalB_var (σ:=ξ) (x:=index) (by rw [hi];omega))) hdestB
  have hs:=Run.store (a:=canonical.mem) ed es (by rw [hl];exact hdest)
  have einc:(Expr.add (.var index) (.lit 1)).evalB B
      (ξ.setArr canonical.mem (σ.vars canonical.outBase+j) (value σ e m n j))=some (j+1):=by
    apply evalB_bin (op:=Bop.add)
    · simpa only [vars_setArr,hi] using
        (evalB_var (σ:=ξ.setArr canonical.mem (σ.vars canonical.outBase+j) (value σ e m n j))
          (x:=index) (by change ξ.vars index<B;rw [hi];omega))
    · exact evalB_lit (by omega)
    · change j+1<B;omega
  have hr:=hs.seq (Run.assign (x:=index) einc)
  have hnext:((ξ.setArr canonical.mem (σ.vars canonical.outBase+j) (value σ e m n j)).setVar index (j+1))=
      state σ e m n (j+1):=pointState_next σ names (value σ e m n) j
  rw [hnext] at hr
  exact hr.mono (by simp [Expr.size,sourceExpr,entryExpr,modExpr',address])

/-- Complete fixed code for the row-major transpose, with a polynomial bound
on actual instructions and no field-operation or evaluation oracle. -/
theorem routine_run {B e m n : Nat} (σ : Env)
    (he:σ.vars canonical.e=e) (hm:σ.vars rowCount=m) (hn:σ.vars colCount=n)
    (hN:σ.vars total=e*(m*n)) (hepos:0<e)
    (heB:e<B) (hmB:m<B) (hnB:n<B) (hNB:e*(m*n)<B)
    (hin:σ.vars canonical.aBase+e*(m*n)≤(σ.arrs canonical.mem).length)
    (hout:σ.vars canonical.outBase+e*(m*n)≤(σ.arrs canonical.mem).length)
    (hword:(σ.arrs canonical.mem).length<B)
    (hvalues:∀k<(σ.arrs canonical.mem).length,(σ.arrs canonical.mem).getD k 0<B)
    (hsep:σ.vars canonical.aBase+e*(m*n)≤σ.vars canonical.outBase ∨
      σ.vars canonical.outBase+e*(m*n)≤σ.vars canonical.aBase) :
    Run B routine σ (state σ e m n (e*(m*n))) (1010*(e*(m*n)+1)) := by
  have hr:=countedLoop_run (B:=B) (n:=e*(m*n)) (cost:=1000) index total body
    (state σ e m n)
    (by intro j _;simp [state,pointState,names])
    (by intro j _;simpa [state,pointState,names,total,index] using hN) hNB
    (fun j hj=>body_run σ he hm hn hepos heB hmB hnB hNB hin hout hword hvalues hsep hj)
  have hz:state σ e m n 0=σ.setVar index 0:=pointState_zero σ names (value σ e m n)
  rw [hz] at hr
  exact ((Run.assign (x:=index) (evalB_lit (by omega))).seq hr).mono
    (by simp only [Expr.size];omega)
theorem sourceIndex_entry {e m n : Nat} (he:0<e) (i:Fin n) (j:Fin m) (k:Fin e) (base:Nat) :
    sourceIndex base e m n (e*(i.val*m+j.val)+k.val)=
      base+e*(j.val*n+i.val)+k.val := by
  have hm:0 < m := Nat.zero_lt_of_lt j.isLt
  have hd:(e*(i.val*m+j.val)+k.val)/e=i.val*m+j.val:=by
    rw [Nat.mul_comm e _,Nat.add_comm,Nat.add_mul_div_right _ _ he,Nat.div_eq_of_lt k.isLt]
    simp
  have hk:(e*(i.val*m+j.val)+k.val)%e=k.val:=by
    rw [Nat.mul_comm e _]
    exact Nat.mul_add_mod_of_lt k.isLt
  have hi:(i.val*m+j.val)/m=i.val:=by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ hm,Nat.div_eq_of_lt j.isLt]
    simp
  have hj:(i.val*m+j.val)%m=j.val:=Nat.mul_add_mod_of_lt j.isLt
  simp only [sourceIndex,hd,hk,hi,hj]

/-- The actual stored coefficient permutation decodes to the transpose. -/
theorem state_matrix {K : Type} [Field K] (F : FieldPresentation K) (σ : Env) (m n : Nat)
    (hout:σ.vars canonical.outBase+F.e*(m*n)≤(σ.arrs canonical.mem).length) :
    Problem18IMPMatrixMemory20261001.matrix F (state σ F.e m n (F.e*(m*n)))
      (σ.vars canonical.outBase) n m=
      (Problem18IMPMatrixMemory20261001.matrix F σ (σ.vars canonical.aBase) m n).transpose := by
  ext i j
  apply congrArg (Problem18IMPFieldPresentation20261001.decode F)
  funext k
  change (writeValues (σ.arrs canonical.mem) (σ.vars canonical.outBase)
    (value σ F.e m n) (F.e*(m*n))).getD
      (σ.vars canonical.outBase+F.e*(i.val*m+j.val)+k.val) 0=
    (σ.arrs canonical.mem).getD (σ.vars canonical.aBase+F.e*(j.val*n+i.val)+k.val) 0
  have ht:=Problem18IMPMatrixMemory20261001.index_lt i j
  have hh:=Nat.mul_le_mul_left F.e (Nat.succ_le_of_lt ht)
  have hk:=k.isLt
  have hindex:F.e*(i.val*m+j.val)+k.val<F.e*(m*n):=by
    simp only [Nat.mul_succ] at hh
    rw [Nat.mul_comm n m] at hh
    omega
  rw [Nat.add_assoc,writeValues_inside _ _ _ _ _ hout hindex]
  unfold value
  rw [sourceIndex_entry F.degree_pos i j k]

/-- Concrete matrix-transpose call-site contract, including empty dimensions. -/
theorem transpose_run {K : Type} [Field K] (F : FieldPresentation K)
    {B m n : Nat} (σ : Env)
    (he:σ.vars canonical.e=F.e) (hm:σ.vars rowCount=m) (hn:σ.vars colCount=n)
    (hN:σ.vars total=F.e*(m*n)) (heB:F.e<B) (hmB:m<B) (hnB:n<B) (hNB:F.e*(m*n)<B)
    (hin:σ.vars canonical.aBase+F.e*(m*n)≤(σ.arrs canonical.mem).length)
    (hout:σ.vars canonical.outBase+F.e*(m*n)≤(σ.arrs canonical.mem).length)
    (hword:(σ.arrs canonical.mem).length<B)
    (hvalues:∀k<(σ.arrs canonical.mem).length,(σ.arrs canonical.mem).getD k 0<B)
    (hsep:σ.vars canonical.aBase+F.e*(m*n)≤σ.vars canonical.outBase ∨
      σ.vars canonical.outBase+F.e*(m*n)≤σ.vars canonical.aBase) :
    ∃τ,Run B routine σ τ (1010*(F.e*(m*n)+1)) ∧
      Problem18IMPMatrixMemory20261001.matrix F τ (σ.vars canonical.outBase) n m=
        (Problem18IMPMatrixMemory20261001.matrix F σ (σ.vars canonical.aBase) m n).transpose ∧
      (∀a,(τ.arrs a).length=(σ.arrs a).length) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  refine ⟨state σ F.e m n (F.e*(m*n)),
    routine_run σ he hm hn hN F.degree_pos heB hmB hnB hNB hin hout hword hvalues hsep,
    state_matrix F σ m n hout,?_,rfl,rfl⟩
  intro a
  by_cases ha : a = canonical.mem <;> simp [state,pointState,names,ha,writeValues_length]
end Mathproof.Problem18IMPMatrixTranspose20261001
end

-- Module 884/1686: Mathproof.Meta.Problem18P34AssemblyMatrixTranspose20261003
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Mathproof.Problem18P34AssemblyMatrixTranspose20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldAddition20261001
open Problem18IMPMatrixTranspose20261001 Problem18ClaudeIMPSlots20261001
variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

theorem state_valid {B m n : Nat} {σ : Env}
    (h : ValidMemory F B σ)
    (hin : σ.vars canonical.aBase+F.e*(m*n)≤(σ.arrs canonical.mem).length)
    (hout : σ.vars canonical.outBase+F.e*(m*n)≤(σ.arrs canonical.mem).length)
    (hmod : σ.vars canonical.outBase+F.e*(m*n)≤σ.vars canonical.modBase ∨
      σ.vars canonical.modBase+F.e≤σ.vars canonical.outBase) :
    ValidMemory F B (state σ F.e m n (F.e*(m*n))) := by
  let τ := state σ F.e m n (F.e*(m*n))
  have hlen : (τ.arrs canonical.mem).length=(σ.arrs canonical.mem).length := by
    simp [τ,state,pointState,names,writeValues_length]
  have hreg (x : String) (hx : x≠index) : τ.vars x=σ.vars x := by
    simp [τ,state,pointState,names,hx]
  refine {
    degree := (hreg canonical.e (by decide)).trans h.degree
    prime := (hreg canonical.p (by decide)).trans h.prime
    arithmetic_word := h.arithmetic_word
    inverse_word := h.inverse_word
    memory_word := by rw [hlen]; exact h.memory_word
    scratch_word := by simpa [τ,state,pointState,names,canonical] using h.scratch_word
    scratch_fit := by simpa [τ,state,pointState,names,canonical] using h.scratch_fit
    modulus_fit := by rw [hreg canonical.modBase (by decide),hlen]; exact h.modulus_fit
    modulus_value := ?_
    coefficients := ?_ }
  · intro i
    unfold Problem18IMPFieldMultiplication20261001.sourceCoeff
    change (τ.arrs canonical.mem).getD (τ.vars canonical.modBase+i.val) 0=_
    rw [show τ.vars canonical.modBase=σ.vars canonical.modBase from hreg _ (by decide)]
    change (writeValues (σ.arrs canonical.mem) (σ.vars canonical.outBase)
      (value σ F.e m n) (F.e*(m*n))).getD
        (σ.vars canonical.modBase+i.val) 0=(F.modulus i).val
    rw [writeValues_outside]
    · exact h.modulus_value i
    · have hi:=i.isLt
      exact (by have hh:=h.modulus_fit; omega)
    · rcases hmod with hm|hm
      · right; omega
      · left; omega
  · intro j hj
    rw [hlen] at hj
    change (writeValues (σ.arrs canonical.mem) (σ.vars canonical.outBase)
      (value σ F.e m n) (F.e*(m*n))).getD j 0<F.p
    by_cases hjr : j<σ.vars canonical.outBase ∨
        σ.vars canonical.outBase+F.e*(m*n)≤j
    · rw [writeValues_outside _ _ _ _ _ hj hjr]
      exact h.coefficients j hj
    · push_neg at hjr
      obtain ⟨k,hk,rfl⟩ : ∃k<F.e*(m*n),j=σ.vars canonical.outBase+k := by
        refine ⟨j-σ.vars canonical.outBase,?_,by omega⟩
        omega
      rw [writeValues_inside _ _ _ _ _ hout ‹_›]
      unfold value
      apply h.coefficients
      exact (sourceIndex_lt F.degree_pos ‹_›).trans_le hin

/-- Uniform literal transpose code, now with the full slot and exterior-memory
frames needed to compose actual kernel and Gram preprocessing. -/
theorem run {B S m n : Nat} {WS : String} (σ : Env)
    (hv : ValidMemory F B σ) (hs : Slots F canonical WS S B σ)
    (hwsi : WS≠index)
    (hm : σ.vars rowCount=m) (hn : σ.vars colCount=n)
    (hN : σ.vars total=F.e*(m*n)) (hmB : m<B) (hnB : n<B) (hNB : F.e*(m*n)<B)
    (hin : σ.vars canonical.aBase+F.e*(m*n) ≤ (σ.arrs canonical.mem).length)
    (hout : σ.vars canonical.outBase+F.e*(m*n) ≤ (σ.arrs canonical.mem).length)
    (hsep : σ.vars canonical.aBase+F.e*(m*n) ≤ σ.vars canonical.outBase ∨
      σ.vars canonical.outBase+F.e*(m*n) ≤ σ.vars canonical.aBase)
    (hmod : σ.vars canonical.outBase+F.e*(m*n) ≤ σ.vars canonical.modBase ∨
      σ.vars canonical.modBase+F.e ≤ σ.vars canonical.outBase) :
    ∃τ,Run B routine σ τ (1010*(F.e*(m*n)+1)) ∧
      ValidMemory F B τ ∧ Slots F canonical WS S B τ ∧
      Problem18IMPMatrixMemory20261001.matrix F τ (σ.vars canonical.outBase) n m=
        (Problem18IMPMatrixMemory20261001.matrix F σ (σ.vars canonical.aBase) m n).transpose ∧
      (∀j<(σ.arrs canonical.mem).length,
        (j<σ.vars canonical.outBase ∨ σ.vars canonical.outBase+F.e*(m*n) ≤ j) →
        (τ.arrs canonical.mem).getD j 0=(σ.arrs canonical.mem).getD j 0) ∧
      (∀x,x≠index → τ.vars x=σ.vars x) ∧
      (∀arr,(τ.arrs arr).length=(σ.arrs arr).length) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  let τ:=state σ F.e m n (F.e*(m*n))
  have hp:F.p<B:=by have ha:=hv.arithmetic_word;nlinarith
  have he:F.e<B:=by have hh:=hs.base.modulus_fit;have hw:=hv.memory_word;omega
  have hr:=routine_run σ hv.degree hm hn hN F.degree_pos he hmB hnB hNB hin hout
    hv.memory_word (fun j hj=>(hv.coefficients j hj).trans hp) hsep
  have hτ:ValidMemory F B τ:=state_valid F hv hin hout hmod
  have hregs (x : String) (hx : x≠index) : τ.vars x=σ.vars x := by simp [τ,state,pointState,names,hx]
  have hlen (arr : String) : (τ.arrs arr).length=(σ.arrs arr).length := by
    by_cases h:arr=canonical.mem <;> simp [τ,state,pointState,names,h,writeValues_length]
  have hb:Base F canonical B τ := by
    refine ⟨hs.base.names,hτ.degree,hτ.prime,hτ.arithmetic_word,hτ.inverse_word,hτ.memory_word,
      hτ.scratch_word,?_,?_,hτ.modulus_value,?_,hs.base.priv⟩
    · rw [hlen];exact hs.base.scratch_fit
    · rw [hregs canonical.modBase (by decide),hlen];exact hs.base.modulus_fit
    · rw [hregs canonical.exp (by decide)];exact hs.base.exp_word
  have hslots:Slots F canonical WS S B τ := by
    apply Problem18IMPSlotsMemory20261001.slots_of_valid F hτ hb hs.ws_reg
    · rw [hregs WS hwsi,hlen];exact hs.fit
    · rw [hregs WS hwsi,hregs canonical.modBase (by decide)];exact hs.modulus_apart
    · exact hs.slots_word
  refine ⟨τ,hr,hτ,hslots,state_matrix F σ m n hout,?_,hregs,hlen,rfl,rfl⟩
  intro j hj hjout
  change (writeValues (σ.arrs canonical.mem) (σ.vars canonical.outBase)
    (value σ F.e m n) (F.e*(m*n))).getD j 0=_
  exact writeValues_outside _ _ _ _ _ hj hjout

end Mathproof.Problem18P34AssemblyMatrixTranspose20261003
end

-- Module 885/1686: Mathproof.Meta.Problem18IMPRectangularProductLayout20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
namespace Mathproof.Problem18IMPRectangularProductLayout20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldCircuit20261001
open Problem18IMPFieldPresentation20261001 Problem18IMPMatrixDot20261001
open Problem18IMPMatrixProductLoop20261001 Problem18IMPMatrixProductExecution20261001
open Problem18IMPMatrixProductInitialization20261001
variable {K : Type} [Field K] (F : FieldPresentation K)

/-- Ordered storage for an `m × n` matrix, an `n × p` matrix, their `m × p`
product, and the three field-element work slices of the audited product loop. -/
structure Packed (B m n p : Nat) (σ : Env) : Prop where
  valid : ValidMemory F B σ
  rows_eq : σ.vars rows=m
  inner_eq : σ.vars count=n
  cols_eq : σ.vars columns=p
  rows_pos : 0 < m
  inner_pos : 0 < n
  cols_pos : 0 < p
  rows_word : m < B
  inner_word : n < B
  cols_word : p < B
  output_word : m*p < B
  exponent : σ.vars canonical.exp < B
  modulus_before : σ.vars canonical.modBase+F.e ≤ σ.vars canonical.aBase
  left_before : σ.vars canonical.aBase+F.e*(m*n)≤σ.vars canonical.bBase
  right_before : σ.vars canonical.bBase+F.e*(n*p)≤σ.vars canonical.outBase
  output_before : σ.vars canonical.outBase+F.e*(m*p)≤σ.vars workBase
  work_fit : σ.vars workBase+3*F.e ≤ (σ.arrs canonical.mem).length

theorem entry_bound {r w i j : Nat} (hi : i < r) (hj : j < w) : i*w+j+1 ≤ r*w := by
  have hh:=Nat.mul_le_mul_right w (show i+1 ≤ r by omega)
  nlinarith

theorem scaled_entry_bound (a e r w i j : Nat) (hi : i < r) (hj : j < w) :
    a+e*(i*w+j)+e ≤ a+e*(r*w) := by
  have h:=Nat.mul_le_mul_left e (entry_bound hi hj)
  nlinarith

theorem valid_initialized {B m n p : Nat} {σ : Env} (h : Packed F B m n p σ) :
    ValidMemory F B (initialized F σ) := by
  unfold initialized
  repeat' apply Problem18IMPMatrixDot20261001.validMemory_setVar F
  all_goals first | exact h.valid | decide

theorem valid_prepared {B m n p : Nat} {σ : Env} (h : Packed F B m n p σ) (t : Nat) :
    ValidMemory F B (prepared F ((initialized F σ).setVar outputIndex t) t) := by
  unfold prepared
  repeat' apply Problem18IMPMatrixDot20261001.validMemory_setVar F
  all_goals first | exact valid_initialized F h | exact h.valid | decide

/-- The same static matrix program used by the square-algebra layer accepts
arbitrary positive rectangular dimensions under direct numeric layout checks. -/
theorem packed_loopInput {B m n p : Nat} {σ : Env} (h : Packed F B m n p σ) :
    LoopInput F B (initialized F σ) := by
  have he:=F.degree_pos
  have hmem:=h.valid.memory_word
  have hm:=h.modulus_before
  have ha:=h.left_before
  have hb:=h.right_before
  have ho:=h.output_before
  have hw:=h.work_fit
  have hmw:=h.rows_word
  have hnw:=h.inner_word
  have hpw:=h.cols_word
  have hmp:=h.output_word
  have hdeg:=h.valid.degree
  have hrows:=h.rows_eq
  have hinner:=h.inner_eq
  have hcols:=h.cols_eq
  have hex:=h.exponent
  have h1 : 1 < B := by have hh:=h.valid.arithmetic_word; have hp':=F.prime.two_le; nlinarith
  have work_bounds (i : Nat) (hi : i ≤ 2) :
      σ.vars workBase+i*F.e+F.e ≤ (σ.arrs canonical.mem).length := by nlinarith
  have left_bounds (i j : Nat) (hi : i < m) (hj : j < n) :
      σ.vars canonical.aBase+F.e*(i*n+j)+F.e ≤ σ.vars canonical.bBase :=
    (scaled_entry_bound _ _ _ _ _ _ hi hj).trans ha
  have right_bounds (i j : Nat) (hi : i < n) (hj : j < p) :
      σ.vars canonical.bBase+F.e*(i*p+j)+F.e ≤ σ.vars canonical.outBase :=
    (scaled_entry_bound _ _ _ _ _ _ hi hj).trans hb
  have out_bounds (i : Nat) (hi : i < m*p) :
      σ.vars canonical.outBase+F.e*i+F.e ≤ σ.vars workBase := by
    have hh:=Nat.mul_le_mul_left F.e (show i+1 ≤ m*p by omega)
    nlinarith
  simp only [canonical,workBase,rows,count,columns] at hmem hm ha hb ho hw hdeg hrows hinner hcols hex work_bounds left_bounds right_bounds out_bounds
  have haB : σ.vars "P18.aBase" < B := by omega
  have hbB : σ.vars "P18.bBase" < B := by omega
  have hoB : σ.vars "P18.outBase" < B := by omega
  refine ⟨valid_initialized F h,?_,?_,?_,?_,?_⟩
  · simp [initialized,outputIndex]
  · simpa [initialized,total,outputIndex,rows,columns,hrows,hcols] using hmp
  · intro t ht
    have ht' : t < m*p := by simpa [initialized,total,outputIndex,rows,columns,hrows,hcols] using ht
    have hdiv : t/p < m := (Nat.div_lt_iff_lt_mul h.cols_pos).mpr ht'
    have hmod : t%p < p := Nat.mod_lt _ h.cols_pos
    have hmt : σ.vars "P18.aBase"+F.e*((t/p)*n)<B := by
      have ht0:=left_bounds (t/p) 0 hdiv h.inner_pos
      simp only [Nat.add_zero] at ht0
      omega
    have hbt : σ.vars "P18.bBase"+F.e*(t%p)<B := by
      have hh:=right_bounds 0 (t%p) h.inner_pos hmod
      simp only [Nat.zero_mul,Nat.zero_add] at hh
      omega
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · apply Problem18IMPMatrixDot20261001.validMemory_setVar F (valid_initialized F h)
      all_goals decide
    · (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega))
    · (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega))
    · (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega))
    · (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega))
    · refine ⟨valid_prepared F h t,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl <;> (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega))
      · (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega))
      · intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl <;> (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega))
      · (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega))
      · intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl <;> (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega))
      · intro i hi
        have hi' : i < n := by simpa [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols] using hi
        have hmi:=left_bounds (t/p) i hdiv hi'
        (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega))
      · intro i hi
        have hi' : i < n := by simpa [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols] using hi
        have hvi:=right_bounds i (t%p) hi' hmod
        (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega))
      · intro i hi x hx
        have hi' : i < n := by simpa [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols] using hi
        have hmi:=left_bounds (t/p) i hdiv hi'
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl <;> (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega))
      · intro i hi x hx
        have hi' : i < n := by simpa [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols] using hi
        have hvi:=right_bounds i (t%p) hi' hmod
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl <;> (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega))
    · have hot:=out_bounds t ht'; (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega))
    · intro x hx
      have hot:=out_bounds t ht'
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl <;> (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega))
    · (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega))
  · intro t ht k hk a haddr
    have ht' : t < m*p := by simpa [initialized,total,outputIndex,rows,columns,hrows,hcols] using ht
    have hdiv : t/p < m := (Nat.div_lt_iff_lt_mul h.cols_pos).mpr ht'
    have hmod : t%p < p := Nat.mod_lt _ h.cols_pos
    have hk' : k < n := by simpa [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols] using hk
    have hmi:=left_bounds (t/p) k hdiv hk'
    have hvi:=right_bounds k (t%p) hk' hmod
    simp only [List.mem_cons,List.not_mem_nil,or_false] at haddr
    rcases haddr with rfl|rfl <;> (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega))
  · intro t ht k hk a haddr
    have ht' : t < m*p := by simpa [initialized,total,outputIndex,rows,columns,hrows,hcols] using ht
    have hdiv : t/p < m := (Nat.div_lt_iff_lt_mul h.cols_pos).mpr ht'
    have hmod : t%p < p := Nat.mod_lt _ h.cols_pos
    have hk' : k < n := by simpa [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols] using hk
    have hmi:=left_bounds (t/p) k hdiv hk'
    have hvi:=right_bounds k (t%p) hk' hmod
    simp only [List.mem_cons,List.not_mem_nil,or_false] at haddr
    rcases haddr with rfl|rfl
    all_goals constructor
    all_goals first
    | (intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
       rcases hx with rfl|rfl|rfl <;> (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega)))
    | (simp [initialized,prepared,leftAddress,rightAddress,outputAddress,Problem18IMPMatrixDot20261001.address,Env.setVar,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,baseA,baseB,count,rows,columns,workBase,canonical,Fits,Problem18IMPFieldPrimitives20261001.Disjoint,hrows,hinner,hcols,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.add_zero] <;> (simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega))

/-- Exact execution and mathematical refinement of the rectangular product. -/
theorem packed_mul_run {B m n p : Nat} {σ : Env} (h : Packed F B m n p σ) :
    ∃τ,Run B Problem18IMPMatrixProductLoop20261001.routine σ τ
        (cost F.e m n p) ∧
      ValidMemory F B τ ∧
      Problem18IMPMatrixMemory20261001.matrix F τ (σ.vars canonical.outBase) m p=
        Problem18IMPMatrixMemory20261001.matrix F σ (σ.vars canonical.aBase) m n *
          Problem18IMPMatrixMemory20261001.matrix F σ (σ.vars canonical.bBase) n p := by
  have hm:=h.valid.memory_word
  have ha:=h.left_before
  have hb:=h.right_before
  have ho:=h.output_before
  have hw:=h.work_fit
  have hA : σ.vars canonical.aBase < B := by omega
  have hB : σ.vars canonical.bBase < B := by omega
  have hO : σ.vars canonical.outBase < B := by omega
  have hW : σ.vars workBase+2*F.e < B := by nlinarith
  have hi:=packed_loopInput F h
  obtain ⟨τ,hr,hτ,_,_,_,hv⟩:=Problem18IMPMatrixProduct20261001.routine_run F
    h.valid.degree hA hB hO hW (by rw [h.rows_eq]; exact h.rows_word)
    (by rw [h.cols_eq]; exact h.cols_word) (by rw [h.rows_eq,h.cols_eq]; exact h.output_word) hi
  refine ⟨τ,?_,hτ,?_⟩
  · simpa [h.rows_eq,h.inner_eq,h.cols_eq] using hr
  · rw [h.rows_eq,h.inner_eq,h.cols_eq] at hv
    exact hv

/-- Rectangular multiplication also reconstructs the slot ABI needed by the
boundary sweep and exposes the exact register and stream frame. -/
theorem packed_mul_slots_run [Fintype K] {B Sn m n p : Nat} {WS : String} {σ : Env}
    (h : Packed F B m n p σ)
    (hS : Problem18ClaudeIMPSlots20261001.Slots F canonical WS Sn B σ)
    (hWS : WS∉scalarWrites Problem18IMPMatrixProductLoop20261001.routine) :
    ∃τ,Run B Problem18IMPMatrixProductLoop20261001.routine σ τ
        (cost F.e m n p) ∧
      Problem18ClaudeIMPSlots20261001.Slots F canonical WS Sn B τ ∧
      Problem18IMPMatrixMemory20261001.matrix F τ (σ.vars canonical.outBase) m p=
        Problem18IMPMatrixMemory20261001.matrix F σ (σ.vars canonical.aBase) m n *
          Problem18IMPMatrixMemory20261001.matrix F σ (σ.vars canonical.bBase) n p ∧
      (∀x,x∉scalarWrites Problem18IMPMatrixProductLoop20261001.routine → τ.vars x=σ.vars x) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨τ,hr,hv,hprod⟩:=packed_mul_run F h
  have hregs : ∀x,x∉scalarWrites Problem18IMPMatrixProductLoop20261001.routine →
      τ.vars x=σ.vars x := (run_frame hr).1
  have hlen:=(run_frame hr).2.2.1
  have hws:=hregs WS hWS
  have hmod:=hregs canonical.modBase (by decide)
  have hex:=hregs canonical.exp (by decide)
  have hb : Problem18ClaudeIMPSlots20261001.Base F canonical B τ := by
    refine ⟨hS.base.names,hv.degree,hv.prime,hv.arithmetic_word,hv.inverse_word,hv.memory_word,
      hv.scratch_word,?_,?_,?_,?_,hS.base.priv⟩
    · rw [hlen]; exact hS.base.scratch_fit
    · rw [hmod,hlen]; exact hS.base.modulus_fit
    · exact hv.modulus_value
    · rw [hex]; exact hS.base.exp_word
  have hs : Problem18ClaudeIMPSlots20261001.Slots F canonical WS Sn B τ := by
    apply Problem18IMPSlotsMemory20261001.slots_of_valid F hv hb hS.ws_reg
    · rw [hws,hlen]; exact hS.fit
    · rw [hmod,hws]; exact hS.modulus_apart
    · exact hS.slots_word
  refine ⟨τ,hr,hs,hprod,hregs,?_,?_⟩
  · exact (run_frame hr).2.2.2.1 (by repeat' constructor)
  · exact (run_frame hr).2.2.2.2 (by repeat' constructor)

end Mathproof.Problem18IMPRectangularProductLayout20261002
end

-- Module 886/1686: Mathproof.Meta.Problem18P34AssemblyMatrixProduct20261003
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace Mathproof.Problem18P34AssemblyMatrixProduct20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPMatrixDot20261001
open Problem18IMPMatrixProductLoop20261001 Problem18IMPMatrixProductExecution20261001
open Problem18IMPRectangularProductLayout20261002 Problem18ClaudeIMPSlots20261001
variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

/-- Rectangular multiplication with every frame needed by subsequent native
parameter routines; preserved cells include prior Gram and kernel outputs. -/
theorem run {B S m n p : Nat} {WS : String} (σ : Env)
    (h : Packed F B m n p σ) (hs : Slots F canonical WS S B σ)
    (hws : WS∉scalarWrites Problem18IMPMatrixProductLoop20261001.routine) :
    ∃τ,Run B Problem18IMPMatrixProductLoop20261001.routine σ τ (cost F.e m n p) ∧
      ValidMemory F B τ ∧ Slots F canonical WS S B τ ∧
      Problem18IMPMatrixMemory20261001.matrix F τ (σ.vars canonical.outBase) m p=
        Problem18IMPMatrixMemory20261001.matrix F σ (σ.vars canonical.aBase) m n *
          Problem18IMPMatrixMemory20261001.matrix F σ (σ.vars canonical.bBase) n p ∧
      (∀j<(σ.arrs canonical.mem).length,
        (j<σ.vars canonical.outBase ∨ σ.vars canonical.outBase+F.e*(m*p) ≤ j) →
        (j<σ.vars workBase ∨ σ.vars workBase+3*F.e ≤ j) →
        (τ.arrs canonical.mem).getD j 0=(σ.arrs canonical.mem).getD j 0) ∧
      (∀x,x∉scalarWrites Problem18IMPMatrixProductLoop20261001.routine → τ.vars x=σ.vars x) ∧
      (∀arr,(τ.arrs arr).length=(σ.arrs arr).length) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨τ,hr,hslots,hprod,hregs,hi,ho⟩:=packed_mul_slots_run F h hs hws
  obtain ⟨ξ,hξ,hvalid,_⟩:=packed_mul_run F h
  have hsame:ξ=τ:=by
    obtain ⟨k,hk,hkr⟩:=hr.bigStep
    obtain ⟨l,hl,hlr⟩:=hξ.bigStep
    exact (hlr.unique hkr).1
  subst ξ
  have hmem:=h.valid.memory_word
  have hleft:=h.left_before
  have hright:=h.right_before
  have hout:=h.output_before
  have hwork:=h.work_fit
  have he:=F.degree_pos
  refine ⟨τ,hr,hvalid,hslots,hprod,?_,hregs,(run_frame hr).2.2.1,hi,ho⟩
  intro j hj ho hw
  apply Problem18IMPMatrixProductFrame20261001.routine_memory_frame F h.valid.degree
    (by omega) (by omega) (by omega) (by nlinarith)
    (by rw [h.rows_eq];exact h.rows_word) (by rw [h.cols_eq];exact h.cols_word)
    (by rw [h.rows_eq,h.cols_eq];exact h.output_word) (packed_loopInput F h) hr j hj
  · simpa [h.rows_eq,h.cols_eq] using ho
  · exact hw

end Mathproof.Problem18P34AssemblyMatrixProduct20261003
end

-- Module 888/1686: Mathproof.Meta.Problem18P34AssemblyMatrixMemory20261003
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18P34AssemblyMatrixMemory20261003
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPresentation20261001 Problem18ClaudeIMPSlots20261001
open Lax13Proofs.Imp
variable {K : Type} [Field K] (F : FieldPresentation K)

theorem matrix_congr {m n base : Nat} (σ τ : Env)
    (h : ∀j<F.e*(m*n),(τ.arrs canonical.mem).getD (base+j) 0=(σ.arrs canonical.mem).getD (base+j) 0) :
    Problem18IMPMatrixMemory20261001.matrix F τ base m n=
      Problem18IMPMatrixMemory20261001.matrix F σ base m n := by
  funext i j
  apply congrArg (decode F)
  funext k
  have hij:=Problem18IMPMatrixMemory20261001.index_lt i j
  have hmul:=Nat.mul_le_mul_left F.e (Nat.succ_le_of_lt hij)
  have hk:=k.isLt
  change (τ.arrs canonical.mem).getD (base+F.e*(i.val*n+j.val)+k.val) 0=_
  have hi : F.e*(i.val*n+j.val)+k.val < F.e*(m*n) := by nlinarith
  simpa only [slice, Problem18IMPMatrixMemory20261001.address, Nat.add_assoc] using h (F.e*(i.val*n+j.val)+k.val) hi

theorem matrix_slot {m n s : Nat} (σ : Env) (WS : String) (i : Fin m) (j : Fin n) :
    Problem18IMPMatrixMemory20261001.matrix F σ (σ.vars WS+s*F.e) m n i j=
      val F canonical WS σ (s+i.val*n+j.val) := by
  unfold Problem18IMPMatrixMemory20261001.matrix Problem18IMPMatrixMemory20261001.address val slice
  apply congrArg (decode F)
  funext k
  congr 1
  ring

theorem transpose_data {m n s : Nat} (σ : Env) (WS : String) (A : Matrix (Fin n) (Fin m) K)
    (h : Problem18IMPMatrixMemory20261001.matrix F σ (σ.vars WS+s*F.e) m n=A.transpose) :
    ∀j:Fin m,∀i:Fin n,val F canonical WS σ (s+j.val*n+i.val)=A i j := by
  intro j i
  rw [←matrix_slot F σ WS j i,h]
  rfl

theorem val_congr {s : Nat} (σ τ : Env) (WS : String)
    (hw : τ.vars WS=σ.vars WS)
    (h : ∀i < F.e,(τ.arrs canonical.mem).getD (σ.vars WS+s*F.e+i) 0=
      (σ.arrs canonical.mem).getD (σ.vars WS+s*F.e+i) 0) :
    val F canonical WS τ s=val F canonical WS σ s := by
  unfold val
  rw [hw]
  apply congrArg (decode F)
  funext i
  exact h i.val i.isLt

theorem matrix_congr_slots {m n s : Nat} (σ τ : Env) (WS : String)
    (hw : τ.vars WS=σ.vars WS)
    (h : ∀i:Fin m,∀j:Fin n,val F canonical WS τ (s+i.val*n+j.val)=
      val F canonical WS σ (s+i.val*n+j.val)) :
    Problem18IMPMatrixMemory20261001.matrix F τ (σ.vars WS+s*F.e) m n=
      Problem18IMPMatrixMemory20261001.matrix F σ (σ.vars WS+s*F.e) m n := by
  funext i j
  rw [←hw,matrix_slot,hw,matrix_slot]
  exact h i j

end Mathproof.Problem18P34AssemblyMatrixMemory20261003
end

-- Module 890/1686: Mathproof.Meta.Problem18P34AssemblyMatrixPower20261003
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Mathproof.Problem18P34AssemblyMatrixPower20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPresentation20261001 Problem18IMPFieldPrimitives20261001
open Problem18ClaudeIMPSlots20261001 Problem18IMPMatrixPowerMap20261001
variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

/-- Runtime Frobenius powering with the full physical frames needed by the
unitary Gram pipeline. Its code contains no field-size or dimension literals. -/
theorem run {B S m n : Nat} {WS : String} (σ : Env) (h : Input F B σ)
    (hs : Slots F canonical WS S B σ)
    (hws : WS≠index) (hwc : WS∉Problem18IMPFieldCircuit20261001.callRegisters)
    (hcount : σ.vars count=m*n) :
    ∃τ,Run B routine σ τ ((stepCost F.e (σ.vars canonical.exp)+4)*(m*n)+6) ∧
      ValidMemory F B τ ∧ Slots F canonical WS S B τ ∧
      Problem18IMPMatrixMemory20261001.matrix F τ (σ.vars outputBase) m n=
        (Problem18IMPMatrixMemory20261001.matrix F σ (σ.vars inputBase) m n).map
          (fun x=>x^σ.vars canonical.exp) ∧
      (∀j < (σ.arrs canonical.mem).length,
        (j < σ.vars outputBase ∨ σ.vars outputBase+F.e*(m*n) ≤ j) →
        (τ.arrs canonical.mem).getD j 0=(σ.arrs canonical.mem).getD j 0) ∧
      Frame σ τ := by
  obtain ⟨τ,hr,ht,hi⟩:=routine_run F h
  have hbase:Base F canonical B τ:=by
    refine ⟨hs.base.names,ht.valid.degree,ht.valid.prime,ht.valid.arithmetic_word,
      ht.valid.inverse_word,ht.valid.memory_word,ht.valid.scratch_word,?_,?_,
      ht.valid.modulus_value,?_,hs.base.priv⟩
    · rw [ht.frame.2.1];exact hs.base.scratch_fit
    · rw [ht.frame.1 canonical.modBase (by decide) (by decide),ht.frame.2.1];exact hs.base.modulus_fit
    · rw [ht.frame.1 canonical.exp (by decide) (by decide)];exact hs.base.exp_word
  have hslots:Slots F canonical WS S B τ:=by
    apply Problem18IMPSlotsMemory20261001.slots_of_valid F ht.valid hbase hs.ws_reg
    · rw [ht.frame.1 WS hws hwc,ht.frame.2.1];exact hs.fit
    · rw [ht.frame.1 WS hws hwc,ht.frame.1 canonical.modBase (by decide) (by decide)]
      exact hs.modulus_apart
    · exact hs.slots_word
  refine ⟨τ,by simpa [hcount] using hr,ht.valid,hslots,?_,?_,ht.frame⟩
  · funext i j
    have hij: i.val*n+j.val < m*n:=Problem18IMPMatrixMemory20261001.index_lt i j
    have hh:=ht.values (i.val*n+j.val) (by rw [hi,hcount];exact hij)
    simpa [Problem18IMPMatrixMemory20261001.matrix,
      Problem18IMPMatrixMemory20261001.address,Matrix.map_apply] using hh
  · simpa only [hcount] using ht.memory

end Mathproof.Problem18P34AssemblyMatrixPower20261003
end

-- Module 893/1686: Mathproof.Meta.Problem18IMPFieldIO20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Mathproof.Problem18IMPFieldIO20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18IMPFieldLayout20261001 Problem18IMPFieldAddition20261001
open Problem18IMPFieldMultiplication20261001 Problem18IMPModularArithmetic20261001

structure Names where
  array : String
  base : String
  index : String
  limit : String
  value : String

def Names.Valid (r : Names) : Prop := [r.base,r.index,r.limit,r.value].Nodup

def Names.point (r : Names) : FieldNames :=
  {canonical with mem:=r.array,outBase:=r.base,i:=r.index,e:=r.limit,value:=r.value}

def readBody (r : Names) : Com :=
  .seq (.read r.value) <|
  .seq (.store r.array (address r.base r.index) (.var r.value)) <|
    .assign r.index (.add (.var r.index) (.lit 1))

def readBlock (r : Names) : Com :=
  .seq (.assign r.index (.lit 0))
    (.while (.lt (.var r.index) (.var r.limit)) (readBody r))

def readState (r : Names) (σ : Env) (xs rest : List Nat) (j : Nat) : Env :=
  {(pointState σ r.point (fun k=>xs.getD k 0) j).setVar r.value
    (if j=0 then σ.vars r.value else xs.getD (j-1) 0) with inp:=xs.drop j++rest}

def afterRead (r : Names) (σ : Env) (xs rest : List Nat) (j : Nat) : Env :=
  {(readState r σ xs rest j).setVar r.value (xs.getD j 0) with inp:=xs.drop (j+1)++rest}

theorem readState_vars (r : Names) (σ : Env) (xs rest : List Nat) (j : Nat)
    (x : String) (hi : x≠r.index) (hv : x≠r.value) :
    (readState r σ xs rest j).vars x=σ.vars x := by simp [readState,pointState,Names.point,hi,hv]

theorem readState_index (r : Names) (h : r.Valid) (σ : Env) (xs rest : List Nat) (j : Nat) :
    (readState r σ xs rest j).vars r.index=j := by
  have hh:=h
  simp only [Names.Valid,List.nodup_cons,List.mem_cons,not_or] at hh
  have hiv : r.index≠r.value:=by tauto
  simp [readState,pointState,Names.point,hiv]

theorem afterRead_next (r : Names) (h : r.Valid) (σ : Env) (xs rest : List Nat) (j : Nat) :
    ((afterRead r σ xs rest j).setArr r.array (σ.vars r.base+j) (xs.getD j 0)).setVar r.index (j+1)=
      readState r σ xs rest (j+1) := by
  have hh:=h
  simp only [Names.Valid,List.nodup_cons,List.mem_cons,not_or] at hh
  have hiv : r.index≠r.value:=by tauto
  cases σ
  simp only [afterRead,readState,pointState,Names.point,Env.setArr,Env.setVar,
    Nat.add_eq_zero_iff,one_ne_zero,and_false,if_false,Nat.add_sub_cancel]
  congr 1
  · funext x
    by_cases hi:x=r.index <;> by_cases hv:x=r.value <;> simp_all
  · funext a
    by_cases ha:a=r.array <;> simp_all [writeValues]

theorem readState_zero (r : Names) (h : r.Valid) (σ : Env) (xs rest : List Nat)
    (hin : σ.inp=xs++rest) : readState r σ xs rest 0=σ.setVar r.index 0 := by
  have hh:=h
  simp only [Names.Valid,List.nodup_cons,List.mem_cons,not_or] at hh
  have hiv : r.index≠r.value:=by tauto
  rw [readState,pointState_zero]
  cases σ
  simp only [Env.setVar,List.drop_zero,if_pos rfl] at *
  congr 1
  · funext x
    by_cases hi:x=r.index <;> by_cases hv:x=r.value <;> simp_all [Names.point]
  · exact hin.symm

/-- A concrete input block is read into a caller-provided array slice. -/
theorem readBody_run (r : Names) (h : r.Valid) {B : Nat} (σ : Env) (xs rest : List Nat)
    (hn : xs.length<B) (hl : σ.vars r.limit=xs.length)
    (hfit : σ.vars r.base+xs.length ≤ (σ.arrs r.array).length)
    (hword : (σ.arrs r.array).length<B) (hvalues : ∀v∈xs,v<B)
    (j : Nat) (hj : j<xs.length) :
    Run B (readBody r) (readState r σ xs rest j) (readState r σ xs rest (j+1)) 10 := by
  have hh:=h
  simp only [Names.Valid,List.nodup_cons,List.mem_cons,not_or] at hh
  have hbi:r.base≠r.index:=by tauto
  have hbval:r.base≠r.value:=by tauto
  have hiv:r.index≠r.value:=by tauto
  let ξ:=afterRead r σ xs rest j
  have hread : Run B (.read r.value) (readState r σ xs rest j) ξ 1 := by
    apply Run.read
    change xs.drop j++rest=xs.getD j 0::(xs.drop (j+1)++rest)
    rw [List.drop_eq_getElem_cons hj,List.getD_eq_getElem xs 0 hj]
    rfl
  have hb : ξ.vars r.base=σ.vars r.base := by simp [ξ,afterRead,readState,pointState,Names.point,hbi,hbval]
  have hi : ξ.vars r.index=j := by simp [ξ,afterRead,hiv,readState_index r h]
  have hv : ξ.vars r.value=xs.getD j 0 := by simp [ξ,afterRead]
  have hlen : (ξ.arrs r.array).length=(σ.arrs r.array).length := by
    simp [ξ,afterRead,readState,pointState_array_length]
  have hidx : σ.vars r.base+j<(σ.arrs r.array).length := by omega
  have hidxB : σ.vars r.base+j<B:=hidx.trans hword
  have heval : (address r.base r.index).evalB B ξ=some (σ.vars r.base+j) := by
    have hb' : (Expr.var r.base).evalB B ξ=some (σ.vars r.base) := by
      simpa only [hb] using evalB_var (σ:=ξ) (x:=r.base) (by rw [hb]; omega)
    have hi' : (Expr.var r.index).evalB B ξ=some j := by
      simpa only [hi] using evalB_var (σ:=ξ) (x:=r.index) (by rw [hi]; omega)
    exact evalB_bin (op:=Bop.add) hb' hi' hidxB
  have hvalB : xs.getD j 0<B := by
    rw [List.getD_eq_getElem xs 0 hj]
    exact hvalues _ (List.getElem_mem hj)
  have hval : (Expr.var r.value).evalB B ξ=some (xs.getD j 0) := by
    simpa only [hv] using evalB_var (σ:=ξ) (x:=r.value) (by rw [hv]; exact hvalB)
  have hs:=Run.store (a:=r.array) heval hval (by rw [hlen]; exact hidx)
  let η:=ξ.setArr r.array (σ.vars r.base+j) (xs.getD j 0)
  have hinc : (Expr.add (.var r.index) (.lit 1)).evalB B η=some (j+1) := by
    have hvar : (Expr.var r.index).evalB B η=some j := by
      simpa only [η,vars_setArr,hi] using evalB_var (σ:=η) (x:=r.index)
        (by change ξ.vars r.index<B; rw [hi]; omega)
    exact evalB_bin (op:=Bop.add) hvar (evalB_lit (by omega)) (by change j+1<B; omega)
  have hr:=hread.seq (hs.seq (Run.assign (x:=r.index) hinc))
  rw [afterRead_next r h] at hr
  exact hr.mono (by simp [Expr.size,address])

/-- No evaluator callback: the counted while-loop reads exactly the finite input block. -/
theorem readBlock_run (r : Names) (h : r.Valid) {B : Nat} (σ : Env) (xs rest : List Nat)
    (hin : σ.inp=xs++rest) (hn : xs.length<B) (hl : σ.vars r.limit=xs.length)
    (hfit : σ.vars r.base+xs.length ≤ (σ.arrs r.array).length)
    (hword : (σ.arrs r.array).length<B) (hvalues : ∀v∈xs,v<B) :
    Run B (readBlock r) σ (readState r σ xs rest xs.length) (20*(xs.length+1)) := by
  have hh:=h
  simp only [Names.Valid,List.nodup_cons,List.mem_cons,not_or] at hh
  have hli : r.limit≠r.index:=by tauto
  have hlv : r.limit≠r.value:=by tauto
  have hloop:=countedLoop_run (B:=B) (n:=xs.length) (cost:=10) r.index r.limit (readBody r)
    (readState r σ xs rest) (fun j _=>readState_index r h σ xs rest j)
    (fun j _=>(readState_vars r σ xs rest j r.limit hli hlv).trans hl) hn
    (fun j hj=>readBody_run r h σ xs rest hn hl hfit hword hvalues j hj)
  rw [readState_zero r h σ xs rest hin] at hloop
  have hz : (Expr.lit 0).evalB B σ=some 0:=evalB_lit (by omega)
  exact ((Run.assign (x:=r.index) hz).seq hloop).mono (by simp [Expr.size]; omega)

def writeBody (r : Names) : Com :=
  .seq (.write (.get r.array (address r.base r.index)))
    (.assign r.index (.add (.var r.index) (.lit 1)))

def writeBlock (r : Names) : Com :=
  .seq (.assign r.index (.lit 0))
    (.while (.lt (.var r.index) (.var r.limit)) (writeBody r))

def writeState (r : Names) (σ : Env) (xs : List Nat) (j : Nat) : Env :=
  {σ.setVar r.index j with out:=σ.out++xs.take j}

theorem writeState_vars (r : Names) (σ : Env) (xs : List Nat) (j : Nat)
    (x : String) (hi : x≠r.index) : (writeState r σ xs j).vars x=σ.vars x := by
  simp [writeState,hi]

theorem writeBody_run (r : Names) (h : r.Valid) {B : Nat} (σ : Env) (xs : List Nat)
    (hn : xs.length<B) (hl : σ.vars r.limit=xs.length)
    (hfit : σ.vars r.base+xs.length ≤ (σ.arrs r.array).length)
    (hword : (σ.arrs r.array).length<B) (hvalues : ∀v∈xs,v<B)
    (hsource : ∀j<xs.length,(σ.arrs r.array).getD (σ.vars r.base+j) 0=xs.getD j 0)
    (j : Nat) (hj : j<xs.length) :
    Run B (writeBody r) (writeState r σ xs j) (writeState r σ xs (j+1)) 9 := by
  have hh:=h
  simp only [Names.Valid,List.nodup_cons,List.mem_cons,not_or] at hh
  have hbi:r.base≠r.index:=by tauto
  let ξ:=writeState r σ xs j
  have hb : ξ.vars r.base=σ.vars r.base:=writeState_vars r σ xs j r.base hbi
  have hi : ξ.vars r.index=j:=by simp [ξ,writeState]
  have hidx : σ.vars r.base+j<(σ.arrs r.array).length:=by omega
  have hidxB : σ.vars r.base+j<B:=hidx.trans hword
  have haddr : (address r.base r.index).evalB B ξ=some (σ.vars r.base+j) := by
    have hb' : (Expr.var r.base).evalB B ξ=some (σ.vars r.base):=by
      simpa only [hb] using evalB_var (σ:=ξ) (x:=r.base) (by rw [hb]; omega)
    have hi' : (Expr.var r.index).evalB B ξ=some j:=by
      simpa only [hi] using evalB_var (σ:=ξ) (x:=r.index) (by rw [hi]; omega)
    exact evalB_bin (op:=Bop.add) hb' hi' hidxB
  have hvalB : xs.getD j 0<B := by
    rw [List.getD_eq_getElem xs 0 hj]
    exact hvalues _ (List.getElem_mem hj)
  have hread : (Expr.get r.array (address r.base r.index)).evalB B ξ=some (xs.getD j 0) := by
    apply evalB_get haddr _ hvalB
    have hg:=getElem_some_getD (σ.arrs r.array) (σ.vars r.base+j) hidx
    rw [hsource j hj] at hg
    exact hg
  let η:Env:={ξ with out:=ξ.out++[xs.getD j 0]}
  have hinc : (Expr.add (.var r.index) (.lit 1)).evalB B η=some (j+1) := by
    have hv : (Expr.var r.index).evalB B η=some j := by
      simpa only [η,hi] using evalB_var (σ:=η) (x:=r.index)
        (by change ξ.vars r.index<B; rw [hi]; omega)
    exact evalB_bin (op:=Bop.add) hv (evalB_lit (by omega)) (by change j+1<B; omega)
  have hr:=(Run.write hread).seq (Run.assign (x:=r.index) hinc)
  have heq : η.setVar r.index (j+1)=writeState r σ xs (j+1) := by
    have ht : xs.take j++[xs.getD j 0]=xs.take (j+1) := by
      rw [List.getD_eq_getElem xs 0 hj]
      exact List.take_concat_get' xs j hj
    cases σ
    simp only [η,ξ,writeState,Env.setVar,List.append_assoc,ht]
    congr 1
    funext x
    by_cases hx:x=r.index <;> simp [hx]
  rw [heq] at hr
  exact hr.mono (by simp [Expr.size,address])

/-- A concrete array block is written to the actual output stream. -/
theorem writeBlock_run (r : Names) (h : r.Valid) {B : Nat} (σ : Env) (xs : List Nat)
    (hn : xs.length<B) (hl : σ.vars r.limit=xs.length)
    (hfit : σ.vars r.base+xs.length ≤ (σ.arrs r.array).length)
    (hword : (σ.arrs r.array).length<B) (hvalues : ∀v∈xs,v<B)
    (hsource : ∀j<xs.length,(σ.arrs r.array).getD (σ.vars r.base+j) 0=xs.getD j 0) :
    Run B (writeBlock r) σ (writeState r σ xs xs.length) (20*(xs.length+1)) ∧
      (writeState r σ xs xs.length).out=σ.out++xs := by
  have hh:=h
  simp only [Names.Valid,List.nodup_cons,List.mem_cons,not_or] at hh
  have hli:r.limit≠r.index:=by tauto
  have hloop:=countedLoop_run (B:=B) (n:=xs.length) (cost:=9) r.index r.limit (writeBody r)
    (writeState r σ xs) (fun j _=>by simp [writeState])
    (fun j _=>(writeState_vars r σ xs j r.limit hli).trans hl) hn
    (fun j hj=>writeBody_run r h σ xs hn hl hfit hword hvalues hsource j hj)
  have hzero : writeState r σ xs 0=σ.setVar r.index 0 := by simp [writeState,Env.setVar]
  rw [hzero] at hloop
  have hz : (Expr.lit 0).evalB B σ=some 0:=evalB_lit (by omega)
  refine ⟨((Run.assign (x:=r.index) hz).seq hloop).mono ?_,?_⟩
  · simp [Expr.size]; omega
  · simp [writeState]

end Mathproof.Problem18IMPFieldIO20261001
end

-- Module 894/1686: Mathproof.Meta.Problem18IMPTensorGather20261002
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! A concrete, bounded coefficient gather loop. The six tensor orientations
use different strides in this one fixed program, not different field code. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Mathproof.Problem18IMPTensorGather20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning Lax13Proofs.Compile
open Problem18IMPFieldLayout20261001 Problem18IMPModularArithmetic20261001
open Problem18IMPFieldAddition20261001

def index : String := "P18.gather.index"
def total : String := "P18.gather.total"
def base : String := "P18.gather.base"
def degree : String := "P18.gather.degree"
def rows : String := "P18.gather.rows"
def cols : String := "P18.gather.cols"
def strideK : String := "P18.gather.strideK"
def strideI : String := "P18.gather.strideI"
def strideJ : String := "P18.gather.strideJ"
def memory : String := "P18.gather.memory"

def entryExpr : Expr := .div (.var index) (.var degree)
def planeExpr : Expr := .div entryExpr (.var cols)
def addressExpr : Expr :=
  .add (.add (.add (.add (.var base)
    (.mul (.div planeExpr (.var rows)) (.var strideK)))
    (.mul (modExpr planeExpr (.var rows)) (.var strideI)))
    (.mul (modExpr entryExpr (.var cols)) (.var strideJ)))
    (modExpr (.var index) (.var degree))

def sourceIndex (base e a b sk si sj x : Nat) : Nat :=
  base+(x/e/b/a)*sk+(x/e/b%a)*si+(x/e%b)*sj+x%e

def body : Com := .seq (.write (.get memory addressExpr))
  (.assign index (.add (.var index) (.lit 1)))
def routine : Com := .seq (.assign index (.lit 0))
  (.while (.lt (.var index) (.var total)) body)

structure Parameters where
  base : Nat
  e : Nat
  a : Nat
  b : Nat
  sk : Nat
  si : Nat
  sj : Nat

def Parameters.at (p : Parameters) (x : Nat) : Nat :=
  sourceIndex p.base p.e p.a p.b p.sk p.si p.sj x

def Parameters.loaded (p : Parameters) (σ : Env) : Prop :=
  σ.vars Problem18IMPTensorGather20261002.base=p.base ∧ σ.vars degree=p.e ∧ σ.vars rows=p.a ∧
  σ.vars cols=p.b ∧ σ.vars strideK=p.sk ∧ σ.vars strideI=p.si ∧ σ.vars strideJ=p.sj

def Parameters.bounded (p : Parameters) (B : Nat) : Prop :=
  p.base<B ∧ p.e<B ∧ p.a<B ∧ p.b<B ∧ p.sk<B ∧ p.si<B ∧ p.sj<B

/-- Every intermediate address operation is bounded, not only its result. -/
theorem addressExpr_eval {B x : Nat} (p : Parameters) (σ : Env)
    (hl : p.loaded σ) (hp : p.bounded B) (hx : σ.vars index=x)
    (hxB : x<B) (ha : p.at x<B) : addressExpr.evalB B σ=some (p.at x) := by
  obtain ⟨hb,he,hr,hc,hk,hi,hj⟩ := hl
  obtain ⟨hbB,heB,hrB,hcB,hkB,hiB,hjB⟩ := hp
  have ev (r : String) (n : Nat) (h : σ.vars r=n) (hn : n<B) :
      (Expr.var r).evalB B σ=some n := by
    simpa only [h] using (evalB_var (σ:=σ) (x:=r) (by rw [h]; exact hn))
  have ex := ev index x hx hxB
  have ee := ev degree p.e he heB
  have ec := ev cols p.b hc hcB
  have er := ev rows p.a hr hrB
  have hd : x/p.e<B := (Nat.div_le_self _ _).trans_lt hxB
  have hd' : x/p.e/p.b<B := (Nat.div_le_self _ _).trans_lt hd
  have hd'' : x/p.e/p.b/p.a<B := (Nat.div_le_self _ _).trans_lt hd'
  have ed : entryExpr.evalB B σ=some (x/p.e) := evalB_bin (op:=.div) ex ee hd
  have ed' : planeExpr.evalB B σ=some (x/p.e/p.b) := evalB_bin (op:=.div) ed ec hd'
  have ek := evalB_bin (op:=Bop.div) ed' er hd''
  have ei := modExpr_evalB ed' er
  have ej := modExpr_evalB ed ec
  have et := modExpr_evalB ex ee
  have hk' : (x/p.e/p.b/p.a)*p.sk<B := by unfold Parameters.at sourceIndex at ha; omega
  have hi' : (x/p.e/p.b%p.a)*p.si<B := by unfold Parameters.at sourceIndex at ha; omega
  have hj' : (x/p.e%p.b)*p.sj<B := by unfold Parameters.at sourceIndex at ha; omega
  have ek' := evalB_bin (op:=Bop.mul) ek (ev strideK p.sk hk hkB) hk'
  have ei' := evalB_bin (op:=Bop.mul) ei (ev strideI p.si hi hiB) hi'
  have ej' := evalB_bin (op:=Bop.mul) ej (ev strideJ p.sj hj hjB) hj'
  have ebk := evalB_bin (op:=Bop.add) (ev base p.base hb hbB) ek'
    (by change p.base+(x/p.e/p.b/p.a)*p.sk<B; unfold Parameters.at sourceIndex at ha; omega)
  have ebki := evalB_bin (op:=Bop.add) ebk ei'
    (by change p.base+(x/p.e/p.b/p.a)*p.sk+(x/p.e/p.b%p.a)*p.si<B
        unfold Parameters.at sourceIndex at ha; omega)
  have ebkij := evalB_bin (op:=Bop.add) ebki ej'
    (by change p.base+(x/p.e/p.b/p.a)*p.sk+(x/p.e/p.b%p.a)*p.si+(x/p.e%p.b)*p.sj<B
        unfold Parameters.at sourceIndex at ha; omega)
  exact evalB_bin (op:=Bop.add) ebkij et ha

def cells (p : Parameters) (σ : Env) (n : Nat) : List Nat :=
  List.ofFn fun x : Fin n => (σ.arrs memory).getD (p.at x.val) 0

def state (p : Parameters) (σ : Env) (n j : Nat) : Env :=
  {σ.setVar index j with out:=σ.out++(cells p σ n).take j}

theorem cells_getD (p : Parameters) (σ : Env) (n j : Nat) (hj : j<n) :
    (cells p σ n).getD j 0=(σ.arrs memory).getD (p.at j) 0 := by
  simp [cells,List.getD_eq_getElem?_getD,hj]

theorem state_loaded (p : Parameters) (σ : Env) (n j : Nat) (h : p.loaded σ) :
    p.loaded (state p σ n j) := by
  simpa [Parameters.loaded,state,base,degree,rows,cols,strideK,strideI,strideJ,index] using h

/-- One literal read/write/increment step. No supplied evaluator is called. -/
theorem body_run {B n j : Nat} (p : Parameters) (σ : Env)
    (hl : p.loaded σ) (hp : p.bounded B) (hn : n<B)
    (hfit : ∀x<n,p.at x<(σ.arrs memory).length)
    (hword : (σ.arrs memory).length<B)
    (hv : ∀x<(σ.arrs memory).length,(σ.arrs memory).getD x 0<B)
    (hj : j<n) : Run B body (state p σ n j) (state p σ n (j+1)) 200 := by
  let ξ := state p σ n j
  have hi : ξ.vars index=j := by simp [ξ,state]
  have ha := addressExpr_eval p ξ (state_loaded p σ n j hl) hp hi (hj.trans hn)
    ((hfit j hj).trans hword)
  have hr : (Expr.get memory addressExpr).evalB B ξ=
      some ((cells p σ n).getD j 0) := by
    rw [cells_getD p σ n j hj]
    exact evalB_get ha (getElem_some_getD _ _ (hfit j hj)) (hv _ (hfit j hj))
  let η : Env := {ξ with out:=ξ.out++[(cells p σ n).getD j 0]}
  have hinc : (Expr.add (.var index) (.lit 1)).evalB B η=some (j+1) := by
    have ex : (Expr.var index).evalB B η=some j := by
      simpa only [η,hi] using (evalB_var (σ:=η) (x:=index) (by change ξ.vars index<B; rw [hi]; omega))
    exact evalB_bin (op:=.add) ex (evalB_lit (by omega)) (by change j+1<B; omega)
  have ht : (cells p σ n).take j++[(cells p σ n).getD j 0]=(cells p σ n).take (j+1) := by
    have hj' : j<(cells p σ n).length := by simpa [cells] using hj
    rw [List.getD_eq_getElem _ 0 hj']
    exact List.take_concat_get' _ j hj'
  have heq : η.setVar index (j+1)=state p σ n (j+1) := by
    cases σ
    simp only [η,ξ,state,Env.setVar,List.append_assoc,ht]
    congr 1
    funext x
    by_cases hx : x=index <;> simp [hx]
  have hh := (Run.write hr).seq (Run.assign (x:=index) hinc)
  rw [heq] at hh
  exact hh.mono (by simp [body,Expr.size,addressExpr,entryExpr,planeExpr,modExpr])

/-- Fixed finite code; polynomially many actual steps in the number of cells.
The input stream and all arrays are preserved exactly. -/
theorem routine_run {B n : Nat} (p : Parameters) (σ : Env)
    (hl : p.loaded σ) (hp : p.bounded B) (hn : n<B) (hN : σ.vars total=n)
    (hfit : ∀x<n,p.at x<(σ.arrs memory).length)
    (hword : (σ.arrs memory).length<B)
    (hv : ∀x<(σ.arrs memory).length,(σ.arrs memory).getD x 0<B) :
    Run B routine σ (state p σ n n) (210*(n+1)) ∧
    (state p σ n n).out=σ.out++cells p σ n ∧
    (state p σ n n).inp=σ.inp ∧ (state p σ n n).arrs=σ.arrs := by
  have hh := countedLoop_run (B:=B) (n:=n) (cost:=200) index total body (state p σ n)
    (by intro j _; simp [state])
    (by intro j _; simpa [state,total,index] using hN) hn
    (fun j hj=>body_run p σ hl hp hn hfit hword hv hj)
  have hz : state p σ n 0=σ.setVar index 0 := by simp [state,Env.setVar]
  rw [hz] at hh
  refine ⟨((Run.assign (x:=index) (evalB_lit (by omega))).seq hh).mono ?_,?_,rfl,rfl⟩
  · simp only [Expr.size]; omega
  · simp [state,cells]

/-- A literal finite layout accepted by the existing IMP-to-RAM compiler. -/
def layout : Lax13Proofs.Compile.Layout :=
  ⟨[index,total,base,degree,rows,cols,strideK,strideI,strideJ],[memory],64⟩

end Mathproof.Problem18IMPTensorGather20261002
end

-- Module 895/1686: Mathproof.Meta.Problem18TensorGatherRefinement20261002
section
/-! Six concrete stride configurations, with exact serialized-tensor semantics
for the bounded gather program. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Mathproof.Problem18TensorGatherRefinement20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18IMPTensorGather20261002 Problem18EncodedTensorSort20261001
open Problem18TensorSorting20261001 Problem18AllFormatRoot20260930
open Problem18OrthogonalAssembly (RectTensor)

def strides (o : Order) (a b e : Nat) : Nat × Nat × Nat :=
  match o with
  | .abc => (a*b*e,b*e,e)
  | .acb => (e,b*e,a*b*e)
  | .bac => (a*b*e,e,b*e)
  | .bca => (b*e,e,a*b*e)
  | .cab => (e,a*b*e,b*e)
  | .cba => (b*e,a*b*e,e)

def parameters (base : Nat) (o : Order) (a b c e : Nat) : Parameters :=
  let s:=shape o a b c
  let t:=strides o a b e
  ⟨base,e,s.1,s.2.1,t.1,t.2.1,t.2.2⟩

/-- All stride and dimension registers fit whenever the occupied buffer does.
The caller need not prove seven unrelated arithmetic side conditions. -/
theorem parameters_bounded {B base a b c e : Nat} (o : Order)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (he : 0<e)
    (hB : base+a*b*c*e<B) : (parameters base o a b c e).bounded B := by
  have hN : a*b*c*e<B := by omega
  have hbB : base<B := by omega
  have hbe : b*e≤a*b*c*e := by
    simpa [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using
      Nat.le_mul_of_pos_left (b*e) (Nat.mul_pos ha hc)
  have habe : a*b*e≤a*b*c*e := by
    simpa [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using
      Nat.le_mul_of_pos_left (a*b*e) hc
  have heN : e≤a*b*c*e := Nat.le_mul_of_pos_left e (Nat.mul_pos (Nat.mul_pos ha hb) hc)
  have haN : a≤a*b*c*e := by
    simpa [Nat.mul_assoc] using Nat.le_mul_of_pos_right a (Nat.mul_pos (Nat.mul_pos hb hc) he)
  have hbN : b≤a*b*c*e := by
    simpa [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using
      Nat.le_mul_of_pos_left b (Nat.mul_pos (Nat.mul_pos ha hc) he)
  have hcN : c≤a*b*c*e := by
    simpa [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using
      Nat.le_mul_of_pos_left c (Nat.mul_pos (Nat.mul_pos ha hb) he)
  cases o <;> simp only [Parameters.bounded,parameters,strides,shape] <;>
    exact ⟨hbB,heN.trans_lt hN,by omega,by omega,by omega,by omega,by omega⟩

theorem offset_div {a b e : Nat} (he : 0<e) (k i j : Nat) (t : Fin e) :
    offset a b e k i j t.val/e=(k*a+i)*b+j := by
  unfold offset
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ he, Nat.div_eq_of_lt t.isLt]
  simp

theorem parameters_at_entry (base : Nat) (o : Order) (a b c e : Nat)
    (k : Fin (shape o a b c).2.2) (i : Fin (shape o a b c).1)
    (j : Fin (shape o a b c).2.1) (t : Fin e) :
    (parameters base o a b c e).at
      (offset (shape o a b c).1 (shape o a b c).2.1 e k.val i.val j.val t.val) =
    base+offset a b e (originalIndex o k i j).1.val
      (originalIndex o k i j).2.1.val (originalIndex o k i j).2.2.val t.val := by
  have he : 0<e := Nat.zero_lt_of_lt t.isLt
  have ha : 0<(shape o a b c).1 := Nat.zero_lt_of_lt i.isLt
  have hb : 0<(shape o a b c).2.1 := Nat.zero_lt_of_lt j.isLt
  have hd := offset_div (a:=(shape o a b c).1) (b:=(shape o a b c).2.1) he k.val i.val j.val t
  have hd' : ((k.val*(shape o a b c).1+i.val)*(shape o a b c).2.1+j.val)/
      (shape o a b c).2.1=k.val*(shape o a b c).1+i.val := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ hb,Nat.div_eq_of_lt j.isLt]; simp
  have hd'' : (k.val*(shape o a b c).1+i.val)/(shape o a b c).1=k.val := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ ha,Nat.div_eq_of_lt i.isLt]; simp
  have ht : offset (shape o a b c).1 (shape o a b c).2.1 e k.val i.val j.val t.val%e=t.val :=
    Nat.mul_add_mod_of_lt t.isLt
  have hj : ((k.val*(shape o a b c).1+i.val)*(shape o a b c).2.1+j.val)%
      (shape o a b c).2.1=j.val := Nat.mul_add_mod_of_lt j.isLt
  have hi : (k.val*(shape o a b c).1+i.val)%(shape o a b c).1=i.val :=
    Nat.mul_add_mod_of_lt i.isLt
  simp only [Parameters.at,parameters,sourceIndex,hd,hd',hd'',ht,hj,hi]
  cases o <;> simp [strides,originalIndex,offset] <;> ring

/-- Every flat output position has a bounded tensor-coordinate decomposition. -/
theorem offset_surjective {a b c e x : Nat}
    (ha : 0<a) (hb : 0<b) (he : 0<e) (hx : x<a*b*c*e) :
    ∃ (k : Fin c) (i : Fin a) (j : Fin b) (t : Fin e),
      offset a b e k.val i.val j.val t.val=x := by
  have hx' : x/e<c*a*b := by
    apply (Nat.div_lt_iff_lt_mul he).mpr
    simpa [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using hx
  have hx'' : x/e/b<c*a := (Nat.div_lt_iff_lt_mul hb).mpr hx'
  have hx''' : x/e/b/a<c := (Nat.div_lt_iff_lt_mul ha).mpr hx''
  refine ⟨⟨_,hx'''⟩,⟨_,Nat.mod_lt (x/e/b) ha⟩,⟨_,Nat.mod_lt (x/e) hb⟩,
    ⟨_,Nat.mod_lt x he⟩,?_⟩
  simp only [offset,Nat.div_add_mod']

theorem parameters_at_lt (base : Nat) (o : Order) {a b c e : Nat}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (he : 0<e) {x : Nat} (hx : x<a*b*c*e) :
    (parameters base o a b c e).at x<base+a*b*c*e := by
  obtain ⟨ha',hb',_⟩ := shape_positive o ha hb hc
  have hx' : x<(shape o a b c).1*(shape o a b c).2.1*(shape o a b c).2.2*e := by
    rwa [shape_product]
  obtain ⟨k,i,j,t,rfl⟩ := offset_surjective ha' hb' he hx'
  rw [parameters_at_entry]
  have h := offset_lt (originalIndex o k i j).1 (originalIndex o k i j).2.1
    (originalIndex o k i j).2.2 t
  have h' : offset a b e (originalIndex o k i j).1.val
      (originalIndex o k i j).2.1.val (originalIndex o k i j).2.2.val t.val<a*b*c*e := by
    simpa [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using h
  omega

theorem tensorCoordinates_length {K : Type} [Field K] (F : FieldPresentation K)
    {a b c : Nat} (A : RectTensor a b c K) :
    (tensorCoordinates F A).length=a*b*c*F.e := by
  simp [tensorCoordinates,List.length_flatMap,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm]

/-- The loop's concrete output list is exactly the literal serialization of
the sorted tensor, for every field presentation and all six orientations. -/
theorem cells_tensorCoordinates {K : Type} [Field K] (F : FieldPresentation K)
    (σ : Env) (base : Nat) (o : Order) {a b c : Nat}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (A : RectTensor a b c K)
    (hmem : ∀x<a*b*c*F.e,(σ.arrs memory).getD (base+x) 0=(tensorCoordinates F A).getD x 0) :
    cells (parameters base o a b c F.e) σ (a*b*c*F.e)=tensorCoordinates F (tensorEquiv o A) := by
  apply List.ext_getElem
  · simp [cells,tensorCoordinates_length,shape_product]
  · intro x hx hy
    have hx' : x<a*b*c*F.e := by simpa [cells] using hx
    have hx'' : x<(shape o a b c).1*(shape o a b c).2.1*(shape o a b c).2.2*F.e := by
      rwa [shape_product]
    obtain ⟨ha',hb',_⟩ := shape_positive o ha hb hc
    obtain ⟨k,i,j,t,heq⟩ := offset_surjective ha' hb' F.degree_pos hx''
    rw [←List.getD_eq_getElem _ 0 hx,←List.getD_eq_getElem _ 0 hy]
    rw [cells_getD _ _ _ _ hx',←heq,parameters_at_entry]
    have h := offset_lt (originalIndex o k i j).1 (originalIndex o k i j).2.1
      (originalIndex o k i j).2.2 t
    rw [hmem _ (by simpa [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using h)]
    rw [tensorCoordinates_getD,tensorCoordinates_getD,tensorEquiv_apply]

end Mathproof.Problem18TensorGatherRefinement20261002
end

-- Module 897/1686: Mathproof.Meta.Problem18IMPTensorGatherStore20261002
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! A concrete memory-to-memory form of the six-way tensor gather.  The
source tensor lives in the gather buffer and the canonicalized coefficient
stream is installed directly in the field workspace consumed by the matrix
routines. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace Mathproof.Problem18IMPTensorGatherStore20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18IMPFieldLayout20261001 Problem18IMPFieldAddition20261001
open Problem18IMPModularArithmetic20261001
open Problem18IMPTensorGather20261002

def dest : String := "P18.gather.dest"
def names : FieldNames := { canonical with i := index, outBase := dest }

def body : Com := .seq
  (.store canonical.mem (.add (.var dest) (.var index))
    (.get memory addressExpr))
  (.assign index (.add (.var index) (.lit 1)))

def routine : Com := .seq (.assign index (.lit 0))
  (.while (.lt (.var index) (.var total)) body)

def value (p : Parameters) (σ : Env) (j : Nat) : Nat :=
  (σ.arrs memory).getD (p.at j) 0

def state (p : Parameters) (σ : Env) (j : Nat) : Env :=
  pointState σ names (value p σ) j

theorem state_loaded (p : Parameters) (σ : Env) (j : Nat)
    (h : p.loaded σ) : p.loaded (state p σ j) := by
  simpa [Parameters.loaded,state,pointState,names,base,degree,rows,cols,
    strideK,strideI,strideJ,index] using h

theorem source_array (p : Parameters) (σ : Env) (j : Nat) :
    (state p σ j).arrs memory=σ.arrs memory := by
  simp [state,pointState,names,memory,Problem18IMPFieldLayout20261001.canonical]

theorem body_run {B n j : Nat} (p : Parameters) (σ : Env)
    (hl : p.loaded σ) (hp : p.bounded B) (hn : n<B)
    (hdest : σ.vars dest+n≤(σ.arrs canonical.mem).length)
    (hsource : ∀x<n,p.at x<(σ.arrs memory).length)
    (hsourceWord : (σ.arrs memory).length<B)
    (hdestWord : (σ.arrs canonical.mem).length<B)
    (hvalues : ∀x<(σ.arrs memory).length,(σ.arrs memory).getD x 0<B)
    (hj : j<n) :
    Run B body (state p σ j) (state p σ (j+1)) 200 := by
  let ξ:=state p σ j
  have hi : ξ.vars index=j := by simp [ξ,state,pointState,names]
  have ho : ξ.vars dest=σ.vars dest := by
    simp [ξ,state,pointState,names,dest,index]
  have hsrcArr : ξ.arrs memory=σ.arrs memory := source_array p σ j
  have haddr:=addressExpr_eval p ξ (state_loaded p σ j hl) hp hi
    (hj.trans hn) ((hsource j hj).trans hsourceWord)
  have hget : (Expr.get memory addressExpr).evalB B ξ=some (value p σ j) := by
    unfold value
    apply evalB_get haddr
    · rw [hsrcArr]
      exact getElem_some_getD _ _ (hsource j hj)
    · exact hvalues _ (hsource j hj)
  have hdi : σ.vars dest+j<(σ.arrs canonical.mem).length := by omega
  have hdb : σ.vars dest+j<B := hdi.trans hdestWord
  have hde : (Expr.add (.var dest) (.var index)).evalB B ξ=
      some (σ.vars dest+j) := by
    exact evalB_bin (op:=Bop.add)
      (by simpa only [ho] using
        (evalB_var (σ:=ξ) (x:=dest) (by rw [ho]; omega)))
      (by simpa only [hi] using
        (evalB_var (σ:=ξ) (x:=index) (by rw [hi]; omega))) hdb
  have hs:=Run.store (a:=canonical.mem) hde hget (by
    change σ.vars dest+j<(ξ.arrs canonical.mem).length
    simp [ξ,state,pointState,names,writeValues_length,hdi])
  have einc : (Expr.add (.var index) (.lit 1)).evalB B
      (ξ.setArr canonical.mem (σ.vars dest+j) (value p σ j))=some (j+1) := by
    apply evalB_bin (op:=Bop.add)
    · simpa only [vars_setArr,hi] using
        (evalB_var (σ:=ξ.setArr canonical.mem (σ.vars dest+j) (value p σ j))
          (x:=index) (by change ξ.vars index<B; rw [hi]; omega))
    · exact evalB_lit (by omega)
    · change j+1<B; omega
  have hr:=hs.seq (Run.assign (x:=index) einc)
  have heq : ((ξ.setArr canonical.mem (σ.vars dest+j) (value p σ j)).setVar index (j+1))=
      state p σ (j+1) := pointState_next σ names (value p σ) j
  rw [heq] at hr
  exact hr.mono (by simp [body,Expr.size,addressExpr,entryExpr,planeExpr,modExpr])

/-- The fixed loop copies the gathered coefficient stream into canonical
matrix memory.  Source memory, streams, and every noncanonical array are
preserved exactly. -/
theorem routine_run {B n : Nat} (p : Parameters) (σ : Env)
    (hl : p.loaded σ) (hp : p.bounded B) (hn : n<B)
    (hN : σ.vars total=n)
    (hdest : σ.vars dest+n≤(σ.arrs canonical.mem).length)
    (hsource : ∀x<n,p.at x<(σ.arrs memory).length)
    (hsourceWord : (σ.arrs memory).length<B)
    (hdestWord : (σ.arrs canonical.mem).length<B)
    (hvalues : ∀x<(σ.arrs memory).length,(σ.arrs memory).getD x 0<B) :
    Run B routine σ (state p σ n) (210*(n+1)) ∧
    (∀j<n,((state p σ n).arrs canonical.mem).getD (σ.vars dest+j) 0=value p σ j) ∧
    (state p σ n).arrs memory=σ.arrs memory ∧
    (∀a,a≠canonical.mem→(state p σ n).arrs a=σ.arrs a) ∧
    (state p σ n).inp=σ.inp ∧ (state p σ n).out=σ.out := by
  have hr:=countedLoop_run (B:=B) (n:=n) (cost:=200) index total body
    (state p σ)
    (by intro j _; simp [state,pointState,names])
    (by intro j _; simpa [state,pointState,names,total,index] using hN) hn
    (fun j hj=>body_run p σ hl hp hn hdest hsource hsourceWord hdestWord hvalues hj)
  have hz : state p σ 0=σ.setVar index 0 := pointState_zero σ names (value p σ)
  rw [hz] at hr
  refine ⟨((Run.assign (x:=index) (evalB_lit (by omega))).seq hr).mono ?_,?_,
    source_array p σ n,?_,rfl,rfl⟩
  · simp only [Expr.size]; omega
  · intro j hj
    change (writeValues (σ.arrs canonical.mem) (σ.vars dest) (value p σ) n).getD
      (σ.vars dest+j) 0=value p σ j
    rw [writeValues_inside _ _ _ _ _ hdest hj]
  · intro a ha
    simp [state,pointState,names,ha]

end Mathproof.Problem18IMPTensorGatherStore20261002
end

-- Module 898/1686: Mathproof.Meta.Problem18IMPTensorGatherStoreMatrix20261002
section
/-! Semantic refinement for the concrete memory-to-memory tensor gather. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace Mathproof.Problem18IMPTensorGatherStoreMatrix20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPresentation20261001
open Problem18IMPTensorGather20261002 Problem18TensorGatherRefinement20261002
open Problem18IMPTensorGatherStore20261002
open Problem18EncodedTensorSort20261001 Problem18TensorSorting20261001
open Problem18DimensionOneBoundary20260930

variable {K : Type} [Field K] (F : FieldPresentation K)

theorem tensor_gather_store_run {B a b c : Nat} (σ : Env) (sourceBase targetBase : Nat)
    (o : Order) (ha : 0<a) (hb : 0<b) (hc : 0<c) (A : RectTensor a b c K)
    (hl : (parameters sourceBase o a b c F.e).loaded σ)
    (hp : (parameters sourceBase o a b c F.e).bounded B)
    (hn : a*b*c*F.e<B) (hN : σ.vars total=a*b*c*F.e)
    (htarget : σ.vars dest=targetBase)
    (hdest : targetBase+a*b*c*F.e≤(σ.arrs canonical.mem).length)
    (hfit : sourceBase+a*b*c*F.e≤(σ.arrs memory).length)
    (hsourceWord : (σ.arrs memory).length<B)
    (hdestWord : (σ.arrs canonical.mem).length<B)
    (hv : ∀x<(σ.arrs memory).length,(σ.arrs memory).getD x 0<B)
    (hmem : ∀x<a*b*c*F.e,
      (σ.arrs memory).getD (sourceBase+x) 0=(tensorCoordinates F A).getD x 0) :
    ∃τ,Run B Problem18IMPTensorGatherStore20261002.routine σ τ (210*(a*b*c*F.e+1)) ∧
      (∀j<a*b*c*F.e,
        (τ.arrs canonical.mem).getD (targetBase+j) 0=
          (tensorCoordinates F (tensorEquiv o A)).getD j 0) ∧
      τ.arrs memory=σ.arrs memory ∧
      (∀x,x≠canonical.mem→τ.arrs x=σ.arrs x) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  let p:=parameters sourceBase o a b c F.e
  obtain ⟨hr,hcells,hsource,hother,hi,ho⟩:=
    Problem18IMPTensorGatherStore20261002.routine_run p σ hl hp hn hN
      (by rw [htarget]; exact hdest)
      (fun x hx=>(parameters_at_lt sourceBase o ha hb hc F.degree_pos hx).trans_le hfit)
      hsourceWord hdestWord hv
  refine ⟨_,hr,?_,hsource,hother,hi,ho⟩
  have hcoords:=cells_tensorCoordinates F σ sourceBase o ha hb hc A hmem
  intro j hj
  rw [←htarget,hcells j hj]
  unfold value
  rw [←cells_getD p σ (a*b*c*F.e) j hj,hcoords]

theorem matrix_eq_matrixOf {b c base : Nat} (σ : Env) (A : RectTensor 1 b c K)
    (hmem : ∀x<1*b*c*F.e,
      (σ.arrs canonical.mem).getD (base+x) 0=(tensorCoordinates F A).getD x 0) :
    Problem18IMPMatrixMemory20261001.matrix F σ base c b=matrixOf A := by
  funext i j
  unfold Problem18IMPMatrixMemory20261001.matrix matrixOf
  rw [←decode_coordinates F (A i (0,j))]
  apply congrArg (decode F)
  funext t
  change (σ.arrs canonical.mem).getD
      (base+F.e*(i.val*b+j.val)+t.val) 0=(F.coordinate (A i (0,j)) t).val
  have hoff:=offset_lt i (0 : Fin 1) j t
  have hx : F.e*(i.val*b+j.val)+t.val<1*b*c*F.e := by
    simpa [offset,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using hoff
  rw [Nat.add_assoc,hmem _ hx]
  convert tensorCoordinates_getD F A i (0 : Fin 1) j t using 1 <;>
    simp [offset] <;> ring

end Mathproof.Problem18IMPTensorGatherStoreMatrix20261002
end

-- Module 914/1686: Mathproof.Meta.Problem18IMPBoundarySizeExpressions20261002
section
namespace Mathproof.Problem18IMPBoundarySizeExpressions20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18ClaudeIMPSlots20261001 Problem18BoundedEncoding20260930

/-- Fixed arithmetic syntax for the dimension-dependent buffer layout. Every
instance is chosen before the input field or matrix is supplied. -/
inductive SizeExpr where
  | lit : Nat→SizeExpr
  | dim : SizeExpr
  | degree : SizeExpr
  | add : SizeExpr→SizeExpr→SizeExpr
  | mul : SizeExpr→SizeExpr→SizeExpr

def value : SizeExpr→Nat→Nat→Nat
  | .lit c,_,_=>c
  | .dim,n,_=>n
  | .degree,_,e=>e
  | .add a b,n,e=>value a n e+value b n e
  | .mul a b,n,e=>value a n e*value b n e

def majorant : SizeExpr→Nat→Nat→Nat
  | .lit c,_,_=>c+1
  | .dim,n,_=>n+1
  | .degree,_,e=>e+1
  | .add a b,n,e=>majorant a n e+majorant b n e
  | .mul a b,n,e=>majorant a n e*majorant b n e

def expression (dimName degreeName : String) : SizeExpr→Expr
  | .lit c=>.lit c
  | .dim=>.var dimName
  | .degree=>.var degreeName
  | .add a b=>.bin .add (expression dimName degreeName a) (expression dimName degreeName b)
  | .mul a b=>.bin .mul (expression dimName degreeName a) (expression dimName degreeName b)

theorem majorant_pos (s : SizeExpr) (n e : Nat) : 0< majorant s n e := by
  induction s with
  | lit c=>simp [majorant]
  | dim=>simp [majorant]
  | degree=>simp [majorant]
  | add a b ha hb=>simpa only [majorant] using Nat.add_pos_left ha _
  | mul a b ha hb=>exact Nat.mul_pos ha hb

theorem value_lt_majorant (s : SizeExpr) (n e : Nat) : value s n e< majorant s n e := by
  induction s with
  | lit c=>simp [value,majorant]
  | dim=>simp [value,majorant]
  | degree=>simp [value,majorant]
  | add a b ha hb=>simp only [value,majorant];omega
  | mul a b ha hb=>
    simp only [value,majorant]
    exact (Nat.mul_le_mul_left _ (Nat.le_of_lt hb)).trans_lt
      (Nat.mul_lt_mul_of_pos_right ha (majorant_pos b n e))

/-- Literal bounded arithmetic evaluation, including every intermediate value.
This is a proof about the actual Expr interpreter, not an assumed evaluator. -/
theorem expression_eval (s : SizeExpr) (dimName degreeName : String)
    {B n e : Nat} {σ : Env} (hn : σ.vars dimName=n) (he : σ.vars degreeName=e)
    (hb : majorant s n e<B) :
    (expression dimName degreeName s).evalB B σ=some (value s n e) := by
  induction s with
  | lit c=>exact evalB_lit (by simpa only [majorant] using (Nat.lt_trans (Nat.lt_succ_self c) hb))
  | dim=>simpa only [expression,value,hn] using evalB_var (B:=B) (σ:=σ) (x:=dimName) (by rw [hn];simpa only [majorant,value] using (value_lt_majorant SizeExpr.dim n e).trans hb)
  | degree=>simpa only [expression,value,he] using evalB_var (B:=B) (σ:=σ) (x:=degreeName) (by rw [he];simpa only [majorant,value] using (value_lt_majorant SizeExpr.degree n e).trans hb)
  | add a b ha hc=>
    have hab : majorant a n e<B := by simp only [majorant] at hb;omega
    have hcb : majorant b n e<B := by simp only [majorant] at hb;omega
    exact evalB_bin (ha hab) (hc hcb) ((value_lt_majorant (.add a b) n e).trans hb)
  | mul a b ha hc=>
    have hpa:=majorant_pos a n e
    have hpc:=majorant_pos b n e
    have hab : majorant a n e<B := (Nat.le_mul_of_pos_right _ hpc).trans_lt hb
    have hcb : majorant b n e<B := (Nat.le_mul_of_pos_left _ hpa).trans_lt hb
    exact evalB_bin (ha hab) (hc hcb) ((value_lt_majorant (.mul a b) n e).trans hb)

theorem expression_noVar (s : SizeExpr) (dn en x : String) (hd : dn≠x) (he : en≠x) :
    NoVar x (expression dn en s) := by
  induction s with
  | lit c=>trivial
  | dim=>exact hd
  | degree=>exact he
  | add a b ha hb=>exact ⟨ha,hb⟩
  | mul a b ha hb=>exact ⟨ha,hb⟩

/-- Reuse the certified natural-polynomial resource theorem for the fixed
metadata expressions; no arbitrary-format generator is run by the machine. -/
def boundPolynomial : SizeExpr→PolyExpr Bool Nat
  | .lit c=>.const (c+1)
  | .dim=>.add (.var false) (.const 1)
  | .degree=>.add (.var true) (.const 1)
  | .add a b=>.add (boundPolynomial a) (boundPolynomial b)
  | .mul a b=>.mul (boundPolynomial a) (boundPolynomial b)

theorem majorant_polynomial (s : SizeExpr) (n e : Nat) :
    majorant s n e=(boundPolynomial s).eval (fun b=>if b then e else n) := by
  induction s <;> simp_all [majorant,boundPolynomial,PolyExpr.eval]

theorem word_polynomial_bound (s : SizeExpr) (n e : Nat) :
    majorant s n e ≤ (boundPolynomial s).eval (fun _=>1)*(n+e+1)^(boundPolynomial s).degree := by
  rw [majorant_polynomial]
  apply Problem18BoundedMedianReduction20261001.nat_expression_bound
  · omega
  · intro b
    cases b <;> simp <;> omega

end Mathproof.Problem18IMPBoundarySizeExpressions20261002
end

-- Module 915/1686: Mathproof.Meta.Problem18IMPAssignments20261002
section
set_option autoImplicit false
namespace Mathproof.Problem18IMPAssignments20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18ClaudeIMPSlots20261001

/-- A literal static assignment list, terminated by one skip instruction. -/
def program : List (String × Expr) → Com
  | [] => .skip
  | (x,e)::xs => .seq (.assign x e) (program xs)

def cost : List (String × Expr) → ℕ
  | [] => 1
  | (_,e)::xs => 1+e.size+cost xs

/-- The specified original-environment values, installed in list order. -/
def applyValues (xs : List (String × Expr)) (v : Expr→ℕ) (σ : Env) : Env :=
  xs.foldl (fun τ p=>τ.setVar p.1 (v p.2)) σ

/-- Sufficient read independence; destinations need not be distinct. -/
def Independent (xs : List (String × Expr)) : Prop :=
  ∀p∈xs,∀q∈xs,NoVar p.1 q.2

@[simp] theorem applyValues_nil (v : Expr→ℕ) (σ : Env) : applyValues [] v σ=σ := rfl
@[simp] theorem applyValues_cons (p : String × Expr) (xs : List (String × Expr))
    (v : Expr→ℕ) (σ : Env) :
    applyValues (p::xs) v σ=applyValues xs v (σ.setVar p.1 (v p.2)) := rfl

/-- Every RHS is evaluated on the original state. Independence makes these
same evaluations valid at each actual sequential assignment. -/
theorem run_assignments {B : ℕ} (xs : List (String × Expr)) (v : Expr→ℕ) (σ : Env)
    (heval : ∀p∈xs,p.2.evalB B σ=some (v p.2)) (hfree : Independent xs) :
    Run B (program xs) σ (applyValues xs v σ) (cost xs) := by
  induction xs generalizing σ with
  | nil => exact Run.skip
  | cons p xs ih =>
    have hh:=heval p (by simp)
    have ht:∀a∈xs,a.2.evalB B (σ.setVar p.1 (v p.2))=some (v a.2):=by
      intro a ha
      rw [evalB_setVar_noVar a.2 (hfree p (by simp) a (by simp [ha]))]
      exact heval a (by simp [ha])
    have htail:Independent xs:=by
      intro a ha b hb
      exact hfree a (by simp [ha]) b (by simp [hb])
    exact (Run.assign hh).seq (ih _ ht htail)

theorem applyValues_vars (xs : List (String × Expr)) (v : Expr→ℕ) (σ : Env)
    (x : String) (hx : x∉xs.map Prod.fst) : (applyValues xs v σ).vars x=σ.vars x := by
  induction xs generalizing σ with
  | nil => rfl
  | cons p xs ih =>
    have hp:x≠p.1:=by simp only [List.map_cons,List.mem_cons,not_or] at hx; exact hx.1
    have ht:x∉xs.map Prod.fst:=by simp only [List.map_cons,List.mem_cons,not_or] at hx; exact hx.2
    rw [applyValues_cons,ih _ ht,vars_setVar,if_neg hp]

@[simp] theorem applyValues_arrs (xs : List (String × Expr)) (v : Expr→ℕ) (σ : Env) :
    (applyValues xs v σ).arrs=σ.arrs := by
  induction xs generalizing σ with
  | nil => rfl
  | cons p xs ih => rw [applyValues_cons,ih,arrs_setVar]

@[simp] theorem applyValues_inp (xs : List (String × Expr)) (v : Expr→ℕ) (σ : Env) :
    (applyValues xs v σ).inp=σ.inp := by
  induction xs generalizing σ with
  | nil => rfl
  | cons p xs ih => rw [applyValues_cons,ih,inp_setVar]

@[simp] theorem applyValues_out (xs : List (String × Expr)) (v : Expr→ℕ) (σ : Env) :
    (applyValues xs v σ).out=σ.out := by
  induction xs generalizing σ with
  | nil => rfl
  | cons p xs ih => rw [applyValues_cons,ih,out_setVar]

end Mathproof.Problem18IMPAssignments20261002
end

-- Module 916/1686: Mathproof.Meta.Problem18IMPBoundaryInstall20261002
section
namespace Mathproof.Problem18IMPBoundaryInstall20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18IMPBoundarySizeExpressions20261002 Problem18IMPAssignments20261002

abbrev Entry := String×SizeExpr
def commands (dn en : String) (xs : List Entry) : List (String×Expr) :=
  xs.map (fun p=>(p.1,expression dn en p.2))
def program (dn en : String) (xs : List Entry) : Com :=
  Problem18IMPAssignments20261002.program (commands dn en xs)
def configured (xs : List Entry) (n e : Nat) (σ : Env) : Env :=
  xs.foldl (fun τ p=>τ.setVar p.1 (value p.2 n e)) σ

/-- Actual installation of fixed size expressions. This reuses the certified
assignment-list execution theorem, while discharging its expression premises
through the literal bounded arithmetic compiler. -/
theorem install_run (dn en : String) (xs : List Entry) {B n e : Nat} {σ : Env}
    (hn : σ.vars dn=n) (he : σ.vars en=e)
    (hfresh : ∀p∈xs,p.1≠dn ∧ p.1≠en)
    (hword : ∀p∈xs,majorant p.2 n e<B) :
    Run B (program dn en xs) σ (configured xs n e σ) (cost (commands dn en xs)) ∧
      (∀x,x∉xs.map Prod.fst → (configured xs n e σ).vars x=σ.vars x) ∧
      (configured xs n e σ).arrs=σ.arrs ∧ (configured xs n e σ).inp=σ.inp ∧
      (configured xs n e σ).out=σ.out := by
  let v : Expr→Nat := fun z=>(z.eval σ).getD 0
  have hv : ∀p∈xs,v (expression dn en p.2)=value p.2 n e := by
    intro p hp
    have hh:=Expr.eval_of_evalB (expression_eval p.2 dn en hn he (hword p hp))
    simp only [v,hh,Option.getD_some]
  have hev : ∀p∈commands dn en xs,p.2.evalB B σ=some (v p.2) := by
    intro p hp
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hp
    rw [hv a ha]
    exact expression_eval a.2 dn en hn he (hword a ha)
  have hfree : Independent (commands dn en xs) := by
    intro p hp z hz
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hp
    obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hz
    exact expression_noVar b.2 dn en a.1 (hfresh a ha).1.symm (hfresh a ha).2.symm
  have hstate : ∀ys : List Entry,(∀p∈ys,v (expression dn en p.2)=value p.2 n e) →
      ∀τ,applyValues (commands dn en ys) v τ=configured ys n e τ := by
    intro ys
    induction ys with
    | nil=>intro _ τ;rfl
    | cons p ps ih=>
      intro hy τ
      simp only [commands,List.map_cons,applyValues_cons,configured,List.foldl_cons]
      rw [hy p (by simp)]
      exact ih (fun z hz=>hy z (by simp [hz])) _
  have hs:=hstate xs hv σ
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [←hs]
    exact run_assignments (commands dn en xs) v σ hev hfree
  · intro x hx
    rw [←hs]
    exact applyValues_vars _ v σ x (by simpa [commands,List.map_map,Function.comp_def] using hx)
  · rw [←hs,applyValues_arrs]
  · rw [←hs,applyValues_inp]
  · rw [←hs,applyValues_out]

end Mathproof.Problem18IMPBoundaryInstall20261002
end

-- Module 932/1686: Mathproof.Meta.Problem18IMPBoundaryCyclicLayout20261002
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18IMPBoundaryCyclicLayout20261002
open Problem18ClaudeIMPPivot20261001 Problem18IMPBoundaryDependence20261001

def capacity (n : Nat) := n*n+n+1
def scratchEnd (n : Nat) := 20+(n+2)*maxLength n+(5+4*capacity n)+rowStart (3*capacity n) (capacity n)
def first (n : Nat) := scratchEnd n
def factor (n : Nat) := first n+capacity n
def divisor (n : Nat) := factor n+capacity n
def candidate (n : Nat) := divisor n+capacity n
def seed (n : Nat) := candidate n+n
def matrix (n : Nat) := seed n+n
def action (n : Nat) := matrix n+n*n
def temp (n : Nat) := action n+n
def product (n : Nat) := temp n+n
def productWork (n : Nat) := product n+3*capacity n
def orbit (n : Nat) := productWork n+3
def orbitWork (n : Nat) := orbit n+(n+1)*n
def slots (n : Nat) := orbitWork n+3

/-- One explicit allocation supports every actual child program of the sweep:
Toeplitz/Euclid/bank scratch, persistent polynomials/vector/matrix, Horner scratch,
product output, and rebuilt orbit table. -/
theorem allocation (n : Nat) :
    n<capacity n ∧ 6 ≤ first n ∧
    5+4*capacity n ≤ first n ∧ rowStart (3*capacity n) (capacity n) ≤ first n ∧
    (n+2)*maxLength n ≤ first n ∧
    first n+capacity n=factor n ∧ factor n+capacity n=divisor n ∧
    divisor n+capacity n=candidate n ∧ candidate n+n=seed n ∧ seed n+n=matrix n ∧
    matrix n+n*n=action n ∧ action n+n=temp n ∧ temp n+n=product n ∧
    product n+3*capacity n=productWork n ∧ productWork n+3=orbit n ∧
    orbit n+(n+1)*n=orbitWork n ∧ orbitWork n+3=slots n := by
  simp only [capacity,first,factor,divisor,candidate,seed,matrix,action,temp,product,productWork,orbit,orbitWork,slots,scratchEnd]
  repeat' apply And.intro
  all_goals first | rfl | trivial | omega

theorem capacity_pos (n : Nat) : 0<capacity n := by unfold capacity;omega

/-- The all-input sweep envelope supplies the capacity premise required by the
native polynomial product even on rejected, nonsquarefree matrices. -/
theorem update_degree_fits {K : Type} [Field K] [DecidableEq K] {n i : Nat}
    (S : Module.End K (Fin n→K)) (hi : i<n) (z : Fin n→K) :
    (Problem18DeterministicCyclicSweep20261001.update S z
      (Problem18DeterministicCyclicSweep20261001.sweep S i)).2.natDegree<capacity n := by
  have hs:=Problem18DeterministicCyclicSweep20261001.sweep_degree_le S i
  have hu:=Problem18DeterministicCyclicSweep20261001.update_degree_le S z
    (Problem18DeterministicCyclicSweep20261001.sweep S i)
  have hm:=Nat.mul_le_mul_right n (Nat.add_one_le_iff.mpr hi)
  unfold capacity
  nlinarith

open Lax13Proofs.Imp Problem18AllFormatRoot20260930
open Problem18IMPFieldLayout20261001 Problem18ClaudeIMPSlots20261001

/-- Every child has its own protected workspace register; equal actual register
values describe the same allocated field cells. -/
theorem slots_alias {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)
    {W W' : String} {Sn B : Nat} {σ : Env}
    (h : Slots F canonical W Sn B σ) (hnew : W'∉regNames canonical)
    (he : σ.vars W'=σ.vars W) : Slots F canonical W' Sn B σ := by
  refine ⟨h.base,hnew,?_,?_,?_,h.slots_word⟩
  · simpa only [he] using h.fit
  · simpa only [he] using h.modulus_apart
  · simpa only [he] using h.canon

theorem val_alias {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)
    {W W' : String} {σ : Env} (he : σ.vars W'=σ.vars W) (s : Nat) :
    val F canonical W' σ s=val F canonical W σ s := by
  unfold val
  rw [he]

end Mathproof.Problem18IMPBoundaryCyclicLayout20261002
end

-- Module 938/1686: Mathproof.Meta.Problem18IMPBoundaryRelationEncoding20261002
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18IMPBoundaryRelationEncoding20261002
open Polynomial
open scoped BigOperators
variable {K : Type*} [Field K]

theorem coefficient_sum {d : Nat} (c : Fin d→K) (k : Nat) :
    (∑j:Fin d,C (c j)*X^j.val).coeff k = if h:k<d then c ⟨k,h⟩ else 0 := by
  classical
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hk:k<d
  · rw [dif_pos hk]
    rw [Finset.sum_eq_single (⟨k,hk⟩:Fin d)]
    · simp
    · intro j hj hji
      have hne:k≠j.val:=by intro he;apply hji;exact Fin.ext he.symm
      simp [hne]
    · simp
  · rw [dif_neg hk]
    apply Finset.sum_eq_zero
    intro j hj
    have hne:k≠j.val:=by intro he;subst k;exact hk j.isLt
    simp [hne]

/-- Exact coefficient convention of the native descending monic marshal:
its source already holds negative coordinates, so no second negation occurs. -/
theorem descending_coefficient {d N : Nat} (c : Fin d→K) (hd : d<N) (i : Fin N) :
    (X^d-∑j:Fin d,C (c j)*X^j.val).coeff (N-1-i.val)=
      if i.val=N-1-d then 1 else
        if h:N-1-i.val<d then -c ⟨N-1-i.val,h⟩ else 0 := by
  classical
  rw [coeff_sub,coefficient_sum]
  by_cases he:i.val=N-1-d
  · have hk:N-1-i.val=d:=by have hi:=i.isLt;omega
    rw [if_pos he,hk]
    simp
  · have hk:N-1-i.val≠d:=by have hi:=i.isLt;omega
    rw [if_neg he]
    rw [coeff_X_pow]
    simp only [if_neg hk,zero_sub]
    split_ifs <;> simp

/-- The stored relation from the least successful Gaussian test is precisely
the certified vector annihilator, including d=0 and all leading zero padding. -/
theorem vectorAnnihilator_descending [DecidableEq K] {n N : Nat}
    (S : Module.End K (Fin n→K)) (z : Fin n→K)
    (hN : (Problem18VectorAnnihilator20261001.firstDegree S z).val<N) (i : Fin N) :
    (Problem18VectorAnnihilator20261001.vectorAnnihilator S z).coeff (N-1-i.val)=
      if i.val=N-1-(Problem18VectorAnnihilator20261001.firstDegree S z).val then 1 else
        if h:N-1-i.val<(Problem18VectorAnnihilator20261001.firstDegree S z).val then
          -Problem18VectorAnnihilator20261001.coefficients S z
            (Problem18VectorAnnihilator20261001.firstDegree S z).val ⟨N-1-i.val,h⟩ else 0 := by
  exact descending_coefficient _ hN i

end Mathproof.Problem18IMPBoundaryRelationEncoding20261002
end

-- Module 941/1686: Mathproof.Meta.Problem18IMPBoundaryAnnihilator20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace Mathproof.Problem18IMPBoundaryAnnihilator20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Problem18ClaudeIMPSlots20261001 Problem18IMPBoundaryKrylov20261001
open Problem18IMPBoundaryDependence20261001 Problem18IMPBoundaryOrbitSlots20261002
open Problem18ClaudeFieldMacrosInstancePow20261001 Problem18ClaudeIMPCostBounds20261001
open Problem18ClaudeIMPAnnihilatorMarshal20261002
open Problem18IMPConcreteEliminationBounds20261001

noncomputable def anchor_m0940 : FieldPresentation (ZMod 2) :=
  Classical.choice (Problem18FieldPresentation20260930.exists_fieldPresentation (ZMod 2))
noncomputable def marshal : Com := annCom (fieldMacros anchor_m0940) gauss aw
noncomputable def finish : Com := .seq (.assign aw.d (.var answerReg))
  (.seq (.assign aw.src (.add (.lit 5) (.var gauss.n))) marshal)
noncomputable def program : Com := .seq Problem18IMPBoundaryOrbitSlots20261002.program finish

variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)
theorem marshal_eq : marshal=annCom (fieldMacros F) gauss aw := rfl

def cost (n N : Nat) := loopCost F.e n n+
  Problem18IMPBoundaryBanks20261002.routineCost F n+scanBudget F n+
  6+300*macroBudget F*(N+1)

/-- One literal native program computes the full descending coefficient array
of the vector annihilator. Orbit rows, augmented banks, Gaussian relation and
monic output are all constructed operationally from the initial matrix/vector. -/
theorem annihilator_run [DecidableEq K] {Sn B : Nat} {σ : Env}
    (h : Problem18IMPBoundaryKrylov20261001.Input F B σ)
    (hS : Slots F canonical gauss.WS Sn B σ)
    (hsteps : σ.vars limitReg=σ.vars sizeReg)
    (hdim : σ.vars gauss.n=σ.vars sizeReg)
    (hstride : σ.vars strideReg=maxLength (σ.vars sizeReg))
    (htable : σ.vars tableReg=σ.vars gauss.WS+σ.vars Problem18IMPBoundaryBanks20261002.table*F.e)
    (hafter : (σ.vars sizeReg+2)*maxLength (σ.vars sizeReg) ≤
      σ.vars Problem18IMPBoundaryBanks20261002.table)
    (hfit : σ.vars Problem18IMPBoundaryBanks20261002.table+
      (σ.vars sizeReg+1)*σ.vars sizeReg ≤ Sn)
    (hN : σ.vars sizeReg<σ.vars aw.N)
    (hout : 5+2*σ.vars sizeReg ≤ σ.vars aw.out)
    (hoFit : σ.vars aw.out+σ.vars aw.N ≤ Sn) :
    ∃τ,Run B program σ τ (cost F (σ.vars sizeReg) (σ.vars aw.N)) ∧
      Slots F canonical gauss.WS Sn B τ ∧
      (∀i:Fin (σ.vars aw.N),val F canonical gauss.WS τ (σ.vars aw.out+i.val)=
        (Problem18VectorAnnihilator20261001.vectorAnnihilator
          (inputMatrix F σ).toLin' (inputVector F σ)).coeff (σ.vars aw.N-1-i.val)) ∧
      τ.vars answerReg=
        (Problem18VectorAnnihilator20261001.firstDegree
          (inputMatrix F σ).toLin' (inputVector F σ)).val ∧
      (∀s<Sn,(σ.vars sizeReg+2)*maxLength (σ.vars sizeReg) ≤ s →
        s<σ.vars Problem18IMPBoundaryBanks20261002.table+σ.vars sizeReg →
        (s<σ.vars aw.out ∨ σ.vars aw.out+σ.vars aw.N ≤ s) →
        val F canonical gauss.WS τ s=val F canonical gauss.WS σ s) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨ρ,hr,hρ,hdegree,hcoeff,hin,houtTape⟩:=
    Problem18IMPBoundaryOrbitSlots20261002.program_run F h hS hsteps hdim hstride htable hafter hfit
  let d:=(Problem18VectorAnnihilator20261001.firstDegree (inputMatrix F σ).toLin' (inputVector F σ)).val
  have hd : d ≤ σ.vars sizeReg := Nat.le_of_lt_succ
    (Problem18VectorAnnihilator20261001.firstDegree (inputMatrix F σ).toLin' (inputVector F σ)).isLt
  have hNv : ρ.vars aw.N=σ.vars aw.N := (run_frame hr).1 aw.N (by decide)
  have hov : ρ.vars aw.out=σ.vars aw.out := (run_frame hr).1 aw.out (by decide)
  have hgn : ρ.vars gauss.n=σ.vars sizeReg := ((run_frame hr).1 gauss.n (by decide)).trans hdim
  have hsfit : 5+σ.vars sizeReg+d ≤ Sn := by omega
  have hword:=hρ.slots_word
  have hb : d<B := by omega
  have hsrc : 5+σ.vars sizeReg<B := by omega
  change ρ.vars answerReg=d at hdegree
  have ed : (Expr.var answerReg).evalB B ρ=some d := by
    rw [←hdegree];exact evalB_var (by rw [hdegree];exact hb)
  let τ₁:=ρ.setVar aw.d d
  have en : (Expr.var gauss.n).evalB B τ₁=some (σ.vars sizeReg) := by
    simpa [τ₁,aw,gauss] using (show (Expr.var gauss.n).evalB B ρ=some (σ.vars sizeReg) by
      rw [←hgn];exact evalB_var (by rw [hgn];omega))
  have es : (Expr.add (.lit 5) (.var gauss.n)).evalB B τ₁=some (5+σ.vars sizeReg) :=
    evalB_bin (evalB_lit (by omega)) en (by change 5+σ.vars sizeReg<B;exact hsrc)
  let τ₂:=τ₁.setVar aw.src (5+σ.vars sizeReg)
  have hs₁ : Slots F canonical gauss.WS Sn B τ₁ :=
    Slots.setVar F canonical hρ (x:=aw.d) (by decide) (by decide) d
  have hs₂ : Slots F canonical gauss.WS Sn B τ₂ :=
    Slots.setVar F canonical hs₁ (x:=aw.src) (by decide) (by decide) _
  obtain ⟨τ,ht,hslots,hval,hframe,hregs,hGN,hGJ,hD,hNN,hSrc,hOut,hArr,hIn,hOutTape⟩:=
    ann_run_canonical F gauss gauss_valid (by decide) hs₂
      (dv:=d) (Nv:=σ.vars aw.N) (sv:=5+σ.vars sizeReg) (ov:=σ.vars aw.out)
      (by simp [τ₂,τ₁,aw]) (by simpa [τ₂,τ₁,aw] using hNv)
      (by simp [τ₂,aw]) (by simpa [τ₂,τ₁,aw] using hov)
      (by omega) hsfit hoFit (Or.inl (by omega))
  refine ⟨τ,?_,hslots,?_,?_,?_,hIn.trans hin,hOutTape.trans houtTape⟩
  · have hm : Run B marshal τ₂ τ (300*macroBudget F*(σ.vars aw.N+1)) := by
      rw [marshal_eq F];exact ht
    have hh:=hr.seq ((Run.assign (x:=aw.d) ed).seq ((Run.assign (x:=aw.src) es).seq hm))
    apply hh.mono
    simp only [cost,Expr.size]
    omega
  · intro i
    rw [hval i.val i.isLt,
      Problem18IMPBoundaryRelationEncoding20261002.vectorAnnihilator_descending
        (inputMatrix F σ).toLin' (inputVector F σ) (by exact lt_of_le_of_lt hd hN) i]
    change (if i.val=σ.vars aw.N-1-d then 1 else
      if σ.vars aw.N-1-i.val<d then val F canonical gauss.WS τ₂
        (5+σ.vars sizeReg+(σ.vars aw.N-1-i.val)) else 0)=_
    split_ifs with he hk
    · rfl
    · simp only [τ₂,τ₁,val_setVar F canonical (show aw.src≠gauss.WS by decide),
        val_setVar F canonical (show aw.d≠gauss.WS by decide)]
      simpa only [Nat.add_assoc] using hcoeff ⟨σ.vars aw.N-1-i.val,hk⟩
    · rfl

  · rw [hregs answerReg (by decide) (by decide) (by decide) (by decide) (by decide)]
    simpa [τ₂,τ₁,d,show answerReg≠aw.src by decide,
      show answerReg≠aw.d by decide] using hdegree

  · intro s hs hlo hhi hsep
    rw [hframe s hs hsep]
    simp only [τ₂,τ₁,val_setVar F canonical (show aw.src≠gauss.WS by decide),
      val_setVar F canonical (show aw.d≠gauss.WS by decide)]
    exact Problem18IMPBoundaryOrbitFrame20261002.program_memory_frame F
      h hS hsteps hdim hstride htable hafter hfit hr s hs hlo hhi

end Mathproof.Problem18IMPBoundaryAnnihilator20261002
end

-- Module 942/1686: Mathproof.Meta.Problem18IMPBoundaryBasisVector20261002
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18IMPBoundaryBasisVector20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPresentation20261001 Problem18ClaudeIMPSlots20261001
open Problem18ClaudeIMPAxpy20261001 Problem18ClaudePolyExprCom20261001
open Problem18ClaudeIMPBankLoad20261001

def L : LNames := ⟨"P18.boundary.seed.base","P18.boundary.seed.xs","P18.boundary.seed.vs",
 "P18.boundary.seed.nr","P18.boundary.seed.mr","P18.boundary.seed.Nr",
 "P18.boundary.seed.length","P18.boundary.seed.k","P18.boundary.seed.i",
 "P18.boundary.seed.ra","P18.boundary.seed.sa","P18.boundary.seed.ci"⟩
def indexReg := "P18.boundary.seed.index"
def unitExpr : Expr := plus (.var L.bank) (.var indexReg)
def program (q : RNames) : Com := .seq (fillCom canonical q L)
  (constLoadE canonical q L.ci unitExpr (.lit 1))
def cost (e n : Nat) := fillCost e n+constCostE unitExpr (.lit 1) e

variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)
/-- An actual zero-fill followed by a unit store constructs a standard basis
vector. The vector's previous contents are unrestricted. -/
theorem program_run (q : RNames) (hwk : L.k≠q.WS) (hwci : L.ci≠q.WS)
    {Sn B base n i : Nat} {σ : Env} (hS : Slots F canonical q.WS Sn B σ)
    (hb : σ.vars L.bank=base) (hn : σ.vars L.Lr=n) (hi : σ.vars indexReg=i)
    (hin : i<n) (hfit : base+n ≤ Sn) :
    ∃τ,Run B (program q) σ τ (cost F.e n) ∧ Slots F canonical q.WS Sn B τ ∧
      (∀j:Fin n,val F canonical q.WS τ (base+j.val)=((Pi.single (⟨i,hin⟩:Fin n) (1:K)):Fin n→K) j) ∧
      (∀s<Sn,(s<base ∨ base+n ≤ s) → val F canonical q.WS τ s=val F canonical q.WS σ s) ∧
      (∀x,x≠L.k → x≠L.ci → τ.vars x=σ.vars x) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hword:=hS.slots_word
  obtain ⟨ξ,hr,hξ,hzero,hm,hv,_,hinp,hout⟩:=fill_run (F:=F) (r:=canonical) q L
    (by decide) hwk (by decide) hwci (by decide) (by decide) (by decide)
    (by decide) (by decide) hS hb hn hfit
  have hbξ : ξ.vars L.bank=base := (hv L.bank (by decide) (by decide)).trans hb
  have hiξ : ξ.vars indexReg=i := (hv indexReg (by decide) (by decide)).trans hi
  have he : unitExpr.evalB B ξ=some (base+i) :=
    evalB_plus (evalB_var_eqB hbξ (by omega)) (evalB_var_eqB hiξ (by omega)) (by omega)
  obtain ⟨τ,hr',hτ,hone,hm',hv',_,hinp',hout'⟩:=
    constE_run (F:=F) (r:=canonical) q L.ci (by decide) hwci [L.bank,indexReg]
      (by decide) unitExpr (by simp [unitExpr,plus,VarsIn]) hξ he (by omega) (.lit 1) [] (by simp) trivial
      (evalB_lit (by omega)) (by have := F.prime.two_le;omega)
  refine ⟨τ,hr.seq hr',hτ,?_,?_,?_,hinp'.trans hinp,hout'.trans hout⟩
  · intro j
    by_cases hj:j.val=i
    · have hje : j=(⟨i,hin⟩:Fin n) := Fin.ext hj
      rw [hj,hone,hje]
      simp
    · rw [hm' (base+j.val) (by omega) (by omega),hzero j.val j.isLt]
      have hje : j≠(⟨i,hin⟩:Fin n) := fun he=>hj (congrArg Fin.val he)
      simp [Pi.single_apply,hje,Ne.symm hje]
  · intro s hs ho
    rw [hm' s hs (by omega),hm s hs ho]
  · intro x hxk hxci
    exact (hv' x hxci).trans (hv x hxk hxci)

end Mathproof.Problem18IMPBoundaryBasisVector20261002
end

-- Module 974/1686: Mathproof.Meta.Problem18IMPBoundaryNewFactor20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
namespace Mathproof.Problem18IMPBoundaryNewFactor20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning Polynomial
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPresentation20261001 Problem18ClaudeIMPSlots20261001
open Problem18ClaudeIMPAxpy20261001 Problem18ClaudeIMPPivot20261001
open Problem18ClaudeIMPToeplitzBank20261002 Problem18IMPBoundaryGCDCall20261002

noncomputable def program : Com := .seq Problem18IMPBoundaryGCDCall20261002.program
  (.seq (.assign tw.Nr (.var q.n)) (.seq (.assign tw.pS (.var gReg))
    (.seq (.assign tw.qS (.var outReg))
      (.seq (Problem18IMPPolynomialExactQuotient20261002.routine q)
        (.assign q.n (.var tw.Nr))))))

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)
noncomputable def cost (N : Nat) := Problem18IMPBoundaryGCDCall20261002.cost F N+8+
  Problem18IMPPolynomialExactQuotient20261002.budget F N

/-- The actual arithmetic half computes g/gcd(f,g), for any f and nonzero g.
The input is ordinary persistent coefficient memory, not a supplied gcd or Run. -/
theorem program_run {Sn B N ps gs ds : Nat} {P Q : K[X]} {σ : Env}
    (hS : Slots F canonical q.WS Sn B σ) (hn : σ.vars q.n=N)
    (hp : σ.vars pReg=ps) (hg : σ.vars gReg=gs) (hd : σ.vars outReg=ds)
    (hfit : 5+N+N+N+N ≤ Sn) (hps : 5+N+N+N+N ≤ ps)
    (hgs : 5+N+N+N+N ≤ gs) (hds : 5+N+N+N+N ≤ ds)
    (hbankg : rowStart (2*N+N) N ≤ gs) (hbankd : rowStart (2*N+N) N ≤ ds)
    (hpf : ps+N ≤ Sn) (hgf : gs+N ≤ Sn) (hdf : ds+N ≤ Sn)
    (hsep : gs+N ≤ ds ∨ ds+N ≤ gs)
    (hP : ∀i<N,val F canonical q.WS σ (ps+i)=P.coeff (N-1-i))
    (hQ : ∀i<N,val F canonical q.WS σ (gs+i)=Q.coeff (N-1-i))
    (hPd : P=0 ∨ P.natDegree<N) (hQd : Q.natDegree<N) (hQ0 : Q≠0) :
    ∃τ,Run B program σ τ (cost F N) ∧ Slots F canonical q.WS Sn B τ ∧
      (∀i<N,val F canonical q.WS τ (gs+i)=
        (Problem18DeterministicCyclicSweep20261001.newFactor P Q).coeff (N-1-i)) ∧
      (∀s<Sn,5+N+N+N+N ≤ s → rowStart (2*N+N) N ≤ s →
        (s<gs ∨ gs+N ≤ s) → (s<ds ∨ ds+N ≤ s) →
        val F canonical q.WS τ s=val F canonical q.WS σ s) ∧
      (∀x,x∉regNames canonical → x∉q.list → x≠ci → x≠counter → x∉tw.list →
        τ.vars x=σ.vars x) ∧ τ.vars q.n=N ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hword:=hS.slots_word
  obtain ⟨ξ,hr,hξ,hgcd,hm,hv,hnξ,hin,hout⟩:=Problem18IMPBoundaryGCDCall20261002.program_run F
    hS hn hp hg hd hfit hps hgs hds hpf hgf hdf hP hQ hPd (Or.inr hQd)
  have hgsξ : ξ.vars gReg=gs := (hv gReg (by decide) (by decide) (by decide) (by decide)).trans hg
  have hdsξ : ξ.vars outReg=ds := (hv outReg (by decide) (by decide) (by decide) (by decide)).trans hd
  let ξ₁:=ξ.setVar tw.Nr N
  let ξ₂:=ξ₁.setVar tw.pS gs
  let ξ₃:=ξ₂.setVar tw.qS ds
  have h₁ : Slots F canonical q.WS Sn B ξ₁ := Slots.setVar F canonical hξ (by decide) (by decide) N
  have h₂ : Slots F canonical q.WS Sn B ξ₂ := Slots.setVar F canonical h₁ (by decide) (by decide) gs
  have h₃ : Slots F canonical q.WS Sn B ξ₃ := Slots.setVar F canonical h₂ (by decide) (by decide) ds
  have hvars₃ (x : String) (hxN : x≠tw.Nr) (hxp : x≠tw.pS) (hxq : x≠tw.qS) :
      ξ₃.vars x=ξ.vars x := by simp only [ξ₃,ξ₂,ξ₁,vars_setVar,if_neg hxN,if_neg hxp,if_neg hxq]
  have hvals₃ (s : Nat) : val F canonical q.WS ξ₃ s=val F canonical q.WS ξ s := by
    simp only [ξ₃,ξ₂,ξ₁,val_setVar F canonical (show tw.Nr≠q.WS by decide),
      val_setVar F canonical (show tw.pS≠q.WS by decide),val_setVar F canonical (show tw.qS≠q.WS by decide)]
  have hinit₁ : Run B (.assign tw.Nr (.var q.n)) ξ ξ₁ 2 :=
    Run.assign (by simpa only [hnξ] using evalB_var (B:=B) (σ:=ξ) (x:=q.n) (by rw [hnξ];omega))
  have hinit₂ : Run B (.assign tw.pS (.var gReg)) ξ₁ ξ₂ 2 := by
    apply Run.assign
    have hvv : ξ₁.vars gReg=gs := by simpa only [ξ₁,vars_setVar,if_neg (by decide : gReg≠tw.Nr)] using hgsξ
    simpa only [hvv] using evalB_var (B:=B) (σ:=ξ₁) (x:=gReg) (by rw [hvv];omega)
  have hinit₃ : Run B (.assign tw.qS (.var outReg)) ξ₂ ξ₃ 2 := by
    apply Run.assign
    have hvv : ξ₂.vars outReg=ds := by
      simpa only [ξ₂,ξ₁,vars_setVar,if_neg (by decide : outReg≠tw.Nr),if_neg (by decide : outReg≠tw.pS)] using hdsξ
    simpa only [hvv] using evalB_var (B:=B) (σ:=ξ₂) (x:=outReg) (by rw [hvv];omega)
  have hdegreeQ : Q.degree<N := by
    rw [degree_eq_natDegree hQ0]
    exact_mod_cast hQd
  have hdegreeD : (gcd P Q).degree<N := (degree_le_of_dvd (gcd_dvd_right P Q) hQ0).trans_lt hdegreeQ
  obtain ⟨ζ,hquot,hζ,hquotval,_,hquotmem,hquotvars,hqi,hqo⟩:=
    Problem18IMPPolynomialExactQuotient20261002.routine_run F q names_valid
      (by constructor <;> decide) h₃
      (by simp [ξ₃,ξ₂,ξ₁,tw]) (by simp [ξ₃,ξ₂,tw]) (by simp [ξ₃])
      hbankg hgf hbankd hdf hsep Q (gcd P Q) (gcd_ne_zero_of_right hQ0)
      (gcd_dvd_right P Q) hdegreeQ hdegreeD
      (by intro i;rw [hvals₃,hm _ (by omega) (by omega) (by rcases hsep with h|h <;> omega),hQ _ (by omega)];congr 1;omega)
      (by intro i;rw [hvals₃,hgcd _ (by omega)];congr 1;omega)
  have hNζ : ζ.vars tw.Nr=N := by
    rw [hquotvars tw.Nr (by decide) (by decide) (by decide)]
    simp [ξ₃,ξ₂,ξ₁,tw]
  let τ:=ζ.setVar q.n N
  have hrestore : Run B (.assign q.n (.var tw.Nr)) ζ τ 2 :=
    Run.assign (by simpa only [hNζ] using evalB_var (B:=B) (σ:=ζ) (x:=tw.Nr) (by rw [hNζ];omega))
  refine ⟨τ,?_,Slots.setVar F canonical hζ (by decide) (by decide) N,?_,?_,?_,by simp [τ],hqi.trans hin,hqo.trans hout⟩
  · have hh:=hr.seq (hinit₁.seq (hinit₂.seq (hinit₃.seq (hquot.seq hrestore))))
    apply hh.mono
    unfold cost
    omega
  · intro i hi
    rw [val_setVar F canonical (by decide : q.n≠q.WS)]
    have hh:=hquotval (⟨N-1-i,by omega⟩:Fin N)
    have he : N-1-(N-1-i)=i := by omega
    simpa only [he,Problem18DeterministicCyclicSweep20261001.newFactor,
      Problem18DeterministicCyclicSweep20261001.monicGcd_eq] using hh
  · intro s hs hsTail hsBank hsg hsd
    rw [val_setVar F canonical (by decide : q.n≠q.WS),hquotmem s hs hsBank hsg,hvals₃,hm s hs hsTail hsd]
  · intro x hx hxq hxci hxc hxt
    have hn : x≠q.n := by intro he;apply hxq;rw [he];decide
    have htN : x≠tw.Nr := by intro he;apply hxt;rw [he];decide
    have htp : x≠tw.pS := by intro he;apply hxt;rw [he];decide
    have htq : x≠tw.qS := by intro he;apply hxt;rw [he];decide
    have htw : x∉tw.work := by
      simp only [TNames.work,TNames.list,List.mem_cons,List.not_mem_nil,or_false] at hxt ⊢
      tauto
    simp only [τ,vars_setVar,if_neg hn]
    rw [hquotvars x hx hxq htw,hvars₃ x htN htp htq,hv x hx hxq hxci hxc]

end Mathproof.Problem18IMPBoundaryNewFactor20261002
end

-- Module 978/1686: Mathproof.Meta.Problem18IMPBoundaryActionAdd20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace Mathproof.Problem18IMPBoundaryActionAdd20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPresentation20261001 Problem18ClaudeIMPSlots20261001
open Problem18ClaudeIMPAxpy20261001 Problem18ClaudeIMPBankLoad20261001
open Problem18IMPBoundaryHornerController20261002

def vectorReg := "P18.boundary.update.vector"
def L : LNames := ⟨q.i,"P18.boundary.update.xs","P18.boundary.update.vs",
 "P18.boundary.update.nr","P18.boundary.update.mr","P18.boundary.update.Nr",
 q.N,"P18.boundary.update.k","P18.boundary.update.i",
 "P18.boundary.update.ra","P18.boundary.update.sa","P18.boundary.update.ci"⟩
def program : Com := .seq (fillCom canonical q L)
  (.seq routine (.seq (.assign q.c (.var vectorReg))
    (Problem18IMPBoundaryVectorAdd20261002.program q L.ci (.var q.i) (.var q.c))))
theorem routine_keep : ∀x∈keep,x∉scalarWrites routine := by decide

variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)
def cost (n D : Nat) := fillCost F.e n+((bodyCost F n+4)*D+6)+2+
  Problem18IMPBoundaryVectorAdd20261002.cost F (.var q.i) (.var q.c) n

/-- The vector half of the deterministic cyclic update. The accumulator is
actually cleared, then the concrete Horner and addition controllers execute. -/
theorem program_run {Sn B vb : Nat} {σ : Env} (h : Input F Sn B σ)
    (hv : σ.vars vectorReg=vb) (hv6 : 6 ≤ vb) (hvfit : vb+σ.vars q.N ≤ σ.vars q.n)
    (p : Polynomial K) (htail : ∀i,σ.vars q.f ≤ i → p.coeff i=0)
    (hcoeff : ∀j<σ.vars q.f,val F canonical q.WS σ (σ.vars q.c+j)=
      p.coeff (σ.vars q.f-1-j)) :
    ∃τ,Run B program σ τ (cost F (σ.vars q.N) (σ.vars q.f)) ∧
      Slots F canonical q.WS Sn B τ ∧
      (∀i:Fin (σ.vars q.N),val F canonical q.WS τ (vb+i.val)=
        val F canonical q.WS σ (vb+i.val)+
        ((Polynomial.aeval (matrix F σ (σ.vars q.N)).toLin' p)
          (vector F σ (σ.vars q.w) (σ.vars q.N))) i) ∧
      (∀s<σ.vars q.i,(s<vb ∨ vb+σ.vars q.N ≤ s) →
        s≠0 → s≠2 → s≠3 → s≠4 → s≠5 →
        val F canonical q.WS τ s=val F canonical q.WS σ s) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hword:=h.slots.slots_word
  have hco:=h.coeff_before
  have hso:=h.source_before
  have hma:=h.matrix_before
  have hac:=h.acc_before
  have hfit:=h.work_fit
  have hc5:=h.coeff5
  obtain ⟨ρ,hr,hρ,hzero,hmem,hvars,_,hin,hout⟩:=fill_run (F:=F) (r:=canonical) q L
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) h.slots (show σ.vars L.bank=σ.vars q.i from rfl)
    (show σ.vars L.Lr=σ.vars q.N from rfl) (by omega)
  have hkeep : ∀x∈keep,ρ.vars x=σ.vars x := by
    intro x hx
    exact hvars x ((show ∀x∈keep,x≠L.k ∧ x≠L.ci by decide) x hx).1
      ((show ∀x∈keep,x≠L.k ∧ x≠L.ci by decide) x hx).2
  have hN:=hkeep q.N (by simp [keep])
  have hD:=hkeep q.f (by simp [keep])
  have hC:=hkeep q.c (by simp [keep])
  have hA:=hkeep q.i (by simp [keep])
  have hM:=hkeep q.n (by simp [keep])
  have hZ:=hkeep q.w (by simp [keep])
  have hρI : Input F Sn B ρ := input_transport F h hρ hkeep ((run_frame hr).2.2.1 canonical.mem)
    (by rw [hmem 0 (by omega) (Or.inl (by omega))];exact h.zero)
  have hinit : ∀i:Fin (ρ.vars q.N),val F canonical q.WS ρ (ρ.vars q.i+i.val)=0 := by
    intro i
    rw [hA]
    exact hzero i.val (by simpa only [L,hN] using i.isLt)
  have hcoeffρ : ∀j<ρ.vars q.f,val F canonical q.WS ρ (ρ.vars q.c+j)=
      p.coeff (ρ.vars q.f-1-j) := by
    intro j hj
    rw [hC,hD,hmem (σ.vars q.c+j) (by omega) (Or.inl (by omega))]
    exact hcoeff j (by simpa only [hD] using hj)
  obtain ⟨ξ,hrn,hξ,hvalue,hprefix,hinh,houth⟩:=polynomial_action_run F hρI hinit p
    (by simpa only [hD] using htail) hcoeffρ
  have hkeepH : ∀x∈keep,ξ.vars x=ρ.vars x :=
    fun x hx=>(run_frame hrn).1 x (routine_keep x hx)
  have hNξ : ξ.vars q.N=σ.vars q.N := (hkeepH q.N (by simp [keep])).trans hN
  have hAξ : ξ.vars q.i=σ.vars q.i := (hkeepH q.i (by simp [keep])).trans hA
  have hvρ : ρ.vars vectorReg=vb := (hvars vectorReg (by decide) (by decide)).trans hv
  have hvξ : ξ.vars vectorReg=vb := ((run_frame hrn).1 vectorReg (by decide)).trans hvρ
  have hmemρ : ∀s<σ.vars q.i,val F canonical q.WS ρ s=val F canonical q.WS σ s := by
    intro s hs
    exact hmem s (by omega) (Or.inl hs)
  have hmatrix : matrix F ρ (σ.vars q.N)=matrix F σ (σ.vars q.N) := by
    ext i j
    simp only [matrix,hM]
    apply hmemρ
    have hh : (i.val+1)*σ.vars q.N ≤ σ.vars q.N*σ.vars q.N :=
      Nat.mul_le_mul_right _ (Nat.add_one_le_iff.mpr i.isLt)
    have hj:=j.isLt
    nlinarith
  have hvector : vector F ρ (ρ.vars q.w) (σ.vars q.N)=vector F σ (σ.vars q.w) (σ.vars q.N) := by
    funext i
    simp only [vector,hZ]
    exact hmemρ _ (by have := i.isLt;omega)
  have hact : ∀i:Fin (σ.vars q.N),val F canonical q.WS ξ (σ.vars q.i+i.val)=
      ((Polynomial.aeval (matrix F σ (σ.vars q.N)).toLin' p)
        (vector F σ (σ.vars q.w) (σ.vars q.N))) i := by
    have hh:=hvalue
    rw [hN,hA] at hh
    simpa only [hmatrix,hvector] using hh
  have hvec : ∀i:Fin (σ.vars q.N),val F canonical q.WS ξ (vb+i.val)=
      val F canonical q.WS σ (vb+i.val) := by
    intro i
    rw [hprefix (vb+i.val) (by rw [hA];have := i.isLt;omega) (by omega) (by omega) (by omega),
      hmemρ (vb+i.val) (by have := i.isLt;omega)]
  let ζ:=ξ.setVar q.c vb
  have hζ : Slots F canonical q.WS Sn B ζ :=
    Slots.setVar F canonical hξ.slots (by decide) (by decide) vb
  have hassign : Run B (.assign q.c (.var vectorReg)) ξ ζ 2 :=
    Run.assign (by simpa only [hvξ] using evalB_var (B:=B) (σ:=ξ) (x:=vectorReg) (by rw [hvξ];omega))
  have hNζ : ζ.vars q.N=σ.vars q.N := by simpa [ζ,q] using hNξ
  have hAζ : ζ.vars q.i=σ.vars q.i := by simpa [ζ,q] using hAξ
  have hCζ : ζ.vars q.c=vb := by simp [ζ]
  obtain ⟨τ,hadd,hτ,haddvalue,haddframe,_,hina,houta⟩:=
    Problem18IMPBoundaryVectorAdd20261002.program_run F q names_valid L.ci (by decide) (by decide)
      (.var q.i) (.var q.c) (by simp [VarsIn,RNames.fixed]) (by simp [VarsIn,RNames.fixed]) hζ
      (by simpa only [hAζ] using evalB_var (B:=B) (σ:=ζ) (x:=q.i) (by rw [hAζ];omega))
      (by simpa only [hCζ] using evalB_var (B:=B) (σ:=ζ) (x:=q.c) (by rw [hCζ];omega))
      hNζ (by omega) (by omega) (by omega) hv6 (Or.inr (by omega))
  refine ⟨τ,?_,hτ,?_,?_,hina.trans (hinh.trans hin),houta.trans (houth.trans hout)⟩
  · have hh:=hr.seq (hrn.seq (hassign.seq hadd))
    simpa only [program,cost,hN,hD,Nat.add_assoc,L] using hh
  · intro i
    rw [haddvalue i.val i.isLt]
    simp only [ζ,val_setVar F canonical (show q.c≠q.WS by decide)]
    rw [hact i,hvec i,add_comm]
  · intro s hs hsep h0 h2 h3 h4 h5
    rw [haddframe s (by omega) hsep (Or.inl hs) h0 h2 h3 h4 h5]
    simp only [ζ,val_setVar F canonical (show q.c≠q.WS by decide)]
    rw [hprefix s (by rwa [hA]) h2 h3 h4,hmemρ s hs]

end Mathproof.Problem18IMPBoundaryActionAdd20261002
end

-- Module 985/1686: Mathproof.Meta.Problem18IMPPolynomialMultiply20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
namespace Mathproof.Problem18IMPPolynomialMultiply20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning Polynomial
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001
open Problem18ClaudeIMPPivot20261001 Problem18ClaudeIMPToeplitzBank20261002
open Problem18IMPPolynomialProductCall20261002 Problem18IMPPolynomialMultiplyAscending20261002
open Problem18ClaudeIMPRevCopy20261002 Problem18ClaudeFieldMacrosInstancePow20261001
noncomputable section
def anchorPresentation_m0984 : FieldPresentation (ZMod 2) :=
  Classical.choice (Problem18FieldPresentation20260930.exists_fieldPresentation (ZMod 2))

def finish : Com := .seq (.assign q.N (.var sizeReg))
  (rcopyLoop (fieldMacros anchorPresentation_m0984) q (.var tw.pS) (.var outputReg))
def program : Com := .seq Problem18IMPPolynomialMultiplyAscending20261002.program finish

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)
def budget (N : Nat) := Problem18IMPPolynomialMultiplyAscending20261002.budget F N+2+
  rcopyCost (fieldMacros F) (.var tw.pS) (.var outputReg) N

/-- Literal descending-buffer multiplication. Capacity is explicitly sufficient;
all coefficients come from the actual Toeplitz/matrix/copy execution. -/
theorem multiply_run {B Sn N ps qs os wk : Nat} {σ : Env}
    (hS : Slots F canonical WS Sn B σ)
    (hmod : σ.vars canonical.modBase=0) (hws : σ.vars WS=F.e+1)
    (hlen : (σ.arrs canonical.mem).length=F.e+1+Sn*F.e)
    (hN : σ.vars tw.Nr=N) (hsize : σ.vars sizeReg=N)
    (hps : σ.vars tw.pS=ps) (hqs : σ.vars tw.qS=qs)
    (hos : σ.vars outputReg=os) (hwk : σ.vars scratchReg=wk)
    (hpL : rowStart (2*N+N) N ≤ ps) (hqL : rowStart (2*N+N) N ≤ qs)
    (hpf : ps+N ≤ os) (hqf : qs+N ≤ os)
    (hbank : rowStart (2*N+N) N ≤ os)
    (hout : os+3*N ≤ wk) (hfit : wk+3 ≤ Sn)
    (P Q : K[X]) (hP : P.degree< N) (hQ : Q.degree< N)
    (hp : ∀i : Fin N,val F canonical WS σ (ps+(N-1-i.val))=P.coeff i)
    (hqv : ∀i : Fin N,val F canonical WS σ (qs+(N-1-i.val))=Q.coeff i)  (hPQ : (P*Q).degree< N) :
    ∃τ,Run B program σ τ (budget F N) ∧ Slots F canonical WS Sn B τ ∧
      (∀i< N,val F canonical WS τ (ps+i)=(P*Q).coeff (N-1-i)) ∧
      (∀s< Sn,rowStart (2*N+N) N ≤ s → s < os → (s< ps ∨ ps+N ≤ s) →
        val F canonical WS τ s=val F canonical WS σ s) ∧
      (∀x,x∉scalarWrites program → τ.vars x=σ.vars x) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨ξ,ha,hs,hcoeff,hframe,_,_,_⟩ :=
    Problem18IMPPolynomialMultiplyAscending20261002.program_run F hS hmod hws hlen
      hN hsize hps hqs hos hwk hpL hqL hpf hqf hbank hout hfit P Q hP hQ hp hqv
  have hsz : ξ.vars sizeReg=N := by
    rw [(run_frame ha).1 sizeReg (by decide)];exact hsize
  have hps' : ξ.vars tw.pS=ps := by
    rw [(run_frame ha).1 tw.pS (by decide)];exact hps
  have hos' : ξ.vars outputReg=os := by
    rw [(run_frame ha).1 outputReg (by decide)];exact hos
  have hSB:=hs.slots_word
  have hnB : N< B := by omega
  let ξ' := ξ.setVar q.N N
  have hnrun : Run B (.assign q.N (.var sizeReg)) ξ ξ' 2 :=
    Run.assign (by simpa only [hsz] using evalB_var (σ:=ξ) (B:=B) (x:=sizeReg) (hsz.symm ▸ hnB))
  have eps : ξ'.vars tw.pS=ps := by change ξ.vars tw.pS=ps;exact hps'
  have eos : ξ'.vars outputReg=os := by change ξ.vars outputReg=os;exact hos'
  have hs' : Slots F canonical q.WS Sn B ξ' :=
    Slots.setVar F canonical hs (by decide) (by decide) N
  obtain ⟨τ,hr,ht,houtc,houtf,_,_,_,_,_⟩ :=
    rcopy_run (fieldMacros F) q names_valid [tw.pS,outputReg] (by decide)
      (.var tw.pS) (.var outputReg) (by simp [VarsIn]) (by simp [VarsIn]) hs' (dv:=ps) (sv:=os) (Nv:=N)
      (by simpa only [eps] using evalB_var (σ:=ξ') (B:=B) (x:=tw.pS) (by rw [eps];omega))
      (by simpa only [eos] using evalB_var (σ:=ξ') (B:=B) (x:=outputReg) (by rw [eos];omega))
      (by simp [ξ']) (by omega) (by omega) (Or.inl hpf)
  have hf : Run B finish ξ τ (2+rcopyCost (fieldMacros F) (.var tw.pS) (.var outputReg) N) :=
    hnrun.seq hr
  have hall:=ha.seq hf
  refine ⟨τ,?_,ht,?_,?_,(run_frame hall).1,
    (run_frame hall).2.2.2.1 (by repeat' constructor),
    (run_frame hall).2.2.2.2 (by repeat' constructor)⟩
  · simpa only [budget,program,Nat.add_assoc] using hall
  · intro i hi
    have hc:=houtc i hi
    change val F canonical WS τ (ps+i)=val F canonical WS ξ (os+(N-1-i)) at hc
    exact hc.trans (hcoeff ⟨N-1-i,by omega⟩)
  · intro s hsx hbs hso hsp
    have hc:=houtf s hsx hsp
    change val F canonical WS τ s=val F canonical WS ξ s at hc
    exact hc.trans (hframe s hsx hbs hso)

end
end Mathproof.Problem18IMPPolynomialMultiply20261002
end

-- Module 986/1686: Mathproof.Meta.Problem18IMPBoundaryPhaseMetadata20261002
section
set_option maxRecDepth 4096
namespace Mathproof.Problem18IMPBoundaryPhaseMetadata20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18IMPFieldLayout20261001 Problem18IMPBoundarySizeExpressions20261002
open Problem18IMPBoundaryInstall20261002
namespace S
local infixl:65 " +ₛ "=>SizeExpr.add
local infixl:70 " *ₛ "=>SizeExpr.mul
local notation "Cₛ"=>SizeExpr.lit
def capacity := SizeExpr.dim *ₛ SizeExpr.dim +ₛ SizeExpr.dim +ₛ Cₛ 1
def bankLength := Cₛ 5 +ₛ Cₛ 2 *ₛ SizeExpr.dim +ₛ SizeExpr.dim *ₛ (Cₛ 2 *ₛ SizeExpr.dim)
def first := Cₛ 20 +ₛ (SizeExpr.dim +ₛ Cₛ 2) *ₛ bankLength +ₛ
  (Cₛ 5 +ₛ Cₛ 4 *ₛ capacity) +ₛ (Cₛ 5 +ₛ Cₛ 3 *ₛ capacity +ₛ capacity *ₛ (Cₛ 3 *ₛ capacity))
def factor := first +ₛ capacity
def divisor := factor +ₛ capacity
def candidate := divisor +ₛ capacity
def seed := candidate +ₛ SizeExpr.dim
def matrix := seed +ₛ SizeExpr.dim
def action := matrix +ₛ SizeExpr.dim *ₛ SizeExpr.dim
def temp := action +ₛ SizeExpr.dim
def product := temp +ₛ SizeExpr.dim
def productWork := product +ₛ Cₛ 3 *ₛ capacity
def orbit := productWork +ₛ Cₛ 3
def orbitWork := orbit +ₛ (SizeExpr.dim +ₛ Cₛ 1) *ₛ SizeExpr.dim
def slots := orbitWork +ₛ Cₛ 3
def workspace := SizeExpr.degree +ₛ Cₛ 1
def byte (x : SizeExpr) := workspace +ₛ x *ₛ SizeExpr.degree
end S

def dimName := "P18.boundary.sweep.dimension"
def indexName := "P18.boundary.sweep.index"
inductive Phase where | basis | annihilator | newFactor | action | multiply

def entries : Phase→List Entry
  | .basis=>[(Problem18IMPBoundaryDependence20261001.gauss.WS,S.workspace),
      (Problem18IMPBoundaryBasisVector20261002.L.bank,S.seed),
      (Problem18IMPBoundaryBasisVector20261002.L.Lr,.dim)]
  | .annihilator=>[(Problem18IMPBoundaryDependence20261001.gauss.WS,S.workspace),
      (Problem18IMPBoundaryDependence20261001.gauss.n,.dim),
      (Problem18IMPBoundaryDependence20261001.gauss.N,.dim),
      (Problem18IMPBoundaryKrylov20261001.sizeReg,.dim),
      (Problem18IMPBoundaryKrylov20261001.limitReg,.dim),
      (Problem18IMPBoundaryKrylov20261001.matrixReg,S.byte S.matrix),
      (Problem18IMPBoundaryKrylov20261001.tableReg,S.byte S.orbit),
      (Problem18IMPMatrixProductLoop20261001.workBase,S.byte S.orbitWork),
      (Problem18IMPBoundaryDependence20261001.strideReg,S.bankLength),
      (Problem18IMPBoundaryBanks20261002.table,S.orbit),
      (Problem18ClaudeIMPAnnihilatorMarshal20261002.aw.N,S.capacity),
      (Problem18ClaudeIMPAnnihilatorMarshal20261002.aw.out,S.factor)]
  | .newFactor=>[(Problem18IMPBoundaryGCDCall20261002.q.WS,S.workspace),
      (Problem18IMPBoundaryGCDCall20261002.q.n,S.capacity),
      (Problem18IMPBoundaryGCDCall20261002.pReg,S.first),
      (Problem18IMPBoundaryGCDCall20261002.gReg,S.factor),
      (Problem18IMPBoundaryGCDCall20261002.outReg,S.divisor)]
  | .action=>[(Problem18IMPBoundaryHornerController20261002.q.WS,S.workspace),
      (Problem18IMPBoundaryHornerController20261002.q.N,.dim),
      (Problem18IMPBoundaryHornerController20261002.q.c,S.first),
      (Problem18IMPBoundaryHornerController20261002.q.n,S.matrix),
      (Problem18IMPBoundaryHornerController20261002.q.u,S.temp),
      (Problem18IMPBoundaryHornerController20261002.q.w,S.seed),
      (Problem18IMPBoundaryHornerController20261002.q.i,S.action),
      (Problem18IMPBoundaryHornerController20261002.q.f,S.capacity),
      (Problem18IMPMatrixProductLoop20261001.rows,.dim),
      (Problem18IMPMatrixDot20261001.count,.dim),
      (Problem18IMPMatrixProductLoop20261001.columns,.lit 1),
      (Problem18IMPMatrixProductLoop20261001.workBase,S.byte S.product),
      (Problem18IMPBoundaryActionAdd20261002.vectorReg,S.candidate)]
  | .multiply=>[(Problem18IMPPolynomialProductCall20261002.WS,S.workspace),
      (Problem18IMPPolynomialProductCall20261002.sizeReg,S.capacity),
      (Problem18ClaudeIMPToeplitzBank20261002.tw.Nr,S.capacity),
      (Problem18ClaudeIMPToeplitzBank20261002.tw.pS,S.first),
      (Problem18ClaudeIMPToeplitzBank20261002.tw.qS,S.factor),
      (Problem18IMPPolynomialProductCall20261002.outputReg,S.product),
      (Problem18IMPPolynomialProductCall20261002.scratchReg,S.productWork)]

def program (p : Phase) := Problem18IMPBoundaryInstall20261002.program dimName canonical.e (entries p)
def installed (p : Phase) (n e : Nat) (σ : Env) := configured (entries p) n e σ

def boundExpression (p : Phase) := (entries p).foldr (fun p s=>SizeExpr.add p.2 s) (.lit 0)

theorem entry_majorant_le (xs : List Entry) (n e : Nat) (p : Entry) (hp : p∈xs) :
    majorant p.2 n e ≤ majorant (xs.foldr (fun p s=>SizeExpr.add p.2 s) (.lit 0)) n e := by
  induction xs with
  | nil=>simp at hp
  | cons a xs ih=>
    simp only [List.mem_cons] at hp
    simp only [List.foldr_cons,majorant]
    rcases hp with rfl|hp
    · omega
    · exact (ih hp).trans (Nat.le_add_left _ _)

theorem fresh (p : Phase) : ∀x∈entries p,x.1≠dimName ∧ x.1≠canonical.e := by
  cases p <;> decide

/-- Every runtime phase uses a fixed instruction list before the field/matrix.
Its resource premise is the value of one explicit fixed polynomial expression. -/
theorem setup_run (p : Phase) {B n e : Nat} {σ : Env}
    (hn : σ.vars dimName=n) (he : σ.vars canonical.e=e)
    (hb : majorant (boundExpression p) n e<B) :
    Run B (program p) σ (installed p n e σ)
      (Problem18IMPAssignments20261002.cost (commands dimName canonical.e (entries p))) ∧
      (installed p n e σ).arrs=σ.arrs ∧ (installed p n e σ).inp=σ.inp ∧
      (installed p n e σ).out=σ.out := by
  obtain ⟨hr,_,ha,hi,ho⟩:=install_run dimName canonical.e (entries p) hn he (fresh p)
    (fun a ha=>(entry_majorant_le (entries p) n e a ha).trans_lt hb)
  exact ⟨hr,ha,hi,ho⟩

end Mathproof.Problem18IMPBoundaryPhaseMetadata20261002
end

-- Module 987/1686: Mathproof.Meta.Problem18IMPBoundaryPhaseState20261002
section
namespace Mathproof.Problem18IMPBoundaryPhaseState20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18IMPBoundarySizeExpressions20261002
open Problem18IMPBoundaryInstall20261002 Problem18IMPBoundaryPhaseMetadata20261002

def workspaceName := "P18.boundary.sweep.workspace"

variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

theorem configured_slots (xs : List Entry) (n e : Nat) {W : String} {Sn B : Nat} {σ : Env}
    (hs : Slots F canonical W Sn B σ)
    (hf : ∀p∈xs,p.1∉regNames canonical ∧ p.1≠W) :
    Slots F canonical W Sn B (configured xs n e σ) := by
  induction xs generalizing σ with
  | nil=>exact hs
  | cons p ps ih=>
    change Slots F canonical W Sn B (configured ps n e (σ.setVar p.1 (value p.2 n e)))
    apply ih (Slots.setVar F canonical hs (hf p (by simp)).1 (hf p (by simp)).2 _)
    intro a ha
    exact hf a (by simp [ha])

theorem configured_val (xs : List Entry) (n e : Nat) {W : String} (σ : Env) (s : Nat)
    (hf : ∀p∈xs,p.1≠W) :
    val F canonical W (configured xs n e σ) s=val F canonical W σ s := by
  induction xs generalizing σ with
  | nil=>rfl
  | cons p ps ih=>
    change val F canonical W (configured ps n e (σ.setVar p.1 (value p.2 n e))) s=_
    rw [ih _ (fun a ha=>hf a (by simp [ha]))]
    exact val_setVar F canonical (hf p (by simp)) σ _ s

theorem configured_vars (xs : List Entry) (n e : Nat) (σ : Env) (x : String)
    (hx : ∀p∈xs,p.1≠x) : (configured xs n e σ).vars x=σ.vars x := by
  induction xs generalizing σ with
  | nil=>rfl
  | cons p ps ih=>
    change (configured ps n e (σ.setVar p.1 (value p.2 n e))).vars x=_
    rw [ih _ (fun a ha=>hx a (by simp [ha]))]
    simp only [vars_setVar,if_neg (hx p (by simp)).symm]

theorem phase_protected (p : Phase) :
    ∀a∈entries p,a.1∉regNames canonical ∧ a.1≠workspaceName := by
  cases p <;> decide

/-- Literal metadata installation preserves the physical field workspace and
all decoded coefficients. It does not require any child execution assumption. -/
theorem setup_state (p : Phase) {B n : Nat} {σ : Env}
    (hs : Slots F canonical workspaceName (Problem18IMPBoundaryCyclicLayout20261002.slots n) B σ)
    (hn : σ.vars dimName=n)
    (hb : majorant (boundExpression p) n F.e < B) :
    Run B (program p) σ (installed p n F.e σ)
      (Problem18IMPAssignments20261002.cost (commands dimName canonical.e (entries p))) ∧
    Slots F canonical workspaceName (Problem18IMPBoundaryCyclicLayout20261002.slots n) B
      (installed p n F.e σ) ∧
    (∀s,val F canonical workspaceName (installed p n F.e σ) s=val F canonical workspaceName σ s) ∧
    (installed p n F.e σ).inp=σ.inp ∧ (installed p n F.e σ).out=σ.out := by
  obtain ⟨hr,_,hi,ho⟩:=setup_run p hn hs.base.degree hb
  exact ⟨hr,configured_slots F _ _ _ hs (phase_protected p),
    fun s=>configured_val F _ _ _ σ s (fun a ha=>(phase_protected p a ha).2),hi,ho⟩

end Mathproof.Problem18IMPBoundaryPhaseState20261002
end

-- Module 988/1686: Mathproof.Meta.Problem18IMPBoundaryPhaseValues20261002
section
namespace Mathproof.Problem18IMPBoundaryPhaseValues20261002
open Lax13Proofs.Imp
open Problem18IMPBoundaryPhaseMetadata20261002 Problem18IMPBoundaryPhaseState20261002
open Problem18IMPFieldLayout20261001

theorem basis_values (n e : Nat) (σ : Env) :
    (installed .basis n e σ).vars Problem18IMPBoundaryDependence20261001.gauss.WS=e+1 ∧
    (installed .basis n e σ).vars Problem18IMPBoundaryBasisVector20261002.L.bank=Problem18IMPBoundaryCyclicLayout20261002.seed n ∧
    (installed .basis n e σ).vars Problem18IMPBoundaryBasisVector20261002.L.Lr=n := by
  exact ⟨rfl,rfl,rfl⟩

theorem annihilator_values (n e : Nat) (σ : Env) :
    (installed .annihilator n e σ).vars Problem18IMPBoundaryDependence20261001.gauss.WS=e+1 ∧
    (installed .annihilator n e σ).vars Problem18IMPBoundaryDependence20261001.gauss.n=n ∧
    (installed .annihilator n e σ).vars Problem18IMPBoundaryDependence20261001.gauss.N=n ∧
    (installed .annihilator n e σ).vars Problem18IMPBoundaryKrylov20261001.sizeReg=n ∧
    (installed .annihilator n e σ).vars Problem18IMPBoundaryKrylov20261001.limitReg=n ∧
    (installed .annihilator n e σ).vars Problem18IMPBoundaryKrylov20261001.matrixReg=e+1+Problem18IMPBoundaryCyclicLayout20261002.matrix n*e ∧
    (installed .annihilator n e σ).vars Problem18IMPBoundaryKrylov20261001.tableReg=e+1+Problem18IMPBoundaryCyclicLayout20261002.orbit n*e ∧
    (installed .annihilator n e σ).vars Problem18IMPMatrixProductLoop20261001.workBase=e+1+Problem18IMPBoundaryCyclicLayout20261002.orbitWork n*e ∧
    (installed .annihilator n e σ).vars Problem18IMPBoundaryDependence20261001.strideReg=Problem18IMPBoundaryDependence20261001.maxLength n ∧
    (installed .annihilator n e σ).vars Problem18IMPBoundaryBanks20261002.table=Problem18IMPBoundaryCyclicLayout20261002.orbit n ∧
    (installed .annihilator n e σ).vars Problem18ClaudeIMPAnnihilatorMarshal20261002.aw.N=Problem18IMPBoundaryCyclicLayout20261002.capacity n ∧
    (installed .annihilator n e σ).vars Problem18ClaudeIMPAnnihilatorMarshal20261002.aw.out=Problem18IMPBoundaryCyclicLayout20261002.factor n := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem action_values (n e : Nat) (σ : Env) :
    (installed .action n e σ).vars Problem18IMPBoundaryHornerController20261002.q.WS=e+1 ∧
    (installed .action n e σ).vars Problem18IMPBoundaryHornerController20261002.q.N=n ∧
    (installed .action n e σ).vars Problem18IMPBoundaryHornerController20261002.q.c=Problem18IMPBoundaryCyclicLayout20261002.first n ∧
    (installed .action n e σ).vars Problem18IMPBoundaryHornerController20261002.q.n=Problem18IMPBoundaryCyclicLayout20261002.matrix n ∧
    (installed .action n e σ).vars Problem18IMPBoundaryHornerController20261002.q.u=Problem18IMPBoundaryCyclicLayout20261002.temp n ∧
    (installed .action n e σ).vars Problem18IMPBoundaryHornerController20261002.q.w=Problem18IMPBoundaryCyclicLayout20261002.seed n ∧
    (installed .action n e σ).vars Problem18IMPBoundaryHornerController20261002.q.i=Problem18IMPBoundaryCyclicLayout20261002.action n ∧
    (installed .action n e σ).vars Problem18IMPBoundaryHornerController20261002.q.f=Problem18IMPBoundaryCyclicLayout20261002.capacity n := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem factor_values (n e : Nat) (σ : Env) :
    (installed .newFactor n e σ).vars Problem18IMPBoundaryGCDCall20261002.q.WS=e+1 ∧
    (installed .newFactor n e σ).vars Problem18IMPBoundaryGCDCall20261002.q.n=Problem18IMPBoundaryCyclicLayout20261002.capacity n ∧
    (installed .newFactor n e σ).vars Problem18IMPBoundaryGCDCall20261002.pReg=Problem18IMPBoundaryCyclicLayout20261002.first n ∧
    (installed .newFactor n e σ).vars Problem18IMPBoundaryGCDCall20261002.gReg=Problem18IMPBoundaryCyclicLayout20261002.factor n ∧
    (installed .newFactor n e σ).vars Problem18IMPBoundaryGCDCall20261002.outReg=Problem18IMPBoundaryCyclicLayout20261002.divisor n := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem product_values (n e : Nat) (σ : Env) :
    (installed .multiply n e σ).vars Problem18IMPPolynomialProductCall20261002.WS=e+1 ∧
    (installed .multiply n e σ).vars Problem18IMPPolynomialProductCall20261002.sizeReg=Problem18IMPBoundaryCyclicLayout20261002.capacity n ∧
    (installed .multiply n e σ).vars Problem18ClaudeIMPToeplitzBank20261002.tw.Nr=Problem18IMPBoundaryCyclicLayout20261002.capacity n ∧
    (installed .multiply n e σ).vars Problem18ClaudeIMPToeplitzBank20261002.tw.pS=Problem18IMPBoundaryCyclicLayout20261002.first n ∧
    (installed .multiply n e σ).vars Problem18ClaudeIMPToeplitzBank20261002.tw.qS=Problem18IMPBoundaryCyclicLayout20261002.factor n ∧
    (installed .multiply n e σ).vars Problem18IMPPolynomialProductCall20261002.outputReg=Problem18IMPBoundaryCyclicLayout20261002.product n ∧
    (installed .multiply n e σ).vars Problem18IMPPolynomialProductCall20261002.scratchReg=Problem18IMPBoundaryCyclicLayout20261002.productWork n := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem protected_values (p : Phase) (n e : Nat) (σ : Env) :
    (installed p n e σ).vars dimName=σ.vars dimName ∧
    (installed p n e σ).vars indexName=σ.vars indexName ∧
    (installed p n e σ).vars workspaceName=σ.vars workspaceName ∧
    (installed p n e σ).vars canonical.e=σ.vars canonical.e ∧
    (installed p n e σ).vars canonical.p=σ.vars canonical.p ∧
    (installed p n e σ).vars canonical.modBase=σ.vars canonical.modBase := by
  repeat' apply And.intro
  all_goals apply configured_vars; cases p <;> decide

end Mathproof.Problem18IMPBoundaryPhaseValues20261002
end

-- Module 989/1686: Mathproof.Meta.Problem18IMPBoundaryInitialization20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace Mathproof.Problem18IMPBoundaryInitialization20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001
open Problem18ClaudeIMPBankLoad20261001 Problem18IMPBoundaryBasisVector20261002
open Problem18IMPBoundarySizeExpressions20261002 Problem18IMPBoundaryInstall20261002
open Problem18IMPBoundaryPhaseState20261002 Problem18IMPBoundaryPhaseMetadata20261002
open Problem18IMPBoundaryCyclicLayout20261002

def q : RNames := {Problem18IMPBoundaryDependence20261001.gauss with WS:=workspaceName}
def entries : Bool→List Entry
  | false=>[(L.bank,S.first),(L.Lr,S.capacity),
      (Problem18IMPBoundaryBasisVector20261002.indexReg,.add (.mul .dim .dim) .dim)]
  | true=>[(L.bank,S.candidate),(L.Lr,.dim)]
def allEntries := entries false++entries true
def boundExpression := allEntries.foldr (fun p s=>SizeExpr.add p.2 s) (.lit 0)
def setup (b : Bool) : Com := Problem18IMPBoundaryInstall20261002.program dimName canonical.e (entries b)
def state (b : Bool) (n e : Nat) (σ : Env) := configured (entries b) n e σ
def protectedNames := [workspaceName,dimName,indexName,canonical.e,canonical.p,canonical.modBase]
noncomputable def program : Com := .seq (setup false)
  (.seq (Problem18IMPBoundaryBasisVector20261002.program q)
    (.seq (setup true) (fillCom canonical q L)))
def setupCost (b : Bool) := Problem18IMPAssignments20261002.cost (commands dimName canonical.e (entries b))
def cost (e n : Nat) := setupCost false+
  (Problem18IMPBoundaryBasisVector20261002.cost e (capacity n)+(setupCost true+fillCost e n))

variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

theorem setup_run (b : Bool) {B n : Nat} {σ : Env}
    (hs : Slots F canonical workspaceName (slots n) B σ) (hn : σ.vars dimName=n)
    (hb : majorant boundExpression n F.e<B) :
    Run B (setup b) σ (state b n F.e σ) (setupCost b) ∧
      Slots F canonical workspaceName (slots n) B (state b n F.e σ) ∧
      (∀s,val F canonical workspaceName (state b n F.e σ) s=val F canonical workspaceName σ s) ∧
      (∀x∈protectedNames,(state b n F.e σ).vars x=σ.vars x) ∧
      (state b n F.e σ).inp=σ.inp ∧ (state b n F.e σ).out=σ.out := by
  have hword:∀p∈entries b,majorant p.2 n F.e<B:=by
    intro p hp
    apply (entry_majorant_le allEntries n F.e p ?_).trans_lt hb
    cases b
    · exact List.mem_append_left _ hp
    · exact List.mem_append_right _ hp
  obtain ⟨hr,hvars,ha,hi,ho⟩:=install_run dimName canonical.e (entries b) hn hs.base.degree
    (by cases b <;> decide) hword
  refine ⟨hr,configured_slots F _ _ _ hs (by cases b <;> decide),?_,?_,hi,ho⟩
  · intro s
    exact configured_val F _ _ _ σ s (by cases b <;> decide)
  · intro x hx
    apply configured_vars
    cases b <;> simp only [protectedNames,List.mem_cons,List.not_mem_nil,or_false] at hx <;>
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem polynomial_values (n e : Nat) (σ : Env) :
    (state false n e σ).vars L.bank=first n ∧
    (state false n e σ).vars L.Lr=capacity n ∧
    (state false n e σ).vars Problem18IMPBoundaryBasisVector20261002.indexReg=n*n+n := by
  exact ⟨rfl,rfl,rfl⟩

theorem vector_values (n e : Nat) (σ : Env) :
    (state true n e σ).vars L.bank=candidate n ∧ (state true n e σ).vars L.Lr=n := by
  exact ⟨rfl,rfl⟩

/-- The actual sweep seed is written from arbitrary prior cells: descending
polynomial one and the zero candidate vector, with every other cell preserved. -/
theorem initialize_run {B n : Nat} {σ : Env}
    (hs : Slots F canonical workspaceName (slots n) B σ)
    (hw : σ.vars workspaceName=F.e+1) (hn : σ.vars dimName=n)
    (hb : majorant boundExpression n F.e<B) :
    ∃τ,Run B program σ τ (cost F.e n) ∧
      Slots F canonical workspaceName (slots n) B τ ∧
      (∀i<capacity n,val F canonical workspaceName τ (first n+i)=
        (1:Polynomial K).coeff (capacity n-1-i)) ∧
      (∀i<n,val F canonical workspaceName τ (candidate n+i)=0) ∧
      (∀s<slots n,(s<first n ∨ first n+capacity n ≤ s) →
        (s<candidate n ∨ candidate n+n ≤ s) →
        val F canonical workspaceName τ s=val F canonical workspaceName σ s) ∧
      τ.vars workspaceName=F.e+1 ∧ τ.vars dimName=n ∧ τ.vars indexName=σ.vars indexName ∧
      (∀x∈protectedNames,τ.vars x=σ.vars x) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  let ξ:=state false n F.e σ
  obtain ⟨hsetup,hξ,hvξ,hvarsξ,hiξ,hoξ⟩:=setup_run F false hs hn hb
  obtain ⟨hp,hlen,hindex⟩:=polynomial_values n F.e σ
  have hlast:n*n+n<capacity n:=by unfold capacity;omega
  have hpolyfit:first n+capacity n ≤ slots n:=by
    simp only [slots,orbitWork,orbit,productWork,product,temp,action,matrix,seed,candidate,divisor,factor]
    omega
  have hvecfit:candidate n+n ≤ slots n:=by
    simp only [slots,orbitWork,orbit,productWork,product,temp,action,matrix,seed]
    omega
  have hpolybefore:first n+capacity n ≤ candidate n:=by unfold candidate divisor factor;omega
  obtain ⟨η,hbasis,hη,hpoly,hmemη,hvarsη,hiη,hoη⟩:=
    Problem18IMPBoundaryBasisVector20261002.program_run F q (by decide) (by decide) hξ
      hp hlen hindex hlast hpolyfit
  have hnη:η.vars dimName=n:=
    (hvarsη _ (by decide) (by decide)).trans ((hvarsξ _ (by simp [protectedNames])).trans hn)
  let ζ:=state true n F.e η
  obtain ⟨hsetup',hζ,hvζ,hvarsζ,hiζ,hoζ⟩:=setup_run F true hη hnη hb
  obtain ⟨hbase',hlen'⟩:=vector_values n F.e η
  obtain ⟨τ,hfill,hτ,hzero,hmemτ,hvarsτ,harrτ,hiτ,hoτ⟩:=
    fill_run (F:=F) (r:=canonical) q L (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hζ hbase' hlen' hvecfit
  simp only [q] at hpoly hmemη hmemτ hzero hτ
  have hprotected:∀x∈protectedNames,τ.vars x=σ.vars x:=by
    intro x hx
    have hxk:x≠L.k:=by simp only [protectedNames,List.mem_cons,List.not_mem_nil,or_false] at hx;rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have hxci:x≠L.ci:=by simp only [protectedNames,List.mem_cons,List.not_mem_nil,or_false] at hx;rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hvarsτ x hxk hxci).trans ((hvarsζ x hx).trans ((hvarsη x hxk hxci).trans (hvarsξ x hx)))
  refine ⟨τ,hsetup.seq (hbasis.seq (hsetup'.seq hfill)),hτ,?_,hzero,?_,
    (hprotected _ (by simp [protectedNames])).trans hw,
    (hprotected _ (by simp [protectedNames])).trans hn,hprotected _ (by simp [protectedNames]),
    hprotected,hiτ.trans (hiζ.trans (hiη.trans hiξ)),hoτ.trans (hoζ.trans (hoη.trans hoξ))⟩
  · intro i hi
    rw [hmemτ (first n+i) (by omega) (Or.inl (by omega)),hvζ]
    have hpv:=hpoly (⟨i,hi⟩:Fin (capacity n))
    change val F canonical workspaceName η (first n+i)=_ at hpv
    rw [hpv]
    by_cases he:i=n*n+n
    · have hfin:(⟨i,hi⟩:Fin (capacity n))=⟨n*n+n,hlast⟩:=Fin.ext he
      simp [he,hfin,Polynomial.coeff_one,capacity]
    · have hfin:(⟨i,hi⟩:Fin (capacity n))≠⟨n*n+n,hlast⟩:=by intro h;exact he (congrArg Fin.val h)
      have hdeg:capacity n-1-i≠0:=by unfold capacity at *;omega
      simp [Pi.single_apply,hfin,Ne.symm hfin,Polynomial.coeff_one,hdeg]
  · intro s hsn hpout hvout
    rw [hmemτ s hsn hvout,hvζ,hmemη s hsn hpout,hvξ]
end Mathproof.Problem18IMPBoundaryInitialization20261002
end

-- Module 990/1686: Mathproof.Meta.Problem18IMPBoundarySweepState20261002
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18IMPBoundarySweepState20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18IMPBoundarySizeExpressions20261002
open Problem18IMPBoundaryPhaseMetadata20261002 Problem18IMPBoundaryPhaseState20261002
open Problem18IMPBoundaryCyclicLayout20261002

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

structure Core (B : Nat) {n : Nat} (S : Matrix (Fin n) (Fin n) K) (σ : Env) : Prop where
  slots : Slots F canonical workspaceName (Problem18IMPBoundaryCyclicLayout20261002.slots n) B σ
  workspace : σ.vars workspaceName=F.e+1
  dimension : σ.vars dimName=n
  modulus : σ.vars canonical.modBase=0
  length : (σ.arrs canonical.mem).length=F.e+1+Problem18IMPBoundaryCyclicLayout20261002.slots n*F.e
  matrix : ∀i j:Fin n,val F canonical workspaceName σ
    (Problem18IMPBoundaryCyclicLayout20261002.matrix n+i.val*n+j.val)=S i j

structure State (B : Nat) {n : Nat} (S : Matrix (Fin n) (Fin n) K) (i : Nat) (σ : Env)
    extends Core F B S σ : Prop where
  index : σ.vars indexName=i
  index_le : i≤n
  vector : ∀j:Fin n,val F canonical workspaceName σ (candidate n+j.val)=
    (Problem18DeterministicCyclicSweep20261001.sweep S.toLin' i).1 j
  polynomial : ∀j<capacity n,val F canonical workspaceName σ (first n+j)=
    (Problem18DeterministicCyclicSweep20261001.sweep S.toLin' i).2.coeff (capacity n-1-j)

noncomputable def initialProgram : Com := .seq Problem18IMPBoundaryInitialization20261002.program
  (.assign indexName (.lit 0))
def initializeCost (e n : Nat) := Problem18IMPBoundaryInitialization20261002.cost e n+2

/-- The sweep invariant is established by literal writes from arbitrary prior
coefficient/vector buffers; only the actual input matrix is retained. -/
theorem initialize_run {B n : Nat} {S : Matrix (Fin n) (Fin n) K} {σ : Env}
    (h : Core F B S σ)
    (hb : majorant Problem18IMPBoundaryInitialization20261002.boundExpression n F.e < B) :
    ∃τ,Run B initialProgram σ τ (initializeCost F.e n) ∧ State F B S 0 τ ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨ξ,hr,hξ,hpoly,hvec,hmem,hw,hn,_,hprotected,hi,ho⟩:=
    Problem18IMPBoundaryInitialization20261002.initialize_run F h.slots h.workspace h.dimension hb
  have hpos : 0<B := by have hh:=h.slots.slots_word;omega
  let τ:=ξ.setVar indexName 0
  have hiRun : Run B (.assign indexName (.lit 0)) ξ τ 2 := Run.assign (evalB_lit hpos)
  have hCore : Core F B S τ := by
    refine ⟨Slots.setVar F canonical hξ (by decide) (by decide) 0,?_,?_,?_,?_,?_⟩
    · simpa only [τ,vars_setVar,if_neg (by decide : workspaceName≠indexName)] using hw
    · simpa only [τ,vars_setVar,if_neg (by decide : dimName≠indexName)] using hn
    · simp only [τ,vars_setVar,if_neg (by decide : canonical.modBase≠indexName)]
      exact (hprotected _ (by simp [Problem18IMPBoundaryInitialization20261002.protectedNames])).trans h.modulus
    · rw [show τ.arrs=ξ.arrs from rfl,(run_frame hr).2.2.1 canonical.mem]
      exact h.length
    · intro i j
      rw [val_setVar F canonical (by decide)]
      obtain ⟨_,_,_,_,_,hf,hg,hd,hv,hz,hm,ha,ht,hp,hw',hor,hsl⟩:=allocation n
      have hh:=Nat.mul_le_mul_right n (Nat.succ_le_of_lt i.isLt)
      have hj:=j.isLt
      simp only [Nat.succ_mul] at hh
      rw [hmem _ (by omega) (Or.inr (by omega)) (Or.inr (by omega))]
      exact h.matrix i j
  refine ⟨τ,hr.seq hiRun,⟨hCore,by simp [τ],Nat.zero_le n,?_,?_⟩,hi,ho⟩
  · intro j
    rw [val_setVar F canonical (by decide),hvec j.val j.isLt]
    rfl
  · intro j hj
    rw [val_setVar F canonical (by decide),hpoly j hj]
    rfl

/-- Standard native execution transport: concrete callers supply their audited
Run and literal no-write property; no implementation is assumed. -/
theorem Core.transport_run {B n : Nat} {S : Matrix (Fin n) (Fin n) K}
    {σ τ : Env} {c : Com} {t : Nat} (h : Core F B S σ) (hr : Run B c σ τ t)
    (ht : Slots F canonical workspaceName (Problem18IMPBoundaryCyclicLayout20261002.slots n) B τ)
    (hw : τ.vars workspaceName=F.e+1) (hn : τ.vars dimName=n)
    (hno : canonical.modBase∉scalarWrites c)
    (hm : ∀i j:Fin n,val F canonical workspaceName τ
      (Problem18IMPBoundaryCyclicLayout20261002.matrix n+i.val*n+j.val)=
      val F canonical workspaceName σ
      (Problem18IMPBoundaryCyclicLayout20261002.matrix n+i.val*n+j.val)) : Core F B S τ := by
  refine ⟨ht,hw,hn,((run_frame hr).1 _ hno).trans h.modulus,?_,?_⟩
  · rw [(run_frame hr).2.2.1 canonical.mem];exact h.length
  · intro i j;exact (hm i j).trans (h.matrix i j)

/-- Fixed numeric positions of original-matrix entries are in the protected
persistent interval used by every child program. -/
theorem matrix_address_bounds {n : Nat} (i j : Fin n) :
    first n+capacity n ≤ Problem18IMPBoundaryCyclicLayout20261002.matrix n+i.val*n+j.val ∧
    candidate n+n ≤ Problem18IMPBoundaryCyclicLayout20261002.matrix n+i.val*n+j.val ∧
    divisor n+capacity n ≤ Problem18IMPBoundaryCyclicLayout20261002.matrix n+i.val*n+j.val ∧
    Problem18IMPBoundaryCyclicLayout20261002.matrix n+i.val*n+j.val < action n := by
  obtain ⟨_,_,_,_,_,hf,hg,hd,hv,hz,hm,ha,ht,hp,hw,ho,hs⟩:=allocation n
  have hi:=Nat.mul_le_mul_right n (Nat.succ_le_of_lt i.isLt)
  simp only [Nat.succ_mul] at hi
  have hj:=j.isLt
  omega

end Mathproof.Problem18IMPBoundarySweepState20261002
end

-- Module 991/1686: Mathproof.Meta.Problem18IMPBoundaryFactorPhase20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
namespace Mathproof.Problem18IMPBoundaryFactorPhase20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning Polynomial
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18IMPBoundarySizeExpressions20261002
open Problem18IMPBoundaryPhaseMetadata20261002 Problem18IMPBoundaryPhaseState20261002
open Problem18IMPBoundaryPhaseValues20261002 Problem18IMPBoundaryGCDCall20261002
open Problem18IMPBoundaryCyclicLayout20261002

noncomputable def program : Com := .seq (Problem18IMPBoundaryPhaseMetadata20261002.program .newFactor)
  Problem18IMPBoundaryNewFactor20261002.program
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)
noncomputable def cost (n : Nat) :=
  Problem18IMPAssignments20261002.cost
    (Problem18IMPBoundaryInstall20261002.commands dimName canonical.e (entries .newFactor))+
    Problem18IMPBoundaryNewFactor20261002.cost F (capacity n)

/-- The arithmetic phase consumes ordinary persistent polynomial buffers and
performs the actual setup, GCD and exact division in the common sweep layout. -/
theorem program_run {B n : Nat} {P Q : K[X]} {σ : Env}
    (hs : Slots F canonical workspaceName (slots n) B σ)
    (hw : σ.vars workspaceName=F.e+1) (hn : σ.vars dimName=n)
    (hb : majorant (boundExpression .newFactor) n F.e < B)
    (hP : ∀i<capacity n,val F canonical workspaceName σ (first n+i)=P.coeff (capacity n-1-i))
    (hQ : ∀i<capacity n,val F canonical workspaceName σ (factor n+i)=Q.coeff (capacity n-1-i))
    (hPd : P=0 ∨ P.natDegree<capacity n) (hQd : Q.natDegree<capacity n) (hQ0 : Q≠0) :
    ∃τ,Run B program σ τ (cost F n) ∧ Slots F canonical workspaceName (slots n) B τ ∧
      (∀i<capacity n,val F canonical workspaceName τ (factor n+i)=
        (Problem18DeterministicCyclicSweep20261001.newFactor P Q).coeff (capacity n-1-i)) ∧
      (∀s<slots n,first n ≤ s → (s<factor n ∨ factor n+capacity n ≤ s) →
        (s<divisor n ∨ divisor n+capacity n ≤ s) →
        val F canonical workspaceName τ s=val F canonical workspaceName σ s) ∧
      τ.vars workspaceName=F.e+1 ∧ τ.vars dimName=n ∧
      τ.vars indexName=σ.vars indexName ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  let ξ:=installed .newFactor n F.e σ
  obtain ⟨hr,hξ,hm,hxi,hxo⟩:=setup_state F .newFactor hs hn hb
  obtain ⟨hws,hN,hp,hg,hd⟩:=factor_values n F.e σ
  obtain ⟨hnd,hid,hwd,_,_,_⟩:=protected_values .newFactor n F.e σ
  have hwξ : ξ.vars workspaceName=F.e+1 := hwd.trans hw
  have he : ξ.vars q.WS=ξ.vars workspaceName := hws.trans hwξ.symm
  have hgs : Slots F canonical q.WS (slots n) B ξ := slots_alias F hξ (by decide) he
  have hvals (s : Nat) : val F canonical q.WS ξ s=val F canonical workspaceName σ s := by
    rw [val_alias F he]; exact hm s
  have hbounds : 5+capacity n+capacity n+capacity n+capacity n ≤ first n ∧
      Problem18ClaudeIMPPivot20261001.rowStart (2*capacity n+capacity n) (capacity n) ≤ first n ∧
      first n+capacity n ≤ slots n ∧ factor n+capacity n ≤ slots n ∧
      divisor n+capacity n ≤ slots n := by
    obtain ⟨_,_,h4,hbank,_,hf,hg,hd,hv,hz,hm,ha,ht,hprod,hw',ho,hs'⟩:=allocation n
    have hbank' : Problem18ClaudeIMPPivot20261001.rowStart
        (2*capacity n+capacity n) (capacity n) ≤ first n := by
      simpa only [show 2*capacity n+capacity n=3*capacity n by omega] using hbank
    repeat' apply And.intro
    all_goals omega
  obtain ⟨τ,hr',ht,hval,hmem,hvars,_,hti,hto⟩:=
    Problem18IMPBoundaryNewFactor20261002.program_run F hgs hN hp hg hd
      (by omega) hbounds.1 (by unfold Problem18IMPBoundaryCyclicLayout20261002.factor;omega) (by unfold divisor Problem18IMPBoundaryCyclicLayout20261002.factor;omega)
      (by unfold Problem18IMPBoundaryCyclicLayout20261002.factor;omega) (by unfold divisor Problem18IMPBoundaryCyclicLayout20261002.factor;omega)
      hbounds.2.2.1 hbounds.2.2.2.1 hbounds.2.2.2.2 (Or.inl le_rfl)
      (by intro i hi;rw [hvals];exact hP i hi)
      (by intro i hi;rw [hvals];exact hQ i hi) hPd hQd hQ0
  have hv (x : String) (hx:x∉regNames canonical) (hxq:x∉q.list)
      (hxc:x≠ci) (hxk:x≠counter) (hxt:x∉Problem18ClaudeIMPToeplitzBank20261002.tw.list) :
      τ.vars x=ξ.vars x := hvars x hx hxq hxc hxk hxt
  have hwt : τ.vars workspaceName=F.e+1 :=
    (hv _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hwξ
  have hwq : τ.vars q.WS=F.e+1 := ((run_frame hr').1 q.WS (by decide)).trans hws
  have ha : τ.vars workspaceName=τ.vars q.WS := hwt.trans hwq.symm
  refine ⟨τ,hr.seq hr',slots_alias F ht (by decide) ha,?_,?_,hwt,
    (hv _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hnd.trans hn),
    (hv _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hid,
    hti.trans hxi,hto.trans hxo⟩
  · intro i hi
    rw [val_alias F ha]
    exact hval i hi
  · intro s hs' hsf hsg hsd
    rw [val_alias F ha,hmem s hs' (by omega) (by omega) hsg hsd,hvals]

end Mathproof.Problem18IMPBoundaryFactorPhase20261002
end

-- Module 992/1686: Mathproof.Meta.Problem18IMPBoundaryActionPreparation20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
namespace Mathproof.Problem18IMPBoundaryActionPreparation20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudePolyExprCom20261001
open Problem18IMPBoundarySizeExpressions20261002 Problem18IMPBoundaryInstall20261002
open Problem18IMPBoundaryPhaseMetadata20261002 Problem18IMPBoundaryPhaseState20261002
open Problem18IMPBoundaryPhaseValues20261002 Problem18IMPBoundaryCyclicLayout20261002

def zeroName := "P18.boundary.action.zero.index"
def zeroProgram : Com := constLoadE canonical Problem18IMPBoundaryHornerController20261002.q zeroName (.lit 0) (.lit 0)
def program : Com := .seq (Problem18IMPBoundaryPhaseMetadata20261002.program .action) zeroProgram
def cost (e : Nat) := Problem18IMPAssignments20261002.cost
    (commands dimName canonical.e (entries .action))+constCostE (.lit 0) (.lit 0) e

variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

/-- Construct the actual Horner input, including its zero cell, from the common
sweep workspace. All numeric child layout premises are discharged here. -/
theorem prepare_run {B n : Nat} {σ : Env}
    (hs : Slots F canonical workspaceName (slots n) B σ)
    (hw : σ.vars workspaceName=F.e+1) (hn : σ.vars dimName=n)
    (hmod : σ.vars canonical.modBase=0)
    (hlen : (σ.arrs canonical.mem).length=F.e+1+slots n*F.e)
    (hb : majorant (boundExpression .action) n F.e < B) :
    ∃τ,Run B program σ τ (cost F.e) ∧ Problem18IMPBoundaryHornerController20261002.Input F (slots n) B τ ∧
      (∀x,x≠zeroName → τ.vars x=(installed .action n F.e σ).vars x) ∧
      (∀s<slots n,s≠0 → val F canonical Problem18IMPBoundaryHornerController20261002.q.WS τ s=val F canonical workspaceName σ s) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  let ξ:=installed .action n F.e σ
  obtain ⟨hr,hξ,hm,hxi,hxo⟩:=setup_state F .action hs hn hb
  obtain ⟨hws,hN,hc,hnm,hu,hwv,hi,hf⟩:=action_values n F.e σ
  obtain ⟨_,_,hwd,_,_,hmd⟩:=protected_values .action n F.e σ
  have he : ξ.vars Problem18IMPBoundaryHornerController20261002.q.WS=ξ.vars workspaceName := hws.trans (hwd.trans hw).symm
  have hslots : Slots F canonical Problem18IMPBoundaryHornerController20261002.q.WS (slots n) B ξ := slots_alias F hξ (by decide) he
  have hpos : 0<slots n := by unfold slots;omega
  have hword:=hs.slots_word
  obtain ⟨τ,hz,ht,hzero,hmem,hvars,_,hti,hto⟩:=constE_run (F:=F) (r:=canonical)
    Problem18IMPBoundaryHornerController20261002.q zeroName (by decide) (by decide) [] (by simp) (.lit 0) trivial hslots
    (evalB_lit (by omega)) hpos (.lit 0) [] (by simp) trivial (evalB_lit (by omega)) F.prime.pos
  have hwst : τ.vars Problem18IMPBoundaryHornerController20261002.q.WS=F.e+1 := (hvars _ (by decide)).trans hws
  have hNt : τ.vars Problem18IMPBoundaryHornerController20261002.q.N=n := (hvars _ (by decide)).trans hN
  have hct : τ.vars Problem18IMPBoundaryHornerController20261002.q.c=first n := (hvars _ (by decide)).trans hc
  have hmt : τ.vars Problem18IMPBoundaryHornerController20261002.q.n=matrix n := (hvars _ (by decide)).trans hnm
  have hut : τ.vars Problem18IMPBoundaryHornerController20261002.q.u=temp n := (hvars _ (by decide)).trans hu
  have hzt : τ.vars Problem18IMPBoundaryHornerController20261002.q.w=seed n := (hvars _ (by decide)).trans hwv
  have hit : τ.vars Problem18IMPBoundaryHornerController20261002.q.i=action n := (hvars _ (by decide)).trans hi
  have hft : τ.vars Problem18IMPBoundaryHornerController20261002.q.f=capacity n := (hvars _ (by decide)).trans hf
  obtain ⟨_,h6,_,_,_,hfirst,hfactor,hdivisor,hcandidate,hseed,hmatrix,haction,htemp,hproduct,hwork,horbit,hslotsEq⟩:=allocation n
  have hlength : (τ.arrs canonical.mem).length=F.e+1+slots n*F.e := by
    rw [(run_frame hz).2.2.1 canonical.mem]
    exact hlen
  have hInput : Problem18IMPBoundaryHornerController20261002.Input F (slots n) B τ := by
    refine ⟨ht,(hvars _ (by decide)).trans (hmd.trans hmod),hwst,hlength,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [hft];omega
    · rw [hct];omega
    · rw [hct,hft,hzt];omega
    · rw [hzt,hNt,hmt];omega
    · rw [hmt,hNt,hit];omega
    · rw [hit,hNt,hut];omega
    · rw [hut,hNt];omega
    · rw [hvars _ (by decide),hNt];rfl
    · rw [hvars _ (by decide),hNt];rfl
    · rw [hvars _ (by decide)];rfl
    · unfold Problem18IMPBoundaryHornerController20261002.byte
      rw [hvars _ (by decide),hwst,hut,hNt]
      change F.e+1+product n*F.e=F.e+1+(temp n+n)*F.e
      rw [htemp]
    · simpa only [Nat.cast_zero] using hzero
  refine ⟨τ,hr.seq hz,hInput,hvars,?_,hti.trans hxi,hto.trans hxo⟩
  intro s hs' hne
  rw [hmem s hs' hne,val_alias F he]
  exact hm s

end Mathproof.Problem18IMPBoundaryActionPreparation20261002
end

-- Module 993/1686: Mathproof.Meta.Problem18IMPBoundaryActionPhase20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
namespace Mathproof.Problem18IMPBoundaryActionPhase20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18IMPBoundarySizeExpressions20261002
open Problem18IMPBoundaryPhaseMetadata20261002 Problem18IMPBoundaryPhaseState20261002
open Problem18IMPBoundaryPhaseValues20261002 Problem18IMPBoundaryCyclicLayout20261002

noncomputable def program : Com := .seq Problem18IMPBoundaryActionPreparation20261002.program
  Problem18IMPBoundaryActionAdd20261002.program
variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)
noncomputable def matrixValue (σ : Env) (n : Nat) : Matrix (Fin n) (Fin n) K :=
  fun i j=>val F canonical workspaceName σ (matrix n+i.val*n+j.val)
noncomputable def seedValue (σ : Env) (n : Nat) : Fin n→K :=
  fun i=>val F canonical workspaceName σ (seed n+i.val)
def cost (n : Nat) := Problem18IMPBoundaryActionPreparation20261002.cost F.e+
  Problem18IMPBoundaryActionAdd20261002.cost F n (capacity n)

/-- Actual setup, zero-store, Horner action and addition perform the vector
component of one cyclic-sweep update on the original persistent matrix/vector. -/
theorem program_run {B n : Nat} {p : Polynomial K} {σ : Env}
    (hs : Slots F canonical workspaceName (slots n) B σ)
    (hw : σ.vars workspaceName=F.e+1) (hn : σ.vars dimName=n)
    (hmod : σ.vars canonical.modBase=0)
    (hlen : (σ.arrs canonical.mem).length=F.e+1+slots n*F.e)
    (hb : majorant (boundExpression .action) n F.e < B)
    (htail : ∀i,capacity n ≤ i → p.coeff i=0)
    (hcoeff : ∀j<capacity n,val F canonical workspaceName σ (first n+j)=p.coeff (capacity n-1-j)) :
    ∃τ,Run B program σ τ (cost F n) ∧ Slots F canonical workspaceName (slots n) B τ ∧
      (∀i:Fin n,val F canonical workspaceName τ (candidate n+i.val)=
        val F canonical workspaceName σ (candidate n+i.val)+
        ((Polynomial.aeval (matrixValue F σ n).toLin' p) (seedValue F σ n)) i) ∧
      (∀s<action n,first n ≤ s → (s<candidate n ∨ candidate n+n ≤ s) →
        val F canonical workspaceName τ s=val F canonical workspaceName σ s) ∧
      τ.vars workspaceName=F.e+1 ∧ τ.vars dimName=n ∧ τ.vars indexName=σ.vars indexName ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨ρ,hr,hρ,hvars,hmem,hri,hro⟩:=Problem18IMPBoundaryActionPreparation20261002.prepare_run F
    hs hw hn hmod hlen hb
  obtain ⟨hws,hN,hc,hnm,hu,hwv,hi,hf⟩:=action_values n F.e σ
  obtain ⟨hnd,hid,hwd,_,_,_⟩:=protected_values .action n F.e σ
  have hNt : ρ.vars Problem18IMPBoundaryHornerController20261002.q.N=n := (hvars _ (by decide)).trans hN
  have hct : ρ.vars Problem18IMPBoundaryHornerController20261002.q.c=first n := (hvars _ (by decide)).trans hc
  have hmt : ρ.vars Problem18IMPBoundaryHornerController20261002.q.n=matrix n := (hvars _ (by decide)).trans hnm
  have hzt : ρ.vars Problem18IMPBoundaryHornerController20261002.q.w=seed n := (hvars _ (by decide)).trans hwv
  have hit : ρ.vars Problem18IMPBoundaryHornerController20261002.q.i=action n := (hvars _ (by decide)).trans hi
  have hft : ρ.vars Problem18IMPBoundaryHornerController20261002.q.f=capacity n := (hvars _ (by decide)).trans hf
  have hv : ρ.vars Problem18IMPBoundaryActionAdd20261002.vectorReg=candidate n := by
    rw [hvars _ (by decide)];rfl
  obtain ⟨_,h6,_,_,_,hfirst,hfactor,hdivisor,hcandidate,hseed,hmatrix,haction,htemp,hproduct,hwork,horbit,hslotsEq⟩:=allocation n
  have hmatEq : Problem18IMPBoundaryHornerController20261002.matrix F ρ n=matrixValue F σ n := by
    ext i j
    simp only [Problem18IMPBoundaryHornerController20261002.matrix,matrixValue,hmt]
    apply hmem
    · have hh:=Nat.mul_le_mul_right n (Nat.succ_le_of_lt i.isLt)
      have hj:=j.isLt
      simp only [Nat.succ_mul] at hh
      omega
    · omega
  have hzEq : Problem18IMPBoundaryHornerController20261002.vector F ρ (ρ.vars Problem18IMPBoundaryHornerController20261002.q.w) n=seedValue F σ n := by
    funext i
    simp only [Problem18IMPBoundaryHornerController20261002.vector,seedValue,hzt]
    apply hmem <;> have hh:=i.isLt <;> omega
  obtain ⟨τ,hr',hτ,hval,hframe,hti,hto⟩:=Problem18IMPBoundaryActionAdd20261002.program_run F hρ hv
    (by omega) (by rw [hNt,hmt];omega) p (by simpa only [hft] using htail)
    (by intro j hj;rw [hct,hft,hmem _ (by rw [hft] at hj;omega) (by omega)];exact hcoeff j (by rwa [hft] at hj))
  have hwt : τ.vars workspaceName=F.e+1 :=
    ((run_frame hr').1 _ (by decide)).trans ((hvars _ (by decide)).trans (hwd.trans hw))
  have hwq : τ.vars Problem18IMPBoundaryHornerController20261002.q.WS=F.e+1 :=
    ((run_frame hr').1 _ (by decide)).trans ((hvars _ (by decide)).trans hws)
  have hwa : τ.vars workspaceName=τ.vars Problem18IMPBoundaryHornerController20261002.q.WS := hwt.trans hwq.symm
  refine ⟨τ,?_,slots_alias F hτ (by decide) hwa,?_,?_,hwt,
    ((run_frame hr').1 _ (by decide)).trans ((hvars _ (by decide)).trans (hnd.trans hn)),
    ((run_frame hr').1 _ (by decide)).trans ((hvars _ (by decide)).trans hid),
    hti.trans hri,hto.trans hro⟩
  · have hh:=hr.seq hr'
    simpa only [hNt,hft,cost,program] using hh
  · rw [hNt] at hval
    intro i
    rw [val_alias F hwa,hval i,hmatEq,hzEq,hmem _ (by have hh:=i.isLt;omega) (by omega)]
  · intro s hs' hlo hsep
    rw [val_alias F hwa,hframe s (by rwa [hit]) (by simpa only [hNt] using hsep)
      (by omega) (by omega) (by omega) (by omega) (by omega),hmem s (by omega) (by omega)]

end Mathproof.Problem18IMPBoundaryActionPhase20261002
end

-- Module 994/1686: Mathproof.Meta.Problem18IMPBoundaryProductPhase20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
namespace Mathproof.Problem18IMPBoundaryProductPhase20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18IMPBoundarySizeExpressions20261002
open Problem18IMPBoundaryPhaseMetadata20261002 Problem18IMPBoundaryPhaseState20261002
open Problem18IMPBoundaryPhaseValues20261002 Problem18IMPBoundaryCyclicLayout20261002

noncomputable def program : Com := .seq (Problem18IMPBoundaryPhaseMetadata20261002.program .multiply)
  Problem18IMPPolynomialMultiply20261002.program
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)
noncomputable def cost (n : Nat) := Problem18IMPAssignments20261002.cost
    (Problem18IMPBoundaryInstall20261002.commands dimName canonical.e (entries .multiply))+
    Problem18IMPPolynomialMultiply20261002.budget F (capacity n)

/-- The final arithmetic phase executes the native product after installing its
actual dimensions and pointers; all persistent cells except f are protected. -/
theorem program_run {B n : Nat} {P Q : Polynomial K} {σ : Env}
    (hs : Slots F canonical workspaceName (slots n) B σ)
    (hw : σ.vars workspaceName=F.e+1) (hn : σ.vars dimName=n)
    (hmod : σ.vars canonical.modBase=0)
    (hlen : (σ.arrs canonical.mem).length=F.e+1+slots n*F.e)
    (hb : majorant (boundExpression .multiply) n F.e < B)
    (hP : ∀i<capacity n,val F canonical workspaceName σ (first n+i)=P.coeff (capacity n-1-i))
    (hQ : ∀i<capacity n,val F canonical workspaceName σ (factor n+i)=Q.coeff (capacity n-1-i))
    (hPd : P.degree<capacity n) (hQd : Q.degree<capacity n) (hPQ : (P*Q).degree<capacity n) :
    ∃τ,Run B program σ τ (cost F n) ∧ Slots F canonical workspaceName (slots n) B τ ∧
      (∀i<capacity n,val F canonical workspaceName τ (first n+i)=(P*Q).coeff (capacity n-1-i)) ∧
      (∀s<product n,first n ≤ s → (s<first n ∨ first n+capacity n ≤ s) →
        val F canonical workspaceName τ s=val F canonical workspaceName σ s) ∧
      τ.vars workspaceName=F.e+1 ∧ τ.vars dimName=n ∧ τ.vars indexName=σ.vars indexName ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  let ξ:=installed .multiply n F.e σ
  obtain ⟨hr,hξ,hm,hxi,hxo⟩:=setup_state F .multiply hs hn hb
  obtain ⟨hws,hsize,hN,hp,hq,ho,hk⟩:=product_values n F.e σ
  obtain ⟨hnd,hid,hwd,_,_,hmd⟩:=protected_values .multiply n F.e σ
  have hwξ : ξ.vars workspaceName=F.e+1 := hwd.trans hw
  have he : ξ.vars Problem18IMPPolynomialProductCall20261002.WS=ξ.vars workspaceName := hws.trans hwξ.symm
  have hgs : Slots F canonical Problem18IMPPolynomialProductCall20261002.WS (slots n) B ξ := slots_alias F hξ (by decide) he
  have hvals (s : Nat) : val F canonical Problem18IMPPolynomialProductCall20261002.WS ξ s=val F canonical workspaceName σ s := by
    rw [val_alias F he];exact hm s
  obtain ⟨_,_,_,hbank,_,hf,hg,hd,hv,hz,hmat,ha,ht,hprod,hwk,horb,hsl⟩:=allocation n
  have hbank' : Problem18ClaudeIMPPivot20261001.rowStart
      (2*capacity n+capacity n) (capacity n) ≤ first n := by
    simpa only [show 2*capacity n+capacity n=3*capacity n by omega] using hbank
  obtain ⟨τ,hr',hτ,hval,hmem,hvars,hti,hto⟩:=Problem18IMPPolynomialMultiply20261002.multiply_run F
    hgs (hmd.trans hmod) hws hlen hN hsize hp hq ho hk hbank'
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    P Q hPd hQd
    (by intro i;rw [hvals,hP _ (by omega)];congr 1;omega)
    (by intro i;rw [hvals,hQ _ (by omega)];congr 1;omega) hPQ
  have hwt : τ.vars workspaceName=F.e+1 := (hvars _ (by decide)).trans hwξ
  have hwq : τ.vars Problem18IMPPolynomialProductCall20261002.WS=F.e+1 := (hvars _ (by decide)).trans hws
  have hwa : τ.vars workspaceName=τ.vars Problem18IMPPolynomialProductCall20261002.WS := hwt.trans hwq.symm
  refine ⟨τ,hr.seq hr',slots_alias F hτ (by decide) hwa,?_,?_,hwt,
    (hvars _ (by decide)).trans (hnd.trans hn),(hvars _ (by decide)).trans hid,
    hti.trans hxi,hto.trans hxo⟩
  · intro i hi
    rw [val_alias F hwa]
    exact hval i hi
  · intro s hs' hlo hsep
    rw [val_alias F hwa,hmem s (by omega) (by omega) hs' hsep,hvals]

end Mathproof.Problem18IMPBoundaryProductPhase20261002
end

-- Module 995/1686: Mathproof.Meta.Problem18IMPBoundaryUpdateTail20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace Mathproof.Problem18IMPBoundaryUpdateTail20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18IMPBoundarySizeExpressions20261002
open Problem18IMPBoundaryPhaseMetadata20261002 Problem18IMPBoundaryPhaseState20261002
open Problem18IMPBoundaryCyclicLayout20261002 Problem18IMPBoundarySweepState20261002
open Problem18DeterministicCyclicSweep20261001 Problem18VectorAnnihilator20261001

noncomputable def program : Com := .seq Problem18IMPBoundaryFactorPhase20261002.program (.seq Problem18IMPBoundaryActionPhase20261002.program
  (.seq Problem18IMPBoundaryProductPhase20261002.program (.assign indexName (.bin .add (.var indexName) (.lit 1)))))
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)
noncomputable def cost (n : Nat) := Problem18IMPBoundaryFactorPhase20261002.cost F n+(Problem18IMPBoundaryActionPhase20261002.cost F n+(Problem18IMPBoundaryProductPhase20261002.cost F n+4))

/-- The actual arithmetic suffix updates both components of the sweep and its
outer index. The seed/annihilator premises describe actual input buffers and are
provided by the preceding native seed and annihilator phases. -/
theorem update_run {B n i : Nat} {S : Matrix (Fin n) (Fin n) K} {σ : Env}
    (h : State F B S i σ) (hi : i<n)
    (hseed : ∀j:Fin n,val F canonical workspaceName σ (seed n+j.val)=
      ((Pi.single (⟨i,hi⟩:Fin n) (1:K)):Fin n→K) j)
    (hann : ∀j<capacity n,val F canonical workspaceName σ (factor n+j)=
      (vectorAnnihilator S.toLin' (Pi.single (⟨i,hi⟩:Fin n) 1)).coeff (capacity n-1-j))
    (hbF : majorant (boundExpression .newFactor) n F.e < B)
    (hbA : majorant (boundExpression .action) n F.e < B)
    (hbP : majorant (boundExpression .multiply) n F.e < B) :
    ∃τ,Run B program σ τ (cost F n) ∧ State F B S (i+1) τ ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  let z : Fin n→K:=Pi.single (⟨i,hi⟩:Fin n) 1
  let P:Polynomial K:=(sweep S.toLin' i).2
  let G:=vectorAnnihilator S.toLin' z
  let Q:=newFactor P G
  obtain ⟨hN,h6,_,_,_,hfirst,hfactor,hdivisor,hcandidate,hseedPos,hmatrix,haction,htemp,hproduct,hwork,horbit,hslotsEq⟩:=allocation n
  have hpdeg:P.natDegree<capacity n := by
    have hh:=sweep_degree_le S.toLin' i
    have hm:=Nat.mul_le_mul_right n (Nat.le_of_lt hi)
    change P.natDegree ≤ i*n at hh
    unfold capacity
    omega
  have hgmon : G.Monic := (vectorAnnihilator_correct S.toLin' z).1
  have hgdeg : G.natDegree<capacity n := (vectorAnnihilator_degree_le S.toLin' z).trans_lt hN
  have hqdeg : Q.natDegree<capacity n :=
    ((Polynomial.natDegree_le_of_dvd (newFactor_dvd_right hgmon.ne_zero) hgmon.ne_zero).trans
      (vectorAnnihilator_degree_le S.toLin' z)).trans_lt hN
  have hpqdeg : (P*Q).natDegree<capacity n := update_degree_fits S.toLin' hi z
  obtain ⟨ρ,hr,hρ,hQ,hmemF,hwρ,hnρ,hiρ,hri,hro⟩:=Problem18IMPBoundaryFactorPhase20261002.program_run F
    h.slots h.workspace h.dimension hbF h.polynomial hann (Or.inr hpdeg) hgdeg hgmon.ne_zero
  have hFframe (s : Nat) (hs:s<action n) (hlo:first n ≤ s)
      (hkeep:s<factor n ∨ candidate n ≤ s) :
      val F canonical workspaceName ρ s=val F canonical workspaceName σ s := by
    exact hmemF s (by omega) hlo (by rcases hkeep with hl|hh <;> omega)
      (by rcases hkeep with hl|hh <;> omega)
  have coreρ : Core F B S ρ := Core.transport_run F h.toCore hr hρ hwρ hnρ (by decide) (by
    intro j k
    have hh:=matrix_address_bounds j k
    exact hFframe _ hh.2.2.2 (by omega) (Or.inr (by omega)))
  have hcoeffρ : ∀j<capacity n,val F canonical workspaceName ρ (first n+j)=P.coeff (capacity n-1-j) := by
    intro j hj
    rw [hFframe _ (by omega) (by omega) (Or.inl (by omega))]
    exact h.polynomial j hj
  have hvecρ : ∀j:Fin n,val F canonical workspaceName ρ (candidate n+j.val)=(sweep S.toLin' i).1 j := by
    intro j
    rw [hFframe _ (by have hh:=j.isLt;omega) (by omega) (Or.inr (by omega))]
    exact h.vector j
  have hseedρ : Problem18IMPBoundaryActionPhase20261002.seedValue F ρ n=z := by
    funext j
    change val F canonical workspaceName ρ (seed n+j.val)=z j
    rw [hFframe _ (by have hh:=j.isLt;omega) (by omega) (Or.inr (by omega))]
    exact hseed j
  have hmatrixρ : Problem18IMPBoundaryActionPhase20261002.matrixValue F ρ n=S := by
    ext j k
    exact coreρ.matrix j k
  obtain ⟨ξ,hra,hξ,hvec,hmemA,hwξ,hnξ,hiξ,hxi,hxo⟩:=Problem18IMPBoundaryActionPhase20261002.program_run F
    coreρ.slots coreρ.workspace coreρ.dimension coreρ.modulus coreρ.length hbA
    (p:=P) (by intro j hj;exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)) hcoeffρ
  have hAframe (s : Nat) (hs:s<action n) (hlo:first n ≤ s)
      (hkeep:s<candidate n ∨ seed n ≤ s) :
      val F canonical workspaceName ξ s=val F canonical workspaceName ρ s :=
    hmemA s hs hlo (by rcases hkeep with hl|hh <;> omega)
  have coreξ : Core F B S ξ := Core.transport_run F coreρ hra hξ hwξ hnξ (by decide) (by
    intro j k
    have hh:=matrix_address_bounds j k
    exact hAframe _ hh.2.2.2 (by omega) (Or.inr (by omega)))
  have hcoeffξ : ∀j<capacity n,val F canonical workspaceName ξ (first n+j)=P.coeff (capacity n-1-j) := by
    intro j hj
    rw [hAframe _ (by omega) (by omega) (Or.inl (by omega))]
    exact hcoeffρ j hj
  have hQξ : ∀j<capacity n,val F canonical workspaceName ξ (factor n+j)=Q.coeff (capacity n-1-j) := by
    intro j hj
    rw [hAframe _ (by omega) (by omega) (Or.inl (by omega))]
    exact hQ j hj
  have hvecξ : ∀j:Fin n,val F canonical workspaceName ξ (candidate n+j.val)=
      (update S.toLin' z (sweep S.toLin' i)).1 j := by
    intro j
    rw [hvec j,hvecρ j,hmatrixρ,hseedρ]
    rfl
  have deg {p:Polynomial K} (hp:p.natDegree<capacity n) : p.degree<capacity n :=
    Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast hp)
  obtain ⟨ζ,hrp,hζ,hpoly,hmemP,hwζ,hnζ,hiζ,hzi,hzo⟩:=Problem18IMPBoundaryProductPhase20261002.program_run F
    coreξ.slots coreξ.workspace coreξ.dimension coreξ.modulus coreξ.length hbP
    hcoeffξ hQξ (deg hpdeg) (deg hqdeg) (deg hpqdeg)
  have coreζ : Core F B S ζ := Core.transport_run F coreξ hrp hζ hwζ hnζ (by decide) (by
    intro j k
    have hh:=matrix_address_bounds j k
    exact hmemP _ (by omega) (by omega) (Or.inr hh.1))
  have hvecζ : ∀j:Fin n,val F canonical workspaceName ζ (candidate n+j.val)=
      (update S.toLin' z (sweep S.toLin' i)).1 j := by
    intro j
    rw [hmemP _ (by have hh:=j.isLt;omega) (by omega) (Or.inr (by omega))]
    exact hvecξ j
  have hidx : ζ.vars indexName=i := hiζ.trans (hiξ.trans (hiρ.trans h.index))
  have hword:=hζ.slots_word
  have hnfit : n ≤ slots n := by omega
  let τ:=ζ.setVar indexName (i+1)
  have hiRun : Run B (.assign indexName (.bin .add (.var indexName) (.lit 1))) ζ τ 4 :=
    Run.assign (evalB_bin
      (by simpa only [hidx] using evalB_var (B:=B) (σ:=ζ) (x:=indexName) (by rw [hidx];omega))
      (evalB_lit (by omega)) (by change i+1<B;omega))
  have coreτ : Core F B S τ := by
    refine ⟨Slots.setVar F canonical hζ (by decide) (by decide) _,?_,?_,?_,?_,?_⟩
    · simpa only [τ,vars_setVar,if_neg (by decide : workspaceName≠indexName)] using coreζ.workspace
    · simpa only [τ,vars_setVar,if_neg (by decide : dimName≠indexName)] using coreζ.dimension
    · simpa only [τ,vars_setVar,if_neg (by decide : canonical.modBase≠indexName)] using coreζ.modulus
    · exact coreζ.length
    · intro j k
      rw [val_setVar F canonical (by decide)]
      exact coreζ.matrix j k
  refine ⟨τ,hr.seq (hra.seq (hrp.seq hiRun)),⟨coreτ,by simp [τ],by omega,?_,?_⟩,
    hzi.trans (hxi.trans hri),hzo.trans (hxo.trans hro)⟩
  · intro j
    rw [val_setVar F canonical (by decide),hvecζ j,sweep,dif_pos hi]
  · intro j hj
    rw [val_setVar F canonical (by decide),hpoly j hj,sweep,dif_pos hi]
    rfl

end Mathproof.Problem18IMPBoundaryUpdateTail20261002
end

-- Module 996/1686: Mathproof.Meta.Problem18IMPBoundarySeedPhase20261002
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18IMPBoundarySeedPhase20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18IMPBoundarySizeExpressions20261002
open Problem18IMPBoundaryPhaseMetadata20261002 Problem18IMPBoundaryPhaseState20261002
open Problem18IMPBoundaryPhaseValues20261002 Problem18IMPBoundaryDependence20261001
open Problem18IMPBoundaryBasisVector20261002

noncomputable def program : Com := .seq (Problem18IMPBoundaryPhaseMetadata20261002.program .basis)
  (.seq (.assign Problem18IMPBoundaryBasisVector20261002.indexReg (.var indexName))
    (Problem18IMPBoundaryBasisVector20261002.program gauss))
def cost (e n : Nat) :=
  Problem18IMPAssignments20261002.cost
    (Problem18IMPBoundaryInstall20261002.commands dimName canonical.e (entries .basis))+
    (2+Problem18IMPBoundaryBasisVector20261002.cost e n)

variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

/-- The outer controller constructs its actual i-th standard basis vector after
installing all required metadata. No initialized vector or execution is supplied. -/
theorem program_run {B n i : Nat} {σ : Env}
    (hs : Slots F canonical workspaceName (Problem18IMPBoundaryCyclicLayout20261002.slots n) B σ)
    (hw : σ.vars workspaceName=F.e+1) (hn : σ.vars dimName=n)
    (hi : σ.vars indexName=i) (hin : i<n)
    (hb : majorant (boundExpression .basis) n F.e < B) :
    ∃τ,Run B program σ τ (cost F.e n) ∧
      Slots F canonical workspaceName (Problem18IMPBoundaryCyclicLayout20261002.slots n) B τ ∧
      (∀j:Fin n,val F canonical workspaceName τ
        (Problem18IMPBoundaryCyclicLayout20261002.seed n+j.val)=
        ((Pi.single (⟨i,hin⟩:Fin n) (1:K)):Fin n→K) j) ∧
      (∀s<Problem18IMPBoundaryCyclicLayout20261002.slots n,
        (s<Problem18IMPBoundaryCyclicLayout20261002.seed n ∨
         Problem18IMPBoundaryCyclicLayout20261002.seed n+n ≤ s) →
        val F canonical workspaceName τ s=val F canonical workspaceName σ s) ∧
      τ.vars workspaceName=F.e+1 ∧ τ.vars dimName=n ∧ τ.vars indexName=i ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  let ξ:=installed .basis n F.e σ
  obtain ⟨hr,hξ,hm,hxi,hxo⟩:=setup_state F .basis hs hn hb
  obtain ⟨hws,hbase,hlen⟩:=basis_values n F.e σ
  obtain ⟨hnd,hid,hwd,_,_,_⟩:=protected_values .basis n F.e σ
  have hwξ : ξ.vars workspaceName=F.e+1 := hwd.trans hw
  have hSn : n ≤ Problem18IMPBoundaryCyclicLayout20261002.slots n := by
    unfold Problem18IMPBoundaryCyclicLayout20261002.slots
      Problem18IMPBoundaryCyclicLayout20261002.orbitWork
    nlinarith
  have hgs : Slots F canonical gauss.WS (Problem18IMPBoundaryCyclicLayout20261002.slots n) B ξ :=
    Problem18IMPBoundaryCyclicLayout20261002.slots_alias F hξ (by decide) (hws.trans hwξ.symm)
  let ζ:=ξ.setVar Problem18IMPBoundaryBasisVector20261002.indexReg i
  have hiξ : ξ.vars indexName=i := hid.trans hi
  have hir : Run B (.assign Problem18IMPBoundaryBasisVector20261002.indexReg (.var indexName)) ξ ζ 2 :=
    Run.assign (by simpa only [hiξ] using evalB_var (B:=B) (σ:=ξ) (x:=indexName) (by rw [hiξ];have:=hs.slots_word;omega))
  have hz : Slots F canonical gauss.WS (Problem18IMPBoundaryCyclicLayout20261002.slots n) B ζ :=
    Slots.setVar F canonical hgs (by decide) (by decide) i
  have hzvals (s : Nat) : val F canonical gauss.WS ζ s=val F canonical workspaceName σ s := by
    rw [val_setVar F canonical (by decide)]
    rw [Problem18IMPBoundaryCyclicLayout20261002.val_alias F (hws.trans hwξ.symm)]
    exact hm s
  have hfit : Problem18IMPBoundaryCyclicLayout20261002.seed n+n ≤
      Problem18IMPBoundaryCyclicLayout20261002.slots n := by
    simp only [Problem18IMPBoundaryCyclicLayout20261002.slots,
      Problem18IMPBoundaryCyclicLayout20261002.orbitWork,Problem18IMPBoundaryCyclicLayout20261002.orbit,
      Problem18IMPBoundaryCyclicLayout20261002.productWork,Problem18IMPBoundaryCyclicLayout20261002.product,
      Problem18IMPBoundaryCyclicLayout20261002.temp,Problem18IMPBoundaryCyclicLayout20261002.action,
      Problem18IMPBoundaryCyclicLayout20261002.matrix]
    omega
  obtain ⟨τ,hr',ht,hval,hmem,hvars,hti,hto⟩:=
    Problem18IMPBoundaryBasisVector20261002.program_run F gauss (by decide) (by decide) hz
      (by simpa only [ζ,vars_setVar,if_neg (by decide : L.bank≠Problem18IMPBoundaryBasisVector20261002.indexReg)] using hbase)
      (by simpa only [ζ,vars_setVar,if_neg (by decide : L.Lr≠Problem18IMPBoundaryBasisVector20261002.indexReg)] using hlen)
      (by simp [ζ]) hin hfit
  have hv (x : String) (hxk:x≠L.k) (hxci:x≠L.ci)
      (hxi:x≠Problem18IMPBoundaryBasisVector20261002.indexReg) : τ.vars x=ξ.vars x := by
    rw [hvars x hxk hxci]
    simp only [ζ,vars_setVar,if_neg hxi]
  have hwt : τ.vars workspaceName=F.e+1 := (hv _ (by decide) (by decide) (by decide)).trans hwξ
  have hwg : τ.vars gauss.WS=F.e+1 := (hv _ (by decide) (by decide) (by decide)).trans hws
  have ha : τ.vars workspaceName=τ.vars gauss.WS := hwt.trans hwg.symm
  refine ⟨τ,hr.seq (hir.seq hr'),
    Problem18IMPBoundaryCyclicLayout20261002.slots_alias F ht (by decide) ha,?_,?_,hwt,
    (hv _ (by decide) (by decide) (by decide)).trans (hnd.trans hn),
    (hv _ (by decide) (by decide) (by decide)).trans hiξ,hti.trans hxi,hto.trans hxo⟩
  · intro j
    rw [Problem18IMPBoundaryCyclicLayout20261002.val_alias F ha]
    exact hval j
  · intro s hs' ho
    rw [Problem18IMPBoundaryCyclicLayout20261002.val_alias F ha,hmem s hs' ho,hzvals]

end Mathproof.Problem18IMPBoundarySeedPhase20261002
end

-- Module 997/1686: Mathproof.Meta.SlimOmega20261005
public meta section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# `pomega`: `omega` on a pruned local context

Long tactic proofs about IMP runs accumulate hundreds of hypotheses, many of them
linear facts about registers of earlier intermediate states (`σ₃.vars e = F.e`, ...).
`omega` reads every one of them, and on such contexts single calls took 3-36 s and the
elaborator's heap grew to 10-18 GB (PAIR-LARGE FinalNorm / MidUndo / MidGram).

`pomega` first works on a copy of the goal from which it clears
* every hypothesis that is not a linear-arithmetic fact (`omega` ignores those anyway), and
* repeatedly, every arithmetic fact that mentions an atom occurring in no other remaining
  fact and not in the goal (such facts rarely matter),
and runs `omega` there. If that fails it runs plain `omega` on the original goal, so
`pomega` proves exactly the goals `omega` proves; only the cost changes.
-/

namespace Mathproof.SlimOmega20261005

open Lean Meta Elab Tactic

/-- Whether `t` is `Nat` or `Int`. -/
def isIntNat (t : Expr) : MetaM Bool := do
  let t ← whnfR (← instantiateMVars t)
  return t.isConstOf ``Nat || t.isConstOf ``Int

/-- The `omega` atoms of a term (with the arguments of `^`, `min`, `max` also added). -/
def collect : Nat → Expr → Std.HashSet Expr → MetaM (Std.HashSet Expr)
  | 0, e, s => return s.insert e
  | fuel + 1, e, s => do
  let collect := collect fuel
  let e := e.consumeMData
  if e.isRawNatLit then return s
  match e.getAppFnArgs with
  | (``OfNat.ofNat, _) => return s
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => do collect b (← collect a s)
  | (``HSub.hSub, #[_, _, _, _, a, b]) => do collect b (← collect a s)
  | (``HMul.hMul, #[_, _, _, _, a, b]) => do collect b (← collect a s)
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) => do collect b (← collect a s)
  | (``HMod.hMod, #[_, _, _, _, a, b]) => do collect b (← collect a s)
  | (``Min.min, #[_, _, a, b]) => do collect b (← collect a (s.insert e))
  | (``Max.max, #[_, _, a, b]) => do collect b (← collect a (s.insert e))
  | (``HPow.hPow, #[_, _, _, _, a, b]) => do collect b (← collect a (s.insert e))
  | (``Nat.cast, #[_, _, a]) => collect a s
  | (``Int.ofNat, #[a]) => collect a s
  | (``Nat.succ, #[a]) => collect a s
  | (``Neg.neg, #[_, _, a]) => collect a s
  | (``Int.toNat, #[a]) => collect a (s.insert e)
  | (``Int.natAbs, #[a]) => collect a (s.insert e)
  | _ => return s.insert e

/-- The atoms of a linear-arithmetic fact, or `none` if `omega` would not use it. -/
def factAtomsAux : Nat → Expr → MetaM (Option (Std.HashSet Expr))
  | 0, _ => return none
  | fuel + 1, t => do
  let factAtoms := factAtomsAux fuel
  let collect := collect 100000
  let t := (← instantiateMVars t).consumeMData
  let rel (ty a b : Expr) : MetaM (Option (Std.HashSet Expr)) := do
    if ← isIntNat ty then return some (← collect b (← collect a {})) else return none
  let both (p q : Expr) : MetaM (Option (Std.HashSet Expr)) := do
    let some x ← factAtoms p | return none
    let some y ← factAtoms q | return none
    return some (y.fold (fun acc a => acc.insert a) x)
  match t.getAppFnArgs with
  | (``Eq, #[ty, a, b]) => rel ty a b
  | (``Ne, #[ty, a, b]) => rel ty a b
  | (``LE.le, #[ty, _, a, b]) => rel ty a b
  | (``LT.lt, #[ty, _, a, b]) => rel ty a b
  | (``GE.ge, #[ty, _, a, b]) => rel ty a b
  | (``GT.gt, #[ty, _, a, b]) => rel ty a b
  | (``Dvd.dvd, #[ty, _, a, b]) => rel ty a b
  | (``Not, #[p]) => factAtoms p
  | (``And, #[p, q]) => both p q
  | (``Or, #[p, q]) => both p q
  | (``Iff, #[p, q]) => both p q
  | (``False, _) => return some {}
  | _ =>
    match t with
    | .forallE _ d b _ =>
      if !b.hasLooseBVars && (← isProp d) && (← isProp b) then both d b else return none
    | _ => return none

/-- See `factAtomsAux`. -/
def factAtoms (t : Expr) : MetaM (Option (Std.HashSet Expr)) := factAtomsAux 1000 t

/-- The goal with the irrelevant hypotheses cleared. -/
def prune (g : MVarId) : MetaM MVarId := g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  let goalAtoms := (← factAtoms tgt).getD {}
  let mut facts : Array (FVarId × Std.HashSet Expr) := #[]
  let mut drop : Array FVarId := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ← isProp ty then
      match ← factAtoms ty with
      | some s => facts := facts.push (d.fvarId, s)
      | none => drop := drop.push d.fvarId
  let mut alive := facts
  repeat
    let mut cnt : Std.HashMap Expr Nat := {}
    for (_, s) in alive do
      for a in s do
        cnt := cnt.insert a (cnt.getD a 0 + 1)
    let keep := alive.filter fun (_, s) =>
      s.toList.all fun a => goalAtoms.contains a || cnt.getD a 0 ≥ 2
    if keep.size == alive.size then break
    for (f, _) in alive do
      unless keep.any (·.1 == f) do drop := drop.push f
    alive := keep
  g.tryClearMany drop

/-- `omega` on a pruned context, falling back to `omega` on the full context. -/
elab "pomega_prune" : tactic => do
  let g ← getMainGoal
  replaceMainGoal [← prune g]

macro "pomega" : tactic => `(tactic| first | (pomega_prune; omega) | omega)

end Mathproof.SlimOmega20261005
end

-- Module 998/1686: Mathproof.Meta.Problem18IMPBoundaryAnnihilatorPreparation20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace Mathproof.Problem18IMPBoundaryAnnihilatorPreparation20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPCopy20261001
open Problem18ClaudeFieldMacrosInstancePow20261001
open Problem18IMPBoundarySizeExpressions20261002 Problem18IMPBoundaryPhaseState20261002
open Problem18IMPBoundaryPhaseMetadata20261002 Problem18IMPBoundaryPhaseValues20261002
open Problem18IMPBoundaryCyclicLayout20261002 Problem18IMPBoundaryDependence20261001

def seedReg := "P18.boundary.annihilator.seed"
def seedExpr := expression dimName canonical.e S.seed
noncomputable def anchor_m0997 : FieldPresentation (ZMod 2) :=
  Classical.choice (Problem18FieldPresentation20260930.exists_fieldPresentation (ZMod 2))
noncomputable def copyProgram : Com := copyLoop (fieldMacros anchor_m0997) gauss
  (.var Problem18IMPBoundaryBanks20261002.table) (.var seedReg)
noncomputable def program : Com := .seq (Problem18IMPBoundaryPhaseMetadata20261002.program .annihilator)
  (.seq (.assign seedReg seedExpr) (.seq copyProgram Problem18IMPSlotsMemory20261001.program))

variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)
noncomputable def cost (n : Nat) := Problem18IMPAssignments20261002.cost
    (Problem18IMPBoundaryInstall20261002.commands dimName canonical.e (entries .annihilator))+
    (1+seedExpr.size+(copyCost (fieldMacros F) (.var Problem18IMPBoundaryBanks20261002.table)
      (.var seedReg) n+3))

/-- Native preparation copies the actual seed into the first orbit row and
constructs whole-memory validity. It assumes no prepared orbit, bank or Input. -/
theorem prepare_run {B n : Nat} {σ : Env}
    (hs : Slots F canonical workspaceName (slots n) B σ)
    (hw : σ.vars workspaceName=F.e+1) (hn : σ.vars dimName=n)
    (hmod : σ.vars canonical.modBase=0)
    (hlen : (σ.arrs canonical.mem).length=F.e+1+slots n*F.e)
    (hb : majorant (boundExpression .annihilator) n F.e < B)
    (hc : majorant S.seed n F.e < B) :
    ∃τ,Run B program σ τ (cost F n) ∧ Problem18IMPBoundaryKrylov20261001.Input F B τ ∧
      Slots F canonical gauss.WS (slots n) B τ ∧
      (∀x,x∉regNames canonical → x≠seedReg → x≠gauss.j →
        τ.vars x=(installed .annihilator n F.e σ).vars x) ∧
      (∀i<n,val F canonical gauss.WS τ (orbit n+i)=
        val F canonical workspaceName σ (seed n+i)) ∧
      (∀s<orbit n,val F canonical gauss.WS τ s=val F canonical workspaceName σ s) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  let ξ:=installed .annihilator n F.e σ
  obtain ⟨hr,hξ,hm,hxi,hxo⟩:=setup_state F .annihilator hs hn hb
  obtain ⟨hws,hgn,hgN,hn',hl,ha,ht,hwk,hstride,htable,hcap,hout⟩:=annihilator_values n F.e σ
  obtain ⟨hnd,_,hwd,he',_,hmd⟩:=protected_values .annihilator n F.e σ
  have hwa : ξ.vars gauss.WS=ξ.vars workspaceName := hws.trans (hwd.trans hw).symm
  have hgs : Slots F canonical gauss.WS (slots n) B ξ := slots_alias F hξ (by decide) hwa
  let ζ:=ξ.setVar seedReg (seed n)
  have herr : seedExpr.evalB B ξ=some (seed n) :=
    expression_eval S.seed dimName canonical.e (hnd.trans hn) (he'.trans hs.base.degree) hc
  have hir : Run B (.assign seedReg seedExpr) ξ ζ (1+seedExpr.size) := Run.assign herr
  have hz : Slots F canonical gauss.WS (slots n) B ζ :=
    Slots.setVar F canonical hgs (by decide) (by decide) _
  have hvζ (x : String) (hx:x≠seedReg) : ζ.vars x=ξ.vars x := by
    simp only [ζ,vars_setVar,if_neg hx]
  have hvalζ (s : Nat) : val F canonical gauss.WS ζ s=val F canonical workspaceName σ s := by
    change val F canonical gauss.WS (ξ.setVar seedReg (seed n)) s=_
    rw [val_setVar F canonical (show seedReg≠gauss.WS by decide),val_alias F hwa]
    exact hm s
  obtain ⟨_,h6,_,_,_,hfirst,hfactor,hdivisor,hcandidate,hseed,hmatrix,haction,htemp,hproduct,hwork,horbit,hslotsEq⟩:=allocation n
  have hSn:=hs.slots_word
  have hnLe : n ≤ slots n := by pomega
  have hdfit : orbit n+n ≤ slots n := by nlinarith
  have hsep : seed n+n ≤ orbit n := by pomega
  have evalVar {x : String} {v : Nat} (he : ζ.vars x=v) (hh:v<B) :
      (Expr.var x).evalB B ζ=some v := by
    rw [←he];exact evalB_var (by rw [he];exact hh)
  obtain ⟨ρ,hcopy,hρ,hcopied,hmem,hvars,_,_,hri,hro⟩:=copy_run
    (fieldMacros F) gauss gauss_valid [Problem18IMPBoundaryBanks20261002.table,seedReg]
    (by decide) (.var Problem18IMPBoundaryBanks20261002.table) (.var seedReg)
    (by simp [Problem18ClaudeIMPAxpy20261001.VarsIn]) (by simp [Problem18ClaudeIMPAxpy20261001.VarsIn]) hz
    (by apply evalVar;exact (hvζ _ (by decide)).trans htable;pomega)
    (by apply evalVar;simp [ζ];pomega)
    ((hvζ _ (by decide)).trans hgN) hdfit (by pomega) (Or.inr hsep)
  change Run B copyProgram ζ ρ _ at hcopy
  have hvρ (x : String) (hx:x∉regNames canonical) (hxseed:x≠seedReg) (hxj:x≠gauss.j) :
      ρ.vars x=ξ.vars x := (hvars x hx hxj).trans (hvζ x hxseed)
  have hmodρ : ρ.vars canonical.modBase=0 := by
    rw [(run_frame hcopy).1 _ (by decide),hvζ _ (by decide)]
    exact hmd.trans hmod
  have hwsρ : ρ.vars gauss.WS=F.e+1 := (hvρ _ (by decide) (by decide) (by decide)).trans hws
  have hlenρ : (ρ.arrs canonical.mem).length=F.e+1+slots n*F.e := by
    rw [(run_frame hcopy).2.2.1 canonical.mem]
    exact hlen
  obtain ⟨τ,hreset,hvm,hτ,hresetmem,hresetvars,hti,hto⟩:=
    Problem18IMPSlotsMemory20261001.reset_run F hρ hmodρ hwsρ hlenρ
  have hvτ (x : String) (hx:x∉regNames canonical) (hxseed:x≠seedReg) (hxj:x≠gauss.j) :
      τ.vars x=ξ.vars x := (hresetvars x).trans (hvρ x hx hxseed hxj)
  have hnt : τ.vars Problem18IMPBoundaryKrylov20261001.sizeReg=n := (hvτ _ (by decide) (by decide) (by decide)).trans hn'
  have hlt : τ.vars Problem18IMPBoundaryKrylov20261001.limitReg=n := (hvτ _ (by decide) (by decide) (by decide)).trans hl
  have hat : τ.vars Problem18IMPBoundaryKrylov20261001.matrixReg=F.e+1+matrix n*F.e := (hvτ _ (by decide) (by decide) (by decide)).trans ha
  have htt : τ.vars Problem18IMPBoundaryKrylov20261001.tableReg=F.e+1+orbit n*F.e := (hvτ _ (by decide) (by decide) (by decide)).trans ht
  have hwt : τ.vars Problem18IMPMatrixProductLoop20261001.workBase=F.e+1+orbitWork n*F.e :=
    (hvτ _ (by decide) (by decide) (by decide)).trans hwk
  have hmt : τ.vars canonical.modBase=0 := (hresetvars _).trans hmodρ
  have hlenτ : (τ.arrs canonical.mem).length=F.e+1+slots n*F.e := by
    rw [(run_frame hreset).2.2.1 canonical.mem];exact hlenρ
  have hInput : Problem18IMPBoundaryKrylov20261001.Input F B τ := by
    refine ⟨hvm,?_,?_,hτ.base.exp_word,?_,?_,?_,?_⟩
    · rw [hnt];pomega
    · rw [hlt,hnt]
    · rw [hmt,hat];pomega
    · rw [hat,hnt,htt]
      have hh:=Nat.mul_le_mul_right F.e (show matrix n+n*n ≤ orbit n by pomega)
      nlinarith only [hh]
    · rw [htt,hlt,hnt,hwt]
      have hh:=congrArg (fun x=>x*F.e) horbit
      nlinarith only [hh]
    · rw [hwt,hlenτ]
      have hh:=congrArg (fun x=>x*F.e) hslotsEq
      nlinarith only [hh]
  refine ⟨τ,hr.seq (hir.seq (hcopy.seq hreset)),hInput,hτ,hvτ,?_,?_,hti.trans (hri.trans hxi),hto.trans (hro.trans hxo)⟩
  · intro i hi
    rw [hresetmem _ (by pomega),hcopied i hi,hvalζ]
  · intro s hs'
    rw [hresetmem _ (by pomega),hmem s (by pomega) (Or.inl hs'),hvalζ]

end Mathproof.Problem18IMPBoundaryAnnihilatorPreparation20261002
end

-- Module 999/1686: Mathproof.Meta.Problem18IMPBoundaryAnnihilatorPhase20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
namespace Mathproof.Problem18IMPBoundaryAnnihilatorPhase20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18IMPBoundarySizeExpressions20261002
open Problem18IMPBoundaryPhaseMetadata20261002 Problem18IMPBoundaryPhaseState20261002
open Problem18IMPBoundaryPhaseValues20261002 Problem18IMPBoundaryCyclicLayout20261002
open Problem18IMPBoundaryDependence20261001 Problem18IMPBoundaryKrylov20261001
open Problem18ClaudeIMPAnnihilatorMarshal20261002

noncomputable def program : Com := .seq Problem18IMPBoundaryAnnihilatorPreparation20261002.program
  Problem18IMPBoundaryAnnihilator20261002.program

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)
noncomputable def matrixValue (n : Nat) (σ : Env) : Matrix (Fin n) (Fin n) K :=
  fun i j=>val F canonical workspaceName σ (matrix n+i.val*n+j.val)
noncomputable def seedValue (n : Nat) (σ : Env) : Fin n→K :=
  fun i=>val F canonical workspaceName σ (seed n+i.val)
noncomputable def cost (n : Nat) := Problem18IMPBoundaryAnnihilatorPreparation20261002.cost F n+
  Problem18IMPBoundaryAnnihilator20261002.cost F n (capacity n)

/-- The common-layout caller constructs its input and computes the actual vector
annihilator into the persistent factor buffer. No prepared orbit or Run is supplied. -/
theorem program_run {B n : Nat} {σ : Env}
    (hs : Slots F canonical workspaceName (slots n) B σ)
    (hw : σ.vars workspaceName=F.e+1) (hn : σ.vars dimName=n)
    (hmod : σ.vars canonical.modBase=0)
    (hlen : (σ.arrs canonical.mem).length=F.e+1+slots n*F.e)
    (hb : majorant (boundExpression .annihilator) n F.e < B)
    (hc : majorant S.seed n F.e < B) :
    ∃τ,Run B program σ τ (cost F n) ∧ Slots F canonical workspaceName (slots n) B τ ∧
      (∀i<capacity n,val F canonical workspaceName τ (factor n+i)=
        (Problem18VectorAnnihilator20261001.vectorAnnihilator
          (matrixValue F n σ).toLin' (seedValue F n σ)).coeff (capacity n-1-i)) ∧
      τ.vars Problem18IMPBoundaryDependence20261001.answerReg=
        (Problem18VectorAnnihilator20261001.firstDegree
          (matrixValue F n σ).toLin' (seedValue F n σ)).val ∧
      (∀s<orbit n,first n ≤ s → (s<factor n ∨ factor n+capacity n ≤ s) →
        val F canonical workspaceName τ s=val F canonical workspaceName σ s) ∧
      τ.vars workspaceName=F.e+1 ∧ τ.vars dimName=n ∧
      τ.vars Problem18IMPBoundaryPhaseMetadata20261002.indexName=σ.vars Problem18IMPBoundaryPhaseMetadata20261002.indexName ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨ρ,hr,hInput,hρ,hvars,hseed,hmem,hri,hro⟩:=
    Problem18IMPBoundaryAnnihilatorPreparation20261002.prepare_run F hs hw hn hmod hlen hb hc
  obtain ⟨hws,hgn,hgN,hn',hl,ha,ht,hwk,hstride,htable,hcap,hout⟩:=annihilator_values n F.e σ
  obtain ⟨hnd,hid,hwd,_,_,_⟩:=protected_values .annihilator n F.e σ
  have hv (x : String) (hx:x∉regNames canonical)
      (hxseed:x≠Problem18IMPBoundaryAnnihilatorPreparation20261002.seedReg) (hxj:x≠gauss.j) := hvars x hx hxseed hxj
  have hsize : ρ.vars sizeReg=n := (hv _ (by decide) (by decide) (by decide)).trans hn'
  have hlimit : ρ.vars limitReg=n := (hv _ (by decide) (by decide) (by decide)).trans hl
  have hdim : ρ.vars gauss.n=n := (hv _ (by decide) (by decide) (by decide)).trans hgn
  have hstr : ρ.vars strideReg=maxLength n := (hv _ (by decide) (by decide) (by decide)).trans hstride
  have htable' : ρ.vars Problem18IMPBoundaryBanks20261002.table=orbit n := (hv _ (by decide) (by decide) (by decide)).trans htable
  have hbase : ρ.vars tableReg=F.e+1+orbit n*F.e := (hv _ (by decide) (by decide) (by decide)).trans ht
  have hmat : ρ.vars matrixReg=F.e+1+matrix n*F.e := (hv _ (by decide) (by decide) (by decide)).trans ha
  have hws' : ρ.vars gauss.WS=F.e+1 := (hv _ (by decide) (by decide) (by decide)).trans hws
  have hcap' : ρ.vars aw.N=capacity n := (hv _ (by decide) (by decide) (by decide)).trans hcap
  have hout' : ρ.vars aw.out=factor n := (hv _ (by decide) (by decide) (by decide)).trans hout
  obtain ⟨hN,h6,_,_,haf,hfirst,hfactor,hdivisor,hcandidate,hseed',hmatrix,haction,htemp,hproduct,hwork,horbit,hslots⟩:=allocation n
  have hfits : orbit n+(n+1)*n ≤ slots n := by omega
  have houtput : factor n+capacity n ≤ slots n := by omega
  have houtlow : 5+2*n ≤ factor n := by omega
  obtain ⟨τ,haRun,hτ,hcoeff,hdegree,hframe,hti,hto⟩:=
    Problem18IMPBoundaryAnnihilator20261002.annihilator_run F hInput hρ
      (hlimit.trans hsize.symm) (hdim.trans hsize.symm)
      (by rw [hsize];exact hstr) (by rw [hbase,hws',htable'])
      (by rw [hsize,htable'];omega) (by rw [htable',hsize];exact hfits)
      (by rw [hsize,hcap'];exact hN) (by rw [hsize,hout'];exact houtlow)
      (by rw [hout',hcap'];exact houtput)
  have hwρ : ρ.vars workspaceName=F.e+1 := (hv _ (by decide) (by decide) (by decide)).trans (hwd.trans hw)
  have hwτ : τ.vars workspaceName=F.e+1 := ((run_frame haRun).1 _ (by decide)).trans hwρ
  have hgτ : τ.vars gauss.WS=F.e+1 := ((run_frame haRun).1 _ (by decide)).trans hws'
  have hAlias : τ.vars workspaceName=τ.vars gauss.WS := hwτ.trans hgτ.symm
  have hcoeff' : ∀i<capacity n,val F canonical gauss.WS τ (factor n+i)=
      (Problem18VectorAnnihilator20261001.vectorAnnihilator
        (matrixValue F n σ).toLin' (seedValue F n σ)).coeff (capacity n-1-i) := by
    cases hsize
    have hm : Problem18IMPBoundaryOrbitSlots20261002.inputMatrix F ρ=matrixValue F (ρ.vars sizeReg) σ := by
      ext i j
      have hp:=hmem (matrix (ρ.vars sizeReg)+i.val*(ρ.vars sizeReg)+j.val) (by
        have hh:=Problem18IMPMatrixMemory20261001.index_lt i j
        omega)
      change _=val F canonical workspaceName σ _
      rw [←hp]
      unfold Problem18IMPBoundaryOrbitSlots20261002.inputMatrix Problem18IMPMatrixMemory20261001.matrix
        Problem18IMPMatrixMemory20261001.address val
      rw [hmat,hws']
      congr 2 <;> ring
    have hz : Problem18IMPBoundaryOrbitSlots20261002.inputVector F ρ=seedValue F (ρ.vars sizeReg) σ := by
      funext i
      have hp:=hseed i.val i.isLt
      change _=val F canonical workspaceName σ _
      rw [←hp]
      unfold Problem18IMPBoundaryOrbitSlots20261002.inputVector
        Problem18IMPBoundaryKrylov20261001.value val
      rw [hbase,hws']
      congr 2 <;> ring
    intro i hi
    have hh:=hcoeff ⟨i,by rw [hcap'];exact hi⟩
    simpa only [hout',hcap',hm,hz] using hh
  have hcost : Problem18IMPBoundaryAnnihilator20261002.cost F (ρ.vars sizeReg) (ρ.vars aw.N)=
      Problem18IMPBoundaryAnnihilator20261002.cost F n (capacity n) := by rw [hsize,hcap']
  rw [hcost] at haRun
  refine ⟨τ,hr.seq haRun,slots_alias F hτ (by decide) hAlias,?_,?_,?_,hwτ,?_,?_,hti.trans hri,hto.trans hro⟩
  · intro i hi
    rw [val_alias F hAlias]
    exact hcoeff' i hi
  · cases hsize
    have hm : Problem18IMPBoundaryOrbitSlots20261002.inputMatrix F ρ=
        matrixValue F (ρ.vars sizeReg) σ := by
      ext i j
      have hp:=hmem (matrix (ρ.vars sizeReg)+i.val*(ρ.vars sizeReg)+j.val) (by
        have hh:=Problem18IMPMatrixMemory20261001.index_lt i j
        omega)
      change _=val F canonical workspaceName σ _
      rw [←hp]
      unfold Problem18IMPBoundaryOrbitSlots20261002.inputMatrix
        Problem18IMPMatrixMemory20261001.matrix Problem18IMPMatrixMemory20261001.address val
      rw [hmat,hws']
      congr 2 <;> ring
    have hz : Problem18IMPBoundaryOrbitSlots20261002.inputVector F ρ=
        seedValue F (ρ.vars sizeReg) σ := by
      funext i
      have hp:=hseed i.val i.isLt
      change _=val F canonical workspaceName σ _
      rw [←hp]
      unfold Problem18IMPBoundaryOrbitSlots20261002.inputVector
        Problem18IMPBoundaryKrylov20261001.value val
      rw [hbase,hws']
      congr 2 <;> ring
    simpa only [hm,hz] using hdegree
  · intro s hs' hlo hsep
    rw [val_alias F hAlias,hframe s (by omega) (by rw [hsize];omega)
      (by rw [htable',hsize];omega) (by rw [hout',hcap'];exact hsep),hmem s hs']
  · exact ((run_frame haRun).1 _ (by decide)).trans
      ((hv _ (by decide) (by decide) (by decide)).trans (hnd.trans hn))
  · exact ((run_frame haRun).1 _ (by decide)).trans
      ((hv _ (by decide) (by decide) (by decide)).trans hid)

end Mathproof.Problem18IMPBoundaryAnnihilatorPhase20261002
end

-- Module 1000/1686: Mathproof.Meta.Problem18IMPBoundarySweepStep20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace Mathproof.Problem18IMPBoundarySweepStep20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18IMPBoundarySizeExpressions20261002
open Problem18IMPBoundaryPhaseMetadata20261002 Problem18IMPBoundaryPhaseState20261002
open Problem18IMPBoundaryCyclicLayout20261002 Problem18IMPBoundarySweepState20261002

/-- Numeric requirements for one fixed native program; every expression is a
fixed natural polynomial in dimension and supplied field degree. -/
structure WordBounds (B n e : Nat) : Prop where
  initial : majorant Problem18IMPBoundaryInitialization20261002.boundExpression n e < B
  basis : majorant (boundExpression .basis) n e < B
  annihilator : majorant (boundExpression .annihilator) n e < B
  seed : majorant S.seed n e < B
  newFactor : majorant (boundExpression .newFactor) n e < B
  action : majorant (boundExpression .action) n e < B
  product : majorant (boundExpression .multiply) n e < B

noncomputable def program : Com := .seq Problem18IMPBoundarySeedPhase20261002.program (.seq Problem18IMPBoundaryAnnihilatorPhase20261002.program Problem18IMPBoundaryUpdateTail20261002.program)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)
noncomputable def cost (n : Nat) := Problem18IMPBoundarySeedPhase20261002.cost F.e n+(Problem18IMPBoundaryAnnihilatorPhase20261002.cost F n+Problem18IMPBoundaryUpdateTail20261002.cost F n)

/-- A complete native sweep iteration constructs its basis vector and actual
annihilator, then executes all arithmetic and increments the outer counter. -/
theorem step_run {B n i : Nat} {S : Matrix (Fin n) (Fin n) K} {σ : Env}
    (h : State F B S i σ) (hi : i<n) (hb : WordBounds B n F.e) :
    ∃τ,Run B program σ τ (cost F n) ∧ State F B S (i+1) τ ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨_,_,_,_,_,hf,hg,hd,hv,hz,hm,ha,ht,hp,hw,ho,hsl⟩:=allocation n
  obtain ⟨ρ,hrs,hρ,hseed,hmemS,hwρ,hnρ,hiρ,hri,hro⟩:=Problem18IMPBoundarySeedPhase20261002.program_run F
    h.slots h.workspace h.dimension h.index hi hb.basis
  have coreρ : Core F B S ρ := Core.transport_run F h.toCore hrs hρ hwρ hnρ (by decide) (by
    intro j k
    have hh:=matrix_address_bounds j k
    exact hmemS _ (by omega) (Or.inr (by omega)))
  have stateρ : State F B S i ρ := by
    refine ⟨coreρ,hiρ,h.index_le,?_,?_⟩
    · intro j
      rw [hmemS _ (by have hh:=j.isLt;omega) (Or.inl (by have hh:=j.isLt;omega))]
      exact h.vector j
    · intro j hj
      rw [hmemS _ (by omega) (Or.inl (by omega))]
      exact h.polynomial j hj
  obtain ⟨ξ,hra,hξ,hann,_,hmemA,hwξ,hnξ,hiξ,hxi,hxo⟩:=Problem18IMPBoundaryAnnihilatorPhase20261002.program_run F
    coreρ.slots coreρ.workspace coreρ.dimension coreρ.modulus coreρ.length hb.annihilator hb.seed
  have coreξ : Core F B S ξ := Core.transport_run F coreρ hra hξ hwξ hnξ (by decide) (by
    intro j k
    have hh:=matrix_address_bounds j k
    exact hmemA _ (by omega) (by omega) (Or.inr (by omega)))
  have stateξ : State F B S i ξ := by
    refine ⟨coreξ,hiξ.trans hiρ,h.index_le,?_,?_⟩
    · intro j
      rw [hmemA _ (by have hh:=j.isLt;omega) (by omega) (Or.inr (by omega))]
      exact stateρ.vector j
    · intro j hj
      rw [hmemA _ (by omega) (by omega) (Or.inl (by omega))]
      exact stateρ.polynomial j hj
  have hmatrix : Problem18IMPBoundaryAnnihilatorPhase20261002.matrixValue F n ρ=S := by
    ext j k
    exact coreρ.matrix j k
  have hseedEq : Problem18IMPBoundaryAnnihilatorPhase20261002.seedValue F n ρ=Pi.single (⟨i,hi⟩:Fin n) 1 := by
    funext j
    exact hseed j
  have hseedξ : ∀j:Fin n,val F canonical workspaceName ξ (seed n+j.val)=
      ((Pi.single (⟨i,hi⟩:Fin n) (1:K)):Fin n→K) j := by
    intro j
    rw [hmemA _ (by have hh:=j.isLt;omega) (by omega) (Or.inr (by omega))]
    exact hseed j
  rw [hmatrix,hseedEq] at hann
  obtain ⟨τ,hrt,hτ,hti,hto⟩:=Problem18IMPBoundaryUpdateTail20261002.update_run F stateξ hi hseedξ hann hb.newFactor hb.action hb.product
  exact ⟨τ,hrs.seq (hra.seq hrt),hτ,hti.trans (hxi.trans hri),hto.trans (hxo.trans hro)⟩

end Mathproof.Problem18IMPBoundarySweepStep20261002
end

-- Module 1001/1686: Mathproof.Meta.Problem18IMPBoundarySweepController20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace Mathproof.Problem18IMPBoundarySweepController20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18IMPBoundarySizeExpressions20261002
open Problem18IMPBoundaryCyclicLayout20261002 Problem18IMPBoundarySweepState20261002
open Problem18IMPBoundarySweepStep20261002

/-- One explicit word bound dominates every fixed-size phase in a sweep. -/
def controllerBound (n e : Nat) : Nat :=
  majorant Problem18IMPBoundaryInitialization20261002.boundExpression n e+
  majorant (Problem18IMPBoundaryPhaseMetadata20261002.boundExpression .basis) n e+
  majorant (Problem18IMPBoundaryPhaseMetadata20261002.boundExpression .annihilator) n e+
  majorant Problem18IMPBoundaryPhaseMetadata20261002.S.seed n e+
  majorant (Problem18IMPBoundaryPhaseMetadata20261002.boundExpression .newFactor) n e+
  majorant (Problem18IMPBoundaryPhaseMetadata20261002.boundExpression .action) n e+
  majorant (Problem18IMPBoundaryPhaseMetadata20261002.boundExpression .multiply) n e+1

theorem wordBounds_controllerBound (n e : Nat) :
    WordBounds (controllerBound n e) n e := by
  constructor <;> simp only [controllerBound] <;> omega

/-- A fixed unrolling of the native sweep step.  The recursion is on the
number of remaining iterations; it contains no data-dependent control. -/
noncomputable def iterations : Nat → Com
  | 0 => .skip
  | k+1 => .seq (iterations k) Problem18IMPBoundarySweepStep20261002.program

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (F : FieldPresentation K)

/-- Exact execution of any suffix of the deterministic basis sweep. -/
theorem iterations_run {B n i k : Nat} {S : Matrix (Fin n) (Fin n) K} {σ : Env}
    (h : State F B S i σ) (hik : i+k≤n)
    (hb : WordBounds B n F.e) :
    ∃τ, Run B (iterations k) σ τ
        (k*Problem18IMPBoundarySweepStep20261002.cost F n+1) ∧
      State F B S (i+k) τ ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  induction k generalizing i σ with
  | zero =>
      exact ⟨σ,by simpa only [iterations,Nat.zero_mul,Nat.zero_add] using
        (Run.skip (B:=B) (σ:=σ)),by simpa using h,rfl,rfl⟩
  | succ k ih =>
      obtain ⟨ρ,hr,hρ,hri,hro⟩:=ih h (by omega)
      have hi : i+k<n := by omega
      obtain ⟨τ,hs,hτ,hsi,hso⟩:=
        Problem18IMPBoundarySweepStep20261002.step_run F hρ hi hb
      refine ⟨τ,?_,?_,hsi.trans hri,hso.trans hro⟩
      · simpa only [iterations,Nat.succ_mul,Nat.add_assoc,Nat.add_comm,
          Nat.add_left_comm] using hr.seq hs
      · simpa only [Nat.add_assoc] using hτ

noncomputable def program (n : Nat) : Com :=
  .seq Problem18IMPBoundarySweepState20261002.initialProgram (iterations n)

noncomputable def cost (n : Nat) :=
  Problem18IMPBoundarySweepState20261002.initializeCost F.e n+
    (n*Problem18IMPBoundarySweepStep20261002.cost F n+1)

/-- The complete executed sweep starts from arbitrary candidate and polynomial
buffers, preserves the input matrix, and returns the literal mathematical
`sweep S n` state. -/
theorem program_run {B n : Nat} {S : Matrix (Fin n) (Fin n) K} {σ : Env}
    (h : Core F B S σ) (hb : WordBounds B n F.e) :
    ∃τ, Run B (program n) σ τ (cost F n) ∧
      State F B S n τ ∧
      (∀j : Fin n,val F canonical Problem18IMPBoundaryPhaseState20261002.workspaceName τ (candidate n+j.val)=
        (Problem18DeterministicCyclicSweep20261001.sweep S.toLin' n).1 j) ∧
      (∀j<capacity n,val F canonical Problem18IMPBoundaryPhaseState20261002.workspaceName τ (first n+j)=
        (Problem18DeterministicCyclicSweep20261001.sweep S.toLin' n).2.coeff
          (capacity n-1-j)) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨ρ,hr,hρ,hri,hro⟩:=initialize_run F h hb.initial
  obtain ⟨τ,hs,hτ,hsi,hso⟩:=iterations_run F hρ (i:=0) (k:=n) (by omega) hb
  refine ⟨τ,hr.seq hs,by simpa using hτ,?_,?_,hsi.trans hri,hso.trans hro⟩
  · simpa only [Nat.zero_add] using hτ.vector
  · simpa only [Nat.zero_add] using hτ.polynomial

end Mathproof.Problem18IMPBoundarySweepController20261002
end

-- Module 1002/1686: Mathproof.Meta.Problem18IMPBoundaryFinalAnnihilator20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace Mathproof.Problem18IMPBoundaryFinalAnnihilator20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPCopy20261001
open Problem18ClaudeFieldMacrosInstancePow20261001
open Problem18IMPBoundarySizeExpressions20261002
open Problem18IMPBoundaryPhaseMetadata20261002 Problem18IMPBoundaryPhaseState20261002
open Problem18IMPBoundaryCyclicLayout20261002 Problem18IMPBoundarySweepState20261002
open Problem18IMPBoundarySweepStep20261002
open Problem18IMPBoundaryDependence20261001

/- Copy the final sweep vector into the annihilator seed block.  The length is
fixed by the dimension, so this contains no data-dependent controller. -/
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (F : FieldPresentation K)

noncomputable def copyProgram (n : Nat) : Com :=
  .seq (.assign gauss.WS (.lit (F.e+1)))
    (.seq (.assign gauss.N (.lit n))
      (copyLoop (fieldMacros F) gauss (.lit (seed n)) (.lit (candidate n))))

noncomputable def program (n : Nat) : Com :=
  .seq (copyProgram F n) Problem18IMPBoundaryAnnihilatorPhase20261002.program

noncomputable def copyCost (n : Nat) :=
  4 + Problem18ClaudeIMPCopy20261001.copyCost (fieldMacros F)
    (.lit (seed n)) (.lit (candidate n)) n

noncomputable def cost (n : Nat) :=
  copyCost F n + Problem18IMPBoundaryAnnihilatorPhase20261002.cost F n

/-- After the full sweep, one native copy plus the already verified
annihilator phase computes the annihilator of the actual final candidate.
The original matrix is read from the same persistent common layout. -/
theorem program_run {B n : Nat} {S : Matrix (Fin n) (Fin n) K} {σ : Env}
    (h : State F B S n σ) (hb : WordBounds B n F.e) :
    ∃τ, Run B (program F n) σ τ (cost F n) ∧
      Slots F canonical workspaceName (slots n) B τ ∧
      (∀i<capacity n,val F canonical workspaceName τ (factor n+i)=
        (Problem18VectorAnnihilator20261001.vectorAnnihilator S.toLin'
          (Problem18DeterministicCyclicSweep20261001.sweep S.toLin' n).1).coeff
            (capacity n-1-i)) ∧
      τ.vars Problem18IMPBoundaryDependence20261001.answerReg=
        (Problem18VectorAnnihilator20261001.firstDegree S.toLin'
          (Problem18DeterministicCyclicSweep20261001.sweep S.toLin' n).1).val ∧
      (∀j : Fin n,val F canonical workspaceName τ (candidate n+j.val)=
        (Problem18DeterministicCyclicSweep20261001.sweep S.toLin' n).1 j) ∧
      τ.vars workspaceName=F.e+1 ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨hN,h6,h4,hrow,hmax,hfirst,hfactor,hdivisor,hcandidate,hseed,hmatrix,
    haction,htemp,hproduct,hwork,horbit,hslots⟩:=allocation n
  have hSn:=h.slots.slots_word
  have hnB : n<B := by omega
  have heB : F.e+1<B := by
    have hh:=h.slots.fit
    have hm:=h.slots.base.memory_word
    rw [h.workspace] at hh
    omega
  let ξ:=σ.setVar gauss.WS (F.e+1)
  let ζ:=ξ.setVar gauss.N n
  have hassignW : Run B (.assign gauss.WS (.lit (F.e+1))) σ ξ 2 :=
    Run.assign (evalB_lit heB)
  have hassignN : Run B (.assign gauss.N (.lit n)) ξ ζ 2 :=
    Run.assign (evalB_lit hnB)
  have hξ : Slots F canonical workspaceName (slots n) B ξ :=
    Slots.setVar F canonical h.slots (by decide) (by decide) (F.e+1)
  have hξalias : ξ.vars gauss.WS=ξ.vars workspaceName := by simp [ξ,h.workspace]
  have hξg : Slots F canonical gauss.WS (slots n) B ξ :=
    slots_alias F hξ (by decide) hξalias
  have hcopySlots : Slots F canonical gauss.WS (slots n) B ζ :=
    Slots.setVar F canonical hξg (by decide) (by decide) n
  obtain ⟨ρ,hcopy,hρ,hcopied,hmem,hvars,_,_,hri,hro⟩:=copy_run
    (fieldMacros F) gauss gauss_valid [] (by simp) (.lit (seed n)) (.lit (candidate n))
    (by simp [Problem18ClaudeIMPAxpy20261001.VarsIn])
    (by simp [Problem18ClaudeIMPAxpy20261001.VarsIn]) hcopySlots
    (dv:=seed n) (sv:=candidate n) (Nv:=n)
    (by exact evalB_lit (by omega)) (by exact evalB_lit (by omega))
    (by simp [ζ]) (by omega) (by omega) (Or.inr (by omega))
  have hcopyRun : Run B (copyProgram F n) σ ρ (copyCost F n) := by
    exact (hassignW.seq (hassignN.seq hcopy)).mono (by unfold copyCost;omega)
  have hρw : ρ.vars workspaceName=F.e+1 := by
    rw [hvars workspaceName (by decide) (by decide)]
    simpa [ζ,ξ,show workspaceName≠gauss.N by decide,
      show workspaceName≠gauss.WS by decide] using h.workspace
  have hρg : ρ.vars gauss.WS=F.e+1 := by
    rw [hvars gauss.WS (by decide) (by decide)]
    simp [ζ,ξ,show gauss.WS≠gauss.N by decide]
  have hρalias : ρ.vars workspaceName=ρ.vars gauss.WS := hρw.trans hρg.symm
  have hρcommon : Slots F canonical workspaceName (slots n) B ρ :=
    slots_alias F hρ (by decide) hρalias
  have hρn : ρ.vars dimName=n := by
    rw [hvars dimName (by decide) (by decide)]
    simpa [ζ,ξ,show dimName≠gauss.N by decide,
      show dimName≠gauss.WS by decide] using h.dimension
  have hρmod : ρ.vars canonical.modBase=0 := by
    rw [(run_frame hcopy).1 canonical.modBase (by
      simp [Problem18ClaudeIMPCopy20261001.copyLoop,
        Problem18ClaudeIMPCopy20261001.copyBody,
        Problem18ClaudeIMPAxpy20261001.mcall,
        Problem18ClaudeFieldMacros20261001.call,
        Problem18ClaudeFieldMacrosInstancePow20261001.fieldMacros,
        Problem18IMPFieldAddition20261001.pointRoutine,
        Problem18IMPFieldAddition20261001.pointBody,scalarWrites] <;> decide)]
    simpa [ζ,ξ,show canonical.modBase≠gauss.N by decide,
      show canonical.modBase≠gauss.WS by decide] using h.modulus
  have hρlen : (ρ.arrs canonical.mem).length=F.e+1+slots n*F.e := by
    rw [(run_frame hcopy).2.2.1 canonical.mem]
    exact h.length
  have hζalias : ζ.vars gauss.WS=ζ.vars workspaceName := by
    simp [ζ,ξ,h.workspace,show gauss.WS≠gauss.N by decide,
      show workspaceName≠gauss.N by decide,show workspaceName≠gauss.WS by decide]
  have hmatrixρ : Problem18IMPBoundaryAnnihilatorPhase20261002.matrixValue F n ρ=S := by
    ext i j
    unfold Problem18IMPBoundaryAnnihilatorPhase20261002.matrixValue
    rw [val_alias F hρalias,hmem _ (by
      have hadd:=matrix_address_bounds i j
      omega) (Or.inr (by
        have hadd:=matrix_address_bounds i j
        omega))]
    rw [val_alias F hζalias]
    simp only [ζ,ξ,val_setVar F canonical (show gauss.N≠workspaceName by decide),
      val_setVar F canonical (show gauss.WS≠workspaceName by decide)]
    exact h.matrix i j
  have hseedρ : Problem18IMPBoundaryAnnihilatorPhase20261002.seedValue F n ρ=
      (Problem18DeterministicCyclicSweep20261001.sweep S.toLin' n).1 := by
    funext j
    unfold Problem18IMPBoundaryAnnihilatorPhase20261002.seedValue
    rw [val_alias F hρalias,hcopied j.val j.isLt,val_alias F hζalias]
    simp only [ζ,ξ,val_setVar F canonical (show gauss.N≠workspaceName by decide),
      val_setVar F canonical (show gauss.WS≠workspaceName by decide)]
    exact h.vector j
  obtain ⟨τ,hann,hτ,hcoeff,hdegree,hframe,hτw,hτn,hτi,hti,hto⟩:=
    Problem18IMPBoundaryAnnihilatorPhase20261002.program_run F hρcommon hρw hρn hρmod hρlen
      hb.annihilator hb.seed
  refine ⟨τ,hcopyRun.seq hann,hτ,?_,?_,?_,hτw,?_,?_⟩
  · simpa only [hmatrixρ,hseedρ] using hcoeff
  · simpa only [hmatrixρ,hseedρ] using hdegree
  · intro j
    rw [hframe _ (by
      have hj:=j.isLt
      omega) (by omega) (Or.inr (by omega)),
      val_alias F hρalias,hmem _ (by
        have hj:=j.isLt
        omega) (Or.inl (by omega)),val_alias F hζalias]
    simp only [ζ,ξ,val_setVar F canonical (show gauss.N≠workspaceName by decide),
      val_setVar F canonical (show gauss.WS≠workspaceName by decide)]
    exact h.vector j
  · simpa [ζ,ξ] using hti.trans hri
  · simpa [ζ,ξ] using hto.trans hro

end Mathproof.Problem18IMPBoundaryFinalAnnihilator20261002
end

-- Module 1003/1686: Mathproof.Meta.Problem18IMPPolynomialDerivative20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace Mathproof.Problem18IMPPolynomialDerivative20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001
open Problem18ClaudeIMPToeplitzBank20261002 Problem18ClaudePolyExprCom20261001
open Problem18ClaudeFieldMacrosInstancePow20261001
open Problem18IMPPolynomialProductCall20261002 Problem18IMPPolynomialMultiplyAscending20261002

def output : String := "P18.poly.derivative"
def ci : String := "P18.poly.derivative.constantIndex"
def difference : Expr := .bin .sub (.var sizeReg) (.var q.j)
def factorExpr : Expr := .bin .sub difference (.bin .mul (.bin .div difference (.var canonical.p)) (.var canonical.p))
def sourceExpr : Expr := plus (.var tw.pS) (.bin .sub (.var q.j) (.lit 1))
def outputExpr : Expr := plus (.var output) (.var q.j)
def core : Com := .seq (constLoadE canonical q ci (.lit 2) factorExpr)
  (mcall canonical q Primitive.multiply.code (.lit 2) sourceExpr outputExpr)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)
def coreCost : Nat := constCostE (.lit 2) factorExpr F.e+24+10000*(F.e+1)^2

/-- One literal derivative entry: construct the scalar at runtime, then multiply
an actual source coefficient. The source and output buffers are disjoint. -/
theorem core_run {B Sn N j ps ds : Nat} {σ : Env}
    (hS : Slots F canonical WS Sn B σ)
    (hN : σ.vars sizeReg=N) (hj : σ.vars q.j=j)
    (hp : σ.vars tw.pS=ps) (hd : σ.vars output=ds)
    (hj0 : 0<j) (hjN : j<N) (hp5 : 5 ≤ ps) (hd5 : 5 ≤ ds)
    (hpf : ps+N ≤ Sn) (hdf : ds+N ≤ Sn)
    (hsep : ps+N ≤ ds ∨ ds+N ≤ ps) :
    ∃τ,Run B core σ τ (coreCost F) ∧ Slots F canonical WS Sn B τ ∧
      val F canonical WS τ (ds+j)=((N-j:Nat):K)*val F canonical WS σ (ps+(j-1)) ∧
      (∀s<Sn,s≠2 → s≠ds+j → val F canonical WS τ s=val F canonical WS σ s) ∧
      (∀x,x∉regNames canonical → x≠ci → τ.vars x=σ.vars x) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  letI : CharP K F.p:=F.characteristic
  have hSB:=hS.slots_word
  have hpp:=hS.base.prime
  have hpB : F.p<B := by have hh:=hS.base.arithmetic_word;nlinarith
  have hmod : (N-j)%F.p<F.p := Nat.mod_lt _ F.prime.pos
  have en : (Expr.var sizeReg).evalB B σ=some N := by
    simpa only [hN] using evalB_var (σ:=σ) (B:=B) (x:=sizeReg) (by rw [hN];omega)
  have ej : (Expr.var q.j).evalB B σ=some j := by
    simpa only [hj] using evalB_var (σ:=σ) (B:=B) (x:=q.j) (by rw [hj];omega)
  have ep : (Expr.var canonical.p).evalB B σ=some F.p := by
    simpa only [hpp] using evalB_var (σ:=σ) (B:=B) (x:=canonical.p) (by rw [hpp];exact hpB)
  have es:=evalB_bin (op:=Bop.sub) en ej (by change N-j<B;omega)
  have eqt:=evalB_bin (op:=Bop.div) es ep (by change (N-j)/F.p<B;have:=Nat.div_le_self (N-j) F.p;omega)
  have em:=evalB_bin (op:=Bop.mul) eqt ep (by change (N-j)/F.p*F.p<B;have:=Nat.div_mul_le_self (N-j) F.p;omega)
  have ev : factorExpr.evalB B σ=some ((N-j)%F.p) := by
    simpa only [factorExpr,difference,Bop.apply,Nat.mod_eq_sub_div_mul] using
      evalB_bin (op:=Bop.sub) es em (by change (N-j)-(N-j)/F.p*F.p<B;omega)
  obtain ⟨ξ,hc,hs,hfactor,hm,hvars,_,hin,hout⟩ :=
    constE_run (F:=F) (r:=canonical) q ci (by decide) (by decide)
      [] (by simp) (.lit 2) trivial hS (evalB_lit (by omega : 2<B)) (by omega)
      factorExpr [sizeReg,q.j,canonical.p] (by decide) (by simp [factorExpr,difference,VarsIn]) ev hmod
  have ej' : (Expr.var q.j).evalB B ξ=some j := by
    rw [evalB_congr_varsIn (l:=[q.j]) (by intro x hx;simp only [List.mem_singleton] at hx;subst x;exact hvars _ (by decide)) (.var q.j) (by simp [VarsIn])]
    exact ej
  have hps' : ξ.vars tw.pS=ps := (hvars _ (by decide)).trans hp
  have hds' : ξ.vars output=ds := (hvars _ (by decide)).trans hd
  have esub:=evalB_bin (op:=Bop.sub) ej' (evalB_lit (by omega : 1<B)) (by change j-1<B;omega)
  have eps : (Expr.var tw.pS).evalB B ξ=some ps := by
    simpa only [hps'] using evalB_var (σ:=ξ) (B:=B) (x:=tw.pS) (by rw [hps'];omega)
  have eds : (Expr.var output).evalB B ξ=some ds := by
    simpa only [hds'] using evalB_var (σ:=ξ) (B:=B) (x:=output) (by rw [hds'];omega)
  have ea : sourceExpr.evalB B ξ=some (ps+(j-1)) :=
    evalB_bin (op:=Bop.add) eps esub (by change ps+(j-1)<B;omega)
  have eo : outputExpr.evalB B ξ=some (ds+j) :=
    evalB_bin (op:=Bop.add) eds ej' (by change ds+j<B;omega)
  obtain ⟨τ,hr,hvalue,hcall⟩ := slot_call F canonical (fieldMacros F).mul_spec hs
    (.lit 2) sourceExpr outputExpr (evalB_lit (by omega : 2<B)) ea eo
    (by simp [NoVar,sourceExpr,plus,q,tw,canonical])
    (by simp [NoVar,outputExpr,plus,output,q,canonical])
    (by simp [NoVar,outputExpr,plus,output,q,canonical]) (by omega) (by omega) (by omega) (by omega)
    (by rcases hsep with h|h <;> omega)
  have hall:=hc.seq hr
  refine ⟨τ,?_,hcall.slots,?_,?_,?_,?_,?_⟩
  · have hcost : 15+(Expr.lit 2).size+sourceExpr.size+outputExpr.size+(fieldMacros F).costMul=
        24+10000*(F.e+1)^2 := rfl
    change Run B core σ τ _ at hall
    apply hall.mono
    rw [hcost]
    unfold coreCost
    omega
  · change val F canonical q.WS τ (ds+j)=_
    rw [hvalue,hfactor,hm _ (by omega) (by omega),←CharP.cast_eq_mod K F.p (N-j)]
    rfl
  · intro s hsx hs2 hsd
    exact (call_val hcall hsx hsd).trans (hm s hsx hs2)
  · intro x hx hci
    exact (call_regs_all hcall x hx).trans (hvars x hci)
  · exact hcall.inp.trans hin
  · exact hcall.out.trans hout

end Mathproof.Problem18IMPPolynomialDerivative20261002
end

-- Module 1004/1686: Mathproof.Meta.Problem18IMPPolynomialDerivativeController20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace Mathproof.Problem18IMPPolynomialDerivativeController20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning Polynomial
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001
open Problem18ClaudeIMPToeplitzBank20261002 Problem18ClaudePolyExprCom20261001
open Problem18IMPPolynomialProductCall20261002 Problem18IMPPolynomialMultiplyAscending20261002
open Problem18IMPPolynomialDerivative20261002

def body : Com := .seq core (.assign q.j (plus (.var q.j) (.lit 1)))
def loop : Com := .while (.lt (.var q.j) (.var sizeReg)) body
def program : Com := .seq (constLoadE canonical q ci (.var output) (.lit 0))
  (.seq (.assign q.j (.lit 1)) loop)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)
noncomputable def entry (σ : Env) (N ps i : Nat) : K :=
  if i=0 then 0 else ((N-i:Nat):K)*val F canonical WS σ (ps+(i-1))
def loopCost (N : Nat) := (coreCost F+9)*N+4

theorem loop_run {B Sn N ps ds : Nat} {σ : Env}
    (hS : Slots F canonical WS Sn B σ)
    (hN : σ.vars sizeReg=N) (hj : σ.vars q.j=1) (hN1 : 1 ≤ N)
    (hp : σ.vars tw.pS=ps) (hd : σ.vars output=ds)
    (hp5 : 5 ≤ ps) (hd5 : 5 ≤ ds) (hpf : ps+N ≤ Sn) (hdf : ds+N ≤ Sn)
    (hsep : ps+N ≤ ds ∨ ds+N ≤ ps) (hz : val F canonical WS σ ds=0) :
    ∃τ,Run B loop σ τ (loopCost F N) ∧ Slots F canonical WS Sn B τ ∧
      (∀i<N,val F canonical WS τ (ds+i)=entry F σ N ps i) ∧
      (∀s<Sn,s≠2 → (s<ds ∨ ds+N ≤ s) → val F canonical WS τ s=val F canonical WS σ s) ∧
      (∀x,x∉regNames canonical → x≠ci → x≠q.j → τ.vars x=σ.vars x) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hSB:=hS.slots_word
  let I : Env → Prop := fun τ => Slots F canonical WS Sn B τ ∧
    1 ≤ τ.vars q.j ∧ τ.vars q.j ≤ N ∧
    (∀x,x∉regNames canonical → x≠ci → x≠q.j → τ.vars x=σ.vars x) ∧
    (∀i<N,val F canonical WS τ (ds+i)=if i<τ.vars q.j then entry F σ N ps i else val F canonical WS σ (ds+i)) ∧
    (∀s<Sn,s≠2 → (s<ds ∨ ds+N ≤ s) → val F canonical WS τ s=val F canonical WS σ s) ∧
    τ.inp=σ.inp ∧ τ.out=σ.out
  have hI : I σ := by
    refine ⟨hS,by omega,by omega,fun _ _ _ _=>rfl,?_,fun _ _ _ _=>rfl,rfl,rfl⟩
    intro i hi
    rw [hj]
    by_cases he : i=0
    · subst i;simp only [Nat.add_zero,show (0:Nat)<1 by omega,if_pos,entry];exact hz
    · rw [if_neg (by omega)]
  have hNτ : ∀τ,I τ → τ.vars sizeReg=N := by
    intro τ h;rw [h.2.2.2.1 sizeReg (by decide) (by decide) (by decide)];exact hN
  have hdef : ∀τ,I τ → ∃b,(Cond.lt (.var q.j) (.var sizeReg)).evalB B τ=some b := by
    intro τ h
    exact evalB_condLt_vars (by have:=h.2.2.1;omega) (by rw [hNτ τ h];omega)
  have hstep : ∀τ,I τ → (Cond.lt (.var q.j) (.var sizeReg)).evalB B τ=some true →
      ∃τ',Run B body τ τ' (coreCost F+4) ∧ I τ' ∧ N-τ'.vars q.j<N-τ.vars q.j := by
    intro τ h hc
    have hn:=hNτ τ h
    obtain ⟨hs,hj1,hjN,hvars,hdst,hframe,hin,hout⟩:=h
    have hjlt : τ.vars q.j<N := by
      rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by rw [hn];omega))] at hc
      simpa only [hn,Option.some.injEq,decide_eq_true_eq] using hc
    have hp' : τ.vars tw.pS=ps := (hvars _ (by decide) (by decide) (by decide)).trans hp
    have hd' : τ.vars output=ds := (hvars _ (by decide) (by decide) (by decide)).trans hd
    obtain ⟨ξ,hr,hξ,hvalue,hmem,hreg,hi,ho⟩:=core_run F hs hn rfl hp' hd' (by omega) hjlt hp5 hd5 hpf hdf hsep
    have hjξ : ξ.vars q.j=τ.vars q.j := hreg _ (by decide) (by decide)
    have he : (plus (.var q.j) (.lit 1)).evalB B ξ=some (τ.vars q.j+1) :=
      evalB_bin (op:=Bop.add) (by simpa only [hjξ] using evalB_var (σ:=ξ) (B:=B) (x:=q.j) (by rw [hjξ];omega))
        (evalB_lit (by omega : 1<B)) (by change τ.vars q.j+1<B;omega)
    refine ⟨ξ.setVar q.j (τ.vars q.j+1),hr.seq (Run.assign he),?_,?_⟩
    · refine ⟨Slots.setVar F canonical hξ (by decide) (by decide) _,?_,?_,?_,?_,?_,?_,?_⟩
      · simp only [vars_setVar,if_true];omega
      · simp only [vars_setVar,if_true];omega
      · intro x hx hci hqj
        rw [vars_setVar,if_neg hqj,hreg x hx hci];exact hvars x hx hci hqj
      · intro i hiN
        rw [val_setVar F canonical (by decide : q.j≠WS)]
        simp only [vars_setVar,if_true]
        by_cases hij : i=τ.vars q.j
        · subst i
          rw [if_pos (Nat.lt_succ_self _),hvalue]
          unfold entry
          rw [if_neg (by omega)]
          congr 1
          apply hframe _ (by omega) (by omega)
          rcases hsep with h|h <;> omega
        · rw [hmem _ (by omega) (by omega) (by omega),hdst i hiN]
          by_cases hit : i<τ.vars q.j
          · rw [if_pos hit,if_pos (by omega)]
          · rw [if_neg hit,if_neg (by omega)]
      · intro s hsx hs2 hso
        rw [val_setVar F canonical (by decide : q.j≠WS),hmem s hsx hs2 (by rcases hso with h|h <;> omega)]
        exact hframe s hsx hs2 hso
      · exact hi.trans hin
      · exact ho.trans hout
    · simp only [vars_setVar,if_true];omega
  obtain ⟨τ,hr,hτ,hfalse⟩:=Run.while_count I (fun τ=>N-τ.vars q.j) (coreCost F+4) hdef hstep hI
  have hn:=hNτ τ hτ
  obtain ⟨hs,hj1,hjN,hvars,hdst,hframe,hin,hout⟩:=hτ
  have hjeq : τ.vars q.j=N := by
    rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by rw [hn];omega))] at hfalse
    simp only [hn,Option.some.injEq,decide_eq_false_iff_not] at hfalse
    omega
  refine ⟨τ,hr.mono ?_,hs,?_,hframe,hvars,hin,hout⟩
  · simp only [loopCost,Cond.size,Expr.size]
    have hh:=Nat.mul_le_mul_left (coreCost F+9) (Nat.sub_le N (σ.vars q.j))
    nlinarith
  · intro i hi;rw [hdst i hi,if_pos (by omega)]

end Mathproof.Problem18IMPPolynomialDerivativeController20261002
end

-- Module 1005/1686: Mathproof.Meta.Problem18IMPPolynomialDerivativeComplete20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace Mathproof.Problem18IMPPolynomialDerivativeComplete20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning Polynomial
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001
open Problem18ClaudeIMPToeplitzBank20261002 Problem18ClaudePolyExprCom20261001
open Problem18IMPPolynomialProductCall20261002 Problem18IMPPolynomialMultiplyAscending20261002
open Problem18IMPPolynomialDerivative20261002 Problem18IMPPolynomialDerivativeController20261002
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

def budget (N : Nat) := constCostE (.var output) (.lit 0) F.e+2+loopCost F N

theorem entry_derivative {N ps : Nat} {σ : Env} (P : K[X]) (hP : P.degree<N)
    (hp : ∀i<N,val F canonical WS σ (ps+i)=P.coeff (N-1-i)) (i : Nat) (hi : i<N) :
    entry F σ N ps i=P.derivative.coeff (N-1-i) := by
  by_cases hi0 : i=0
  · subst i
    simp only [entry,if_true,Nat.sub_zero]
    rw [coeff_derivative,show N-1+1=N by omega,coeff_eq_zero_of_degree_lt hP,zero_mul]
  · rw [entry,if_neg hi0,hp (i-1) (by omega),coeff_derivative]
    rw [show N-1-(i-1)=N-i by omega,show N-1-i+1=N-i by omega]
    rw [show ((N-1-i:Nat):K)+1=((N-i:Nat):K) by
      have hc := congrArg (fun t : Nat => (t : K)) (show N-1-i+1=N-i by omega)
      simpa only [Nat.cast_add,Nat.cast_one] using hc]
    exact mul_comm _ _

/-- Complete native derivative: the program constructs its leading zero and
counter, then executes the bounded coefficient loop on actual input memory. -/
theorem derivative_run {B Sn N ps ds : Nat} {σ : Env}
    (hS : Slots F canonical WS Sn B σ) (hN : σ.vars sizeReg=N) (hN1 : 1 ≤ N)
    (hp : σ.vars tw.pS=ps) (hd : σ.vars output=ds)
    (hp5 : 5 ≤ ps) (hd5 : 5 ≤ ds) (hpf : ps+N ≤ Sn) (hdf : ds+N ≤ Sn)
    (hsep : ps+N ≤ ds ∨ ds+N ≤ ps)
    (P : K[X]) (hP : P.degree<N)
    (hcoef : ∀i<N,val F canonical WS σ (ps+i)=P.coeff (N-1-i)) :
    ∃τ,Run B Problem18IMPPolynomialDerivativeController20261002.program σ τ (budget F N) ∧ Slots F canonical WS Sn B τ ∧
      (∀i<N,val F canonical WS τ (ds+i)=P.derivative.coeff (N-1-i)) ∧
      (∀s<Sn,s≠2 → (s<ds ∨ ds+N ≤ s) → val F canonical WS τ s=val F canonical WS σ s) ∧
      (∀x,x∉regNames canonical → x≠ci → x≠q.j → τ.vars x=σ.vars x) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hSB:=hS.slots_word
  obtain ⟨ξ,hz,hs,hzero,hmem,hvars,_,hin,hout⟩:=
    constE_run (F:=F) (r:=canonical) q ci (by decide) (by decide)
      [output] (by decide) (.var output) (by simp [VarsIn]) hS
      (by simpa only [hd] using evalB_var (σ:=σ) (B:=B) (x:=output) (by rw [hd];omega))
      (by omega) (.lit 0) [] (by simp) trivial (evalB_lit (by omega : 0<B)) F.prime.pos
  let ξ':=ξ.setVar q.j 1
  have hs' : Slots F canonical WS Sn B ξ' := Slots.setVar F canonical hs (by decide) (by decide) 1
  have hn' : ξ'.vars sizeReg=N := by
    change ξ.vars sizeReg=N;rw [hvars _ (by decide)];exact hN
  have hp' : ξ'.vars tw.pS=ps := by
    change ξ.vars tw.pS=ps;rw [hvars _ (by decide)];exact hp
  have hd' : ξ'.vars output=ds := by
    change ξ.vars output=ds;rw [hvars _ (by decide)];exact hd
  have hz' : val F canonical WS ξ' ds=0 := by
    change val F canonical q.WS ξ ds=0
    simpa only [Nat.cast_zero] using hzero
  have hsrc : ∀i<N,val F canonical WS ξ' (ps+i)=val F canonical WS σ (ps+i) := by
    intro i hi
    change val F canonical q.WS ξ (ps+i)=val F canonical q.WS σ (ps+i)
    apply hmem _ (by omega)
    rcases hsep with h|h <;> omega
  obtain ⟨τ,hl,ht,hcoeff,hframe,hreg,hli,hlo⟩:=loop_run F hs' hn'
    (by simp [ξ']) hN1 hp' hd' hp5 hd5 hpf hdf hsep hz'
  have ha : Run B (.assign q.j (.lit 1)) ξ ξ' 2 :=
    Run.assign (evalB_lit (by omega : 1<B))
  have hall:=hz.seq (ha.seq hl)
  refine ⟨τ,?_,ht,?_,?_,?_,?_,?_⟩
  · simpa only [Problem18IMPPolynomialDerivativeController20261002.program,budget,Nat.add_assoc] using hall
  · intro i hi
    rw [hcoeff i hi]
    apply entry_derivative F P hP
    · intro j hj;exact (hsrc j hj).trans (hcoef j hj)
    · exact hi
  · intro s hsx hs2 hso
    rw [hframe s hsx hs2 hso]
    change val F canonical q.WS ξ s=val F canonical q.WS σ s
    apply hmem s hsx
    rcases hso with h|h <;> omega
  · intro x hx hci hqj
    rw [hreg x hx hci hqj]
    change (ξ.setVar q.j 1).vars x=σ.vars x
    rw [vars_setVar,if_neg hqj,hvars x hci]
  · exact hli.trans hin
  · exact hlo.trans hout

end Mathproof.Problem18IMPPolynomialDerivativeComplete20261002
end

-- Module 1006/1686: Mathproof.Meta.Problem18IMPPolynomialUnitCheck20261002
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18IMPPolynomialUnitCheck20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning Polynomial
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001
open Problem18IMPPolynomialShift20261001

/-- The scan's zero flag is tested before its potentially unused pivot register. -/
def finish (q : RNames) : Com :=
  .ite (.eq (.var q.f) (.lit 1))
    (.ite (.eq (.var q.pv) (.bin .sub (.var q.n) (.lit 1)))
      (.assign q.w (.lit 1)) (.assign q.w (.lit 0)))
    (.assign q.w (.lit 0))

def program (q : RNames) : Com := .seq (leadingProgram q) (finish q)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem scan_unit_iff (P : K[X]) {n fv pv : Nat}
    (h : (fv=0 ∧ P=0) ∨ (fv=1 ∧ pv<n ∧ P≠0 ∧ P.natDegree=n-1-pv)) :
    (fv=1 ∧ pv=n-1) ↔ IsUnit P := by
  rcases h with ⟨hf,hp⟩|⟨hf,hpn,hp,hd⟩
  · simp [hf,hp]
  · rw [hf,eq_self_iff_true,true_and,isUnit_iff_degree_eq_zero,degree_eq_natDegree hp]
    have hn : P.natDegree=0 ↔ pv=n-1 := by rw [hd];omega
    simpa only [Nat.cast_eq_zero] using hn.symm

/-- Literal bounded conditionals convert an actual scan result into a scalar bit. -/
theorem finish_run (q : RNames) {B n fv pv : Nat} {σ : Env}
    (hn : σ.vars q.n=n) (hf : σ.vars q.f=fv) (hp : σ.vars q.pv=pv)
    (hnB : n<B) (h1B : 1<B) (hfv : fv=0 ∨ fv=1)
    (hpB : fv=1 → pv<B) :
    ∃τ,Run B (finish q) σ τ 12 ∧
      τ=σ.setVar q.w (if fv=1 ∧ pv=n-1 then 1 else 0) := by
  have ef : (Expr.var q.f).evalB B σ=some fv := by
    simpa only [hf] using evalB_var (σ:=σ) (B:=B) (x:=q.f) (by rw [hf];rcases hfv with h|h <;> omega)
  have e1 := evalB_lit (σ:=σ) h1B
  have e0 := evalB_lit (σ:=σ) (show 0<B by omega)
  by_cases hf1 : fv=1
  · have ec : (Cond.eq (.var q.f) (.lit 1)).evalB B σ=some true := by
      simpa [hf1] using evalB_condEq ef e1
    have ep : (Expr.var q.pv).evalB B σ=some pv := by
      simpa only [hp] using evalB_var (σ:=σ) (B:=B) (x:=q.pv) (by rw [hp];exact hpB hf1)
    have en : (Expr.var q.n).evalB B σ=some n := by
      simpa only [hn] using evalB_var (σ:=σ) (B:=B) (x:=q.n) (by rw [hn];exact hnB)
    have es : (Expr.bin .sub (.var q.n) (.lit 1)).evalB B σ=some (n-1) :=
      evalB_bin (op:=.sub) en e1 (by change n-1<B;omega)
    by_cases he : pv=n-1
    · have eh : (Cond.eq (.var q.pv) (.bin .sub (.var q.n) (.lit 1))).evalB B σ=some true := by
        simpa [he] using evalB_condEq ep es
      refine ⟨σ.setVar q.w 1,?_,by rw [if_pos ⟨hf1,he⟩]⟩
      exact (Run.ite_true ec (Run.ite_true eh (Run.assign e1))).mono (by simp [Cond.size,Expr.size])
    · have eh : (Cond.eq (.var q.pv) (.bin .sub (.var q.n) (.lit 1))).evalB B σ=some false := by
        simpa [he] using evalB_condEq ep es
      refine ⟨σ.setVar q.w 0,?_,by rw [if_neg (by simp [he])]⟩
      exact (Run.ite_true ec (Run.ite_false eh (Run.assign e0))).mono (by simp [Cond.size,Expr.size])
  · have ec : (Cond.eq (.var q.f) (.lit 1)).evalB B σ=some false := by
      simpa [hf1] using evalB_condEq ef e1
    refine ⟨σ.setVar q.w 0,?_,by rw [if_neg (by simp [hf1])]⟩
    exact (Run.ite_false ec (Run.assign e0)).mono (by simp [Cond.size,Expr.size])

/-- Complete scan and decision on an actually stored padded polynomial. -/
theorem program_run (q : RNames) (hq : q.Valid canonical)
    {B Sn n u : Nat} {σ : Env} (hS : Slots F canonical q.WS Sn B σ)
    (hN : σ.vars q.N=n) (hn : σ.vars q.n=n) (hu : σ.vars q.u=u)
    (hfit : Problem18ClaudeIMPPivot20261001.rowStart n u+n ≤ Sn)
    (hz : val F canonical q.WS σ 0=0) (huB : u<B) (h1B : 1<B)
    (P : K[X]) (htail : ∀i,n ≤ i → P.coeff i=0)
    (hcoef : ∀i<n,val F canonical q.WS σ
      (Problem18ClaudeIMPPivot20261001.rowStart n u+i)=P.coeff (n-1-i)) :
    ∃τ,Run B (program q) σ τ ((52+1000*(F.e+1))*(n+1)+12) ∧
      Slots F canonical q.WS Sn B τ ∧ (τ.vars q.w=1 ↔ IsUnit P) ∧
      (τ.vars q.w=0 ∨ τ.vars q.w=1) ∧
      (∀s,val F canonical q.WS τ s=val F canonical q.WS σ s) ∧
      (∀x,x∉regNames canonical → x≠q.i → x≠q.f → x≠q.pv → x≠q.w → τ.vars x=σ.vars x) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  classical
  obtain ⟨ξ,hr,hs,hm,hscan,hv,hin,hout⟩:=leading_run F q hq hS hN hn hu hfit hz huB P htail hcoef
  have hnξ : ξ.vars q.n=n := (hv _ (hq.2 _ (by simp [RNames.list]))
    (hq.ne_of (by intro h;simp [RNames.list,h]))
    (hq.ne_of (by intro h;simp [RNames.list,h]))
    (hq.ne_of (by intro h;simp [RNames.list,h]))).trans hn
  have hscan' : (ξ.vars q.f=0 ∧ P=0) ∨
      (ξ.vars q.f=1 ∧ ξ.vars q.pv<n ∧ P≠0 ∧ P.natDegree=n-1-ξ.vars q.pv) := by
    rcases hscan with h|⟨a,b,c,d,_⟩
    · exact Or.inl h
    · exact Or.inr ⟨a,b,c,d⟩
  have hnb : n<B := by
    have := hs.slots_word
    unfold Problem18ClaudeIMPPivot20261001.rowStart at hfit
    omega
  have hf : ξ.vars q.f=0 ∨ ξ.vars q.f=1 := by
    rcases hscan' with h|h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have hp : ξ.vars q.f=1 → ξ.vars q.pv<B := by
    intro h
    rcases hscan' with hh|hh
    · omega
    · omega
  obtain ⟨τ,ht,he⟩:=finish_run q hnξ rfl rfl hnb h1B hf hp
  subst τ
  have hqw : q.w≠q.WS := hq.ne_of (by intro h;simp [RNames.list,h])
  refine ⟨_,hr.seq ht,Slots.setVar F canonical hs (hq.2 _ (by simp [RNames.list])) hqw _,?_,?_,?_,?_,hin,hout⟩
  · simp only [vars_setVar,if_true]
    rw [ite_eq_left_iff]
    simpa only [zero_ne_one,imp_false,not_not] using scan_unit_iff P hscan'
  · simp only [vars_setVar,if_true]
    split <;> simp
  · intro s
    rw [val_setVar F canonical hqw,hm]
  · intro x hx hxi hxf hxp hxw
    rw [vars_setVar,if_neg hxw,hv x hx hxi hxf hxp]

end Mathproof.Problem18IMPPolynomialUnitCheck20261002
end

-- Module 1007/1686: Mathproof.Meta.Problem18IMPPolynomialSquarefree20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace Mathproof.Problem18IMPPolynomialSquarefree20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning Polynomial
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001
open Problem18ClaudeIMPToeplitzBank20261002 Problem18ClaudePolyExprCom20261001
open Problem18IMPPolynomialProductCall20261002
open Problem18IMPPolynomialMultiplyAscending20261002
open Problem18IMPPolynomialDerivative20261002
open Problem18IMPPolynomialRemainderSetup20261001

def counter := "P18.poly.squarefree.euclid"
def gcdUnit : Com := .seq (Problem18IMPPolynomialGCD20261001.routine q counter)
  (.seq (.assign q.N (.var q.n)) (.seq (.assign q.u (.lit 0))
    (Problem18IMPPolynomialUnitCheck20261002.program q)))
def program : Com := .seq (constLoadE canonical q ci (.lit 0) (.lit 0))
  (.seq Problem18IMPPolynomialDerivativeController20261002.program gcdUnit)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)
noncomputable def gcdCost (N : Nat) := Problem18IMPPolynomialGCD20261001.budget F q N+
  (4+((52+1000*(F.e+1))*(N+1)+12))
noncomputable def cost (N : Nat) := constCostE (.lit 0) (.lit 0) F.e+
  (Problem18IMPPolynomialDerivativeComplete20261002.budget F N+gcdCost F N)

theorem gcd_unit_run {B Sn N : Nat} {σ : Env} {P Q : K[X]}
    (h : Buffers F q Sn B N P Q σ) (hfit : 5+N+N+N+N ≤ Sn) :
    ∃τ,Run B gcdUnit σ τ (gcdCost F N) ∧ Slots F canonical WS Sn B τ ∧
      (τ.vars q.w=1 ↔ IsUnit (gcd P Q)) ∧
      (τ.vars q.w=0 ∨ τ.vars q.w=1) ∧
      (∀s<Sn,5+N+N+N+N ≤ s → val F canonical WS τ s=val F canonical WS σ s) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hword:=h.slots.slots_word
  obtain ⟨ξ,R,hr,hb,hvars,hin,hout,hmem⟩:=
    Problem18IMPPolynomialGCDFullFrame20261002.routine_run_framed F q names_valid counter
      (by constructor <;> decide) h hfit
  let ξ₁:=ξ.setVar q.N N
  let ξ₂:=ξ₁.setVar q.u 0
  have hb₁ : Buffers F q Sn B N (gcd P Q) R ξ₁ :=
    Buffers.setVar F q hb (by decide) (by decide) (by decide)
  have hb₂ : Buffers F q Sn B N (gcd P Q) R ξ₂ :=
    Buffers.setVar F q hb₁ (by decide) (by decide) (by decide)
  have ha : Run B (.assign q.N (.var q.n)) ξ ξ₁ 2 :=
    Run.assign (by simpa only [hb.capacity] using evalB_var (σ:=ξ) (B:=B) (x:=q.n) (by rw [hb.capacity];omega))
  have hz : Run B (.assign q.u (.lit 0)) ξ₁ ξ₂ 2 := Run.assign (evalB_lit (by omega))
  have ht : ∀i,N ≤ i → (gcd P Q).coeff i=0 := by
    intro i hi
    rcases hb₂.firstCapacity with h0|hdeg
    · simp [h0]
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  obtain ⟨τ,hu,hs,hflag,hbit,hm,hv,hi,ho⟩:=
    Problem18IMPPolynomialUnitCheck20261002.program_run F q names_valid hb₂.slots
      (by simp [ξ₂,ξ₁,q]) hb₂.capacity (by simp [ξ₂])
      (by simpa [Problem18ClaudeIMPPivot20261001.rowStart] using (show 5+N+N ≤ Sn by omega))
      hb₂.zero (by omega : 0<B) (by omega) (gcd P Q) ht
      (by simpa [Problem18ClaudeIMPPivot20261001.rowStart] using hb₂.first)
  refine ⟨τ,?_,hs,hflag,hbit,?_,hi.trans hin,ho.trans hout⟩
  · exact (hr.seq (ha.seq (hz.seq hu))).mono (by unfold gcdCost;omega)
  · intro s hsn htail
    change val F canonical q.WS τ s=val F canonical q.WS σ s
    rw [hm s]
    rw [val_setVar F canonical (by decide : q.u≠q.WS),val_setVar F canonical (by decide : q.N≠q.WS)]
    exact hmem s hsn htail

/-- Actual finite-field squarefree test: construct zero, compute derivative,
run normalized Euclid, scan the resulting gcd, and write the decision bit. -/
theorem squarefree_run {B Sn N : Nat} {σ : Env}
    (hS : Slots F canonical WS Sn B σ) (hN : σ.vars sizeReg=N)
    (hn : σ.vars q.n=N) (hp : σ.vars tw.pS=5+N)
    (hd : σ.vars output=5+N+N) (hN1 : 1 ≤ N) (hfit : 5+N+N+N+N ≤ Sn)
    (P : K[X]) (hP : P.degree<N)
    (hcoef : ∀i<N,val F canonical WS σ (5+N+i)=P.coeff (N-1-i)) :
    ∃τ,Run B program σ τ (cost F N) ∧ Slots F canonical WS Sn B τ ∧
      (τ.vars q.w=1 ↔ Squarefree P) ∧
      (τ.vars q.w=0 ∨ τ.vars q.w=1) ∧
      (∀s<Sn,5+N+N+N+N ≤ s → val F canonical WS τ s=val F canonical WS σ s) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hword:=hS.slots_word
  obtain ⟨ξ,hz,hs,hzero,hm,hv,_,hi,ho⟩:=
    constE_run (F:=F) (r:=canonical) q ci (by decide) (by decide) [] (by simp)
      (.lit 0) trivial hS (evalB_lit (by omega : 0<B)) (by omega)
      (.lit 0) [] (by simp) trivial (evalB_lit (by omega)) F.prime.pos
  have hNξ : ξ.vars sizeReg=N := (hv _ (by decide)).trans hN
  have hnξ : ξ.vars q.n=N := (hv _ (by decide)).trans hn
  have hpξ : ξ.vars tw.pS=5+N := (hv _ (by decide)).trans hp
  have hdξ : ξ.vars output=5+N+N := (hv _ (by decide)).trans hd
  have hcξ : ∀i<N,val F canonical WS ξ (5+N+i)=P.coeff (N-1-i) := by
    intro i hii
    change val F canonical q.WS ξ _=_
    rw [hm _ (by omega) (by omega)]
    exact hcoef i hii
  obtain ⟨ζ,hdRun,hζ,hder,hframe,hreg,hdi,hdo⟩:=
    Problem18IMPPolynomialDerivativeComplete20261002.derivative_run F hs hNξ hN1 hpξ hdξ
      (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) P hP hcξ
  have hb : Buffers F q Sn B N P P.derivative ζ := by
    refine ⟨hζ,(hreg _ (by decide) (by decide) (by decide)).trans hnξ,?_,?_,hder,by omega,?_,?_⟩
    · change val F canonical WS ζ 0=0
      rw [hframe 0 (by omega) (by omega) (Or.inl (by omega))]
      change val F canonical q.WS ξ 0=0
      simpa only [Nat.cast_zero] using hzero
    · intro i hii
      change val F canonical WS ζ (5+N+i)=_
      rw [hframe _ (by omega) (by omega) (Or.inl (by omega))]
      exact hcξ i hii
    · by_cases h0 : P=0
      · exact Or.inl h0
      · exact Or.inr ((Polynomial.natDegree_lt_iff_degree_lt h0).mpr hP)
    · by_cases h0 : P.derivative=0
      · exact Or.inl h0
      · exact Or.inr ((Polynomial.natDegree_lt_iff_degree_lt h0).mpr (lt_of_le_of_lt degree_derivative_le hP))
  obtain ⟨τ,hg,ht,hflag,hbit,hgf,hgi,hgo⟩:=gcd_unit_run F hb hfit
  refine ⟨τ,?_,ht,?_,hbit,?_,hgi.trans (hdi.trans hi),hgo.trans (hdo.trans ho)⟩
  · simpa only [program,cost] using hz.seq (hdRun.seq hg)
  · rw [hflag,gcd_isUnit_iff]
    exact (show IsCoprime P P.derivative ↔ P.Separable from Iff.rfl).trans
      PerfectField.separable_iff_squarefree
  · intro s hsn htail
    rw [hgf s hsn htail,hframe s hsn (by omega) (Or.inr (by omega))]
    change val F canonical q.WS ξ s=val F canonical q.WS σ s
    exact hm s hsn (by omega)

end Mathproof.Problem18IMPPolynomialSquarefree20261002
end

-- Module 1008/1686: Mathproof.Meta.Problem18IMPPolynomialGCDBounds20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
namespace Mathproof.Problem18IMPPolynomialGCDBounds20261002
open Lax13Proofs.Imp
open Problem18AllFormatRoot20260930 Problem18IMPConcreteEliminationBounds20261001
open Problem18ClaudeIMPAxpy20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPCopy20261001
open Problem18ClaudeFieldMacrosInstancePow20261001
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem copy_cost_formula (D S : Expr) (N : Nat) :
    copyCost (fieldMacros F) D S N=(34+D.size+2*S.size+1000*(F.e+1))*N+6 := by
  change 2+(4+(30+D.size+2*S.size+1000*(F.e+1)))*N+4=_
  ring

/-- Cubic capacity majorant of the literal normalized Euclidean program,
including coefficient cancellation, all scans, buffer copies and normalization. -/
theorem gcd_budget_le (q : RNames) (N : Nat) :
    Problem18IMPPolynomialGCD20261001.budget F q N ≤
      100000*macroBudget F*(N+1)^3 := by
  simp only [Problem18IMPPolynomialGCD20261001.budget,
    Problem18IMPPolynomialEuclidStep20261001.budget,
    Problem18IMPPolynomialRemainderSetup20261001.routineBudget,
    Problem18IMPPolynomialRemainderControl20261001.bodyBudget,
    Problem18IMPPolynomialRemainderControl20261001.branchBudget,
    Problem18IMPPolynomialCancel20261001.budget,
    Problem18IMPPolynomialSwap20261001.budget,
    Problem18IMPPolynomialMonicSetup20261001.routineBudget,
    Problem18IMPPolynomialMonicSetup20261001.prepareBudget,
    Problem18IMPPolynomialMonicSetup20261001.activeBudget,
    Problem18IMPPolynomialMonic20261001.budget,
    Problem18IMPPolynomialShift20261001.budget,
    copy_cost_formula,
    Problem18IMPPolynomialRemainder20261001.dst,
    Problem18IMPPolynomialRemainder20261001.src,
    Problem18IMPPolynomialSwap20261001.first,
    Problem18IMPPolynomialSwap20261001.second,
    Problem18IMPPolynomialSwap20261001.temporary,
    Problem18IMPPolynomialMonicSetup20261001.leading,
    Problem18ClaudeIMPAxpy20261001.plus,Expr.size,macroBudget]
  ring_nf
  omega

end Mathproof.Problem18IMPPolynomialGCDBounds20261002
end

-- Module 1009/1686: Mathproof.Meta.Problem18IMPPolynomialDerivativeBounds20261002
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18IMPPolynomialDerivativeBounds20261002
open Lax13Proofs.Imp
open Problem18AllFormatRoot20260930 Problem18IMPConcreteEliminationBounds20261001
open Problem18ClaudePolyExprCom20261001
open Problem18IMPPolynomialDerivative20261002 Problem18IMPPolynomialDerivativeController20261002
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

/-- Linear capacity bound on the complete executed native derivative. -/
theorem derivative_budget_le (N : Nat) :
    Problem18IMPPolynomialDerivativeComplete20261002.budget F N ≤
      200*macroBudget F*(N+1) := by
  have hc : coreCost F+9 ≤ 100*macroBudget F := by
    unfold coreCost constCostE factorExpr difference macroBudget
    simp only [Expr.size]
    omega
  have hz : constCostE (.var output) (.lit 0) F.e+6 ≤ 100*macroBudget F := by
    unfold constCostE macroBudget
    simp only [Expr.size]
    omega
  have hm:=Nat.mul_le_mul_right N hc
  unfold Problem18IMPPolynomialDerivativeComplete20261002.budget loopCost
  nlinarith only [hm,hz,Nat.zero_le (macroBudget F*N)]

end Mathproof.Problem18IMPPolynomialDerivativeBounds20261002
end

-- Module 1010/1686: Mathproof.Meta.Problem18IMPPolynomialSquarefreeBounds20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Mathproof.Problem18IMPPolynomialSquarefreeBounds20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning Polynomial
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPConcreteEliminationBounds20261001 Problem18ClaudePolyExprCom20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPToeplitzBank20261002
open Problem18IMPPolynomialProductCall20261002 Problem18IMPPolynomialMultiplyAscending20261002
open Problem18IMPPolynomialDerivative20261002 Problem18IMPPolynomialSquarefree20261002
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem cost_le (N : Nat) : cost F N ≤ 200000*macroBudget F*(N+1)^3 := by
  have hg:=Problem18IMPPolynomialGCDBounds20261002.gcd_budget_le F q N
  have hd:=Problem18IMPPolynomialDerivativeBounds20261002.derivative_budget_le F N
  have hs : 52+1000*(F.e+1) ≤ 100*macroBudget F := by unfold macroBudget;omega
  have hz : constCostE (.lit 0) (.lit 0) F.e+16 ≤ 100*macroBudget F := by
    unfold constCostE macroBudget
    simp only [Expr.size]
    omega
  have hp : N+1 ≤ (N+1)^3 := by nlinarith only [Nat.zero_le (N^3),Nat.zero_le (N^2)]
  have hw : 1 ≤ macroBudget F := by unfold macroBudget;omega
  have hscan:=Nat.mul_le_mul_right (N+1) hs
  have hlin:=Nat.mul_le_mul_left (300*macroBudget F) hp
  have hconst : 100*macroBudget F ≤ 100*macroBudget F*(N+1)^3 := by
    have := Nat.mul_le_mul_left (100*macroBudget F) (Nat.one_le_pow 3 (N+1) (by omega))
    simpa only [Nat.mul_one] using this
  unfold cost gcdCost
  nlinarith only [hg,hd,hscan,hz,hlin,hconst,Nat.zero_le (macroBudget F*(N+1)^3)]

/-- Full primitive call-site package: one actual native polynomial squarefree
program, exact decision, protected memory, and a uniform cubic work ceiling. -/
theorem squarefree_run_polynomial {B Sn N : Nat} {σ : Env}
    (hS : Slots F canonical WS Sn B σ) (hN : σ.vars sizeReg=N)
    (hn : σ.vars q.n=N) (hp : σ.vars tw.pS=5+N)
    (hd : σ.vars output=5+N+N) (hN1 : 1 ≤ N) (hfit : 5+N+N+N+N ≤ Sn)
    (P : K[X]) (hP : P.degree<N)
    (hcoef : ∀i<N,val F canonical WS σ (5+N+i)=P.coeff (N-1-i)) :
    ∃τ,Run B Problem18IMPPolynomialSquarefree20261002.program σ τ
        (200000*macroBudget F*(N+1)^3) ∧ Slots F canonical WS Sn B τ ∧
      (τ.vars q.w=1 ↔ Squarefree P) ∧
      (τ.vars q.w=0 ∨ τ.vars q.w=1) ∧
      (∀s<Sn,5+N+N+N+N ≤ s → val F canonical WS τ s=val F canonical WS σ s) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨τ,hr,rest⟩:=squarefree_run F hS hN hn hp hd hN1 hfit P hP hcoef
  exact ⟨τ,hr.mono (cost_le F N),rest⟩

end Mathproof.Problem18IMPPolynomialSquarefreeBounds20261002
end

-- Module 1011/1686: Mathproof.Meta.Problem18CyclicBoundaryRecognizer20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Mathproof.Problem18CyclicBoundaryRecognizer20261002
open Matrix CompPoly Polynomial
open Problem18VectorAnnihilator20261001
open Problem18KrylovBoundary20260930 Problem18PfaffianSimplePrimary20260930
open Problem18CyclicPrimaryVectors20260930 Problem18ArrayElimination20260929
open Problem18CompPolyBoundaryRecognizer20260930
variable {K : Type} [Field K] [Fintype K] [BEq K] [LawfulBEq K] [DecidableEq K] {n : Nat}

theorem annihilator_natDegree (S : Module.End K (Fin n→K)) (z : Fin n→K) :
    (vectorAnnihilator S z).natDegree=(firstDegree S z).val := by
  have h := relation_degree S z (firstDegree S z).val
  rw [degree_eq_natDegree (relation_monic S z _).ne_zero] at h
  exact_mod_cast h

theorem annihilator_eq_charpoly_of_firstDegree (S : Module.End K (Fin n→K)) (z : Fin n→K)
    (hd : (firstDegree S z).val=n) : vectorAnnihilator S z=S.charpoly := by
  have hf := vectorAnnihilator_correct S z
  have hdiv : vectorAnnihilator S z ∣ S.charpoly := (hf.2 _).mp (by rw [S.aeval_self_charpoly];rfl)
  apply eq_of_dvd_of_natDegree_le_of_leadingCoeff hdiv
  · rw [annihilator_natDegree,hd,S.charpoly_natDegree]
    simp
  · exact hf.1.trans S.charpoly_monic.symm

theorem firstDegree_eq_of_cyclic (S : Module.End K (Fin n→K)) (z : Fin n→K)
    (hc : PolynomiallyCyclic S z) : (firstDegree S z).val=n := by
  have hf := vectorAnnihilator_correct S z
  have hle : (firstDegree S z).val ≤ n := Nat.le_of_lt_succ (firstDegree S z).isLt
  by_contra hh
  have hlt : (firstDegree S z).val<n := by omega
  have hd : (vectorAnnihilator S z).degree<Module.finrank K (Fin n→K) := by
    rw [degree_eq_natDegree hf.1.ne_zero,annihilator_natDegree]
    simpa using hlt
  let p : Polynomial.degreeLT K (Module.finrank K (Fin n→K)) :=
    ⟨vectorAnnihilator S z,mem_degreeLT.mpr hd⟩
  have he : cyclicEvalMap S z (Module.finrank K (Fin n→K)) p=
      cyclicEvalMap S z (Module.finrank K (Fin n→K)) 0 := by
    change (aeval S (vectorAnnihilator S z)) z=(aeval S 0) z
    rw [show (aeval S (vectorAnnihilator S z)) z=0 from (hf.2 _).mpr dvd_rfl,map_zero]
    rfl
  have hz := ((polynomiallyCyclic_iff_cyclicEvalMap_bijective S z).mp hc).injective he
  exact hf.1.ne_zero (congrArg Subtype.val hz)

/-- These are the existing total bounded algorithms, evaluated on every matrix. -/
def candidate (A : Matrix (Fin n) (Fin n) K) : Fin n→K :=
  read (Problem18CountedCyclicSweep20261001.cyclicVector A).1
def candidatePolynomial (A : Matrix (Fin n) (Fin n) K) : CPolynomial K :=
  (Problem18CountedCyclicSweep20261001.annihilator A (candidate A)).1
def candidateDegree (A : Matrix (Fin n) (Fin n) K) : Nat :=
  (Problem18CountedCyclicSweep20261001.firstDegree A (candidate A)).1.val

def guardedRegularCheck (A : Matrix (Fin n) (Fin n) K) : Bool :=
  (candidateDegree A==n) && regularSquarefreeCheck (candidatePolynomial A)

theorem candidatePolynomial_correct (A : Matrix (Fin n) (Fin n) K)
    (hd : candidateDegree A=n) : (candidatePolynomial A).toPoly=A.charpoly := by
  rw [candidatePolynomial,Problem18CountedCyclicSweep20261001.annihilator_value,
    annihilator_eq_charpoly_of_firstDegree _ _ (by
      simpa only [candidateDegree,Problem18CountedCyclicSweep20261001.firstDegree_value] using hd),
    Matrix.charpoly_toLin']

theorem candidateDegree_complete (A : Matrix (Fin n) (Fin n) K) (hs : Squarefree A.charpoly) :
    candidateDegree A=n := by
  unfold candidateDegree
  rw [Problem18CountedCyclicSweep20261001.firstDegree_value]
  exact firstDegree_eq_of_cyclic A.toLin' (candidate A)
    (Problem18CountedCyclicSweep20261001.cyclicVector_correct A hs)

/-- All-matrix correctness, with explicit cyclicity testing. No regularity or
squarefreeness is assumed of the input to the replacement recognizer. -/
theorem guardedRegularCheck_correct (A : Matrix (Fin n) (Fin n) K) :
    guardedRegularCheck A=true ↔ A.det≠0 ∧ Squarefree A.charpoly := by
  rw [guardedRegularCheck,Bool.and_eq_true,beq_iff_eq,regularSquarefreeCheck_correct]
  constructor
  · rintro ⟨hd,hs,hc⟩
    rw [candidatePolynomial_correct A hd] at hs hc
    refine ⟨?_,hs⟩
    rw [Matrix.det_eq_sign_charpoly_coeff]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hc
  · rintro ⟨hd,hs⟩
    have hn := candidateDegree_complete A hs
    refine ⟨hn,?_,?_⟩
    · simpa only [candidatePolynomial_correct A hn] using hs
    · rw [candidatePolynomial_correct A hn]
      intro hz
      apply hd
      rw [Matrix.det_eq_sign_charpoly_coeff,hz,mul_zero]

/-- Exact extensional refinement of the frozen boundary Boolean predicate. -/
theorem guardedRegularCheck_eq (A : Matrix (Fin n) (Fin n) K) :
    guardedRegularCheck A=Problem18BoundaryBooleanChecks20260930.regularCheck A := by
  apply Bool.eq_iff_iff.mpr
  rw [guardedRegularCheck_correct,Problem18BoundaryBooleanChecks20260930.regularCheck_correct]

/-- On every accepted matrix, the computed annihilator is its characteristic
polynomial, supporting the existing query's characteristic-polynomial equality. -/
theorem accepted_characteristic (A : Matrix (Fin n) (Fin n) K)
    (h : guardedRegularCheck A=true) :
    candidatePolynomial A=Problem18BoundaryBooleanChecks20260930.matrixCharacteristic A := by
  apply CPolynomial.ringEquiv.injective
  have hh : candidateDegree A=n ∧ regularSquarefreeCheck (candidatePolynomial A)=true := by
    simpa only [guardedRegularCheck,Bool.and_eq_true,beq_iff_eq] using h
  exact (candidatePolynomial_correct A hh.1).trans
    (Problem18BoundaryBooleanChecks20260930.matrixCharacteristic_correct A).symm

end Mathproof.Problem18CyclicBoundaryRecognizer20261002
end

-- Module 1012/1686: Mathproof.Meta.Problem18IMPBoundaryFinalSquarefree20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
namespace Mathproof.Problem18IMPBoundaryFinalSquarefree20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning Polynomial
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPCopy20261001
open Problem18ClaudeFieldMacrosInstancePow20261001
open Problem18IMPBoundarySizeExpressions20261002
open Problem18IMPBoundaryPhaseMetadata20261002 Problem18IMPBoundaryPhaseState20261002
open Problem18IMPBoundaryCyclicLayout20261002 Problem18IMPBoundarySweepState20261002
open Problem18IMPBoundarySweepStep20261002
open Problem18IMPPolynomialProductCall20261002
open Problem18IMPPolynomialMultiplyAscending20261002
open Problem18ClaudeIMPToeplitzBank20261002
open Problem18IMPPolynomialDerivative20261002

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (F : FieldPresentation K)

noncomputable def configured (n : Nat) (σ : Env) : Env :=
  (((((σ.setVar WS (F.e+1)).setVar sizeReg (capacity n)).setVar q.n (capacity n)).setVar
    tw.pS (5+capacity n)).setVar output (5+capacity n+capacity n)).setVar q.N (capacity n)

noncomputable def configureProgram (n : Nat) : Com :=
  .seq (.assign WS (.lit (F.e+1)))
    (.seq (.assign sizeReg (.lit (capacity n)))
      (.seq (.assign q.n (.lit (capacity n)))
        (.seq (.assign tw.pS (.lit (5+capacity n)))
          (.seq (.assign output (.lit (5+capacity n+capacity n)))
            (.assign q.N (.lit (capacity n)))))))

noncomputable def copyProgram (n : Nat) : Com :=
  copyLoop (fieldMacros F) q (.lit (5+capacity n))
    (.lit (Problem18IMPBoundaryCyclicLayout20261002.factor n))

noncomputable def tailProgram (n : Nat) : Com :=
  .seq (configureProgram F n)
    (.seq (copyProgram F n) Problem18IMPPolynomialSquarefree20261002.program)

noncomputable def program (n : Nat) : Com :=
  .seq (Problem18IMPBoundaryFinalAnnihilator20261002.program F n) (tailProgram F n)

noncomputable def cost (n : Nat) :=
    Problem18IMPBoundaryFinalAnnihilator20261002.cost F n + 12 +
    Problem18ClaudeIMPCopy20261001.copyCost (fieldMacros F)
      (.lit (5+capacity n))
      (.lit (Problem18IMPBoundaryCyclicLayout20261002.factor n)) (capacity n) +
    200000*Problem18IMPConcreteEliminationBounds20261001.macroBudget F*(capacity n+1)^3

theorem configure_run {B n : Nat} {σ : Env}
    (hS : Slots F canonical workspaceName (slots n) B σ)
    (hw : σ.vars workspaceName=F.e+1) :
    Run B (configureProgram F n) σ (configured F n σ) 12 ∧
    Slots F canonical WS (slots n) B (configured F n σ) ∧
    (configured F n σ).vars sizeReg=capacity n ∧
    (configured F n σ).vars q.n=capacity n ∧
    (configured F n σ).vars tw.pS=5+capacity n ∧
    (configured F n σ).vars output=5+capacity n+capacity n ∧
    (configured F n σ).vars q.N=capacity n ∧
    (configured F n σ).inp=σ.inp ∧ (configured F n σ).out=σ.out := by
  have hB:=hS.slots_word
  have heB : F.e+1<B := by
    have hf:=hS.fit
    have hm:=hS.base.memory_word
    rw [hw] at hf
    omega
  have hNB : capacity n<B := by
    obtain ⟨_,_,h4,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=allocation n
    omega
  have h5B : 5+capacity n<B := by
    obtain ⟨_,h6,h4,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=allocation n
    omega
  have h10B : 5+capacity n+capacity n<B := by
    obtain ⟨_,h6,h4,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=allocation n
    omega
  let σ₁:=σ.setVar WS (F.e+1)
  let σ₂:=σ₁.setVar sizeReg (capacity n)
  let σ₃:=σ₂.setVar q.n (capacity n)
  let σ₄:=σ₃.setVar tw.pS (5+capacity n)
  let σ₅:=σ₄.setVar output (5+capacity n+capacity n)
  let σ₆:=σ₅.setVar q.N (capacity n)
  have h1 : Run B (.assign WS (.lit (F.e+1))) σ σ₁ 2 := Run.assign (evalB_lit heB)
  have h2 : Run B (.assign sizeReg (.lit (capacity n))) σ₁ σ₂ 2 := Run.assign (evalB_lit hNB)
  have h3 : Run B (.assign q.n (.lit (capacity n))) σ₂ σ₃ 2 := Run.assign (evalB_lit hNB)
  have h4 : Run B (.assign tw.pS (.lit (5+capacity n))) σ₃ σ₄ 2 := Run.assign (evalB_lit h5B)
  have h5 : Run B (.assign output (.lit (5+capacity n+capacity n))) σ₄ σ₅ 2 := Run.assign (evalB_lit h10B)
  have h6 : Run B (.assign q.N (.lit (capacity n))) σ₅ σ₆ 2 := Run.assign (evalB_lit hNB)
  have hs₁ : Slots F canonical workspaceName (slots n) B σ₁ :=
    Slots.setVar F canonical hS (by decide) (by decide) _
  have ha : σ₁.vars WS=σ₁.vars workspaceName := by simp [σ₁,hw]
  have hs₁' : Slots F canonical WS (slots n) B σ₁ := slots_alias F hs₁ (by decide) ha
  have hs₂ : Slots F canonical WS (slots n) B σ₂ := Slots.setVar F canonical hs₁' (by decide) (by decide) _
  have hs₃ : Slots F canonical WS (slots n) B σ₃ := Slots.setVar F canonical hs₂ (by decide) (by decide) _
  have hs₄ : Slots F canonical WS (slots n) B σ₄ := Slots.setVar F canonical hs₃ (by decide) (by decide) _
  have hs₅ : Slots F canonical WS (slots n) B σ₅ := Slots.setVar F canonical hs₄ (by decide) (by decide) _
  have hs₆ : Slots F canonical WS (slots n) B σ₆ := Slots.setVar F canonical hs₅ (by decide) (by decide) _
  have he : σ₆=configured F n σ := rfl
  rw [←he]
  refine ⟨h1.seq (h2.seq (h3.seq (h4.seq (h5.seq h6)))),hs₆,?_,?_,?_,?_,?_,rfl,rfl⟩ <;>
    simp [configured,σ₁,σ₂,σ₃,σ₄,σ₅,σ₆,q,tw,WS,sizeReg,output]

theorem program_run {B n : Nat} {S : Matrix (Fin n) (Fin n) K} {σ : Env}
    (h : State F B S n σ) (hb : WordBounds B n F.e) :
    let P := Problem18VectorAnnihilator20261001.vectorAnnihilator S.toLin'
      (Problem18DeterministicCyclicSweep20261001.sweep S.toLin' n).1
    ∃τ, Run B (program F n) σ τ (cost F n) ∧
      Slots F canonical WS (slots n) B τ ∧
      (τ.vars q.w=1 ↔ Squarefree P) ∧
      (τ.vars q.w=0 ∨ τ.vars q.w=1) ∧
      τ.vars Problem18IMPBoundaryDependence20261001.answerReg=
        (Problem18VectorAnnihilator20261001.firstDegree S.toLin'
          (Problem18DeterministicCyclicSweep20261001.sweep S.toLin' n).1).val ∧
      (∀i<capacity n,val F canonical WS τ
        (Problem18IMPBoundaryCyclicLayout20261002.factor n+i)=P.coeff (capacity n-1-i)) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  dsimp only
  let P := Problem18VectorAnnihilator20261001.vectorAnnihilator S.toLin'
      (Problem18DeterministicCyclicSweep20261001.sweep S.toLin' n).1
  obtain ⟨ρ,hann,hρ,hcoef,hdegree,hcand,hρw,hri,hro⟩:=
    Problem18IMPBoundaryFinalAnnihilator20261002.program_run F h hb
  obtain ⟨hcfg,hξ,hN,hn,hp,hd,hqN,hci,hco⟩:=configure_run F hρ
    hρw
  let ξ:=configured F n ρ
  have hfit : 5+capacity n+capacity n+capacity n+capacity n ≤ slots n := by
    obtain ⟨_,_,h4,_,_,hfirst,hfactor,hdivisor,_,_,_,_,_,_,_,_,_⟩:=allocation n
    omega
  have hsrc : Problem18IMPBoundaryCyclicLayout20261002.factor n+capacity n ≤ slots n := by
    obtain ⟨_,_,_,_,_,hfirst,hfactor,hdivisor,_,_,_,_,_,_,_,_,_⟩:=allocation n
    omega
  obtain ⟨ζ,hcopy,hζ,hcopied,hframe,hvars,_,_,hii,hio⟩:=copy_run
    (fieldMacros F) q Problem18IMPPolynomialMultiplyAscending20261002.names_valid [] (by simp)
    (.lit (5+capacity n)) (.lit (Problem18IMPBoundaryCyclicLayout20261002.factor n))
    (by simp [Problem18ClaudeIMPAxpy20261001.VarsIn])
    (by simp [Problem18ClaudeIMPAxpy20261001.VarsIn]) hξ
    (dv:=5+capacity n) (sv:=Problem18IMPBoundaryCyclicLayout20261002.factor n) (Nv:=capacity n)
    (evalB_lit (by have :=hξ.slots_word;omega))
    (evalB_lit (by have :=hξ.slots_word;omega)) hqN (by omega) hsrc (Or.inl (by
      obtain ⟨_,_,h4,_,_,hfirst,_,_,_,_,_,_,_,_,_,_,_⟩:=allocation n
      omega))
  have hPdeg : P.degree<capacity n := by
    dsimp [P]
    rw [degree_eq_natDegree
      (Problem18VectorAnnihilator20261001.vectorAnnihilator_correct S.toLin'
        (Problem18DeterministicCyclicSweep20261001.sweep S.toLin' n).1).1.ne_zero,
      Problem18CyclicBoundaryRecognizer20261002.annihilator_natDegree]
    have hh:=(Problem18VectorAnnihilator20261001.firstDegree S.toLin'
      (Problem18DeterministicCyclicSweep20261001.sweep S.toLin' n).1).isLt
    have hnc : n<capacity n := (allocation n).1
    exact_mod_cast (show (Problem18VectorAnnihilator20261001.firstDegree S.toLin'
      (Problem18DeterministicCyclicSweep20261001.sweep S.toLin' n).1).val<capacity n by omega)
  have hcoefζ : ∀i<capacity n,val F canonical WS ζ (5+capacity n+i)=P.coeff (capacity n-1-i) := by
    intro i hi
    change val F canonical q.WS ζ (5+capacity n+i)=_
    rw [hcopied i hi]
    change val F canonical WS ξ (Problem18IMPBoundaryCyclicLayout20261002.factor n+i)=_
    have halias : ξ.vars WS=ξ.vars workspaceName := by
      simp [ξ,configured,q,tw,WS,sizeReg,output,workspaceName]
      exact hρw.symm
    rw [val_alias F halias]
    simp only [ξ,configured,
      val_setVar F canonical (show q.N≠workspaceName by decide),
      val_setVar F canonical (show output≠workspaceName by decide),
      val_setVar F canonical (show tw.pS≠workspaceName by decide),
      val_setVar F canonical (show q.n≠workspaceName by decide),
      val_setVar F canonical (show sizeReg≠workspaceName by decide),
      val_setVar F canonical (show WS≠workspaceName by decide)]
    simpa only [P] using hcoef i hi
  have hNζ : ζ.vars sizeReg=capacity n := (hvars _ (by decide) (by decide)).trans hN
  have hnζ : ζ.vars q.n=capacity n := (hvars _ (by decide) (by decide)).trans hn
  have hpζ : ζ.vars tw.pS=5+capacity n := (hvars _ (by decide) (by decide)).trans hp
  have hdζ : ζ.vars output=5+capacity n+capacity n := (hvars _ (by decide) (by decide)).trans hd
  have hdegreeξ : ξ.vars Problem18IMPBoundaryDependence20261001.answerReg=
      (Problem18VectorAnnihilator20261001.firstDegree S.toLin'
        (Problem18DeterministicCyclicSweep20261001.sweep S.toLin' n).1).val :=
    ((run_frame hcfg).1 _ (by simp [configureProgram,scalarWrites] <;> decide)).trans hdegree
  have hdegreeζ : ζ.vars Problem18IMPBoundaryDependence20261001.answerReg=
      (Problem18VectorAnnihilator20261001.firstDegree S.toLin'
        (Problem18DeterministicCyclicSweep20261001.sweep S.toLin' n).1).val :=
    (hvars _ (by decide) (by decide)).trans hdegreeξ
  obtain ⟨τ,hsq,hτ,hflag,hbit,hmem,hti,hto⟩:=
    Problem18IMPPolynomialSquarefreeBounds20261002.squarefree_run_polynomial F hζ hNζ hnζ hpζ hdζ
      (capacity_pos n) hfit P hPdeg hcoefζ
  have hrun0:=hann.seq (hcfg.seq (hcopy.seq hsq))
  have hrun : Run B (program F n) σ τ (cost F n) := by
    change Run B ((Problem18IMPBoundaryFinalAnnihilator20261002.program F n).seq
      ((configureProgram F n).seq ((copyProgram F n).seq
        Problem18IMPPolynomialSquarefree20261002.program))) σ τ (cost F n)
    apply hrun0.mono
    unfold Problem18IMPBoundaryFinalSquarefree20261002.cost
    omega
  have hdegreeτ : τ.vars Problem18IMPBoundaryDependence20261001.answerReg=
      (Problem18VectorAnnihilator20261001.firstDegree S.toLin'
        (Problem18DeterministicCyclicSweep20261001.sweep S.toLin' n).1).val :=
    ((run_frame hsq).1 _ (by decide)).trans hdegreeζ
  have hfactorτ : ∀i<capacity n,val F canonical WS τ
      (Problem18IMPBoundaryCyclicLayout20261002.factor n+i)=P.coeff (capacity n-1-i) := by
    intro i hi
    rw [hmem _ (by omega) (by
      obtain ⟨_,_,h4,_,_,hfirst,_,_,_,_,_,_,_,_,_,_,_⟩:=allocation n
      omega)]
    change val F canonical q.WS ζ (Problem18IMPBoundaryCyclicLayout20261002.factor n+i)=_
    rw [hframe _ (by omega) (Or.inr (by
        obtain ⟨_,_,h4,_,_,hfirst,_,_,_,_,_,_,_,_,_,_,_⟩:=allocation n
        omega))]
    change val F canonical WS ξ (Problem18IMPBoundaryCyclicLayout20261002.factor n+i)=_
    have halias : ξ.vars WS=ξ.vars workspaceName := by
      simp [ξ,configured,q,tw,WS,sizeReg,output,workspaceName]
      exact hρw.symm
    rw [val_alias F halias]
    simp only [ξ,configured,
      val_setVar F canonical (show q.N≠workspaceName by decide),
      val_setVar F canonical (show output≠workspaceName by decide),
      val_setVar F canonical (show tw.pS≠workspaceName by decide),
      val_setVar F canonical (show q.n≠workspaceName by decide),
      val_setVar F canonical (show sizeReg≠workspaceName by decide),
      val_setVar F canonical (show WS≠workspaceName by decide)]
    simpa only [P] using hcoef i hi
  refine ⟨τ,hrun,hτ,hflag,hbit,hdegreeτ,hfactorτ,?_,?_⟩
  · exact hti.trans (hii.trans (hci.trans hri))
  · exact hto.trans (hio.trans (hco.trans hro))

end Mathproof.Problem18IMPBoundaryFinalSquarefree20261002
end

