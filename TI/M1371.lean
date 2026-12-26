/-
Copyright (c) 2026 David Ganz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported to the module system in 2026. For third-party work see NOTICE.
-/
module
public import TI.M1230
public import TI.M1241

@[expose] public section
set_option linter.all false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 160000

-- Module 1411/1686: Mathproof.Meta.Problem18P34Assembly20261003BoundMono
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18P34Assembly20261003BoundMono
open Lax13Proofs.Imp Lax13Proofs.Reasoning

theorem expression {B B' : Nat} (hB : B ≤ B') {σ : Env} (e : Expr) {v : Nat}
    (h : e.evalB B σ=some v) : e.evalB B' σ=some v := by
  induction e generalizing v with
  | lit n =>
    obtain ⟨rfl,hn⟩:=evalB_lit_iff.mp h
    exact evalB_lit (hn.trans_le hB)
  | var x =>
    obtain ⟨rfl,hx⟩:=evalB_var_iff.mp h
    exact evalB_var (hx.trans_le hB)
  | get a i ih =>
    obtain ⟨k,hk,hval,hv⟩:=evalB_get_iff.mp h
    exact evalB_get_iff.mpr ⟨k,ih hk,hval,hv.trans_le hB⟩
  | bin op e f ie iff =>
    obtain ⟨m,n,hm,hn,hv,hlt⟩:=evalB_bin_iff.mp h
    exact evalB_bin_iff.mpr ⟨m,n,ie hm,iff hn,hv,hlt.trans_le hB⟩

theorem condition {B B' : Nat} (hB : B ≤ B') {σ : Env} (c : Cond) {v : Bool}
    (h : c.evalB B σ=some v) : c.evalB B' σ=some v := by
  cases c with
  | eq e f =>
    obtain ⟨m,n,hm,hn,hv⟩:=evalB_condEq_iff.mp h
    exact evalB_condEq_iff.mpr ⟨m,n,expression hB e hm,expression hB f hn,hv⟩
  | lt e f =>
    obtain ⟨m,n,hm,hn,hv⟩:=evalB_condLt_iff.mp h
    exact evalB_condLt_iff.mpr ⟨m,n,expression hB e hm,expression hB f hn,hv⟩

theorem bigStep {B B' : Nat} (hB : B ≤ B') {σ τ : Env} {c : Com} {t : Nat}
    (h : BigStepB B c σ τ t) : BigStepB B' c σ τ t := by
  induction h with
  | skip => exact .skip
  | assign h => exact .assign (expression hB _ h)
  | store hi he hk => exact .store (expression hB _ hi) (expression hB _ he) hk
  | seq h1 h2 ih1 ih2 => exact .seq ih1 ih2
  | ite_true hb hc ih => exact .ite_true (condition hB _ hb) ih
  | ite_false hb hc ih => exact .ite_false (condition hB _ hb) ih
  | while_true hb hc hw ic iw => exact .while_true (condition hB _ hb) ic iw
  | while_false hb => exact .while_false (condition hB _ hb)
  | read h => exact .read h
  | write h => exact .write (expression hB _ h)

/-- Increasing word capacity preserves the identical concrete trace and cost. -/
theorem run {B B' : Nat} (hB : B ≤ B') {σ τ : Env} {c : Com} {t : Nat}
    (h : Run B c σ τ t) : Run B' c σ τ t := by
  obtain ⟨k,hk,hr⟩:=h
  exact ⟨k,hk,bigStep hB hr⟩

end Mathproof.Problem18P34Assembly20261003BoundMono
end

-- Module 1413/1686: Mathproof.Meta.Problem18P34AssemblyMatrixGatherSetup20261003
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Mathproof.Problem18P34AssemblyMatrixGatherSetup20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18IMPFieldLayout20261001
open Problem18IMPTensorGather20261002 Problem18TensorGatherRefinement20261002
open Problem18EncodedTensorSort20261001 Problem18TensorSorting20261001
open Problem18P34AssemblyMatrixSetup20261003

/-- A fixed scalar-expression list; the values are proof-level results of
actual bounded evaluations, and are never embedded into the program. -/
def commands : List (String×Expr) → Com
  | []=>.skip
  | (x,e)::xs=>.seq (.assign x e) (commands xs)
def install : List (String×Nat) → Env → Env
  | [],σ=>σ
  | (x,v)::xs,σ=>install xs (σ.setVar x v)

theorem evals_setVar {B : Nat} {xs : List (String×Expr)} {vs : List Nat}
    (σ : Env) (x : String) (v : Nat)
    (hl : List.Forall₂ (fun p w=>p.2.evalB B σ=some w) xs vs)
    (hn : ∀p∈xs,Problem18ClaudeIMPSlots20261001.NoVar x p.2) :
    List.Forall₂ (fun p w=>p.2.evalB B (σ.setVar x v)=some w) xs vs := by
  induction hl with
  | nil=>exact List.Forall₂.nil
  | @cons p w xs vs h ht ih=>
    apply List.Forall₂.cons
    · rw [Problem18ClaudeIMPSlots20261001.evalB_setVar_noVar p.2 (hn p (by simp)) σ]
      exact h
    · exact ih (fun p hp=>hn p (by simp [hp]))

theorem commands_run {B : Nat} (xs : List (String×Expr)) (vs : List Nat) (σ : Env)
    (hlen : xs.length=vs.length)
    (hl : List.Forall₂ (fun p v=>p.2.evalB B σ=some v) xs vs)
    (hd : ∀p∈xs,∀r∈xs,Problem18ClaudeIMPSlots20261001.NoVar p.1 r.2) :
    Run B (commands xs) σ (install (List.zip (xs.map Prod.fst) vs) σ)
      ((xs.map (fun p=>p.2.size+1)).sum+1) := by
  induction xs generalizing σ vs with
  | nil=>
    cases vs with
    | nil=>simpa [commands,install] using (Run.skip (B:=B) (σ:=σ))
    | cons v vs=>simp at hlen
  | cons p xs ih=>
    cases vs with
    | nil=>simp at hlen
    | cons v vs=>
      have hpair:=List.forall₂_cons.mp hl
      have hreval:List.Forall₂ (fun r w=>r.2.evalB B (σ.setVar p.1 v)=some w) xs vs:=
        evals_setVar σ p.1 v hpair.2 (fun r hr=>hd p (by simp) r (by simp [hr]))
      have ht:=ih vs (σ.setVar p.1 v) (by simpa using hlen) hreval
        (fun p hp r hr=>hd p (by simp [hp]) r (by simp [hr]))
      simpa [commands,install,List.zip_cons_cons,List.map_cons,List.sum_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
        (Run.assign (x:=p.1) hpair.1).seq ht

theorem installed_arrays (xs : List (String×Nat)) (σ : Env) :
    (install xs σ).arrs=σ.arrs ∧ (install xs σ).inp=σ.inp ∧ (install xs σ).out=σ.out := by
  induction xs generalizing σ with
  | nil=>exact ⟨rfl,rfl,rfl⟩
  | cons p xs ih=>exact ih _

theorem installed_scalar (xs : List (String×Nat)) (σ : Env) (x : String)
    (hx : ∀p∈xs,x≠p.1) : (install xs σ).vars x=σ.vars x := by
  induction xs generalizing σ with
  | nil=>rfl
  | cons p xs ih=>
    rw [install,ih _ (fun p hp=>hx p (by simp [hp]))]
    simp [vars_setVar,hx p (by simp)]

variable {K : Type} [Field K] [Fintype K] (F : Problem18AllFormatRoot20260930.FieldPresentation K)
theorem installed_slots {WS : String} {S B : Nat} (xs : List (String×Nat)) (σ : Env)
    (hs : Problem18ClaudeIMPSlots20261001.Slots F canonical WS S B σ)
    (hf : ∀p∈xs,canonical.e≠p.1 ∧ canonical.p≠p.1 ∧ canonical.modBase≠p.1 ∧
      canonical.exp≠p.1 ∧ WS≠p.1) : Problem18ClaudeIMPSlots20261001.Slots F canonical WS S B (install xs σ) := by
  induction xs generalizing σ with
  | nil=>exact hs
  | cons p xs ih=>
    have h:=hf p (by simp)
    exact ih _ (slots_set F hs p.1 p.2 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
      (fun p hp=>hf p (by simp [hp]))

theorem installed_valid {B : Nat} (xs : List (String×Nat)) (σ : Env)
    (hv : Problem18IMPFieldPrimitives20261001.ValidMemory F B σ)
    (hf : ∀p∈xs,canonical.e≠p.1 ∧ canonical.p≠p.1 ∧ canonical.modBase≠p.1) :
    Problem18IMPFieldPrimitives20261001.ValidMemory F B (install xs σ) := by
  induction xs generalizing σ with
  | nil=>exact hv
  | cons p xs ih=>
    have h:=hf p (by simp)
    exact ih _ (Problem18IMPMatrixDot20261001.validMemory_setVar F hv p.1 p.2 h.1 h.2.1 h.2.2)
      (fun p hp=>hf p (by simp [hp]))

end Mathproof.Problem18P34AssemblyMatrixGatherSetup20261003
end

-- Module 1415/1686: Mathproof.Meta.Problem18P34AssemblyMatrixGatherHeader20261003
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
namespace Mathproof.Problem18P34AssemblyMatrixGatherHeader20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18P34AssemblyMatrixGatherSetup20261003 Problem18P34Assembly20261003Dispatch
open Problem18IMPTensorGather20261002 Problem18TensorGatherRefinement20261002
open Problem18TensorSorting20261001 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001

def savedDest : String :="P34.gather.destination"
def sizeExpr : Expr := .bin .mul (.bin .mul (.bin .mul (.var "a") (.var "b")) (.var "c")) (.var canonical.e)
def abe : Expr := .bin .mul (.bin .mul (.var "a") (.var "b")) (.var canonical.e)
def be : Expr :=.bin .mul (.var "b") (.var canonical.e)
def stridesExpr (o : Order) : Expr×Expr×Expr := match o with
  | .abc=>(abe,be,.var canonical.e)
  | .acb=>(.var canonical.e,be,abe)
  | .bac=>(abe,.var canonical.e,be)
  | .bca=>(be,.var canonical.e,abe)
  | .cab=>(.var canonical.e,abe,be)
  | .cba=>(be,abe,.var canonical.e)
def bindings (o : Order) (target : Bool) : List (String×Expr) :=
  [(base,if target then sizeExpr else .lit 0),(degree,.var canonical.e),
    (rows,.var (firstName o)),(cols,.var (secondName o)),
    (strideK,(stridesExpr o).1),(strideI,(stridesExpr o).2.1),(strideJ,(stridesExpr o).2.2),
    (total,sizeExpr),(Problem18IMPTensorGatherStore20261002.dest,.var savedDest)]
def values (o : Order) (target : Bool) (a b c e dst : Nat) : List Nat :=
  [if target then a*b*c*e else 0,e,(shape o a b c).1,(shape o a b c).2.1,
    (strides o a b e).1,(strides o a b e).2.1,(strides o a b e).2.2,a*b*c*e,dst]
def state (o : Order) (target : Bool) (a b c e dst : Nat) (σ : Env) : Env :=
  install (List.zip ((bindings o target).map Prod.fst) (values o target a b c e dst)) σ

theorem run {B a b c e dst : Nat} (o : Order) (target : Bool) (σ : Env)
    (ha : σ.vars "a"=a) (hb : σ.vars "b"=b) (hc : σ.vars "c"=c)
    (he : σ.vars canonical.e=e) (hd : σ.vars savedDest=dst)
    (ha0 : 0 < a) (hb0 : 0 < b) (hc0 : 0 < c) (he0 : 0 < e)
    (hn : 2*(a*b*c*e) < B) (hdB : dst < B) :
    Run B (commands (bindings o target)) σ (state o target a b c e dst σ) 100 ∧
      (parameters (if target then a*b*c*e else 0) o a b c e).loaded (state o target a b c e dst σ) ∧
      (state o target a b c e dst σ).vars total=a*b*c*e ∧
      (state o target a b c e dst σ).vars Problem18IMPTensorGatherStore20261002.dest=dst := by
  have hp:=parameters_bounded (B:=B) (base:=0) Order.abc ha0 hb0 hc0 he0 (by omega)
  simp only [parameters,Parameters.bounded,strides,shape] at hp
  have haB:a < B:=hp.2.2.1
  have hbB:b < B:=hp.2.2.2.1
  have heB:e < B:=hp.2.1
  have habe:a*b*e < B:=hp.2.2.2.2.1
  have hbe:b*e < B:=hp.2.2.2.2.2.1
  have hab:a*b < B:=(Nat.le_mul_of_pos_right _ he0).trans_lt habe
  have habc:a*b*c < B:=(Nat.le_mul_of_pos_right _ he0).trans_lt (by omega : a*b*c*e < B)
  have hcB:c < B:=by
    have hh:=Nat.le_mul_of_pos_left c (Nat.mul_pos (Nat.mul_pos ha0 hb0) he0)
    nlinarith
  have ea:(Expr.var "a").evalB B σ=some a:=by simpa [ha] using evalB_var (σ:=σ) (x:="a") (by rw [ha];exact haB)
  have eb:(Expr.var "b").evalB B σ=some b:=by simpa [hb] using evalB_var (σ:=σ) (x:="b") (by rw [hb];exact hbB)
  have ec:(Expr.var "c").evalB B σ=some c:=by simpa [hc] using evalB_var (σ:=σ) (x:="c") (by rw [hc];exact hcB)
  have ee:(Expr.var canonical.e).evalB B σ=some e:=by simpa [he] using evalB_var (σ:=σ) (x:=canonical.e) (by rw [he];exact heB)
  have ed:(Expr.var savedDest).evalB B σ=some dst:=by simpa [hd] using evalB_var (σ:=σ) (x:=savedDest) (by rw [hd];exact hdB)
  have eab:=evalB_bin (op:=Bop.mul) ea eb hab
  have eabe:(abe).evalB B σ=some (a*b*e):=evalB_bin (op:=Bop.mul) eab ee habe
  have ebe:(be).evalB B σ=some (b*e):=evalB_bin (op:=Bop.mul) eb ee hbe
  have en:(sizeExpr).evalB B σ=some (a*b*c*e):=evalB_bin (op:=Bop.mul) (evalB_bin (op:=Bop.mul) eab ec habc) ee (by change a*b*c*e < B;omega)
  have hz:(Expr.lit 0).evalB B σ=some 0:=evalB_lit (by omega)
  have hl:List.Forall₂ (fun p v=>p.2.evalB B σ=some v) (bindings o target) (values o target a b c e dst):=by
    cases o <;> cases target <;>
      simp [bindings,values,stridesExpr,strides,shape,firstName,secondName,ea,eb,ec,ee,ed,eabe,ebe,en,hz]
  have hr:=commands_run (bindings o target) (values o target a b c e dst) σ
    (by simp [bindings,values]) hl (by
      cases o <;> cases target <;>
        simp [bindings,NoVar,stridesExpr,sizeExpr,abe,be,firstName,secondName,canonical,savedDest,
          base,degree,rows,cols,strideK,strideI,strideJ,total,Problem18IMPTensorGatherStore20261002.dest])
  refine ⟨hr.mono ?_,?_,?_,?_⟩
  · cases o <;> cases target <;> norm_num [bindings,stridesExpr,sizeExpr,abe,be,Expr.size]
  all_goals cases o <;> cases target <;>
    simp [state,bindings,values,install,Parameters.loaded,parameters,strides,stridesExpr,shape,
      firstName,secondName,canonical,savedDest,base,degree,rows,cols,strideK,strideI,strideJ,total,
      Problem18IMPTensorGatherStore20261002.dest]

def keys : List String :=[base,degree,rows,cols,strideK,strideI,strideJ,total,
  Problem18IMPTensorGatherStore20261002.dest]

theorem state_arrays (o : Order) (target : Bool) (a b c e dst : Nat) (σ : Env) :
    (state o target a b c e dst σ).arrs=σ.arrs ∧
    (state o target a b c e dst σ).inp=σ.inp ∧
    (state o target a b c e dst σ).out=σ.out := installed_arrays _ _

theorem state_scalar (o : Order) (target : Bool) (a b c e dst : Nat) (σ : Env) (x : String)
    (hx : x∉keys) : (state o target a b c e dst σ).vars x=σ.vars x := by
  simp only [keys,List.mem_cons,List.not_mem_nil,or_false,not_or] at hx
  simp [state,bindings,values,install,hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.1,hx.2.2.2.2.1,
    hx.2.2.2.2.2.1,hx.2.2.2.2.2.2.1,hx.2.2.2.2.2.2.2.1,hx.2.2.2.2.2.2.2.2]

variable {K : Type} [Field K] [Fintype K] (F : Problem18AllFormatRoot20260930.FieldPresentation K)
theorem state_slots {B S : Nat} (o : Order) (target : Bool) (a b c e dst : Nat) (σ : Env)
    (h : Slots F canonical Problem18ConcreteSolverNames20261002.names.q.WS S B σ) :
    Slots F canonical Problem18ConcreteSolverNames20261002.names.q.WS S B (state o target a b c e dst σ) := by
  apply installed_slots F _ σ h
  intro p hp
  simp only [bindings,values,List.map_cons,List.map_nil,List.zip_cons_cons,List.zip_nil_left,
    List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only <;> decide

theorem state_valid {B : Nat} (o : Order) (target : Bool) (a b c e dst : Nat) (σ : Env)
    (h : Problem18IMPFieldPrimitives20261001.ValidMemory F B σ) :
    Problem18IMPFieldPrimitives20261001.ValidMemory F B (state o target a b c e dst σ) := by
  apply installed_valid F _ σ h
  intro p hp
  simp only [bindings,values,List.map_cons,List.map_nil,List.zip_cons_cons,List.zip_nil_left,
    List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only <;> decide

end Mathproof.Problem18P34AssemblyMatrixGatherHeader20261003
end

-- Module 1419/1686: Mathproof.Meta.Problem18P34AssemblyMatrixAugment20261003
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
namespace Mathproof.Problem18P34AssemblyMatrixAugment20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPCopy20261001
open Problem18ClaudeIMPConst20261001 Problem18ClaudeIMPAxpy20261001
open Problem18ClaudeFieldMacrosInstancePow20261001 Problem18ClaudeFieldMacros20261001
abbrev q:=Problem18ConcreteSolverNames20261002.names.q

def src : String := "P34.augment.source"
def dst : String := "P34.augment.destination"
def idx : String := "P34.augment.row"
def count : String := "P34.augment.rows"
def ci : String := "P34.augment.constantIndex"
def controls : List String := [src,dst,idx,count]
def rowSource (w : Nat) : Expr := plus (.var src) (.bin .mul (.var idx) (.lit w))
def rowDest (w : Nat) : Expr := plus (.var dst) (.bin .mul (.var idx) (.lit (w+1)))
def marker (w : Nat) : Expr := plus (rowDest w) (.lit w)
noncomputable section
def anchor_m1418 : FieldPresentation (ZMod 2) :=
  Classical.choice (Problem18FieldPresentation20260930.exists_fieldPresentation (ZMod 2))
def row (w z : Nat) : Com := .seq
  (copyLoop (fieldMacros anchor_m1418) q (rowDest w) (rowSource w))
  (constLoad canonical q ci (marker w) z)

variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)
def rowCost (w : Nat) := copyCost (fieldMacros F) (rowDest w) (rowSource w) w+
  constCost (marker w) F.e

theorem row_run {B S w z dv sv : Nat} {σ : Env}
    (hS : Slots F canonical q.WS S B σ) (hN : σ.vars q.N=w)
    (hd : (rowDest w).evalB B σ=some dv) (hs : (rowSource w).evalB B σ=some sv)
    (hdf : dv+w+1 ≤ S) (hsf : sv+w ≤ S)
    (hsep : dv+w+1 ≤ sv ∨ sv+w ≤ dv) (hz : z < F.p) :
    ∃τ,Run B (row w z) σ τ (rowCost F w) ∧ Slots F canonical q.WS S B τ ∧
      (∀k < w,val F canonical q.WS τ (dv+k)=val F canonical q.WS σ (sv+k)) ∧
      val F canonical q.WS τ (dv+w)=(z:K) ∧
      (∀s < S,(s < dv ∨ dv+w+1 ≤ s) → val F canonical q.WS τ s=val F canonical q.WS σ s) ∧
      (∀x,x∉regNames canonical → x≠q.j → x≠ci → τ.vars x=σ.vars x) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hcontrols:∀x∈controls,x∉regNames canonical ∧ x≠q.j:=by
    intro x hx
    simp only [controls,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> constructor <;> decide
  have hdv:VarsIn controls (rowDest w):=by simp [rowDest,plus,VarsIn,controls]
  have hsv:VarsIn controls (rowSource w):=by simp [rowSource,plus,VarsIn,controls]
  obtain ⟨η,hr0,hη,hvalues,hmem,hregs,hj,harr,hi,ho⟩:=
    copy_run (fieldMacros F) q Problem18ConcreteSolverNames20261002.names_valid.1 controls
      hcontrols (rowDest w) (rowSource w) hdv hsv hS hd hs hN (by omega) hsf
      (by rcases hsep with h|h;exact Or.inl (by omega);exact Or.inr h)
  have hdη:(rowDest w).evalB B η=some dv:=by
    rw [evalB_congr_varsIn (fun x hx=>hregs x (hcontrols x hx).1 (hcontrols x hx).2) _ hdv]
    exact hd
  have hSB:=hS.slots_word
  have hm:(marker w).evalB B η=some (dv+w):=
    evalB_bin (op:=Bop.add) hdη (evalB_lit (by omega)) (by change dv+w < B;omega)
  obtain ⟨τ,hr1,hτ,hmarker,hframe,hregτ,harrτ,hiτ,hoτ⟩:=
    const_run (F:=F) q ci (by decide) (by decide) controls (by simp [controls,src,dst,idx,count,ci])
      (marker w) (by simp [marker,rowDest,plus,VarsIn,controls]) hη hm (by omega) hz
  refine ⟨τ,hr0.seq hr1,hτ,?_,hmarker,?_,?_,hiτ.trans hi,hoτ.trans ho⟩
  · intro k hk
    rw [hframe _ (by omega) (by omega)]
    exact hvalues k hk
  · intro s hs hout
    rw [hframe s hs (by rcases hout with h|h <;> omega),hmem s hs (by rcases hout with h|h;exact Or.inl h;exact Or.inr (by omega))]
  · intro x hx hj hc
    exact (hregτ x hc).trans (hregs x hx hj)

end
end Mathproof.Problem18P34AssemblyMatrixAugment20261003
end

-- Module 1420/1686: Mathproof.Meta.Problem18P34Frontend20261003PadRank
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace Mathproof.Problem18P34Frontend20261003PadRank
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeFieldMacros20261001 Problem18ClaudeFieldMacrosInstancePow20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPCompress20261001
open Problem18ClaudeIMPLoad20261001 Problem18ClaudeIMPPivot20261001 Problem18ComponentParameters20261001
open Problem18ClaudeIMPChosenPrefix20261002 Problem18ClaudeIMPBankLoad20261001
open Problem18ClaudeIMPRowGather20261001 Problem18ClaudeIMPMacaulay20261001
open Problem18ConcreteSolverNames20261002 Problem18FixedComponentTest20261001
open Problem18PolynomialCompression20261001 Problem18DenseMonomialEnumeration20260930
open Problem18EffectiveEliminationBackend20261001 Problem18MacaulayAlgorithm20260930
open Problem18ArrayElimination20260929
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

open Problem18ConcreteFixedDataLoader20261002
variable (F : FieldPresentation K)

/-! The existing coefficient-loader proof, with its already-proved zero-slot
frame exposed for recursive reconstruction. The executed program is unchanged. -/
theorem run_from_compressed (n d B Sn : Nat) (rows : List (DenseInput n d K))
    (σ : Env)
    (hS : Slots F canonical names.q.WS Sn B σ)
    (hz : val F canonical names.q.WS σ 0=0)
    (hN : σ.vars names.q.N=boxSize n d)
    (hcomp : (compress rows).1=
      chosenOf (val F canonical names.q.WS σ) (boxSize n d) (σ.vars cn.cc))
    (hcount : σ.vars cn.cc ≤ boxSize n d)
    (hfit : inStart (boxSize n d) (σ.vars cn.cc) ≤ Sn)
    (hsquare : 5+boxSize n d*boxSize n d ≤ Sn)
    (hNB : boxSize n d<B) :
    ∃τ,Run B (program F n d) σ τ (cost F n d (σ.vars cn.cc)) ∧
      Slots F canonical names.q.WS Sn B τ ∧
      (∀r:Fin (boxSize n d),∀j:Fin (boxSize n d),
        val F canonical names.q.WS τ
          (5+r.val*boxSize n d+j.val)=rowData n d rows r j) ∧
      (∀i:Fin (boxSize n d*boxSize n d),
        val F canonical names.q.WS τ (5+i.val)=flatData (rowData n d rows) i) ∧
      val F canonical names.q.WS τ 0=0 ∧
      τ.inp=σ.inp ∧ τ.out=σ.out ∧ τ.vars cn.cc=σ.vars cn.cc ∧
      (∀s<Sn,inStart (boxSize n d) (boxSize n d) ≤ s →
        val F canonical names.q.WS τ s=val F canonical names.q.WS σ s) := by
  let N:=boxSize n d
  let c:=σ.vars cn.cc
  have hNdef : N = boxSize n d := rfl
  have hcdef : c = σ.vars cn.cc := rfl
  have hSnB : Sn<B:=hS.slots_word
  have h5B : 5<B:=by omega
  have hsqB : N*N<B:=by rw [hNdef]; omega
  have hcB : c<B:=by rw [hcdef]; omega
  have hfitNc : inStart N c ≤ Sn := by simpa [hNdef, hcdef] using hfit
  have hindex (r j : Fin (boxSize n d)) : r.val*boxSize n d+j.val < boxSize n d*boxSize n d := by
    have h1:=Nat.add_lt_add_left j.isLt (r.val*boxSize n d)
    have h2:=Nat.mul_le_mul_right (boxSize n d) (Nat.succ_le_of_lt r.isLt)
    rw [Nat.succ_mul] at h2
    omega
  have hq:=names_valid.q
  have hf:=fillNames_valid
  have hg:=gatherNames_valid
  have hbankS : fillNames.bank∉regNames canonical:=hf.reg _ (by simp [fillNames,LNames.list])
  have hbankW : fillNames.bank≠names.q.WS:=hf.ws _ (by simp [fillNames,LNames.list])
  have hLrS : fillNames.Lr∉regNames canonical:=hf.reg _ (by simp [fillNames,LNames.list])
  have hLrW : fillNames.Lr≠names.q.WS:=hf.ws _ (by simp [fillNames,LNames.list])
  let σ0:=(σ.setVar fillNames.bank 5).setVar fillNames.Lr (N*N)
  have hr0 : Run B (setupFill N) σ σ0 4 := by
    have h1:=Run.assign (B:=B) (σ:=σ) (x:=fillNames.bank) (evalB_lit h5B)
    have h2:=Run.assign (B:=B) (σ:=σ.setVar fillNames.bank 5)
      (x:=fillNames.Lr) (evalB_lit hsqB)
    simpa [setupFill,σ0] using h1.seq h2
  have hS0 : Slots F canonical names.q.WS Sn B σ0:=
    (hS.setVar F canonical hbankS hbankW 5).setVar F canonical hLrS hLrW (N*N)
  have hv0 (s:Nat) : val F canonical names.q.WS σ0 s=val F canonical names.q.WS σ s:=by
    dsimp [σ0];rw [val_setVar F canonical hLrW,val_setVar F canonical hbankW]
  have hb0 : σ0.vars fillNames.bank=5:=by
    simp [σ0,fillNames]
  have hL0 : σ0.vars fillNames.Lr=N*N:=by simp [σ0]
  obtain ⟨σ1,hr1,hS1,hzero,hframe1,hvars1,harr1,hi1,ho1⟩:=
    fill_run names.q fillNames
      (hf.reg _ (by simp [fillNames,LNames.list]))
      (hf.ws _ (by simp [fillNames,LNames.list]))
      (hf.reg _ (by simp [fillNames,LNames.list]))
      (hf.ws _ (by simp [fillNames,LNames.list]))
      (by decide) (by decide) (by decide) (by decide) (by decide)
      hS0 hb0 hL0 (by omega)
  have hN1 : σ1.vars names.q.N = N := by
    rw [hvars1 names.q.N (show names.q.N ≠ fillNames.k by decide)
      (show names.q.N ≠ fillNames.ci by decide)]
    have hk : names.q.N ≠ fillNames.Lr := by decide
    have hb : names.q.N ≠ fillNames.bank := by decide
    simp only [σ0, vars_setVar, if_neg hk, if_neg hb]
    exact hN.trans hNdef.symm
  have hcc1 : σ1.vars cn.cc = c := by
    rw [hvars1 cn.cc (show cn.cc ≠ fillNames.k by decide)
      (show cn.cc ≠ fillNames.ci by decide)]
    have hk : cn.cc ≠ fillNames.Lr := by decide
    have hb : cn.cc ≠ fillNames.bank := by decide
    simp only [σ0, vars_setVar, if_neg hk, if_neg hb]
    exact hcdef.symm
  have hcN0 : c ≤ N := by simpa only [c, N] using hcount
  have hchosen1 : (compress rows).1 = chosenOf (val F canonical names.q.WS σ1) N c := by
    rw [hcomp]
    apply chosenOf_congr
    intro s hs k hk
    have hs' : s < c := by simpa only [c] using hs
    have hk' : k < N := by simpa only [N] using hk
    have hsc : stStart N s + k < inStart N c := by
      calc
        stStart N s + k < stStart N s + N := Nat.add_lt_add_left hk' _
        _ ≤ stStart N c := by unfold stStart; nlinarith
        _ ≤ inStart N c := by unfold stStart inStart rowStart; nlinarith
    rw [hframe1 _ (lt_of_lt_of_le hsc hfitNc)
      (Or.inr (by unfold stStart rowStart; omega)), ← hv0]
  obtain ⟨σ2,hr2,hS2,hrows2,hframe2,hN2,hcc2,hvars2,harr2,hi2,ho2⟩ :=
    chosen_run_canonical (F:=F) names.q hq cn.cc chosenT chosenSrc chosenDst
      (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | hx
        · decide
        rcases hx with rfl | hx
        · decide
        rcases hx with rfl | rfl <;> decide)
      (by decide) hS1 hN1 hcc1 hcN0 (by simpa only [N, c] using hfit)
  have hlen : (compress rows).1.length = c := by
    rw [hchosen1, chosenOf_length]
  let σ3 := ((σ2.setVar gatherNames.R c).setVar gatherNames.inB (inStart N 0)).setVar gatherNames.oB 5
  have hr3 : Run B (setupGather N) σ2 σ3 6 := by
    have hR := Run.assign (B:=B) (σ:=σ2) (x:=gatherNames.R)
      (show (Expr.var cn.cc).evalB B σ2 = some c from by
        have he := evalB_var (show σ2.vars cn.cc < B by rw [hcc2]; exact hcB)
        simpa only [hcc2] using he)
    have hinB : inStart N 0 < B := by
      apply lt_of_le_of_lt (b := Sn) _ hSnB
      exact (by
        calc
          inStart N 0 ≤ inStart N c := by unfold inStart; omega
          _ ≤ Sn := hfitNc)
    have hi := Run.assign (B:=B) (σ:=σ2.setVar gatherNames.R c)
      (x:=gatherNames.inB) (evalB_lit hinB)
    have ho := Run.assign (B:=B)
      (σ:=(σ2.setVar gatherNames.R c).setVar gatherNames.inB (inStart N 0))
      (x:=gatherNames.oB) (evalB_lit h5B)
    simpa [setupGather, σ3] using hR.seq (hi.seq ho)
  have hS3 : Slots F canonical names.q.WS Sn B σ3 := by
    refine ((hS2.setVar F canonical (hg.avoid _ (by simp [gatherNames,MNames.list]))
      (by decide) c).setVar F canonical
      (hg.avoid _ (by simp [gatherNames,MNames.list])) (by decide) (inStart N 0)).setVar F canonical
      (hg.avoid _ (by simp [gatherNames,MNames.list])) (by decide) 5
  have hNpos : 0 < N := by
    rw [hNdef]
    exact (by simp [boxSize, boundedExponents_length])
  have hz3 : val F canonical names.q.WS σ3 0 = 0 := by
    dsimp [σ3]
    rw [val_setVar F canonical (by decide), val_setVar F canonical (by decide),
      val_setVar F canonical (by decide)]
    rw [hframe2 0 (by omega) (Or.inl (by unfold inStart rowStart; omega))]
    rw [hframe1 0 (by omega) (Or.inl (by omega)), hv0]
    exact hz
  have hLd : (boundedExponents n d).length = N := by rfl
  obtain ⟨τ,hr4,hSτ,hout,hframe4,hvars4,harr4,hi4,ho4⟩ :=
    target_run (fieldMacros F) names.q gatherNames hg n d d (compress rows).1
      (B:=B) (Sn:=Sn) (iv:=inStart N 0) (ov:=5) (σ:=σ3) hS3 hz3
      (by simp [σ3, gatherNames, hlen]) (by simp [σ3, gatherNames])
      (by simp [σ3, gatherNames]) (by omega)
      (by
        rw [hlen]
        change 5 + c * N ≤ inStart N 0
        unfold inStart rowStart
        nlinarith)
      (by
        rw [hlen]
        change inStart N 0 + c * N ≤ Sn
        simpa [inStart] using hfitNc)
      (by rw [hlen]; exact hcB) (by exact hNB)
      (by exact hNB)
      (by
        intro u hu k hk
        dsimp [σ3]
        rw [val_setVar F canonical (by decide), val_setVar F canonical (by decide),
          val_setVar F canonical (by decide)]
        have huC : u < c := by simpa only [hlen] using hu
        have hh := hrows2 u huC ⟨k, hk⟩
        have hget := getElem_congr_coll (c := (compress rows).1)
          (d := chosenOf (val F canonical names.q.WS σ1) N c)
          (i := u) (w := hu) hchosen1
        rw [← hget] at hh
        simpa [inStart, Nat.add_assoc] using hh)
  have hdata : ∀ r : Fin (boxSize n d), ∀ j : Fin (boxSize n d),
      val F canonical names.q.WS τ (5 + r.val * boxSize n d + j.val) =
        rowData n d rows r j := by
    intro r j
    by_cases hr : r.val < c
    · rw [hout r.val (by simpa only [hlen] using hr) j, targetRow_self]
      rw [rowData_of_lt n d rows r (by simpa only [hlen] using hr)]
    · have hidx := hindex r j
      have haddr : 5 + r.val * boxSize n d + j.val < Sn := by omega
      have houtside : 5 + (compress rows).1.length * (boundedExponents n d).length ≤
          5 + r.val * boxSize n d + j.val := by
        rw [hlen]
        calc
          5 + c * (boundedExponents n d).length ≤
              5 + r.val * (boundedExponents n d).length + j.val := by
            have hm := Nat.mul_le_mul_right (boundedExponents n d).length
              (Nat.le_of_not_gt hr)
            omega
          _ = 5 + r.val * boxSize n d + j.val := rfl
      rw [hframe4 _ haddr (Or.inr houtside)]
      dsimp [σ3]
      rw [val_setVar F canonical (by decide), val_setVar F canonical (by decide),
        val_setVar F canonical (by decide)]
      rw [hframe2 _ haddr (Or.inl (by
        unfold inStart rowStart
        dsimp only [N]
        omega))]
      have hzv := hzero (r.val * N + j.val) (by simpa only [N] using hidx)
      rw [show 5 + r.val * boxSize n d + j.val = 5 + (r.val * N + j.val) by
        dsimp only [N]; omega]
      rw [hzv]
      rw [rowData_of_ge n d rows r (by simpa only [hlen] using hr)]
      simp
  have hzτ : val F canonical names.q.WS τ 0=0 := by
    rw [hframe4 0 (by omega) (Or.inl (by omega))]
    exact hz3
  refine ⟨τ, ?_, hSτ, hdata, ?_, hzτ,
    hi4.trans (by simp [σ3, hi2, hi1, σ0]),
    ho4.trans (by simp [σ3, ho2, ho1, σ0]), ?_, ?_⟩
  · simpa only [program, cost, N, c, hlen, Nat.add_assoc] using
      hr0.seq (hr1.seq (hr2.seq (hr3.seq hr4)))
  · intro i
    let p := finProdFinEquiv.symm i
    have hi : i.val = p.1.val * boxSize n d + p.2.val := by
      have hh := congrArg Fin.val (finProdFinEquiv.apply_symm_apply i)
      simpa [finProdFinEquiv, p, Nat.add_comm, Nat.mul_comm] using hh.symm
    change val F canonical names.q.WS τ (5 + i.val) = rowData n d rows p.1 p.2
    rw [hi]
    simpa only [Nat.add_assoc] using hdata p.1 p.2

  · rw [hvars4 cn.cc (by decide) (by decide)]
    simpa [σ3,gatherNames,cn,c] using hcc2

  · intro s hs hext
    have hcN : c*N ≤ N*N:=Nat.mul_le_mul_right N hcN0
    have hext' : inStart N N ≤ s:=hext
    have hin : inStart N c ≤ s:=by unfold inStart at *;omega
    have hout : 5+c*N ≤ s:=by unfold inStart rowStart at hext';nlinarith
    rw [hframe4 s hs (Or.inr (by simpa only [hlen] using hout))]
    dsimp [σ3]
    rw [val_setVar F canonical (by decide),val_setVar F canonical (by decide),
      val_setVar F canonical (by decide)]
    rw [hframe2 s hs (Or.inr hin)]
    rw [hframe1 s hs (Or.inr (by unfold inStart rowStart at hext';omega)),hv0]

end
end Mathproof.Problem18P34Frontend20261003PadRank
end

-- Module 1421/1686: Mathproof.Meta.Problem18P34Frontend20261003Compress
section
/-! Actual row compression and zero padding into a fixed square parameter
matrix. The raw row count may be the unbounded third tensor dimension. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace Mathproof.Problem18P34Frontend20261003Compress
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPCompress20261001
open Problem18ClaudeIMPLoad20261001 Problem18ClaudeIMPLoaded20261001
open Problem18ClaudeFieldMacrosInstancePow20261001 Problem18ConcreteSolverNames20261002
open Problem18ConcreteFixedDataLoader20261002 Problem18ComponentParameters20261001
open Problem18MacaulayAlgorithm20260930 Problem18PolynomialCompression20261001
open Problem18RecursiveWorkspaceCost20261002 Problem18IMPConcreteEliminationBounds20261001
open Problem18ArrayElimination20260929 Problem18P34Input20261002Compression
open Problem18P34Frontend20261003Padding
open Problem18ConcreteSolverArrayScope20261002 Problem18ConcreteSolverScopeAssembly20261002
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def program (F : FieldPresentation K) (d : Nat) : Com :=
  .seq (compressCom (fieldMacros F) names.q cn)
    (Problem18ConcreteFixedDataLoader20261002.program F 1 d)

def coefficient (d : Nat) : Nat :=
  2100*(boxSize 1 d+1)^3+loaderCoefficient 1 d (boxSize 1 d)

theorem loaderCoefficient_mono (n d r R : Nat) (h : r ≤ R) :
    loaderCoefficient n d r ≤ loaderCoefficient n d R := by
  unfold loaderCoefficient
  gcongr

theorem run (F : FieldPresentation K) (d c S B : Nat)
    (A : Matrix (Fin c) (Fin (boxSize 1 d)) K) (σ : Env)
    (hS : Slots F canonical names.q.WS S B σ)
    (hz : val F canonical names.q.WS σ 0=0)
    (hN : σ.vars names.q.N=boxSize 1 d) (hR : σ.vars cn.R=c)
    (hc : c<B) (hNB : boxSize 1 d<B)
    (hfit : inStart (boxSize 1 d) c ≤ S)
    (hfull : inStart (boxSize 1 d) (boxSize 1 d) ≤ S)
    (hsquare : 5+boxSize 1 d*boxSize 1 d ≤ S)
    (hdata : ∀i:Fin c,∀j:Fin (boxSize 1 d),
      val F canonical names.q.WS σ (inStart (boxSize 1 d) i.val+j.val)=A i j) :
    ∃τ,Run B (program F d) σ τ (coefficient d*macroBudget F*(c+1)) ∧
      Slots F canonical names.q.WS S B τ ∧
      (∀i j:Fin (boxSize 1 d),
        val F canonical names.q.WS τ (5+i.val*boxSize 1 d+j.val)=padded A i j) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out ∧
      τ.vars cn.cc=(compress (rowFamily A)).1.length ∧
      val F canonical names.q.WS τ 0=0 ∧
      (∀s<S,inStart (boxSize 1 d) (boxSize 1 d) ≤ s →
        val F canonical names.q.WS τ s=val F canonical names.q.WS σ s) ∧
      (∀arr,arr≠canonical.mem → arr≠canonical.scratch → τ.arrs arr=σ.arrs arr) := by
  let rows : List (DenseInput 1 d K):=rowFamily A
  have hrlen : rows.length=c := by simp [rows,rowFamily]
  have hL : Loaded F canonical names.q cn d rows σ := by
    refine ⟨hN,by simpa [hrlen] using hR,?_⟩
    intro i hi j
    have hic : i < c :=by simpa [hrlen] using hi
    simpa [rows,rowFamily,Problem18ArrayElimination20260929.read] using hdata ⟨i,hic⟩ j
  obtain ⟨ξ,hr,hξ,hcount,hchosen,hframe,hvars,harr,hi,ho⟩:=
    compress_of_loaded (fieldMacros F) names.q cn d rows hL
      ⟨hS,hz,names_valid.q,cn_valid,by simpa [hR] using hc,by simpa [hN,hR] using hfit⟩
  have hNξ : ξ.vars names.q.N=boxSize 1 d :=
    (hvars _ (by decide) (by decide)).trans hN
  have hcc : ξ.vars cn.cc ≤ boxSize 1 d := hcount.trans_le (compress_length rows)
  have hfitξ : inStart (boxSize 1 d) (ξ.vars cn.cc) ≤ S := by
    apply le_trans _ hfull
    unfold inStart
    gcongr
  obtain ⟨τ,ht,hτ,hpad,hflat,hzero,hi',ho',hrank,hext⟩:=
    Problem18P34Frontend20261003PadRank.run_from_compressed F 1 d B S rows ξ
    hξ (by rw [hframe 0 (by have :=hsquare;omega) (Or.inl rfl),hz])
    hNξ hchosen hcc hfitξ hsquare hNB
  have hrbound:=compress_cost F names.q cn (boxSize 1 d) rows.length
  have hlbound:=loader_bound F 1 d (ξ.vars cn.cc) (macroBudget F)
    (by unfold macroBudget;omega) le_rfl (concrete_costBound F).one
  have hmon:=Nat.mul_le_mul_right (macroBudget F) (loaderCoefficient_mono 1 d _ _ hcc)
  refine ⟨τ,(hr.seq ht).mono ?_,hτ,?_,hi'.trans hi,ho'.trans ho,hrank.trans hcount,hzero,?_,?_⟩
  · rw [hrlen] at hrbound ⊢
    unfold coefficient
    nlinarith
  · intro i j
    exact hpad i j
  · intro s hs he
    rw [hext s hs he,hframe s hs (Or.inr ?_)]
    exact le_trans (by unfold inStart;omega) he
  · intro arr hm hs
    have hscope : Scoped canonical (Problem18ConcreteFixedDataLoader20261002.program F 1 d) := by
      simp [Problem18ConcreteFixedDataLoader20261002.program,setupFill,setupGather,
        Problem18ClaudeIMPBankLoad20261001.fillCom,
        Problem18ClaudeIMPBankLoad20261001.fillBody,
        Problem18ClaudeIMPChosenPrefix20261002.chosenCom,
        Problem18ClaudeIMPChosenPrefix20261002.chosenBody,field_scoped]
    exact (caller_array_preserved hscope ht arr hm hs).trans (harr arr hm hs)
end
end Mathproof.Problem18P34Frontend20261003Compress
end

-- Module 1422/1686: Mathproof.Meta.Problem18P34Frontend20261003PadFrame
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace Mathproof.Problem18P34Frontend20261003PadFrame
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeFieldMacros20261001 Problem18ClaudeFieldMacrosInstancePow20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPCompress20261001
open Problem18ClaudeIMPLoad20261001 Problem18ClaudeIMPPivot20261001 Problem18ComponentParameters20261001
open Problem18ClaudeIMPChosenPrefix20261002 Problem18ClaudeIMPBankLoad20261001
open Problem18ClaudeIMPRowGather20261001 Problem18ClaudeIMPMacaulay20261001
open Problem18ConcreteSolverNames20261002 Problem18FixedComponentTest20261001
open Problem18PolynomialCompression20261001 Problem18DenseMonomialEnumeration20260930
open Problem18EffectiveEliminationBackend20261001 Problem18MacaulayAlgorithm20260930
open Problem18ArrayElimination20260929
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

open Problem18ConcreteFixedDataLoader20261002
variable (F : FieldPresentation K)

def clobbers : List String :=
  [fillNames.bank,fillNames.Lr,fillNames.k,fillNames.ci,
   names.q.j,chosenT,chosenSrc,chosenDst,
   gatherNames.R,gatherNames.inB,gatherNames.oB,gatherNames.t]

/-! The existing coefficient-loader proof, with its already-proved zero-slot
frame exposed for recursive reconstruction. The executed program is unchanged. -/
theorem run_from_compressed (n d B Sn : Nat) (rows : List (DenseInput n d K))
    (σ : Env)
    (hS : Slots F canonical names.q.WS Sn B σ)
    (hz : val F canonical names.q.WS σ 0=0)
    (hN : σ.vars names.q.N=boxSize n d)
    (hcomp : (compress rows).1=
      chosenOf (val F canonical names.q.WS σ) (boxSize n d) (σ.vars cn.cc))
    (hcount : σ.vars cn.cc ≤ boxSize n d)
    (hfit : inStart (boxSize n d) (σ.vars cn.cc) ≤ Sn)
    (hsquare : 5+boxSize n d*boxSize n d ≤ Sn)
    (hNB : boxSize n d<B) :
    ∃τ,Run B (program F n d) σ τ (cost F n d (σ.vars cn.cc)) ∧
      Slots F canonical names.q.WS Sn B τ ∧
      (∀r:Fin (boxSize n d),∀j:Fin (boxSize n d),
        val F canonical names.q.WS τ
          (5+r.val*boxSize n d+j.val)=rowData n d rows r j) ∧
      (∀i:Fin (boxSize n d*boxSize n d),
        val F canonical names.q.WS τ (5+i.val)=flatData (rowData n d rows) i) ∧
      val F canonical names.q.WS τ 0=0 ∧
      τ.inp=σ.inp ∧ τ.out=σ.out ∧ τ.vars cn.cc=σ.vars cn.cc ∧
      (∀s<Sn,inStart (boxSize n d) (boxSize n d) ≤ s →
        val F canonical names.q.WS τ s=val F canonical names.q.WS σ s) ∧
      (∀x,x∉regNames canonical → x∉clobbers → τ.vars x=σ.vars x) := by
  let N:=boxSize n d
  let c:=σ.vars cn.cc
  have hNdef : N = boxSize n d := rfl
  have hcdef : c = σ.vars cn.cc := rfl
  have hSnB : Sn<B:=hS.slots_word
  have h5B : 5<B:=by omega
  have hsqB : N*N<B:=by rw [hNdef]; omega
  have hcB : c<B:=by rw [hcdef]; omega
  have hfitNc : inStart N c ≤ Sn := by simpa [hNdef, hcdef] using hfit
  have hindex (r j : Fin (boxSize n d)) : r.val*boxSize n d+j.val < boxSize n d*boxSize n d := by
    have h1:=Nat.add_lt_add_left j.isLt (r.val*boxSize n d)
    have h2:=Nat.mul_le_mul_right (boxSize n d) (Nat.succ_le_of_lt r.isLt)
    rw [Nat.succ_mul] at h2
    omega
  have hq:=names_valid.q
  have hf:=fillNames_valid
  have hg:=gatherNames_valid
  have hbankS : fillNames.bank∉regNames canonical:=hf.reg _ (by simp [fillNames,LNames.list])
  have hbankW : fillNames.bank≠names.q.WS:=hf.ws _ (by simp [fillNames,LNames.list])
  have hLrS : fillNames.Lr∉regNames canonical:=hf.reg _ (by simp [fillNames,LNames.list])
  have hLrW : fillNames.Lr≠names.q.WS:=hf.ws _ (by simp [fillNames,LNames.list])
  let σ0:=(σ.setVar fillNames.bank 5).setVar fillNames.Lr (N*N)
  have hr0 : Run B (setupFill N) σ σ0 4 := by
    have h1:=Run.assign (B:=B) (σ:=σ) (x:=fillNames.bank) (evalB_lit h5B)
    have h2:=Run.assign (B:=B) (σ:=σ.setVar fillNames.bank 5)
      (x:=fillNames.Lr) (evalB_lit hsqB)
    simpa [setupFill,σ0] using h1.seq h2
  have hS0 : Slots F canonical names.q.WS Sn B σ0:=
    (hS.setVar F canonical hbankS hbankW 5).setVar F canonical hLrS hLrW (N*N)
  have hv0 (s:Nat) : val F canonical names.q.WS σ0 s=val F canonical names.q.WS σ s:=by
    dsimp [σ0];rw [val_setVar F canonical hLrW,val_setVar F canonical hbankW]
  have hb0 : σ0.vars fillNames.bank=5:=by
    simp [σ0,fillNames]
  have hL0 : σ0.vars fillNames.Lr=N*N:=by simp [σ0]
  obtain ⟨σ1,hr1,hS1,hzero,hframe1,hvars1,harr1,hi1,ho1⟩:=
    fill_run names.q fillNames
      (hf.reg _ (by simp [fillNames,LNames.list]))
      (hf.ws _ (by simp [fillNames,LNames.list]))
      (hf.reg _ (by simp [fillNames,LNames.list]))
      (hf.ws _ (by simp [fillNames,LNames.list]))
      (by decide) (by decide) (by decide) (by decide) (by decide)
      hS0 hb0 hL0 (by omega)
  have hN1 : σ1.vars names.q.N = N := by
    rw [hvars1 names.q.N (show names.q.N ≠ fillNames.k by decide)
      (show names.q.N ≠ fillNames.ci by decide)]
    have hk : names.q.N ≠ fillNames.Lr := by decide
    have hb : names.q.N ≠ fillNames.bank := by decide
    simp only [σ0, vars_setVar, if_neg hk, if_neg hb]
    exact hN.trans hNdef.symm
  have hcc1 : σ1.vars cn.cc = c := by
    rw [hvars1 cn.cc (show cn.cc ≠ fillNames.k by decide)
      (show cn.cc ≠ fillNames.ci by decide)]
    have hk : cn.cc ≠ fillNames.Lr := by decide
    have hb : cn.cc ≠ fillNames.bank := by decide
    simp only [σ0, vars_setVar, if_neg hk, if_neg hb]
    exact hcdef.symm
  have hcN0 : c ≤ N := by simpa only [c, N] using hcount
  have hchosen1 : (compress rows).1 = chosenOf (val F canonical names.q.WS σ1) N c := by
    rw [hcomp]
    apply chosenOf_congr
    intro s hs k hk
    have hs' : s < c := by simpa only [c] using hs
    have hk' : k < N := by simpa only [N] using hk
    have hsc : stStart N s + k < inStart N c := by
      calc
        stStart N s + k < stStart N s + N := Nat.add_lt_add_left hk' _
        _ ≤ stStart N c := by unfold stStart; nlinarith
        _ ≤ inStart N c := by unfold stStart inStart rowStart; nlinarith
    rw [hframe1 _ (lt_of_lt_of_le hsc hfitNc)
      (Or.inr (by unfold stStart rowStart; omega)), ← hv0]
  obtain ⟨σ2,hr2,hS2,hrows2,hframe2,hN2,hcc2,hvars2,harr2,hi2,ho2⟩ :=
    chosen_run_canonical (F:=F) names.q hq cn.cc chosenT chosenSrc chosenDst
      (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | hx
        · decide
        rcases hx with rfl | hx
        · decide
        rcases hx with rfl | rfl <;> decide)
      (by decide) hS1 hN1 hcc1 hcN0 (by simpa only [N, c] using hfit)
  have hlen : (compress rows).1.length = c := by
    rw [hchosen1, chosenOf_length]
  let σ3 := ((σ2.setVar gatherNames.R c).setVar gatherNames.inB (inStart N 0)).setVar gatherNames.oB 5
  have hr3 : Run B (setupGather N) σ2 σ3 6 := by
    have hR := Run.assign (B:=B) (σ:=σ2) (x:=gatherNames.R)
      (show (Expr.var cn.cc).evalB B σ2 = some c from by
        have he := evalB_var (show σ2.vars cn.cc < B by rw [hcc2]; exact hcB)
        simpa only [hcc2] using he)
    have hinB : inStart N 0 < B := by
      apply lt_of_le_of_lt (b := Sn) _ hSnB
      exact (by
        calc
          inStart N 0 ≤ inStart N c := by unfold inStart; omega
          _ ≤ Sn := hfitNc)
    have hi := Run.assign (B:=B) (σ:=σ2.setVar gatherNames.R c)
      (x:=gatherNames.inB) (evalB_lit hinB)
    have ho := Run.assign (B:=B)
      (σ:=(σ2.setVar gatherNames.R c).setVar gatherNames.inB (inStart N 0))
      (x:=gatherNames.oB) (evalB_lit h5B)
    simpa [setupGather, σ3] using hR.seq (hi.seq ho)
  have hS3 : Slots F canonical names.q.WS Sn B σ3 := by
    refine ((hS2.setVar F canonical (hg.avoid _ (by simp [gatherNames,MNames.list]))
      (by decide) c).setVar F canonical
      (hg.avoid _ (by simp [gatherNames,MNames.list])) (by decide) (inStart N 0)).setVar F canonical
      (hg.avoid _ (by simp [gatherNames,MNames.list])) (by decide) 5
  have hNpos : 0 < N := by
    rw [hNdef]
    exact (by simp [boxSize, boundedExponents_length])
  have hz3 : val F canonical names.q.WS σ3 0 = 0 := by
    dsimp [σ3]
    rw [val_setVar F canonical (by decide), val_setVar F canonical (by decide),
      val_setVar F canonical (by decide)]
    rw [hframe2 0 (by omega) (Or.inl (by unfold inStart rowStart; omega))]
    rw [hframe1 0 (by omega) (Or.inl (by omega)), hv0]
    exact hz
  have hLd : (boundedExponents n d).length = N := by rfl
  obtain ⟨τ,hr4,hSτ,hout,hframe4,hvars4,harr4,hi4,ho4⟩ :=
    target_run (fieldMacros F) names.q gatherNames hg n d d (compress rows).1
      (B:=B) (Sn:=Sn) (iv:=inStart N 0) (ov:=5) (σ:=σ3) hS3 hz3
      (by simp [σ3, gatherNames, hlen]) (by simp [σ3, gatherNames])
      (by simp [σ3, gatherNames]) (by omega)
      (by
        rw [hlen]
        change 5 + c * N ≤ inStart N 0
        unfold inStart rowStart
        nlinarith)
      (by
        rw [hlen]
        change inStart N 0 + c * N ≤ Sn
        simpa [inStart] using hfitNc)
      (by rw [hlen]; exact hcB) (by exact hNB)
      (by exact hNB)
      (by
        intro u hu k hk
        dsimp [σ3]
        rw [val_setVar F canonical (by decide), val_setVar F canonical (by decide),
          val_setVar F canonical (by decide)]
        have huC : u < c := by simpa only [hlen] using hu
        have hh := hrows2 u huC ⟨k, hk⟩
        have hget := getElem_congr_coll (c := (compress rows).1)
          (d := chosenOf (val F canonical names.q.WS σ1) N c)
          (i := u) (w := hu) hchosen1
        rw [← hget] at hh
        simpa [inStart, Nat.add_assoc] using hh)
  have hdata : ∀ r : Fin (boxSize n d), ∀ j : Fin (boxSize n d),
      val F canonical names.q.WS τ (5 + r.val * boxSize n d + j.val) =
        rowData n d rows r j := by
    intro r j
    by_cases hr : r.val < c
    · rw [hout r.val (by simpa only [hlen] using hr) j, targetRow_self]
      rw [rowData_of_lt n d rows r (by simpa only [hlen] using hr)]
    · have hidx := hindex r j
      have haddr : 5 + r.val * boxSize n d + j.val < Sn := by omega
      have houtside : 5 + (compress rows).1.length * (boundedExponents n d).length ≤
          5 + r.val * boxSize n d + j.val := by
        rw [hlen]
        calc
          5 + c * (boundedExponents n d).length ≤
              5 + r.val * (boundedExponents n d).length + j.val := by
            have hm := Nat.mul_le_mul_right (boundedExponents n d).length
              (Nat.le_of_not_gt hr)
            omega
          _ = 5 + r.val * boxSize n d + j.val := rfl
      rw [hframe4 _ haddr (Or.inr houtside)]
      dsimp [σ3]
      rw [val_setVar F canonical (by decide), val_setVar F canonical (by decide),
        val_setVar F canonical (by decide)]
      rw [hframe2 _ haddr (Or.inl (by
        unfold inStart rowStart
        dsimp only [N]
        omega))]
      have hzv := hzero (r.val * N + j.val) (by simpa only [N] using hidx)
      rw [show 5 + r.val * boxSize n d + j.val = 5 + (r.val * N + j.val) by
        dsimp only [N]; omega]
      rw [hzv]
      rw [rowData_of_ge n d rows r (by simpa only [hlen] using hr)]
      simp
  have hzτ : val F canonical names.q.WS τ 0=0 := by
    rw [hframe4 0 (by omega) (Or.inl (by omega))]
    exact hz3
  refine ⟨τ, ?_, hSτ, hdata, ?_, hzτ,
    hi4.trans (by simp [σ3, hi2, hi1, σ0]),
    ho4.trans (by simp [σ3, ho2, ho1, σ0]), ?_, ?_, ?_⟩
  · simpa only [program, cost, N, c, hlen, Nat.add_assoc] using
      hr0.seq (hr1.seq (hr2.seq (hr3.seq hr4)))
  · intro i
    let p := finProdFinEquiv.symm i
    have hi : i.val = p.1.val * boxSize n d + p.2.val := by
      have hh := congrArg Fin.val (finProdFinEquiv.apply_symm_apply i)
      simpa [finProdFinEquiv, p, Nat.add_comm, Nat.mul_comm] using hh.symm
    change val F canonical names.q.WS τ (5 + i.val) = rowData n d rows p.1 p.2
    rw [hi]
    simpa only [Nat.add_assoc] using hdata p.1 p.2

  · rw [hvars4 cn.cc (by decide) (by decide)]
    simpa [σ3,gatherNames,cn,c] using hcc2

  · intro s hs hext
    have hcN : c*N ≤ N*N:=Nat.mul_le_mul_right N hcN0
    have hext' : inStart N N ≤ s:=hext
    have hin : inStart N c ≤ s:=by unfold inStart at *;omega
    have hout : 5+c*N ≤ s:=by unfold inStart rowStart at hext';nlinarith
    rw [hframe4 s hs (Or.inr (by simpa only [hlen] using hout))]
    dsimp [σ3]
    rw [val_setVar F canonical (by decide),val_setVar F canonical (by decide),
      val_setVar F canonical (by decide)]
    rw [hframe2 s hs (Or.inr hin)]
    rw [hframe1 s hs (Or.inr (by unfold inStart rowStart at hext';omega)),hv0]

  · intro x hx hxC
    have hn : x≠fillNames.bank ∧ x≠fillNames.Lr ∧ x≠fillNames.k ∧ x≠fillNames.ci ∧
        x≠names.q.j ∧ x≠chosenT ∧ x≠chosenSrc ∧ x≠chosenDst ∧
        x≠gatherNames.R ∧ x≠gatherNames.inB ∧ x≠gatherNames.oB ∧ x≠gatherNames.t := by
      simpa only [clobbers,List.mem_cons,List.not_mem_nil,or_false,not_or] using hxC
    rcases hn with ⟨hb,hL,hk,hci,hj,ht,hs,hd,hR,hi,ho,hgt⟩
    rw [hvars4 x hx hgt]
    simp only [σ3,vars_setVar,if_neg ho,if_neg hi,if_neg hR]
    rw [hvars2 x hx hj ht hs hd,hvars1 x hk hci]
    simp only [σ0,vars_setVar,if_neg hL,if_neg hb]

end
end Mathproof.Problem18P34Frontend20261003PadFrame
end

-- Module 1423/1686: Mathproof.Meta.Problem18P34Frontend20261003CompressFrame
section
/-! Actual row compression and zero padding into a fixed square parameter
matrix. The raw row count may be the unbounded third tensor dimension. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace Mathproof.Problem18P34Frontend20261003CompressFrame
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPCompress20261001
open Problem18ClaudeIMPLoad20261001 Problem18ClaudeIMPLoaded20261001
open Problem18ClaudeFieldMacrosInstancePow20261001 Problem18ConcreteSolverNames20261002
open Problem18ConcreteFixedDataLoader20261002 Problem18ComponentParameters20261001
open Problem18MacaulayAlgorithm20260930 Problem18PolynomialCompression20261001
open Problem18RecursiveWorkspaceCost20261002 Problem18IMPConcreteEliminationBounds20261001
open Problem18ArrayElimination20260929 Problem18P34Input20261002Compression
open Problem18P34Frontend20261003Padding
open Problem18ConcreteSolverArrayScope20261002 Problem18ConcreteSolverScopeAssembly20261002
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

open Problem18P34Frontend20261003Compress

def clobbers : List String := movingC names.q cn ++ Problem18P34Frontend20261003PadFrame.clobbers

theorem run (F : FieldPresentation K) (d c S B : Nat)
    (A : Matrix (Fin c) (Fin (boxSize 1 d)) K) (σ : Env)
    (hS : Slots F canonical names.q.WS S B σ)
    (hz : val F canonical names.q.WS σ 0=0)
    (hN : σ.vars names.q.N=boxSize 1 d) (hR : σ.vars cn.R=c)
    (hc : c<B) (hNB : boxSize 1 d<B)
    (hfit : inStart (boxSize 1 d) c ≤ S)
    (hfull : inStart (boxSize 1 d) (boxSize 1 d) ≤ S)
    (hsquare : 5+boxSize 1 d*boxSize 1 d ≤ S)
    (hdata : ∀i:Fin c,∀j:Fin (boxSize 1 d),
      val F canonical names.q.WS σ (inStart (boxSize 1 d) i.val+j.val)=A i j) :
    ∃τ,Run B (program F d) σ τ (Problem18P34Frontend20261003Compress.coefficient d*macroBudget F*(c+1)) ∧
      Slots F canonical names.q.WS S B τ ∧
      (∀i j:Fin (boxSize 1 d),
        val F canonical names.q.WS τ (5+i.val*boxSize 1 d+j.val)=padded A i j) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out ∧
      τ.vars cn.cc=(compress (rowFamily A)).1.length ∧
      val F canonical names.q.WS τ 0=0 ∧
      (∀s<S,inStart (boxSize 1 d) (boxSize 1 d) ≤ s →
        val F canonical names.q.WS τ s=val F canonical names.q.WS σ s) ∧
      (∀arr,arr≠canonical.mem → arr≠canonical.scratch → τ.arrs arr=σ.arrs arr) ∧
      (∀x,x∉regNames canonical → x∉clobbers → τ.vars x=σ.vars x) := by
  let rows : List (DenseInput 1 d K):=rowFamily A
  have hrlen : rows.length=c := by simp [rows,rowFamily]
  have hL : Loaded F canonical names.q cn d rows σ := by
    refine ⟨hN,by simpa [hrlen] using hR,?_⟩
    intro i hi j
    have hic : i < c :=by simpa [hrlen] using hi
    simpa [rows,rowFamily,Problem18ArrayElimination20260929.read] using hdata ⟨i,hic⟩ j
  obtain ⟨ξ,hr,hξ,hcount,hchosen,hframe,hvars,harr,hi,ho⟩:=
    compress_of_loaded (fieldMacros F) names.q cn d rows hL
      ⟨hS,hz,names_valid.q,cn_valid,by simpa [hR] using hc,by simpa [hN,hR] using hfit⟩
  have hNξ : ξ.vars names.q.N=boxSize 1 d :=
    (hvars _ (by decide) (by decide)).trans hN
  have hcc : ξ.vars cn.cc ≤ boxSize 1 d := hcount.trans_le (compress_length rows)
  have hfitξ : inStart (boxSize 1 d) (ξ.vars cn.cc) ≤ S := by
    apply le_trans _ hfull
    unfold inStart
    gcongr
  obtain ⟨τ,ht,hτ,hpad,hflat,hzero,hi',ho',hrank,hext,hscalar⟩:=
    Problem18P34Frontend20261003PadFrame.run_from_compressed F 1 d B S rows ξ
    hξ (by rw [hframe 0 (by have :=hsquare;omega) (Or.inl rfl),hz])
    hNξ hchosen hcc hfitξ hsquare hNB
  have hrbound:=compress_cost F names.q cn (boxSize 1 d) rows.length
  have hlbound:=loader_bound F 1 d (ξ.vars cn.cc) (macroBudget F)
    (by unfold macroBudget;omega) le_rfl (concrete_costBound F).one
  have hmon:=Nat.mul_le_mul_right (macroBudget F) (loaderCoefficient_mono 1 d _ _ hcc)
  refine ⟨τ,(hr.seq ht).mono ?_,hτ,?_,hi'.trans hi,ho'.trans ho,hrank.trans hcount,hzero,?_,?_,?_⟩
  · rw [hrlen] at hrbound ⊢
    unfold Problem18P34Frontend20261003Compress.coefficient
    nlinarith
  · intro i j
    exact hpad i j
  · intro s hs he
    rw [hext s hs he,hframe s hs (Or.inr ?_)]
    exact le_trans (by unfold inStart;omega) he
  · intro arr hm hs
    have hscope : Scoped canonical (Problem18ConcreteFixedDataLoader20261002.program F 1 d) := by
      simp [Problem18ConcreteFixedDataLoader20261002.program,setupFill,setupGather,
        Problem18ClaudeIMPBankLoad20261001.fillCom,
        Problem18ClaudeIMPBankLoad20261001.fillBody,
        Problem18ClaudeIMPChosenPrefix20261002.chosenCom,
        Problem18ClaudeIMPChosenPrefix20261002.chosenBody,field_scoped]
    exact (caller_array_preserved hscope ht arr hm hs).trans (harr arr hm hs)
  · intro x hx hxc
    have hpair : x∉movingC names.q cn ∧ x∉Problem18P34Frontend20261003PadFrame.clobbers := by
      simpa only [clobbers,List.mem_append,not_or] using hxc
    exact (hscalar x hx hpair.2).trans (hvars x hx hpair.1)

end
end Mathproof.Problem18P34Frontend20261003CompressFrame
end

-- Module 1424/1686: Mathproof.Meta.Problem18P34AssemblyMatrixCompress20261003
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace Mathproof.Problem18P34AssemblyMatrixCompress20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPCopy20261001
open Problem18ClaudeIMPAxpy20261001 Problem18ClaudeFieldMacrosInstancePow20261001
open Problem18ClaudeIMPLoad20261001 Problem18ConcreteSolverNames20261002
open Problem18ConcreteFixedDataLoader20261002
open Problem18ComponentParameters20261001 Problem18P34Frontend20261003Padding
open Problem18ClaudeCodeCongruence20261001 Problem18ClaudeCodeCongruenceChosen20261002
open Problem18PolynomialCompression20261001
open Problem18ArrayElimination20260929 Problem18P34Input20261002Compression
open Problem18P34AssemblyMatrixSetup20261003
noncomputable section
abbrev q:=names.q
def src : String := "P34.compress.source"
def count : String := "P34.compress.rows"
def clobbers : List String := q.N::q.j::cn.R::Problem18P34Frontend20261003CompressFrame.clobbers

def setup (d : Nat) : Expr := .bin .mul (.var count) (.lit (boxSize 1 d))
def anchor_m1423 : FieldPresentation (ZMod 2) :=
  Classical.choice (Problem18FieldPresentation20260930.exists_fieldPresentation (ZMod 2))

def program (d : Nat) : Com :=
  .seq (.assign q.N (setup d))
  (.seq (copyLoop (fieldMacros anchor_m1423) q (.lit (inStart (boxSize 1 d) 0)) (.var src))
  (.seq (.assign q.N (.lit (boxSize 1 d)))
  (.seq (.assign cn.R (.var count)) (Problem18P34Frontend20261003Compress.program anchor_m1423 d))))

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)
def cost (d c : Nat) := 8+
  copyCost (fieldMacros F) (.lit (inStart (boxSize 1 d) 0)) (.var src) (c*boxSize 1 d)+
  Problem18P34Frontend20261003Compress.coefficient d*
    Problem18IMPConcreteEliminationBounds20261001.macroBudget F*(c+1)

/-- Copy an actual saved matrix into the compressor's workspace, then compute
its padded basis and rank. Only the fixed width occurs in the code. -/
theorem run {B S d c sv : Nat} (A : Matrix (Fin c) (Fin (boxSize 1 d)) K) (σ : Env)
    (hS : Slots F canonical q.WS S B σ) (hz : val F canonical q.WS σ 0=0)
    (hs : σ.vars src=sv) (hc : σ.vars count=c)
    (hcb : c < B) (hnb : boxSize 1 d < B) (hsv : sv < B)
    (hfit : inStart (boxSize 1 d) c ≤ S)
    (hfull : inStart (boxSize 1 d) (boxSize 1 d) ≤ S)
    (hsquare : 5+boxSize 1 d*boxSize 1 d ≤ S)
    (hsfit : sv+c*boxSize 1 d ≤ S)
    (hsep : inStart (boxSize 1 d) c ≤ sv)
    (hdata : ∀i:Fin c,∀j:Fin (boxSize 1 d),
      val F canonical q.WS σ (sv+i.val*boxSize 1 d+j.val)=A i j) :
    ∃τ,Run B (program d) σ τ (cost F d c) ∧ Slots F canonical q.WS S B τ ∧
      (∀i j:Fin (boxSize 1 d),val F canonical q.WS τ (5+i.val*boxSize 1 d+j.val)=padded A i j) ∧
      τ.vars cn.cc=(compress (rowFamily A)).1.length ∧ val F canonical q.WS τ 0=0 ∧
      (∀s < S,max (inStart (boxSize 1 d) c) (inStart (boxSize 1 d) (boxSize 1 d)) ≤ s →
        val F canonical q.WS τ s=val F canonical q.WS σ s) ∧
      (∀x,x∉regNames canonical → x∉clobbers → τ.vars x=σ.vars x) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hSB:=hS.slots_word
  have hin : inStart (boxSize 1 d) 0+c*boxSize 1 d=inStart (boxSize 1 d) c:=by simp [inStart]
  have hdest : inStart (boxSize 1 d) 0 < B:=by
    unfold inStart Problem18ClaudeIMPPivot20261001.rowStart at *;omega
  have hsize:c*boxSize 1 d < B:=by unfold inStart at hfit;omega
  have ecount:(Expr.var count).evalB B σ=some c:=by rw [evalB_var_iff,hc];exact ⟨rfl,hcb⟩
  have esetup:(setup d).evalB B σ=some (c*boxSize 1 d):=
    evalB_bin (op:=Bop.mul) ecount (evalB_lit hnb) hsize
  let η:=σ.setVar q.N (c*boxSize 1 d)
  have hη:Slots F canonical q.WS S B η:=hS.setVar F canonical (by decide) (by decide) _
  have hsrη:η.vars src=sv:=by simpa [η,src,q,names] using hs
  have hNη:η.vars q.N=c*boxSize 1 d:=by simp [η]
  obtain ⟨ξ,hr,hξ,hcopy,hmem,hregs,hj,ha,hi,ho⟩:=
    copy_run (fieldMacros F) q names_valid.1 [src]
      (by intro x hx;simp only [List.mem_singleton] at hx;subst x;constructor <;> decide)
      (.lit (inStart (boxSize 1 d) 0)) (.var src) trivial (by simp [VarsIn])
      hη (evalB_lit hdest) (by rw [evalB_var_iff,hsrη];exact ⟨rfl,hsv⟩) hNη
      (by rw [hin];exact hfit) hsfit (Or.inl (by rw [hin];exact hsep))
  let ρ:=(ξ.setVar q.N (boxSize 1 d)).setVar cn.R c
  have hρ:Slots F canonical q.WS S B ρ:=
    (hξ.setVar F canonical (by decide) (by decide) _).setVar F canonical (by decide) (by decide) _
  have ρval (s : Nat):val F canonical q.WS ρ s=val F canonical q.WS ξ s:=by
    dsimp only [ρ]
    rw [val_setVar F canonical (by decide),val_setVar F canonical (by decide)]
  have ηval (s : Nat):val F canonical q.WS η s=val F canonical q.WS σ s:=
    val_setVar F canonical (by decide) σ _ s
  have hcountξ:ξ.vars count=c:=(hregs _ (by decide) (by decide)).trans (by simpa [η,count,q,names] using hc)
  have hzeroρ:val F canonical q.WS ρ 0=0:=by
    rw [ρval,hmem 0 (by omega) (Or.inl (by unfold inStart Problem18ClaudeIMPPivot20261001.rowStart;omega)),ηval,hz]
  have hdataρ:∀i:Fin c,∀j:Fin (boxSize 1 d),
      val F canonical q.WS ρ (inStart (boxSize 1 d) i.val+j.val)=A i j:=by
    intro i j
    have hij:i.val*boxSize 1 d+j.val < c*boxSize 1 d:=by
      have hh:=Nat.mul_le_mul_right (boxSize 1 d) (Nat.succ_le_of_lt i.isLt)
      have hj:=j.isLt;rw [Nat.succ_mul] at hh;omega
    rw [ρval,show inStart (boxSize 1 d) i.val+j.val=inStart (boxSize 1 d) 0+(i.val*boxSize 1 d+j.val) by simp [inStart];omega]
    rw [hcopy _ hij,ηval]
    simpa only [Nat.add_assoc] using hdata i j
  obtain ⟨τ,ht,hτ,hpad,hti,hto,hrank,hzero,hext,harrays,hscalar⟩:=
    Problem18P34Frontend20261003CompressFrame.run F d c S B A ρ hρ hzeroρ
      (by simp [ρ,cn,q,names]) (by simp [ρ]) hcb hnb hfit hfull hsquare hdataρ
  have huniform : Problem18P34Frontend20261003Compress.program F d=
      Problem18P34Frontend20261003Compress.program anchor_m1423 d:=by
    simp only [Problem18P34Frontend20261003Compress.program,
      Problem18ConcreteFixedDataLoader20261002.program,chosenCom_uniform F anchor_m1423,
      rgLoop_congr (fieldMacros_codeEq F anchor_m1423)]
    rfl
  rw [huniform] at ht
  have rN:Run B (.assign q.N (.lit (boxSize 1 d))) ξ (ξ.setVar q.N (boxSize 1 d)) 2:=Run.assign (evalB_lit hnb)
  have rR:Run B (.assign cn.R (.var count)) (ξ.setVar q.N (boxSize 1 d)) ρ 2:=by
    apply Run.assign
    have hc':(ξ.setVar q.N (boxSize 1 d)).vars count=c:=by
      simpa only [vars_setVar,if_neg (show count≠q.N by decide)] using hcountξ
    simpa only [hc'] using (evalB_var (σ:=ξ.setVar q.N (boxSize 1 d)) (x:=count) (by rw [hc'];exact hcb))
  refine ⟨τ,?_,hτ,hpad,hrank,hzero,?_,?_,hti.trans hi,hto.trans ho⟩
  · have r0:Run B (.assign q.N (setup d)) σ η 4:=Run.assign esetup
    have rall : Run B (program d) σ τ
        (4+(copyCost (fieldMacros F) (.lit (inStart (boxSize 1 d) 0)) (.var src) (c*boxSize 1 d)+
          (2+(2+Problem18P34Frontend20261003Compress.coefficient d*
            Problem18IMPConcreteEliminationBounds20261001.macroBudget F*(c+1))))) :=
      r0.seq (hr.seq (rN.seq (rR.seq ht)))
    exact rall.mono (by dsimp only [cost];omega)
  · intro s hss hh
    rw [hext s hss (le_trans (le_max_right _ _) hh),ρval,
      hmem s hss (Or.inr (by rw [hin];exact le_trans (le_max_left _ _) hh)),ηval]

  · intro x hx hcl
    have hc : x≠q.N ∧ x≠q.j ∧ x≠cn.R ∧ x∉Problem18P34Frontend20261003CompressFrame.clobbers:=by
      simpa only [clobbers,List.mem_cons,not_or] using hcl
    rw [hscalar x hx hc.2.2.2]
    have hρx:ρ.vars x=ξ.vars x:=by simp [ρ,vars_setVar,hc.1,hc.2.2.1]
    rw [hρx,hregs x hx hc.2.1]
    simp [η,vars_setVar,hc.1]
end
end Mathproof.Problem18P34AssemblyMatrixCompress20261003
end

-- Module 1425/1686: Mathproof.Meta.Problem18P34AssemblyMatrixCompressWidth20261003
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18P34AssemblyMatrixCompressWidth20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18P34AssemblyMatrixCompress20261003
open Problem18ClaudeIMPLoad20261001 Problem18ConcreteFixedDataLoader20261002
open Problem18P34Frontend20261003Padding Problem18P34Input20261002Compression
open Problem18PolynomialCompression20261001 Problem18ComponentParameters20261001
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem width {m : Nat} (hm : 0 < m) : boxSize 1 (m-1)=m := by
  simp [boxSize,Problem18DenseMonomialEnumeration20260930.boundedExponents_length]
  omega

theorem run {B S m c sv : Nat} (A : Matrix (Fin c) (Fin m) K) (σ : Env)
    (hm : 0 < m) (hS : Slots F canonical q.WS S B σ) (hz : val F canonical q.WS σ 0=0)
    (hs : σ.vars src=sv) (hc : σ.vars count=c)
    (hcb : c < B) (hnb : m < B) (hsv : sv < B)
    (hfit : inStart m c ≤ S) (hfull : inStart m m ≤ S) (hsquare : 5+m*m ≤ S)
    (hsfit : sv+c*m ≤ S) (hsep : inStart m c ≤ sv)
    (hdata : ∀i:Fin c,∀j:Fin m,val F canonical q.WS σ (sv+i.val*m+j.val)=A i j) :
    ∃τ,Run B (program (m-1)) σ τ (cost F (m-1) c) ∧ Slots F canonical q.WS S B τ ∧
      (∀i j:Fin m,val F canonical q.WS τ (5+i.val*m+j.val)=padded A i j) ∧
      τ.vars cn.cc=(compress (rowFamily A)).1.length ∧ val F canonical q.WS τ 0=0 ∧
      (∀s < S,max (inStart m c) (inStart m m) ≤ s →
        val F canonical q.WS τ s=val F canonical q.WS σ s) ∧
      (∀x,x∉regNames canonical → x∉clobbers → τ.vars x=σ.vars x) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hrun:=Problem18P34AssemblyMatrixCompress20261003.run F (B:=B) (S:=S) (d:=m-1) (c:=c) (sv:=sv)
  rw [width hm] at hrun
  exact hrun A σ hS hz hs hc hcb hnb hsv hfit hfull hsquare hsfit hsep hdata
end
end Mathproof.Problem18P34AssemblyMatrixCompressWidth20261003
end

-- Module 1426/1686: Mathproof.Meta.Problem18P34AssemblyMatrixCompressAny20261003
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
namespace Mathproof.Problem18P34AssemblyMatrixCompressAny20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18P34AssemblyMatrixCompress20261003
open Problem18ClaudeIMPLoad20261001 Problem18ConcreteFixedDataLoader20261002
open Problem18P34Frontend20261003Padding Problem18P34Input20261002Compression
open Problem18PolynomialCompression20261001 Problem18ClaudeIMPConst20261001
noncomputable section

def ci : String :="P34.compress.zero"
def clobbers : List String :=ci::Problem18P34AssemblyMatrixCompress20261003.clobbers
def program (m : Nat) : Com :=.seq (constLoad canonical q ci (.lit 0) 0)
  (Problem18P34AssemblyMatrixCompress20261003.program (m-1))

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

/-- Reset the reserved zero slot before compression; preceding matrix routines
need not maintain its value. All saved matrix cells are preserved by the reset. -/
theorem run {B S m c sv : Nat} (A : Matrix (Fin c) (Fin m) K) (σ : Env)
    (hm : 0 < m) (hS : Slots F canonical q.WS S B σ)
    (hs : σ.vars src=sv) (hc : σ.vars count=c)
    (hcb : c < B) (hnb : m < B) (hsv : sv < B)
    (hfit : inStart m c ≤ S) (hfull : inStart m m ≤ S) (hsquare : 5+m*m ≤ S)
    (hsfit : sv+c*m ≤ S) (hsep : inStart m c ≤ sv)
    (hdata : ∀i:Fin c,∀j:Fin m,val F canonical q.WS σ (sv+i.val*m+j.val)=A i j) :
    ∃τ,Run B (program m) σ τ (constCost (.lit 0) F.e+Problem18P34AssemblyMatrixCompress20261003.cost F (m-1) c) ∧ Slots F canonical q.WS S B τ ∧
      (∀i j:Fin m,val F canonical q.WS τ (5+i.val*m+j.val)=padded A i j) ∧
      τ.vars cn.cc=(compress (rowFamily A)).1.length ∧ val F canonical q.WS τ 0=0 ∧
      (∀s < S,max (inStart m c) (inStart m m) ≤ s →
        val F canonical q.WS τ s=val F canonical q.WS σ s) ∧
      (∀x,x∉regNames canonical → x∉clobbers → τ.vars x=σ.vars x) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hSB:=hS.slots_word
  have hp:0 < inStart m c:=by unfold inStart Problem18ClaudeIMPPivot20261001.rowStart;omega
  obtain ⟨ξ,hr,hξ,hzero,hframe,hvars,harrays,hi,ho⟩:=const_run (F:=F) q ci
    (by decide) (by decide) [] (by simp) (.lit 0) trivial hS
    (evalB_lit (by omega)) (by omega) F.prime.pos
  obtain ⟨τ,ht,hτ,hpad,hrank,hz,hext,hscalar,hti,hto⟩:=Problem18P34AssemblyMatrixCompressWidth20261003.run F A ξ hm hξ
    (by simpa using hzero) ((hvars _ (by decide)).trans hs) ((hvars _ (by decide)).trans hc)
    hcb hnb hsv hfit hfull hsquare hsfit hsep (by
      intro i j
      rw [hframe _ (by
        have hh:=Nat.mul_le_mul_right m (Nat.succ_le_of_lt i.isLt)
        have hj:=j.isLt;rw [Nat.succ_mul] at hh;omega) (by omega)]
      exact hdata i j)
  refine ⟨τ,hr.seq ht,hτ,hpad,hrank,hz,?_,?_,hti.trans hi,hto.trans ho⟩
  · intro s hss hh
    rw [hext s hss hh,hframe s hss (by have hh':inStart m c ≤ s:=(le_max_left _ _).trans hh;omega)]
  · intro x hx hcl
    have hc : x≠ci ∧ x∉Problem18P34AssemblyMatrixCompress20261003.clobbers:=by
      simpa only [clobbers,List.mem_cons,not_or] using hcl
    exact (hscalar x hx hc.2).trans (hvars x hc.1)
end
end Mathproof.Problem18P34AssemblyMatrixCompressAny20261003
end

-- Module 1430/1686: Mathproof.Meta.Problem18P34AssemblyMatrixAugmentLoop20261003
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
namespace Mathproof.Problem18P34AssemblyMatrixAugmentLoop20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPCopy20261001
open Problem18ClaudeIMPConst20261001 Problem18ClaudeIMPAxpy20261001
open Problem18P34AssemblyMatrixAugment20261003
noncomputable section

def body (w z : Nat) : Com := .seq (row w z) (.assign idx (.bin .add (.var idx) (.lit 1)))
def program (w z : Nat) : Com := .seq (.assign idx (.lit 0)) (.while (.lt (.var idx) (.var count)) (body w z))
variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

theorem addresses {B S w i sv dv : Nat} {σ : Env}
    (hs : σ.vars src=sv) (hd : σ.vars dst=dv) (hi : σ.vars idx=i)
    (hS : S < B) (hf : dv+(i+1)*(w+1) ≤ S) (hg : sv+(i+1)*w ≤ S)
    (hw : w+1 < B) (hiB : i < B) :
    (rowSource w).evalB B σ=some (sv+i*w) ∧
    (rowDest w).evalB B σ=some (dv+i*(w+1)) := by
  have es:(Expr.var src).evalB B σ=some sv:=by rw [evalB_var_iff,hs];exact ⟨rfl,by omega⟩
  have ed:(Expr.var dst).evalB B σ=some dv:=by rw [evalB_var_iff,hd];exact ⟨rfl,by omega⟩
  have ei:(Expr.var idx).evalB B σ=some i:=by rw [evalB_var_iff,hi];exact ⟨rfl,hiB⟩
  refine ⟨evalB_bin (op:=Bop.add) es (evalB_bin (op:=Bop.mul) ei (evalB_lit (by omega)) (by dsimp only [Bop.apply];nlinarith)) (by dsimp only [Bop.apply];nlinarith),
    evalB_bin (op:=Bop.add) ed (evalB_bin (op:=Bop.mul) ei (evalB_lit hw) (by dsimp only [Bop.apply];nlinarith)) (by dsimp only [Bop.apply];nlinarith)⟩

def Stable (x : String) := x∉regNames canonical ∧ x≠q.j ∧ x≠ci ∧ x≠idx

/-- A runtime row loop inserts the characteristic-two marker after each
flattened tensor row, using existing field-copy and constant-load routines. -/
theorem run {B S w z c sv dv : Nat} (σ : Env)
    (hS : Slots F canonical q.WS S B σ) (hN : σ.vars q.N=w)
    (hc : σ.vars count=c) (hs : σ.vars src=sv) (hd : σ.vars dst=dv)
    (hcf : c < B) (hw : w+1 < B) (hdf : dv+c*(w+1) ≤ S) (hsf : sv+c*w ≤ S)
    (hsep : dv+c*(w+1) ≤ sv ∨ sv+c*w ≤ dv) (hz : z < F.p) :
    ∃τ,Run B (program w z) σ τ ((rowCost F w+8)*c+6) ∧
      Slots F canonical q.WS S B τ ∧
      (∀i < c,∀k ≤ w,val F canonical q.WS τ (dv+i*(w+1)+k)=
        if k < w then val F canonical q.WS σ (sv+i*w+k) else (z:K)) ∧
      (∀s < S,(s < dv ∨ dv+c*(w+1) ≤ s) → val F canonical q.WS τ s=val F canonical q.WS σ s) ∧
      (∀x,Stable x → τ.vars x=σ.vars x) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  let I : Env→Prop:=fun ρ=>Slots F canonical q.WS S B ρ ∧ ρ.vars idx ≤ c ∧
    (∀x,Stable x → ρ.vars x=σ.vars x) ∧
    (∀i < ρ.vars idx,∀k ≤ w,val F canonical q.WS ρ (dv+i*(w+1)+k)=
      if k < w then val F canonical q.WS σ (sv+i*w+k) else (z:K)) ∧
    (∀s < S,(s < dv ∨ dv+ρ.vars idx*(w+1) ≤ s) → val F canonical q.WS ρ s=val F canonical q.WS σ s) ∧
    ρ.inp=σ.inp ∧ ρ.out=σ.out
  let V : Env→Nat:=fun ρ=>c-ρ.vars idx
  have hiS:idx∉regNames canonical:=by decide
  have hiW:idx≠q.WS:=by decide
  have keep (ρ : Env) (h : I ρ) (x : String) (hx : Stable x) : ρ.vars x=σ.vars x:=h.2.2.1 x hx
  have hcount (ρ : Env) (h : I ρ) : ρ.vars count=c:=(keep ρ h _ (by unfold Stable;decide)).trans hc
  have hdef:∀ρ,I ρ→∃v,(Cond.lt (.var idx) (.var count)).evalB B ρ=some v:=by
    intro ρ h
    exact evalB_condLt_vars (by have hh:=h.2.1;omega) (by rw [hcount ρ h];exact hcf)
  have hstep:∀ρ,I ρ→(Cond.lt (.var idx) (.var count)).evalB B ρ=some true→
      ∃τ,Run B (body w z) ρ τ (rowCost F w+4) ∧ I τ ∧ V τ < V ρ:=by
    intro ρ h htest
    have hi:ρ.vars idx < c:=by
      have he:=evalB_condLt (evalB_var (by have hh:=h.2.1;omega : ρ.vars idx < B))
        (evalB_var (by rw [hcount ρ h];exact hcf : ρ.vars count < B))
      rw [htest,hcount ρ h] at he
      simpa using he.symm
    have he:=addresses ((keep ρ h _ (by unfold Stable;decide)).trans hs)
      ((keep ρ h _ (by unfold Stable;decide)).trans hd) rfl hS.slots_word
      (by nlinarith [Nat.mul_le_mul_right (w+1) (Nat.succ_le_of_lt hi)])
      (by nlinarith [Nat.mul_le_mul_right w (Nat.succ_le_of_lt hi)]) hw (hi.trans hcf)
    obtain ⟨η,hr,hη,hcopy,hmarker,hframe,hregs,hin,hout⟩:=row_run F h.1
      ((keep ρ h _ (by unfold Stable;decide)).trans hN) he.2 he.1
      (by nlinarith [Nat.mul_le_mul_right (w+1) (Nat.succ_le_of_lt hi)])
      (by nlinarith [Nat.mul_le_mul_right w (Nat.succ_le_of_lt hi)])
      (by rcases hsep with hsep|hsep
          · left;nlinarith [Nat.mul_le_mul_right (w+1) (Nat.succ_le_of_lt hi)]
          · right;nlinarith [Nat.mul_le_mul_right w (Nat.succ_le_of_lt hi)]) hz
    have hidx:η.vars idx=ρ.vars idx:=hregs _ (by decide) (by decide) (by decide)
    let τ:=η.setVar idx (ρ.vars idx+1)
    have hvτ (s : Nat):val F canonical q.WS τ s=val F canonical q.WS η s:=val_setVar F canonical hiW η _ s
    have rinc:Run B (.assign idx (.bin .add (.var idx) (.lit 1))) η τ 4:=by
      apply Run.assign
      have ei:(Expr.var idx).evalB B η=some (ρ.vars idx):=by rw [evalB_var_iff,hidx];exact ⟨rfl,hi.trans hcf⟩
      exact evalB_bin (op:=Bop.add) ei (evalB_lit (by omega)) (by change ρ.vars idx+1 < B;omega)
    refine ⟨τ,hr.seq rinc,?_,?_⟩
    · refine ⟨hη.setVar F canonical hiS hiW _,by simp [τ];omega,?_,?_,?_,hin.trans h.2.2.2.2.2.1,hout.trans h.2.2.2.2.2.2⟩
      · intro x hx
        have hxr:η.vars x=ρ.vars x:=hregs x hx.1 hx.2.1 hx.2.2.1
        simpa [τ,vars_setVar,hx.2.2.2] using hxr.trans (keep ρ h x hx)
      · intro i hij k hk
        have hij':i < ρ.vars idx+1:=by simpa [τ] using hij
        rw [hvτ]
        by_cases hie:i=ρ.vars idx
        · subst i
          by_cases hkw:k < w
          · rw [if_pos hkw,hcopy k hkw]
            apply h.2.2.2.2.1 _ (by nlinarith [Nat.mul_le_mul_right w (Nat.succ_le_of_lt hi)])
            rcases hsep with hh|hh
            · right;nlinarith [Nat.mul_le_mul_right (w+1) (Nat.le_of_lt hi)]
            · left;nlinarith [Nat.mul_le_mul_right w (Nat.succ_le_of_lt hi)]
          · have hke:k=w:=by omega
            subst k
            simp only [lt_self_iff_false,if_false]
            exact hmarker
        · have hii:i < ρ.vars idx:=by omega
          rw [hframe _ (by nlinarith [Nat.mul_le_mul_right (w+1) (Nat.succ_le_of_lt hi)])
            (Or.inl (by nlinarith [Nat.mul_le_mul_right (w+1) (Nat.succ_le_of_lt hii)]))]
          exact h.2.2.2.1 i hii k hk
      · intro s hss houtside
        rw [hvτ]
        have houtside':s < dv ∨ dv+(ρ.vars idx+1)*(w+1) ≤ s:=by simpa [τ] using houtside
        have hcurrent:s < dv+ρ.vars idx*(w+1) ∨ dv+ρ.vars idx*(w+1)+w+1 ≤ s:=by
          rcases houtside' with hh|hh
          · left;omega
          · right;nlinarith
        rw [hframe s hss hcurrent]
        apply h.2.2.2.2.1 s hss
        rcases houtside' with hh|hh
        · exact Or.inl hh
        · right;nlinarith
    · dsimp [V,τ];omega
  have hinit:I (σ.setVar idx 0):=by
    refine ⟨hS.setVar F canonical hiS hiW _,by simp,?_,?_,?_,rfl,rfl⟩
    · intro x hx;simp [vars_setVar,hx.2.2.2]
    · intro i hi;simpa using hi
    · intro s hs hsep
      exact val_setVar F canonical hiW σ 0 s
  obtain ⟨τ,hr,hτ,hfalse⟩:=Run.while_count I V (rowCost F w+4) hdef hstep hinit
  have hidx:τ.vars idx=c:=by
    have he:=evalB_condLt (evalB_var (by have hh:=hτ.2.1;omega : τ.vars idx < B))
      (evalB_var (by rw [hcount τ hτ];exact hcf : τ.vars count < B))
    rw [hfalse,hcount τ hτ] at he
    have hnot:¬τ.vars idx < c:=by simpa using he.symm
    have hh:=hτ.2.1;omega
  have hrun:Run B (program w z) σ τ ((rowCost F w+8)*c+6):=by
    have hh:=(Run.assign (σ:=σ) (x:=idx) (evalB_lit (by omega : 0 < B))).seq hr
    convert hh using 1 <;> simp only [program,V,vars_setVar,if_pos rfl,ite_true,Nat.sub_zero,Cond.size,Expr.size] <;> ring
  refine ⟨τ,hrun,hτ.1,?_,?_,hτ.2.2.1,hτ.2.2.2.2.2.1,hτ.2.2.2.2.2.2⟩
  · simpa only [hidx] using hτ.2.2.2.1
  · simpa only [hidx] using hτ.2.2.2.2.1

end
end Mathproof.Problem18P34AssemblyMatrixAugmentLoop20261003
end

-- Module 1431/1686: Mathproof.Meta.Problem18P34AssemblyMatrixMarker20261003
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18P34AssemblyMatrixMarker20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18P34AssemblyMatrixAugment20261003
noncomputable section

def program (w : Nat) : Com := .ite (.eq (.var canonical.p) (.lit 2))
  (Problem18P34AssemblyMatrixAugmentLoop20261003.program w 1)
  (Problem18P34AssemblyMatrixAugmentLoop20261003.program w 0)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem characteristic_two : (2:K)=0 ↔ F.p=2 := by
  letI : CharP K F.p:=F.characteristic
  have hcast:(2:K)=0 ↔ F.p∣2:=by simpa using (CharP.cast_eq_zero_iff K F.p 2)
  rw [hcast]
  constructor
  · intro h
    have hle:=Nat.le_of_dvd (by decide : 0 < 2) h
    have hge:=F.prime.two_le
    omega
  · intro h;rw [h]

theorem run {B S w c sv dv : Nat} (σ : Env)
    (hS : Slots F canonical q.WS S B σ) (hN : σ.vars q.N=w)
    (hc : σ.vars count=c) (hs : σ.vars src=sv) (hd : σ.vars dst=dv)
    (hcf : c < B) (hw : w+1 < B) (hdf : dv+c*(w+1) ≤ S) (hsf : sv+c*w ≤ S)
    (hsep : dv+c*(w+1) ≤ sv ∨ sv+c*w ≤ dv) :
    ∃τ,Run B (program w) σ τ ((rowCost F w+8)*c+10) ∧
      Slots F canonical q.WS S B τ ∧
      (∀i < c,∀k ≤ w,val F canonical q.WS τ (dv+i*(w+1)+k)=
        if k < w then val F canonical q.WS σ (sv+i*w+k) else if (2:K)=0 then 1 else 0) ∧
      (∀s < S,(s < dv ∨ dv+c*(w+1) ≤ s) → val F canonical q.WS τ s=val F canonical q.WS σ s) ∧
      (∀x,Problem18P34AssemblyMatrixAugmentLoop20261003.Stable x → τ.vars x=σ.vars x) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hbound:=hS.base.arithmetic_word
  have hp:=F.prime.two_le
  have htwo:2 < B:=by nlinarith
  have he:(Expr.var canonical.p).evalB B σ=some F.p:=by
    rw [evalB_var_iff,hS.base.prime];exact ⟨rfl,by nlinarith⟩
  by_cases h:F.p=2
  · obtain ⟨τ,hr,hτ,hdata,hframe,hregs,hi,ho⟩:=Problem18P34AssemblyMatrixAugmentLoop20261003.run
      F σ hS hN hc hs hd hcf hw hdf hsf hsep F.prime.one_lt
    have hcnd:(Cond.eq (.var canonical.p) (.lit 2)).evalB B σ=some true:=by
      simpa [h] using evalB_condEq he (evalB_lit htwo)
    refine ⟨τ,(Run.ite_true hcnd hr).mono (by simp [Cond.size,Expr.size];omega),hτ,?_,hframe,hregs,hi,ho⟩
    simpa [characteristic_two F,h] using hdata
  · obtain ⟨τ,hr,hτ,hdata,hframe,hregs,hi,ho⟩:=Problem18P34AssemblyMatrixAugmentLoop20261003.run
      F σ hS hN hc hs hd hcf hw hdf hsf hsep F.prime.pos
    have hcnd:(Cond.eq (.var canonical.p) (.lit 2)).evalB B σ=some false:=by
      simpa [h] using evalB_condEq he (evalB_lit htwo)
    refine ⟨τ,(Run.ite_false hcnd hr).mono (by simp [Cond.size,Expr.size];omega),hτ,?_,hframe,hregs,hi,ho⟩
    simpa [characteristic_two F,h] using hdata

end
end Mathproof.Problem18P34AssemblyMatrixMarker20261003
end

-- Module 1432/1686: Mathproof.Meta.Problem18P34AssemblyMatrixAugmentSemantic20261003
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Mathproof.Problem18P34AssemblyMatrixAugmentSemantic20261003
open Lax13Proofs.Imp
open Problem18OrthogonalAssembly Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18IMPMatrixMemory20261001
open Problem18P34AssemblyMatrixMemory20261003
open Problem18BoundedComputedPreprocessing20261001 Problem18BoundedKernelGramBridge20260930
open Problem18BoundedEncoding20260930
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

/-- The marker loop's physical output is precisely the augmented matrix used
by the pre-existing ordinary tensor-isomorphism criterion, in its actual index order. -/
theorem matrix_eq {a b c sv dv : Nat} (σ τ : Env) (WS : String) (A : RectTensor a b c K)
    (hin : matrix F σ (σ.vars WS+sv*F.e) c (a*b)=A.submatrix id finProdFinEquiv.symm)
    (hout : ∀i < c,∀k ≤ a*b,val F canonical WS τ (dv+i*(a*b+1)+k)=
      if k < a*b then val F canonical WS σ (sv+i*(a*b)+k) else if (2:K)=0 then 1 else 0) :
    matrix F τ (τ.vars WS+dv*F.e) c (a*b+1)=
      (augmentedConstantMatrix A (marker c)).submatrix id (augmentedIndex a b) := by
  funext i j
  refine Fin.addCases (fun j=>?_) (fun j=>?_) j
  · rw [matrix_slot]
    have hh:=hout i.val i.isLt j.val (Nat.le_of_lt j.isLt)
    simp only [j.isLt,if_pos] at hh
    rw [show (Fin.castAdd 1 j).val=j.val from rfl,hh]
    have hentry:=congrFun (congrFun hin i) j
    rw [matrix_slot] at hentry
    simpa [augmentedConstantMatrix,augmentedScalar,augmentedIndex,Equiv.trans_apply,
      finSumFinEquiv_symm_apply_castAdd,Matrix.submatrix_apply] using hentry
  · have hj:j=0:=Subsingleton.elim _ _
    subst j
    rw [matrix_slot]
    have hh:=hout i.val i.isLt (a*b) le_rfl
    simpa [augmentedConstantMatrix,augmentedScalar,augmentedIndex,Equiv.trans_apply,
      finSumFinEquiv_symm_apply_natAdd,Matrix.submatrix_apply,marker] using hh

end Mathproof.Problem18P34AssemblyMatrixAugmentSemantic20261003
end

-- Module 1433/1686: Mathproof.Meta.Problem18P34AssemblyMatrixGatherAugment20261003
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096
namespace Mathproof.Problem18P34AssemblyMatrixGatherAugment20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPresentation20261001
open Problem18IMPTensorGather20261002 Problem18TensorGatherRefinement20261002
open Problem18EncodedTensorSort20261001 Problem18TensorSorting20261001
open Problem18IMPFieldPrimitives20261001 Problem18ClaudeIMPSlots20261001
open Problem18P34AssemblyMatrixAugment20261003
open Problem18ConcreteSolverArrayScope20261002 Problem18ConcreteSolverScopeAssembly20261002
noncomputable section

def program (w : Nat) : Com := .seq Problem18IMPTensorGatherStore20261002.routine
  (Problem18P34AssemblyMatrixMarker20261003.program w)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

/-- Gather the actual query tensor in any orientation and insert exactly the
marker required by ordinary isometry, including characteristic two. -/
theorem run {B S a b c sourceBase sv dv : Nat} (σ : Env)
    (o : Order) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (A : RectTensor a b c K)
    (hl : (parameters sourceBase o a b c F.e).loaded σ)
    (hp : (parameters sourceBase o a b c F.e).bounded B)
    (hn : a*b*c*F.e < B) (hN : σ.vars total=a*b*c*F.e)
    (htarget : σ.vars Problem18IMPTensorGatherStore20261002.dest=σ.vars q.WS+sv*F.e)
    (hdest : σ.vars q.WS+sv*F.e+a*b*c*F.e ≤ (σ.arrs canonical.mem).length)
    (hfit : sourceBase+a*b*c*F.e ≤ (σ.arrs memory).length)
    (hsourceWord : (σ.arrs memory).length < B)
    (hsourceValues : ∀x < (σ.arrs memory).length,(σ.arrs memory).getD x 0 < F.p)
    (hmem : ∀x < a*b*c*F.e,
      (σ.arrs memory).getD (sourceBase+x) 0=(tensorCoordinates F A).getD x 0)
    (hv : ValidMemory F B σ) (hs : Slots F canonical q.WS S B σ)
    (hmod : σ.vars canonical.modBase+F.e ≤ σ.vars q.WS+sv*F.e)
    (hwidth : σ.vars q.N=(shape o a b c).1*(shape o a b c).2.1)
    (hcount : σ.vars count=(shape o a b c).2.2)
    (hsrc : σ.vars src=sv) (hdst : σ.vars dst=dv)
    (hcb : (shape o a b c).2.2 < B)
    (hwb : (shape o a b c).1*(shape o a b c).2.1+1 < B)
    (hdf : dv+(shape o a b c).2.2*((shape o a b c).1*(shape o a b c).2.1+1) ≤ S)
    (hsf : sv+(shape o a b c).2.2*((shape o a b c).1*(shape o a b c).2.1) ≤ S)
    (hsep : dv+(shape o a b c).2.2*((shape o a b c).1*(shape o a b c).2.1+1) ≤ sv ∨
      sv+(shape o a b c).2.2*((shape o a b c).1*(shape o a b c).2.1) ≤ dv) :
    ∃τ,Run B (program ((shape o a b c).1*(shape o a b c).2.1)) σ τ
      (210*(a*b*c*F.e+1)+(rowCost F ((shape o a b c).1*(shape o a b c).2.1)+8)*(shape o a b c).2.2+10) ∧
      Slots F canonical q.WS S B τ ∧
      Problem18IMPMatrixMemory20261001.matrix F τ (τ.vars q.WS+dv*F.e) (shape o a b c).2.2
        ((shape o a b c).1*(shape o a b c).2.1+1)=
      (Problem18BoundedKernelGramBridge20260930.augmentedConstantMatrix (tensorEquiv o A)
        (Problem18BoundedComputedPreprocessing20261001.marker (shape o a b c).2.2)).submatrix id
        (Problem18BoundedComputedPreprocessing20261001.augmentedIndex (shape o a b c).1 (shape o a b c).2.1) ∧
      (∀s < S,(s < sv ∨ sv+a*b*c ≤ s) →
        (s < dv ∨ dv+(shape o a b c).2.2*((shape o a b c).1*(shape o a b c).2.1+1) ≤ s) →
        val F canonical q.WS τ s=val F canonical q.WS σ s) ∧
      (∀x,Problem18P34AssemblyMatrixAugmentLoop20261003.Stable x →
        x≠Problem18IMPTensorGather20261002.index → τ.vars x=σ.vars x) ∧
      (∀arr,arr≠canonical.mem → arr≠canonical.scratch → τ.arrs arr=σ.arrs arr) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨η,hr,hvalid,hslots,hmat,hframe,hregs,harr,hi,ho⟩:=
    Problem18P34AssemblyMatrixGatherSemantic20261003.run F σ sourceBase (σ.vars q.WS+sv*F.e)
      o ha hb hc A hl hp hn hN htarget hdest hfit hsourceWord hsourceValues hmem hv hs (by decide) (Or.inr hmod)
  have hmat':Problem18IMPMatrixMemory20261001.matrix F η (η.vars q.WS+sv*F.e) (shape o a b c).2.2
      ((shape o a b c).1*(shape o a b c).2.1)=(tensorEquiv o A).submatrix id finProdFinEquiv.symm:=by
    rw [hregs _ (by decide)];exact hmat
  obtain ⟨τ,ht,hτ,haug,hext,hvτ,hti,hto⟩:=Problem18P34AssemblyMatrixMarker20261003.run F η hslots
    ((hregs _ (by decide)).trans hwidth) ((hregs _ (by decide)).trans hcount)
    ((hregs _ (by decide)).trans hsrc) ((hregs _ (by decide)).trans hdst) hcb hwb hdf hsf hsep
  refine ⟨τ,(hr.seq ht).mono (by omega),hτ,
    Problem18P34AssemblyMatrixAugmentSemantic20261003.matrix_eq F η τ q.WS (tensorEquiv o A) hmat' haug,?_,?_,?_,hti.trans hi,hto.trans ho⟩
  · intro s hss hsg hsd
    rw [hext s hss hsd]
    apply Problem18P34AssemblyMatrixMemory20261003.val_congr F σ η q.WS (hregs _ (by decide))
    intro i hi
    apply hframe
    · have hf:=hs.fit
      have hh:=Nat.mul_le_mul_right F.e (Nat.succ_le_of_lt hss)
      nlinarith
    · rcases hsg with hh|hh
      · left;nlinarith
      · right;nlinarith
  · intro x hx hidx
    exact (hvτ x hx).trans (hregs x hidx)
  ·
    intro arr hm hs
    have hscope:Scoped canonical (Problem18P34AssemblyMatrixMarker20261003.program ((shape o a b c).1*(shape o a b c).2.1)):=by
      simp [Problem18P34AssemblyMatrixMarker20261003.program,Problem18P34AssemblyMatrixAugmentLoop20261003.program,
      Problem18P34AssemblyMatrixAugmentLoop20261003.body,Problem18P34AssemblyMatrixAugment20261003.row,
      Problem18ClaudeIMPCopy20261001.copyLoop,Problem18ClaudeIMPCopy20261001.copyBody,
      Problem18ClaudeIMPConst20261001.constLoad,Problem18ClaudeIMPConst20261001.constBody,
      field_scoped]
      exact (field_scoped _).copy
    exact (caller_array_preserved hscope ht arr hm hs).trans (harr arr hm)

end
end Mathproof.Problem18P34AssemblyMatrixGatherAugment20261003
end

-- Module 1434/1686: Mathproof.Meta.Problem18P34AssemblyMatrixGatherReady20261003
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace Mathproof.Problem18P34AssemblyMatrixGatherReady20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPresentation20261001
open Problem18IMPTensorGather20261002 Problem18TensorGatherRefinement20261002
open Problem18EncodedTensorSort20261001 Problem18TensorSorting20261001
open Problem18IMPFieldPrimitives20261001 Problem18ClaudeIMPSlots20261001
open Problem18P34AssemblyMatrixAugment20261003
open Problem18P34AssemblyMatrixGatherHeader20261003
noncomputable section

def program (o : Order) (target : Bool) (w : Nat) : Com :=
  .seq (Problem18P34AssemblyMatrixGatherSetup20261003.commands (bindings o target))
    (Problem18P34AssemblyMatrixGatherAugment20261003.program w)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem run {B S a b c sv dv : Nat} (σ : Env)
    (o : Order) (target : Bool) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (A : RectTensor a b c K)
    (hva : σ.vars "a"=a) (hvb : σ.vars "b"=b) (hvc : σ.vars "c"=c)
    (hn : 2*(a*b*c*F.e) < B)
    (htarget : σ.vars savedDest=σ.vars q.WS+sv*F.e)
    (hdest : σ.vars q.WS+sv*F.e+a*b*c*F.e ≤ (σ.arrs canonical.mem).length)
    (hfit : (if target then a*b*c*F.e else 0)+a*b*c*F.e ≤ (σ.arrs memory).length)
    (hsourceWord : (σ.arrs memory).length < B)
    (hsourceValues : ∀x < (σ.arrs memory).length,(σ.arrs memory).getD x 0 < F.p)
    (hmem : ∀x < a*b*c*F.e,
      (σ.arrs memory).getD ((if target then a*b*c*F.e else 0)+x) 0=(tensorCoordinates F A).getD x 0)
    (hv : ValidMemory F B σ) (hs : Slots F canonical q.WS S B σ)
    (hmod : σ.vars canonical.modBase+F.e ≤ σ.vars q.WS+sv*F.e)
    (hwidth : σ.vars q.N=(shape o a b c).1*(shape o a b c).2.1)
    (hcount : σ.vars count=(shape o a b c).2.2)
    (hsrc : σ.vars src=sv) (hdst : σ.vars dst=dv)
    (hcb : (shape o a b c).2.2 < B)
    (hwb : (shape o a b c).1*(shape o a b c).2.1+1 < B)
    (hdf : dv+(shape o a b c).2.2*((shape o a b c).1*(shape o a b c).2.1+1) ≤ S)
    (hsf : sv+(shape o a b c).2.2*((shape o a b c).1*(shape o a b c).2.1) ≤ S)
    (hsep : dv+(shape o a b c).2.2*((shape o a b c).1*(shape o a b c).2.1+1) ≤ sv ∨
      sv+(shape o a b c).2.2*((shape o a b c).1*(shape o a b c).2.1) ≤ dv) :
    ∃τ,Run B (program o target ((shape o a b c).1*(shape o a b c).2.1)) σ τ
      (100+(210*(a*b*c*F.e+1)+(rowCost F ((shape o a b c).1*(shape o a b c).2.1)+8)*(shape o a b c).2.2+10)) ∧
      Slots F canonical q.WS S B τ ∧
      Problem18IMPMatrixMemory20261001.matrix F τ (τ.vars q.WS+dv*F.e) (shape o a b c).2.2
        ((shape o a b c).1*(shape o a b c).2.1+1)=
      (Problem18BoundedKernelGramBridge20260930.augmentedConstantMatrix (tensorEquiv o A)
        (Problem18BoundedComputedPreprocessing20261001.marker (shape o a b c).2.2)).submatrix id
        (Problem18BoundedComputedPreprocessing20261001.augmentedIndex (shape o a b c).1 (shape o a b c).2.1) ∧
      (∀s < S,(s < sv ∨ sv+a*b*c ≤ s) →
        (s < dv ∨ dv+(shape o a b c).2.2*((shape o a b c).1*(shape o a b c).2.1+1) ≤ s) →
        val F canonical q.WS τ s=val F canonical q.WS σ s) ∧
      (∀x,x∉keys → Problem18P34AssemblyMatrixAugmentLoop20261003.Stable x →
        x≠Problem18IMPTensorGather20261002.index → τ.vars x=σ.vars x) ∧
      (∀arr,arr≠canonical.mem → arr≠canonical.scratch → τ.arrs arr=σ.arrs arr) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  let ξ:=state o target a b c F.e (σ.vars q.WS+sv*F.e) σ
  have hh:=Problem18P34AssemblyMatrixGatherHeader20261003.run o target σ hva hvb hvc hs.base.degree htarget
    ha hb hc F.degree_pos hn (by have hm:=hv.memory_word;omega)
  have hvξ:ValidMemory F B ξ:=state_valid F o target a b c F.e _ σ hv
  have hsξ:Slots F canonical q.WS S B ξ:=state_slots F o target a b c F.e _ σ hs
  have hscalar (x : String) (hx : x∉keys):ξ.vars x=σ.vars x:=state_scalar o target a b c F.e _ σ x hx
  have haξ:ξ.arrs=σ.arrs:=(state_arrays o target a b c F.e _ σ).1
  have hparameters:(parameters (if target then a*b*c*F.e else 0) o a b c F.e).bounded B:=
    parameters_bounded o ha hb hc F.degree_pos (by cases target <;> simp <;> omega)
  obtain ⟨τ,hr,hτ,haug,hframe,hvars,harr,hi,ho⟩:=Problem18P34AssemblyMatrixGatherAugment20261003.run F ξ o ha hb hc A
    hh.2.1 hparameters (by omega) hh.2.2.1
    (by rw [hscalar q.WS (by decide)];exact hh.2.2.2)
    (by rw [hscalar q.WS (by decide),haξ];exact hdest)
    (by rw [haξ];exact hfit) (by rw [haξ];exact hsourceWord)
    (by rw [haξ];exact hsourceValues) (by rw [haξ];exact hmem) hvξ hsξ
    (by rw [hscalar canonical.modBase (by decide),hscalar q.WS (by decide)];exact hmod)
    ((hscalar _ (by decide)).trans hwidth) ((hscalar _ (by decide)).trans hcount)
    ((hscalar _ (by decide)).trans hsrc) ((hscalar _ (by decide)).trans hdst)
    hcb hwb hdf hsf hsep
  refine ⟨τ,hh.1.seq hr,hτ,haug,?_,?_,fun arr hm hs=>(harr arr hm hs).trans (congrFun haξ arr),
    hi.trans (state_arrays o target a b c F.e _ σ).2.1,
    ho.trans (state_arrays o target a b c F.e _ σ).2.2⟩
  · intro s hss hg ha
    rw [hframe s hss hg ha]
    unfold val
    rw [hscalar q.WS (by decide)]
    rfl
  · intro x hx hs hi
    exact (hvars x hs hi).trans (hscalar x hx)
end
end Mathproof.Problem18P34AssemblyMatrixGatherReady20261003
end

-- Module 1446/1686: Mathproof.Meta.Problem18P34AssemblyMatrixGramSlots20261003
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
namespace Mathproof.Problem18P34AssemblyMatrixGramSlots20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18ClaudeIMPSlots20261001
open Problem18P34AssemblyMatrixGramSetup20261003 Problem18IMPMatrixMemory20261001
open Problem18P34AssemblyMatrixGram20261003 Problem18P34AssemblyMatrixMemory20261003
variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

/-- Gram computation with decoded-slot framing for all saved input and output
blocks. This is the actual native trace, with the original raw frame discharged. -/
theorem run {B S c m : Nat} (σ : Env) (h : Input F B S c m σ) :
    ∃τ,Run B program σ τ (cost F.e c m) ∧ ValidMemory F B τ ∧ Slots F canonical ws S B τ ∧
      matrix F τ (σ.vars dst) m m=(matrix F σ (σ.vars src) c m).transpose * matrix F σ (σ.vars src) c m ∧
      matrix F τ (σ.vars adj) m c=(matrix F σ (σ.vars src) c m).transpose ∧
      (∀s < S,
        (σ.vars ws+(s+1)*F.e ≤ σ.vars adj ∨ σ.vars adj+F.e*(c*m) ≤ σ.vars ws+s*F.e) →
        (σ.vars ws+(s+1)*F.e ≤ σ.vars dst ∨ σ.vars dst+F.e*(m*m) ≤ σ.vars ws+s*F.e) →
        (σ.vars ws+(s+1)*F.e ≤ σ.vars work ∨ σ.vars work+3*F.e ≤ σ.vars ws+s*F.e) →
        val F canonical ws τ s=val F canonical ws σ s) ∧
      (∀x,x∉scalarWrites program → τ.vars x=σ.vars x) ∧
      (∀arr,(τ.arrs arr).length=(σ.arrs arr).length) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨τ,hr,hv,hs,hgram,htranspose,hframe,hlen,hi,ho⟩:=Problem18P34AssemblyMatrixGram20261003.run F σ h
  refine ⟨τ,hr,hv,hs,hgram,htranspose,?_,(run_frame hr).1,hlen,hi,ho⟩
  intro s hss ha hd hw
  apply val_congr F σ τ ws ((run_frame hr).1 _ (by decide))
  intro i hi
  apply hframe
  · have hf:=h.slots.fit
    have hh:=Nat.mul_le_mul_right F.e (Nat.succ_le_of_lt hss)
    nlinarith
  · rcases ha with ha|ha
    · left;nlinarith
    · right;omega
  · rcases hd with hd|hd
    · left;nlinarith
    · right;omega
  · rcases hw with hw|hw
    · left;nlinarith
    · right;omega
end Mathproof.Problem18P34AssemblyMatrixGramSlots20261003
end

-- Module 1457/1686: Mathproof.Meta.Problem18P34AssemblyMatrixPack20261003
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
namespace Mathproof.Problem18P34AssemblyMatrixPack20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPCopy20261001
open Problem18ClaudeIMPAxpy20261001 Problem18ClaudeFieldMacrosInstancePow20261001
open Problem18ClaudeFieldMacros20261001
abbrev q:=Problem18ConcreteSolverNames20261002.names.q
noncomputable section
def anchor_m1456 : FieldPresentation (ZMod 2) :=
  Classical.choice (Problem18FieldPresentation20260930.exists_fieldPresentation (ZMod 2))

/-- Fixed destinations, dynamic source pointers. This code never contains the long dimension. -/
def program (N x : Nat) : List String → Com
  | []=>.skip
  | r::rs=>.seq (copyLoop (fieldMacros anchor_m1456) q (.lit x) (.var r)) (program N (x+N) rs)

def stepCost {K : Type} [Field K] [Fintype K] (F : FieldPresentation K) (N : Nat) :=
  6+(37+(fieldMacros F).costPoint)*N

variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

theorem run {B S N x : Nat} (rs : List String) (σ : Env)
    (hS : Slots F canonical q.WS S B σ) (hN : σ.vars q.N=N)
    (hx : x < B) (hfit : x+rs.length*N ≤ S)
    (hregs : ∀r∈rs,r∉regNames canonical ∧ r≠q.j)
    (hp : ∀r∈rs,σ.vars r < B ∧ σ.vars r+N ≤ S)
    (hsep : ∀r∈rs,σ.vars r+N ≤ x ∨ x+rs.length*N ≤ σ.vars r) :
    ∃τ,Run B (program N x rs) σ τ (rs.length*stepCost F N+1) ∧
      Slots F canonical q.WS S B τ ∧
      (∀j:Fin rs.length,∀k < N,
        val F canonical q.WS τ (x+j.val*N+k)=val F canonical q.WS σ (σ.vars rs[j]+k)) ∧
      (∀s < S,(s < x ∨ x+rs.length*N ≤ s) →
        val F canonical q.WS τ s=val F canonical q.WS σ s) ∧
      (∀r,r∉regNames canonical → r≠q.j → τ.vars r=σ.vars r) ∧
      (∀a,a≠canonical.mem → a≠canonical.scratch → τ.arrs a=σ.arrs a) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  induction rs generalizing x σ with
  | nil=>
    refine ⟨σ,?_,hS,?_,?_,?_,?_,rfl,rfl⟩
    · simpa [program] using (Run.skip (B:=B) (σ:=σ))
    · intro j;exact Fin.elim0 j
    · intro s hs he; rfl
    · intro r hr hj;rfl
    · intro a ha hs;rfl
  | cons r rs ih=>
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul] at hfit hsep
    have hSB:=hS.slots_word
    have hr:=hregs r (by simp)
    obtain ⟨η,hh,hη,hvalues,hmem,hv,hj,ha,hi,ho⟩:=
      copy_run (fieldMacros F) q Problem18ConcreteSolverNames20261002.names_valid.1 (r::rs)
        hregs (.lit x) (.var r) trivial (by simp [VarsIn]) hS (evalB_lit hx)
        (evalB_var (hp r (by simp)).1) hN (by omega)
        (hp r (by simp)).2 (by
          rcases hsep r (by simp) with h|h
          · exact Or.inr h
          · exact Or.inl (by omega))
    have hpointer:∀s∈rs,η.vars s=σ.vars s:=fun s hs=>hv s
      (hregs s (by simp [hs])).1 (hregs s (by simp [hs])).2
    obtain ⟨τ,ht,hτ,hdata,hext,hvτ,haτ,hiτ,hoτ⟩:=ih (x:=x+N) η hη
      ((hv q.N (by decide) (by decide)).trans hN) (by omega)
      (by omega)
      (fun s hs=>hregs s (by simp [hs]))
      (fun s hs=>by rw [hpointer s hs];exact hp s (by simp [hs]))
      (fun s hs=>by
        rw [hpointer s hs]
        rcases hsep s (by simp [hs]) with h|h
        · exact Or.inl (by omega)
        · exact Or.inr (by omega))
    refine ⟨τ,(hh.seq ht).mono ?_,hτ,?_,?_,?_,?_,hiτ.trans hi,hoτ.trans ho⟩
    · simp only [List.length_cons]
      change copyCost (fieldMacros F) (.lit x) (.var r) N+(rs.length*stepCost F N+1) ≤ _
      apply le_of_eq
      simp only [copyCost,copyStep,Expr.size,stepCost]
      ring
    · intro j k hk
      refine Fin.cases ?_ (fun j=>?_) j
      · change val F canonical q.WS τ (x+0*N+k)=_
        simp only [Nat.zero_mul,Nat.add_zero]
        rw [hext _ (by omega) (Or.inl (by omega))]
        exact hvalues k hk
      · have hentry:=hdata j k hk
        have hjs:rs[j]∈rs:=List.getElem_mem _
        rw [hpointer _ hjs] at hentry
        have hsource:σ.vars rs[j]+k < S:=by have :=(hp rs[j] (by simp [hjs])).2;omega
        have hout:σ.vars rs[j]+k < x ∨ x+N ≤ σ.vars rs[j]+k:=by
          rcases hsep rs[j] (by simp [hjs]) with h|h
          · exact Or.inl (by omega)
          · exact Or.inr (by omega)
        rw [hmem _ hsource hout] at hentry
        simpa [Nat.add_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hentry
    · intro s hs hout
      have hh:s < x+N ∨ x+N+rs.length*N ≤ s:=by
        rcases hout with h|h
        · exact Or.inl (by omega)
        · right;simp only [List.length_cons,Nat.add_mul,Nat.one_mul] at h;omega
      rw [hext s hs hh]
      apply hmem s hs
      rcases hout with h|h
      · exact Or.inl h
      · right;simp only [List.length_cons,Nat.add_mul,Nat.one_mul] at h;omega
    · intro s hs hj;exact (hvτ s hs hj).trans (hv s hs hj)
    · intro a hm hs;exact (haτ a hm hs).trans (ha a hm hs)

end
end Mathproof.Problem18P34AssemblyMatrixPack20261003
end

-- Module 1463/1686: Mathproof.Meta.Problem18P34AssemblyMatrixCost20261003
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
namespace Mathproof.Problem18P34AssemblyMatrixCost20261003
open Problem18AllFormatRoot20260930 Problem18IMPConcreteEliminationBounds20261001
open Problem18ClaudeFieldMacrosInstancePow20261001
open Problem18P34AssemblyMatrixAugment20261003 Problem18ClaudeIMPCopy20261001
open Problem18ClaudeIMPConst20261001 Problem18ClaudeIMPAxpy20261001
open Problem18ComponentParameters20261001 Lax13Proofs.Imp
variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

def gramCoefficient (m : Nat) :=1190+1010*m+150*m*m

theorem gram (c m : Nat) : Problem18P34AssemblyMatrixGram20261003.cost F.e c m ≤
    gramCoefficient m*(c+1)*macroBudget F := by
  have hone:1 ≤ macroBudget F:=by unfold macroBudget;omega
  have he:F.e ≤ macroBudget F:=by unfold macroBudget;omega
  have hsum:10000*(F.e+1)^2+2000*(F.e+1) ≤ macroBudget F:=by unfold macroBudget;omega
  have hi:38+10000*(F.e+1)^2+2000*(F.e+1) ≤ 39*macroBudget F:=by omega
  have ho:2000*(F.e+1)+110 ≤ 111*macroBudget F:=by omega
  have hh:=Nat.mul_le_mul_right c hi
  have hm:=Nat.mul_le_mul_left (m*m) (Nat.add_le_add hh ho)
  have htr:=Nat.mul_le_mul_right (c*m) he
  unfold Problem18P34AssemblyMatrixGram20261003.cost Problem18IMPMatrixProductLoop20261001.cost
  have hb:30+1010*(F.e*(c*m)+1)+
      (m*m*((38+10000*(F.e+1)^2+2000*(F.e+1))*c+2000*(F.e+1)+110)+150) ≤
      (1190+1010*c*m+m*m*(39*c+111))*macroBudget F:=by nlinarith
  apply hb.trans
  unfold gramCoefficient
  have hpos:0 ≤ (1010*m*c+111*m*m*c+1010*m+39*m*m)*macroBudget F:=Nat.zero_le _
  nlinarith

/-- Field cost is isolated in the already certified macro budget. -/
theorem augmentation (w c : Nat) : (rowCost F w+8)*c+10 ≤
    (70+50*w)*(c+1)*macroBudget F := by
  have hone:1 ≤ macroBudget F:=by unfold macroBudget;omega
  have he:F.e ≤ macroBudget F:=by unfold macroBudget;omega
  have hp:(fieldMacros F).costPoint ≤ macroBudget F:=(concrete_costBound F).point
  have hw:=Nat.mul_le_mul_right w hp
  have hr:rowCost F w ≤ (48+50*w)*macroBudget F:=by
    unfold rowCost copyCost copyStep constCost marker rowDest rowSource plus
    simp only [Expr.size]
    nlinarith
  have hh:=Nat.mul_le_mul_right c (show rowCost F w+8 ≤ (56+50*w)*macroBudget F by nlinarith)
  nlinarith

theorem packing (N k : Nat) : k*Problem18P34AssemblyMatrixPack20261003.stepCost F N+1 ≤
    (k*(6+38*N)+1)*macroBudget F := by
  have hone:1 ≤ macroBudget F:=by unfold macroBudget;omega
  have hp:(fieldMacros F).costPoint ≤ macroBudget F:=(concrete_costBound F).point
  have hN:=Nat.mul_le_mul_right N (show 37+(fieldMacros F).costPoint ≤ 38*macroBudget F by omega)
  have hh:Problem18P34AssemblyMatrixPack20261003.stepCost F N ≤ (6+38*N)*macroBudget F:=by
    unfold Problem18P34AssemblyMatrixPack20261003.stepCost;nlinarith
  have hk:=Nat.mul_le_mul_left k hh
  nlinarith

variable [DecidableEq K]
theorem compression (d c : Nat) : Problem18P34AssemblyMatrixCompress20261003.cost F d c ≤
    (14+38*boxSize 1 d+Problem18P34Frontend20261003Compress.coefficient d)*(c+1)*macroBudget F := by
  have hone:1 ≤ macroBudget F:=by unfold macroBudget;omega
  have hp:(fieldMacros F).costPoint ≤ macroBudget F:=(concrete_costBound F).point
  have hN:=Nat.mul_le_mul_right (c*boxSize 1 d) (show 37+(fieldMacros F).costPoint ≤ 38*macroBudget F by omega)
  unfold Problem18P34AssemblyMatrixCompress20261003.cost copyCost copyStep
  simp only [Expr.size]
  nlinarith
end Mathproof.Problem18P34AssemblyMatrixCost20261003
end

-- Module 1468/1686: Mathproof.Meta.Problem18P34AssemblyMatrixUnitGatherReady20261003
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace Mathproof.Problem18P34AssemblyMatrixUnitGatherReady20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPresentation20261001
open Problem18IMPTensorGather20261002 Problem18TensorGatherRefinement20261002
open Problem18EncodedTensorSort20261001 Problem18TensorSorting20261001
open Problem18IMPFieldPrimitives20261001 Problem18ClaudeIMPSlots20261001
open Problem18P34AssemblyMatrixGatherHeader20261003
open Problem18ConcreteSolverNames20261002
noncomputable section

def program (o : Order) (target : Bool) : Com :=
  .seq (Problem18P34AssemblyMatrixGatherSetup20261003.commands (bindings o target))
    Problem18IMPTensorGatherStore20261002.routine

variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

theorem run {B S a b c dv : Nat} (σ : Env)
    (o : Order) (target : Bool) (ha : 0<a) (hb : 0<b) (hc : 0<c) (A : RectTensor a b c K)
    (hva : σ.vars "a"=a) (hvb : σ.vars "b"=b) (hvc : σ.vars "c"=c)
    (hn : 2*(a*b*c*F.e)<B)
    (htarget : σ.vars savedDest=σ.vars names.q.WS+dv*F.e)
    (hdf : dv+a*b*c ≤ S)
    (hfit : (if target then a*b*c*F.e else 0)+a*b*c*F.e ≤ (σ.arrs memory).length)
    (hsourceWord : (σ.arrs memory).length<B)
    (hsourceValues : ∀x<(σ.arrs memory).length,(σ.arrs memory).getD x 0<F.p)
    (hmem : ∀x<a*b*c*F.e,(σ.arrs memory).getD ((if target then a*b*c*F.e else 0)+x) 0=
      (tensorCoordinates F A).getD x 0)
    (hv : ValidMemory F B σ) (hs : Slots F canonical names.q.WS S B σ)
    (hmod : σ.vars canonical.modBase+F.e ≤ σ.vars names.q.WS+dv*F.e) :
    ∃τ,Run B (program o target) σ τ (100+210*(a*b*c*F.e+1)) ∧
      ValidMemory F B τ ∧ Slots F canonical names.q.WS S B τ ∧
      Problem18IMPMatrixMemory20261001.matrix F τ (τ.vars names.q.WS+dv*F.e)
        (shape o a b c).2.2 ((shape o a b c).1*(shape o a b c).2.1)=
          (tensorEquiv o A).submatrix id finProdFinEquiv.symm ∧
      (∀j<S,(j<dv ∨ dv+a*b*c ≤ j) → val F canonical names.q.WS τ j=val F canonical names.q.WS σ j) ∧
      (∀x,x∉keys → x≠index → τ.vars x=σ.vars x) ∧
      (∀arr,arr≠canonical.mem → τ.arrs arr=σ.arrs arr) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hdest:σ.vars names.q.WS+dv*F.e+a*b*c*F.e ≤ (σ.arrs canonical.mem).length:=by
    have hm:=Nat.mul_le_mul_right F.e hdf;have :=hs.fit;nlinarith
  let ξ:=state o target a b c F.e (σ.vars names.q.WS+dv*F.e) σ
  have hh:=Problem18P34AssemblyMatrixGatherHeader20261003.run o target σ hva hvb hvc hs.base.degree htarget
    ha hb hc F.degree_pos hn (by have :=hv.memory_word;omega)
  have hvξ:ValidMemory F B ξ:=state_valid F o target a b c F.e _ σ hv
  have hsξ:Slots F canonical names.q.WS S B ξ:=state_slots F o target a b c F.e _ σ hs
  have hx (x:String) (hx:x∉keys):ξ.vars x=σ.vars x:=state_scalar o target a b c F.e _ σ x hx
  have harr:ξ.arrs=σ.arrs:=(state_arrays o target a b c F.e _ σ).1
  have hparameters:(parameters (if target then a*b*c*F.e else 0) o a b c F.e).bounded B:=
    parameters_bounded o ha hb hc F.degree_pos (by cases target <;> simp <;> omega)
  obtain ⟨τ,hr,hvτ,hsτ,hmat,hframe,hvars,harrays,hi,ho⟩:=Problem18P34AssemblyMatrixGatherSemantic20261003.run
    F ξ (if target then a*b*c*F.e else 0) (σ.vars names.q.WS+dv*F.e) o ha hb hc A
    hh.2.1 hparameters (by omega) hh.2.2.1 hh.2.2.2
    (by rw [harr];exact hdest) (by rw [harr];exact hfit) (by rw [harr];exact hsourceWord)
    (by rw [harr];exact hsourceValues) (by rw [harr];exact hmem) hvξ hsξ (by decide)
    (Or.inr (by rw [hx canonical.modBase (by decide)];exact hmod))
  have hws:τ.vars names.q.WS=σ.vars names.q.WS:=
    (hvars _ (by decide)).trans (hx _ (by decide))
  refine ⟨τ,hh.1.seq hr,hvτ,hsτ,?_,?_,?_,?_,
    hi.trans (state_arrays o target a b c F.e _ σ).2.1,
    ho.trans (state_arrays o target a b c F.e _ σ).2.2⟩
  · rw [hws];exact hmat
  · intro j hj hsep
    apply Problem18P34AssemblyMatrixMemory20261003.val_congr F σ τ names.q.WS hws
    intro i hi
    have hh:=hframe (σ.vars names.q.WS+j*F.e+i) (by
      rw [harr];have hm:=Nat.mul_le_mul_right F.e (Nat.succ_le_of_lt hj);have :=hs.fit;nlinarith) (by
      rcases hsep with hsep|hsep
      · left;have hm:=Nat.mul_le_mul_right F.e (Nat.succ_le_of_lt hsep);nlinarith
      · right;have hm:=Nat.mul_le_mul_right F.e hsep;nlinarith)
    simpa only [harr] using hh
  · intro x hk hi
    exact (hvars x hi).trans (hx x hk)
  · intro arr hm
    exact (harrays arr hm).trans (congrFun harr arr)
end
end Mathproof.Problem18P34AssemblyMatrixUnitGatherReady20261003
end

-- Module 1482/1686: Mathproof.Meta.Problem18P34Frontend20261003Coordinates
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
namespace Mathproof.Problem18P34Frontend20261003Coordinates
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldCircuit20261001
open Problem18IMPFixedCoordinates20261001 Problem18UnitaryRootField20260930
open Problem18ExplicitFixedCoordinates20261001 Problem18IMPFieldPresentation20261001
variable {K : Type} [Field K] [Fintype K]

/-- Numeric layout for a runtime input cell, eight reusable scratch cells, and
an output pair. No abstract coordinate-layout hypothesis is left to the caller. -/
theorem layout (F : FieldPresentation K) {B : Nat} (σ : Env)
    (h : ValidMemory F B σ)
    (hm : σ.vars canonical.modBase=0)
    (ha : F.e ≤ σ.vars canonical.aBase)
    (haw : σ.vars canonical.aBase+F.e ≤ σ.vars coordinateNames.workBase)
    (hwo : σ.vars coordinateNames.workBase+8*F.e ≤ σ.vars canonical.outBase)
    (hof : σ.vars canonical.outBase+2*F.e ≤ (σ.arrs canonical.mem).length) :
    Layout F (coordinateLocations coordinateNames) (preparedState σ) := by
  have hp:=F.degree_pos
  have he:σ.vars "P18.e"=F.e:=h.degree
  change σ.vars "P18.modBase"=0 at hm
  change F.e ≤ σ.vars "P18.aBase" at ha
  change σ.vars "P18.aBase"+F.e ≤ σ.vars "P18.workBase" at haw
  change σ.vars "P18.workBase"+8*F.e ≤ σ.vars "P18.outBase" at hwo
  change σ.vars "P18.outBase"+2*F.e ≤ (σ.arrs "P18.mem").length at hof
  refine ⟨coordinateLocations_safe,?_,?_,?_⟩
  · intro i
    fin_cases i <;>
      simp [Fits,coordinateLocations,Location.address,preparedState,savedState,
        coordinateNames,canonical,he] <;> omega
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [Problem18IMPFieldPrimitives20261001.Disjoint,coordinateLocations,Location.address,
        preparedState,savedState,coordinateNames,canonical,he] at hij ⊢ <;> omega
  · intro i
    fin_cases i <;>
      simp [Problem18IMPFieldPrimitives20261001.Disjoint,coordinateLocations,Location.address,
        preparedState,savedState,coordinateNames,canonical,he,hm] <;> omega

theorem run (F : FieldPresentation K) {q B : Nat} (d : UnitaryFieldData (K:=K) q)
    (σ : Env) (h : ValidMemory F B σ)
    (hm : σ.vars canonical.modBase=0)
    (ha : F.e ≤ σ.vars canonical.aBase)
    (haw : σ.vars canonical.aBase+F.e ≤ σ.vars coordinateNames.workBase)
    (hwo : σ.vars coordinateNames.workBase+8*F.e ≤ σ.vars canonical.outBase)
    (hof : σ.vars canonical.outBase+2*F.e ≤ (σ.arrs canonical.mem).length)
    (hb : σ.vars canonical.bBase<B) (hq : σ.vars canonical.exp=q) (hqB : q<B) :
    ∃τ,Run B coordinateRoutine σ τ (coordinateCost F q) ∧ ValidMemory F B τ ∧
      (decode F (slice F τ canonical (σ.vars canonical.outBase)),
       decode F (slice F τ canonical (σ.vars canonical.outBase+F.e)))=
        (((rootCoordinates F d (decode F (slice F σ canonical (σ.vars canonical.aBase)))).1:K),
         ((rootCoordinates F d (decode F (slice F σ canonical (σ.vars canonical.aBase)))).2:K)) ∧
      (∀j<(σ.arrs canonical.mem).length,
        (j<σ.vars coordinateNames.workBase ∨ σ.vars coordinateNames.workBase+8*F.e ≤ j) →
        (j<σ.vars canonical.outBase ∨ σ.vars canonical.outBase+2*F.e ≤ j) →
        (τ.arrs canonical.mem).getD j 0=(σ.arrs canonical.mem).getD j 0) ∧
      CoordinatePreserves σ τ := by
  obtain ⟨τ,hr,hv,hcoords,hargs,hframe,hinput,hpres⟩:=coordinateRoutine_correct F d σ h
    (layout F σ h hm ha haw hwo hof) (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl
      · have hh:=h.memory_word;omega
      · exact hb
      · exact (Nat.le_add_right _ _).trans_lt (hof.trans_lt h.memory_word)) hq hqB
  exact ⟨τ,hr,hv,hcoords,coordinate_mem_preserved F σ τ h hframe hinput,hpres⟩

end Mathproof.Problem18P34Frontend20261003Coordinates
end

-- Module 1483/1686: Mathproof.Meta.Problem18P34Frontend20261003CoordinateStep
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Mathproof.Problem18P34Frontend20261003CoordinateStep
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldCircuit20261001
open Problem18IMPFixedCoordinates20261001 Problem18UnitaryRootField20260930
open Problem18ExplicitFixedCoordinates20261001 Problem18IMPFieldPresentation20261001
open Problem18IMPFieldCalls20261001
variable {K : Type} [Field K] [Fintype K]

def source : String := "P34.coordinates.source"
def target : String := "P34.coordinates.target"
def input (i : Nat) : Location := ⟨source,i⟩
def output (i : Nat) : Location := ⟨target,2*i⟩
def program (i : Nat) : Com := call canonical (input i).expr (.lit 0) (output i).expr coordinateRoutine

def Protected (x : String) : Prop := x∉coordinateClobbers ∧
  x≠canonical.aBase ∧ x≠canonical.bBase ∧ x≠canonical.outBase

def Frame (σ τ : Env) : Prop := (∀x,Protected x → τ.vars x=σ.vars x) ∧
  (∀arr,arr≠canonical.mem → arr≠canonical.scratch → τ.arrs arr=σ.arrs arr) ∧
  (∀arr,(τ.arrs arr).length=(σ.arrs arr).length) ∧ τ.inp=σ.inp ∧ τ.out=σ.out

theorem run (F : FieldPresentation K) {q B N i : Nat} (d : UnitaryFieldData (K:=K) q)
    (σ : Env) (h : ValidMemory F B σ) (hi : i<N)
    (hm : σ.vars canonical.modBase=0)
    (ha : F.e ≤ σ.vars source)
    (haw : σ.vars source+N*F.e ≤ σ.vars coordinateNames.workBase)
    (hwo : σ.vars coordinateNames.workBase+8*F.e ≤ σ.vars target)
    (hof : σ.vars target+(2*N)*F.e ≤ (σ.arrs canonical.mem).length)
    (hq : σ.vars canonical.exp=q) (hqB : q<B) :
    ∃τ,Run B (program i) σ τ (coordinateCost F q+20) ∧ ValidMemory F B τ ∧
      (decode F (slice F τ canonical (σ.vars target+(2*i)*F.e)),
       decode F (slice F τ canonical (σ.vars target+(2*i+1)*F.e)))=
        (((rootCoordinates F d (decode F (slice F σ canonical (σ.vars source+i*F.e)))).1:K),
         ((rootCoordinates F d (decode F (slice F σ canonical (σ.vars source+i*F.e)))).2:K)) ∧
      (∀j<(σ.arrs canonical.mem).length,
        (j<σ.vars coordinateNames.workBase ∨ σ.vars coordinateNames.workBase+8*F.e ≤ j) →
        (j<σ.vars target+(2*i)*F.e ∨ σ.vars target+(2*i+2)*F.e ≤ j) →
        (τ.arrs canonical.mem).getD j 0=(σ.arrs canonical.mem).getD j 0) ∧ Frame σ τ := by
  let av:=σ.vars source+i*F.e
  let ov:=σ.vars target+(2*i)*F.e
  let ξ:=arguments canonical σ av 0 ov
  have hs:av+F.e ≤ σ.vars coordinateNames.workBase:=by dsimp [av];nlinarith [Nat.mul_le_mul_right F.e (show i+1 ≤ N by omega)]
  have ho:ov+2*F.e ≤ (σ.arrs canonical.mem).length:=by dsimp [ov];nlinarith [Nat.mul_le_mul_right F.e (show 2*i+2 ≤ 2*N by omega)]
  have hav:(input i).expr.evalB B σ=some av := by
    simpa [input,Location.address,av,h.degree] using (input i).eval h (by
      change σ.vars source+i*σ.vars canonical.e+F.e ≤ (σ.arrs canonical.mem).length
      rw [h.degree]
      dsimp [av] at hs
      omega)
  have hov:(output i).expr.evalB B σ=some ov := by
    simpa [output,Location.address,ov,h.degree] using (output i).eval h (by
      change σ.vars target+(2*i)*σ.vars canonical.e+F.e ≤ (σ.arrs canonical.mem).length
      rw [h.degree]
      dsimp [ov] at ho
      omega)
  obtain ⟨τ,hr,hv,hcoords,hmem,hpres⟩:=Problem18P34Frontend20261003Coordinates.run F d ξ
    (validMemory_arguments h av 0 ov)
    (by simpa [ξ,arguments,canonical] using hm)
    (by simp only [ξ,arguments];simp [canonical];dsimp [av];omega)
    (by simpa [ξ,arguments,canonical,coordinateNames] using hs)
    (by change σ.vars coordinateNames.workBase+8*F.e ≤ ov;dsimp [ov];omega)
    (by simpa [ξ,arguments,canonical] using ho)
    (by simp [ξ,arguments,canonical];have hh:=h.memory_word;omega)
    (by simpa [ξ,arguments,canonical] using hq) hqB
  have hcall:=call_run canonical (input i).expr (.lit 0) (output i).expr coordinateRoutine hav
    (evalB_lit (show 0<B by omega)) (by
      simpa [Location.expr,Expr.evalB,canonical,output,target] using hov) hr
  refine ⟨τ,hcall.mono (by simp [Location.expr,input,output,Expr.size];omega),hv,?_,?_,?_⟩
  · have hslice (v : Nat):slice F ξ canonical v=slice F σ canonical v:=rfl
    simp only [hslice] at hcoords
    simpa [ξ,arguments,canonical,av,ov,Nat.add_mul,Nat.add_assoc] using hcoords
  · intro j hj hw hout
    apply hmem j hj
    · simpa [ξ,arguments,coordinateNames,canonical] using hw
    · simpa [ξ,arguments,canonical,ov,Nat.add_mul,Nat.add_assoc] using hout
  · refine ⟨?_,hpres.2⟩
    intro x hx
    rw [hpres.1 x hx.1]
    exact arguments_vars canonical σ av 0 ov x hx.2.1 hx.2.2.1 hx.2.2.2
end Mathproof.Problem18P34Frontend20261003CoordinateStep
end

-- Module 1484/1686: Mathproof.Meta.Problem18P34Frontend20261003CoordinateLoop
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
namespace Mathproof.Problem18P34Frontend20261003CoordinateLoop
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFixedCoordinates20261001
open Problem18UnitaryRootField20260930 Problem18ExplicitFixedCoordinates20261001
open Problem18IMPFieldPresentation20261001 Problem18P34Frontend20261003CoordinateStep
variable {K : Type} [Field K] [Fintype K]

def program : Nat → Com
  | 0=>.skip
  | k+1=>.seq (program k) (Problem18P34Frontend20261003CoordinateStep.program k)

theorem run (F : FieldPresentation K) {q B N : Nat} (d : UnitaryFieldData (K:=K) q)
    (σ : Env) (h : ValidMemory F B σ)
    (hm : σ.vars canonical.modBase=0)
    (ha : F.e ≤ σ.vars source)
    (haw : σ.vars source+N*F.e ≤ σ.vars coordinateNames.workBase)
    (hwo : σ.vars coordinateNames.workBase+8*F.e ≤ σ.vars target)
    (hof : σ.vars target+(2*N)*F.e ≤ (σ.arrs canonical.mem).length)
    (hq : σ.vars canonical.exp=q) (hqB : q<B) (k : Nat) (hk : k ≤ N) :
    ∃τ,Run B (program k) σ τ (k*(coordinateCost F q+20)+1) ∧ ValidMemory F B τ ∧
      (∀i<k,(decode F (slice F τ canonical (σ.vars target+(2*i)*F.e)),
        decode F (slice F τ canonical (σ.vars target+(2*i+1)*F.e)))=
        (((rootCoordinates F d (decode F (slice F σ canonical (σ.vars source+i*F.e)))).1:K),
         ((rootCoordinates F d (decode F (slice F σ canonical (σ.vars source+i*F.e)))).2:K))) ∧
      (∀j<(σ.arrs canonical.mem).length,
        (j<σ.vars coordinateNames.workBase ∨ σ.vars coordinateNames.workBase+8*F.e ≤ j) →
        (j<σ.vars target ∨ σ.vars target+(2*k)*F.e ≤ j) →
        (τ.arrs canonical.mem).getD j 0=(σ.arrs canonical.mem).getD j 0) ∧ Frame σ τ := by
  induction k with
  | zero=>
    refine ⟨σ,?_,h,?_,?_,?_,?_,?_,rfl,rfl⟩
    · simpa only [program,Nat.zero_mul,Nat.zero_add] using (Run.skip (B:=B) (σ:=σ))
    · intro i hi;omega
    · intros;rfl
    · intros;rfl
    · intros;rfl
    · intros;rfl
  | succ k ih=>
    obtain ⟨ξ,hr,hv,hvals,hmem,hframe⟩:=ih (by omega)
    have hsrc:ξ.vars source=σ.vars source:=hframe.1 _ (by unfold Protected;decide)
    have hdst:ξ.vars target=σ.vars target:=hframe.1 _ (by unfold Protected;decide)
    have hwork:ξ.vars coordinateNames.workBase=σ.vars coordinateNames.workBase:=hframe.1 _ (by unfold Protected;decide)
    have hmod:ξ.vars canonical.modBase=σ.vars canonical.modBase:=hframe.1 _ (by unfold Protected;decide)
    have hexp:ξ.vars canonical.exp=σ.vars canonical.exp:=hframe.1 _ (by unfold Protected;decide)
    have hlen:=(hframe.2.2.1 canonical.mem)
    obtain ⟨τ,ht,hvτ,hpair,hmemτ,hframeτ⟩:=Problem18P34Frontend20261003CoordinateStep.run F d ξ hv
      (show k<N by omega) (hmod.trans hm) (hsrc ▸ ha) (by rw [hsrc,hwork];exact haw)
      (by rw [hwork,hdst];exact hwo) (by rw [hdst,hlen];exact hof) (hexp.trans hq) hqB
    rw [hsrc,hdst] at hpair
    have input_same:slice F ξ canonical (σ.vars source+k*F.e)=slice F σ canonical (σ.vars source+k*F.e) := by
      funext r
      have hj:=r.isLt
      have hp:=F.degree_pos
      have hmul:=Nat.mul_le_mul_right F.e (show k+1 ≤ N by omega)
      simp only [Nat.add_mul,Nat.one_mul] at hmul
      exact hmem _ (by omega) (Or.inl (by omega)) (Or.inl (by omega))
    rw [input_same] at hpair
    refine ⟨τ,(hr.seq ht).mono (by simp only [Nat.add_mul,Nat.one_mul];omega),hvτ,?_,?_,?_,?_,?_,?_,?_⟩
    · intro i hi
      by_cases hik:i=k
      · simpa [hik] using hpair
      · have hiold:i<k:=by omega
        have hold (j : Nat) (hj : j=2*i ∨ j=2*i+1):
            slice F τ canonical (σ.vars target+j*F.e)=slice F ξ canonical (σ.vars target+j*F.e) := by
          funext r
          have hr:=r.isLt
          have hp:=F.degree_pos
          have hm1:=Nat.mul_le_mul_right F.e (show 2*i+2 ≤ 2*k by omega)
          have hm2:=Nat.mul_le_mul_right F.e (show 2*k ≤ 2*N by omega)
          simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at hm1
          apply hmemτ _
          · rw [hlen];rcases hj with rfl|rfl <;> (try simp only [Nat.add_mul,Nat.one_mul]) <;> omega
          · rw [hwork];right;rcases hj with rfl|rfl <;> (try simp only [Nat.add_mul,Nat.one_mul]) <;> omega
          · rw [hdst];left;rcases hj with rfl|rfl <;> (try simp only [Nat.add_mul,Nat.one_mul]) <;> omega
        rw [hold _ (Or.inl rfl),hold _ (Or.inr rfl)]
        exact hvals i hiold
    · intro j hj hw hout
      apply (hmemτ j (hlen ▸ hj) (by simpa [hwork] using hw) ?_).trans
        (hmem j hj hw ?_)
      · rw [hdst]
        rcases hout with hlt|hge
        · left;omega
        · right;simpa [Nat.mul_add,Nat.add_mul,Nat.add_assoc] using hge
      · rcases hout with hlt|hge
        · exact Or.inl hlt
        · right
          have hmul:=Nat.mul_le_mul_right F.e (show 2*k ≤ 2*(k+1) by omega)
          omega
    · intro x hx;exact (hframeτ.1 x hx).trans (hframe.1 x hx)
    · intro arr hm hs;exact (hframeτ.2.1 arr hm hs).trans (hframe.2.1 arr hm hs)
    · intro arr;exact (hframeτ.2.2.1 arr).trans (hframe.2.2.1 arr)
    · exact hframeτ.2.2.2.1.trans hframe.2.2.2.1
    · exact hframeτ.2.2.2.2.trans hframe.2.2.2.2
end Mathproof.Problem18P34Frontend20261003CoordinateLoop
end

-- Module 1485/1686: Mathproof.Meta.Problem18P34Frontend20261003CoordinateSlots
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Mathproof.Problem18P34Frontend20261003CoordinateSlots
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFixedCoordinates20261001
open Problem18UnitaryRootField20260930 Problem18ExplicitFixedCoordinates20261001
open Problem18IMPFieldPresentation20261001 Problem18P34Frontend20261003CoordinateStep
open Problem18ClaudeIMPSlots20261001 Problem18ConcreteSolverNames20261002
variable {K : Type} [Field K] [Fintype K]

theorem run (F : FieldPresentation K) {q B S N : Nat} (d : UnitaryFieldData (K:=K) q)
    (s w o : Nat) (σ : Env) (hv : ValidMemory F B σ)
    (hs : Slots F canonical names.q.WS S B σ)
    (hm : σ.vars canonical.modBase=0) (hbase : F.e ≤ σ.vars names.q.WS)
    (hsrc : σ.vars source=σ.vars names.q.WS+s*F.e)
    (hwork : σ.vars coordinateNames.workBase=σ.vars names.q.WS+w*F.e)
    (hdst : σ.vars target=σ.vars names.q.WS+o*F.e)
    (hsw : s+N ≤ w) (hwo : w+8 ≤ o) (ho : o+2*N ≤ S)
    (hq : σ.vars canonical.exp=q) (hqB : q<B) :
    ∃τ,Run B (Problem18P34Frontend20261003CoordinateLoop.program N) σ τ
        (N*(coordinateCost F q+20)+1) ∧
      ValidMemory F B τ ∧ Slots F canonical names.q.WS S B τ ∧
      (∀i:Fin N,
        (val F canonical names.q.WS τ (o+2*i.val),val F canonical names.q.WS τ (o+2*i.val+1))=
        (((rootCoordinates F d (val F canonical names.q.WS σ (s+i.val))).1:K),
         ((rootCoordinates F d (val F canonical names.q.WS σ (s+i.val))).2:K))) ∧
      (∀j<S,(j<w ∨ w+8 ≤ j) → (j<o ∨ o+2*N ≤ j) →
        val F canonical names.q.WS τ j=val F canonical names.q.WS σ j) ∧ Frame σ τ := by
  have hswm:=Nat.mul_le_mul_right F.e hsw
  have hwom:=Nat.mul_le_mul_right F.e hwo
  have hom:=Nat.mul_le_mul_right F.e ho
  obtain ⟨τ,hr,hτ,hvals,hmem,hfr⟩:=Problem18P34Frontend20261003CoordinateLoop.run F d σ hv hm
    (by rw [hsrc];omega) (by rw [hsrc,hwork];nlinarith)
    (by rw [hwork,hdst];nlinarith) (by rw [hdst];have :=hs.fit;nlinarith) hq hqB N le_rfl
  have hws:τ.vars names.q.WS=σ.vars names.q.WS:=hfr.1 _ (by unfold Protected;decide)
  have hmod:τ.vars canonical.modBase=σ.vars canonical.modBase:=hfr.1 _ (by unfold Protected;decide)
  have hexp:τ.vars canonical.exp=σ.vars canonical.exp:=hfr.1 _ (by unfold Protected;decide)
  have hb:Base F canonical B τ:=by
    refine ⟨hs.base.names,hτ.degree,hτ.prime,hτ.arithmetic_word,hτ.inverse_word,hτ.memory_word,
      hτ.scratch_word,?_,?_,hτ.modulus_value,?_,hs.base.priv⟩
    · rw [hfr.2.2.1];exact hs.base.scratch_fit
    · rw [hmod,hfr.2.2.1];exact hs.base.modulus_fit
    · rw [hexp];exact hs.base.exp_word
  have hsτ:Slots F canonical names.q.WS S B τ:=by
    apply Problem18IMPSlotsMemory20261001.slots_of_valid F hτ hb hs.ws_reg
    · rw [hws,hfr.2.2.1];exact hs.fit
    · rw [hws,hmod];exact hs.modulus_apart
    · exact hs.slots_word
  refine ⟨τ,hr,hτ,hsτ,?_,?_,hfr⟩
  · intro i
    have hh:=hvals i.val i.isLt
    simpa only [val,hws,hsrc,hdst,Nat.add_mul,Nat.one_mul,Nat.add_assoc] using hh
  · intro j hj hw hout
    apply Problem18P34AssemblyMatrixMemory20261003.val_congr F σ τ names.q.WS hws
    intro i hi
    apply hmem
    · have hjm:=Nat.mul_le_mul_right F.e (Nat.succ_le_of_lt hj)
      have :=hs.fit;nlinarith
    · rw [hwork]
      rcases hw with hw|hw
      · left;have hwm:=Nat.mul_le_mul_right F.e (Nat.succ_le_of_lt hw);nlinarith
      · right;have hwm:=Nat.mul_le_mul_right F.e hw;nlinarith
    · rw [hdst]
      rcases hout with hout|hout
      · left;have hom:=Nat.mul_le_mul_right F.e (Nat.succ_le_of_lt hout);nlinarith
      · right;have hom:=Nat.mul_le_mul_right F.e hout;nlinarith
end Mathproof.Problem18P34Frontend20261003CoordinateSlots
end

-- Module 1486/1686: Mathproof.Meta.Problem18P34Frontend20261003CoordinateHeader
section
namespace Mathproof.Problem18P34Frontend20261003CoordinateHeader
open Problem18AllFormatRoot20260930 Problem18UnitaryRootField20260930
open Problem18ExplicitFixedCoordinates20261001 Problem18RootQuadraticBasis20261001
open Meta.Problem18BoundedQuadraticCoordinates20260930
variable {K : Type} [Field K] [Fintype K]

/-- Both runtime header coefficients come from one already implemented
coordinate conversion, applied to the square of the presentation generator. -/
theorem generator_square (F : FieldPresentation K) {q : Nat}
    (d : UnitaryFieldData (K:=K) q) :
    rootCoordinates F d (F.generator^2)=(rootNegNorm F d,rootTrace F d) := by
  apply (basisEval_bijective (rootBasis F d)).1
  rw [root_coordinates_basisEval,basisEval_eq (rootBasis F d) F.generator
    (rootBasis_zero F d) (rootBasis_one F d)]
  simpa only [add_comm] using generator_quadratic F d
end Mathproof.Problem18P34Frontend20261003CoordinateHeader
end

-- Module 1489/1686: Mathproof.Meta.Problem18P34Frontend20261003Reindex
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace Mathproof.Problem18P34Frontend20261003Reindex
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudePolyExprCom20261001
open Problem18ClaudeIMPClauseLoad20261001 Problem18ClaudeFieldMacrosInstancePow20261001
open Problem18ConcreteSolverNames20261002 Problem18ConcreteClauseCost20261002
open Problem18IMPConcreteEliminationBounds20261001 Problem18BoundedEncoding20260930
open Problem18ClaudeCodeCongruence20261001
open Problem18ClaudeIMPAxpy20261001 Problem18SpecializationSafeElimination20261001
noncomputable section
variable {K : Type} [Field K] [Fintype K] {p n : Nat}

def source : String := "P34.coordinates.pairsSlot"
def ci : String := "P34.coordinates.copyConstant"
def exprs (f : Fin n→Fin p) : List (PolyExpr (Fin p) Int) :=List.ofFn (fun i=>.var (f i))
def program (F : FieldPresentation K) (f : Fin n→Fin p) (o : Nat) : Com :=
  polyVecCom (fieldMacros F) names.q ci (.var source) (.lit 0) (.lit o) (exprs f)
def coefficient (f : Fin n→Fin p) (o : Nat) : Nat :=
  vecCoefficient (.var source) (.lit 0) (.lit o) (exprs f)

theorem uniform {J : Type} [Field J] [Fintype J]
    (F : FieldPresentation K) (G : FieldPresentation J) (f : Fin n→Fin p) (o : Nat) :
    program F f o=program G f o :=
  polyVecCom_congr (fieldMacros_codeEq F G) names.q ci _ _ _ _

/-- Execute an arbitrary fixed permutation/projection of a runtime coefficient
bank. In particular this converts interleaved coordinate pairs to the solver ABI. -/
theorem run (F : FieldPresentation K) (f : Fin n→Fin p) (o S B : Nat) (σ : Env)
    (h : Slots F canonical names.q.WS S B σ)
    (hx : σ.vars source+p ≤ S) (ho : o+n ≤ S) (hxB : σ.vars source<B) (hoB : o<B)
    (hsep : ∀i<p,∀j<n,σ.vars source+i≠o+j) :
    ∃τ,Run B (program F f o) σ τ (macroBudget F*coefficient f o) ∧
      Slots F canonical names.q.WS S B τ ∧
      (∀i:Fin n,val F canonical names.q.WS τ (o+i.val)=
        val F canonical names.q.WS σ (σ.vars source+(f i).val)) ∧
      (∀s<S,(s<o ∨ o+n ≤ s) → val F canonical names.q.WS τ s=val F canonical names.q.WS σ s) ∧
      (∀v,v∉regNames canonical → v≠ci → τ.vars v=σ.vars v) ∧
      (∀arr,arr≠canonical.mem → arr≠canonical.scratch → τ.arrs arr=σ.arrs arr) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hB:0<B:=by have :=h.slots_word;omega
  obtain ⟨τ,hr,hs,hvals,hframe,hvars,harr,hi,hout⟩:=polyVec_run (fieldMacros F) names.q ci
    (by decide) (by decide) (.var source) (.lit 0) [source] (by
      intro x hx
      have he : x=source := by simpa using hx
      subst x
      constructor <;> decide)
    (by simp [VarsIn]) trivial (D:=0) hx (by omega) (by intros;omega)
    (exprs f) (.lit o) o σ trivial h (evalB_var hxB) (evalB_lit hoB) (evalB_lit hB)
    (by simpa [exprs] using ho) (by simpa [exprs] using hsep) (by intros;omega) (by
      intro e he
      obtain ⟨i,rfl⟩:=List.mem_ofFn.mp he
      simp [polyDepth,constBound,hB])
  refine ⟨τ,hr.mono (vector_cost F _ _ _ _),hs,?_,?_,hvars,harr,hi,hout⟩
  · intro i
    have hh:=hvals i.val (by simpa [exprs] using i.isLt)
    simpa [exprs,interpret] using hh
  · intro s hs ho'
    exact hframe s hs (by simpa [exprs] using ho') (Or.inr (by omega))
end
end Mathproof.Problem18P34Frontend20261003Reindex
end

-- Module 1491/1686: Mathproof.Meta.Problem18P34Frontend20261003GeneratorSquare
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Mathproof.Problem18P34Frontend20261003GeneratorSquare
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldCircuit20261001
open Problem18IMPFixedCoordinates20261001 Problem18UnitaryRootField20260930
open Problem18IMPFieldPresentation20261001 Problem18IMPFieldCalls20261001
open Problem18IMPFieldMultiplication20261001
open Problem18IMPFieldAddition20261001 Problem18P34Frontend20261003CoordinateStep
variable {K : Type} [Field K] [Fintype K]

def locations (i : Fin 2) : Location := if i=0 then ⟨coordinateNames.workBase,0⟩ else ⟨source,0⟩
def instructions : List (Instruction (Fin 2)) := [⟨.multiply,0,0,1⟩]
def gen : Com := call canonical (.var coordinateNames.workBase) (.var coordinateNames.workBase)
  (.var coordinateNames.workBase) (storeLoop (finishNames canonical) (generatorExpr canonical))
def program : Com := .seq gen (programCode locations instructions)

theorem run (F : FieldPresentation K) {q B : Nat} (d : UnitaryFieldData (K:=K) q)
    (σ : Env) (h : ValidMemory F B σ) (hm : σ.vars canonical.modBase=0)
    (ha : F.e ≤ σ.vars source)
    (haw : σ.vars source+F.e ≤ σ.vars coordinateNames.workBase)
    (hwf : σ.vars coordinateNames.workBase+F.e ≤ (σ.arrs canonical.mem).length)
    (hq : σ.vars canonical.exp=q) (hqB : q<B) :
    ∃τ,Run B program σ τ (7+100*(F.e+1)+programCost locations F q instructions) ∧
      ValidMemory F B τ ∧ decode F (slice F τ canonical (σ.vars source))=F.generator^2 ∧
      CallPreserves σ τ ∧
      (∀j<(σ.arrs canonical.mem).length,
        (j<σ.vars source ∨ σ.vars source+F.e ≤ j) →
        (j<σ.vars coordinateNames.workBase ∨ σ.vars coordinateNames.workBase+F.e ≤ j) →
        (τ.arrs canonical.mem).getD j 0=(σ.arrs canonical.mem).getD j 0) := by
  let w:=σ.vars coordinateNames.workBase
  let ξ:=arguments canonical σ w w w
  have hξ:=validMemory_arguments h w w w
  have hout:ξ.vars canonical.outBase=w:=by simp [ξ,arguments,canonical]
  have hfit:Fits F ξ (ξ.vars canonical.outBase):=by rw [hout];exact hwf
  have hmod:Disjoint F (ξ.vars canonical.outBase) (ξ.vars canonical.modBase):=by
    right
    simpa [ξ,arguments,canonical,w] using (show σ.vars canonical.modBase+F.e ≤ σ.vars coordinateNames.workBase by rw [hm];omega)
  have hr:=generator_run F ξ hξ hfit
  obtain ⟨hγ,hgen,hmem,hgf⟩:=generator_state_correct F ξ hξ hfit (unitary_degree_two_le F d) hmod
  let γ:=generatorState ξ
  have hwB:w<B:=(Nat.le_add_right _ _).trans_lt (hwf.trans_lt h.memory_word)
  have hgr:=call_run canonical (.var coordinateNames.workBase) (.var coordinateNames.workBase)
    (.var coordinateNames.workBase) _ (evalB_var hwB)
    (by simpa [coordinateNames,canonical,w] using evalB_var (B:=B) (σ:=σ) (x:=coordinateNames.workBase) hwB)
    (by simpa [coordinateNames,canonical,w] using evalB_var (B:=B) (σ:=σ) (x:=coordinateNames.workBase) hwB) hr
  have hinit:CallPreserves σ ξ:=by
    refine ⟨?_,fun _ _ _=>rfl,fun _=>rfl,rfl,rfl⟩
    intro x hx
    apply arguments_vars
    all_goals intro he;subst x;exact hx (by simp [callRegisters])
  have hframe:CallPreserves σ γ:=hinit.trans (preserves_toCall hgf)
  have hl:Layout F locations σ:=by
    refine ⟨?_,?_,?_,?_⟩
    · intro i;fin_cases i <;> simp [locations,Location.Safe,callRegisters,source,coordinateNames] <;> decide
    · intro i;fin_cases i <;> simp [locations,Location.address,Fits];all_goals omega
    · intro i j hij;fin_cases i <;> fin_cases j <;> simp [locations,Location.address,Problem18IMPFieldPrimitives20261001.Disjoint] at hij ⊢ <;> omega
    · intro i;fin_cases i <;> simp [locations,Location.address,Problem18IMPFieldPrimitives20261001.Disjoint,hm];all_goals omega
  let v:Fin 2→K:=fun i=>decode F (slice F γ canonical ((locations i).address γ))
  have hv0:v 0=F.generator:=by
    dsimp only [v]
    rw [(locations 0).address_preserved (hl.safe 0) hframe]
    simpa [locations,Location.address,hout,w] using hgen
  obtain ⟨τ,ht,hτ,hlτ,hvals,hpres,hext⟩:=program_run instructions (by simp [instructions,Instruction.Valid])
    hγ (hl.preserved hframe) (v:=v) (fun _=>rfl) (by rw [hframe.1 canonical.exp (by decide),hq];exact hqB)
  have hqγ:γ.vars canonical.exp=q:=(hframe.1 _ (by decide)).trans hq
  rw [hqγ] at ht
  refine ⟨τ,(hgr.seq ht).mono (by simp only [Expr.size];omega),hτ,?_,hframe.trans hpres,?_⟩
  · have h1:=hvals 1
    rw [(locations 1).address_preserved (hl.safe 1) (hframe.trans hpres)] at h1
    simpa [locations,Location.address,instructions,programValue,Instruction.value,Primitive.value,
      Function.update_apply,hv0,pow_two] using h1
  · intro j hj hs hw
    apply (hext j (by rw [hframe.2.2.1];exact hj) ?_).trans
      (hmem j hj (by simpa [hout,w] using hw))
    intro i
    rw [(locations i).address_preserved (hl.safe i) hframe]
    fin_cases i
    · simpa [locations,Location.address] using hw
    · simpa [locations,Location.address] using hs
end Mathproof.Problem18P34Frontend20261003GeneratorSquare
end

-- Module 1492/1686: Mathproof.Meta.Problem18P34Frontend20261003GeneratorSlots
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Mathproof.Problem18P34Frontend20261003GeneratorSlots
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFixedCoordinates20261001
open Problem18UnitaryRootField20260930 Problem18ExplicitFixedCoordinates20261001
open Problem18IMPFieldPresentation20261001 Problem18P34Frontend20261003CoordinateStep
open Problem18ClaudeIMPSlots20261001 Problem18ConcreteSolverNames20261002
open Problem18IMPFieldCircuit20261001 Problem18P34Frontend20261003GeneratorSquare
variable {K : Type} [Field K] [Fintype K]

theorem run (F : FieldPresentation K) {q B S : Nat} (d : UnitaryFieldData (K:=K) q)
    (s w : Nat) (σ : Env) (hv : ValidMemory F B σ)
    (hs : Slots F canonical names.q.WS S B σ)
    (hm : σ.vars canonical.modBase=0) (hbase : F.e ≤ σ.vars names.q.WS)
    (hsrc : σ.vars source=σ.vars names.q.WS+s*F.e)
    (hwork : σ.vars coordinateNames.workBase=σ.vars names.q.WS+w*F.e)
    (hsw : s+1 ≤ w) (hw : w+1 ≤ S)
    (hq : σ.vars canonical.exp=q) (hqB : q<B) :
    ∃τ,Run B program σ τ (7+100*(F.e+1)+programCost locations F q instructions) ∧
      ValidMemory F B τ ∧ Slots F canonical names.q.WS S B τ ∧
      val F canonical names.q.WS τ s=F.generator^2 ∧
      (∀j<S,j≠s → j≠w → val F canonical names.q.WS τ j=val F canonical names.q.WS σ j) ∧
      CallPreserves σ τ := by
  have hswm:=Nat.mul_le_mul_right F.e hsw
  have hwm:=Nat.mul_le_mul_right F.e hw
  obtain ⟨τ,hr,hτ,hgen,hfr,hmem⟩:=Problem18P34Frontend20261003GeneratorSquare.run F d σ hv hm
    (by rw [hsrc];omega) (by rw [hsrc,hwork];nlinarith)
    (by rw [hwork];have :=hs.fit;nlinarith) hq hqB
  have hws:τ.vars names.q.WS=σ.vars names.q.WS:=hfr.1 _ (by decide)
  have hmod:τ.vars canonical.modBase=σ.vars canonical.modBase:=hfr.1 _ (by decide)
  have hexp:τ.vars canonical.exp=σ.vars canonical.exp:=hfr.1 _ (by decide)
  have hb:Base F canonical B τ:=by
    refine ⟨hs.base.names,hτ.degree,hτ.prime,hτ.arithmetic_word,hτ.inverse_word,hτ.memory_word,
      hτ.scratch_word,?_,?_,hτ.modulus_value,?_,hs.base.priv⟩
    · rw [hfr.2.2.1];exact hs.base.scratch_fit
    · rw [hmod,hfr.2.2.1];exact hs.base.modulus_fit
    · rw [hexp];exact hs.base.exp_word
  have hsτ:Slots F canonical names.q.WS S B τ:=by
    apply Problem18IMPSlotsMemory20261001.slots_of_valid F hτ hb hs.ws_reg
    · rw [hws,hfr.2.2.1];exact hs.fit
    · rw [hws,hmod];exact hs.modulus_apart
    · exact hs.slots_word
  refine ⟨τ,hr,hτ,hsτ,?_,?_,hfr⟩
  · simpa only [val,hws,hsrc] using hgen
  · intro j hj hjs hjw
    apply Problem18P34AssemblyMatrixMemory20261003.val_congr F σ τ names.q.WS hws
    intro i hi
    apply hmem
    · have hjm:=Nat.mul_le_mul_right F.e (Nat.succ_le_of_lt hj)
      have :=hs.fit;nlinarith
    · rw [hsrc]
      rcases lt_or_gt_of_ne hjs with hjs|hjs
      · left;have hjm:=Nat.mul_le_mul_right F.e (Nat.succ_le_of_lt hjs);nlinarith
      · right;have hjm:=Nat.mul_le_mul_right F.e (Nat.succ_le_of_lt hjs);nlinarith
    · rw [hwork]
      rcases lt_or_gt_of_ne hjw with hjw|hjw
      · left;have hjm:=Nat.mul_le_mul_right F.e (Nat.succ_le_of_lt hjw);nlinarith
      · right;have hjm:=Nat.mul_le_mul_right F.e (Nat.succ_le_of_lt hjw);nlinarith
end Mathproof.Problem18P34Frontend20261003GeneratorSlots
end

-- Module 1495/1686: Mathproof.Meta.Problem18P34Frontend20261003CoordinateSetup
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Mathproof.Problem18P34Frontend20261003CoordinateSetup
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFixedCoordinates20261001
open Problem18IMPFieldPresentation20261001 Problem18P34Frontend20261003CoordinateStep
open Problem18ClaudeIMPSlots20261001 Problem18ConcreteSolverNames20261002
variable {K : Type} [Field K] [Fintype K]

def program (s w o : Nat) : Com :=
  .seq (.assign source (addr canonical names.q.WS (.lit s)))
    (.seq (.assign coordinateNames.workBase (addr canonical names.q.WS (.lit w)))
      (.assign target (addr canonical names.q.WS (.lit o))))
def state (s w o e : Nat) (σ : Env) : Env :=
  ((σ.setVar source (σ.vars names.q.WS+s*e)).setVar coordinateNames.workBase
    (σ.vars names.q.WS+w*e)).setVar target (σ.vars names.q.WS+o*e)

theorem vars (s w o e : Nat) (σ : Env) (x : String)
    (h1:x≠source) (h2:x≠coordinateNames.workBase) (h3:x≠target) :
    (state s w o e σ).vars x=σ.vars x := by simp only [state,vars_setVar,if_neg h1,if_neg h2,if_neg h3]

theorem slots (F : FieldPresentation K) {S B : Nat} (s w o : Nat) (σ : Env)
    (h:Slots F canonical names.q.WS S B σ) : Slots F canonical names.q.WS S B (state s w o F.e σ) :=
  ((h.setVar F canonical (by decide) (by decide) _).setVar F canonical (by decide) (by decide) _).setVar
    F canonical (by decide) (by decide) _

theorem value (F : FieldPresentation K) (s w o : Nat) (σ : Env) (j : Nat) :
    val F canonical names.q.WS (state s w o F.e σ) j=val F canonical names.q.WS σ j := by
  unfold state
  rw [val_setVar F canonical (by decide),val_setVar F canonical (by decide),val_setVar F canonical (by decide)]

theorem valid (F : FieldPresentation K) {B : Nat} (s w o : Nat) (σ : Env)
    (h:ValidMemory F B σ) : ValidMemory F B (state s w o F.e σ) := by
  refine {h with degree:=?_,prime:=?_,modulus_fit:=?_,modulus_value:=?_}
  · rw [vars _ _ _ _ _ _ (by decide) (by decide) (by decide)];exact h.degree
  · rw [vars _ _ _ _ _ _ (by decide) (by decide) (by decide)];exact h.prime
  · change (state s w o F.e σ).vars canonical.modBase+F.e ≤ (σ.arrs canonical.mem).length
    rw [vars _ _ _ _ _ _ (by decide) (by decide) (by decide)];exact h.modulus_fit
  · intro i
    change (σ.arrs canonical.mem).getD ((state s w o F.e σ).vars canonical.modBase+i.val) 0=_
    rw [vars _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.modulus_value i

theorem run (F : FieldPresentation K) {S B : Nat} (s w o : Nat) (σ : Env)
    (h:Slots F canonical names.q.WS S B σ) (hs:s<S) (hw:w<S) (ho:o<S) :
    Run B (program s w o) σ (state s w o F.e σ) 18 := by
  let ξ:=σ.setVar source (σ.vars names.q.WS+s*F.e)
  let γ:=ξ.setVar coordinateNames.workBase (σ.vars names.q.WS+w*F.e)
  have hξ:Slots F canonical names.q.WS S B ξ:=h.setVar F canonical (by decide) (by decide) _
  have hγ:Slots F canonical names.q.WS S B γ:=hξ.setVar F canonical (by decide) (by decide) _
  have hwsξ:ξ.vars names.q.WS=σ.vars names.q.WS:=by simp [ξ,source,names]
  have hwsγ:γ.vars names.q.WS=σ.vars names.q.WS:=by simp [γ,ξ,source,coordinateNames,names]
  have h1:=Run.assign (x:=source) (evalB_addr F canonical h (evalB_lit (hs.trans h.slots_word)) hs)
  have h2:=Run.assign (x:=coordinateNames.workBase) (evalB_addr F canonical hξ (evalB_lit (hw.trans h.slots_word)) hw)
  rw [hwsξ] at h2
  have h3:=Run.assign (x:=target) (evalB_addr F canonical hγ (evalB_lit (ho.trans h.slots_word)) ho)
  rw [hwsγ] at h3
  simpa only [program,state,ξ,γ,addr,Expr.size] using h1.seq (h2.seq h3)
end Mathproof.Problem18P34Frontend20261003CoordinateSetup
end

-- Module 1509/1686: Mathproof.Meta.Problem18P34Assembly20261003Mode
section
namespace Mathproof.Problem18P34Assembly20261003Mode
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18TensorSorting20261001

def program (f : Bool → Com) : Com :=
  .ite (.eq (.var "u") (.lit 0)) (f false) (f true)

theorem run {B t : Nat} {σ τ : Env} (u : Bool) (f : Bool → Com)
    (hu : σ.vars "u"=u.toNat) (hB : 1<B) (hr : Run B (f u) σ τ t) :
    Run B (program f) σ τ (t+4) := by
  have he:(Cond.eq (.var "u") (.lit 0)).evalB B σ=some (u.toNat==0) := by
    rw [evalB_condEq (evalB_var (hu ▸ (by cases u <;> simp_all <;> omega))) (evalB_lit (by omega)),hu]
  cases u
  · exact (Run.ite_true (d:=f true) (by simpa using he) hr).mono (by simp only [Cond.size,Expr.size];omega)
  · exact (Run.ite_false (c:=f false) (by simpa using he) hr).mono (by simp only [Cond.size,Expr.size];omega)

end Mathproof.Problem18P34Assembly20261003Mode
end

-- Module 1526/1686: Mathproof.Meta.Problem18PairLargeWords20261004
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# PAIR-LARGE: word-level array loops

Two fixed loops on raw words, used to move field coordinates between the native
field memory and the private persistent bank: a cross-array block copy and a
block zero fill.  All bases and counts are runtime registers.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mathproof.Problem18PairLargeWords20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning

def wcIdx : String := "P18.pair.wc.idx"
def wcSrc : String := "P18.pair.wc.src"
def wcDst : String := "P18.pair.wc.dst"
def wcCnt : String := "P18.pair.wc.cnt"

theorem getD_set (l : List Nat) (k v j : Nat) :
    (l.set k v).getD j 0 = if k = j ∧ k < l.length then v else l.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h1 : k = j
  · subst h1
    by_cases h2 : k < l.length
    · simp [h2]
    · have : l[k]? = none := List.getElem?_eq_none (by omega)
      simp [h2, this]
  · simp [h1]

/-! ## Cross-array copy -/

def copyBody (src dst : String) : Com :=
  .seq (.store dst (.add (.var wcDst) (.var wcIdx))
      (.get src (.add (.var wcSrc) (.var wcIdx))))
    (.assign wcIdx (.add (.var wcIdx) (.lit 1)))

def wordCopy (src dst : String) : Com :=
  .seq (.assign wcIdx (.lit 0))
    (.while (.lt (.var wcIdx) (.var wcCnt)) (copyBody src dst))

/-- The exact contents of the destination after copying `i` words. -/
def copiedD (σ : Env) (src dst : String) (s d i j : Nat) : Nat :=
  if d ≤ j ∧ j < d + i then (σ.arrs src).getD (s + (j - d)) 0 else (σ.arrs dst).getD j 0

structure CopyInv (B : Nat) (src dst : String) (σ : Env) (s d n : Nat) (ρ : Env) : Prop where
  idx_le : ρ.vars wcIdx ≤ n
  vars : ∀ x, x ≠ wcIdx → ρ.vars x = σ.vars x
  arrs : ∀ a, a ≠ dst → ρ.arrs a = σ.arrs a
  len : (ρ.arrs dst).length = (σ.arrs dst).length
  data : ∀ j, (ρ.arrs dst).getD j 0 = copiedD σ src dst s d (ρ.vars wcIdx) j
  inp : ρ.inp = σ.inp
  out : ρ.out = σ.out

theorem wordCopy_run {B : Nat} (src dst : String) (hsd : src ≠ dst) (σ : Env)
    {s d n : Nat} (hs : σ.vars wcSrc = s) (hd : σ.vars wcDst = d) (hn : σ.vars wcCnt = n)
    (hsl : s + n ≤ (σ.arrs src).length) (hdl : d + n ≤ (σ.arrs dst).length)
    (hsB : (σ.arrs src).length < B) (hdB : (σ.arrs dst).length < B)
    (hval : ∀ j < n, (σ.arrs src).getD (s + j) 0 < B) (hB2 : 1 < B) :
    ∃ τ, Run B (wordCopy src dst) σ τ (20 * n + 10) ∧
      (∀ x, x ≠ wcIdx → τ.vars x = σ.vars x) ∧
      τ.vars wcIdx = n ∧
      (∀ a, a ≠ dst → τ.arrs a = σ.arrs a) ∧
      (τ.arrs dst).length = (σ.arrs dst).length ∧
      (∀ j, (τ.arrs dst).getD j 0 = copiedD σ src dst s d n j) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hB : 1 < B := hB2
  let ρ0 := σ.setVar wcIdx 0
  have h0 : Run B (.assign wcIdx (.lit 0)) σ ρ0 2 := Run.assign (evalB_lit (by omega))
  have hnB : n < B := by omega
  have hsrc_ne : wcSrc ≠ wcIdx := by decide
  have hdst_ne : wcDst ≠ wcIdx := by decide
  have hcnt_ne : wcCnt ≠ wcIdx := by decide
  let I := CopyInv B src dst σ s d n
  have hI0 : I ρ0 := by
    refine ⟨by simp [ρ0], fun x hx => by simp [ρ0, Env.setVar, hx], fun a _ => rfl, rfl,
      ?_, rfl, rfl⟩
    intro j
    have h0v : ρ0.vars wcIdx = 0 := by simp [ρ0, Env.setVar]
    show (σ.arrs dst).getD j 0 = _
    simp only [copiedD, h0v]; rw [if_neg (by omega)]
  have hdef : ∀ ρ, I ρ → ∃ v, (Cond.lt (.var wcIdx) (.var wcCnt)).evalB B ρ = some v := by
    intro ρ hρ
    exact evalB_condLt_vars (by have := hρ.idx_le; omega)
      (by rw [hρ.vars wcCnt hcnt_ne, hn]; exact hnB)
  have hstep : ∀ ρ, I ρ → (Cond.lt (.var wcIdx) (.var wcCnt)).evalB B ρ = some true →
      ∃ ρ', Run B (copyBody src dst) ρ ρ' 12 ∧ I ρ' ∧
        n - ρ'.vars wcIdx < n - ρ.vars wcIdx := by
    intro ρ hρ hc
    have hcv := evalB_condLt (B := B)
      (evalB_var (σ := ρ) (x := wcIdx) (by have := hρ.idx_le; omega))
      (evalB_var (σ := ρ) (x := wcCnt) (by rw [hρ.vars wcCnt hcnt_ne, hn]; exact hnB))
    rw [hc, hρ.vars wcCnt hcnt_ne, hn] at hcv
    have hi : ρ.vars wcIdx < n := by simpa using hcv.symm
    obtain ⟨i, hi_def⟩ : ∃ i, i = ρ.vars wcIdx := ⟨_, rfl⟩
    rw [← hi_def] at hi
    have hsρ : ρ.vars wcSrc = s := (hρ.vars _ hsrc_ne).trans hs
    have hdρ : ρ.vars wcDst = d := (hρ.vars _ hdst_ne).trans hd
    have hsrcA : ρ.arrs src = σ.arrs src := hρ.arrs src hsd
    have eS : (Expr.add (.var wcSrc) (.var wcIdx)).evalB B ρ = some (s + i) := by
      have := evalB_bin (op := Bop.add) (evalB_var (σ := ρ) (x := wcSrc) (B := B)
        (by rw [hsρ]; omega)) (evalB_var (σ := ρ) (x := wcIdx) (B := B) (by omega))
        (by show ρ.vars wcSrc + ρ.vars wcIdx < B; rw [hsρ]; omega)
      simpa [hsρ, ← hi_def] using this
    have eD : (Expr.add (.var wcDst) (.var wcIdx)).evalB B ρ = some (d + i) := by
      have := evalB_bin (op := Bop.add) (evalB_var (σ := ρ) (x := wcDst) (B := B)
        (by rw [hdρ]; omega)) (evalB_var (σ := ρ) (x := wcIdx) (B := B) (by omega))
        (by show ρ.vars wcDst + ρ.vars wcIdx < B; rw [hdρ]; omega)
      simpa [hdρ, ← hi_def] using this
    have hsi : s + i < (ρ.arrs src).length := by rw [hsrcA]; omega
    have hget : (ρ.arrs src)[s + i]? = some ((σ.arrs src).getD (s + i) 0) := by
      rw [hsrcA, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_getElem (by rw [← hsrcA]; exact hsi)]
      rfl
    have eG : (Expr.get src (.add (.var wcSrc) (.var wcIdx))).evalB B ρ =
        some ((σ.arrs src).getD (s + i) 0) := evalB_get eS hget (hval i hi)
    have hdi : d + i < (ρ.arrs dst).length := by rw [hρ.len]; omega
    let ρ1 := ρ.setArr dst (d + i) ((σ.arrs src).getD (s + i) 0)
    have h1 := Run.store (a := dst) eD eG hdi
    have eI : (Expr.add (.var wcIdx) (.lit 1)).evalB B ρ1 = some (i + 1) := by
      have := evalB_bin (op := Bop.add) (evalB_var (σ := ρ1) (x := wcIdx) (B := B)
        (by simp [ρ1, Env.setArr]; omega)) (evalB_lit (σ := ρ1) (B := B) (n := 1) (by omega))
        (by show ρ1.vars wcIdx + 1 < B; simp [ρ1, Env.setArr]; omega)
      simpa [ρ1, Env.setArr, ← hi_def] using this
    have h2 := Run.assign (x := wcIdx) eI
    refine ⟨ρ1.setVar wcIdx (i + 1), (h1.seq h2).mono (by simp [Expr.size]), ?_, ?_⟩
    · refine ⟨by simp [Env.setVar]; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        simp only [Env.setVar, if_neg hx, ρ1, Env.setArr]
        exact hρ.vars x hx
      · intro a ha
        simp only [Env.setVar, ρ1, Env.setArr, if_neg ha]
        exact hρ.arrs a ha
      · simp [Env.setVar, ρ1, Env.setArr]
        exact hρ.len
      · intro j
        have hA : (ρ1.setVar wcIdx (i + 1)).arrs dst = (ρ.arrs dst).set (d + i) ((σ.arrs src).getD (s + i) 0) := by
          simp [Env.setVar, ρ1, Env.setArr]
        rw [hA, getD_set, hρ.data j]
        rw [show (ρ1.setVar wcIdx (i + 1)).vars wcIdx = i + 1 by simp [Env.setVar], ← hi_def]
        unfold copiedD
        by_cases hj : j = d + i
        · subst hj
          simp only [true_and, hdi, and_true, if_true]
          rw [if_pos (by omega)]
          congr 1; omega
        · have hne : ¬(d + i = j ∧ d + i < (ρ.arrs dst).length) := fun h => hj h.1.symm
          rw [if_neg hne]
          by_cases hr : d ≤ j ∧ j < d + i
          · rw [if_pos hr, if_pos (by omega)]
          · rw [if_neg hr, if_neg (by omega)]
      · simp [Env.setVar, ρ1, Env.setArr, hρ.inp]
      · simp [Env.setVar, ρ1, Env.setArr, hρ.out]
    · simp [Env.setVar]; omega
  obtain ⟨τ, hr, hτ, hf⟩ := Run.while_count I (fun ρ => n - ρ.vars wcIdx) 12 hdef hstep hI0
  have hcv := evalB_condLt (B := B)
    (evalB_var (σ := τ) (x := wcIdx) (by have := hτ.idx_le; omega))
    (evalB_var (σ := τ) (x := wcCnt) (by rw [hτ.vars wcCnt hcnt_ne, hn]; exact hnB))
  rw [hf, hτ.vars wcCnt hcnt_ne, hn] at hcv
  have hge : ¬ τ.vars wcIdx < n := by simpa using hcv.symm
  have hidx : τ.vars wcIdx = n := by have := hτ.idx_le; omega
  refine ⟨τ, (h0.seq hr).mono ?_, hτ.vars, hidx, hτ.arrs, hτ.len, ?_, hτ.inp, hτ.out⟩
  · simp [ρ0, Env.setVar, Cond.size, Expr.size]; nlinarith
  · intro j; rw [hτ.data j, hidx]

/-! ## Zero fill -/

def zeroBody (dst : String) : Com :=
  .seq (.store dst (.add (.var wcDst) (.var wcIdx)) (.lit 0))
    (.assign wcIdx (.add (.var wcIdx) (.lit 1)))

def zeroFill (dst : String) : Com :=
  .seq (.assign wcIdx (.lit 0))
    (.while (.lt (.var wcIdx) (.var wcCnt)) (zeroBody dst))

def zeroedD (σ : Env) (dst : String) (d i j : Nat) : Nat :=
  if d ≤ j ∧ j < d + i then 0 else (σ.arrs dst).getD j 0

structure ZeroInv (dst : String) (σ : Env) (d n : Nat) (ρ : Env) : Prop where
  idx_le : ρ.vars wcIdx ≤ n
  vars : ∀ x, x ≠ wcIdx → ρ.vars x = σ.vars x
  arrs : ∀ a, a ≠ dst → ρ.arrs a = σ.arrs a
  len : (ρ.arrs dst).length = (σ.arrs dst).length
  data : ∀ j, (ρ.arrs dst).getD j 0 = zeroedD σ dst d (ρ.vars wcIdx) j
  inp : ρ.inp = σ.inp
  out : ρ.out = σ.out

theorem zeroFill_run {B : Nat} (dst : String) (σ : Env)
    {d n : Nat} (hd : σ.vars wcDst = d) (hn : σ.vars wcCnt = n)
    (hdl : d + n ≤ (σ.arrs dst).length) (hdB : (σ.arrs dst).length < B) (hB2 : 1 < B) :
    ∃ τ, Run B (zeroFill dst) σ τ (20 * n + 10) ∧
      (∀ x, x ≠ wcIdx → τ.vars x = σ.vars x) ∧
      τ.vars wcIdx = n ∧
      (∀ a, a ≠ dst → τ.arrs a = σ.arrs a) ∧
      (τ.arrs dst).length = (σ.arrs dst).length ∧
      (∀ j, (τ.arrs dst).getD j 0 = zeroedD σ dst d n j) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hB : 1 < B := hB2
  let ρ0 := σ.setVar wcIdx 0
  have h0 : Run B (.assign wcIdx (.lit 0)) σ ρ0 2 := Run.assign (evalB_lit (by omega))
  have hnB : n < B := by omega
  have hdst_ne : wcDst ≠ wcIdx := by decide
  have hcnt_ne : wcCnt ≠ wcIdx := by decide
  let I := ZeroInv dst σ d n
  have hI0 : I ρ0 := by
    refine ⟨by simp [ρ0], fun x hx => by simp [ρ0, Env.setVar, hx], fun a _ => rfl, rfl,
      ?_, rfl, rfl⟩
    intro j
    have h0v : ρ0.vars wcIdx = 0 := by simp [ρ0, Env.setVar]
    show (σ.arrs dst).getD j 0 = _
    simp only [zeroedD, h0v]; rw [if_neg (by omega)]
  have hdef : ∀ ρ, I ρ → ∃ v, (Cond.lt (.var wcIdx) (.var wcCnt)).evalB B ρ = some v := by
    intro ρ hρ
    exact evalB_condLt_vars (by have := hρ.idx_le; omega)
      (by rw [hρ.vars wcCnt hcnt_ne, hn]; exact hnB)
  have hstep : ∀ ρ, I ρ → (Cond.lt (.var wcIdx) (.var wcCnt)).evalB B ρ = some true →
      ∃ ρ', Run B (zeroBody dst) ρ ρ' 12 ∧ I ρ' ∧
        n - ρ'.vars wcIdx < n - ρ.vars wcIdx := by
    intro ρ hρ hc
    have hcv := evalB_condLt (B := B)
      (evalB_var (σ := ρ) (x := wcIdx) (by have := hρ.idx_le; omega))
      (evalB_var (σ := ρ) (x := wcCnt) (by rw [hρ.vars wcCnt hcnt_ne, hn]; exact hnB))
    rw [hc, hρ.vars wcCnt hcnt_ne, hn] at hcv
    have hi : ρ.vars wcIdx < n := by simpa using hcv.symm
    obtain ⟨i, hi_def⟩ : ∃ i, i = ρ.vars wcIdx := ⟨_, rfl⟩
    rw [← hi_def] at hi
    have hdρ : ρ.vars wcDst = d := (hρ.vars _ hdst_ne).trans hd
    have eD : (Expr.add (.var wcDst) (.var wcIdx)).evalB B ρ = some (d + i) := by
      have := evalB_bin (op := Bop.add) (evalB_var (σ := ρ) (x := wcDst) (B := B)
        (by rw [hdρ]; omega)) (evalB_var (σ := ρ) (x := wcIdx) (B := B) (by omega))
        (by show ρ.vars wcDst + ρ.vars wcIdx < B; rw [hdρ]; omega)
      simpa [hdρ, ← hi_def] using this
    have hdi : d + i < (ρ.arrs dst).length := by rw [hρ.len]; omega
    let ρ1 := ρ.setArr dst (d + i) 0
    have h1 := Run.store (a := dst) eD (evalB_lit (σ := ρ) (B := B) (n := 0) (by omega)) hdi
    have eI : (Expr.add (.var wcIdx) (.lit 1)).evalB B ρ1 = some (i + 1) := by
      have := evalB_bin (op := Bop.add) (evalB_var (σ := ρ1) (x := wcIdx) (B := B)
        (by simp [ρ1, Env.setArr]; omega)) (evalB_lit (σ := ρ1) (B := B) (n := 1) (by omega))
        (by show ρ1.vars wcIdx + 1 < B; simp [ρ1, Env.setArr]; omega)
      simpa [ρ1, Env.setArr, ← hi_def] using this
    have h2 := Run.assign (x := wcIdx) eI
    refine ⟨ρ1.setVar wcIdx (i + 1), (h1.seq h2).mono (by simp [Expr.size]), ?_, ?_⟩
    · refine ⟨by simp [Env.setVar]; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        simp only [Env.setVar, if_neg hx, ρ1, Env.setArr]
        exact hρ.vars x hx
      · intro a ha
        simp only [Env.setVar, ρ1, Env.setArr, if_neg ha]
        exact hρ.arrs a ha
      · simp [Env.setVar, ρ1, Env.setArr]
        exact hρ.len
      · intro j
        have hA : (ρ1.setVar wcIdx (i + 1)).arrs dst = (ρ.arrs dst).set (d + i) 0 := by
          simp [Env.setVar, ρ1, Env.setArr]
        rw [hA, getD_set, hρ.data j]
        rw [show (ρ1.setVar wcIdx (i + 1)).vars wcIdx = i + 1 by simp [Env.setVar], ← hi_def]
        unfold zeroedD
        by_cases hj : j = d + i
        · subst hj
          simp only [true_and, hdi, and_true, if_true]
          rw [if_pos (by omega)]
        · have hne : ¬(d + i = j ∧ d + i < (ρ.arrs dst).length) := fun h => hj h.1.symm
          rw [if_neg hne]
          by_cases hr : d ≤ j ∧ j < d + i
          · rw [if_pos hr, if_pos (by omega)]
          · rw [if_neg hr, if_neg (by omega)]
      · simp [Env.setVar, ρ1, Env.setArr, hρ.inp]
      · simp [Env.setVar, ρ1, Env.setArr, hρ.out]
    · simp [Env.setVar]; omega
  obtain ⟨τ, hr, hτ, hf⟩ := Run.while_count I (fun ρ => n - ρ.vars wcIdx) 12 hdef hstep hI0
  have hcv := evalB_condLt (B := B)
    (evalB_var (σ := τ) (x := wcIdx) (by have := hτ.idx_le; omega))
    (evalB_var (σ := τ) (x := wcCnt) (by rw [hτ.vars wcCnt hcnt_ne, hn]; exact hnB))
  rw [hf, hτ.vars wcCnt hcnt_ne, hn] at hcv
  have hge : ¬ τ.vars wcIdx < n := by simpa using hcv.symm
  have hidx : τ.vars wcIdx = n := by have := hτ.idx_le; omega
  refine ⟨τ, (h0.seq hr).mono ?_, hτ.vars, hidx, hτ.arrs, hτ.len, ?_, hτ.inp, hτ.out⟩
  · simp [ρ0, Env.setVar, Cond.size, Expr.size]; nlinarith
  · intro j; rw [hτ.data j, hidx]

end Mathproof.Problem18PairLargeWords20261004
end

-- Module 1527/1686: Mathproof.Meta.Problem18PairLargeFieldMap20261004
section
/-!
# PAIR-LARGE: one fixed field map loop

`mapLoop op fa fb` runs `out[i] := op(mem[fa(i)], mem[fb(i)])` for `i < count`,
with output slot `i` at `mOut + e*i`.  The address expressions `fa fb` are fixed
syntax over runtime registers; the caller proves how they evaluate.  This single
loop covers copies, permutations, Frobenius powers, scalings, Kronecker
materialization and single scalar operations.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Mathproof.Problem18PairLargeFieldMap20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldCalls20261001
open Problem18IMPFieldCircuit20261001 Problem18IMPFieldPresentation20261001
open Problem18IMPMatrixFieldCall20261001

def mIdx : String := "P18.pair.map.idx"
def mCnt : String := "P18.pair.map.cnt"
def mOut : String := "P18.pair.map.out"

def outExpr : Expr := .add (.var mOut) (.mul (.var canonical.e) (.var mIdx))

def mapBody (op : Primitive) (fa fb : Expr) : Com :=
  .seq (call canonical fa fb outExpr op.code)
    (.assign mIdx (.add (.var mIdx) (.lit 1)))

def mapLoop (op : Primitive) (fa fb : Expr) : Com :=
  .seq (.assign mIdx (.lit 0)) (.while (.lt (.var mIdx) (.var mCnt)) (mapBody op fa fb))

/-- Registers that the loop never changes. -/
def Agree (σ ρ : Env) : Prop := ∀ x, x ≠ mIdx → x ∉ callRegisters → ρ.vars x = σ.vars x

variable {K : Type} [Field K] (F : FieldPresentation K)

def mapCost (op : Primitive) (fa fb : Expr) (q n : Nat) : Nat :=
  (op.cost F q + fa.size + fb.size + 30) * n + 10

structure MapInput (B : Nat) (fa fb : Expr) (A Bf : Nat → Nat) (n o : Nat) (σ : Env) :
    Prop where
  valid : ValidMemory F B σ
  cnt : σ.vars mCnt = n
  out : σ.vars mOut = o
  exp_word : σ.vars canonical.exp < B
  out_fit : o + F.e * n ≤ (σ.arrs canonical.mem).length
  out_mod : o + F.e * n ≤ σ.vars canonical.modBase ∨ σ.vars canonical.modBase + F.e ≤ o
  a_fit : ∀ i < n, A i + F.e ≤ (σ.arrs canonical.mem).length
  b_fit : ∀ i < n, Bf i + F.e ≤ (σ.arrs canonical.mem).length
  a_sep : ∀ i < n, A i + F.e ≤ o ∨ o + F.e * n ≤ A i
  b_sep : ∀ i < n, Bf i + F.e ≤ o ∨ o + F.e * n ≤ Bf i
  a_eval : ∀ ρ, Agree σ ρ → ρ.vars mIdx < n → fa.evalB B ρ = some (A (ρ.vars mIdx))
  b_eval : ∀ ρ, Agree σ ρ → ρ.vars mIdx < n → fb.evalB B ρ = some (Bf (ρ.vars mIdx))

structure MapInv (B : Nat) (op : Primitive) (A Bf : Nat → Nat) (n o : Nat) (σ ρ : Env) :
    Prop where
  valid : ValidMemory F B ρ
  agree : Agree σ ρ
  arrs : ∀ arr, arr ≠ canonical.mem → arr ≠ canonical.scratch → ρ.arrs arr = σ.arrs arr
  lens : ∀ arr, (ρ.arrs arr).length = (σ.arrs arr).length
  inp : ρ.inp = σ.inp
  outp : ρ.out = σ.out
  idx_le : ρ.vars mIdx ≤ n
  frame : ∀ j < (σ.arrs canonical.mem).length, (j < o ∨ o + F.e * n ≤ j) →
    (ρ.arrs canonical.mem).getD j 0 = (σ.arrs canonical.mem).getD j 0
  values : ∀ i < ρ.vars mIdx, decode F (slice F ρ canonical (o + F.e * i)) =
    op.value (σ.vars canonical.exp) (decode F (slice F σ canonical (A i)))
      (decode F (slice F σ canonical (Bf i)))

theorem slice_eq_of_frame {σ ρ : Env} {o n base : Nat}
    (hfit : base + F.e ≤ (σ.arrs canonical.mem).length)
    (hsep : base + F.e ≤ o ∨ o + F.e * n ≤ base)
    (hfr : ∀ j < (σ.arrs canonical.mem).length, (j < o ∨ o + F.e * n ≤ j) →
      (ρ.arrs canonical.mem).getD j 0 = (σ.arrs canonical.mem).getD j 0) :
    slice F ρ canonical base = slice F σ canonical base := by
  funext k
  have hk := k.isLt
  apply hfr
  · omega
  · rcases hsep with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

theorem mapLoop_run {B : Nat} (op : Primitive) (fa fb : Expr) {A Bf : Nat → Nat} {n o : Nat}
    {σ : Env} (h : MapInput F B fa fb A Bf n o σ) :
    ∃ τ, Run B (mapLoop op fa fb) σ τ (mapCost F op fa fb (σ.vars canonical.exp) n) ∧
      ValidMemory F B τ ∧
      (∀ x, x ≠ mIdx → x ∉ callRegisters → τ.vars x = σ.vars x) ∧
      (∀ arr, arr ≠ canonical.mem → arr ≠ canonical.scratch → τ.arrs arr = σ.arrs arr) ∧
      (∀ arr, (τ.arrs arr).length = (σ.arrs arr).length) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out ∧
      (∀ j < (σ.arrs canonical.mem).length, (j < o ∨ o + F.e * n ≤ j) →
        (τ.arrs canonical.mem).getD j 0 = (σ.arrs canonical.mem).getD j 0) ∧
      (∀ i < n, decode F (slice F τ canonical (o + F.e * i)) =
        op.value (σ.vars canonical.exp) (decode F (slice F σ canonical (A i)))
          (decode F (slice F σ canonical (Bf i)))) := by
  have hmem := h.valid.memory_word
  have he := F.degree_pos
  have hnB : n < B := by
    have : n ≤ F.e * n := Nat.le_mul_of_pos_left n he
    have := h.out_fit; omega
  have hidx_e : mIdx ≠ canonical.e := by decide
  have hidx_p : mIdx ≠ canonical.p := by decide
  have hidx_m : mIdx ≠ canonical.modBase := by decide
  have hcnt_ne : mCnt ≠ mIdx := by decide
  have hout_ne : mOut ≠ mIdx := by decide
  have hcnt_safe : mCnt ∉ callRegisters := by decide
  have hout_safe : mOut ∉ callRegisters := by decide
  have hexp_ne : canonical.exp ≠ mIdx := by decide
  have hexp_safe : canonical.exp ∉ callRegisters := by decide
  have hmod_ne : canonical.modBase ≠ mIdx := by decide
  have hmod_safe : canonical.modBase ∉ callRegisters := by decide
  let ρ0 := σ.setVar mIdx 0
  have h0 : Run B (.assign mIdx (.lit 0)) σ ρ0 2 := Run.assign (evalB_lit (by omega))
  let I := MapInv F B op A Bf n o σ
  have hI0 : I ρ0 := by
    refine ⟨Problem18IMPMatrixDot20261001.validMemory_setVar F h.valid mIdx 0
      (Ne.symm hidx_e) (Ne.symm hidx_p) (Ne.symm hidx_m), ?_, fun _ _ _ => rfl,
      fun _ => rfl, rfl, rfl, by simp [ρ0, Env.setVar], fun _ _ _ => rfl, ?_⟩
    · intro x hx _; simp [ρ0, Env.setVar, hx]
    · intro i hi; simp [ρ0, Env.setVar] at hi
  have hdef : ∀ ρ, I ρ → ∃ v, (Cond.lt (.var mIdx) (.var mCnt)).evalB B ρ = some v := by
    intro ρ hρ
    exact evalB_condLt_vars (by have := hρ.idx_le; omega)
      (by rw [hρ.agree mCnt hcnt_ne hcnt_safe, h.cnt]; exact hnB)
  have hstep : ∀ ρ, I ρ → (Cond.lt (.var mIdx) (.var mCnt)).evalB B ρ = some true →
      ∃ ρ', Run B (mapBody op fa fb) ρ ρ'
          (op.cost F (σ.vars canonical.exp) + fa.size + fb.size + 20) ∧ I ρ' ∧
        n - ρ'.vars mIdx < n - ρ.vars mIdx := by
    intro ρ hρ hc
    have hcv := evalB_condLt (B := B)
      (evalB_var (σ := ρ) (x := mIdx) (by have := hρ.idx_le; omega))
      (evalB_var (σ := ρ) (x := mCnt) (by rw [hρ.agree mCnt hcnt_ne hcnt_safe, h.cnt]; exact hnB))
    rw [hc, hρ.agree mCnt hcnt_ne hcnt_safe, h.cnt] at hcv
    have hi : ρ.vars mIdx < n := by simpa using hcv.symm
    obtain ⟨i, hi_def⟩ : ∃ i, i = ρ.vars mIdx := ⟨_, rfl⟩
    rw [← hi_def] at hi
    have hlenρ : (ρ.arrs canonical.mem).length = (σ.arrs canonical.mem).length := hρ.lens _
    have hoρ : ρ.vars mOut = o := (hρ.agree mOut hout_ne hout_safe).trans h.out
    have heρ : ρ.vars canonical.e = F.e := hρ.valid.degree
    have hmodρ : ρ.vars canonical.modBase = σ.vars canonical.modBase :=
      hρ.agree _ hmod_ne hmod_safe
    have hexpρ : ρ.vars canonical.exp = σ.vars canonical.exp := hρ.agree _ hexp_ne hexp_safe
    have hmul : F.e * i + F.e ≤ F.e * n := by
      have := Nat.mul_le_mul_left F.e (Nat.succ_le_of_lt hi); simpa [Nat.mul_succ] using this
    have hA := h.a_eval ρ hρ.agree (by omega)
    rw [← hi_def] at hA
    have hagB : Agree σ (ρ.setVar canonical.aBase (A i)) := by
      intro x hx hs
      have hxa : x ≠ canonical.aBase := by
        intro hh; subst hh; exact hs (by decide)
      simp only [Env.setVar, if_neg hxa]; exact hρ.agree x hx hs
    have hna : mIdx ≠ canonical.aBase := by decide
    have hnb : mIdx ≠ canonical.bBase := by decide
    have hBi : (ρ.setVar canonical.aBase (A i)).vars mIdx = i := by
      simp only [Env.setVar, if_neg hna]; exact hi_def.symm
    have hB := h.b_eval _ hagB (by rw [hBi]; exact hi)
    rw [hBi] at hB
    let ρ2 := (ρ.setVar canonical.aBase (A i)).setVar canonical.bBase (Bf i)
    have hO : outExpr.evalB B ρ2 = some (o + F.e * i) := by
      have h2o : ρ2.vars mOut = o := by
        simp only [ρ2, Env.setVar, if_neg (show mOut ≠ canonical.bBase by decide),
          if_neg (show mOut ≠ canonical.aBase by decide)]; exact hoρ
      have h2e : ρ2.vars canonical.e = F.e := by
        simp only [ρ2, Env.setVar, if_neg (show canonical.e ≠ canonical.bBase by decide),
          if_neg (show canonical.e ≠ canonical.aBase by decide)]; exact heρ
      have h2i : ρ2.vars mIdx = i := by
        simp only [ρ2, Env.setVar, if_neg hnb, if_neg hna]; exact hi_def.symm
      have hof := h.out_fit
      have hb1 : o + F.e * i < B := by omega
      have hFeB : F.e < B := by omega
      have hiB : i < B := by omega
      have ee : (Expr.var canonical.e).evalB B ρ2 = some F.e := by
        rw [← h2e]; exact evalB_var (by rw [h2e]; omega)
      have ei : (Expr.var mIdx).evalB B ρ2 = some i := by
        rw [← h2i]; exact evalB_var (by rw [h2i]; omega)
      have eo : (Expr.var mOut).evalB B ρ2 = some o := by
        rw [← h2o]; exact evalB_var (by rw [h2o]; omega)
      have em := evalB_bin (op := Bop.mul) ee ei (by show F.e * i < B; omega)
      exact evalB_bin (op := Bop.add) eo em (by show o + F.e * i < B; omega)
    have hfa : Fits F ρ (A i) := by
      unfold Fits; rw [hlenρ]; exact h.a_fit i hi
    have hfb : Fits F ρ (Bf i) := by
      unfold Fits; rw [hlenρ]; exact h.b_fit i hi
    have hfo : Fits F ρ (o + F.e * i) := by
      unfold Fits; rw [hlenρ]; have := h.out_fit; omega
    have hda : Disjoint F (o + F.e * i) (A i) := by
      rcases h.a_sep i hi with hh | hh
      · exact Or.inr (by omega)
      · exact Or.inl (by omega)
    have hdb : Disjoint F (o + F.e * i) (Bf i) := by
      rcases h.b_sep i hi with hh | hh
      · exact Or.inr (by omega)
      · exact Or.inl (by omega)
    have hdm : Disjoint F (o + F.e * i) (ρ.vars canonical.modBase) := by
      rw [hmodρ]
      rcases h.out_mod with hh | hh
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    obtain ⟨ξ, hcall, hξ, hval, hcells, hpres⟩ := dynamic_call_run F op fa fb outExpr
      hρ.valid hA hB hO hfa hfb hfo hda hdb hdm (by rw [hexpρ]; exact h.exp_word)
    have hξi : ξ.vars mIdx = i := by
      rw [hpres.1 mIdx (by decide)]; exact hi_def.symm
    have eI : (Expr.add (.var mIdx) (.lit 1)).evalB B ξ = some (i + 1) := by
      have := evalB_bin (op := Bop.add) (evalB_var (σ := ξ) (x := mIdx) (B := B)
        (by rw [hξi]; omega)) (evalB_lit (σ := ξ) (B := B) (n := 1) (by omega))
        (by show ξ.vars mIdx + 1 < B; rw [hξi]; omega)
      simpa [hξi] using this
    have hinc := Run.assign (x := mIdx) eI
    refine ⟨ξ.setVar mIdx (i + 1), (hcall.seq hinc).mono ?_, ?_, ?_⟩
    · simp only [outExpr, Expr.size, hexpρ]; omega
    · refine ⟨Problem18IMPMatrixDot20261001.validMemory_setVar F hξ mIdx _
        (Ne.symm hidx_e) (Ne.symm hidx_p) (Ne.symm hidx_m), ?_, ?_, ?_, ?_, ?_,
        by simp [Env.setVar]; omega, ?_, ?_⟩
      · intro x hx hs
        simp only [Env.setVar, if_neg hx]
        rw [hpres.1 x hs]; exact hρ.agree x hx hs
      · intro arr h1 h2
        show ξ.arrs arr = σ.arrs arr
        rw [hpres.2.1 arr h1 h2]; exact hρ.arrs arr h1 h2
      · intro arr
        show (ξ.arrs arr).length = _
        rw [hpres.2.2.1 arr]; exact hρ.lens arr
      · show ξ.inp = σ.inp; rw [hpres.2.2.2.1]; exact hρ.inp
      · show ξ.out = σ.out; rw [hpres.2.2.2.2]; exact hρ.outp
      · intro j hj hsep
        show (ξ.arrs canonical.mem).getD j 0 = _
        rw [hcells j (by rw [hlenρ]; exact hj) (by
          rcases hsep with hh | hh
          · exact Or.inl (by omega)
          · exact Or.inr (by omega))]
        exact hρ.frame j hj hsep
      · intro k hk
        have hk2 : k < i + 1 := by simpa [Env.setVar] using hk
        show decode F (slice F ξ canonical (o + F.e * k)) = _
        have hslA : slice F ρ canonical (A i) = slice F σ canonical (A i) :=
          slice_eq_of_frame F (h.a_fit i hi) (h.a_sep i hi) hρ.frame
        have hslB : slice F ρ canonical (Bf i) = slice F σ canonical (Bf i) :=
          slice_eq_of_frame F (h.b_fit i hi) (h.b_sep i hi) hρ.frame
        by_cases hki : k = i
        · subst hki
          rw [hval, hexpρ, hslA, hslB]
        · have hk' : k < i := by omega
          have hsl : slice F ξ canonical (o + F.e * k) = slice F ρ canonical (o + F.e * k) := by
            funext t
            have ht := t.isLt
            have hmk : F.e * k + F.e ≤ F.e * i := by
              have := Nat.mul_le_mul_left F.e (Nat.succ_le_of_lt hk'); simpa [Nat.mul_succ] using this
            apply hcells
            · rw [hlenρ]; have := h.out_fit; omega
            · exact Or.inl (by omega)
          rw [hsl]
          exact hρ.values k (by omega)
    · simp [Env.setVar]; omega
  obtain ⟨τ, hr, hτ, hf⟩ := Run.while_count I (fun ρ => n - ρ.vars mIdx)
    (op.cost F (σ.vars canonical.exp) + fa.size + fb.size + 20) hdef hstep hI0
  have hcv := evalB_condLt (B := B)
    (evalB_var (σ := τ) (x := mIdx) (by have := hτ.idx_le; omega))
    (evalB_var (σ := τ) (x := mCnt) (by rw [hτ.agree mCnt hcnt_ne hcnt_safe, h.cnt]; exact hnB))
  rw [hf, hτ.agree mCnt hcnt_ne hcnt_safe, h.cnt] at hcv
  have hge : ¬ τ.vars mIdx < n := by simpa using hcv.symm
  have hidx : τ.vars mIdx = n := by have := hτ.idx_le; omega
  refine ⟨τ, (h0.seq hr).mono ?_, hτ.valid, hτ.agree, hτ.arrs, hτ.lens, hτ.inp, hτ.outp,
    hτ.frame, ?_⟩
  · have hv0 : ρ0.vars mIdx = 0 := by simp [ρ0, Env.setVar]
    rw [hv0, Nat.sub_zero]
    simp only [mapCost, Cond.size, Expr.size]
    nlinarith
  · intro i hi; exact hτ.values i (by omega)

end Mathproof.Problem18PairLargeFieldMap20261004
end

-- Module 1528/1686: Mathproof.Meta.Problem18PairLargeBank20261004
section
/-!
# PAIR-LARGE: the persistent bank

Field values that must survive a certified machine are kept as canonical
coordinate words in the private array `bank`, which no reused machine writes.
`store` copies canonical native slots to the bank; `load` copies bank words back
into native memory; `reset` zeroes native memory above the modulus.  The
semantic content of the bank is `BankVals`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Mathproof.Problem18PairLargeBank20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Mathproof.Problem18PairLargeWords20261004

def bank : String := "P18.pair.bank"

theorem bank_ne_mem : bank ≠ canonical.mem := by decide
theorem bank_ne_scratch : bank ≠ canonical.scratch := by decide

/-- Three-register installer followed by the word copy. -/
def copyBlock (src dst : String) (s d n : Expr) : Com :=
  .seq (.assign wcSrc s) (.seq (.assign wcDst d) (.seq (.assign wcCnt n) (wordCopy src dst)))

def zeroBlock (dst : String) (d n : Expr) : Com :=
  .seq (.assign wcDst d) (.seq (.assign wcCnt n) (zeroFill dst))

def wcRegs : List String := [wcIdx, wcSrc, wcDst, wcCnt]

/-- An expression reading none of the copy registers. -/
def Clean (e : Expr) : Prop :=
  Problem18ClaudeIMPSlots20261001.NoVar wcSrc e ∧ Problem18ClaudeIMPSlots20261001.NoVar wcDst e ∧
    Problem18ClaudeIMPSlots20261001.NoVar wcCnt e

theorem copyBlock_run {B : Nat} (src dst : String) (hsd : src ≠ dst) (σ : Env)
    {s d n : Expr} {sv dv nv : Nat} (hcs : Clean s) (hcd : Clean d) (hcn : Clean n)
    (hs : s.evalB B σ = some sv) (hd : d.evalB B σ = some dv) (hn : n.evalB B σ = some nv)
    (hsl : sv + nv ≤ (σ.arrs src).length) (hdl : dv + nv ≤ (σ.arrs dst).length)
    (hsB : (σ.arrs src).length < B) (hdB : (σ.arrs dst).length < B)
    (hval : ∀ j < nv, (σ.arrs src).getD (sv + j) 0 < B) (hB2 : 1 < B) :
    ∃ τ, Run B (copyBlock src dst s d n) σ τ (20 * nv + 13 + s.size + d.size + n.size) ∧
      (∀ x, x ∉ wcRegs → τ.vars x = σ.vars x) ∧
      (∀ a, a ≠ dst → τ.arrs a = σ.arrs a) ∧
      (τ.arrs dst).length = (σ.arrs dst).length ∧
      (∀ j, (τ.arrs dst).getD j 0 =
        if dv ≤ j ∧ j < dv + nv then (σ.arrs src).getD (sv + (j - dv)) 0
        else (σ.arrs dst).getD j 0) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  let σ1 := σ.setVar wcSrc sv
  let σ2 := σ1.setVar wcDst dv
  let σ3 := σ2.setVar wcCnt nv
  have h1 : Run B (.assign wcSrc s) σ σ1 (1 + s.size) := Run.assign hs
  have hd1 : d.evalB B σ1 = some dv := by
    rw [Problem18ClaudeIMPSlots20261001.evalB_setVar_noVar d hcd.1]; exact hd
  have h2 : Run B (.assign wcDst d) σ1 σ2 (1 + d.size) := Run.assign hd1
  have hn2 : n.evalB B σ2 = some nv := by
    rw [Problem18ClaudeIMPSlots20261001.evalB_setVar_noVar n hcn.2.1,
      Problem18ClaudeIMPSlots20261001.evalB_setVar_noVar n hcn.1]; exact hn
  have h3 : Run B (.assign wcCnt n) σ2 σ3 (1 + n.size) := Run.assign hn2
  obtain ⟨τ, hr, hv, hidx, ha, hl, hdata, hi, ho⟩ := wordCopy_run (B := B) src dst hsd σ3
    (s := sv) (d := dv) (n := nv) (by simp [σ3, σ2, σ1, Env.setVar, wcSrc, wcDst, wcCnt])
    (by simp [σ3, σ2, σ1, Env.setVar, wcDst, wcCnt])
    (by simp [σ3, Env.setVar]) hsl hdl hsB hdB hval hB2
  refine ⟨τ, (h1.seq (h2.seq (h3.seq hr))).mono (by omega), ?_, ha, hl, ?_, hi, ho⟩
  · intro x hx
    simp only [wcRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    rw [hv x hx.1]
    simp [σ3, σ2, σ1, Env.setVar, hx.2.1, hx.2.2.1, hx.2.2.2]
  · intro j; rw [hdata j]; rfl

theorem zeroBlock_run {B : Nat} (dst : String) (σ : Env)
    {d n : Expr} {dv nv : Nat} (hcn : Clean n)
    (hd : d.evalB B σ = some dv) (hn : n.evalB B σ = some nv)
    (hdl : dv + nv ≤ (σ.arrs dst).length) (hdB : (σ.arrs dst).length < B) (hB2 : 1 < B) :
    ∃ τ, Run B (zeroBlock dst d n) σ τ (20 * nv + 12 + d.size + n.size) ∧
      (∀ x, x ∉ wcRegs → τ.vars x = σ.vars x) ∧
      (∀ a, a ≠ dst → τ.arrs a = σ.arrs a) ∧
      (τ.arrs dst).length = (σ.arrs dst).length ∧
      (∀ j, (τ.arrs dst).getD j 0 =
        if dv ≤ j ∧ j < dv + nv then 0 else (σ.arrs dst).getD j 0) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  let σ2 := σ.setVar wcDst dv
  let σ3 := σ2.setVar wcCnt nv
  have h2 : Run B (.assign wcDst d) σ σ2 (1 + d.size) := Run.assign hd
  have hn2 : n.evalB B σ2 = some nv := by
    rw [Problem18ClaudeIMPSlots20261001.evalB_setVar_noVar n hcn.2.1]; exact hn
  have h3 : Run B (.assign wcCnt n) σ2 σ3 (1 + n.size) := Run.assign hn2
  obtain ⟨τ, hr, hv, hidx, ha, hl, hdata, hi, ho⟩ := zeroFill_run (B := B) dst σ3
    (d := dv) (n := nv) (by simp [σ3, σ2, Env.setVar, wcDst, wcCnt])
    (by simp [σ3, Env.setVar]) hdl hdB hB2
  refine ⟨τ, (h2.seq (h3.seq hr)).mono (by omega), ?_, ha, hl, ?_, hi, ho⟩
  · intro x hx
    simp only [wcRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    rw [hv x hx.1]
    simp [σ3, σ2, Env.setVar, hx.2.2.1, hx.2.2.2]
  · intro j; rw [hdata j]; rfl

/-! ## Semantic contents -/

variable {K : Type} [Field K] (F : FieldPresentation K)

/-- `n` field values `v` stored as coordinate words at word offset `off` of `arr`. -/
def Vals (arr : String) (σ : Env) (off n : Nat) (v : Nat → K) : Prop :=
  ∀ i < n, ∀ t : Fin F.e, (σ.arrs arr).getD (off + F.e * i + t.val) 0 =
    (F.coordinate (v i) t).val

/-- `n` field values decoded from native slots `base + e*i`. -/
def MemVals (σ : Env) (base n : Nat) (v : Nat → K) : Prop :=
  ∀ i < n, decode F (slice F σ canonical (base + F.e * i)) = v i

theorem coords_of_canonical {w : Fin F.e → Nat} (hw : Canonical F w) {x : K}
    (hx : decode F w = x) : ∀ t, w t = (F.coordinate x t).val := by
  have hc : Canonical F (fun t => (F.coordinate x t).val) := fun t => (F.coordinate x t).isLt
  have h := (decode_injective F hw hc).mp (by rw [hx, decode_coordinates])
  intro t; exact congrFun h t

theorem decode_of_coords {w : Fin F.e → Nat} {x : K}
    (h : ∀ t, w t = (F.coordinate x t).val) : decode F w = x := by
  have : w = fun t => (F.coordinate x t).val := funext h
  rw [this, decode_coordinates]

theorem index_split {e i t n : Nat} (ht : t < e) (hi : i < n) : e * i + t < e * n := by
  have := Nat.mul_le_mul_left e (Nat.succ_le_of_lt hi)
  rw [Nat.mul_succ] at this; omega

/-- Values in canonical native memory become coordinate words after a copy. -/
theorem vals_of_copy {σ τ : Env} {src dst : String} {m off n : Nat} {v : Nat → K}
    (hcan : ∀ j < F.e * n, (σ.arrs src).getD (m + j) 0 < F.p)
    (hval : ∀ i < n, decode F (fun t : Fin F.e => (σ.arrs src).getD (m + F.e * i + t.val) 0) = v i)
    (hdata : ∀ j, (τ.arrs dst).getD j 0 =
        if off ≤ j ∧ j < off + F.e * n then (σ.arrs src).getD (m + (j - off)) 0
        else (σ.arrs dst).getD j 0) :
    Vals F dst τ off n v := by
  intro i hi t
  have hs := index_split (e := F.e) t.isLt hi
  rw [hdata, if_pos (by omega)]
  have hcanon : Canonical F (fun t : Fin F.e => (σ.arrs src).getD (m + F.e * i + t.val) 0) := by
    intro t'
    have := index_split (e := F.e) t'.isLt hi
    have h := hcan (F.e * i + t'.val) this
    rwa [← Nat.add_assoc] at h
  have h := coords_of_canonical F hcanon (hval i hi) t
  rw [show m + (off + F.e * i + t.val - off) = m + F.e * i + t.val by omega]
  exact h

/-- Coordinate words copied into an array decode to the stored values. -/
theorem decode_of_copy {σ τ : Env} {src dst : String} {s d n : Nat} {v : Nat → K}
    (hv : Vals F src σ s n v)
    (hdata : ∀ j, (τ.arrs dst).getD j 0 =
        if d ≤ j ∧ j < d + F.e * n then (σ.arrs src).getD (s + (j - d)) 0
        else (σ.arrs dst).getD j 0) :
    ∀ i < n, decode F (fun t : Fin F.e => (τ.arrs dst).getD (d + F.e * i + t.val) 0) = v i := by
  intro i hi
  apply decode_of_coords
  intro t
  have hs := index_split (e := F.e) t.isLt hi
  rw [hdata, if_pos (by omega), show s + (d + F.e * i + t.val - d) = s + F.e * i + t.val by omega]
  exact hv i hi t

theorem vals_frame {σ τ : Env} {arr : String} {off n : Nat} {v : Nat → K}
    (hv : Vals F arr σ off n v) (h : τ.arrs arr = σ.arrs arr) : Vals F arr τ off n v := by
  intro i hi t; rw [h]; exact hv i hi t

/-- Bank values are canonical words. -/
theorem vals_lt {σ : Env} {arr : String} {off n : Nat} {v : Nat → K}
    (hv : Vals F arr σ off n v) : ∀ j < F.e * n, (σ.arrs arr).getD (off + j) 0 < F.p := by
  intro j hj
  have he := F.degree_pos
  have hi : j / F.e < n := by
    rw [Nat.div_lt_iff_lt_mul he]; rw [Nat.mul_comm] at hj; exact hj
  have ht : j % F.e < F.e := Nat.mod_lt _ he
  have hj' : off + j = off + F.e * (j / F.e) + (⟨j % F.e, ht⟩ : Fin F.e).val := by
    simp only; rw [Nat.add_assoc, Nat.div_add_mod]
  rw [hj', hv _ hi]
  exact (F.coordinate _ _).isLt

end Mathproof.Problem18PairLargeBank20261004
end

-- Module 1529/1686: Mathproof.Meta.Problem18PairLargeStage20261004
section
/-!
# PAIR-LARGE: stage boundary invariant, reset, load and store

Every stage of the pair program starts from `Glob` (fixed field registers, the
modulus in native memory, fixed array lengths), resets native memory above the
modulus, loads its inputs from the bank, runs one certified machine, and stores
its outputs back to the bank.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Mathproof.Problem18PairLargeStage20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Mathproof.Problem18PairLargeWords20261004 Mathproof.Problem18PairLargeBank20261004

variable {K : Type} [Field K] (F : FieldPresentation K)

structure Glob (W Sn bankLen : Nat) (σ : Env) : Prop where
  e_reg : σ.vars canonical.e = F.e
  p_reg : σ.vars canonical.p = F.p
  mod_reg : σ.vars canonical.modBase = 0
  modulus : ∀ i : Fin F.e, (σ.arrs canonical.mem).getD i.val 0 = (F.modulus i).val
  mem_len : (σ.arrs canonical.mem).length = F.e + 1 + Sn * F.e
  mem_word : (σ.arrs canonical.mem).length < W
  scratch_fit : 16 * (F.e + 1) ≤ (σ.arrs canonical.scratch).length
  scratch_word : (σ.arrs canonical.scratch).length < W
  bank_len : (σ.arrs bank).length = bankLen
  bank_word : bankLen < W
  arith : (F.p + 1) ^ 2 < W
  inv : (F.p + 1) ^ (F.e + 1) < W

/-- `Glob` only depends on three registers and the lengths/modulus of arrays. -/
theorem Glob.transfer {W Sn bankLen : Nat} {σ τ : Env} (h : Glob F W Sn bankLen σ)
    (he : τ.vars canonical.e = σ.vars canonical.e) (hp : τ.vars canonical.p = σ.vars canonical.p)
    (hm : τ.vars canonical.modBase = σ.vars canonical.modBase)
    (hmod : ∀ i : Fin F.e, (τ.arrs canonical.mem).getD i.val 0 =
      (σ.arrs canonical.mem).getD i.val 0)
    (hlen : ∀ arr, (τ.arrs arr).length = (σ.arrs arr).length) : Glob F W Sn bankLen τ :=
  { e_reg := he.trans h.e_reg, p_reg := hp.trans h.p_reg, mod_reg := hm.trans h.mod_reg,
    modulus := fun i => (hmod i).trans (h.modulus i),
    mem_len := (hlen _).trans h.mem_len, mem_word := (hlen _) ▸ h.mem_word,
    scratch_fit := (hlen canonical.scratch).symm ▸ h.scratch_fit,
    scratch_word := (hlen canonical.scratch).symm ▸ h.scratch_word,
    bank_len := (hlen _).trans h.bank_len, bank_word := h.bank_word,
    arith := h.arith, inv := h.inv }

theorem Glob.valid {W Sn bankLen : Nat} {σ : Env} (h : Glob F W Sn bankLen σ)
    (hcoef : ∀ j < (σ.arrs canonical.mem).length, (σ.arrs canonical.mem).getD j 0 < F.p) :
    ValidMemory F W σ where
  degree := h.e_reg
  prime := h.p_reg
  arithmetic_word := h.arith
  inverse_word := h.inv
  memory_word := h.mem_word
  scratch_word := h.scratch_word
  scratch_fit := by have := h.scratch_fit; omega
  modulus_fit := by rw [h.mod_reg, h.mem_len]; omega
  modulus_value := by
    intro i
    simp only [Problem18IMPFieldMultiplication20261001.sourceCoeff, h.mod_reg, Nat.zero_add]
    exact h.modulus i
  coefficients := hcoef

/-! ## Reset -/

def memTail : String := "P18.pair.memTail"

def reset : Com := zeroBlock canonical.mem (.var canonical.e) (.var memTail)

theorem reset_run {W Sn bankLen : Nat} {σ : Env} (h : Glob F W Sn bankLen σ)
    (ht : σ.vars memTail = 1 + Sn * F.e) :
    ∃ τ, Run W reset σ τ (20 * (1 + Sn * F.e) + 14) ∧
      Glob F W Sn bankLen τ ∧ ValidMemory F W τ ∧
      (∀ j, F.e ≤ j → (τ.arrs canonical.mem).getD j 0 = 0) ∧
      (∀ x, x ∉ wcRegs → τ.vars x = σ.vars x) ∧
      (∀ a, a ≠ canonical.mem → τ.arrs a = σ.arrs a) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hlen := h.mem_len
  have hw := h.mem_word
  have hB2 : 1 < W := by have := F.degree_pos; omega
  obtain ⟨τ, hr, hv, ha, hl, hd, hi, ho⟩ := zeroBlock_run (B := W) canonical.mem σ
    (d := .var canonical.e) (n := .var memTail) (dv := F.e) (nv := 1 + Sn * F.e)
    (by refine ⟨?_, ?_, ?_⟩ <;> simp [Problem18ClaudeIMPSlots20261001.NoVar] <;> decide)
    (by rw [← h.e_reg]; exact evalB_var (by rw [h.e_reg]; omega))
    (by rw [← ht]; exact evalB_var (by rw [ht]; omega))
    (by omega) hw hB2
  have hregs : ∀ x ∈ [canonical.e, canonical.p, canonical.modBase], x ∉ wcRegs := by decide
  have hG : Glob F W Sn bankLen τ := Glob.transfer F h
    (hv _ (hregs _ (by simp))) (hv _ (hregs _ (by simp))) (hv _ (hregs _ (by simp)))
    (by intro i; rw [hd, if_neg (by have := i.isLt; omega)])
    (by intro arr; by_cases harr : arr = canonical.mem
        · subst harr; exact hl
        · rw [ha arr harr])
  have hzero : ∀ j, F.e ≤ j → (τ.arrs canonical.mem).getD j 0 = 0 := by
    intro j hj
    rw [hd]
    by_cases hjl : j < F.e + (1 + Sn * F.e)
    · rw [if_pos ⟨hj, hjl⟩]
    · rw [if_neg (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by omega)]; rfl
  refine ⟨τ, hr.mono (by simp [Expr.size]), hG, hG.valid F ?_, hzero, hv, ha, hi, ho⟩
  intro j hj
  by_cases hje : F.e ≤ j
  · rw [hzero j hje]; exact F.prime.pos
  · have := hG.modulus ⟨j, by omega⟩
    simp only at this
    rw [this]; exact (F.modulus _).isLt

/-! ## Load: bank words into native memory -/

theorem load_run {W Sn bankLen : Nat} {σ : Env} (hG : Glob F W Sn bankLen σ)
    (hV : ValidMemory F W σ) {s d n : Expr} {sv dv nv : Nat} {v : Nat → K}
    (hcs : Clean s) (hcd : Clean d) (hcn : Clean n)
    (hs : s.evalB W σ = some sv) (hd : d.evalB W σ = some dv)
    (hn : n.evalB W σ = some (F.e * nv))
    (hbank : Vals F bank σ sv nv v)
    (hsl : sv + F.e * nv ≤ bankLen) (hdlo : F.e ≤ dv)
    (hdl : dv + F.e * nv ≤ F.e + 1 + Sn * F.e) :
    ∃ τ, Run W (copyBlock bank canonical.mem s d n) σ τ
        (20 * (F.e * nv) + 13 + s.size + d.size + n.size) ∧
      Glob F W Sn bankLen τ ∧ ValidMemory F W τ ∧
      MemVals F τ dv nv v ∧
      (∀ j, (j < dv ∨ dv + F.e * nv ≤ j) →
        (τ.arrs canonical.mem).getD j 0 = (σ.arrs canonical.mem).getD j 0) ∧
      (∀ x, x ∉ wcRegs → τ.vars x = σ.vars x) ∧
      (∀ a, a ≠ canonical.mem → τ.arrs a = σ.arrs a) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hB2 : 1 < W := by have := hG.mem_word; have := hG.mem_len; have := F.degree_pos; omega
  have hp := F.prime.two_le
  have hlt := vals_lt F hbank
  obtain ⟨τ, hr, hv, ha, hl, hdata, hi, ho⟩ := copyBlock_run (B := W) bank canonical.mem
    bank_ne_mem σ hcs hcd hcn hs hd hn (by rw [hG.bank_len]; exact hsl)
    (by rw [hG.mem_len]; exact hdl) (by rw [hG.bank_len]; exact hG.bank_word) hG.mem_word
    (by
      intro j hj
      have h1 := hlt j hj
      have h2 : F.p < W := by
        have : F.p + 1 ≤ (F.p + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
        have := hG.arith; omega
      omega) hB2
  have hregs : ∀ x ∈ [canonical.e, canonical.p, canonical.modBase], x ∉ wcRegs := by decide
  have hG' : Glob F W Sn bankLen τ := Glob.transfer F hG
    (hv _ (hregs _ (by simp))) (hv _ (hregs _ (by simp))) (hv _ (hregs _ (by simp)))
    (by intro i; rw [hdata, if_neg (by have := i.isLt; omega)])
    (by intro arr; by_cases harr : arr = canonical.mem
        · subst harr; exact hl
        · rw [ha arr harr])
  have hframe : ∀ j, (j < dv ∨ dv + F.e * nv ≤ j) →
      (τ.arrs canonical.mem).getD j 0 = (σ.arrs canonical.mem).getD j 0 := by
    intro j hj; rw [hdata, if_neg (by omega)]
  refine ⟨τ, hr, hG', hG'.valid F ?_, ?_, hframe, hv, ha, hi, ho⟩
  · intro j hj
    rw [hdata]
    split_ifs with hin
    · have := hlt (j - dv) (by omega)
      exact this
    · exact hV.coefficients j (by rw [← hl]; exact hj)
  · intro i hi'
    have := decode_of_copy F hbank hdata i hi'
    exact this

/-! ## Store: canonical native slots into the bank -/

theorem store_run {W Sn bankLen : Nat} {σ : Env} (hG : Glob F W Sn bankLen σ)
    {s d n : Expr} {sv dv nv : Nat} {v : Nat → K}
    (hcs : Clean s) (hcd : Clean d) (hcn : Clean n)
    (hs : s.evalB W σ = some sv) (hd : d.evalB W σ = some dv)
    (hn : n.evalB W σ = some (F.e * nv))
    (hmem : MemVals F σ sv nv v)
    (hcan : ∀ j < F.e * nv, (σ.arrs canonical.mem).getD (sv + j) 0 < F.p)
    (hsl : sv + F.e * nv ≤ F.e + 1 + Sn * F.e)
    (hdl : dv + F.e * nv ≤ bankLen) :
    ∃ τ, Run W (copyBlock canonical.mem bank s d n) σ τ
        (20 * (F.e * nv) + 13 + s.size + d.size + n.size) ∧
      Glob F W Sn bankLen τ ∧
      Vals F bank τ dv nv v ∧
      (∀ j, (j < dv ∨ dv + F.e * nv ≤ j) →
        (τ.arrs bank).getD j 0 = (σ.arrs bank).getD j 0) ∧
      (∀ x, x ∉ wcRegs → τ.vars x = σ.vars x) ∧
      (∀ a, a ≠ bank → τ.arrs a = σ.arrs a) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hB2 : 1 < W := by have := hG.mem_word; have := hG.mem_len; have := F.degree_pos; omega
  have hpW : F.p < W := by
    have : F.p + 1 ≤ (F.p + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
    have := hG.arith; omega
  obtain ⟨τ, hr, hv, ha, hl, hdata, hi, ho⟩ := copyBlock_run (B := W) canonical.mem bank
    (Ne.symm bank_ne_mem) σ hcs hcd hcn hs hd hn (by rw [hG.mem_len]; exact hsl)
    (by rw [hG.bank_len]; exact hdl) hG.mem_word (by rw [hG.bank_len]; exact hG.bank_word)
    (by intro j hj; have := hcan j hj; omega) hB2
  have hregs : ∀ x ∈ [canonical.e, canonical.p, canonical.modBase], x ∉ wcRegs := by decide
  have hG' : Glob F W Sn bankLen τ := Glob.transfer F hG
    (hv _ (hregs _ (by simp))) (hv _ (hregs _ (by simp))) (hv _ (hregs _ (by simp)))
    (by intro i; rw [ha _ (Ne.symm bank_ne_mem)])
    (by intro arr; by_cases harr : arr = bank
        · subst harr; exact hl
        · rw [ha arr harr])
  refine ⟨τ, hr, hG', ?_, ?_, hv, ha, hi, ho⟩
  · exact vals_of_copy F hcan (fun i hi' => hmem i hi') hdata
  · intro j hj; rw [hdata, if_neg (by omega)]

end Mathproof.Problem18PairLargeStage20261004
end

-- Module 1538/1686: Mathproof.Meta.Problem18ScaledFinalFactor20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Exact final-factor tests with unnormalized outer factors. Normalizing scalars
are existential correctness witnesses, not algorithmic root-search inputs. -/
namespace Mathproof.Problem18ScaledFinalFactor20260930
open Matrix
open Problem18OrthogonalAssembly Problem18Assembly
open Problem18MarkedRecovery20260929 Problem18FiniteSymmetricRecovery20260929
open Mathproof.Problem18FinalFactor20260930 Mathproof.Problem18UnitaryFinalFactor20260930
variable {K : Type*} [Field K] [Fintype K]

theorem scaled_matrix_ker {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix (Fin n) ι K) (u : K) (hu : u ≠ 0) :
    LinearMap.ker (u • H).toLin' = LinearMap.ker H.toLin' := by
  rw [map_smul]
  exact LinearMap.ker_smul H.toLin' u hu

theorem scaled_orthogonal_gram {n : ℕ} {ι : Type*} [Fintype ι]
    (H : Matrix (Fin n) ι K) (u : K) :
    (u • H).transpose * (u • H) = (u * u) • (H.transpose * H) := by
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

theorem scaled_marked_factor_iff {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H D : Matrix (Fin n) ι K) (u s : K) (hs : u * u = s) :
    (∃ R : Matrix (Fin n) (Fin n) K, IsOrthogonal R ∧ R * (u • H) = D) ↔
      LinearMap.ker (augment (u • H).toLin' (standardMarker n)) =
        LinearMap.ker (augment D.toLin' (standardMarker n)) ∧
      s • (H.transpose * H) = D.transpose * D := by
  rw [final_orthogonal_factor_iff, scaled_orthogonal_gram, hs]

theorem odd_final_factor_iff [NeZero (2 : K)]
    {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H D : Matrix (Fin n) ι K) :
    (∃ R : Matrix (Fin n) (Fin n) K, IsOrthogonal R ∧ R * H = D) ↔
      LinearMap.ker H.toLin' = LinearMap.ker D.toLin' ∧
      H.transpose * H = D.transpose * D := by
  rw [final_orthogonal_factor_iff]
  simp only [standardMarker, recoveryMarker, dif_neg (NeZero.ne (2 : K)), augment_zero_ker_iff]

/-- Odd orthogonal final recovery needs a square test, never a constructed root. -/
theorem scaled_odd_factor_iff [NeZero (2 : K)]
    {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H D : Matrix (Fin n) ι K) (s : K) (hs : s ≠ 0) :
    (∃ u : K, u * u = s ∧ ∃ R : Matrix (Fin n) (Fin n) K,
      IsOrthogonal R ∧ R * (u • H) = D) ↔
      IsSquare s ∧ LinearMap.ker H.toLin' = LinearMap.ker D.toLin' ∧
        s • (H.transpose * H) = D.transpose * D := by
  constructor
  · rintro ⟨u, hu, hR⟩
    have hu0 : u ≠ 0 := by intro hz; apply hs; simp [← hu, hz]
    have h := (odd_final_factor_iff (u • H) D).mp hR
    rw [scaled_matrix_ker H u hu0, scaled_orthogonal_gram, hu] at h
    exact ⟨⟨u, hu.symm⟩, h⟩
  · rintro ⟨⟨u, hu⟩, hk, hg⟩
    have hu0 : u ≠ 0 := by intro hz; apply hs; simp [hu, hz]
    refine ⟨u, hu.symm, (odd_final_factor_iff (u • H) D).mpr ?_⟩
    simpa only [scaled_matrix_ker H u hu0, scaled_orthogonal_gram, ← hu] using And.intro hk hg

section Unitary
variable [StarRing K] {F : Type*} [Field F] [Fintype F] [Algebra F K]

theorem scaled_unitary_gram {n : ℕ} {ι : Type*} [Fintype ι]
    (H : Matrix (Fin n) ι K) (u : K) :
    (u • H)ᴴ * (u • H) = (star u * u) • (Hᴴ * H) := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

theorem exists_scalar_norm
    (hcard : Nat.card K = Nat.card F ^ 2)
    (hstar : ∀ x : K, star x = x ^ Nat.card F)
    (s : K) (hs : s ≠ 0) (hfix : star s = s) :
    ∃ u : K, u ≠ 0 ∧ star u * u = s := by
  obtain ⟨a, ha⟩ := Problem18HermitianWitt20260929.hermitian_scalar_normalizer
    hcard hstar s⁻¹ (inv_ne_zero hs) (by simp [hfix])
  refine ⟨a, Units.ne_zero a, ?_⟩
  have h := congrArg (fun z : K => z * s) ha
  simpa only [mul_assoc, inv_mul_cancel₀ hs, mul_one, one_mul] using h

/-- The unitary final test has no root-extraction or full-rank premise. -/
theorem scaled_unitary_factor_iff
    (hcard : Nat.card K = Nat.card F ^ 2)
    (hstar : ∀ x : K, star x = x ^ Nat.card F)
    {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H D : Matrix (Fin n) ι K) (s : K) (hs : s ≠ 0) (hfix : star s = s) :
    (∃ u : K, star u * u = s ∧ ∃ R : Matrix (Fin n) (Fin n) K,
      IsUnitary R ∧ R * (u • H) = D) ↔
      LinearMap.ker H.toLin' = LinearMap.ker D.toLin' ∧ s • (Hᴴ * H) = Dᴴ * D := by
  constructor
  · rintro ⟨u, hu, hR⟩
    have hu0 : u ≠ 0 := by intro hz; apply hs; simp [← hu, hz]
    have h := (final_unitary_factor_iff hcard hstar (u • H) D).mp hR
    simpa only [scaled_matrix_ker H u hu0, scaled_unitary_gram, hu] using h
  · rintro ⟨hk, hg⟩
    obtain ⟨u, hu0, hu⟩ := exists_scalar_norm hcard hstar s hs hfix
    refine ⟨u, hu, (final_unitary_factor_iff hcard hstar (u • H) D).mpr ?_⟩
    simpa only [scaled_matrix_ker H u hu0, scaled_unitary_gram, hu] using And.intro hk hg

end Unitary
end Mathproof.Problem18ScaledFinalFactor20260930
end

-- Module 1603/1686: Mathproof.Meta.Problem18IMPFieldBitBounds20261001
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Mathproof.Problem18IMPFieldBitBounds20261001
open Problem18AllFormatRoot20260930
open Problem18IMPFieldPowerInitialization20261001 Problem18IMPFieldPrimitives20261001
open Problem18IMPFixedCoordinates20261001 Problem18IMPFieldProgram20261001
open Lax51.BinaryWordEncoding

variable {K : Type} [Field K] (F : FieldPresentation K)

theorem input_parameters_le (a b : K) (q : Nat) :
    F.e≤bitSize (fieldInput F a b q) ∧ F.p.size≤bitSize (fieldInput F a b q) ∧
    q.size≤bitSize (fieldInput F a b q) := by
  have hl:=Lax51Proofs.Encoding.length_le_bitSize (fieldInput F a b q)
  rw [fieldInput_length] at hl
  have hp:=Lax51Proofs.Encoding.bits_length_add_one_le_bitSize_of_mem
    (show F.p∈fieldInput F a b q by simp [fieldInput])
  have hq:=Lax51Proofs.Encoding.bits_length_add_one_le_bitSize_of_mem
    (show q∈fieldInput F a b q by simp [fieldInput])
  rw [Nat.size_eq_bits_len] at hp hq
  omega

theorem fieldWordWidth_le {L q : Nat} (he : F.e≤L) (hp : F.p.size≤L) (hq : q.size≤L) :
    fieldWordWidth F.p F.e (16*(F.e+1)) q≤100*(L+1)^2 := by
  have hs : (16*(F.e+1)).size≤16*(F.e+1) := Nat.size_le.mpr (Nat.lt_two_pow_self)
  have hm:=Nat.mul_le_mul (Nat.add_le_add_right he 1) (Nat.add_le_add_right hp 1)
  unfold fieldWordWidth
  nlinarith only [hs,hm,he,hq]

theorem primitive_cost_le (op : Primitive) {L q : Nat}
    (he : F.e≤L) (hp : F.p.size≤L) (hq : q.size≤L) :
    op.cost F q≤1000000*(L+1)^4 := by
  have hpos : 1≤L+1 := by omega
  have hsq : (F.e+1)^2≤(L+1)^2 := Nat.pow_le_pow_left (by omega) 2
  have he1 : F.e+1≤(L+1)^2 := by nlinarith only [he]
  have hq1 : q.size+1≤(L+1)^2 := by nlinarith only [hq]
  have hm:=Nat.mul_le_mul he (Nat.add_le_add_right hp 1)
  have hinv : F.e*(F.p.size+1)+1≤(L+1)^2 := by nlinarith only [hm]
  have hpow:=Nat.mul_le_mul hsq hq1
  have hiv:=Nat.mul_le_mul hsq hinv
  have hsq4 : (L+1)^2≤(L+1)^4 := Nat.pow_le_pow_right (by omega) (by decide)
  cases op with
  | point op=>simp only [Primitive.cost]; nlinarith only [he1,hsq4]
  | multiply=>simp only [Primitive.cost]; nlinarith only [hsq,hsq4]
  | power=>simp only [Primitive.cost]; nlinarith only [hpow]
  | inverse=>simp only [Primitive.cost]; nlinarith only [hiv]

/-- A uniform polynomial number of bits suffices for all actual macro intermediate words. -/
theorem input_word_conditions (a b : K) (q : Nat) :
    let L:=bitSize (fieldInput F a b q)
    let B:=2^(100*(L+1)^2+L+1)
    16*(F.e+1)<B ∧ q<B ∧ (F.p+1)^2<B ∧ (F.p+1)^(F.e+1)<B := by
  dsimp only
  obtain ⟨he,hp,hq⟩:=input_parameters_le F a b q
  have hw:=fieldWordWidth_le F he hp hq
  have hm : fieldWordBound F.p F.e (16*(F.e+1)) q≤
      2^(100*(bitSize (fieldInput F a b q)+1)^2+bitSize (fieldInput F a b q)+1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨hmemory,hexp,harith,hinv⟩:=fieldWord_conditions F.p F.e (16*(F.e+1)) q F.degree_pos
  exact ⟨hmemory.trans_le hm,hexp.trans_le hm,harith.trans_le hm,hinv.trans_le hm⟩

end Mathproof.Problem18IMPFieldBitBounds20261001
end

-- Module 1604/1686: Mathproof.Meta.Problem18IMPFieldExecution20261001
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
namespace Mathproof.Problem18IMPFieldExecution20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930
open Problem18IMPFieldLayout20261001 Problem18IMPFieldAddition20261001
open Problem18IMPFieldEquality20261001
open Problem18IMPFieldPresentation20261001 Problem18IMPFieldPowerInitialization20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldIO20261001
open Problem18IMPFieldProgram20261001 Problem18IMPFieldLoadedMemory20261001

variable {K : Type} [Field K] (F : FieldPresentation K)

theorem finish_primitive_run (op : Primitive) {B : Nat} (σ : Env) (x : K)
    (h : ValidMemory F B σ) (ho : Fits F σ (σ.vars canonical.outBase))
    (hx : decode F (slice F σ canonical (σ.vars canonical.outBase))=x) :
    ∃τ,Run B (finish (.primitive op)) σ τ (30*(F.e+1)) ∧ τ.out=σ.out++coefficients F x := by
  let ξ:=σ.setVar canonical.flag F.e
  have hpB : F.p<B := by have hh:=h.arithmetic_word; nlinarith only [hh]
  have heB:=h.degree_word
  have hv : (Expr.var canonical.e).evalB B σ=some F.e := by
    simpa only [h.degree] using evalB_var (σ:=σ) (x:=canonical.e) (by rw [h.degree]; exact heB)
  have heval : (Expr.mul (.lit 1) (.var canonical.e)).evalB B σ=some F.e := by
    simpa [Bop.apply] using evalB_bin (op:=Bop.mul) (evalB_lit (by have he:=F.degree_pos; omega : 1<B)) hv
      (by change 1*F.e<B; simpa using heB)
  have hc : slice F σ canonical (σ.vars canonical.outBase)=fun i=>(F.coordinate x i).val :=
    (decode_injective F (h.slice_canonical _ ho) (fun i=>(F.coordinate x i).isLt)).mp
      (hx.trans (decode_coordinates F x).symm)
  have hwrite:=writeBlock_run outputNames (by unfold Names.Valid outputNames canonical; decide) ξ (coefficients F x)
    (by simpa [coefficients] using heB)
    (by simp [ξ,outputNames,canonical,coefficients])
    (by simpa [ξ,outputNames,canonical,coefficients] using ho)
    (by simpa [ξ,outputNames] using h.memory_word)
    (fun v hv=>(coefficients_bound F x v hv).trans hpB) (by
      intro j hj
      have hj' : j<F.e := by simpa [coefficients] using hj
      have hh:=congrFun hc ⟨j,hj'⟩
      rw [coefficients_get F x ⟨j,hj'⟩]
      simpa [slice,ξ,outputNames,canonical] using hh)
  refine ⟨_,((Run.assign (x:=canonical.flag) heval).seq hwrite.1).mono ?_,?_⟩
  · simp [Expr.size,Expr.mul,coefficients]; omega
  · simpa [ξ] using hwrite.2

/-- Reassociate actual execution derivations; no equivalence of abstract cost annotations is used. -/
theorem append_loader {B t u : Nat} {σ μ τ : Env} {c : Com}
    (h : Run B (.seq readHeader (.seq initializePointers loadCoefficients)) σ μ t)
    (hc : Run B c μ τ u) :
    Run B (.seq readHeader (.seq initializePointers (.seq loadCoefficients c))) σ τ (t+u) := by
  obtain ⟨k,hk,hbs⟩:=h
  obtain ⟨l,hl,hcs⟩:=hc
  cases hbs with
  | seq hhead htail=>
    cases htail with
    | seq hpointers hload=>
      exact ⟨_,by omega,.seq hhead (.seq hpointers (.seq hload hcs))⟩

/-- The actual encoded input parser, primitive field macro, and output writer run end to end. -/
theorem primitive_program_run (op : Primitive) (a b : K) (q B : Nat)
    (hmem : 16*(F.e+1)<B) (hq : q<B)
    (harith : (F.p+1)^2<B) (hinverse : (F.p+1)^(F.e+1)<B) :
    ∃τ,Run B (fieldProgram (.primitive op)) (initialState F a b q) τ
        (230*(F.e+1)+op.cost F q) ∧ τ.out=coefficients F (op.value q a b) := by
  have hp : F.p<B := by nlinarith only [harith]
  have hload:=load_run F a b q B hmem hp
  have hvalid:=fieldState_valid F a b q B hmem harith hinverse
  have hv:=fieldState_vars F a b q
  have hl:=fieldState_lengths F a b q
  have ha : Fits F (fieldState F a b q) ((fieldState F a b q).vars canonical.aBase) := by
    change _+F.e≤_
    rw [hv.2.2.2.2.1,hl.1]; omega
  have hb : Fits F (fieldState F a b q) ((fieldState F a b q).vars canonical.bBase) := by
    change _+F.e≤_
    rw [hv.2.2.2.2.2.1,hl.1]; omega
  have ho : Fits F (fieldState F a b q) ((fieldState F a b q).vars canonical.outBase) := by
    change _+F.e≤_
    rw [hv.2.2.2.2.2.2.1,hl.1]; omega
  have hoa : Disjoint F ((fieldState F a b q).vars canonical.outBase)
      ((fieldState F a b q).vars canonical.aBase) := by
    right; rw [hv.2.2.2.2.1,hv.2.2.2.2.2.2.1]; omega
  have hob : Disjoint F ((fieldState F a b q).vars canonical.outBase)
      ((fieldState F a b q).vars canonical.bBase) := by
    right; rw [hv.2.2.2.2.2.1,hv.2.2.2.2.2.2.1]; omega
  have hom : Disjoint F ((fieldState F a b q).vars canonical.outBase)
      ((fieldState F a b q).vars canonical.modBase) := by
    right; rw [hv.2.2.2.1,hv.2.2.2.2.2.2.1]; omega
  obtain ⟨μ,hr,hm,hvalue,hframe,hpreserves⟩:=primitive_run_preserving op hvalid ha hb ho hoa hob hom
    (by rw [hv.2.2.1]; exact hq)
  have houtptr : μ.vars canonical.outBase=(fieldState F a b q).vars canonical.outBase :=
    hpreserves.1 _ (by decide)
  have houtfit : Fits F μ (μ.vars canonical.outBase) := by
    change _+F.e≤_
    rw [houtptr,hpreserves.2.2.1]; exact ho
  have hdecode : decode F (slice F μ canonical (μ.vars canonical.outBase))=op.value q a b := by
    rw [houtptr]
    rw [hv.2.2.1,hv.2.2.2.2.1,hv.2.2.2.2.2.1,
      (fieldState_decodes F a b q).1,(fieldState_decodes F a b q).2] at hvalue
    exact hvalue
  obtain ⟨τ,hfinish,houtput⟩:=finish_primitive_run F op μ (op.value q a b) hm houtfit hdecode
  rw [hv.2.2.1] at hr
  have hrun:=append_loader hload (hr.seq hfinish)
  refine ⟨τ,hrun.mono (by omega),?_⟩
  rw [hpreserves.2.2.2.2,(fieldState_tapes F a b q).2,List.nil_append] at houtput
  exact houtput

/-- The equality branch reads the same concrete input and emits exactly one Boolean word. -/
theorem equality_program_run [DecidableEq K] (a b : K) (q B : Nat)
    (hmem : 16*(F.e+1)<B) (harith : (F.p+1)^2<B) (hinverse : (F.p+1)^(F.e+1)<B) :
    ∃τ,Run B (fieldProgram .equality) (initialState F a b q) τ (1300*(F.e+1)) ∧
      τ.out=[if a=b then 1 else 0] := by
  classical
  have hp : F.p<B := by nlinarith only [harith]
  have hload:=load_run F a b q B hmem hp
  have hvalid:=fieldState_valid F a b q B hmem harith hinverse
  have hv:=fieldState_vars F a b q
  have hl:=fieldState_lengths F a b q
  have ha : Fits F (fieldState F a b q) ((fieldState F a b q).vars canonical.aBase) := by
    change _+F.e≤_
    rw [hv.2.2.2.2.1,hl.1]; omega
  have hb : Fits F (fieldState F a b q) ((fieldState F a b q).vars canonical.bBase) := by
    change _+F.e≤_
    rw [hv.2.2.2.2.2.1,hl.1]; omega
  have heqRun:=eqRoutine_run canonical (B:=B) (fieldState F a b q) (by decide)
    (by decide) (by rw [hv.2.1]; exact hvalid.degree_word)
    (by rw [hv.1]; exact harith) hvalid.memory_word
    (by rw [hv.2.1]; exact ha) (by rw [hv.2.1]; exact hb) (by
      intro j hj
      rw [hv.2.1] at hj
      simp only [entryA,entryB,hv.1]
      exact ⟨hvalid.coefficients _ (by have hh:=ha; omega),
        hvalid.coefficients _ (by have hh:=hb; omega)⟩)
  let μ:=eqState (fieldState F a b q) canonical ((fieldState F a b q).vars canonical.e)
  have hflag : μ.vars canonical.flag≤1 := by
    simp only [μ,eqState,vars_setVar,ite_true]
    split <;> omega
  have heq : μ.vars canonical.flag=1 ↔ a=b := by
    have hh:=equality_decodes F canonical (fieldState F a b q) hv.2.1
      (hvalid.slice_canonical _ ha) (hvalid.slice_canonical _ hb)
    rw [hv.2.2.2.2.1,hv.2.2.2.2.2.1,(fieldState_decodes F a b q).1,
      (fieldState_decodes F a b q).2] at hh
    exact hh
  have hvalue : μ.vars canonical.flag=if a=b then 1 else 0 := by
    by_cases he:a=b
    · simpa only [if_pos he] using heq.mpr he
    · have hn:=mt heq.mp he
      simp only [if_neg he]; omega
  have hout : μ.out=[] := by simp [μ,eqState,(fieldState_tapes F a b q).2]
  have hw:=Run.write (evalB_var (B:=B) (σ:=μ) (x:=canonical.flag) (by omega))
  have hrun:=append_loader hload (heqRun.seq hw)
  refine ⟨_,hrun.mono ?_,?_⟩
  · rw [hv.2.1]
    simp only [Expr.size]
    omega
  · simp only [hvalue,hout,List.nil_append]

end Mathproof.Problem18IMPFieldExecution20261001
end

-- Module 1659/1686: Mathproof.Meta.Problem18P351ClaudeMatrixPower20261003
section
/-!
# Binary matrix power on resident workspace slots

A literal IMP program computing `D^e` for an `n×n` matrix `D` stored in a
workspace slot, with `e` read from a runtime register, by square-and-multiply.
Every product is the certified native product
`Problem18P34AssemblyMatrixMultiply20261003.program`; copies between slots are
explicit loops proved here.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
namespace Mathproof.Problem18P351ClaudeMatrixPower20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18ClaudeIMPSlots20261001
open Problem18IMPFieldPresentation20261001
open Problem18P34AssemblyMatrixGramSetup20261003

/-! ## Program -/

def exponentReg : String := "P351.claude.matrixPower.exponent"
def halfReg : String := "P351.claude.matrixPower.half"
def indexReg : String := "P351.claude.matrixPower.index"

/-- Slot numbers (relative to the workspace register `ws`) used by the program. -/
structure Layout where
  n : Nat
  input : Nat
  acc : Nat
  base : Nat
  copy : Nat
  out : Nat
  work : Nat

def slotAddr (s : Nat) : Expr := .bin .add (.var ws) (.bin .mul (.lit s) (.var canonical.e))
def cellAddr (s : Nat) : Expr := .bin .add (slotAddr s) (.var indexReg)
def wordCount (n : Nat) : Expr := .bin .mul (.lit (n*n)) (.var canonical.e)
def stride (n : Nat) : Expr := .bin .mul (.lit (n+1)) (.var canonical.e)

def copyBody (s d : Nat) : Com :=
  .seq (.store canonical.mem (cellAddr d) (.get canonical.mem (cellAddr s)))
    (.assign indexReg (.bin .add (.var indexReg) (.lit 1)))

/-- Copy the `n*n` field elements of slot block `s` onto slot block `d`. -/
def copyMatrix (n s d : Nat) : Com :=
  .seq (.assign indexReg (.lit 0))
    (.while (.lt (.var indexReg) (wordCount n)) (copyBody s d))

def diagonalTest (n : Nat) : Cond :=
  .eq (.var indexReg) (.bin .mul (.bin .div (.var indexReg) (stride n)) (stride n))

def identityBody (n a : Nat) : Com :=
  .seq (.ite (diagonalTest n) (.store canonical.mem (cellAddr a) (.lit 1))
      (.store canonical.mem (cellAddr a) (.lit 0)))
    (.assign indexReg (.bin .add (.var indexReg) (.lit 1)))

/-- Write the identity matrix into slot block `a`: word `j` is `1` exactly when
`(n+1)e` divides `j`, i.e. it is coordinate `0` of a diagonal entry. -/
def identityMatrix (n a : Nat) : Com :=
  .seq (.assign indexReg (.lit 0))
    (.while (.lt (.var indexReg) (wordCount n)) (identityBody n a))

/-- Native product `slot o := slot l * slot r`, workspace at slot `w`. -/
def productCall (n l r o w : Nat) : Com :=
  .seq (.assign adj (slotAddr l)) <| .seq (.assign src (slotAddr r)) <|
  .seq (.assign dst (slotAddr o)) <| .seq (.assign work (slotAddr w)) <|
  .seq (.assign height (.lit n)) <| .seq (.assign width (.lit n))
    Problem18P34AssemblyMatrixMultiply20261003.program

def multiplyStep (L : Layout) : Com :=
  .seq (productCall L.n L.acc L.base L.out L.work) (copyMatrix L.n L.out L.acc)

def squareStep (L : Layout) : Com :=
  .seq (copyMatrix L.n L.base L.copy) <|
  .seq (productCall L.n L.base L.copy L.out L.work)
    (copyMatrix L.n L.out L.base)

def body (L : Layout) : Com :=
  .seq (.assign halfReg (.bin .div (.var exponentReg) (.lit 2))) <|
  .seq (.ite (.eq (.var exponentReg) (.bin .mul (.var halfReg) (.lit 2))) .skip (multiplyStep L)) <|
  .seq (.assign exponentReg (.var halfReg))
    (.ite (.lt (.lit 0) (.var exponentReg)) (squareStep L) .skip)

def loop (L : Layout) : Com := .while (.lt (.lit 0) (.var exponentReg)) (body L)

def program (L : Layout) : Com :=
  .seq (copyMatrix L.n L.input L.base) (.seq (identityMatrix L.n L.acc) (loop L))

/-! ## Algebra -/

theorem step_invariant {M : Type} [Monoid M] (A X : M) (e : Nat) :
    (if e%2=1 then A*X else A) * (X*X)^(e/2) = A * X^e := by
  rw [← pow_two, ← pow_mul]
  rcases Nat.mod_two_eq_zero_or_one e with h0|h1
  · rw [if_neg (by omega)]
    congr 2
    omega
  · rw [if_pos h1, mul_assoc, ← pow_succ']
    congr 2
    omega

theorem size_half {e : Nat} (he : 0<e) : Nat.size (e/2)+1=Nat.size e := by
  apply le_antisymm
  · have h : Nat.size (e/2) < Nat.size e := by
      rw [Nat.lt_size]
      rcases Nat.eq_zero_or_pos (e/2) with h0|hp
      · rw [h0, Nat.size_zero, pow_zero]; omega
      · have hs : Nat.size (e/2)-1 < Nat.size (e/2) := by
          have := Nat.size_pos.mpr hp; omega
        have h2 := Nat.lt_size.mp hs
        have h3 : 2^(Nat.size (e/2)) = 2*2^(Nat.size (e/2)-1) := by
          rw [← pow_succ']; congr 1; have := Nat.size_pos.mpr hp; omega
        omega
    omega
  · rw [Nat.size_le, pow_succ]
    have := Nat.lt_size_self (e/2)
    omega

theorem decode_unit {K : Type} [Field K] (F : FieldPresentation K) :
    decode F (fun i => if i.val=0 then 1 else 0)=1 := by
  unfold decode
  rw [Finset.sum_eq_single ⟨0,F.degree_pos⟩]
  · simp
  · intro b _ hb
    have : b.val≠0 := fun h => hb (Fin.ext h)
    simp [this]
  · simp

theorem decode_zeros {K : Type} [Field K] (F : FieldPresentation K) :
    decode F (fun _ => 0)=0 := by
  simp [decode]

/-! ## Write sets of the native product -/

def savedScalars : List String :=
  [exponentReg,halfReg,indexReg,ws,canonical.modBase]

theorem product_saved : ∀x∈savedScalars,
    x∉scalarWrites Problem18P34AssemblyMatrixMultiply20261003.program := by decide

theorem product_arrays : ∀a∈arrayWrites Problem18P34AssemblyMatrixMultiply20261003.program,
    a=canonical.mem ∨ a=canonical.scratch := by decide

theorem ws_ne_index : ws≠indexReg := by decide
theorem e_ne_index : canonical.e≠indexReg := by decide

/-! ## Lists and addresses -/

theorem getD_set_self {l : List Nat} {i v : Nat} (h : i<l.length) : (l.set i v).getD i 0=v := by
  simp [List.getD, List.getElem?_set_self h]

theorem getD_set_ne {l : List Nat} {i j v : Nat} (h : i≠j) :
    (l.set i v).getD j 0=l.getD j 0 := by
  simp [List.getD, List.getElem?_set_ne h]

theorem getElem_some {l : List Nat} {i : Nat} (h : i<l.length) : l[i]?=some (l.getD i 0) := by
  simp [List.getD, List.getElem?_eq_getElem h]

theorem slotAddr_evalB {B s W E : Nat} {ρ : Env} (hw : ρ.vars ws=W)
    (he : ρ.vars canonical.e=E) (hE : 0<E) (hEB : E<B) (hb : W+s*E<B) :
    (slotAddr s).evalB B ρ=some (W+s*E) := by
  have hs : s ≤ s*E := Nat.le_mul_of_pos_right s hE
  have h1 : (Expr.var ws).evalB B ρ=some W := by rw [← hw]; exact evalB_var (by omega)
  have h2 : (Expr.var canonical.e).evalB B ρ=some E := by rw [← he]; exact evalB_var (by omega)
  have h3 := evalB_bin (op:=.mul) (evalB_lit (σ:=ρ) (show s<B by omega)) h2 (by show s*E<B; omega)
  exact evalB_bin (op:=.add) h1 h3 (by show W+s*E<B; omega)

theorem cellAddr_evalB {B s W E : Nat} {ρ : Env} (hw : ρ.vars ws=W)
    (he : ρ.vars canonical.e=E) (hE : 0<E) (hEB : E<B) (hb : W+s*E+ρ.vars indexReg<B) :
    (cellAddr s).evalB B ρ=some (W+s*E+ρ.vars indexReg) := by
  exact evalB_bin (op:=.add) (slotAddr_evalB hw he hE hEB (by omega)) (evalB_var (by omega))
    (by show W+s*E+ρ.vars indexReg<B; omega)

theorem wordCount_evalB {B n E : Nat} {ρ : Env} (he : ρ.vars canonical.e=E) (hE : 0<E)
    (hEB : E<B) (hN : n*n*E<B) : (wordCount n).evalB B ρ=some (n*n*E) := by
  have hn : n*n ≤ n*n*E := Nat.le_mul_of_pos_right _ hE
  have h2 : (Expr.var canonical.e).evalB B ρ=some E := by rw [← he]; exact evalB_var (by omega)
  exact evalB_bin (op:=.mul) (evalB_lit (show n*n<B by omega)) h2 (by show n*n*E<B; omega)

/-! ## A generic cell-filling loop -/

/-- The loop `index := 0; while index < n*n*e do body`, where each iteration
writes `f index` at `dv+index` and increments the index. -/
theorem fill_loop {B : Nat} (n : Nat) (body : Com) (σ : Env) {W E dv P : Nat} (f : Nat → Nat)
    (hw : σ.vars ws=W) (he : σ.vars canonical.e=E) (hE : 0<E) (hEB : E<B)
    (hdst : dv+n*n*E ≤ (σ.arrs canonical.mem).length)
    (hlen : (σ.arrs canonical.mem).length<B)
    (hbody : ∀ρ : Env, ρ.vars indexReg<n*n*E → ρ.vars ws=W → ρ.vars canonical.e=E →
      (ρ.arrs canonical.mem).length=(σ.arrs canonical.mem).length →
      (∀k,k<dv ∨ dv+ρ.vars indexReg ≤ k →
        (ρ.arrs canonical.mem).getD k 0=(σ.arrs canonical.mem).getD k 0) →
      Run B body ρ ((ρ.setArr canonical.mem (dv+ρ.vars indexReg) (f (ρ.vars indexReg))).setVar
        indexReg (ρ.vars indexReg+1)) P) :
    ∃τ, Run B (.seq (.assign indexReg (.lit 0))
        (.while (.lt (.var indexReg) (wordCount n)) body)) σ τ ((6+P)*(n*n*E)+8) ∧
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
  have hwc : ∀ρ, I ρ → (wordCount n).evalB B ρ=some (n*n*E) := by
    intro ρ h
    exact wordCount_evalB (by rw [h.2.1 _ e_ne_index, he]) hE hEB hNB
  have hdef : ∀ρ, I ρ → ∃v, (Cond.lt (.var indexReg) (wordCount n)).evalB B ρ=some v := by
    intro ρ h
    exact ⟨_, evalB_condLt (evalB_var (by have := h.1; omega)) (hwc ρ h)⟩
  have hstep : ∀ρ, I ρ → (Cond.lt (.var indexReg) (wordCount n)).evalB B ρ=some true →
      ∃τ, Run B body ρ τ P ∧ I τ ∧ V τ<V ρ := by
    intro ρ h ht
    obtain ⟨hi,hv,ha,hl,hpre,hout,hin,hou⟩ := h
    have htest := evalB_condLt (evalB_var (by omega : ρ.vars indexReg<B))
      (hwc ρ ⟨hi,hv,ha,hl,hpre,hout,hin,hou⟩)
    rw [ht] at htest
    have hlt : ρ.vars indexReg<n*n*E := by simpa using htest.symm
    refine ⟨_, hbody ρ hlt (by rw [hv _ ws_ne_index, hw]) (by rw [hv _ e_ne_index, he]) hl hout,
      ?_, ?_⟩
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
  · simp only [V, vars_setVar, if_pos rfl, eq_self_iff_true, if_true, ite_true, Nat.sub_zero, Cond.size, Expr.size, wordCount]
    nlinarith
  · intro k hk; exact hpre k (by omega)
  · intro k hk; exact hout k (by omega)
  · intro x hx
    exact hv x hx

/-! ## Diagonal arithmetic -/

theorem diag_iff {n E i j t : Nat} (hE : 0<E) (hi : i<n) (hj : j<n) (ht : t<E) :
    (E*(i*n+j)+t)%((n+1)*E)=0 ↔ (i=j ∧ t=0) := by
  constructor
  · intro h
    obtain ⟨c,hc⟩ := Nat.dvd_of_mod_eq_zero h
    have ht0 : t=0 := by
      have h1 : (t+E*(i*n+j))%E=t%E := Nat.add_mul_mod_self_left t E (i*n+j)
      have h2 : ((n+1)*E*c)%E=0 := by
        rw [Nat.mul_comm (n+1) E, Nat.mul_assoc]; exact Nat.mul_mod_right _ _
      rw [Nat.add_comm, hc, h2, Nat.mod_eq_of_lt ht] at h1
      exact h1.symm
    subst ht0
    have h3 : i*n+j=(n+1)*c := by
      have : E*(i*n+j)=E*((n+1)*c) := by rw [Nat.add_zero] at hc; rw [hc]; ring
      exact Nat.eq_of_mul_eq_mul_left hE this
    have hcn : c<n := by
      by_contra hc'
      push_neg at hc'
      have : (n+1)*n ≤ (n+1)*c := Nat.mul_le_mul_left _ hc'
      nlinarith
    have hic : i=c := by
      have e1 : (j+i*n)/n=i := by
        rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
      have e2 : (c+c*n)/n=c := by
        rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hcn, Nat.zero_add]
      have e3 : j+i*n=c+c*n := by rw [Nat.add_comm, h3]; ring
      rw [← e1, e3, e2]
    subst hic
    refine ⟨?_, rfl⟩
    nlinarith
  · rintro ⟨rfl, rfl⟩
    rw [Nat.add_zero, show E*(i*n+i)=(n+1)*E*i by ring]
    exact Nat.mul_mod_right _ _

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
    ValidMemory F B τ ∧ Slots F canonical ws S B τ := by
  constructor
  · refine ⟨?_,?_,hv.arithmetic_word,hv.inverse_word,?_,?_,?_,?_,?_,hcoef⟩
    · rw [he]; exact hv.degree
    · rw [hp]; exact hv.prime
    · rw [hlen]; exact hv.memory_word
    · rw [hscr]; exact hv.scratch_word
    · rw [hscr]; exact hv.scratch_fit
    · rw [hm, hlen]; exact hv.modulus_fit
    · intro i
      have := hv.modulus_value i
      unfold Problem18IMPFieldMultiplication20261001.sourceCoeff at this ⊢
      rw [hm, hmod i.val i.isLt]; exact this
  · obtain ⟨⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩,hws,hfit,hmodap,hcan,hsw⟩ := hs
    refine ⟨⟨h1,?_,?_,h4,h5,?_,?_,?_,?_,?_,?_,h12⟩,hws,?_,?_,?_,hsw⟩
    · rw [he]; exact h2
    · rw [hp]; exact h3
    · rw [hlen]; exact h6
    · rw [hscr]; exact h7
    · rw [hscr]; exact h8
    · rw [hm, hlen]; exact h9
    · intro i; rw [hm, hmod i.val i.isLt]; exact h10 i
    · rw [hx]; exact h11
    · rw [hw, hlen]; exact hfit
    · rw [hm, hw]; exact hmodap
    · intro s hs' i
      have hi := i.isLt
      have h := Nat.mul_le_mul_right F.e (Nat.succ_le_of_lt hs')
      rw [Nat.succ_mul] at h
      show (τ.arrs canonical.mem).getD (τ.vars ws+s*F.e+i.val) 0<F.p
      exact hcoef _ (by rw [hlen, hw]; omega)

theorem p_lt {B : Nat} {σ : Env} (hv : ValidMemory F B σ) : F.p<B := by
  have h := hv.arithmetic_word
  nlinarith

/-! ## Slot-level copy and identity -/

def Apart (x y k l : Nat) : Prop := x+k ≤ y ∨ y+l ≤ x

theorem apart_scale {x y k l : Nat} (E W : Nat) (h : Apart x y k l) :
    W+x*E+k*E ≤ W+y*E ∨ W+y*E+l*E ≤ W+x*E := by
  rcases h with h|h
  · left; have := Nat.mul_le_mul_right E h; rw [Nat.add_mul] at this; omega
  · right; have := Nat.mul_le_mul_right E h; rw [Nat.add_mul] at this; omega

theorem fit_scale {x k S : Nat} (E : Nat) (h : x+k ≤ S) : x*E+k*E ≤ S*E := by
  rw [← Nat.add_mul]; exact Nat.mul_le_mul_right E h

theorem entry_bound {n E : Nat} (i j : Fin n) (t : Fin E) :
    E*(i.val*n+j.val)+t.val<n*n*E := by
  have hij := Problem18IMPMatrixMemory20261001.index_lt i j
  have h1 := Nat.mul_le_mul_left E (Nat.succ_le_of_lt hij)
  rw [Nat.mul_succ] at h1
  have h2 : E*(n*n)=n*n*E := by ring
  have := t.isLt
  omega

theorem matrix_of_cells {n base base' : Nat} {σ τ : Env}
    (h : ∀k<n*n*F.e,(τ.arrs canonical.mem).getD (base+k) 0=
      (σ.arrs canonical.mem).getD (base'+k) 0) :
    Problem18IMPMatrixMemory20261001.matrix F τ base n n=
      Problem18IMPMatrixMemory20261001.matrix F σ base' n n := by
  funext i j
  unfold Problem18IMPMatrixMemory20261001.matrix
  congr 1
  funext t
  have := h _ (entry_bound i j t)
  simpa only [slice, Problem18IMPMatrixMemory20261001.address, Nat.add_assoc] using this

theorem copy_run {B S : Nat} (n s d : Nat) (σ : Env)
    (hv : ValidMemory F B σ) (hs : Slots F canonical ws S B σ)
    (hmb : σ.vars canonical.modBase+F.e ≤ σ.vars ws)
    (hsS : s+n*n ≤ S) (hdS : d+n*n ≤ S) (hsep : Apart s d (n*n) (n*n)) :
    ∃τ, Run B (copyMatrix n s d) σ τ (26*(n*n*F.e)+8) ∧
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
  obtain ⟨τ,hr,hcopy,hout,ha,hl,hvars,hin,hou⟩ := fill_loop n (copyBody s d) σ
    (W:=σ.vars ws) (E:=F.e) (dv:=σ.vars ws+d*F.e) (P:=20)
    (fun k => (σ.arrs canonical.mem).getD (σ.vars ws+s*F.e+k) 0)
    rfl hv.degree hE hEB (by omega) hlen (by
      intro ρ hi hw he hl' hfr
      have hsrc : (ρ.arrs canonical.mem).getD (σ.vars ws+s*F.e+ρ.vars indexReg) 0=
          (σ.arrs canonical.mem).getD (σ.vars ws+s*F.e+ρ.vars indexReg) 0 :=
        hfr _ (by omega)
      have hvB : (σ.arrs canonical.mem).getD (σ.vars ws+s*F.e+ρ.vars indexReg) 0<B :=
        lt_trans (hv.coefficients _ (by omega)) hpB
      have hget : (ρ.arrs canonical.mem)[σ.vars ws+s*F.e+ρ.vars indexReg]?=
          some ((σ.arrs canonical.mem).getD (σ.vars ws+s*F.e+ρ.vars indexReg) 0) := by
        rw [getElem_some (by omega), hsrc]
      have h1 := Run.store (a:=canonical.mem)
        (cellAddr_evalB (s:=d) hw he hE hEB (by omega))
        (evalB_get (cellAddr_evalB (s:=s) hw he hE hEB (by omega)) hget hvB) (by omega)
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

theorem identity_run {B S : Nat} (n a : Nat) (σ : Env)
    (hv : ValidMemory F B σ) (hs : Slots F canonical ws S B σ)
    (hmb : σ.vars canonical.modBase+F.e ≤ σ.vars ws)
    (haS : a+n*n ≤ S) (hstride : (n+1)*F.e<B) :
    ∃τ, Run B (identityMatrix n a) σ τ (31*(n*n*F.e)+8) ∧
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
  obtain ⟨τ,hr,hfill,hout,ha,hl,hvars,hin,hou⟩ := fill_loop n (identityBody n a) σ
    (W:=σ.vars ws) (E:=F.e) (dv:=σ.vars ws+a*F.e) (P:=25)
    (fun k => if k%((n+1)*F.e)=0 then 1 else 0)
    rfl hv.degree hE hEB (by omega) hlen (by
      intro ρ hi hw he hl' hfr
      have hM : (stride n).evalB B ρ=some ((n+1)*F.e) := by
        have h2 : (Expr.var canonical.e).evalB B ρ=some F.e := by
          rw [← he]; exact evalB_var (by omega)
        exact evalB_bin (op:=.mul) (evalB_lit (show n+1<B by have := Nat.le_mul_of_pos_right (n+1) hE; omega)) h2
          (show (n+1)*F.e<B by omega)
      have hdivle : ρ.vars indexReg/((n+1)*F.e) ≤ ρ.vars indexReg := Nat.div_le_self _ _
      have hmulle : ρ.vars indexReg/((n+1)*F.e)*((n+1)*F.e) ≤ ρ.vars indexReg :=
        Nat.div_mul_le_self _ _
      have hq : (Expr.bin .mul (.bin .div (.var indexReg) (stride n)) (stride n)).evalB B ρ=
          some (ρ.vars indexReg/((n+1)*F.e)*((n+1)*F.e)) :=
        evalB_bin (op:=.mul) (evalB_bin (op:=.div) (evalB_var (show ρ.vars indexReg<B by omega)) hM
          (show ρ.vars indexReg/((n+1)*F.e)<B by omega)) hM (show ρ.vars indexReg/((n+1)*F.e)*((n+1)*F.e)<B by omega)
      have htest := evalB_condEq (evalB_var (show ρ.vars indexReg<B by omega)) hq
      have hD := cellAddr_evalB (s:=a) hw he hE hEB (show σ.vars ws+a*F.e+ρ.vars indexReg<B by omega)
      have hmd := Nat.mod_add_div (ρ.vars indexReg) ((n+1)*F.e)
      have hcomm : ρ.vars indexReg/((n+1)*F.e)*((n+1)*F.e)=
          (n+1)*F.e*(ρ.vars indexReg/((n+1)*F.e)) := Nat.mul_comm _ _
      by_cases hz : ρ.vars indexReg%((n+1)*F.e)=0
      · have hb : (ρ.vars indexReg==ρ.vars indexReg/((n+1)*F.e)*((n+1)*F.e))=true := by
          simp only [beq_iff_eq]; omega
        rw [hb] at htest
        have h1 := Run.ite_true (c:=.store canonical.mem (cellAddr a) (.lit 1))
          (d:=.store canonical.mem (cellAddr a) (.lit 0)) htest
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
        have h1 := Run.ite_false (c:=.store canonical.mem (cellAddr a) (.lit 1))
          (d:=.store canonical.mem (cellAddr a) (.lit 0)) htest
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

theorem getD_frame {l l' : List Nat} {k : Nat} (hlen : l.length=l'.length)
    (h : k<l'.length → l.getD k 0=l'.getD k 0) : l.getD k 0=l'.getD k 0 := by
  by_cases hk : k<l'.length
  · exact h hk
  · have h1 : l.length ≤ k := by omega
    have h2 : l'.length ≤ k := by omega
    simp [List.getD, List.getElem?_eq_none h1, List.getElem?_eq_none h2]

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
    ValidMemory F B (σ.setVar x v) ∧ Slots F canonical ws S B (σ.setVar x v) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
  obtain ⟨h1,h2,h3,h4,h5⟩ := hx
  exact ⟨Problem18IMPMatrixDot20261001.validMemory_setVar F hv x v (Ne.symm h1) (Ne.symm h2)
      (Ne.symm h3),
    Problem18P34AssemblyMatrixSetup20261003.slots_set F hs x v (Ne.symm h1) (Ne.symm h2)
      (Ne.symm h3) (Ne.symm h4) (Ne.symm h5)⟩

/-- Certified cost of one native `n×n` product call, including its six register assignments. -/
def productCost (E n : Nat) : Nat := 43+Problem18IMPMatrixProductLoop20261001.cost E n n n

theorem product_call_run {B S : Nat} (n l r o w : Nat) (σ : Env)
    (hv : ValidMemory F B σ) (hs : Slots F canonical ws S B σ)
    (hmb : σ.vars canonical.modBase+F.e ≤ σ.vars ws)
    (hn : 0<n) (hlr : l+n*n ≤ r) (hro : r+n*n ≤ o) (how : o+n*n ≤ w) (hwS : w+3 ≤ S) :
    ∃τ, Run B (productCall n l r o w) σ τ (productCost F.e n) ∧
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
  have h1 : Run B (.assign adj (slotAddr l)) σ σ1 (1+(slotAddr l).size) :=
    Run.assign (slotAddr_evalB rfl hv.degree hE hEB (by omega))
  have h2 : Run B (.assign src (slotAddr r)) σ1 σ2 (1+(slotAddr r).size) :=
    Run.assign (slotAddr_evalB w1 e1 hE hEB (by omega))
  have h3 : Run B (.assign dst (slotAddr o)) σ2 σ3 (1+(slotAddr o).size) :=
    Run.assign (slotAddr_evalB w2 e2 hE hEB (by omega))
  have h4 : Run B (.assign work (slotAddr w)) σ3 σ4 (1+(slotAddr w).size) :=
    Run.assign (slotAddr_evalB w3 e3 hE hEB (by omega))
  have h5 : Run B (.assign height (.lit n)) σ4 σ5 (1+(Expr.lit n).size) :=
    Run.assign (evalB_lit (by omega))
  have h6 : Run B (.assign width (.lit n)) σ5 ζ (1+(Expr.lit n).size) :=
    Run.assign (evalB_lit (by omega))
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

/-- Cells of memory outside the five blocks the controller writes. -/
def Outside (L : Layout) (W E k : Nat) : Prop :=
  (k<W+L.acc*E ∨ W+L.acc*E+L.n*L.n*E ≤ k) ∧ (k<W+L.base*E ∨ W+L.base*E+L.n*L.n*E ≤ k) ∧
  (k<W+L.copy*E ∨ W+L.copy*E+L.n*L.n*E ≤ k) ∧ (k<W+L.out*E ∨ W+L.out*E+L.n*L.n*E ≤ k) ∧
  (k<W+L.work*E ∨ W+L.work*E+3*E ≤ k)

/-- Static layout requirements: the four `n×n` blocks are increasing and disjoint
(as the native product demands `left < right < output < work`), the work block has
three cells, and the input block is disjoint from all of them. -/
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

/-- Resources and frame of a state `ρ` reached from the start state `σ0`. -/
structure Good (L : Layout) (S B : Nat) (σ0 ρ : Env) : Prop where
  valid : ValidMemory F B ρ
  slots : Slots F canonical ws S B ρ
  ws_eq : ρ.vars ws=σ0.vars ws
  mod_eq : ρ.vars canonical.modBase=σ0.vars canonical.modBase
  frame : ∀k,Outside L (σ0.vars ws) F.e k →
    (ρ.arrs canonical.mem).getD k 0=(σ0.arrs canonical.mem).getD k 0
  arrays : ∀a,a≠canonical.mem → a≠canonical.scratch → ρ.arrs a=σ0.arrs a
  lengths : ∀a,(ρ.arrs a).length=(σ0.arrs a).length
  inp : ρ.inp=σ0.inp
  out : ρ.out=σ0.out

theorem Good.setVar {L : Layout} {S B : Nat} {σ0 ρ : Env} (h : Good F L S B σ0 ρ)
    (x : String) (v : Nat) (hx : x∉[canonical.e,canonical.p,canonical.modBase,canonical.exp,ws]) :
    Good F L S B σ0 (ρ.setVar x v) := by
  have hr := res_setVar F h.valid h.slots x v hx
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
  refine ⟨hr.1,hr.2,?_,?_,h.frame,h.arrays,h.lengths,h.inp,h.out⟩
  · simp only [vars_setVar, if_neg (Ne.symm hx.2.2.2.2)]; exact h.ws_eq
  · simp only [vars_setVar, if_neg (Ne.symm hx.2.2.1)]; exact h.mod_eq

/-- The decoded `n×n` matrix stored at block `s`. -/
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
  refine ⟨hv,hs,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hx _ ws_ne_index]; exact h.ws_eq
  · rw [hx canonical.modBase (by decide)]; exact h.mod_eq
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
  refine ⟨hv,hs,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hx ws (by decide)]; exact h.ws_eq
  · rw [hx canonical.modBase (by decide)]; exact h.mod_eq
  · intro k hk
    rw [hout k (by rw [h.ws_eq]; exact hk.2.2.2.1) (by rw [h.ws_eq]; exact hk.2.2.2.2)]
    exact h.frame k hk
  · intro a ham has
    rw [ha a ham has]; exact h.arrays a ham has
  · intro a; rw [hl a]; exact h.lengths a
  · rw [hi]; exact h.inp
  · rw [ho]; exact h.out

/-- Region facts used for every step, scaled by the field degree. -/
theorem Layout.Ok.scaled {L : Layout} {S : Nat} (h : L.Ok S) (E : Nat) :
    L.acc*E+L.n*L.n*E ≤ L.base*E ∧ L.base*E+L.n*L.n*E ≤ L.copy*E ∧
    L.copy*E+L.n*L.n*E ≤ L.out*E ∧ L.out*E+L.n*L.n*E ≤ L.work*E ∧
    L.work*E+3*E ≤ S*E ∧ L.input*E+L.n*L.n*E ≤ S*E :=
  ⟨fit_scale E h.acc_base, fit_scale E h.base_copy, fit_scale E h.copy_out,
    fit_scale E h.out_work, fit_scale E h.work_fit, fit_scale E h.input_fit⟩

def copyCost (E n : Nat) : Nat := 26*(n*n*E)+8

theorem multiply_step_run {B S : Nat} (L : Layout) (σ0 ρ : Env) (hok : L.Ok S)
    (hmb : σ0.vars canonical.modBase+F.e ≤ σ0.vars ws) (hg : Good F L S B σ0 ρ) :
    ∃τ, Run B (multiplyStep L) ρ τ (productCost F.e L.n+copyCost F.e L.n) ∧
      Good F L S B σ0 τ ∧
      mat F L (σ0.vars ws) L.acc τ=mat F L (σ0.vars ws) L.acc ρ * mat F L (σ0.vars ws) L.base ρ ∧
      mat F L (σ0.vars ws) L.base τ=mat F L (σ0.vars ws) L.base ρ ∧
      τ.vars exponentReg=ρ.vars exponentReg ∧ τ.vars halfReg=ρ.vars halfReg := by
  have hsc := hok.scaled F.e
  have hmb' : ρ.vars canonical.modBase+F.e ≤ ρ.vars ws := by rw [hg.ws_eq, hg.mod_eq]; exact hmb
  obtain ⟨τ1,hr1,hv1,hs1,hp1,hf1,hx1,ha1,hl1,hi1,ho1⟩ := product_call_run F L.n L.acc L.base L.out
    L.work ρ hg.valid hg.slots hmb' hok.n_pos hok.acc_base (by have := hok.base_copy; have := hok.copy_out; omega)
    hok.out_work hok.work_fit
  have hg1 := hg.after_product F hv1 hs1 hf1 hx1 ha1 hl1 hi1 ho1
  have hw1 : τ1.vars ws=ρ.vars ws := hx1 ws (by decide)
  have hm1 : τ1.vars canonical.modBase+F.e ≤ τ1.vars ws := by
    rw [hx1 canonical.modBase (by decide), hw1]; exact hmb'
  obtain ⟨τ2,hr2,hv2,hs2,hc2,hf2,ha2,hx2,hl2,hi2,ho2⟩ := copy_run F L.n L.out L.acc τ1 hv1 hs1 hm1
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
    (hmb : σ0.vars canonical.modBase+F.e ≤ σ0.vars ws) (hg : Good F L S B σ0 ρ) :
    ∃τ, Run B (squareStep L) ρ τ (productCost F.e L.n+2*copyCost F.e L.n) ∧
      Good F L S B σ0 τ ∧
      mat F L (σ0.vars ws) L.acc τ=mat F L (σ0.vars ws) L.acc ρ ∧
      mat F L (σ0.vars ws) L.base τ=mat F L (σ0.vars ws) L.base ρ * mat F L (σ0.vars ws) L.base ρ ∧
      τ.vars exponentReg=ρ.vars exponentReg ∧ τ.vars halfReg=ρ.vars halfReg := by
  have hsc := hok.scaled F.e
  have hw0 : ρ.vars ws=σ0.vars ws := hg.ws_eq
  have hmb' : ρ.vars canonical.modBase+F.e ≤ ρ.vars ws := by rw [hg.ws_eq, hg.mod_eq]; exact hmb
  -- copy base → copy
  obtain ⟨τ1,hr1,hv1,hs1,hc1,hf1,ha1,hx1,hl1,hi1,ho1⟩ := copy_run F L.n L.base L.copy ρ
    hg.valid hg.slots hmb'
    (by have := hok.base_copy; have := hok.copy_out; have := hok.out_work; have := hok.work_fit; omega)
    (by have := hok.copy_out; have := hok.out_work; have := hok.work_fit; omega)
    (Or.inl hok.base_copy)
  have hg1 := hg.after_copy F L.copy (fun k hk => hk.2.2.1) hv1 hs1 hf1 ha1 hx1 hl1 hi1 ho1
  have hw1 : τ1.vars ws=ρ.vars ws := hx1 _ ws_ne_index
  have hm1 : τ1.vars canonical.modBase+F.e ≤ τ1.vars ws := by
    rw [hx1 canonical.modBase (by decide), hw1]; exact hmb'
  -- product base * copy → out
  obtain ⟨τ2,hr2,hv2,hs2,hp2,hf2,hx2,ha2,hl2,hi2,ho2⟩ := product_call_run F L.n L.base L.copy L.out
    L.work τ1 hv1 hs1 hm1 hok.n_pos hok.base_copy hok.copy_out hok.out_work hok.work_fit
  have hg2 := hg1.after_product F hv2 hs2 hf2 hx2 ha2 hl2 hi2 ho2
  have hw2 : τ2.vars ws=τ1.vars ws := hx2 ws (by decide)
  have hm2 : τ2.vars canonical.modBase+F.e ≤ τ2.vars ws := by
    rw [hx2 canonical.modBase (by decide), hw2]; exact hm1
  -- copy out → base
  obtain ⟨τ3,hr3,hv3,hs3,hc3,hf3,ha3,hx3,hl3,hi3,ho3⟩ := copy_run F L.n L.out L.base τ2 hv2 hs2 hm2
    (by have := hok.out_work; have := hok.work_fit; omega)
    (by have := hok.base_copy; have := hok.copy_out; have := hok.out_work; have := hok.work_fit; omega)
    (Or.inr (by have := hok.base_copy; have := hok.copy_out; omega))
  have hg3 := hg2.after_copy F L.base (fun k hk => hk.2.1) hv3 hs3 hf3 ha3 hx3 hl3 hi3 ho3
  -- the copy block equals the base block after the first copy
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

/-! ## One iteration of the controller -/

def bodyCost (E n : Nat) : Nat := 20+2*productCost E n+3*copyCost E n

theorem invariant_step {M : Type} [Monoid M] (A X X' : M) (v : Nat) (hX : v/2=0 ∨ X'=X*X) :
    (if v%2=1 then A*X else A) * X'^(v/2) = A*X^v := by
  rcases hX with h|h
  · rw [h, pow_zero, mul_one]
    have hv : v=0 ∨ v=1 := by omega
    rcases hv with rfl|rfl <;> simp
  · rw [h]; exact step_invariant A X v

theorem evalB_var_eq {B : Nat} {x : String} {ρ : Env} {v : Nat} (h : ρ.vars x=v) (hv : v<B) :
    (Expr.var x).evalB B ρ=some v := by
  subst h; exact evalB_var hv

theorem body_run {B S : Nat} (L : Layout) (σ0 ρ : Env) (hok : L.Ok S)
    (hmb : σ0.vars canonical.modBase+F.e ≤ σ0.vars ws) (hg : Good F L S B σ0 ρ)
    (hvB : ρ.vars exponentReg<B) :
    ∃τ, Run B (body L) ρ τ (bodyCost F.e L.n) ∧ Good F L S B σ0 τ ∧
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
    hg.setVar F halfReg _ (by decide)
  have hx1 : (ρ.setVar halfReg (ρ.vars exponentReg/2)).vars exponentReg=ρ.vars exponentReg := by
    simp only [vars_setVar, if_neg (by decide : exponentReg≠halfReg)]
  have hh1 : (ρ.setVar halfReg (ρ.vars exponentReg/2)).vars halfReg=ρ.vars exponentReg/2 := by
    simp only [vars_setVar, if_pos rfl, eq_self_iff_true, if_true, ite_true]
  -- conditional multiply
  obtain ⟨ρ2,r2,hg2,hacc2,hbase2,hx2,hh2⟩ : ∃ρ2, Run B
      (.ite (.eq (.var exponentReg) (.bin .mul (.var halfReg) (.lit 2))) .skip (multiplyStep L))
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
      obtain ⟨τ,hr,hgτ,hacc,hbase,hx,hh⟩ := multiply_step_run F L σ0 _ hok hmb hg1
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
  -- exponent := half
  have r3 : Run B (.assign exponentReg (.var halfReg)) ρ2
      (ρ2.setVar exponentReg (ρ.vars exponentReg/2)) 2 :=
    (Run.assign (evalB_var_eq hh2 (show ρ.vars exponentReg/2<B by omega))).mono (by simp)
  have hg3 : Good F L S B σ0 (ρ2.setVar exponentReg (ρ.vars exponentReg/2)) :=
    hg2.setVar F exponentReg _ (by decide)
  have hx3 : (ρ2.setVar exponentReg (ρ.vars exponentReg/2)).vars exponentReg=
      ρ.vars exponentReg/2 := by
    simp only [vars_setVar, if_pos rfl, eq_self_iff_true, if_true, ite_true]
  have htest4 := evalB_condLt (evalB_lit (σ:=ρ2.setVar exponentReg (ρ.vars exponentReg/2))
    (show 0<B by omega)) (evalB_var_eq hx3 (show ρ.vars exponentReg/2<B by omega))
  by_cases hpos : 0<ρ.vars exponentReg/2
  · have hb : decide (0<ρ.vars exponentReg/2)=true := by simp [hpos]
    rw [hb] at htest4
    obtain ⟨τ,hr,hgτ,hacc,hbase,hx,_⟩ := square_step_run F L σ0 _ hok hmb hg3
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
    · have hall := r1.seq (r2.seq (r3.seq (Run.ite_false (c:=squareStep L) htest4 Run.skip)))
      exact hall.mono (by simp only [bodyCost, Cond.size, Expr.size]; omega)
    · exact hacc2

/-! ## The loop -/

theorem loop_run {B S : Nat} (L : Layout) (σ0 : Env) (hok : L.Ok S)
    (hmb : σ0.vars canonical.modBase+F.e ≤ σ0.vars ws)
    (D : Matrix (Fin L.n) (Fin L.n) K) (total : Nat) (ρ : Env)
    (hg : Good F L S B σ0 ρ) (hvB : ρ.vars exponentReg<B)
    (hinv : mat F L (σ0.vars ws) L.acc ρ * (mat F L (σ0.vars ws) L.base ρ)^(ρ.vars exponentReg)=
      D^total) :
    ∃τ K, Run B (loop L) ρ τ K ∧ K ≤ (4+bodyCost F.e L.n)*Nat.size (ρ.vars exponentReg)+4 ∧
      Good F L S B σ0 τ ∧ τ.vars exponentReg=0 ∧ mat F L (σ0.vars ws) L.acc τ=D^total := by
  let I : Env → Prop := fun ρ => Good F L S B σ0 ρ ∧ ρ.vars exponentReg<B ∧
    mat F L (σ0.vars ws) L.acc ρ * (mat F L (σ0.vars ws) L.base ρ)^(ρ.vars exponentReg)=D^total
  let Φ : Env → Nat := fun ρ => (4+bodyCost F.e L.n)*Nat.size (ρ.vars exponentReg)
  have hdef : ∀ρ, I ρ → ∃v, (Cond.lt (.lit 0) (.var exponentReg)).evalB B ρ=some v := by
    intro ρ h
    exact ⟨_, evalB_condLt (evalB_lit (show 0<B by have := h.2.1; omega)) (evalB_var h.2.1)⟩
  have hstep : ∀ρ, I ρ → (Cond.lt (.lit 0) (.var exponentReg)).evalB B ρ=some true →
      ∃τ K, Run B (body L) ρ τ K ∧ I τ ∧
        1+(Cond.lt (.lit 0) (.var exponentReg)).size+K+Φ τ ≤ Φ ρ := by
    intro ρ h ht
    obtain ⟨hgρ,hvρ,hiρ⟩ := h
    have htest := evalB_condLt (evalB_lit (σ:=ρ) (show 0<B by omega)) (evalB_var hvρ)
    rw [ht] at htest
    have hpos : 0<ρ.vars exponentReg := by simpa using htest.symm
    obtain ⟨τ,hr,hgτ,hx,hacc,hbase⟩ := body_run F L σ0 ρ hok hmb hgρ hvρ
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

/-! ## The whole program -/

def controlNames : List String := [exponentReg,halfReg,indexReg]++setupNames

theorem program_writes (L : Layout) (x : String)
    (h1 : x∉scalarWrites Problem18P34AssemblyMatrixMultiply20261003.program)
    (h2 : x∉controlNames) : x∉scalarWrites (program L) := by
  simp only [controlNames, setupNames, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, not_or] at h2
  obtain ⟨⟨n1,n2,n3⟩,n4,n5,n6,n7,n8,n9⟩ := h2
  simp [program, loop, body, multiplyStep, squareStep, productCall, copyMatrix, copyBody,
    identityMatrix, identityBody, scalarWrites, h1, n1, n2, n3, n4, n5, n6, n7, n8, n9]

theorem Good.refl {L : Layout} {S B : Nat} {σ : Env} (hv : ValidMemory F B σ)
    (hs : Slots F canonical ws S B σ) : Good F L S B σ σ :=
  ⟨hv,hs,rfl,rfl,fun _ _ => rfl,fun _ _ _ => rfl,fun _ => rfl,rfl,rfl⟩

/-- Total certified cost: the input copy, the identity, and `size e` iterations. -/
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

/-- **Main theorem.** From the resident workspace (`Slots` with workspace register `ws`,
valid field memory, modulus below the workspace) and a word-sized runtime exponent in
`exponentReg`, the literal program leaves `D^e` in the accumulator block, where `D` is
the matrix stored in the input block and `e = σ.vars exponentReg`.  The input block is
preserved, every memory cell outside the five written blocks is unchanged, every array
other than `mem`/`scratch` and every register outside the native product's write set and
the controller's own registers is unchanged, tapes are untouched, and the cost is
`programCost F.e n (Nat.size e)`. -/
theorem program_run {B S : Nat} (L : Layout) (σ : Env) (hok : L.Ok S)
    (hv : ValidMemory F B σ) (hs : Slots F canonical ws S B σ)
    (hmb : σ.vars canonical.modBase+F.e ≤ σ.vars ws) (hexp : σ.vars exponentReg<B) :
    ∃τ, Run B (program L) σ τ (programCost F.e L.n (Nat.size (σ.vars exponentReg))) ∧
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
  -- 1. input → base
  obtain ⟨τ1,hr1,hv1,hs1,hc1,hf1,ha1,hx1,hl1,hi1,ho1⟩ := copy_run F L.n L.input L.base σ hv hs hmb
    hok.input_fit
    (by have := hok.base_copy; have := hok.copy_out; have := hok.out_work; have := hok.work_fit; omega)
    hok.input_base
  have hg1 := (Good.refl (L:=L) F hv hs).after_copy F L.base (fun k hk => hk.2.1)
    hv1 hs1 hf1 ha1 hx1 hl1 hi1 ho1
  have hw1 : τ1.vars ws=σ.vars ws := hx1 _ ws_ne_index
  have hm1 : τ1.vars canonical.modBase+F.e ≤ τ1.vars ws := by
    rw [hx1 canonical.modBase (by decide), hw1]; exact hmb
  -- 2. identity → acc
  obtain ⟨τ2,hr2,hv2,hs2,hc2,hf2,ha2,hx2,hl2,hi2,ho2⟩ := identity_run F L.n L.acc τ1 hv1 hs1 hm1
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
  -- 3. the loop
  obtain ⟨τ,K,hr3,hK,hg,hzero,hacc⟩ := loop_run F L σ hok hmb
    (Problem18IMPMatrixMemory20261001.matrix F σ (σ.vars ws+L.input*F.e) L.n L.n)
    (σ.vars exponentReg) τ2 hg2 (by rw [he2]; exact hexp)
    (by rw [hacc2, hbase2, he2, one_mul])
  have hrun : Run B (program L) σ τ (programCost F.e L.n (Nat.size (σ.vars exponentReg))) := by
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
    exact (run_frame hrun).1 x (program_writes L x h1 h2)

end Mathproof.Problem18P351ClaudeMatrixPower20261003
end

