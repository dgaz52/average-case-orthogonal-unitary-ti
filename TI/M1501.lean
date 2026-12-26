/-
Copyright (c) 2026 David Ganz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported to the module system in 2026. For third-party work see NOTICE.
-/
module
public import TI.M1391
public import TI.M1457

@[expose] public section
set_option linter.all false

-- Module 1475/1686: Mathproof.Meta.Problem18P34AssemblyMatrixUnitRegram20261003
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
namespace Mathproof.Problem18P34AssemblyMatrixUnitRegram20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001 Problem18ClaudeIMPSlots20261001
open Problem18TensorSorting20261001 Problem18P34AssemblyMatrixContext20261003
open Problem18P34AssemblyMatrixGatherStart20261003 (compact destination)
open Problem18P34AssemblyMatrixGramSetup20261003 (ws)
open Problem18P34AssemblyMatrixLayout20261003 Problem18P34AssemblyMatrixReserve20261003
open Problem18P34AssemblyMatrixPreservation20261003 Problem18IMPMatrixMemory20261001
open Problem18ConcreteSolverArrayScope20261002 Problem18ConcreteSolverScopeAssembly20261002
noncomputable section

def program (R m : Nat) (o : Order) (t : Bool) : Com :=
  .seq (Problem18P34AssemblyMatrixUnitGatherStart20261003.program R m o t)
    (Problem18P34AssemblyMatrixUnitaryGramStart20261003.program R m t)

theorem scope_power (R m : Nat) (t : Bool) :
    Scoped canonical (Problem18P34AssemblyMatrixUnitaryGramStart20261003.program R m t) := by
  have hh:Scoped canonical Problem18P34AssemblyMatrixUnitaryGram20261003.program:=by unfold Scoped;decide
  simp [Problem18P34AssemblyMatrixUnitaryGramStart20261003.program,
    Problem18P34AssemblyMatrixAddressLoad20261003.commandsOf,
    Problem18P34AssemblyMatrixUnitaryGramStart20261003.bindings,
    Problem18P34AssemblyMatrixGatherSetup20261003.commands,hh]

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)
/-- Re-read the original matrix from the retained input tensor, then use the
saved plain transpose to compute its actual Hermitian Gram matrix. -/
theorem run {B S R a b c : Nat} {σ : Env} {o : Order} {A G : RectTensor a b c K}
    (t : Bool) (h:Context F S B a b c o A G σ) (hv:ValidMemory F B σ)
    (ha:0 < a) (hb:0 < b) (hc:0 < c) (hn:2*(a*b*c*F.e)<B)
    (hcap:compact R (shape o a b c).2.2 ((shape o a b c).1*(shape o a b c).2.1)≤ S)
    (htrans:matrix F σ (σ.vars ws+(if t then transpose (base R (shape o a b c).2.2 ((shape o a b c).1*(shape o a b c).2.1))
        (shape o a b c).2.2 ((shape o a b c).1*(shape o a b c).2.1)
      else sourceTranspose (base R (shape o a b c).2.2 ((shape o a b c).1*(shape o a b c).2.1))
        (shape o a b c).2.2 ((shape o a b c).1*(shape o a b c).2.1))*F.e)
      ((shape o a b c).1*(shape o a b c).2.1) (shape o a b c).2.2=
      (Problem18P34Frontend20261003UnitarySystem.matrix (tensorEquiv o (if t then G else A))).transpose) :
    let n:=(shape o a b c).2.2
    let m:=(shape o a b c).1*(shape o a b c).2.1
    let r:=base R n m
    ∃τ,Run B (program R m o t) σ τ
      ((150+210*(a*b*c*F.e+1))+(Problem18P34AssemblyMatrixUnitaryGramStart20261003.loadCost R m t+
        (((Problem18IMPMatrixPowerMap20261001.stepCost F.e (σ.vars canonical.exp)+4)*(m*n)+6)+
          (15+Problem18IMPMatrixProductLoop20261001.cost F.e m n m)))) ∧
      Context F S B a b c o A G τ ∧ ValidMemory F B τ ∧
      matrix F τ (τ.vars ws+(if t then targetGram r n m else sourceGram r n m)*F.e) m m=
        ((Problem18P34Frontend20261003UnitarySystem.matrix (tensorEquiv o (if t then G else A))).transpose.map
          (fun x=>x^σ.vars canonical.exp))*Problem18P34Frontend20261003UnitarySystem.matrix (tensorEquiv o (if t then G else A)) ∧
      (∀s < S,(s<destination R n m t ∨ destination R n m t+a*b*c≤ s) →
        (s+1≤ banks r n m ∨ banks r n m+m*n≤ s) →
        (s+1≤ (if t then targetGram r n m else sourceGram r n m) ∨ (if t then targetGram r n m else sourceGram r n m)+m*m≤ s) →
        (s+1≤ (if t then targetWork r n m else sourceWork r n m) ∨ (if t then targetWork r n m else sourceWork r n m)+3≤ s) →
        val F canonical ws τ s=val F canonical ws σ s) ∧
      (∀x∈Problem18P34AssemblyMatrixUnitaryGramStart20261003.fixed,τ.vars x=σ.vars x) := by
  dsimp only
  let n:=(shape o a b c).2.2
  let m:=(shape o a b c).1*(shape o a b c).2.1
  let r:=base R n m
  have hn0:0 < n:=by cases o <;> simp [n,shape] <;> assumption
  have hm0:0 < m:=by cases o <;> simp [m,shape,ha,hb,hc]
  obtain ⟨ξ,h1,c1,v1,mat1,frame1,vars1⟩:=Problem18P34AssemblyMatrixUnitGatherContext20261003.run F t h hv ha hb hc hn hcap
  have wseq:ξ.vars ws=σ.vars ws:=c1.workspace.trans h.workspace.symm
  have trans1:matrix F ξ (ξ.vars ws+(if t then transpose r n m else sourceTranspose r n m)*F.e) m n=
      (Problem18P34Frontend20261003UnitarySystem.matrix (tensorEquiv o (if t then G else A))).transpose:=by
    rw [wseq]
    calc
      _=matrix F σ (σ.vars ws+(if t then transpose r n m else sourceTranspose r n m)*F.e) m n:=by
        apply Problem18P34AssemblyMatrixMemory20261003.matrix_congr_slots F σ ξ ws wseq
        intro i j
        let tr:=if t then transpose r n m else sourceTranspose r n m
        have hd:destination R n m t=tr+n*m:=by cases t <;> rfl
        have hh:=Problem18IMPMatrixMemory20261001.index_lt i j
        have hcapn:compact R n m ≤ S:=hcap
        have hf:=Problem18P34AssemblyMatrixGatherStart20261003.destination_fit R n m t
        have hs:tr+i.val*n+j.val < destination R n m t:=by rw [hd];nlinarith
        apply frame1
        · change tr+i.val*n+j.val < S
          omega
        · left;exact hs
      _=_:=htrans
  have expected:matrix F ξ (ξ.vars ws+(if t then transpose r n m else sourceTranspose r n m)*F.e) m n=
      (matrix F ξ (ξ.vars ws+(if t then target r n m else source r n m)*F.e) n m).transpose:=by
    rw [show (if t then target r n m else source r n m)=destination R n m t by cases t <;> rfl,mat1]
    exact trans1
  obtain ⟨τ,h2,v2,s2,gram2,frame2,vars2,_,_,_⟩:=Problem18P34AssemblyMatrixUnitaryGramStart20261003.run F t ξ
    c1.slots v1 c1.workspace c1.modulus c1.rows hn0 hm0 hcap expected
  have preserved (x:String) (hx:x∈Problem18P34AssemblyMatrixUnitaryGramStart20261003.fixed) : ξ.vars x=σ.vars x:=by
    apply vars1
    simp only [Problem18P34AssemblyMatrixUnitaryGramStart20261003.fixed,
      Problem18P34AssemblyMatrixGramStartScalars20261003.fixed,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|rfl <;>
      unfold Problem18P34AssemblyMatrixUnitGatherStart20261003.Stable <;> decide
  have c2:Context F S B a b c o A G τ:=by
    apply transport F c1 h2 s2
    · intro x hx
      apply vars2 x
      simp only [frozen,List.mem_cons,List.not_mem_nil,or_false] at hx
      simp only [Problem18P34AssemblyMatrixUnitaryGramStart20261003.fixed,
        Problem18P34AssemblyMatrixGramStartScalars20261003.fixed,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
      tauto
    · exact caller_array_preserved (scope_power R m t) h2 Problem18IMPTensorGather20261002.memory (by decide) (by decide)
  have he:ξ.vars canonical.exp=σ.vars canonical.exp:=preserved _ (by simp [Problem18P34AssemblyMatrixUnitaryGramStart20261003.fixed])
  rw [he] at h2 gram2
  refine ⟨τ,h1.seq h2,c2,v2,?_,?_,fun x hx=>(vars2 x hx).trans (preserved x hx)⟩
  · rw [c2.workspace,←c1.workspace]
    rw [show (if t then target r n m else source r n m)=destination R n m t by cases t <;> rfl,mat1] at gram2
    exact gram2
  · intro s hs hg hb hd hw
    exact (frame2 s hs hb hd hw).trans (frame1 s hs hg)
end
end Mathproof.Problem18P34AssemblyMatrixUnitRegram20261003
end

-- Module 1476/1686: Mathproof.Meta.Problem18P34AssemblyMatrixUnitRegramQ20261003
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace Mathproof.Problem18P34AssemblyMatrixUnitRegramQ20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001 Problem18ClaudeIMPSlots20261001
open Problem18TensorSorting20261001 Problem18P34AssemblyMatrixContext20261003
open Problem18P34AssemblyMatrixGatherStart20261003 (compact destination)
open Problem18P34AssemblyMatrixGramSetup20261003 (ws)
open Problem18P34AssemblyMatrixLayout20261003 Problem18P34AssemblyMatrixReserve20261003
open Problem18IMPMatrixMemory20261001
noncomputable section

def program (R m : Nat) (o : Order) (t : Bool) : Com :=
 .seq (.assign canonical.exp (.var "P34.Q"))
  (Problem18P34AssemblyMatrixUnitRegram20261003.program R m o t)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem slots_setExp {B S q:Nat} {σ:Env} (h:Slots F canonical ws S B σ) (hq:q<B) :
    Slots F canonical ws S B (σ.setVar canonical.exp q) :=by
  refine {h with base:=?_,fit:=?_,modulus_apart:=?_,canon:=?_}
  · refine {h.base with degree:=?_,prime:=?_,modulus_fit:=?_,modulus_value:=?_,exp_word:=?_}
    · simpa [vars_setVar,canonical] using h.base.degree
    · simpa [vars_setVar,canonical] using h.base.prime
    · simpa [vars_setVar,canonical] using h.base.modulus_fit
    · simpa [vars_setVar,canonical] using h.base.modulus_value
    · simpa [vars_setVar] using hq
  · simpa [vars_setVar,canonical,ws,Problem18ConcreteSolverNames20261002.names,Problem18P34AssemblyMatrixAddressLoad20261003.rows] using h.fit
  · simpa [vars_setVar,canonical,ws,Problem18ConcreteSolverNames20261002.names,Problem18P34AssemblyMatrixAddressLoad20261003.rows] using h.modulus_apart
  · intro s hs
    have hw:(σ.setVar canonical.exp q).vars ws=σ.vars ws:=by simp [vars_setVar,ws,canonical,Problem18ConcreteSolverNames20261002.names]
    change Problem18IMPFieldPresentation20261001.Canonical F
      (Problem18IMPFieldPresentation20261001.slice F σ canonical ((σ.setVar canonical.exp q).vars ws+s*F.e))
    rw [hw]
    exact h.canon s hs

theorem valid_setExp {B q:Nat} {σ:Env} (h:ValidMemory F B σ) :
    ValidMemory F B (σ.setVar canonical.exp q) :=by
  refine {h with degree:=?_,prime:=?_,modulus_fit:=?_,modulus_value:=?_}
  · simpa [vars_setVar,canonical] using h.degree
  · simpa [vars_setVar,canonical] using h.prime
  · simpa [vars_setVar,canonical] using h.modulus_fit
  · simpa [Problem18IMPFieldMultiplication20261001.sourceCoeff,vars_setVar,canonical] using h.modulus_value

theorem value_setExp (σ:Env) (q s:Nat) :
    val F canonical ws (σ.setVar canonical.exp q) s=val F canonical ws σ s:=by
  unfold val
  rw [show (σ.setVar canonical.exp q).vars ws=σ.vars ws by simp [vars_setVar,ws,canonical,Problem18ConcreteSolverNames20261002.names]]
  rfl

theorem run {B S R a b c q : Nat} {σ : Env} {o : Order} {A G : RectTensor a b c K}
    (t : Bool) (h:Context F S B a b c o A G σ) (hv:ValidMemory F B σ)
    (ha:0 < a) (hb:0 < b) (hc:0 < c) (hn:2*(a*b*c*F.e)<B)
    (hcap:compact R (shape o a b c).2.2 ((shape o a b c).1*(shape o a b c).2.1)≤ S)
    (hqr:σ.vars "P34.Q"=q) (hqB:q < B)
    (htrans:matrix F σ (σ.vars ws+(if t then transpose (base R (shape o a b c).2.2 ((shape o a b c).1*(shape o a b c).2.1))
        (shape o a b c).2.2 ((shape o a b c).1*(shape o a b c).2.1)
      else sourceTranspose (base R (shape o a b c).2.2 ((shape o a b c).1*(shape o a b c).2.1))
        (shape o a b c).2.2 ((shape o a b c).1*(shape o a b c).2.1))*F.e)
      ((shape o a b c).1*(shape o a b c).2.1) (shape o a b c).2.2=
      (Problem18P34Frontend20261003UnitarySystem.matrix (tensorEquiv o (if t then G else A))).transpose) :
    let n:=(shape o a b c).2.2
    let m:=(shape o a b c).1*(shape o a b c).2.1
    let r:=base R n m
    ∃τ,Run B (program R m o t) σ τ
      (2+((150+210*(a*b*c*F.e+1))+(Problem18P34AssemblyMatrixUnitaryGramStart20261003.loadCost R m t+
        (((Problem18IMPMatrixPowerMap20261001.stepCost F.e (q)+4)*(m*n)+6)+
          (15+Problem18IMPMatrixProductLoop20261001.cost F.e m n m))))) ∧
      Context F S B a b c o A G τ ∧ ValidMemory F B τ ∧
      matrix F τ (τ.vars ws+(if t then targetGram r n m else sourceGram r n m)*F.e) m m=
        ((Problem18P34Frontend20261003UnitarySystem.matrix (tensorEquiv o (if t then G else A))).transpose.map
          (fun x=>x^q))*Problem18P34Frontend20261003UnitarySystem.matrix (tensorEquiv o (if t then G else A)) ∧
      (∀s < S,(s<destination R n m t ∨ destination R n m t+a*b*c≤ s) →
        (s+1≤ banks r n m ∨ banks r n m+m*n≤ s) →
        (s+1≤ (if t then targetGram r n m else sourceGram r n m) ∨ (if t then targetGram r n m else sourceGram r n m)+m*m≤ s) →
        (s+1≤ (if t then targetWork r n m else sourceWork r n m) ∨ (if t then targetWork r n m else sourceWork r n m)+3≤ s) →
        val F canonical ws τ s=val F canonical ws σ s) ∧
      (∀x∈Problem18P34AssemblyMatrixGramStartScalars20261003.fixed,τ.vars x=σ.vars x) ∧
      τ.vars canonical.exp=q := by
  dsimp only
  let ξ:=σ.setVar canonical.exp q
  have hs:=slots_setExp F h.slots hqB
  have hset:Run B (.assign canonical.exp (.var "P34.Q")) σ ξ 2:=by
    apply Run.assign
    rw [evalB_var_iff,hqr]
    exact ⟨rfl,hqB⟩
  have cx:Context F S B a b c o A G ξ:=by
    apply transport F h hset hs
    · intro x hx
      simp only [frozen,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [ξ,vars_setVar,ws,canonical,Problem18ConcreteSolverNames20261002.names,Problem18P34AssemblyMatrixAddressLoad20261003.rows]
    · rfl
  have ht:matrix F ξ (ξ.vars ws+(if t then transpose (base R (shape o a b c).2.2 ((shape o a b c).1*(shape o a b c).2.1))
        (shape o a b c).2.2 ((shape o a b c).1*(shape o a b c).2.1)
      else sourceTranspose (base R (shape o a b c).2.2 ((shape o a b c).1*(shape o a b c).2.1))
        (shape o a b c).2.2 ((shape o a b c).1*(shape o a b c).2.1))*F.e)
      ((shape o a b c).1*(shape o a b c).2.1) (shape o a b c).2.2=
      (Problem18P34Frontend20261003UnitarySystem.matrix (tensorEquiv o (if t then G else A))).transpose:=by
    rw [show ξ.vars ws=σ.vars ws by simp [ξ,vars_setVar,canonical,ws,Problem18ConcreteSolverNames20261002.names]]
    exact htrans

  obtain ⟨τ,hr,cτ,vτ,gram,frame,vars⟩:=Problem18P34AssemblyMatrixUnitRegram20261003.run F t cx
    (valid_setExp F hv) ha hb hc hn hcap ht
  have he:ξ.vars canonical.exp=q:=by simp [ξ,vars_setVar]
  rw [he] at hr gram
  refine ⟨τ,hset.seq hr,cτ,vτ,gram,?_,?_,?_⟩
  · intro s hs hg hb hd hw
    exact (frame s hs hg hb hd hw).trans (value_setExp F σ q s)
  · intro x hx
    apply (vars x (by simp [Problem18P34AssemblyMatrixUnitaryGramStart20261003.fixed,hx])).trans
    simp only [Problem18P34AssemblyMatrixGramStartScalars20261003.fixed,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [ξ,vars_setVar,ws,canonical,Problem18ConcreteSolverNames20261002.names,Problem18P34AssemblyMatrixAddressLoad20261003.rows]
  · exact (vars _ (by simp [Problem18P34AssemblyMatrixUnitaryGramStart20261003.fixed])).trans he
end
end Mathproof.Problem18P34AssemblyMatrixUnitRegramQ20261003
end

-- Module 1478/1686: Mathproof.Meta.Problem18P34AssemblyMatrixUnitTargetPrepare20261003
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
namespace Mathproof.Problem18P34AssemblyMatrixUnitTargetPrepare20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001 Problem18ClaudeIMPSlots20261001
open Problem18TensorSorting20261001 Problem18P34AssemblyMatrixContext20261003
open Problem18P34AssemblyMatrixGatherStart20261003 (compact destination)
open Problem18P34AssemblyMatrixGramSetup20261003 (ws)
open Problem18P34AssemblyMatrixUnitResults20261003 Problem18P34AssemblyMatrixLayout20261003
open Problem18P34AssemblyMatrixReserve20261003 Problem18P34AssemblyMatrixPreservation20261003
open Problem18ClaudeIMPLoad20261001
noncomputable section

def program (R u v : Nat) (o : Order) : Com :=
  .seq (Problem18P34AssemblyMatrixUnitTargetBase20261003.program R u v o)
    (Problem18P34AssemblyMatrixUnitRegramQ20261003.program R (u*v) o true)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)
def regramCost (R m n volume q : Nat) (t:Bool) :=
  2+((150+210*(volume*F.e+1))+(Problem18P34AssemblyMatrixUnitaryGramStart20261003.loadCost R m t+
    (((Problem18IMPMatrixPowerMap20261001.stepCost F.e q+4)*(m*n)+6)+
      (15+Problem18IMPMatrixProductLoop20261001.cost F.e m n m))))
def cost (R u v n volume q:Nat) :=
  Problem18P34AssemblyMatrixUnitTargetBase20261003.cost F R u v n volume+regramCost F R (u*v) n volume q true

theorem run {B S R a b c q:Nat} {σ:Env} {o:Order} {A G:RectTensor a b c K}
    (h:Context F S B a b c o A G σ) (hv:ValidMemory F B σ)
    (ha:0 < a) (hb:0 < b) (hc:0 < c) (hn:2*(a*b*c*F.e) < B)
    (hcap:compact R (shape o a b c).2.2 ((shape o a b c).1*(shape o a b c).2.1) ≤ S)
    (hreserve:max (inStart ((shape o a b c).1*(shape o a b c).2.1) ((shape o a b c).1*(shape o a b c).2.1))
      (5+((shape o a b c).1*(shape o a b c).2.1)^2) ≤ R)
    (hqr:σ.vars "P34.Q"=q) (hqB:q < B) :
    let n:=(shape o a b c).2.2
    let m:=(shape o a b c).1*(shape o a b c).2.1
    let r:=base R n m
    ∃τ,Run B (program R (shape o a b c).1 (shape o a b c).2.1 o) σ τ
      (cost F R (shape o a b c).1 (shape o a b c).2.1 n (a*b*c) q) ∧
      Context F S B a b c o A G τ ∧ ValidMemory F B τ ∧
      τ.vars "P34.rank.target"=Problem18P34Frontend20261003Rank.unitary (tensorEquiv o G) ∧
      (∀i j:Fin m,val F canonical ws τ (kernel r n m+i.val*m+j.val)=
        Problem18EliminationKernelFamily20261001.matrixKernelFamily (plain (tensorEquiv o G)) i j) ∧
      Problem18IMPMatrixMemory20261001.matrix F τ (τ.vars ws+targetGram r n m*F.e) m m=
        (plain (tensorEquiv o G)).transpose.map (fun z=>z^q)*plain (tensorEquiv o G) ∧
      (∀x∈["P34.rank.source","P34.fixed.memory.count","P34.Q"],τ.vars x=σ.vars x) ∧ τ.vars canonical.exp=q :=by
  dsimp only
  let n:=(shape o a b c).2.2
  let m:=(shape o a b c).1*(shape o a b c).2.1
  let r:=base R n m
  obtain ⟨ξ,h1,c1,v1,rank,kern,_,trans,vars1⟩:=Problem18P34AssemblyMatrixUnitTargetBase20261003.run F h hv ha hb hc hn hcap hreserve
  obtain ⟨τ,h2,c2,v2,gram,frame,vars2,he⟩:=Problem18P34AssemblyMatrixUnitRegramQ20261003.run F true c1 v1 ha hb hc hn hcap
    ((vars1 _ (by simp)).trans hqr) hqB trans
  refine ⟨τ,h1.seq h2,c2,v2,?_,?_,gram,?_,he⟩
  · exact (vars2 _ (by simp [Problem18P34AssemblyMatrixGramStartScalars20261003.fixed])).trans rank
  · intro i j
    have hi:=index_lt i j
    change i.val*m+j.val < m*m at hi
    have fit:kernel r n m+i.val*m+j.val < S:=(saved_slots hcap i j).1
    have hbank:=Problem18P34AssemblyMatrixUnitaryGramStart20261003.bank_before r n m
    have hframe:val F canonical ws τ (kernel r n m+i.val*m+j.val)=val F canonical ws ξ (kernel r n m+i.val*m+j.val):=by
      apply frame _ fit
      · left;change kernel r n m+i.val*m+j.val < target r n m
        unfold target transpose;omega
      · right;change banks r n m+m*n ≤ kernel r n m+i.val*m+j.val;omega
      · left;change kernel r n m+i.val*m+j.val+1 ≤ targetGram r n m
        unfold targetGram target transpose;omega
      · left;change kernel r n m+i.val*m+j.val+1 ≤ targetWork r n m
        unfold targetWork targetGram target transpose;omega
    exact hframe.trans (kern i j)
  · intro x hx
    have hx':x∈Problem18P34AssemblyMatrixGramStartScalars20261003.fixed:=by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl <;> simp [Problem18P34AssemblyMatrixGramStartScalars20261003.fixed]
    exact (vars2 x hx').trans (vars1 x hx)
end
end Mathproof.Problem18P34AssemblyMatrixUnitTargetPrepare20261003
end

-- Module 1479/1686: Mathproof.Meta.Problem18P34AssemblyMatrixUnitSourcePrepare20261003
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace Mathproof.Problem18P34AssemblyMatrixUnitSourcePrepare20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001 Problem18ClaudeIMPSlots20261001
open Problem18TensorSorting20261001 Problem18P34AssemblyMatrixContext20261003
open Problem18P34AssemblyMatrixGatherStart20261003 (compact destination)
open Problem18P34AssemblyMatrixGramSetup20261003 (ws)
open Problem18P34AssemblyMatrixUnitResults20261003 Problem18P34AssemblyMatrixLayout20261003
open Problem18P34AssemblyMatrixReserve20261003 Problem18P34AssemblyMatrixPreservation20261003
open Problem18ClaudeIMPLoad20261001 Problem18P34Frontend20261003Padding
noncomputable section

def program (R u v : Nat) (o : Order) : Com :=
  .seq (Problem18P34AssemblyMatrixUnitSourceBase20261003.program R u v o)
    (Problem18P34AssemblyMatrixUnitRegramQ20261003.program R (u*v) o false)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)
def cost (R u v n volume q:Nat) :=
  Problem18P34AssemblyMatrixUnitSourceBase20261003.cost F R u v n volume+
    Problem18P34AssemblyMatrixUnitTargetPrepare20261003.regramCost F R (u*v) n volume q false

theorem run {B S R a b c q:Nat} {σ:Env} {o:Order} {A G:RectTensor a b c K}
    (h:Context F S B a b c o A G σ) (hv:ValidMemory F B σ)
    (ha:0 < a) (hb:0 < b) (hc:0 < c) (hn:2*(a*b*c*F.e) < B)
    (hcap:compact R (shape o a b c).2.2 ((shape o a b c).1*(shape o a b c).2.1) ≤ S)
    (hreserve:max (inStart ((shape o a b c).1*(shape o a b c).2.1) ((shape o a b c).1*(shape o a b c).2.1))
      (5+((shape o a b c).1*(shape o a b c).2.1)^2) ≤ R)
    (hqr:σ.vars "P34.Q"=q) (hqB:q < B) :
    let n:=(shape o a b c).2.2
    let m:=(shape o a b c).1*(shape o a b c).2.1
    let r:=base R n m
    ∃τ,Run B (program R (shape o a b c).1 (shape o a b c).2.1 o) σ τ
      (cost F R (shape o a b c).1 (shape o a b c).2.1 n (a*b*c) q) ∧
      Context F S B a b c o A G τ ∧ ValidMemory F B τ ∧
      τ.vars "P34.rank.source"=Problem18P34Frontend20261003Rank.unitary (tensorEquiv o A) ∧
      (∀i j:Fin m,val F canonical ws τ (5+i.val*m+j.val)=padded (plain (tensorEquiv o A)) i j) ∧
      Problem18IMPMatrixMemory20261001.matrix F τ (τ.vars ws+sourceGram r n m*F.e) m m=
        (plain (tensorEquiv o A)).transpose.map (fun z=>z^q)*plain (tensorEquiv o A) ∧
      val F canonical ws τ 0=0 ∧
      (∀s < S,kernel r n m ≤ s → s < sourceTranspose r n m → val F canonical ws τ s=val F canonical ws σ s) ∧
      (∀x∈["P34.rank.target","P34.fixed.memory.count","P34.Q"],τ.vars x=σ.vars x) ∧ τ.vars canonical.exp=q :=by
  dsimp only
  let n:=(shape o a b c).2.2
  let m:=(shape o a b c).1*(shape o a b c).2.1
  let r:=base R n m
  have hlow:5+m*m ≤ r:=by
    change max (inStart m m) (5+m^2) ≤ R at hreserve
    rw [pow_two] at hreserve
    have hh:(5+m*m) ≤ R:=(le_max_right _ _).trans hreserve
    dsimp [r,base];omega
  obtain ⟨ξ,h1,c1,v1,rank,pad,_,trans,zero,frame1,vars1⟩:=Problem18P34AssemblyMatrixUnitSourceBase20261003.run F h hv ha hb hc hn hcap hreserve
  obtain ⟨τ,h2,c2,v2,gram,frame2,vars2,he⟩:=Problem18P34AssemblyMatrixUnitRegramQ20261003.run F false c1 v1 ha hb hc hn hcap
    ((vars1 _ (by simp)).trans hqr) hqB trans
  have lowframe (s:Nat) (hs:s < r) : val F canonical ws τ s=val F canonical ws ξ s:=by
    have hbase:r ≤ Problem18P34AssemblyMatrixLayout20261003.capacity r n m:=Problem18P34AssemblyMatrixAddressBounds20261003.base_le r n m 10
    have hcap':Problem18P34AssemblyMatrixLayout20261003.capacity r n m ≤ S:=hcap
    apply frame2 s (by omega)
    · left;change s < source r n m
      have hh:=Problem18P34AssemblyMatrixAddressBounds20261003.base_le r n m 7;change r ≤ source r n m at hh;omega
    · left;change s+1 ≤ banks r n m;unfold banks;omega
    · left;change s+1 ≤ sourceGram r n m
      have hh:=Problem18P34AssemblyMatrixAddressBounds20261003.base_le r n m 8;change r ≤ sourceGram r n m at hh;omega
    · left;change s+1 ≤ sourceWork r n m
      have hh:=Problem18P34AssemblyMatrixAddressBounds20261003.base_le r n m 9;change r ≤ sourceWork r n m at hh;omega
  refine ⟨τ,h1.seq h2,c2,v2,?_,?_,gram,?_,?_,?_,he⟩
  · exact (vars2 _ (by simp [Problem18P34AssemblyMatrixGramStartScalars20261003.fixed])).trans rank
  · intro i j
    have hi:=index_lt i j
    change i.val*m+j.val < m*m at hi
    exact (lowframe (5+i.val*m+j.val) (by omega)).trans (pad i j)
  · exact (lowframe 0 (by omega)).trans zero
  · intro s hs hk hsour
    change kernel r n m ≤ s at hk
    change s < sourceTranspose r n m at hsour
    apply (frame2 s hs ?_ ?_ ?_ ?_).trans
    · apply frame1 s hs
      · have hh:=low_before_kernel r n m;change r ≤ s;omega
      · exact hsour
    · left;change s < source r n m;unfold source;omega
    · right;change banks r n m+m*n ≤ s
      exact (Problem18P34AssemblyMatrixUnitaryGramStart20261003.bank_before r n m).trans hk
    · left;change s+1 ≤ sourceGram r n m;unfold sourceGram source;omega
    · left;change s+1 ≤ sourceWork r n m;unfold sourceWork sourceGram source;omega
  · intro x hx
    have hx':x∈Problem18P34AssemblyMatrixGramStartScalars20261003.fixed:=by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl <;> simp [Problem18P34AssemblyMatrixGramStartScalars20261003.fixed]
    exact (vars2 x hx').trans (vars1 x hx)
end
end Mathproof.Problem18P34AssemblyMatrixUnitSourcePrepare20261003
end

-- Module 1480/1686: Mathproof.Meta.Problem18P34AssemblyMatrixUnitIO20261003
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000
namespace Mathproof.Problem18P34AssemblyMatrixUnitIO20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18IMPFieldLayout20261001 Problem18P34Machine20261002IO
open Problem18P34AssemblyMatrixIO20261003
noncomputable section
local instance noReadDec (c:Com) : Decidable (noRead c) :=by
  induction c <;> dsimp [noRead] <;> infer_instance
local instance noWriteDec (c:Com) : Decidable c.NoWrite :=by
  induction c <;> dsimp [Com.NoWrite] <;> infer_instance

@[simp] theorem gather (R m:Nat) (o:Problem18TensorSorting20261001.Order) (t:Bool) :
    TapeSafe canonical (Problem18P34AssemblyMatrixUnitGatherStart20261003.program R m o t) :=by
  simp [Problem18P34AssemblyMatrixUnitGatherStart20261003.program,
    Problem18P34AssemblyMatrixUnitGatherReady20261003.program]
  unfold TapeSafe
  decide
@[simp] theorem power (R m:Nat) (t:Bool) :
    TapeSafe canonical (Problem18P34AssemblyMatrixUnitaryGramStart20261003.program R m t) :=by
  simp [Problem18P34AssemblyMatrixUnitaryGramStart20261003.program]
  unfold TapeSafe
  decide
@[simp] theorem regram (R m:Nat) (o:Problem18TensorSorting20261001.Order) (t:Bool) :
    TapeSafe canonical (Problem18P34AssemblyMatrixUnitRegramQ20261003.program R m o t) :=by
  simp [Problem18P34AssemblyMatrixUnitRegramQ20261003.program,Problem18P34AssemblyMatrixUnitRegram20261003.program]
@[simp] theorem target (R u v:Nat) (o:Problem18TensorSorting20261001.Order) :
    TapeSafe canonical (Problem18P34AssemblyMatrixUnitTargetPrepare20261003.program R u v o) :=by
  simp [Problem18P34AssemblyMatrixUnitTargetPrepare20261003.program,Problem18P34AssemblyMatrixUnitTargetBase20261003.program]
@[simp] theorem source (R u v:Nat) (o:Problem18TensorSorting20261001.Order) :
    TapeSafe canonical (Problem18P34AssemblyMatrixUnitSourcePrepare20261003.program R u v o) :=by
  simp [Problem18P34AssemblyMatrixUnitSourcePrepare20261003.program,Problem18P34AssemblyMatrixUnitSourceBase20261003.program]
end
end Mathproof.Problem18P34AssemblyMatrixUnitIO20261003
end

-- Module 1481/1686: Mathproof.Meta.Problem18P34AssemblyMatrixUnitPairPrepare20261003
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
namespace Mathproof.Problem18P34AssemblyMatrixUnitPairPrepare20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001 Problem18ClaudeIMPSlots20261001
open Problem18TensorSorting20261001 Problem18P34AssemblyMatrixContext20261003
open Problem18P34AssemblyMatrixGatherStart20261003 (compact destination)
open Problem18P34AssemblyMatrixGramSetup20261003 (ws)
open Problem18P34AssemblyMatrixUnitResults20261003 Problem18P34AssemblyMatrixLayout20261003
open Problem18P34AssemblyMatrixReserve20261003 Problem18P34AssemblyMatrixPreservation20261003
open Problem18ClaudeIMPLoad20261001 Problem18P34Frontend20261003Padding
noncomputable section

def program (R u v : Nat) (o : Order) : Com :=
  .seq (Problem18P34AssemblyMatrixUnitTargetPrepare20261003.program R u v o)
    (Problem18P34AssemblyMatrixUnitSourcePrepare20261003.program R u v o)

def block (r c m : Nat) (t : Fin 4) : Nat := match t.val with
  | 0=>5
  | 1=>kernel r c m
  | 2=>sourceGram r c m
  | _=>targetGram r c m

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)
def cost (R u v n volume q : Nat) :=
  Problem18P34AssemblyMatrixUnitTargetPrepare20261003.cost F R u v n volume q+
  Problem18P34AssemblyMatrixUnitSourcePrepare20261003.cost F R u v n volume q

/-- Executed complete matrix-parameter producer from the two actual tensor buffers.
The four output blocks are precisely the integer-template parameter ABI. -/
theorem run {q : Nat} (d : Problem18UnitaryRootField20260930.UnitaryFieldData (K:=K) q) {B S R a b c : Nat} {σ : Env} {o : Order} {A G : RectTensor a b c K}
    (h : Context F S B a b c o A G σ) (hv : ValidMemory F B σ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hn : 2*(a*b*c*F.e) < B)
    (hcap : compact R (shape o a b c).2.2 ((shape o a b c).1*(shape o a b c).2.1) ≤ S)
    (hreserve : max (inStart ((shape o a b c).1*(shape o a b c).2.1)
      ((shape o a b c).1*(shape o a b c).2.1)) (5+((shape o a b c).1*(shape o a b c).2.1)^2) ≤ R)
    (hqr:σ.vars "P34.Q"=q) (hqB:q < B) :
    let n:=(shape o a b c).2.2
    let m:=(shape o a b c).1*(shape o a b c).2.1
    let r:=base R n m
    ∃τ,Run B (program R (shape o a b c).1 (shape o a b c).2.1 o) σ τ
      (cost F R (shape o a b c).1 (shape o a b c).2.1 n (a*b*c) q) ∧
      Context F S B a b c o A G τ ∧ ValidMemory F B τ ∧
      τ.vars "P34.rank.source"=Problem18P34Frontend20261003Rank.unitary (tensorEquiv o A) ∧
      τ.vars "P34.rank.target"=Problem18P34Frontend20261003Rank.unitary (tensorEquiv o G) ∧
      (∀t:Fin 4,∀i j:Fin m,val F canonical ws τ (block r n m t+i.val*m+j.val)=
        Problem18P34Frontend20261003UnitaryTemplates.data d (tensorEquiv o A) (tensorEquiv o G) (t,i,j)) ∧
      val F canonical ws τ 0=0 ∧
      (∀x∈["P34.fixed.memory.count","P34.Q"],τ.vars x=σ.vars x) ∧
      τ.vars canonical.exp=q ∧ τ.out=σ.out := by
  dsimp only
  let n:=(shape o a b c).2.2
  let m:=(shape o a b c).1*(shape o a b c).2.1
  let r:=base R n m
  have hcap':Problem18P34AssemblyMatrixLayout20261003.capacity r n m ≤ S:=hcap
  obtain ⟨ξ,ht,c1,v1,rank1,kern1,gram1,vars1,exp1⟩:=
    Problem18P34AssemblyMatrixUnitTargetPrepare20261003.run F h hv ha hb hc hn hcap hreserve hqr hqB
  obtain ⟨τ,hs,c2,v2,rank2,pad2,gram2,zero2,frame2,vars2,exp2⟩:=
    Problem18P34AssemblyMatrixUnitSourcePrepare20261003.run F c1 v1 ha hb hc hn hcap hreserve ((vars1 _ (by simp)).trans hqr) hqB
  refine ⟨τ,ht.seq hs,c2,v2,rank2,(vars2 _ (by simp)).trans rank1,?_,zero2,?_,exp2,?_⟩
  · intro t i j
    have hi:=index_lt i j
    change i.val*m+j.val < m*m at hi
    obtain ⟨hks,hgs,hss⟩:=saved_slots hcap' i j
    have ho:=old_before_source r n m
    have hk:r ≤ kernel r n m:=low_before_kernel r n m
    have hg:r ≤ targetGram r n m:=Problem18P34AssemblyMatrixAddressBounds20261003.base_le r n m 4
    fin_cases t
    · exact (pad2 i j).trans (block0 d (tensorEquiv o A) (tensorEquiv o G) i j).symm
    · change val F canonical ws τ (kernel r n m+i.val*m+j.val)=_
      exact ((frame2 _ hks (by change kernel r n m ≤ kernel r n m+i.val*m+j.val;omega) (by change kernel r n m+i.val*m+j.val < sourceTranspose r n m;omega)).trans (kern1 i j)).trans
        (block1 d (tensorEquiv o A) (tensorEquiv o G) i j).symm
    · change val F canonical ws τ (sourceGram r n m+i.val*m+j.val)=_
      exact ((Problem18P34AssemblyMatrixMemory20261003.matrix_slot F τ ws i j).symm.trans
        (congrFun (congrFun gram2 i) j)).trans (block2 d (tensorEquiv o A) (tensorEquiv o G) i j).symm
    · change val F canonical ws τ (targetGram r n m+i.val*m+j.val)=_
      exact ((frame2 _ hgs (by change kernel r n m ≤ targetGram r n m+i.val*m+j.val;unfold targetGram target transpose;omega) (by change targetGram r n m+i.val*m+j.val < sourceTranspose r n m;omega)).trans
        ((Problem18P34AssemblyMatrixMemory20261003.matrix_slot F ξ ws i j).symm.trans
          (congrFun (congrFun gram1 i) j))).trans (block3 d (tensorEquiv o A) (tensorEquiv o G) i j).symm
  · intro x hx
    exact (vars2 x (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hx ⊢;tauto)).trans
      (vars1 x (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hx ⊢;tauto))
  · exact (run_frame (ht.seq hs)).2.2.2.2 (by
      change (Lax13Proofs.Imp.Com.seq _ _).NoWrite
      exact ⟨(Problem18P34AssemblyMatrixUnitIO20261003.target R _ _ o).2,
        (Problem18P34AssemblyMatrixUnitIO20261003.source R _ _ o).2⟩)
end
end Mathproof.Problem18P34AssemblyMatrixUnitPairPrepare20261003
end

-- Module 1497/1686: Mathproof.Meta.Problem18P34Frontend20261003UnitaryMatrixPack
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace Mathproof.Problem18P34Frontend20261003UnitaryMatrixPack
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ConcreteSolverNames20261002
open Problem18P34AssemblyMatrixPacked20261003 (pointers pointer)
open Problem18P34Frontend20261003CoordinateSelect Problem18P34Frontend20261003UnitaryPacked
open Problem18P34Subfield20261003Semantics Problem18P34Subfield20261003Descent
open Problem18UnitaryRootField20260930 Problem18IMPFieldPrimitives20261001
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [SolverSize K] [SolverBase K]

def program (a b s : Nat) : Com :=
  .seq (.assign names.q.N (.lit ((a*b)*(a*b))))
    (.seq (Problem18P34AssemblyMatrixPack20261003.program ((a*b)*(a*b)) (s+1) pointers)
      Problem18IMPSlotsMemory20261001.program)

theorem run (F : FieldPresentation K) {a b c q n ds S B M : Nat}
    (d : UnitaryFieldData (K:=K) q) (A T : Matrix (Fin c) (Fin a×Fin b) K) (s : Nat) (σ : Env)
    (h:Problem18P34Frontend20261003SubfieldSolve.Storage F n ds S B M σ)
    (hm:σ.vars canonical.modBase=0) (hw:σ.vars names.q.WS=F.e+1)
    (hM:M=F.e+1+S*F.e) (hfit:s+count a b ≤ S)
    (hp:∀t:Fin 4,σ.vars (pointer t)<B ∧ σ.vars (pointer t)+(a*b)*(a*b) ≤ S)
    (hsep:∀t:Fin 4,σ.vars (pointer t)+(a*b)*(a*b) ≤ s+1 ∨
      s+count a b ≤ σ.vars (pointer t))
    (hdata:∀t:Fin 4,∀i j:Fin (a*b),val F canonical names.q.WS σ
      (σ.vars (pointer t)+i.val*(a*b)+j.val)=Problem18P34Frontend20261003UnitaryTemplates.data d A T (t,i,j)) :
    ∃τ,Run B (program a b s) σ τ
        (2+(4*Problem18P34AssemblyMatrixPack20261003.stepCost F ((a*b)*(a*b))+1)+3) ∧
      Problem18P34Frontend20261003SubfieldSolve.Storage F n ds S B M τ ∧
      ValidMemory F B τ ∧
      (∀z:UParams a b,val F canonical names.q.WS τ (s+(matrixIndex z).val)=
        Problem18P34Frontend20261003UnitaryTemplates.data d A T z) ∧
      (∀x,x∉regNames canonical → x≠names.q.j → x≠names.q.N → τ.vars x=σ.vars x) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out ∧
      τ.vars canonical.modBase=σ.vars canonical.modBase ∧ τ.vars canonical.exp=σ.vars canonical.exp := by
  have hSB:=h.slots.slots_word
  have hfit':s+1+4*((a*b)*(a*b)) ≤ S:=by simpa only [count,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hfit
  let ξ:=σ.setVar names.q.N ((a*b)*(a*b))
  have hr0:Run B (.assign names.q.N (.lit ((a*b)*(a*b)))) σ ξ 2:=
    Run.assign (evalB_lit (by omega))
  have hsξ:Slots F canonical names.q.WS S B ξ:=h.slots.setVar F canonical (by decide) (by decide) _
  have hpξ (t:Fin 4):ξ.vars (pointer t)=σ.vars (pointer t):=by fin_cases t <;> simp [ξ,pointer,pointers,names]
  have hvξ (j:Nat):val F canonical names.q.WS ξ j=val F canonical names.q.WS σ j:=
    val_setVar F canonical (by decide) σ _ j
  have hregs:∀r∈pointers,r∉regNames canonical ∧ r≠names.q.j:=by
    intro r hr;simp only [pointers,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl <;> constructor <;> decide
  have hptr (r:String) (hr:r∈pointers):∃t:Fin 4,pointer t=r:=by
    obtain ⟨i,hi,he⟩:=List.getElem_of_mem hr
    exact ⟨⟨i,by simpa [pointers] using hi⟩,he⟩
  obtain ⟨η,hr1,hsη,hpacked,hext,hvars,harrays,hi,ho⟩:=Problem18P34AssemblyMatrixPack20261003.run F (N:=(a*b)*(a*b)) (x:=s+1) pointers ξ
    hsξ (by simp [ξ]) (by omega) (by simpa [pointers] using hfit') hregs
    (fun r hr=>by obtain ⟨t,rfl⟩:=hptr r hr;rw [hpξ];exact hp t)
    (fun r hr=>by obtain ⟨t,rfl⟩:=hptr r hr;rw [hpξ];simpa [pointers,count,Nat.add_assoc] using hsep t)
  have hreg (x:String) (hx:x∉regNames canonical) (hj:x≠names.q.j) (hN:x≠names.q.N):η.vars x=σ.vars x:=by
    rw [hvars x hx hj];simp only [ξ,vars_setVar,if_neg hN]
  have hlen:(η.arrs canonical.mem).length=F.e+1+S*F.e:=by
    rw [(run_frame hr1).2.2.1];exact h.memoryLength.trans hM
  have hfieldsη (x:String) (hx:x=canonical.modBase ∨ x=canonical.exp):η.vars x=σ.vars x:=by
    rw [(run_frame hr1).1 x (by
      rcases hx with rfl|rfl <;>
      simp only [Problem18P34AssemblyMatrixPack20261003.program,pointers,scalarWrites,
        Finset.mem_union,not_or]
      all_goals dsimp only [Problem18ClaudeIMPCopy20261001.copyLoop,
        Problem18ClaudeIMPCopy20261001.copyBody,Problem18ClaudeIMPAxpy20261001.mcall,
        Problem18ClaudeFieldMacros20261001.call,Problem18ClaudeFieldMacrosInstancePow20261001.fieldMacros]
      all_goals simp only [scalarWrites,Finset.mem_union,not_or]
      all_goals decide)]
    rcases hx with rfl|rfl <;> simp [ξ,names,canonical]
  obtain ⟨τ,hr2,hvτ,hsτ,hvals,hregsτ,hiτ,hoτ⟩:=Problem18IMPSlotsMemory20261001.reset_run F hsη
    ((hfieldsη _ (Or.inl rfl)).trans hm)
    ((hreg _ (by decide) (by decide) (by decide)).trans hw) hlen
  have hr:Run B (program a b s) σ τ
      (2+(4*Problem18P34AssemblyMatrixPack20261003.stepCost F ((a*b)*(a*b))+1)+3):=by
    simpa only [program,pointers,List.length_cons,List.length_nil,Nat.add_assoc] using hr0.seq (hr1.seq hr2)
  have hframe (x:String) (hx:x∉regNames canonical) (hj:x≠names.q.j) (hN:x≠names.q.N):τ.vars x=σ.vars x:=
    (hregsτ x).trans (hreg x hx hj hN)
  have hz:val F canonical names.q.WS τ 0=0:=by
    rw [hvals 0 (by omega),hext 0 (by omega) (Or.inl (by omega)),hvξ]
    exact h.zero
  have hstorage:=Problem18P34Subfield20261003Storage.run_storage F h hr hsτ hz
    (hframe "P34.fixed.memory.count" (by decide) (by decide) (by decide))
    (hframe names.qr (by decide) (by decide) (by decide))
  refine ⟨τ,hr,hstorage,hvτ,?_,hframe,hiτ.trans hi,hoτ.trans ho,
    (hregsτ _).trans (hfieldsη _ (Or.inl rfl)),(hregsτ _).trans (hfieldsη _ (Or.inr rfl))⟩
  rintro ⟨t,i,j⟩
  have hij:i.val*(a*b)+j.val<(a*b)*(a*b):=by
    have hh:=Nat.mul_le_mul_right (a*b) (Nat.succ_le_of_lt i.isLt)
    have hj:=j.isLt;nlinarith
  have hh:=hpacked t (i.val*(a*b)+j.val) hij
  have hpv:ξ.vars pointers[t]=σ.vars (pointer t):=hpξ t
  change val F canonical names.q.WS η (s+1+t.val*((a*b)*(a*b))+(i.val*(a*b)+j.val)) =
    val F canonical names.q.WS ξ (ξ.vars (pointer t)+(i.val*(a*b)+j.val)) at hh
  rw [hpξ t,hvξ] at hh
  have hh':val F canonical names.q.WS η (s+1+t.val*((a*b)*(a*b))+(i.val*(a*b)+j.val))=
      Problem18P34Frontend20261003UnitaryTemplates.data d A T (t,i,j):=
    hh.trans (by simpa only [Nat.add_assoc] using hdata t i j)
  rw [hvals _ (by have hz: (matrixIndex (t,i,j)).val<count a b:=(matrixIndex _).isLt;omega)]
  simpa only [matrixIndex,Problem18P34Frontend20261003UnitaryLayout.matrix_address,Nat.add_assoc] using hh'
end
end Mathproof.Problem18P34Frontend20261003UnitaryMatrixPack
end

-- Module 1498/1686: Mathproof.Meta.Problem18P34Frontend20261003UnitaryMatrixSolve
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Mathproof.Problem18P34Frontend20261003UnitaryMatrixSolve
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFixedCoordinates20261001
open Problem18UnitaryRootField20260930 Problem18ExplicitFixedCoordinates20261001
open Problem18IMPFieldPresentation20261001 Problem18P34Frontend20261003CoordinateStep
open Problem18ClaudeIMPSlots20261001 Problem18ConcreteSolverNames20261002
open Problem18P34Frontend20261003CoordinateSelect Problem18P34Frontend20261003UnitaryPacked
open Problem18P34Frontend20261003Dense Problem18P34Frontend20261003Layout
open Problem18InvolutionNorm20260930 Problem18IMPFieldCircuit20261001
open Problem18P34Subfield20261003Semantics Problem18P34Subfield20261003Descent
open Problem18P34Frontend20261003Unitary (sourceRank targetRank)
noncomputable section
attribute [local instance] Classical.propDecidable
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {a b c q : Nat}

open Problem18P34AssemblyMatrixPacked20261003 (pointer)
def program [SolverSize K] [SolverBase K] (F : FieldPresentation K) (a b s w o : Nat) : Com :=
  .seq (Problem18P34Frontend20261003UnitaryMatrixPack.program a b s)
    (Problem18P34Frontend20261003UnitaryReady.program F a b s w o)

theorem run (F : FieldPresentation K) (d : UnitaryFieldData (K:=K) q)
    (A T : Matrix (Fin c) (Fin a×Fin b) K) :
    letI : SolverSize K:=⟨q⟩
    letI : SolverBase K:=⟨fixedField d.automorphism⟩
    letI : StarRing K:=d.starRing
    ∀(s w o S B M : Nat) (σ : Env)
    (h : Problem18P34Frontend20261003SubfieldSolve.Storage F (2*(a*a+b*b)) (degree (templates a b)) S B M σ)
    (hm : σ.vars canonical.modBase=0) (hw : σ.vars names.q.WS=F.e+1)
    (hM : M=F.e+1+S*F.e)
    (hspos : 0<s) (hsw : s+count a b ≤ w) (hwo : w+8 ≤ o) (ho : o+2*count a b ≤ S)
    (hd : params (templates a b)+(2+2*(4*((a*b)*(a*b)))) ≤ S)
    (hsep : params (templates a b)+(2+2*(4*((a*b)*(a*b)))) ≤ o)
    (hq : σ.vars canonical.exp=q) (hqB : q<B)
    (hp : ∀t:Fin 4,σ.vars (pointer t)<B ∧ σ.vars (pointer t)+(a*b)*(a*b) ≤ S)
    (hblocks : ∀t:Fin 4,σ.vars (pointer t)+(a*b)*(a*b) ≤ s+1 ∨ s+count a b ≤ σ.vars (pointer t))
    (hdata : ∀t:Fin 4,∀i j:Fin (a*b),val F canonical names.q.WS σ
      (σ.vars (pointer t)+i.val*(a*b)+j.val)=Problem18P34Frontend20261003UnitaryTemplates.data d A T (t,i,j))
    (hnpos : 0<2*(a*a+b*b)) (hspace : space (templates a b) ≤ S) (hconst : constant (templates a b) ≤ B)
    (hth : Problem18P34Control20261002Certificate.threshold (2*(a*a+b*b)) (degree (templates a b))+1<B)
    (hbox : Problem18ComponentParameters20261001.boxSize (2*(a*a+b*b)) (degree (templates a b))+1<B)
    (hsmallS : Problem18P34Subfield20261003SmallBounds.slots (2*(a*a+b*b)) (degree (templates a b)) ≤ S)
    (hsmallB : Problem18P34Subfield20261003SmallBounds.words (2*(a*a+b*b)) (degree (templates a b))<B)
    (hsource : σ.vars sourceRank=Problem18P34Frontend20261003Rank.unitary A)
    (htarget : σ.vars targetRank=Problem18P34Frontend20261003Rank.unitary T)
    (hsB : σ.vars sourceRank<B) (htB : σ.vars targetRank<B) (hout : σ.out=[]),
    ∃τ,Run B (program F a b s w o) σ τ
        ((2+(4*Problem18P34AssemblyMatrixPack20261003.stepCost F ((a*b)*(a*b))+1)+3)+
          (18+(Problem18P34Frontend20261003CoordinatePrepare.cost F a b q (params (templates a b))+
          Problem18P34Frontend20261003Unitary.cost F a b M))) ∧
      τ.out=Problem18RAMAnswerCodec20261001.answerWords
        (some (decide (Problem18Assembly.RectUnitaryEquivalent A T))) := by
  letI : SolverSize K:=⟨q⟩
  letI : SolverBase K:=⟨fixedField d.automorphism⟩
  letI : StarRing K:=d.starRing
  intro s w o S B M σ h hm hw hM hspos hsw hwo ho hd hsep hq hqB hp hblocks hdata
    hnpos hspace hconst hth hbox hsmallS hsmallB hsource htarget hsB htB hout
  obtain ⟨ξ,hr,hξ,hvξ,hraw,hvars,hi,hoξ,hmod,hexp⟩:=Problem18P34Frontend20261003UnitaryMatrixPack.run
    F d A T s σ h hm hw hM (by omega) hp hblocks hdata
  have hws:ξ.vars names.q.WS=σ.vars names.q.WS:=hvars _ (by decide) (by decide) (by decide)
  have hs':ξ.vars sourceRank=σ.vars sourceRank:=hvars _ (by decide) (by decide) (by decide)
  have ht':ξ.vars targetRank=σ.vars targetRank:=hvars _ (by decide) (by decide) (by decide)
  obtain ⟨τ,ht,hanswer⟩:=Problem18P34Frontend20261003UnitaryReady.run F d A T s w o S B M ξ hξ hvξ
    (hmod.trans hm) (by rw [hws,hw];omega)
    hspos hsw hwo ho hd hsep (hexp.trans hq) hqB hraw
    hnpos hspace hconst hth hbox hsmallS hsmallB
    (hs'.trans hsource) (ht'.trans htarget) (hs' ▸ hsB) (ht' ▸ htB) (hoξ.trans hout)
  exact ⟨τ,hr.seq ht,hanswer⟩
end
end Mathproof.Problem18P34Frontend20261003UnitaryMatrixSolve
end

-- Module 1499/1686: Mathproof.Meta.Problem18P34Frontend20261003UnitaryPlacement
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Mathproof.Problem18P34Frontend20261003UnitaryPlacement
open Problem18P34Frontend20261003UnitaryPacked Problem18P34Frontend20261003Layout
open Problem18P34Frontend20261003CoordinateSelect
open Problem18AllFormatRoot20260930
noncomputable section

def source (a b : Nat) :=space (templates a b)+1
def work (a b : Nat) :=source a b+count a b
def output (a b : Nat) :=work a b+8
def reserve (a b : Nat) :=output a b+2*count a b

theorem placement (a b S : Nat) (h:reserve a b ≤ S) :
    0<source a b ∧ source a b+count a b ≤ work a b ∧ work a b+8 ≤ output a b ∧
    output a b+2*count a b ≤ S ∧
    params (templates a b)+(2+2*(4*((a*b)*(a*b)))) ≤ S ∧
    params (templates a b)+(2+2*(4*((a*b)*(a*b)))) ≤ output a b := by
  have hp:params (templates a b)+(2+2*(4*((a*b)*(a*b)))) ≤ space (templates a b):=by
    unfold space scratch;omega
  dsimp only [source,work,output,reserve] at h ⊢
  omega

theorem ready_uniform {K J : Type} [Field K] [Fintype K] [DecidableEq K]
    [Field J] [Fintype J] [DecidableEq J]
    [Problem18P34Subfield20261003Semantics.SolverSize K]
    [Problem18P34Subfield20261003Descent.SolverBase K]
    [Problem18P34Subfield20261003Semantics.SolverSize J]
    [Problem18P34Subfield20261003Descent.SolverBase J]
    (F : FieldPresentation K) (G : FieldPresentation J) (a b s w o : Nat) :
    Problem18P34Frontend20261003UnitaryReady.program F a b s w o=
      Problem18P34Frontend20261003UnitaryReady.program G a b s w o := by
  simp only [Problem18P34Frontend20261003UnitaryReady.program,
    Problem18P34Frontend20261003UnitaryTail.program,
    Problem18P34Frontend20261003CoordinatePrepare.program,
    Problem18P34Frontend20261003CoordinatePack.program,
    Problem18P34Frontend20261003Reindex.uniform F G,
    Problem18P34Subfield20261003QueryResources.unitary_uniform F G]
end
end Mathproof.Problem18P34Frontend20261003UnitaryPlacement
end

-- Module 1500/1686: Mathproof.Meta.Problem18P34AssemblyMatrixUnitary20261003
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
namespace Mathproof.Problem18P34AssemblyMatrixUnitary20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001 Problem18ClaudeIMPSlots20261001
open Problem18TensorSorting20261001 Problem18P34AssemblyMatrixContext20261003
open Problem18P34AssemblyMatrixGatherStart20261003 (compact)
open Problem18P34AssemblyMatrixGramSetup20261003 (ws)
open Problem18P34AssemblyMatrixResults20261003 Problem18P34AssemblyMatrixLayout20261003
open Problem18P34AssemblyMatrixReserve20261003 Problem18P34AssemblyMatrixPreservation20261003
open Problem18ClaudeIMPLoad20261001 Problem18P34Frontend20261003Padding
open Problem18P34Frontend20261003UnitaryPacked Problem18P34Frontend20261003Dense
open Problem18P34Frontend20261003Layout Problem18P34Frontend20261003SubfieldSolve
open Problem18P34Subfield20261003Semantics (SolverSize)
open Problem18P34Subfield20261003Descent (SolverBase)
open Problem18UnitaryRootField20260930
noncomputable section
attribute [local instance] Classical.propDecidable
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

def program [SolverSize K] [SolverBase K] (R a b : Nat) (o : Order) : Com :=
  .seq (Problem18P34AssemblyMatrixUnitPairPrepare20261003.program R a b o)
  (.seq (Problem18P34AssemblyMatrixAddressLoad20261003.commandsOf
    (Problem18P34AssemblyMatrixAddressLoad20261003.pack R (a*b)))
    (Problem18P34Frontend20261003UnitaryMatrixSolve.program F a b
      (Problem18P34Frontend20261003UnitaryPlacement.source a b)
      (Problem18P34Frontend20261003UnitaryPlacement.work a b)
      (Problem18P34Frontend20261003UnitaryPlacement.output a b)))

def cost [SolverSize K] [SolverBase K] (R a b c volume M q : Nat) :=
  Problem18P34AssemblyMatrixUnitPairPrepare20261003.cost F R a b c volume q+
  (Problem18P34AssemblyMatrixPackStart20261003.cost R (a*b)+
    ((2+(4*Problem18P34AssemblyMatrixPack20261003.stepCost F ((a*b)*(a*b))+1)+3)+
      (18+(Problem18P34Frontend20261003CoordinatePrepare.cost F a b q (params (templates a b))+
        Problem18P34Frontend20261003Unitary.cost F a b M))))

private theorem source_count_le_reserve (a b : Nat) :
    Problem18P34Frontend20261003UnitaryPlacement.source a b+
      Problem18P34Frontend20261003CoordinateSelect.count a b ≤
    Problem18P34Frontend20261003UnitaryPlacement.reserve a b := by
  unfold Problem18P34Frontend20261003UnitaryPlacement.reserve
    Problem18P34Frontend20261003UnitaryPlacement.output
    Problem18P34Frontend20261003UnitaryPlacement.work
  omega

/-- Concrete unitary controller; every algorithmic stage is an actual Run. -/
theorem run {q : Nat} (d : UnitaryFieldData (K:=K) q) :
    letI : SolverSize K:=⟨q⟩
    letI : SolverBase K:=⟨Problem18InvolutionNorm20260930.fixedField d.automorphism⟩
    letI : StarRing K:=d.starRing
    ∀{B S R M a b c : Nat} {σ : Env} {o : Order} {A G : RectTensor a b c K}
    (h : Context F S B a b c o A G σ) (hv : ValidMemory F B σ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hnative : 2*(a*b*c*F.e) < B)
    (hstorage : Storage F (2*((shape o a b c).1^2+(shape o a b c).2.1^2))
      (degree (templates (shape o a b c).1 (shape o a b c).2.1)) S B M σ)
    (hM : M=F.e+1+S*F.e)
    (hcap : compact R (shape o a b c).2.2 ((shape o a b c).1*(shape o a b c).2.1) ≤ S)
    (hreserve : max (inStart ((shape o a b c).1*(shape o a b c).2.1)
      ((shape o a b c).1*(shape o a b c).2.1)) (5+((shape o a b c).1*(shape o a b c).2.1)^2) ≤ R)
    (hlow : 5+((shape o a b c).1*(shape o a b c).2.1)^2 ≤
      Problem18P34Frontend20261003UnitaryPlacement.source (shape o a b c).1 (shape o a b c).2.1+1)
    (hR : Problem18P34Frontend20261003UnitaryPlacement.reserve (shape o a b c).1 (shape o a b c).2.1 ≤ R)
    (hspace : space (templates (shape o a b c).1 (shape o a b c).2.1) ≤ S)
    (hconst : constant (templates (shape o a b c).1 (shape o a b c).2.1) ≤ B)
    (hth : Problem18P34Control20261002Certificate.threshold
      (2*((shape o a b c).1^2+(shape o a b c).2.1^2)) (degree (templates (shape o a b c).1 (shape o a b c).2.1))+1 < B)
    (hbox : Problem18ComponentParameters20261001.boxSize
      (2*((shape o a b c).1^2+(shape o a b c).2.1^2)) (degree (templates (shape o a b c).1 (shape o a b c).2.1))+1 < B)
    (hsmallS : Problem18P34Subfield20261003SmallBounds.slots
      (2*((shape o a b c).1^2+(shape o a b c).2.1^2)) (degree (templates (shape o a b c).1 (shape o a b c).2.1)) ≤ S)
    (hsmallB : Problem18P34Subfield20261003SmallBounds.words
      (2*((shape o a b c).1^2+(shape o a b c).2.1^2)) (degree (templates (shape o a b c).1 (shape o a b c).2.1)) < B)
    (hQ : σ.vars "P34.Q"=q) (hqB : q < B) (hout : σ.out=[]),
    ∃τ,Run B (program F R (shape o a b c).1 (shape o a b c).2.1 o) σ τ
      (cost F R (shape o a b c).1 (shape o a b c).2.1 (shape o a b c).2.2 (a*b*c) M q) ∧
      τ.out=Problem18RAMAnswerCodec20261001.answerWords
        (some (decide (Problem18Assembly.RectUnitaryEquivalent (tensorEquiv o A) (tensorEquiv o G)))) := by
  letI : SolverSize K:=⟨q⟩
  letI : SolverBase K:=⟨Problem18InvolutionNorm20260930.fixedField d.automorphism⟩
  letI : StarRing K:=d.starRing
  intro B S R M a b c σ o A G h hv ha hb hc hnative hstorage hM hcap hreserve hlow hR
    hspace hconst hth hbox hsmallS hsmallB hQ hqB hout
  let u:=(shape o a b c).1
  let v:=(shape o a b c).2.1
  let n:=(shape o a b c).2.2
  let m:=u*v
  let r:=base R n m
  have hpositive := shape_positive o ha hb hc
  have hn0 : 0 < n := by exact hpositive.2.2
  have hu : 0 < u := by exact hpositive.1
  have hcap':Problem18P34AssemblyMatrixLayout20261003.capacity r n m ≤ S:=by
    exact hcap
  have hlowR:5+m*m ≤ R:=by change max _ (5+m^2) ≤ R at hreserve;rw [pow_two] at hreserve;omega
  obtain ⟨ξ,hp,cp,vp,ranks,rankt,data,zero,vars,hexp,houtp⟩:=Problem18P34AssemblyMatrixUnitPairPrepare20261003.run F d
    h hv ha hb hc hnative hcap hreserve hQ hqB
  obtain ⟨hl,cl,vl,values,lvars,arrays,hin,houtl⟩:=Problem18P34AssemblyMatrixPackStart20261003.run F cp vp hn0 hcap'
  let ζ:=Problem18P34AssemblyMatrixAddressLoad20261003.state
    (Problem18P34AssemblyMatrixAddressLoad20261003.pack R m) n F.e (ξ.vars ws) ξ
  obtain ⟨hN,hp0,hp1,hp2,hp3⟩:=Problem18P34AssemblyMatrixPackStart20261003.fields R n m F.e (ξ.vars ws) ξ
  have ptr (t:Fin 4) : ζ.vars (Problem18P34AssemblyMatrixPacked20261003.pointer t)=
      Problem18P34AssemblyMatrixUnitPairPrepare20261003.block r n m t:=by
    fin_cases t
    · exact hp0
    · exact hp1
    · exact hp2
    · exact hp3
  have hbks (t:Fin 4) : ζ.vars (Problem18P34AssemblyMatrixPacked20261003.pointer t)+m*m ≤ S:=by
    rw [ptr]
    have hkernel:=old_before_source r n m
    have hbase:r ≤ Problem18P34AssemblyMatrixLayout20261003.capacity r n m:=
      Problem18P34AssemblyMatrixAddressBounds20261003.base_le r n m 10
    have hRr:R ≤ r:=by dsimp [r,base];omega
    fin_cases t
    · change 5+m*m ≤ S
      exact hlowR.trans (hRr.trans (hbase.trans hcap'))
    · change kernel r n m+m*m ≤ S
      unfold Problem18P34AssemblyMatrixLayout20261003.capacity sourceWork sourceGram source at hcap'
      omega
    · change sourceGram r n m+m*m ≤ S
      unfold Problem18P34AssemblyMatrixLayout20261003.capacity sourceWork at hcap'
      omega
    · change targetGram r n m+m*m ≤ S
      unfold Problem18P34AssemblyMatrixLayout20261003.capacity sourceWork sourceGram source at hcap'
      omega
  have hcount:ζ.vars "P34.fixed.memory.count"=σ.vars "P34.fixed.memory.count":=
    (lvars _ (by simp [Problem18P34AssemblyMatrixPackStart20261003.fixed])).trans (vars _ (by simp))
  have hcard:ζ.vars "P34.Q"=σ.vars "P34.Q":=
    (lvars _ (by simp [Problem18P34AssemblyMatrixPackStart20261003.fixed])).trans (vars _ (by simp))
  have hz:val F canonical ws ζ 0=0:=(values 0).trans zero
  have hzstorage:Storage F (2*(u*u+v*v)) (degree (templates u v)) S B M ζ:=by
    apply Problem18P34Subfield20261003Storage.run_storage F
      (by simpa only [pow_two] using hstorage) (hp.seq hl) cl.slots hz hcount hcard
  have hsr:ζ.vars "P34.rank.source"=Problem18P34Frontend20261003Rank.unitary (tensorEquiv o A):=
    (lvars _ (by simp [Problem18P34AssemblyMatrixPackStart20261003.fixed])).trans ranks
  have htr:ζ.vars "P34.rank.target"=Problem18P34Frontend20261003Rank.unitary (tensorEquiv o G):=
    (lvars _ (by simp [Problem18P34AssemblyMatrixPackStart20261003.fixed])).trans rankt
  have hsrB:ζ.vars "P34.rank.source"<B:=by
    rw [hsr]
    have hle:=Problem18P34Input20261002Compression.compressed_length (Problem18P34Frontend20261003UnitarySystem.matrix (tensorEquiv o A))
    change Problem18P34Frontend20261003Rank.unitary (tensorEquiv o A) ≤  m at hle
    have hm: m ≤ S:=((Problem18P34AssemblyMatrixAddressBounds20261003.small_le r n m).2.1).trans hcap'
    exact hle.trans_lt (hm.trans_lt cl.slots.slots_word)
  have htrB:ζ.vars "P34.rank.target"<B:=by
    rw [htr]
    have hle:=Problem18P34Input20261002Compression.compressed_length (Problem18P34Frontend20261003UnitarySystem.matrix (tensorEquiv o G))
    change Problem18P34Frontend20261003Rank.unitary (tensorEquiv o G) ≤  m at hle
    have hm: m ≤ S:=((Problem18P34AssemblyMatrixAddressBounds20261003.small_le r n m).2.1).trans hcap'
    exact hle.trans_lt (hm.trans_lt cl.slots.slots_word)
  have hRr:R ≤ r:=by dsimp [r,base];omega
  have hrS:r ≤ S:=(Problem18P34AssemblyMatrixAddressBounds20261003.base_le r n m 10).trans hcap'
  have hRuv : Problem18P34Frontend20261003UnitaryPlacement.reserve u v ≤ R := by
    simpa only [u,v] using hR
  have hlowuv : 5+m*m ≤ Problem18P34Frontend20261003UnitaryPlacement.source u v+1 := by
    simpa only [m,u,v,pow_two] using hlow
  have placement:=Problem18P34Frontend20261003UnitaryPlacement.placement u v S
    (hRuv.trans (hRr.trans hrS))
  have he:ζ.vars canonical.exp=q:=by
    calc
      _=ξ.vars canonical.exp:=Problem18P34AssemblyMatrixAddressState20261003.state_scalar _ _ _ _ _ _ (by
        simp [Problem18P34AssemblyMatrixAddressLoad20261003.pack,
          Problem18P34AssemblyMatrixAugment20261003.q,Problem18ConcreteSolverNames20261002.names,canonical])
      _=q:=hexp
  obtain ⟨τ,hr,answer⟩:=Problem18P34Frontend20261003UnitaryMatrixSolve.run F d (tensorEquiv o A) (tensorEquiv o G)
    (Problem18P34Frontend20261003UnitaryPlacement.source u v)
    (Problem18P34Frontend20261003UnitaryPlacement.work u v)
    (Problem18P34Frontend20261003UnitaryPlacement.output u v)
    S B M ζ hzstorage cl.modulus cl.workspace hM
    placement.1 placement.2.1 placement.2.2.1 placement.2.2.2.1
    placement.2.2.2.2.1 placement.2.2.2.2.2 he hqB
    (fun t=>⟨by have ht:=hbks t;exact (Nat.le_add_right _ _).trans_lt (ht.trans_lt cl.slots.slots_word),hbks t⟩)
    (by
      intro t;rw [ptr]
      have hsr:Problem18P34Frontend20261003UnitaryPlacement.source u v+
          Problem18P34Frontend20261003CoordinateSelect.count u v ≤ R:=
        (source_count_le_reserve u v).trans hRuv
      have hk:r ≤ kernel r n m:=low_before_kernel r n m
      have hs:r ≤ sourceGram r n m:=Problem18P34AssemblyMatrixAddressBounds20261003.base_le r n m 8
      have ht:r ≤ targetGram r n m:=Problem18P34AssemblyMatrixAddressBounds20261003.base_le r n m 4
      fin_cases t
      · left
        change 5+m*m ≤ Problem18P34Frontend20261003UnitaryPlacement.source u v+1
        exact hlowuv
      · right
        change Problem18P34Frontend20261003UnitaryPlacement.source u v+
          Problem18P34Frontend20261003CoordinateSelect.count u v ≤ kernel r n m
        exact hsr.trans (hRr.trans hk)
      · right
        change Problem18P34Frontend20261003UnitaryPlacement.source u v+
          Problem18P34Frontend20261003CoordinateSelect.count u v ≤ sourceGram r n m
        exact hsr.trans (hRr.trans hs)
      · right
        change Problem18P34Frontend20261003UnitaryPlacement.source u v+
          Problem18P34Frontend20261003CoordinateSelect.count u v ≤ targetGram r n m
        exact hsr.trans (hRr.trans ht))
    (by intro t i j;rw [ptr];exact (values _).trans (data t i j))
    (by have huu:0 < u*u:=Nat.mul_pos hu hu;change 0 < 2*(u*u+v*v);omega)
    hspace hconst (by simpa only [pow_two] using hth) (by simpa only [pow_two] using hbox)
    (by simpa only [pow_two] using hsmallS) (by simpa only [pow_two] using hsmallB)
    hsr htr hsrB htrB (houtl.trans (houtp.trans hout))
  exact ⟨τ,hp.seq (hl.seq hr),answer⟩
theorem uniform {J : Type} [Field J] [Fintype J] [DecidableEq J]
    [SolverSize K] [SolverBase K] [SolverSize J] [SolverBase J]
    (G : FieldPresentation J) (R a b : Nat) (o : Order) :
    program F R a b o=program G R a b o := by
  simp only [program,Problem18P34Frontend20261003UnitaryMatrixSolve.program,
    Problem18P34Frontend20261003UnitaryPlacement.ready_uniform F G]
end
end Mathproof.Problem18P34AssemblyMatrixUnitary20261003
end

-- Module 1501/1686: Mathproof.Meta.Problem18P34Subfield20261003MatrixBounds
section
set_option autoImplicit false
set_option maxHeartbeats 200000
namespace Mathproof.Problem18P34Subfield20261003MatrixBounds
open Problem18P34AssemblyMatrixLayout20261003 Problem18P34AssemblyMatrixReserve20261003
open Problem18ClaudeIMPLoad20261001 Problem18ClaudeIMPPivot20261001

theorem monotone (R c m M : Nat) (hm : m≤M) :
    Problem18P34AssemblyMatrixLayout20261003.capacity (base R c m) c m ≤
      Problem18P34AssemblyMatrixLayout20261003.capacity (base R c M) c M := by
  unfold Problem18P34AssemblyMatrixLayout20261003.capacity sourceWork sourceGram source sourceTranspose
    targetWork targetGram target transpose kernel base inStart rowStart
  gcongr

/-- The audited common reserve already covers the marker-free unitary width. -/
theorem unitary_capacity {cutoff : Nat} (i : Problem18P34Subfield20261003Profiles.Profile cutoff)
    (A B C c : Nat) (hc : c≤A+B+C) :
    Problem18P34AssemblyMatrixLayout20261003.capacity
      (base (Problem18P34Subfield20261003Profiles.base i) c (Problem18P34Subfield20261003Profiles.width i))
      c (Problem18P34Subfield20261003Profiles.width i)+c*Problem18P34Subfield20261003Profiles.width i+
      Problem18P34Subfield20261003Profiles.coordinateSlots i ≤
      Problem18P34Subfield20261003Storage.capacity
        (Problem18P34Subfield20261003Profiles.coefficient cutoff) A B C := by
  have hh:=monotone (Problem18P34Subfield20261003Profiles.base i) c
    (Problem18P34Subfield20261003Profiles.width i) (Problem18P34Subfield20261003Profiles.columns i)
    (by unfold Problem18P34Subfield20261003Profiles.columns;omega)
  exact (Nat.add_le_add_right (Nat.add_le_add_right hh _) _).trans
    (Problem18P34Subfield20261003Profiles.matrix_capacity i A B C c hc)
end Mathproof.Problem18P34Subfield20261003MatrixBounds
end

-- Module 1502/1686: Mathproof.Meta.Problem18P34Subfield20261003UnitNumeric
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
namespace Mathproof.Problem18P34Subfield20261003UnitNumeric
open Problem18P34Subfield20261003Profiles
open Problem18P34Frontend20261003UnitaryPacked Problem18P34Frontend20261003Layout
open Problem18P34Frontend20261003UnitaryPlacement
open Problem18TensorSorting20261001
noncomputable section

def profile {cutoff a b c : Nat} (o : Order)
    (ha:(shape o a b c).1 ≤ cutoff) (hb:(shape o a b c).2.1 ≤ cutoff) : Profile cutoff :=
  (true,⟨(shape o a b c).1,by omega⟩,⟨(shape o a b c).2.1,by omega⟩)

theorem low_separated (a b : Nat) : 5+(a*b)^2 ≤ source a b+1 := by
  unfold source space scratch
  change 5+(a*b)^2 ≤ params (templates a b)+(2+2*(4*((a*b)*(a*b))))+1+depth (templates a b)+1+1+1
  rw [pow_two]
  omega

private theorem inStart_mono_m1501 (m : Nat) : Problem18ClaudeIMPLoad20261001.inStart m m ≤
    Problem18ClaudeIMPLoad20261001.inStart (m+1) (m+1) := by
  unfold Problem18ClaudeIMPLoad20261001.inStart Problem18ClaudeIMPPivot20261001.rowStart
  nlinarith

theorem reserve_bounds {cutoff : Nat} (u v : Fin (cutoff+1)) :
    let i:Profile cutoff:=(true,u,v)
    max (Problem18ClaudeIMPLoad20261001.inStart (u.val*v.val) (u.val*v.val)) (5+(u.val*v.val)^2) ≤ base i ∧
      reserve u.val v.val ≤ base i := by
  dsimp only
  change
    max (Problem18ClaudeIMPLoad20261001.inStart (u.val*v.val) (u.val*v.val))
        (5+(u.val*v.val)^2) ≤
          layoutSpace (true,u,v)+coordinateSlots (true,u,v)+oldSlots (true,u,v)+
            subSlots (true,u,v)+smallSlots (true,u,v)+
            Problem18ClaudeIMPLoad20261001.inStart (u.val*v.val+1) (u.val*v.val+1)+
            5+(u.val*v.val+1)^2 ∧
      reserve u.val v.val ≤
          layoutSpace (true,u,v)+coordinateSlots (true,u,v)+oldSlots (true,u,v)+
            subSlots (true,u,v)+smallSlots (true,u,v)+
            Problem18ClaudeIMPLoad20261001.inStart (u.val*v.val+1) (u.val*v.val+1)+
            5+(u.val*v.val+1)^2
  have hin:=inStart_mono_m1501 (u.val*v.val)
  have hs:(u.val*v.val)^2 ≤ (u.val*v.val+1)^2:=Nat.pow_le_pow_left (by omega) 2
  constructor
  · apply max_le
    · omega
    · omega
  · have hcoord : reserve u.val v.val ≤
        layoutSpace (true,u,v)+coordinateSlots (true,u,v) := by
      unfold reserve output work source Problem18P34Frontend20261003CoordinateSelect.count
      unfold layoutSpace coordinateSlots mode width
      dsimp only [Problem18P34Subfield20261003Profiles.a,
        Problem18P34Subfield20261003Profiles.b]
      simp only [ite_true,pow_two]
      omega
    omega
end
end Mathproof.Problem18P34Subfield20261003UnitNumeric
end

-- Module 1503/1686: Mathproof.Meta.Problem18P34Subfield20261003ContextFields
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
namespace Mathproof.Problem18P34Subfield20261003ContextFields
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18P34Subfield20261003Machine Problem18AllFormatRoot20260930
open Problem18IMPFieldLayout20261001 Problem18ConcreteSolverNames20261002
noncomputable section

theorem mode {cutoff : Nat} (x : Problem18P34Machine20261002.Query cutoff) :
    (prepared x).vars "u"=x.unitary.toNat := by
  have h:=(Problem18P34Assembly20261003Prefix.headers x.fieldData.presentation (slots x)
    x.unitary x.q x.source x.target).2.2.2
  simpa [prepared,Problem18P34Subfield20261003Storage.finish,vars_setVar,
    Problem18P34Subfield20261003Storage.count,names] using h

theorem cardinal {cutoff : Nat} (x : Problem18P34Machine20261002.Query cutoff) :
    (prepared x).vars names.qr=x.q := by
  simp [prepared,Problem18P34Subfield20261003Storage.finish,vars_setVar]

theorem q_bound {cutoff : Nat} (x : Problem18P34Machine20261002.Query cutoff) : x.q < bound x := by
  classical
  letI : Problem18P34Subfield20261003Semantics.SolverSize x.fieldData.carrier:=⟨x.q⟩
  letI : Problem18P34Subfield20261003Descent.SolverBase x.fieldData.carrier:=⟨⊤⟩
  let i : Problem18P34Subfield20261003Profiles.Profile cutoff:=(false,⟨0,by omega⟩,⟨0,by omega⟩)
  exact (Problem18P34Subfield20261003QueryResources.query_storage x.fieldData.presentation i
    x.unitary x.q x.source x.target x.valid x.positiveA x.positiveB x.positiveC x.bounded rfl).2.1.cardBound
end
end Mathproof.Problem18P34Subfield20261003ContextFields
end

-- Module 1504/1686: Mathproof.Meta.Problem18P34Subfield20261003Unitary
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Mathproof.Problem18P34Subfield20261003Unitary
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly Problem18TensorSorting20261001
open Problem18IMPFieldLayout20261001 Problem18ClaudeIMPSlots20261001
open Problem18P34Subfield20261003Machine Problem18P34Subfield20261003Profiles
open Problem18P34Frontend20261003Dense Problem18P34Frontend20261003Layout
open Problem18P34Frontend20261003UnitaryPacked
open Problem18UnitaryRootField20260930 Problem18InvolutionNorm20260930
noncomputable section
attribute [local instance] Classical.propDecidable

def profile {cutoff a b c : Nat} (o : Order)
    (ha:(shape o a b c).1 ≤ cutoff) (hb:(shape o a b c).2.1 ≤ cutoff) : Profile cutoff :=
  (true,⟨(shape o a b c).1,by omega⟩,⟨(shape o a b c).2.1,by omega⟩)

theorem run {cutoff : Nat} (x : Problem18P34Machine20261002.Query cutoff) (o : Order)
    (ha:(shape o x.a x.b x.c).1 ≤ cutoff) (hb:(shape o x.a x.b x.c).2.1 ≤ cutoff)
    (hu:x.unitary=true) :
    let i:=profile o ha hb
    let F:=x.fieldData.presentation
    let u:=(shape o x.a x.b x.c).1
    let v:=(shape o x.a x.b x.c).2.1
    let n:=(shape o x.a x.b x.c).2.2
    let M:=Problem18P34Machine20261002Resources.memory F (slots x)
    letI : Problem18P34Subfield20261003Semantics.SolverSize x.fieldData.carrier:=⟨x.q⟩
    letI : Problem18P34Subfield20261003Descent.SolverBase x.fieldData.carrier:=⟨⊤⟩
    ∃τ,Run (bound x)
      (.seq (Problem18P34Subfield20261003Context.program o)
        (Problem18P34AssemblyMatrixUnitary20261003.program F (base i) u v o))
      (prepared x) τ (5+Problem18P34AssemblyMatrixUnitary20261003.cost F (base i) u v n (x.a*x.b*x.c) M x.q) ∧
      τ.out=Problem18RAMAnswerCodec20261001.answerWords (Problem18P34Machine20261002.answer x) := by
  classical
  dsimp only
  let F:=x.fieldData.presentation
  let i:=profile o ha hb
  let u:=(shape o x.a x.b x.c).1
  let v:=(shape o x.a x.b x.c).2.1
  let n:=(shape o x.a x.b x.c).2.2
  let R:=base i
  let M:=Problem18P34Machine20261002Resources.memory F (slots x)
  let d:UnitaryFieldData (K:=x.fieldData.carrier) x.q:=
    Classical.choice (exists_unitaryFieldData x.q (by simpa only [hu] using x.valid))
  letI : Problem18P34Subfield20261003Semantics.SolverSize x.fieldData.carrier:=⟨x.q⟩
  letI : Problem18P34Subfield20261003Descent.SolverBase x.fieldData.carrier:=
    ⟨fixedField d.automorphism⟩
  letI : StarRing x.fieldData.carrier:=d.starRing
  have hg:=Problem18P34Subfield20261003QueryResources.guards (A:=x.a) (B:=x.b) (C:=x.c) F i
  simp only [layoutSpace,layoutConstant,oldSlots,oldWords,subSlots,subWords,smallSlots,smallWords,
    threshold,box,Problem18P34Subfield20261003Profiles.n,Problem18P34Assembly20261003Profiles.variableCount,Problem18P34Subfield20261003Profiles.d,mode,a,b,profile,i,
    Bool.true_eq,↓reduceIte] at hg
  obtain ⟨hspace,hconst,_,_,_,_,hsmallS,hsmallB,hvars,hdegree,hth,hbox,_,_⟩:=hg
  have hstorage:= (Problem18P34Subfield20261003QueryResources.query_storage F i x.unitary x.q
    x.source x.target x.valid x.positiveA x.positiveB x.positiveC x.bounded rfl).2.1
  have hstor0:Problem18P34Frontend20261003SubfieldSolve.Storage F (2*(u*u+v*v)) (degree (templates u v))
      (slots x) (bound x) M (prepared x):=hstorage
  obtain ⟨σ,hs,hctx,hvalid,hvals,hsc,hin,hout⟩:=Problem18P34Subfield20261003Context.run x o
  have hSpos:0 < slots x:=Nat.mul_pos (positive cutoff) (pow_pos (by omega) 2)
  have hstor:Problem18P34Frontend20261003SubfieldSolve.Storage F (2*(u*u+v*v)) (degree (templates u v))
      (slots x) (bound x) M σ:=by
    apply Problem18P34Subfield20261003Storage.run_storage F hstor0 hs hctx.slots
    · exact (hvals 0 hSpos).trans hstor0.zero
    · exact hsc "P34.fixed.memory.count" (by decide)
    · exact hsc _ (by decide)
  change @Problem18P34Frontend20261003SubfieldSolve.Storage x.fieldData.carrier
    x.fieldData.fieldInst ⟨x.q⟩ F (2*(u*u+v*v)) (degree (templates u v))
      (slots x) (bound x) M σ at hstor
  have hlast:n ≤ x.a+x.b+x.c:=by cases o <;> simp [n,shape] <;> omega
  have hcap:=Problem18P34Subfield20261003MatrixBounds.unitary_capacity i x.a x.b x.c n hlast
  have hcapacity:Problem18P34AssemblyMatrixGatherStart20261003.compact R n (u*v) ≤ slots x:=by
    change Problem18P34AssemblyMatrixGatherStart20261003.compact R n (u*v)+n*(u*v)+coordinateSlots i ≤ slots x at hcap
    exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hcap)
  have hres:=Problem18P34Subfield20261003UnitNumeric.reserve_bounds i.2.1 i.2.2
  have hreserve:max (Problem18ClaudeIMPLoad20261001.inStart (u*v) (u*v)) (5+(u*v)^2) ≤ R:=hres.1
  have hR:Problem18P34Frontend20261003UnitaryPlacement.reserve u v ≤ R:=hres.2
  have hdata:=Problem18P34Subfield20261003Context.prepared_data x
  have hnative:2*(x.a*x.b*x.c*F.e) < bound x:=hdata.2.1.trans_lt hdata.2.2.1
  have hout0:(prepared x).out=[]:=by
    exact (Problem18P34Subfield20261003QueryResources.query_storage F i x.unitary x.q
      x.source x.target x.valid x.positiveA x.positiveB x.positiveC x.bounded rfl).2.2.2.2
  obtain ⟨τ,ht,hans⟩:=Problem18P34AssemblyMatrixUnitary20261003.run F d hctx hvalid
    x.positiveA x.positiveB x.positiveC hnative (by
      simpa only [u,v,M,F,Problem18P34Machine20261002Resources.memory,pow_two] using hstor) rfl
    hcapacity hreserve (Problem18P34Subfield20261003UnitNumeric.low_separated u v)
    hR hspace hconst.le (by simpa only [pow_two,bound,slots,F] using hth)
    (by simpa only [pow_two,bound,slots,F] using hbox)
    (by simpa only [pow_two,bound,slots,F] using hsmallS)
    (by simpa only [pow_two,bound,slots,F] using hsmallB)
    ((hsc _ (by decide)).trans (Problem18P34Subfield20261003ContextFields.cardinal x))
    (Problem18P34Subfield20261003ContextFields.q_bound x) (hout.trans hout0)
  have heq:equivalent true x.q x.source x.target ↔
      Problem18Assembly.RectUnitaryEquivalent (tensorEquiv o x.source) (tensorEquiv o x.target):=
    (tensorEquiv_equivalent o true x.q x.source x.target).trans
      (equivalent_unitary d.star_eq_power (tensorEquiv o x.source) (tensorEquiv o x.target))
  refine ⟨τ,?_,?_⟩
  · have hr:=hs.seq ht
    change Run (bound x) _ (prepared x) τ
      (5+Problem18P34AssemblyMatrixUnitary20261003.cost F R u v n
        (x.a*x.b*x.c) M x.q) at hr
    -- The unitary native program is independent of the chosen semantic base field.
    have hcode :
        @Problem18P34AssemblyMatrixUnitary20261003.program x.fieldData.carrier
            x.fieldData.fieldInst _ _ F ⟨x.q⟩ ⟨fixedField d.automorphism⟩ R u v o =
          @Problem18P34AssemblyMatrixUnitary20261003.program x.fieldData.carrier
            x.fieldData.fieldInst _ _ F ⟨x.q⟩ ⟨⊤⟩ R u v o :=
      @Problem18P34AssemblyMatrixUnitary20261003.uniform x.fieldData.carrier
        x.fieldData.fieldInst _ _ F x.fieldData.carrier x.fieldData.fieldInst _ _
        ⟨x.q⟩ ⟨fixedField d.automorphism⟩ ⟨x.q⟩ ⟨⊤⟩ F R u v o
    have hcost :
        @Problem18P34AssemblyMatrixUnitary20261003.cost x.fieldData.carrier
            x.fieldData.fieldInst _ F ⟨x.q⟩ ⟨fixedField d.automorphism⟩
              R u v n (x.a*x.b*x.c) M x.q =
          @Problem18P34AssemblyMatrixUnitary20261003.cost x.fieldData.carrier
            x.fieldData.fieldInst _ F ⟨x.q⟩ ⟨⊤⟩
              R u v n (x.a*x.b*x.c) M x.q := by
      rfl
    rw [hcode,hcost] at hr
    simpa only [R,i,F,M,u,v,n,Problem18P34Machine20261002Resources.memory] using hr
  · rw [hans]
    simp only [Problem18P34Machine20261002.answer,hu,propext heq]
end
end Mathproof.Problem18P34Subfield20261003Unitary
end

-- Module 1505/1686: Mathproof.Meta.Problem18P34Subfield20261003UnitTimeBound
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace Mathproof.Problem18P34Subfield20261003UnitTimeBound
open Problem18AllFormatRoot20260930 Problem18P34Assembly20261003QueryBounds
open Problem18P34Frontend20261003CoordinateSelect Problem18P34Frontend20261003UnitaryPacked
open Problem18P34Frontend20261003Layout Problem18P34Machine20261002Resources
open Problem18P34Subfield20261003Semantics Problem18P34Subfield20261003Descent
open Problem18IMPFieldCircuit20261001 Problem18IMPFieldPrimitives20261001
noncomputable section

def prepareCoefficient (a b dest : Nat) : Nat :=
  30003+count a b*3000020+2012001*Problem18P34Frontend20261003Reindex.coefficient (selector a b) dest

def coefficient (a b : Nat) : Nat :=
  Problem18P34Subfield20261003QueryResources.unitaryCostCoefficient a b+
  prepareCoefficient a b (params (templates a b))+23+
    (4*(6+38*((a*b)*(a*b)))+1)*2012001

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem unitary_cost [DecidableEq K]
    [Problem18P34Subfield20261003Semantics.SolverSize K]
    [Problem18P34Subfield20261003Descent.SolverBase K]
    (F : FieldPresentation K) (a b S : Nat)
    (hQ : Problem18P34Subfield20261003Semantics.SolverSize.card K ≤ Fintype.card K) :
    Problem18P34Frontend20261003Unitary.cost F a b (memory F S) ≤
      Problem18P34Subfield20261003QueryResources.unitaryCostCoefficient a b*(S+2012004)*(bits (K:=K))^5 := by
  have ht:1≤bits (K:=K):=(field_bounds F).1
  have hp:(bits (K:=K))^4≤(bits (K:=K))^5:=Nat.pow_le_pow_right ht (by omega)
  have hm:=macro_bound F
  have hsize:=Nat.size_le_size hQ
  have hscale:Problem18P34Subfield20261003NRecursiveWorkspaceCost.scale F (memory F S) ≤
      Problem18RecursiveWorkspaceCost20261002.scale F (memory F S):=by
    unfold Problem18P34Subfield20261003NRecursiveWorkspaceCost.scale Problem18RecursiveWorkspaceCost20261002.scale
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right hsize 1)) _
  have hs:=hscale.trans (Problem18P34Machine20261002Resources.scale_bound F S)
  let D:=(S+2012004)*(bits (K:=K))^5
  have hd:1≤D:=by have hh:1≤(bits (K:=K))^5:=one_le_pow₀ ht;dsimp [D];nlinarith
  have hb:(bits (K:=K))^5≤D:=by dsimp [D];nlinarith
  have hmacro:Problem18IMPConcreteEliminationBounds20261001.macroBudget F≤2012001*D:=
    hm.trans (Nat.mul_le_mul_left _ (hp.trans hb))
  have hload:=Nat.mul_le_mul_left
    (Problem18P34Frontend20261003Load.coefficient
      (Problem18P34Frontend20261003UnitaryPacked.templates a b)
      (Problem18P34Frontend20261003Layout.params (Problem18P34Frontend20261003UnitaryPacked.templates a b))
      (Problem18P34Frontend20261003Layout.scratch (Problem18P34Frontend20261003UnitaryPacked.templates a b))) hmacro
  have hsolve:=Nat.mul_le_mul_left
    (Problem18P34Subfield20261003All.coefficient (2*(a*a+b*b))
      (Problem18P34Frontend20261003Dense.degree (Problem18P34Frontend20261003UnitaryPacked.templates a b))) hs
  unfold Problem18P34Frontend20261003Unitary.cost Problem18P34Subfield20261003QueryResources.unitaryCostCoefficient
  dsimp only [D] at hload hd
  nlinarith

theorem prepare (a b q dest : Nat) (hq:q≤Fintype.card K) :
    Problem18P34Frontend20261003CoordinatePrepare.cost F a b q dest ≤
      prepareCoefficient a b dest*(bits (K:=K))^4 := by
  have ht:1≤bits (K:=K):=(field_bounds F).1
  have he:F.e+1≤bits (K:=K):=(field_bounds F).2.1
  have ht4:1≤(bits (K:=K))^4:=one_le_pow₀ ht
  have hp:(bits (K:=K))^2≤(bits (K:=K))^4:=Nat.pow_le_pow_right ht (by omega)
  have he4:F.e+1≤(bits (K:=K))^4:=he.trans (by simpa only [pow_one] using Nat.pow_le_pow_right ht (show 1≤4 by omega))
  have he2:(F.e+1)^2≤(bits (K:=K))^4:=(Nat.pow_le_pow_left he 2).trans hp
  have hgen:7+100*(F.e+1)+programCost Problem18P34Frontend20261003GeneratorSquare.locations F q
      Problem18P34Frontend20261003GeneratorSquare.instructions ≤ 30000*(bits (K:=K))^4:=by
    simp only [Problem18P34Frontend20261003GeneratorSquare.instructions,programCost,Instruction.cost,
      Problem18P34Frontend20261003GeneratorSquare.locations,Location.expr,Primitive.cost,
      Lax13Proofs.Imp.Expr.size]
    norm_num
    nlinarith
  have hcoords:=Problem18P34Subfield20261003QueryResources.coordinate_cost F q hq
  have hm:=macro_bound F
  have hloop:=Nat.mul_le_mul_left (count a b) (show Problem18IMPFixedCoordinates20261001.coordinateCost F q+20≤3000020*(bits (K:=K))^4 by omega)
  have hcopy:=Nat.mul_le_mul_right (Problem18P34Frontend20261003Reindex.coefficient (selector a b) dest) hm
  unfold Problem18P34Frontend20261003CoordinatePrepare.cost prepareCoefficient
  nlinarith

private theorem assemble (x y z A B C D : Nat) (hx:x≤C*D) (hy:y≤B*D)
    (hz:z≤A*D) (hd:1≤D) : (2+x+3)+(18+(y+z))≤(A+B+23+C)*D := by nlinarith

/-- Actual matrix-pack, coordinate, and solver trace lengths are bounded by one
format-only coefficient times a fixed-degree polynomial in allocation and bits. -/
theorem full [SolverSize K] [SolverBase K] (a b q S : Nat) (hq:q≤Fintype.card K)
    (hQ:SolverSize.card K ≤ Fintype.card K) :
    (2+(4*Problem18P34AssemblyMatrixPack20261003.stepCost F ((a*b)*(a*b))+1)+3)+
      (18+(Problem18P34Frontend20261003CoordinatePrepare.cost F a b q (params (templates a b))+
        Problem18P34Frontend20261003Unitary.cost F a b (memory F S))) ≤
      coefficient a b*(S+2012004)*(bits (K:=K))^5 := by
  have ht:1≤bits (K:=K):=(field_bounds F).1
  have hp:(bits (K:=K))^4≤(bits (K:=K))^5:=Nat.pow_le_pow_right ht (by omega)
  let D:=(S+2012004)*(bits (K:=K))^5
  have hd:1≤D:=by have hpow:1≤(bits (K:=K))^5:=one_le_pow₀ ht;dsimp [D];nlinarith
  have hpD:(bits (K:=K))^4≤D:=hp.trans (by
    dsimp only [D]
    exact Nat.le_mul_of_pos_left _ (by omega))
  have hprep:Problem18P34Frontend20261003CoordinatePrepare.cost F a b q (params (templates a b))≤
      prepareCoefficient a b (params (templates a b))*D:=
    (prepare F a b q _ hq).trans (Nat.mul_le_mul_left _ hpD)
  have hsolver:=unitary_cost F a b S hQ
  have hpack:=Problem18P34AssemblyMatrixCost20261003.packing F ((a*b)*(a*b)) 4
  have hmacro:Problem18IMPConcreteEliminationBounds20261001.macroBudget F≤2012001*D:=
    (macro_bound F).trans (Nat.mul_le_mul_left _ hpD)
  have hpackD:=hpack.trans (Nat.mul_le_mul_left (4*(6+38*((a*b)*(a*b)))+1) hmacro)
  have hpackFinal:4*Problem18P34AssemblyMatrixPack20261003.stepCost F ((a*b)*(a*b))+1 ≤
      ((4*(6+38*((a*b)*(a*b)))+1)*2012001)*D := by
    simpa only [Nat.mul_assoc] using hpackD
  have hsolverFinal:Problem18P34Frontend20261003Unitary.cost F a b (memory F S) ≤
      Problem18P34Subfield20261003QueryResources.unitaryCostCoefficient a b*D := by
    simpa only [D,Nat.mul_assoc] using hsolver
  have result:=assemble
    (4*Problem18P34AssemblyMatrixPack20261003.stepCost F ((a*b)*(a*b))+1)
    (Problem18P34Frontend20261003CoordinatePrepare.cost F a b q (params (templates a b)))
    (Problem18P34Frontend20261003Unitary.cost F a b (memory F S))
    (Problem18P34Subfield20261003QueryResources.unitaryCostCoefficient a b)
    (prepareCoefficient a b (params (templates a b)))
    ((4*(6+38*((a*b)*(a*b)))+1)*2012001) D hpackFinal hprep hsolverFinal hd
  simpa only [coefficient,D,Nat.mul_assoc] using result
end
end Mathproof.Problem18P34Subfield20261003UnitTimeBound
end

-- Module 1506/1686: Mathproof.Meta.Problem18P34Subfield20261003UnitaryCost
section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace Mathproof.Problem18P34Subfield20261003UnitaryCost
open Problem18AllFormatRoot20260930 Problem18P34Machine20261002Resources
open Problem18IMPConcreteEliminationBounds20261001
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem power (q : Nat) (hq:q ≤ Fintype.card K) :
    Problem18IMPMatrixPowerMap20261001.stepCost F.e q ≤ 100100*(bits (K:=K))^4 := by
  have ht:1 ≤ bits (K:=K):=(field_bounds F).1
  have he:F.e+1 ≤ bits (K:=K):=(field_bounds F).2.1
  have hqs:=Nat.size_le_size hq
  have hs:q.size+1 ≤ bits (K:=K):=by unfold bits;omega
  have he2:=Nat.pow_le_pow_left he 2
  have hm:=Nat.mul_le_mul he2 hs
  have hp:(bits (K:=K))^3 ≤ (bits (K:=K))^4:=Nat.pow_le_pow_right ht (by omega)
  have h1:1 ≤ (bits (K:=K))^4:=one_le_pow₀ ht
  unfold Problem18IMPMatrixPowerMap20261001.stepCost
  nlinarith only [hm,hp,h1]

def gramCoefficient (R m : Nat) (t : Bool) :=
  Problem18P34AssemblyMatrixUnitaryGramStart20261003.loadCost R m t+
    100104*m+21+2012001*Problem18P34AssemblyMatrixCost20261003.gramCoefficient m

theorem gram (R m n q : Nat) (t : Bool) (hq:q ≤ Fintype.card K) :
    Problem18P34AssemblyMatrixUnitaryGramStart20261003.loadCost R m t+
      (((Problem18IMPMatrixPowerMap20261001.stepCost F.e q+4)*(m*n)+6)+
        (15+Problem18IMPMatrixProductLoop20261001.cost F.e m n m)) ≤
      gramCoefficient R m t*(n+1)*(bits (K:=K))^4 := by
  have ht:1 ≤ bits (K:=K):=(field_bounds F).1
  have hp:1 ≤ (bits (K:=K))^4:=one_le_pow₀ ht
  have hpow:=power F q hq
  have hpn:=Nat.mul_le_mul_right (m*n) (show Problem18IMPMatrixPowerMap20261001.stepCost F.e q+4 ≤
      100104*(bits (K:=K))^4 by nlinarith only [hpow,hp])
  have hg:=Problem18P34AssemblyMatrixCost20261003.gram F n m
  have hm:=Nat.mul_le_mul_left (Problem18P34AssemblyMatrixCost20261003.gramCoefficient m*(n+1)) (macro_bound F)
  have hprod:Problem18IMPMatrixProductLoop20261001.cost F.e m n m ≤
      Problem18P34AssemblyMatrixGram20261003.cost F.e n m:=by unfold Problem18P34AssemblyMatrixGram20261003.cost;omega
  have hload:=Nat.mul_le_mul_left (Problem18P34AssemblyMatrixUnitaryGramStart20261003.loadCost R m t+21) hp
  unfold gramCoefficient
  nlinarith only [hpn,hg,hm,hprod,hload,hp,Nat.zero_le
    ((Problem18P34AssemblyMatrixUnitaryGramStart20261003.loadCost R m t+21)*n*(bits (K:=K))^4),
    Nat.zero_le (100104*m*(bits (K:=K))^4)]

theorem gather (m n : Nat) :
    150+210*(m*n*F.e+1) ≤ (360+210*m)*(n+1)*(bits (K:=K))^4 := by
  have ht:1 ≤ bits (K:=K):=(field_bounds F).1
  have he:F.e+1 ≤ bits (K:=K):=(field_bounds F).2.1
  have hp:bits (K:=K) ≤ (bits (K:=K))^4:=by simpa only [pow_one] using Nat.pow_le_pow_right ht (show 1 ≤ 4 by omega)
  have h1:1 ≤ (bits (K:=K))^4:=one_le_pow₀ ht
  have hh:=Nat.mul_le_mul_left (m*n) (show F.e ≤ (bits (K:=K))^4 by omega)
  nlinarith only [hh,h1,Nat.zero_le ((360*n+210*m)*(bits (K:=K))^4)]

def baseCoefficient (R m : Nat) :=360+210*m+2012001*(
  48+14+38*Problem18ComponentParameters20261001.boxSize 1 (m-1)+
  Problem18P34Frontend20261003Compress.coefficient (m-1)+
  Problem18P34AssemblyMatrixGramStartCost20261003.coefficient R m)

theorem base_target (R u v n : Nat) :
    Problem18P34AssemblyMatrixUnitTargetBase20261003.cost F R u v n (u*v*n) ≤
      baseCoefficient R (u*v)*(n+1)*(bits (K:=K))^4 := by
  have h1:=gather F (u*v) n
  have h2:=Problem18P34AssemblyMatrixPrepareCost20261003.compressed F (u*v-1) n
  have h3:=Problem18P34AssemblyMatrixGramStartCost20261003.target F R n (u*v)
  have hmacro:=Nat.mul_le_mul_left
    ((48+14+38*Problem18ComponentParameters20261001.boxSize 1 (u*v-1)+
      Problem18P34Frontend20261003Compress.coefficient (u*v-1)+
      Problem18P34AssemblyMatrixGramStartCost20261003.coefficient R (u*v))*(n+1)) (macro_bound F)
  unfold Problem18P34AssemblyMatrixUnitTargetBase20261003.cost baseCoefficient
  nlinarith only [h1,h2,h3,hmacro]

theorem base_source (R u v n : Nat) :
    Problem18P34AssemblyMatrixUnitSourceBase20261003.cost F R u v n (u*v*n) ≤
      baseCoefficient R (u*v)*(n+1)*(bits (K:=K))^4 := by
  have h1:=gather F (u*v) n
  have h2:=Problem18P34AssemblyMatrixPrepareCost20261003.compressed F (u*v-1) n
  have h3:=Problem18P34AssemblyMatrixGramStartCost20261003.source F R n (u*v)
  have hmacro:=Nat.mul_le_mul_left
    ((48+14+38*Problem18ComponentParameters20261001.boxSize 1 (u*v-1)+
      Problem18P34Frontend20261003Compress.coefficient (u*v-1)+
      Problem18P34AssemblyMatrixGramStartCost20261003.coefficient R (u*v))*(n+1)) (macro_bound F)
  unfold Problem18P34AssemblyMatrixUnitSourceBase20261003.cost baseCoefficient
  nlinarith only [h1,h2,h3,hmacro]

def regramCoefficient (R m : Nat) (t : Bool) :=2+360+210*m+gramCoefficient R m t

theorem regram (R m n q : Nat) (t : Bool) (hq:q ≤ Fintype.card K) :
    Problem18P34AssemblyMatrixUnitTargetPrepare20261003.regramCost F R m n (m*n) q t ≤
      regramCoefficient R m t*(n+1)*(bits (K:=K))^4 := by
  have h1:=gather F m n
  have h2:=gram F R m n q t hq
  have hp:1 ≤ (bits (K:=K))^4:=one_le_pow₀ (field_bounds F).1
  unfold Problem18P34AssemblyMatrixUnitTargetPrepare20261003.regramCost regramCoefficient
  nlinarith only [h1,h2,hp,Nat.zero_le (2*n*(bits (K:=K))^4)]

def pairCoefficient (R m : Nat) :=2*baseCoefficient R m+regramCoefficient R m true+regramCoefficient R m false

theorem pair (R u v n q : Nat) (hq:q ≤ Fintype.card K) :
    Problem18P34AssemblyMatrixUnitPairPrepare20261003.cost F R u v n (u*v*n) q ≤
      pairCoefficient R (u*v)*(n+1)*(bits (K:=K))^4 := by
  have h1:=base_source F R u v n
  have h2:=base_target F R u v n
  have h3:=regram F R (u*v) n q false hq
  have h4:=regram F R (u*v) n q true hq
  unfold Problem18P34AssemblyMatrixUnitPairPrepare20261003.cost
    Problem18P34AssemblyMatrixUnitSourcePrepare20261003.cost
    Problem18P34AssemblyMatrixUnitTargetPrepare20261003.cost pairCoefficient
  nlinarith only [h1,h2,h3,h4]

def coefficient (R u v : Nat) :=pairCoefficient R (u*v)+
  Problem18P34AssemblyMatrixPackStart20261003.cost R (u*v)+
  Problem18P34Subfield20261003UnitTimeBound.coefficient u v+5

theorem full [Problem18P34Subfield20261003Semantics.SolverSize K]
    [Problem18P34Subfield20261003Descent.SolverBase K]
    (R u v n S q : Nat) (hn:n+1 ≤ S+2012004) (hq:q ≤ Fintype.card K)
    (hQ:Problem18P34Subfield20261003Semantics.SolverSize.card K ≤ Fintype.card K) :
    5+Problem18P34AssemblyMatrixUnitary20261003.cost F R u v n (u*v*n) (memory F S) q ≤
      coefficient R u v*(S+2012004)*(bits (K:=K))^5 := by
  have ht:1 ≤ bits (K:=K):=(field_bounds F).1
  have hp:(bits (K:=K))^4 ≤ (bits (K:=K))^5:=Nat.pow_le_pow_right ht (by omega)
  have hd:1 ≤ (S+2012004)*(bits (K:=K))^5:=Nat.mul_pos (by omega) (pow_pos (by omega) 5)
  have hscale:=Nat.mul_le_mul hn hp
  have hpair:=(pair F R u v n q hq).trans (by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (pairCoefficient R (u*v)) hscale)
  have htail:=Problem18P34Subfield20261003UnitTimeBound.full F u v q S hq hQ
  have hload:=Nat.mul_le_mul_left (Problem18P34AssemblyMatrixPackStart20261003.cost R (u*v)) hd
  unfold Problem18P34AssemblyMatrixUnitary20261003.cost coefficient
  nlinarith only [hpair,htail,hload,hd]
end
end Mathproof.Problem18P34Subfield20261003UnitaryCost
end

-- Module 1507/1686: Mathproof.Meta.Problem18P34AssemblyUnitaryDispatch20261003
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18P34AssemblyUnitaryDispatch20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18TensorSorting20261001
open Problem18P34Subfield20261003Semantics (SolverSize)
open Problem18P34Subfield20261003Descent (SolverBase)
noncomputable section
def anchor_m1506 : FieldPresentation (ZMod 2) :=
  Classical.choice (Problem18FieldPresentation20260930.exists_fieldPresentation (ZMod 2))

def profile (cutoff a b : Nat) : Problem18P34Subfield20261003Profiles.Profile cutoff :=
  (true,⟨a%(cutoff+1),Nat.mod_lt _ (by omega)⟩,⟨b%(cutoff+1),Nat.mod_lt _ (by omega)⟩)

def reserve (cutoff a b : Nat) :=Problem18P34Subfield20261003Profiles.base (profile cutoff a b)

def leaf (cutoff : Nat) (o : Order) (a b : Nat) : Com :=
  .seq (Problem18P34Subfield20261003Context.program o)
    (Problem18P34AssemblyMatrixUnitary20261003.program anchor_m1506 (reserve cutoff a b) a b o)

def program (cutoff : Nat) : Com :=Problem18P34Assembly20261003Dispatch.program cutoff (leaf cutoff)

variable {K J : Type} [Field K] [Fintype K] [DecidableEq K] [Field J] [Fintype J] [DecidableEq J]
variable [SolverSize K] [SolverBase K] [SolverSize J] [SolverBase J]
theorem field_uniform (F : FieldPresentation K) (G : FieldPresentation J) (R a b : Nat) (o : Order) :
    Problem18P34AssemblyMatrixUnitary20261003.program F R a b o=
      Problem18P34AssemblyMatrixUnitary20261003.program G R a b o :=by
  exact Problem18P34AssemblyMatrixUnitary20261003.uniform F G R a b o

theorem leaf_uniform (F : FieldPresentation K) (cutoff a b : Nat) (o : Order) :
    leaf cutoff o a b=.seq (Problem18P34Subfield20261003Context.program o)
      (Problem18P34AssemblyMatrixUnitary20261003.program F (reserve cutoff a b) a b o) :=by
  unfold leaf
  rw [field_uniform anchor_m1506 F]

/-- Every branch of the finite dispatcher is literal code; the field-dependent
presentation changes only the interpreted data, never the program syntax. -/
theorem dispatch_run (F : FieldPresentation K) {B cutoff a b c t : Nat} {σ τ : Env}
    (ha : σ.vars "a"=a) (hb : σ.vars "b"=b) (hc : σ.vars "c"=c)
    (haB : a<B) (hbB : b<B) (hcB : c<B) (hmed : median a b c<cutoff) (hC : cutoff<B)
    (hr : Run B (.seq (Problem18P34Subfield20261003Context.program (sortOrder a b c))
      (Problem18P34AssemblyMatrixUnitary20261003.program F
        (reserve cutoff (shape (sortOrder a b c) a b c).1 (shape (sortOrder a b c) a b c).2.1)
        (shape (sortOrder a b c) a b c).1 (shape (sortOrder a b c) a b c).2.1 (sortOrder a b c))) σ τ t) :
    Run B (program cutoff) σ τ (t+8*cutoff+12) :=by
  apply Problem18P34Assembly20261003Dispatch.run (leaf cutoff) ha hb hc haB hbB hcB hmed hC
  rw [leaf_uniform F]
  exact hr
end
end Mathproof.Problem18P34AssemblyUnitaryDispatch20261003
end

-- Module 1508/1686: Mathproof.Meta.Problem18P34Subfield20261003UnitaryMachine
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Mathproof.Problem18P34Subfield20261003UnitaryMachine
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18TensorSorting20261001
open Problem18P34Subfield20261003Machine Problem18P34Subfield20261003Profiles
open Problem18P34Machine20261002Resources
noncomputable section

def coefficient (cutoff : Nat) : Nat :=8*cutoff+13+
  Finset.univ.sup (fun i:Profile cutoff=>
    Problem18P34Subfield20261003UnitaryCost.coefficient (base i) (a i) (b i))

def polynomial (cutoff : Nat) : Polynomial Nat :=
  Problem18P34Assembly20261003QueryBounds.timePolynomial (coefficient cutoff)
    (Problem18P34Subfield20261003QueryResources.slotPolynomial cutoff)

theorem run {cutoff : Nat} (x : Problem18P34Machine20261002.Query cutoff) (hu:x.unitary=true) :
    ∃τ,Run (bound x) (Problem18P34AssemblyUnitaryDispatch20261003.program cutoff) (prepared x) τ
      ((polynomial cutoff).eval (Lax51.BinaryWordEncoding.bitSize (Problem18P34Machine20261002.words x))) ∧
      τ.out=Problem18RAMAnswerCodec20261001.answerWords (Problem18P34Machine20261002.answer x) := by
  classical
  letI : Problem18P34Subfield20261003Semantics.SolverSize x.fieldData.carrier:=⟨x.q⟩
  letI : Problem18P34Subfield20261003Descent.SolverBase x.fieldData.carrier:=⟨⊤⟩
  have hcard:Fintype.card x.fieldData.carrier=x.q*x.q:=by
    have h:=x.valid
    simp only [hu,validSize,Bool.true_eq,↓reduceIte] at h
    exact h.2
  have hq:x.q ≤ Fintype.card x.fieldData.carrier:=by
    rw [hcard]
    nlinarith only [Nat.zero_le x.q]
  let o:=sortOrder x.a x.b x.c
  let u:=(shape o x.a x.b x.c).1
  let v:=(shape o x.a x.b x.c).2.1
  let n:=(shape o x.a x.b x.c).2.2
  have hv:v < cutoff:=by simpa only [v,o,sorted_middle_median] using x.bounded
  have huv:u ≤ v:=(sorted_shape x.a x.b x.c).1
  have hu':u < cutoff:=lt_of_le_of_lt huv hv
  let i:=Problem18P34Subfield20261003Unitary.profile o hu'.le hv.le
  have hip:Problem18P34AssemblyUnitaryDispatch20261003.profile cutoff u v=i:=by
    dsimp only [Problem18P34AssemblyUnitaryDispatch20261003.profile,i,Problem18P34Subfield20261003Unitary.profile]
    refine Prod.ext rfl ?_
    apply Prod.ext <;> apply Fin.ext
    · exact Nat.mod_eq_of_lt (by omega)
    · exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨τ,hr,ho⟩:=Problem18P34Subfield20261003Unitary.run x o hu'.le hv.le hu
  have hw:=Problem18P34Subfield20261003Context.prepared_fields x
  have haB:x.a < bound x:=by simpa only [shape] using Problem18P34Subfield20261003Context.row_bound x Order.bca
  have hbB:x.b < bound x:=by simpa only [shape] using Problem18P34Subfield20261003Context.row_bound x Order.acb
  have hcB:x.c < bound x:=by simpa only [shape] using Problem18P34Subfield20261003Context.row_bound x Order.abc
  have hSB:(slots x) < bound x:=(Problem18P34Subfield20261003Context.prepared_slots x).slots_word
  have hCB:cutoff < bound x:=((Problem18P34Subfield20261003OrdinaryMachine.cutoff_bound cutoff).trans (constant_le_capacity cutoff x.a x.b x.c)).trans_lt hSB
  have hreserve:Problem18P34AssemblyUnitaryDispatch20261003.reserve cutoff u v=base i:=congrArg base hip
  have hcode:
      (Com.seq (Problem18P34Subfield20261003Context.program o)
        (Problem18P34AssemblyMatrixUnitary20261003.program x.fieldData.presentation
          (Problem18P34AssemblyUnitaryDispatch20261003.reserve cutoff u v) u v o))=
      (Com.seq (Problem18P34Subfield20261003Context.program o)
        (Problem18P34AssemblyMatrixUnitary20261003.program x.fieldData.presentation (base i) u v o)):=by rw [hreserve]
  have hr':=Problem18P34AssemblyUnitaryDispatch20261003.dispatch_run x.fieldData.presentation
    (t:=5+Problem18P34AssemblyMatrixUnitary20261003.cost x.fieldData.presentation (base i) u v n
      (x.a*x.b*x.c) (memory x.fieldData.presentation (slots x)) x.q)
    hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2 haB hbB hcB x.bounded hCB
    (by change Run (bound x) _ (prepared x) τ _;rw [hcode];exact hr)
  have hthird : ∀z:Order,(shape z x.a x.b x.c).2.2 ≤ x.a+x.b+x.c:=by
    intro z;cases z <;> simp only [shape] <;> omega
  have hn:n ≤ x.a+x.b+x.c:=hthird o
  have hsum:x.a+x.b+x.c+1 ≤ slots x:=by
    have hh:=Problem18P34Subfield20261003Profiles.positive cutoff
    unfold slots Problem18P34Subfield20261003Storage.capacity
    have ht:1 ≤ x.a+x.b+x.c+1:=by omega
    have hp:=Nat.le_mul_of_pos_left ((x.a+x.b+x.c+1)^2) hh
    nlinarith only [ht,hp]
  have htime:=Problem18P34Subfield20261003UnitaryCost.full x.fieldData.presentation
    (base i) u v n (slots x) x.q (by omega) hq hq
  have hvol:u*v*n=x.a*x.b*x.c:=shape_product o x.a x.b x.c
  rw [hvol] at htime
  have hco:Problem18P34Subfield20261003UnitaryCost.coefficient (base i) u v+8*cutoff+12 ≤ coefficient cutoff:=by
    have hh:=Finset.le_sup (f:=fun j:Profile cutoff=>
      Problem18P34Subfield20261003UnitaryCost.coefficient (base j) (a j) (b j)) (Finset.mem_univ i)
    change Problem18P34Subfield20261003UnitaryCost.coefficient (base i) u v ≤ _ at hh
    unfold coefficient;omega
  have ht:1 ≤ (bits (K:=x.fieldData.carrier)):=(field_bounds x.fieldData.presentation).1
  have hd:1 ≤ (slots x+2012004)*(bits (K:=x.fieldData.carrier))^5:=by
    exact Nat.mul_pos (by omega) (pow_pos (by omega) 5)
  have hadd:=Nat.mul_le_mul_left (8*cutoff+12) hd
  have hmul:=Nat.mul_le_mul_right ((slots x+2012004)*(bits (K:=x.fieldData.carrier))^5) hco
  have htotal:5+Problem18P34AssemblyMatrixUnitary20261003.cost x.fieldData.presentation
      (base i) u v n (x.a*x.b*x.c) (memory x.fieldData.presentation (slots x)) x.q+8*cutoff+12 ≤
      coefficient cutoff*(slots x+2012004)*(bits (K:=x.fieldData.carrier))^5:=by nlinarith only [htime,hadd,hmul]
  have hquery:=Problem18P34Subfield20261003QueryResources.query_bounds x.fieldData.presentation cutoff
    x.unitary x.q x.source x.target x.valid x.positiveA x.positiveB x.positiveC
  have hbits:=(Problem18P34Assembly20261003QueryBounds.bounds x.fieldData.presentation x.unitary x.q
    x.source x.target x.valid x.positiveA x.positiveB x.positiveC).2.2.2.2.2.2.1
  have hpoly:=Problem18P34Assembly20261003QueryBounds.time_polynomial_bound (coefficient cutoff)
    (slots x) _ (bits (K:=x.fieldData.carrier)) (Problem18P34Subfield20261003QueryResources.slotPolynomial cutoff)
    hquery.1 hbits
  exact ⟨τ,hr'.mono (htotal.trans hpoly),ho⟩
end
end Mathproof.Problem18P34Subfield20261003UnitaryMachine
end

-- Module 1510/1686: Mathproof.Meta.Problem18P34ConcreteClosure20261003
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18P34ConcreteClosure20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18P34Subfield20261003Machine
noncomputable section

-- Concrete ordinary/unitary integration target for the exact frozen P34 proposition.
def branch (cutoff : Nat) (unitary : Bool) : Com :=
  if unitary then Problem18P34AssemblyUnitaryDispatch20261003.program cutoff
  else Problem18P34AssemblyOrdinaryDispatch20261003.program cutoff

def tail (cutoff : Nat) : Com :=Problem18P34Assembly20261003Mode.program (branch cutoff)

def time (cutoff : Nat) : Polynomial Nat :=
  Problem18P34Subfield20261003OrdinaryMachine.polynomial cutoff+
  Problem18P34Subfield20261003UnitaryMachine.polynomial cutoff+4

theorem tail_run {cutoff : Nat} (x : Problem18P34Machine20261002.Query cutoff) :
    ∃τ,Run (bound x) (tail cutoff) (prepared x) τ
      ((time cutoff).eval (Lax51.BinaryWordEncoding.bitSize (Problem18P34Machine20261002.words x))) ∧
      τ.out=Problem18RAMAnswerCodec20261001.answerWords (Problem18P34Machine20261002.answer x) := by
  have hB:1 < bound x:=(Nat.succ_le_of_lt x.positiveA).trans_lt (by
    simpa only [Problem18TensorSorting20261001.shape] using
      Problem18P34Subfield20261003Context.row_bound x Problem18TensorSorting20261001.Order.bca)
  have hu:=Problem18P34Subfield20261003ContextFields.mode x
  cases hmode:x.unitary
  · obtain ⟨τ,hr,ho⟩:=Problem18P34Subfield20261003OrdinaryMachine.run x hmode
    have hb:Run (bound x) (branch cutoff false) (prepared x) τ _:=hr
    have ht:=Problem18P34Assembly20261003Mode.run false (branch cutoff) (by simpa only [hmode] using hu) hB hb
    refine ⟨τ,ht.mono ?_,ho⟩
    simp [time] <;> omega
  · obtain ⟨τ,hr,ho⟩:=Problem18P34Subfield20261003UnitaryMachine.run x hmode
    have hb:Run (bound x) (branch cutoff true) (prepared x) τ _:=hr
    have ht:=Problem18P34Assembly20261003Mode.run true (branch cutoff) (by simpa only [hmode] using hu) hB hb
    refine ⟨τ,ht.mono ?_,ho⟩
    simp [time] <;> omega

/-- The exact frozen P34 proposition, instantiated by concrete branch executions.
No solver, execution oracle, or branch correctness premise is accepted here. -/
theorem p34 : Problem18P34Frozen20261002.P34 := by
  apply Problem18P34Machine20261002Layout.finish_auto
  intro cutoff
  exact ⟨.seq (inputProgram cutoff) (tail cutoff),wordPolynomial cutoff,
    prefixTime cutoff+time cutoff,executes cutoff (tail cutoff) (time cutoff) tail_run⟩
end
end Mathproof.Problem18P34ConcreteClosure20261003
end

-- Module 1511/1686: Mathproof.Meta.Problem18P37Assembly20261004
section
/-! P37 assembly: the host dispatcher with the unchanged P36 recognizer program,
the certified P34 bounded solver and the two pair-program slots is a query
program for every cutoff `B ≥ 8`; hence P37 holds once the two dimension-uniform
pair programs are supplied. -/
set_option autoImplicit false
namespace Mathproof.Problem18P37Assembly20261004
open Lax13Proofs.Imp Lax13Proofs.Reasoning Lax51.BinaryWordEncoding
open Mathproof.Problem18AllFormatRoot20260930
open Problem18OrthogonalAssembly (RectTensor)
open Mathproof.Problem18P37Isolation20261004 Mathproof.Problem18P37HostProgram20261004
open Mathproof.Problem18P37HostRun20261004 Mathproof.Problem18P37DispatchBridge20261004
open Mathproof.Problem18P37BranchSlots20261004

theorem bitSize_append (x y : List Nat) : bitSize (x ++ y) = bitSize x + bitSize y := by
  simp [bitSize, encode, List.flatMap_append]

theorem bits_length_le_of_lt {k m : Nat} (h : k < 2 ^ m) : (Nat.bits k).length ≤ m := by
  rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr h

theorem poly_mono (P : Polynomial Nat) {m n : Nat} (h : m ≤ n) : P.eval m ≤ P.eval n := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

/-- The routed source record is at most seven bits longer than the query. -/
theorem routed_bitSize_le (u q p e a b c o br : Nat) (s t : List Nat)
    (ho : o < 8) (hbr : br < 4) :
    bitSize ([0,u,q,p,e,a,b,c] ++ [o, br] ++ s) ≤
      bitSize (1 :: u :: q :: p :: e :: a :: b :: c :: (s ++ t)) + 7 := by
  have h1 := bits_length_le_of_lt (k := o) (m := 3) (by simpa using ho)
  have h2 := bits_length_le_of_lt (k := br) (m := 2) (by simpa using hbr)
  simp only [List.cons_append, List.nil_append, Lax51Proofs.Encoding.bitSize_cons, bitSize_append]
  simp
  omega

/-- The certified P34 bounded-median program. -/
noncomputable def p34Program (B : Nat) : Com :=
  .seq (Mathproof.Problem18P34Subfield20261003Machine.inputProgram B)
    (Mathproof.Problem18P34ConcreteClosure20261003.tail B)

noncomputable def p34Word (B : Nat) : Polynomial Nat :=
  Mathproof.Problem18P34Subfield20261003Machine.wordPolynomial B

noncomputable def p34Time (B : Nat) : Polynomial Nat :=
  Mathproof.Problem18P34Subfield20261003Machine.prefixTime B +
    Mathproof.Problem18P34ConcreteClosure20261003.time B

theorem p34_executes (B : Nat) :
    Mathproof.Problem18P34Machine20261002.Executes B (p34Program B) (p34Word B) (p34Time B) :=
  Mathproof.Problem18P34Subfield20261003Machine.executes B
    (Mathproof.Problem18P34ConcreteClosure20261003.tail B)
    (Mathproof.Problem18P34ConcreteClosure20261003.time B)
    Mathproof.Problem18P34ConcreteClosure20261003.tail_run

/-- The serialized query, split into header and payload. -/
theorem words_eq (x : Query) :
    words x = 1 :: x.unitary.toNat :: x.q :: x.fieldData.presentation.p ::
      x.fieldData.presentation.e :: x.a :: x.b :: x.c ::
      ((List.finRange x.fieldData.presentation.e).map
          (fun i => (x.fieldData.presentation.modulus i).val) ++
        tensorCoordinates x.fieldData.presentation x.source ++
        tensorCoordinates x.fieldData.presentation x.target) := by
  simp [words, Mathproof.Problem18RAMUniformRootRuntime20261001.queryWords,
    Mathproof.Problem18AllFormatRoot20260930.header,
    List.append_assoc]

theorem two_pow_big (n k : Nat) (hk : 41 ≤ k) : n + 40 < 2 ^ (n + k) :=
  (Nat.lt_two_pow_self (n := n + 40)).trans_le (Nat.pow_le_pow_right (by omega) (by omega))

/-- The P37 query program for one cutoff, given the two pair programs. -/
theorem nonempty_queryProgram (br : BranchPrograms) (B : Nat) (hB : 8 ≤ B) :
    Nonempty (QueryProgram B) := by
  obtain ⟨wp, tp, h36⟩ := Mathproof.Problem18P36SourceAssembly20261004.sourceAssemblyClosed B
  let pb := br.boundary B hB
  let pl := br.large B hB
  let prog := host B (p34Program B) pb.program pl.program
  let Ph : Polynomial Nat := wp.comp (Polynomial.X + Polynomial.C 7) + p34Word B +
    pb.wordPolynomial + pl.wordPolynomial + Polynomial.C (B + 47)
  let Tb : Polynomial Nat := p34Time B + pb.timePolynomial + pl.timePolynomial
  let Th : Polynomial Nat := Polynomial.C 40 * Polynomial.X + Polynomial.C 1100 +
    Polynomial.C 7 * tp.comp (Polynomial.X + Polynomial.C 7) + Polynomial.C 7 * Tb
  refine ⟨⟨Mathproof.Problem18P34Machine20261002Layout.layout prog, prog, Ph, Th,
    Mathproof.Problem18P34Machine20261002Layout.layout_ok prog, ?_⟩⟩
  intro x
  classical
  obtain ⟨n, hn⟩ : ∃ n, n = bitSize (words x) := ⟨_, rfl⟩
  rw [← hn]
  obtain ⟨W, hWdef⟩ : ∃ W, W = 2 ^ (Ph.eval n + n + 1) := ⟨_, rfl⟩
  rw [← hWdef]
  obtain ⟨F, hF⟩ : ∃ y, y = x.fieldData.presentation := ⟨_, rfl⟩
  obtain ⟨modL, hmodL⟩ : ∃ y, y = (List.finRange F.e).map (fun i => (F.modulus i).val) := ⟨_, rfl⟩
  obtain ⟨cA, hcAdef⟩ : ∃ y, y = tensorCoordinates F x.source := ⟨_, rfl⟩
  obtain ⟨cT, hcTdef⟩ : ∃ y, y = tensorCoordinates F x.target := ⟨_, rfl⟩
  obtain ⟨rest, hrest⟩ : ∃ y, y = modL ++ cA ++ cT := ⟨_, rfl⟩
  obtain ⟨N, hNdef⟩ : ∃ y, y = F.e + x.a*x.b*x.c*F.e := ⟨_, rfl⟩
  subst hF
  have hwx : words x = 1 :: x.unitary.toNat :: x.q :: x.fieldData.presentation.p ::
      x.fieldData.presentation.e :: x.a :: x.b :: x.c :: rest := by
    rw [words_eq x, hrest, hmodL, hcAdef, hcTdef]
  have hmodLl : modL.length = x.fieldData.presentation.e := by rw [hmodL]; simp
  have hcAl : cA.length = x.a*x.b*x.c*x.fieldData.presentation.e := by
    rw [hcAdef]
    exact Mathproof.Problem18TensorGatherRefinement20261002.tensorCoordinates_length _ x.source
  have hcTl : cT.length = x.a*x.b*x.c*x.fieldData.presentation.e := by
    rw [hcTdef]
    exact Mathproof.Problem18TensorGatherRefinement20261002.tensorCoordinates_length _ x.target
  have hrestl : rest.length = N + x.a*x.b*x.c*x.fieldData.presentation.e := by
    rw [hrest, hNdef]; simp [hmodLl, hcAl, hcTl]; omega
  have htake : rest.take N = modL ++ cA := by
    rw [hrest, List.take_append_of_le_length (by simp [hmodLl, hcAl, hNdef])]
    exact List.take_of_length_le (by simp [hmodLl, hcAl, hNdef])
  have he : 0 < x.fieldData.presentation.e := x.fieldData.presentation.degree_pos
  have hwl : (words x).length = rest.length + 8 := by rw [hwx]; simp
  have hnl : (words x).length ≤ n := hn ▸ Lax51Proofs.Encoding.length_le_bitSize _
  -- word bound facts
  have hPh : wp.eval (n + 7) + 7 + (p34Word B).eval n + pb.wordPolynomial.eval n +
      pl.wordPolynomial.eval n + (B + 40) ≤ Ph.eval n := by
    simp [Ph, Polynomial.eval_add, Polynomial.eval_comp]; omega
  have hWbig : n + 40 < W := by
    rw [hWdef, show Ph.eval n + n + 1 = n + (Ph.eval n + 1) by omega]
    exact two_pow_big n _ (by omega)
  have hBW : B < W := by
    have : B < 2 ^ B := Nat.lt_two_pow_self
    rw [hWdef]; exact this.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  have hval : ∀ v ∈ words x, v < W := fun v hv =>
    (Lax51Proofs.Encoding.mem_lt_two_pow_bitSize_add_one hv).trans_le
      (by rw [← hn, hWdef]; exact Nat.pow_le_pow_right (by omega) (by omega))
  have hrl : rest.length + 8 ≤ n := by omega
  -- the unchanged P36 recognizer run
  letI : BEq x.fieldData.carrier := instBEqOfDecidableEq
  obtain ⟨res, hcan, hres⟩ := h36 x.fieldData.carrier x.fieldData.presentation x.unitary x.q
    x.a x.b x.c x.valid x.positiveA x.positiveB x.positiveC x.source
  have hacc : res = accepted B x := by rw [hres]; rfl
  obtain ⟨tauS, costS, hcostS, hrunS, houtS⟩ := hcan
  have hroute := Mathproof.Problem18IMPSourceDispatch20261001.routeWords_source B x.a x.b x.c
  have hord := Mathproof.Problem18IMPSourceDispatch20261001.orderCode_lt
    (Problem18TensorSorting20261001.sortOrder x.a x.b x.c)
  have hbr := Mathproof.Problem18EncodedSourceCheck20261001.branch_range B x.a x.b x.c
  have hL36 : [0, x.unitary.toNat, x.q, x.fieldData.presentation.p, x.fieldData.presentation.e,
        x.a, x.b, x.c] ++
      Mathproof.Problem18IMPSourceDispatch20261001.routeWords B 0 x.a x.b x.c ++
      (List.finRange x.fieldData.presentation.e).map
        (fun i => (x.fieldData.presentation.modulus i).val) ++
      tensorCoordinates x.fieldData.presentation x.source =
      [0, x.unitary.toNat, x.q, x.fieldData.presentation.p, x.fieldData.presentation.e,
        x.a, x.b, x.c] ++
      Mathproof.Problem18IMPSourceDispatch20261001.routeWords B 0 x.a x.b x.c ++ rest.take N := by
    rw [htake, hmodL, hcAdef, List.append_assoc]
  rw [hL36] at hrunS hcostS
  have hns : bitSize ([0, x.unitary.toNat, x.q, x.fieldData.presentation.p,
        x.fieldData.presentation.e, x.a, x.b, x.c] ++
      Mathproof.Problem18IMPSourceDispatch20261001.routeWords B 0 x.a x.b x.c ++ rest.take N)
      ≤ n + 7 := by
    rw [hn, hwx, htake, hroute, hrest]
    exact routed_bitSize_le _ _ _ _ _ _ _ _ _ (modL ++ cA) cT (by omega) (by omega)
  have hlen36 : ([0, x.unitary.toNat, x.q, x.fieldData.presentation.p,
        x.fieldData.presentation.e, x.a, x.b, x.c] ++
      Mathproof.Problem18IMPSourceDispatch20261001.routeWords B 0 x.a x.b x.c ++
        rest.take N).length = 10 + N := by
    rw [htake, hroute]; simp [hmodLl, hcAl, hNdef]; omega
  rw [hlen36] at hrunS
  have hS := Mathproof.Problem18P34Assembly20261003BoundMono.run (B' := W) (by
      rw [hWdef]
      apply Nat.pow_le_pow_right (by omega)
      have := poly_mono wp hns
      omega) hrunS
  rw [hNdef] at hS
  -- the selected branch run
  obtain ⟨extX, τX, hX⟩ : ∃ (extX : String → Nat) (τX : Env), res = true →
      Run W (selectBranch (Mathproof.Problem18EncodedSourceCheck20261001.branch B x.a x.b x.c)
          (p34Program B) pb.program pl.program)
        (initEnv extX ((rest.length + 8) :: 1 :: x.unitary.toNat :: x.q ::
          x.fieldData.presentation.p :: x.fieldData.presentation.e :: x.a :: x.b :: x.c :: rest))
        τX (Tb.eval n) ∧
      τX.out = Mathproof.Problem18RAMAnswerCodec20261001.answerWords (pairAnswer x) := by
    by_cases hr : res = true
    · have hacc' : accepted B x = true := hacc ▸ hr
      have hTb : (p34Time B).eval n + pb.timePolynomial.eval n + pl.timePolynomial.eval n =
          Tb.eval n := by simp [Tb, Polynomial.eval_add]
      have hin : (words x).length :: words x = (rest.length + 8) :: 1 :: x.unitary.toNat ::
          x.q :: x.fieldData.presentation.p :: x.fieldData.presentation.e :: x.a :: x.b :: x.c ::
          rest := by rw [hwl, hwx]
      rcases (show Mathproof.Problem18EncodedSourceCheck20261001.branch B x.a x.b x.c = 1 ∨
          Mathproof.Problem18EncodedSourceCheck20261001.branch B x.a x.b x.c = 2 ∨
          Mathproof.Problem18EncodedSourceCheck20261001.branch B x.a x.b x.c = 3 by omega)
        with hk | hk | hk
      · let x34 : Mathproof.Problem18P34Machine20261002.Query B :=
          ⟨x.fieldData, x.unitary, x.q, x.a, x.b, x.c, x.valid, x.positiveA, x.positiveB,
            x.positiveC,
            (Mathproof.Problem18EncodedSourceCheck20261001.branch_small B x.a x.b x.c).mp hk,
            x.source, x.target⟩
        obtain ⟨e34, σ34, hr34, ho34⟩ := p34_executes B x34
        refine ⟨e34, σ34, fun _ => ⟨?_, ho34⟩⟩
        rw [hk]
        have hw34 : Mathproof.Problem18P34Machine20261002.words x34 = words x := rfl
        rw [hw34, ← hn, hin] at hr34
        refine (Mathproof.Problem18P34Assembly20261003BoundMono.run ?_ hr34).mono ?_
        · rw [hWdef]; apply Nat.pow_le_pow_right (by omega); omega
        · omega
      · obtain ⟨eb, σb, hrb, hob⟩ := pb.run x hk hacc'
        refine ⟨eb, σb, fun _ => ⟨?_, hob⟩⟩
        rw [hk]
        rw [← hn, hin] at hrb
        refine (Mathproof.Problem18P34Assembly20261003BoundMono.run ?_ hrb).mono ?_
        · rw [hWdef]; apply Nat.pow_le_pow_right (by omega); omega
        · omega
      · obtain ⟨el, σl, hrl', hol⟩ := pl.run x hk hacc'
        refine ⟨el, σl, fun _ => ⟨?_, hol⟩⟩
        rw [hk]
        rw [← hn, hin] at hrl'
        refine (Mathproof.Problem18P34Assembly20261003BoundMono.run ?_ hrl').mono ?_
        · rw [hWdef]; apply Nat.pow_le_pow_right (by omega); omega
        · omega
    · exact ⟨fun _ => 0, initEnv (fun _ => 0) [], fun h => absurd h hr⟩
  obtain ⟨ext, τ, hrun, hout⟩ := host_run (W := W) (B := B) (p34Program B) pb.program
    pl.program (u := x.unitary.toNat) (q := x.q) (p := x.fieldData.presentation.p)
    (e := x.fieldData.presentation.e) (a := x.a) (b := x.b) (c := x.c) (rest := rest)
    (by rw [← hNdef]; omega) he x.positiveC (by rw [← hwx]; exact hval) (by omega) hBW
    hS houtS hX
  refine ⟨ext, τ, ?_, ?_⟩
  · rw [hwl, hwx]
    refine hrun.mono ?_
    have h1 : costS ≤ tp.eval (n + 7) := hcostS.trans (poly_mono tp hns)
    have h2 : Th.eval n = 40 * n + 1100 + 7 * tp.eval (n + 7) + 7 * Tb.eval n := by
      simp [Th, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp]
    rw [h2]; omega
  · rw [hout, sourceAnswer_eq, ← hacc]
    cases res <;> simp [Mathproof.Problem18RAMAnswerCodec20261001.answerWords]

/-- P37 from the two dimension-uniform pair programs (the only remaining inputs). -/
theorem p37_of_branchPrograms (br : BranchPrograms) :
    Mathproof.Problem18P37Frozen20261004.P37 :=
  p37_of_nonempty (fun B hB => nonempty_queryProgram br B hB)

end Mathproof.Problem18P37Assembly20261004
end

-- Module 1512/1686: Mathproof.Meta.Problem18P38Frozen20261004
section
/-!
# P38 frozen statement

Uniform source conclusions for every encoded recognizer: one threshold `B₀ ≥ 8`
and constants `c₀, C > 0` such that every recognizer refining the encoded source
check at any cutoff `B ≥ B₀` satisfies the four nonoperational root conjuncts
(`SourceConclusions`: equivalence invariance, `c₀/q` density, the large-median
failure bound, and small-median acceptance below `B`).
-/

set_option autoImplicit false

namespace Mathproof.Problem18P38Frozen20261004

open Mathproof.Problem18RAMRootAssembly20261001

def P38 : Prop :=
  ∃ (B₀ : Nat) (c₀ C : ℝ), 8 ≤ B₀ ∧ 0 < c₀ ∧ 0 < C ∧
    ∀ B : Nat, B₀ ≤ B → ∀ recognize : List Bool → Bool,
      Mathproof.Problem18EncodedDensityClosure20261001.EncodedRefines B recognize →
      SourceConclusions recognize c₀ C B

end Mathproof.Problem18P38Frozen20261004
end

-- Module 1513/1686: Mathproof.Meta.Problem18P36ClockAllocator20261004
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# P36 non-circular clock-token allocation

The RAM word-width polynomial and the final TM time polynomial remain separate.
The fixed clock receives the simple-majorant value of the already constructed
`ramToTMTimePolynomial`; its size therefore does not feed back into the word
width used to define that polynomial.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mathproof.Problem18P36ClockAllocator20261004

open Turing TM2 Polynomial Lax51Proofs.Microcode
open Lax51 Lax51.BinaryWordEncoding Lax51.RamPolytime
open Lax51Proofs.RamToTM

noncomputable section

/-- The independently computed clock bound.  `wordBound` still controls RAM
word width; `timeBound` controls the number of RAM steps. -/
noncomputable def clockPolynomial (p : Program)
    (wordBound timeBound : Polynomial Nat) : Polynomial Nat :=
  ramToTMTimePolynomial p wordBound timeBound

/-- Number of clock tokens allocated for an encoded input. -/
def clockTokenCount (p : Program) (wordBound timeBound : Polynomial Nat)
    (x : List Nat) : Nat :=
  (polynomialSimpleMajorant (clockPolynomial p wordBound timeBound)).eval
    (bitSize x)

/-- The semantic running-time polynomial is bounded by the allocated token
count.  This is the key non-circular inequality used by the fixed clock. -/
theorem timeBound_le_clockTokenCount (p : Program)
    (wordBound timeBound : Polynomial Nat) (x : List Nat) :
    (ramToTMTimePolynomial p wordBound timeBound).eval (bitSize x) ≤
      clockTokenCount p wordBound timeBound x := by
  exact polynomial_eval_le_simpleMajorant
    (clockPolynomial p wordBound timeBound) (bitSize x)

end

end Mathproof.Problem18P36ClockAllocator20261004
end

-- Module 1514/1686: Mathproof.Meta.Problem18P36TotalAnswerCodec20261004
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# P36 total answer sanitizer

The ordinary answer decoder deliberately returns the empty list on malformed
RAM output.  A clocked controller may be interrupted on a non-field record, so
P36 needs a total Boolean convention.  This finite transducer agrees with the
ordinary codec on the two canonical one-word answers and maps every other tape
to the encoded Boolean `false`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mathproof.Problem18P36TotalAnswerCodec20261004

open Turing
open Mathproof.Problem18FiniteTransducer20261001
open Mathproof.Problem18OperationalMachine20260930
open Lax51.BinaryWordEncoding (Symbol)
open Mathproof.Problem18RAMAnswerCodec20261001

/-- Finish state for the total P36 answer convention. -/
def totalFinish : State → List Bool
  | .one => [true]
  | _ => [false]

/-- A literal finite transducer.  Its scan is exactly the existing answer
decoder; only its terminal convention changes from `[]` to `[false]` on a
malformed tape. -/
def totalDecoder : Transducer Symbol Bool State where
  initial := .start
  next s a := (nextState s a, [])
  finish := totalFinish
  next_bound _ _ := by simp
  finish_bound s := by cases s <;> simp [totalFinish]

@[simp] theorem totalDecoder_empty :
    Mathproof.Problem18FiniteTransducer20261001.run totalDecoder .start [] = [false] := rfl

theorem total_decode_answer (b : Bool) :
    Mathproof.Problem18FiniteTransducer20261001.run totalDecoder .start
        (Lax51.BinaryWordEncoding.encode (answerWords (some b))) =
      BitstringEncoding.bitEncode b := by
  cases b <;> decide

/-! ## Status-prefixed clock output

The flagged clock publishes `.one` before the raw simulator output exactly
when the inner RAM machine halted within its allowance.  It publishes `.zero`
on clock exhaustion.  The following transducer consumes that status symbol
and accepts a bit only in the successful branch. -/

inductive StatusState
  | status
  | timeout
  | success (decoder : State)
  deriving DecidableEq, Fintype

def statusNext : StatusState → Symbol → StatusState
  | .status, .one => .success .start
  | .status, _ => .timeout
  | .timeout, _ => .timeout
  | .success q, a => .success (nextState q a)

def statusFinish : StatusState → List Bool
  | .success q => totalFinish q
  | _ => [false]

/-- Total sanitizer for the physical output of the flagged fixed clock. -/
def statusDecoder : Transducer Symbol Bool StatusState where
  initial := .status
  next q a := (statusNext q a, [])
  finish := statusFinish
  next_bound _ _ := by simp
  finish_bound q := by
    cases q with
    | status | timeout => simp [statusFinish]
    | success q => cases q <;> simp [statusFinish, totalFinish]

theorem run_timeout (raw : List Symbol) :
    Mathproof.Problem18FiniteTransducer20261001.run statusDecoder .status (.zero :: raw) = [false] := by
  change Mathproof.Problem18FiniteTransducer20261001.run statusDecoder .timeout raw = [false]
  induction raw with
  | nil => rfl
  | cons a raw ih =>
      change Mathproof.Problem18FiniteTransducer20261001.run
        statusDecoder .timeout raw = [false]
      exact ih

theorem run_success (raw : List Symbol) :
    Mathproof.Problem18FiniteTransducer20261001.run statusDecoder .status (.one :: raw) =
      Mathproof.Problem18FiniteTransducer20261001.run totalDecoder .start raw := by
  have aux : ∀ (q : State) (xs : List Symbol),
      Mathproof.Problem18FiniteTransducer20261001.run statusDecoder (.success q) xs = Mathproof.Problem18FiniteTransducer20261001.run totalDecoder q xs := by
    intro q xs
    induction xs generalizing q with
    | nil => rfl
    | cons a xs ih =>
        simp only [Mathproof.Problem18FiniteTransducer20261001.run, statusDecoder, statusNext, totalDecoder,
          List.nil_append]
        exact ih (nextState q a)
  change Mathproof.Problem18FiniteTransducer20261001.run statusDecoder (.success .start) raw =
    Mathproof.Problem18FiniteTransducer20261001.run totalDecoder .start raw
  exact aux .start raw

/-- The status decoder is a literal total polynomial-time machine on every
clock output tape. -/
noncomputable def statusDecoderMachine :
    TM2ComputableInPolyTime id id (Mathproof.Problem18FiniteTransducer20261001.run statusDecoder .status) :=
  computable statusDecoder

end Mathproof.Problem18P36TotalAnswerCodec20261004
end

-- Module 1515/1686: Mathproof.Meta.Problem18P36ClockedRAMSemantics20261004
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Semantic contract for the clocked P36 RAM simulator

This file defines the bounded answer directly from the concrete combined RAM
simulator.  It is total for every numerical input.  A missing halt is rejected
without asking for an IMP run; on a certified run it agrees with the ordinary
answer word.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mathproof.Problem18P36ClockedRAMSemantics20261004

open Turing TM2 Polynomial
open Mathproof.Problem18TM2OperationalBridge20260930
open Mathproof.Problem18FiniteTransducer20261001
open Mathproof.Problem18P36TotalAnswerCodec20261004
open Mathproof.Problem18P36ClockAllocator20261004
open Mathproof.Problem18RAMAnswerCodec20261001
open Lax51.BinaryWordEncoding Lax51.RamPolytime
open Lax51Proofs.RamToTM Lax51Proofs.Microcode

noncomputable section

def simulationStart (p : Program) (wordBound : Polynomial Nat)
    (x : List Nat) : (ramSimulationTM p wordBound).Cfg :=
  Turing.initList (ramSimulationTM p wordBound) (encode x)

def simulationAfterFuel (p : Program) (wordBound timeBound : Polynomial Nat)
    (x : List Nat) : (ramSimulationTM p wordBound).Cfg :=
  (totalStep (ramSimulationTM p wordBound).step)^[
    clockTokenCount p wordBound timeBound x]
      (simulationStart p wordBound x)

def simulationSucceeded (p : Program)
    (wordBound timeBound : Polynomial Nat) (x : List Nat) : Bool :=
  (simulationAfterFuel p wordBound timeBound x).l.isNone

def simulationRawOutput (p : Program)
    (wordBound timeBound : Polynomial Nat) (x : List Nat) :
    List Lax51.BinaryWordEncoding.Symbol :=
  (simulationAfterFuel p wordBound timeBound x).stk .output

/-- Total Boolean convention: timeout is false; successful malformed output is
handled by the already certified total answer decoder. -/
def clockedDecision (p : Program)
    (wordBound timeBound : Polynomial Nat) (x : List Nat) : Bool :=
  if simulationSucceeded p wordBound timeBound x then
    (run totalDecoder .start
      (simulationRawOutput p wordBound timeBound x)).headD false
  else false

theorem simulationAfterFuel_eq_of_runsTo
    (p : Program) (wordBound timeBound : Polynomial Nat)
    (x output : List Nat) (t : Nat)
    (hfits : FitsInWords (wordBound.eval (bitSize x))
      ((x.length :: x) ++ output))
    (ht : t ≤ timeBound.eval (bitSize x))
    (hram : RunsTo (simulationWordWidth wordBound x) p
      (x.length :: x) output t) :
    simulationAfterFuel p wordBound timeBound x =
      Turing.haltList (ramSimulationTM p wordBound) (encode output) := by
  obtain ⟨steps,hsteps,hrun⟩ :=
    combined_runsTo_bounded p wordBound timeBound x output t hfits ht hram
  have hrun' :
      ((fun o => o.bind (ramSimulationTM p wordBound).step)^[steps])
        (some (simulationStart p wordBound x)) =
      some (Turing.haltList (ramSimulationTM p wordBound) (encode output)) := by
    rw [simulationStart, ramSimulation_initList, ramSimulation_haltList]
    change
      ((fun o => o.bind (TM2.step
        (combinedProgram p (programArgumentBound p) le_rfl wordBound)))^[steps])
        (some (mapLabelCfg embedInputCombined
          (fullInputCfg (.inl (.inl .scan)) default
            (inputWidthInitialStacks (encode x))))) =
      some ⟨none, default,
        wrapperCoreStacks (fun _ => []) [] (encode output)⟩
    exact hrun
  have hprefix := total_iterate_of_some
    (ramSimulationTM p wordBound).step steps
    (simulationStart p wordBound x)
    (Turing.haltList (ramSimulationTM p wordBound) (encode output)) hrun'
  have hclock : steps ≤ clockTokenCount p wordBound timeBound x :=
    hsteps.trans (timeBound_le_clockTokenCount p wordBound timeBound x)
  unfold simulationAfterFuel
  rw [← Nat.sub_add_cancel hclock, Function.iterate_add_apply, hprefix]
  exact Function.iterate_fixed (by
    simp [totalStep, Turing.haltList]) _

/-- On every certified bounded RAM run, the total bounded evaluator returns the
same Boolean as the controller.  No premise is imposed on inputs without such
a run. -/
theorem clockedDecision_eq_of_runsTo
    (p : Program) (wordBound timeBound : Polynomial Nat)
    (x : List Nat) (b : Bool) (t : Nat)
    (hfits : FitsInWords (wordBound.eval (bitSize x))
      ((x.length :: x) ++ answerWords (some b)))
    (ht : t ≤ timeBound.eval (bitSize x))
    (hram : RunsTo (simulationWordWidth wordBound x) p
      (x.length :: x) (answerWords (some b)) t) :
    clockedDecision p wordBound timeBound x = b := by
  have hfinal := simulationAfterFuel_eq_of_runsTo p wordBound timeBound x
    (answerWords (some b)) t hfits ht hram
  have hs : simulationSucceeded p wordBound timeBound x = true := by
    simp [simulationSucceeded, hfinal, Turing.haltList]
  have ho : simulationRawOutput p wordBound timeBound x =
      encode (answerWords (some b)) := by
    simp [simulationRawOutput, hfinal, Turing.haltList, ramSimulationTM]
  rw [clockedDecision, hs, ho, total_decode_answer]
  cases b <;> rfl

/-- The total answer decoder always produces exactly one Boolean. -/
theorem totalDecoder_eq_singleton_headD
    (q : Mathproof.Problem18RAMAnswerCodec20261001.State)
    (raw : List Lax51.BinaryWordEncoding.Symbol) :
    Mathproof.Problem18FiniteTransducer20261001.run totalDecoder q raw =
      [(Mathproof.Problem18FiniteTransducer20261001.run
        totalDecoder q raw).headD false] := by
  induction raw generalizing q with
  | nil => cases q <;> rfl
  | cons a raw ih =>
      simp only [Mathproof.Problem18FiniteTransducer20261001.run,
        totalDecoder, List.nil_append]
      exact ih _

/-- The physical status-prefixed tape produced by the flagged clock decodes to
exactly the semantic bounded decision. -/
@[simp] theorem bitEncode_bool (b : Bool) :
    BitstringEncoding.bitEncode b = [b] := by
  cases b <;> decide

theorem status_decode_clockedDecision (p : Program)
    (wordBound timeBound : Polynomial Nat) (x : List Nat) :
    let d := simulationAfterFuel p wordBound timeBound x
    let status := if d.l.isNone then Lax51.BinaryWordEncoding.Symbol.one
      else Lax51.BinaryWordEncoding.Symbol.zero
    Mathproof.Problem18FiniteTransducer20261001.run statusDecoder .status
      (status :: d.stk .output) =
      BitstringEncoding.bitEncode (clockedDecision p wordBound timeBound x) := by
  dsimp only
  by_cases h : (simulationAfterFuel p wordBound timeBound x).l.isNone
  · rw [if_pos h, run_success,
      totalDecoder_eq_singleton_headD]
    simp [clockedDecision, simulationSucceeded, simulationRawOutput, h]
  · rw [if_neg h, run_timeout]
    simp [clockedDecision, simulationSucceeded, h]
end

end Mathproof.Problem18P36ClockedRAMSemantics20261004
end

-- Module 1516/1686: Mathproof.Meta.Problem18P36ClockedPartialTotalization20261004
section
/-!
# Totalizing a partial IMP/RAM correctness domain

The concrete controller only needs certified runs on genuine source words (and
the rejection sentinel).  The compiled RAM program is then executed under the
fixed clock on every numerical word list.  This file proves that the clocked
total Boolean agrees with the partial controller wherever its run certificate
exists; outside that domain its value is the operational timeout/default value.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mathproof.Problem18P36ClockedPartialTotalization20261004

open Polynomial
open Lax51.BinaryWordEncoding Lax51.RamPolytime
open Lax51Proofs.RamToTM
open Mathproof.Problem18IMPPartialCompiler20261001
open Mathproof.Problem18P36DispatchRangeRuntime20261004
open Mathproof.Problem18P36ClockedRAMSemantics20261004

noncomputable section

/-- Any RAM implementation certified only on `valid` has a concrete clocked
Boolean extension to all lists.  The returned program and polynomials are the
literal compiler witnesses; the equality is proved only on `valid`. -/
theorem clocked_extension_of_ramPolytimeOn
    {valid : List Nat → Prop} {f : List Nat → Bool}
    (hf : RamPolytimeOn valid (resultWords f)) :
    ∃ (p : Lax51Proofs.Microcode.Program)
      (wordBound timeBound : Polynomial Nat),
      ∀ x, valid x →
        clockedDecision p wordBound timeBound x = f x := by
  obtain ⟨p₀,wordBound,timeBound₀,hram⟩ := hf
  let p := Lax51Proofs.CellToMicrocode.compile p₀
  let timeBound : Polynomial Nat := 3 * timeBound₀
  refine ⟨p,wordBound,timeBound,?_⟩
  intro x hx
  obtain ⟨hfits,hall⟩ := hram x hx
  have hw : wordBound.eval (bitSize x) ≤ simulationWordWidth wordBound x :=
    (polynomial_eval_le_simpleMajorant wordBound (bitSize x)).trans
      (by simp [simulationWordWidth])
  obtain ⟨t,ht,hrun⟩ := hall (simulationWordWidth wordBound x) hw
  have hmicro : Lax51Proofs.Microcode.RunsTo
      (simulationWordWidth wordBound x) p
      (x.length :: x) (resultWords f x) (3*t) := by
    exact Lax51Proofs.CellToMicrocode.runsTo hrun
  have htime : 3*t ≤ timeBound.eval (bitSize x) := by
    simpa [timeBound] using Nat.mul_le_mul_left 3 ht
  exact clockedDecision_eq_of_runsTo p wordBound timeBound x (f x) (3*t)
    (by simpa [resultWords] using hfits) htime
    (by simpa [resultWords] using hmicro)

end

end Mathproof.Problem18P36ClockedPartialTotalization20261004
end

-- Module 1517/1686: Mathproof.Meta.Problem18P36ClockedRefinementAssembly20261004
section
/-!
# P36 clocked source-refinement assembly

This module isolates the last semantic composition.  A partial routed controller
only has to be correct on the genuine source records.  Equality of its clocked
total extension on that domain transfers the source-refinement contract, while
the operational clock machine supplies total polynomial-time execution on every
list of words.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mathproof.Problem18P36ClockedRefinementAssembly20261004

open Turing
open Problem18AllFormatRoot20260930
open Problem18OrthogonalAssembly (RectTensor)
open Mathproof.Problem18RootParser20261001
open Mathproof.Problem18P36TotalInputClose20261003
open Mathproof.Problem18P36ClockedRAMSemantics20261004

open Mathproof.Problem18P36ControllerExtraction20261004
open Lax13Proofs.Imp Lax13Proofs.Compile

/-- The exact word record passed from the audited dispatcher to the routed
controller for a genuine source tensor. -/
def sourceWords {K : Type} [Field K] [Fintype K]
    (F : FieldPresentation K) (B : Nat) (u : Bool) (q : Nat)
    {a b c : Nat} (A : RectTensor a b c K) : List Nat :=
  [0, u.toNat, q, F.p, F.e, a, b, c] ++
    Mathproof.Problem18IMPSourceDispatch20261001.routeWords B 0 a b c ++
    (List.finRange F.e).map (fun i => (F.modulus i).val) ++
    tensorCoordinates F A

/-- Agreement of a clocked total extension with a partial decision procedure on
all genuine source records transfers the exact routed-source contract. -/
theorem clocked_refines_of_partial
    (B : Nat) (valid : List Nat → Prop) (f : List Nat → Bool)
    (p : Lax51Proofs.Microcode.Program)
    (wordBound timeBound : Polynomial Nat)
    (hsource : ∀ (K : Type) [Field K] [Fintype K] [BEq K] [LawfulBEq K]
      [DecidableEq K] (F : FieldPresentation K) (u : Bool) (q a b c : Nat),
      validSize K u q → 0 < a → 0 < b → 0 < c →
      ∀ A : RectTensor a b c K, valid (sourceWords F B u q A))
    (href : RoutedSourceRefines B f)
    (hagrees : ∀ xs, valid xs →
      clockedDecision p wordBound timeBound xs = f xs) :
    RoutedSourceRefines B (clockedDecision p wordBound timeBound) := by
  intro K _ _ _ _ _ F u q a b c hv ha hb hc A
  change clockedDecision p wordBound timeBound (sourceWords F B u q A) = _
  rw [hagrees _ (hsource K F u q a b c hv ha hb hc A)]
  exact href K F u q a b c hv ha hb hc A

/-- The certified domain records exactly those inputs for which the one literal
IMP controller has both a bounded run and its routed semantic certificate. -/
def Certified (B : Nat) (c : Com) (P T : Polynomial Nat)
    (xs : List Nat) : Prop :=
  ∃ b, OneBitRun c P T xs b ∧ RoutedBitCorrect B xs b

/-- A genuine-source run package plus the generic operational clock machine is
already sufficient for one cutoff.  No run on an arbitrary malformed numerical
record is required. -/
theorem close_one_from_certified_source_runs
    (B : Nat) (c : Com) (L : Layout) (P T : Polynomial Nat)
    (hok : Com.Ok L c)
    (hsource : ∀ (K : Type) [Field K] [Fintype K] [BEq K] [LawfulBEq K]
      [DecidableEq K] (F : FieldPresentation K) (u : Bool) (q a b d : Nat),
      validSize K u q → 0 < a → 0 < b → 0 < d →
      ∀ A : RectTensor a b d K,
        ∃ result,
          OneBitRun c P T (sourceWords F B u q A) result ∧
          RoutedBitCorrect B (sourceWords F B u q A) result)
    (operational : ∀ (p : Lax51Proofs.Microcode.Program)
      (wordBound timeBound : Polynomial Nat),
      Nonempty (TM2ComputableInPolyTime
        Lax51.BinaryWordEncoding.encode BitstringEncoding.bitEncode
        (clockedDecision p wordBound timeBound))) :
    ∃ recognize : List Bool → Bool,
      ComplexityTheory.IsPolyTime recognize ∧
      Mathproof.Problem18EncodedDensityClosure20261001.EncodedRefines
        B recognize := by
  let valid : List Nat → Prop := Certified B c P T
  let total : ∀ xs, valid xs → ∃ result,
      OneBitRun c P T xs result ∧ RoutedBitCorrect B xs result :=
    fun _ hx => hx
  let f : List Nat → Bool :=
    extractedDecision c P T (RoutedBitCorrect B) total
  have hram : Mathproof.Problem18IMPPartialCompiler20261001.RamPolytimeOn valid
      (Mathproof.Problem18P36DispatchRangeRuntime20261004.resultWords f) :=
    extractedDecision_ramPolytimeOn c L P T (RoutedBitCorrect B) hok total
  obtain ⟨p,wordBound,timeBound,hagrees⟩ :=
    Mathproof.Problem18P36ClockedPartialTotalization20261004.clocked_extension_of_ramPolytimeOn
      hram
  have hvalidSource : ∀ (K : Type) [Field K] [Fintype K] [BEq K]
      [LawfulBEq K] [DecidableEq K] (F : FieldPresentation K) (u : Bool)
      (q a b d : Nat), validSize K u q → 0 < a → 0 < b → 0 < d →
      ∀ A : RectTensor a b d K, valid (sourceWords F B u q A) := by
    intro K _ _ _ _ _ F u q a b d hv ha hb hd A
    exact hsource K F u q a b d hv ha hb hd A
  have href : RoutedSourceRefines B f := by
    intro K _ _ _ _ _ F u q a b d hv ha hb hd A
    let xs := sourceWords F B u q A
    have hx : valid xs := hvalidSource K F u q a b d hv ha hb hd A
    have hs := extractedDecision_spec c P T (RoutedBitCorrect B) total xs hx
    exact hs.2 K F u q a b d hv ha hb hd A (by rfl)
  have hclocked : RoutedSourceRefines B
      (clockedDecision p wordBound timeBound) :=
    clocked_refines_of_partial B valid f p wordBound timeBound
      hvalidSource href hagrees
  exact ⟨Mathproof.Problem18P36TotalInputClose20261003.recognize B
      (clockedDecision p wordBound timeBound),
    Mathproof.Problem18P36TotalInputClose20261003.recognize_isPolyTime B
      (clockedDecision p wordBound timeBound)
      (Classical.choice (operational p wordBound timeBound)),
    Mathproof.Problem18P36TotalInputClose20261003.encodedRefines_of_routed
      hclocked⟩

/-- Direct adapter from the routed controller's source-only execution package
to the clock-totalized root theorem. -/
theorem close_one_from_source_assembly
    (B : Nat)
    (hassembly :
      Mathproof.Problem18P36RoutedAssembly20261003.SourceAssemblyClosed B)
    (operational : ∀ (p : Lax51Proofs.Microcode.Program)
      (wordBound timeBound : Polynomial Nat),
      Nonempty (TM2ComputableInPolyTime
        Lax51.BinaryWordEncoding.encode BitstringEncoding.bitEncode
        (clockedDecision p wordBound timeBound))) :
    ∃ recognize : List Bool → Bool,
      ComplexityTheory.IsPolyTime recognize ∧
      Mathproof.Problem18EncodedDensityClosure20261001.EncodedRefines
        B recognize := by
  obtain ⟨P,T,hsource⟩ := hassembly
  apply close_one_from_certified_source_runs B
    Mathproof.Problem18P36RoutedAssembly20261003.program
    Mathproof.Problem18P36RoutedAssembly20261003.layout P T
    Mathproof.Problem18P36RoutedAssembly20261003.program_ok
  · intro K _ _ _ _ _ F u q a b d hv ha hb hd A
    simpa [sourceWords] using
      (Mathproof.Problem18P36RoutedAssembly20261003.source_routed_witness
        hsource K F u q a b d hv ha hb hd A)
  · exact operational

end Mathproof.Problem18P36ClockedRefinementAssembly20261004
end

-- Module 1518/1686: Mathproof.Meta.Problem18P36ClockTagEmitter20261004
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# P36 tagged clock/input producer

The first operational stage scans the ordinary encoded RAM input and computes
the independent clock polynomial.  It then emits a self-delimiting physical
word: one `.one` per clock token, one `.separator`, and the untouched original
encoding.  The width adapter deliberately stores one extra marker; `drop`
removes exactly that marker before emission.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mathproof.Problem18P36ClockTagEmitter20261004

open Turing TM2 Polynomial
open Lax51.BinaryWordEncoding
open Lax51Proofs.RamToTM
open Mathproof.Problem18P36ClockAllocator20261004

noncomputable section

inductive EmitPhase | raw | separator | drop | clock
  deriving DecidableEq, Fintype, Inhabited

abbrev Label (q : Polynomial Nat) :=
  Sum (InputWidthLabel q) (Sum EmitPhase (Sum Empty OutputAdapterLabel))

def embedWidth {q : Polynomial Nat} : InputWidthLabel q → Label q := Sum.inl
def embedCleanup {q : Polynomial Nat} : Sum Empty OutputAdapterLabel → Label q :=
  fun l => .inr (.inr l)

def clearHeld {N : Nat} (s : WrapperState N) : WrapperState N :=
  {s with heldSparse := none}

def physicalOfSparse : SparseSymbol → Symbol
  | .bit false => .zero
  | .bit true => .one
  | .wordEnd => .separator
  | .cellEnd | .memoryEnd | .inputEnd | .outputEnd => .zero

@[simp] theorem physical_sparseOfInputSymbol (a : Symbol) :
    physicalOfSparse (sparseOfInputSymbol a) = a := by
  cases a <;> rfl

/-- The complete literal first-stage program. -/
def program {N : Nat} (q : Polynomial Nat) :
    Label q → TM2.Stmt WrapperAlphabet (Label q) (WrapperState N)
  | .inl (.inr (.inr .ready)) => .goto fun _ => .inr (.inl .raw)
  | .inl label => mapLabelStmt embedWidth (inputWidthProgram q label)
  | .inr (.inl .raw) =>
      .pop (.core .work0) (fun s a => {s with heldSparse := a}) <|
      .branch (fun s => s.heldSparse.isNone)
        (.goto fun _ => .inr (.inl .separator)) <|
      .push .output (fun s => physicalOfSparse (s.heldSparse.getD default)) <|
      .load clearHeld <| .goto fun _ => .inr (.inl .raw)
  | .inr (.inl .separator) =>
      .push .output (fun _ => .separator) <|
      .goto fun _ => .inr (.inl .drop)
  | .inr (.inl .drop) =>
      .pop (.core .work3) (fun s _ => s) <|
      .goto fun _ => .inr (.inl .clock)
  | .inr (.inl .clock) =>
      .pop (.core .work3) (fun s a => {s with heldSparse := a}) <|
      .branch (fun s => s.heldSparse.isNone)
        (.goto fun _ => .inr (.inr (.inr (.cleanupPeek .input)))) <|
      .push .output (fun _ => .one) <|
      .load clearHeld <| .goto fun _ => .inr (.inl .clock)
  | .inr (.inr label) =>
      mapLabelStmt embedCleanup
        ((liftCoreProgram (fun _ : Empty => .halt)
          (outputAdapterProgram (N := N) (L := Empty))) label)

/-- Concrete finite first-stage machine. -/
def machine (N : Nat) (q : Polynomial Nat) : FinTM2 where
  K := WrapperStack
  k₀ := .input
  k₁ := .output
  Γ := WrapperAlphabet
  Λ := Label q
  main := .inl (.inl .scan)
  σ := WrapperState N
  initialState := default
  m := program q
def initialCfg {N : Nat} (q : Polynomial Nat) (input : List Symbol) :
    TM2.Cfg WrapperAlphabet (Label q) (WrapperState N) :=
  mapLabelCfg embedWidth
    (inputWidthCfg (.inl .scan) default (inputWidthInitialStacks input))

def readyCfg {N : Nat} (q : Polynomial Nat) (x : List Nat) :
    TM2.Cfg WrapperAlphabet (Label q) (WrapperState N) :=
  mapLabelCfg embedWidth
    (inputWidthReadyCfg q (bitSize x) default
      (inputWidthScannedStacks (encode x)))

/-- The width scan/power stage is reused unchanged up to its ready label. -/
theorem width_lift {N : Nat} (q : Polynomial Nat) {steps : Nat}
    {c d : TM2.Cfg WrapperAlphabet (InputWidthLabel q) (WrapperState N)}
    (hrun : ((fun o => o.bind (TM2.step (inputWidthProgram q)))^[steps])
      (some c) = some d) (hd : d.l.isSome) :
    ((fun o => o.bind (TM2.step (program (N := N) q)))^[steps])
      (some (mapLabelCfg embedWidth c)) =
    some (mapLabelCfg embedWidth d) := by
  apply iterate_mapLabelProgram_until_exit
    (inputWidthProgram q) (program q) embedWidth ?_ hrun hd
  intro label hnonhalt
  rcases label with scan | power
  · cases scan <;>
      simp [program, embedWidth, inputWidthProgram, mapLabelStmt]
        at hnonhalt ⊢
  · rcases power with power | boundary
    · simp [program, embedWidth, inputWidthProgram, mapLabelStmt,
        mapLabelStmt_comp, Function.comp_def]
    · cases boundary <;>
        simp [program, embedWidth, inputWidthProgram, widthPowerCoreSpliceProgram,
          lensSpliceProgram, widthBoundaryCoreProgram, liftCoreStmt, mapLabelStmt]
          at hnonhalt ⊢

/-- Exact reuse of the raw-input scan and independent polynomial evaluator. -/
theorem width_complete {N : Nat} (q : Polynomial Nat) (x : List Nat) :
    ((fun o => o.bind (TM2.step (program (N := N) q)))^[
        4 * bitSize x + (simpleMajorantEvalCostPolynomial q).eval (bitSize x) + 5])
      (some (initialCfg (N := N) q (encode x))) =
    some (readyCfg (N := N) q x) := by
  apply width_lift q
    (inputWidth_complete_run (N := N) q x default)
  simp [inputWidthReadyCfg, inputWidthPowerFinalCfg, mapLabelCfg]
def emitTapes
    (base : (k : WrapperStack) → List (WrapperAlphabet k))
    (raw clock : List SparseSymbol) (out : List Symbol) :
    (k : WrapperStack) → List (WrapperAlphabet k) :=
  Function.update
    (Function.update
      (Function.update base (.core .work0) raw)
      (.core .work3) clock)
    .output out

@[simp] theorem emitTapes_self
    (base : (k : WrapperStack) → List (WrapperAlphabet k)) :
    emitTapes base (base (.core .work0)) (base (.core .work3))
      (base .output) = base := by
  funext k
  cases k with
  | input | output => simp [emitTapes, Function.update]
  | core k => cases k <;> simp [emitTapes, Function.update]
def emitCfg {N : Nat} {q : Polynomial Nat} (phase : EmitPhase)
    (state : WrapperState N)
    (base : (k : WrapperStack) → List (WrapperAlphabet k))
    (raw clock : List SparseSymbol) (out : List Symbol) :
    TM2.Cfg WrapperAlphabet (Label q) (WrapperState N) :=
  ⟨some (.inr (.inl phase)), clearHeld state,
    emitTapes base raw clock out⟩

@[simp] theorem clearHeld_readyCfg_var {N : Nat} (q : Polynomial Nat)
    (x : List Nat) :
    clearHeld (readyCfg (N := N) q x).var =
      (readyCfg (N := N) q x).var := by
  simp [clearHeld, readyCfg, inputWidthReadyCfg, inputWidthPowerFinalCfg,
    mapLabelCfg, liftCoreCfg, lensReturnCfg, lensRenamedCfg,
    unaryMulCoreRenaming, WrapperState.coreLens, StateLens.comp]
  rfl
@[simp] theorem width_ready_step {N : Nat} (q : Polynomial Nat)
    (x : List Nat) :
    TM2.step (program (N := N) q) (readyCfg (N := N) q x) =
    some (emitCfg (q := q) .raw
      (readyCfg (N := N) q x).var (readyCfg (N := N) q x).stk
      ((readyCfg (N := N) q x).stk (.core .work0))
      ((readyCfg (N := N) q x).stk (.core .work3))
      ((readyCfg (N := N) q x).stk .output)) := by
  simp only [emitCfg]
  rw [emitTapes_self, clearHeld_readyCfg_var]
  simp [readyCfg, program, embedWidth, emitCfg, clearHeld_readyCfg_var, clearHeld,
    inputWidthReadyCfg, inputWidthPowerFinalCfg, mapLabelCfg,
    liftCoreCfg, lensReturnCfg, TM2.step, TM2.stepAux, Function.update]

@[simp] theorem raw_cons_step {N : Nat} {q : Polynomial Nat}
    (state : WrapperState N)
    (base : (k : WrapperStack) → List (WrapperAlphabet k))
    (a : SparseSymbol) (raw clock : List SparseSymbol) (out : List Symbol) :
    TM2.step (program (N := N) q)
      (emitCfg (q := q) .raw state base (a :: raw) clock out) =
    some (emitCfg (q := q) .raw state base raw clock
      (physicalOfSparse a :: out)) := by
  simp [program, emitCfg, emitTapes, clearHeld, TM2.step, TM2.stepAux,
    Function.update]
  funext k
  cases k with
  | input | output => simp [Function.update]
  | core k => cases k <;> simp [Function.update]

@[simp] theorem raw_nil_step {N : Nat} {q : Polynomial Nat}
    (state : WrapperState N)
    (base : (k : WrapperStack) → List (WrapperAlphabet k))
    (clock : List SparseSymbol) (out : List Symbol) :
    TM2.step (program (N := N) q)
      (emitCfg (q := q) .raw state base [] clock out) =
    some (emitCfg (q := q) .separator state base [] clock out) := by
  simp [program, emitCfg, emitTapes, clearHeld, TM2.step, TM2.stepAux,
    Function.update]

 theorem raw_run {N : Nat} {q : Polynomial Nat}
    (state : WrapperState N)
    (base : (k : WrapperStack) → List (WrapperAlphabet k))
    (raw clock : List SparseSymbol) (out : List Symbol) :
    ((fun o => o.bind (TM2.step (program (N := N) q)))^[raw.length])
      (some (emitCfg (q := q) .raw state base raw clock out)) =
    some (emitCfg (q := q) .raw state base [] clock
      ((raw.map physicalOfSparse).reverse ++ out)) := by
  induction raw generalizing out with
  | nil => simp
  | cons a raw ih =>
      simp only [List.length_cons]
      rw [Function.iterate_succ_apply]
      simp only [Option.bind_some, raw_cons_step]
      rw [ih]
      simp [List.reverse_cons, List.append_assoc]

@[simp] theorem separator_step {N : Nat} {q : Polynomial Nat}
    (state : WrapperState N)
    (base : (k : WrapperStack) → List (WrapperAlphabet k))
    (clock : List SparseSymbol) (out : List Symbol) :
    TM2.step (program (N := N) q)
      (emitCfg (q := q) .separator state base [] clock out) =
    some (emitCfg (q := q) .drop state base [] clock (.separator :: out)) := by
  simp [program, emitCfg, emitTapes, clearHeld, TM2.step, TM2.stepAux,
    Function.update]

@[simp] theorem drop_step {N : Nat} {q : Polynomial Nat}
    (state : WrapperState N)
    (base : (k : WrapperStack) → List (WrapperAlphabet k))
    (a : SparseSymbol) (clock : List SparseSymbol) (out : List Symbol) :
    TM2.step (program (N := N) q)
      (emitCfg (q := q) .drop state base [] (a :: clock) out) =
    some (emitCfg (q := q) .clock state base [] clock out) := by
  simp [program, emitCfg, emitTapes, clearHeld, TM2.step, TM2.stepAux,
    Function.update]
  funext k
  cases k with
  | input | output => simp [Function.update]
  | core k => cases k <;> simp [Function.update]

@[simp] theorem clock_cons_step {N : Nat} {q : Polynomial Nat}
    (state : WrapperState N)
    (base : (k : WrapperStack) → List (WrapperAlphabet k))
    (a : SparseSymbol) (clock : List SparseSymbol) (out : List Symbol) :
    TM2.step (program (N := N) q)
      (emitCfg (q := q) .clock state base [] (a :: clock) out) =
    some (emitCfg (q := q) .clock state base [] clock (.one :: out)) := by
  simp [program, emitCfg, emitTapes, clearHeld, TM2.step, TM2.stepAux,
    Function.update]
  funext k
  cases k with
  | input | output => simp [Function.update]
  | core k => cases k <;> simp [Function.update]

 theorem clock_run {N : Nat} {q : Polynomial Nat}
    (state : WrapperState N)
    (base : (k : WrapperStack) → List (WrapperAlphabet k))
    (clock : List SparseSymbol) (out : List Symbol) :
    ((fun o => o.bind (TM2.step (program (N := N) q)))^[clock.length])
      (some (emitCfg (q := q) .clock state base [] clock out)) =
    some (emitCfg (q := q) .clock state base [] []
      (List.replicate clock.length .one ++ out)) := by
  induction clock generalizing out with
  | nil => simp
  | cons a clock ih =>
      simp only [List.length_cons]
      rw [Function.iterate_succ_apply]
      simp only [Option.bind_some, clock_cons_step]
      rw [ih]
      simp [List.replicate_succ']

@[simp] theorem clock_nil_step {N : Nat} {q : Polynomial Nat}
    (state : WrapperState N)
    (base : (k : WrapperStack) → List (WrapperAlphabet k))
    (out : List Symbol) :
    TM2.step (program (N := N) q)
      (emitCfg (q := q) .clock state base [] [] out) =
    some (mapLabelCfg embedCleanup
      (outputAdapterCfg (L := Empty) (.cleanupPeek .input) (clearHeld state)
        (emitTapes base [] [] out))) := by
  simp [program, emitCfg, emitTapes, clearHeld, embedCleanup,
    outputAdapterCfg, mapLabelCfg, TM2.step, TM2.stepAux, Function.update]

/-- The existing output cleanup executes unchanged under the emitter's label
embedding, including its final halting step. -/
theorem cleanup_lift {N : Nat} (q : Polynomial Nat) (steps : Nat)
    (c : TM2.Cfg WrapperAlphabet (Sum Empty OutputAdapterLabel)
      (WrapperState N)) :
    ((fun o => o.bind (TM2.step (program (N := N) q)))^[steps])
      (some (mapLabelCfg embedCleanup c)) =
    (((fun o => o.bind (TM2.step
      (liftCoreProgram (fun _ : Empty => .halt)
        (outputAdapterProgram (N := N) (L := Empty)))))^[steps])
      (some c)).map (mapLabelCfg embedCleanup) := by
  apply iterate_mapLabelProgram
  intro label
  rcases label with impossible | label
  · exact nomatch impossible
  · cases label <;>
      simp [program, embedCleanup, liftCoreProgram, outputAdapterProgram,
        mapLabelStmt, mapLabelStmt_comp, Function.comp_def] <;>
      try (congr 1 <;> funext x <;> rfl)

/-- Cleanup after emission preserves exactly the tagged public output and
produces a literal halting configuration. -/
theorem emitted_cleanup_run {N : Nat} (q : Polynomial Nat)
    (state : WrapperState N)
    (tapes : (k : WrapperStack) → List (WrapperAlphabet k)) :
    ((fun o => o.bind (TM2.step (program (N := N) q)))^[
        cleanupTotalCost tapes + 1])
      (some (mapLabelCfg embedCleanup
        (outputAdapterCfg (L := Empty) (.cleanupPeek .input) state tapes))) =
    some (mapLabelCfg embedCleanup
      (⟨none, default, cleanedStacks tapes⟩ :
        TM2.Cfg WrapperAlphabet (Sum Empty OutputAdapterLabel)
          (WrapperState N))) := by
  rw [cleanup_lift, output_cleanup_run]
  rfl
/-- Physical first-stage output consumed by the clocked simulator. -/
def taggedInput (p : Lax51Proofs.Microcode.Program)
    (wordBound timeBound : Polynomial Nat) (x : List Nat) : List Symbol :=
  List.replicate (clockTokenCount p wordBound timeBound x) .one ++
    .separator :: encode x

/-- Exact number of first-stage transitions.  This is later bounded by a
polynomial; keeping the cleanup term explicit makes the operational theorem
independent of a coarse stack-size estimate. -/
noncomputable def emitterSteps (p : Lax51Proofs.Microcode.Program)
    (wordBound timeBound : Polynomial Nat) (x : List Nat) : Nat :=
  let q := clockPolynomial p wordBound timeBound
  let c := readyCfg (N := programArgumentBound p) q x
  let tapes := emitTapes c.stk [] [] (taggedInput p wordBound timeBound x)
  4 * bitSize x + (simpleMajorantEvalCostPolynomial q).eval (bitSize x) + 5 +
    1 + bitSize x + 1 + 1 + 1 +
    clockTokenCount p wordBound timeBound x + 1 +
    cleanupTotalCost tapes + 1

/-- A coarse polynomial majorant for the complete producer. -/
noncomputable def emitterTimePolynomial
    (p : Lax51Proofs.Microcode.Program)
    (wordBound timeBound : Polynomial Nat) : Polynomial Nat :=
  let q := clockPolynomial p wordBound timeBound
  10 * X + simpleMajorantEvalCostPolynomial q +
    polynomialSimpleMajorant q + C 30

 theorem emitter_cleanupCost_le
    (p : Lax51Proofs.Microcode.Program)
    (wordBound timeBound : Polynomial Nat) (x : List Nat) :
    let q := clockPolynomial p wordBound timeBound
    let c := readyCfg (N := programArgumentBound p) q x
    let tapes := emitTapes c.stk [] [] (taggedInput p wordBound timeBound x)
    cleanupTotalCost tapes ≤ 4 * bitSize x + 15 := by
  dsimp only
  have hx := Lax51Proofs.Encoding.length_le_bitSize x
  simp [cleanupTotalCost, emitTapes, readyCfg, inputWidthReadyCfg,
    inputWidthPowerFinalCfg, mapLabelCfg, liftCoreCfg, wrapperCoreStacks,
    lensReturnCfg, lensRenamedCfg, renamedStacks, unaryMulCoreRenaming,
    unaryMulStacks, unaryPowerCfg, inputWidthScannedStacks, unaryMarkers,
    inputSeparatorCount_encode, Function.update]
  omega

 theorem emitterSteps_le
    (p : Lax51Proofs.Microcode.Program)
    (wordBound timeBound : Polynomial Nat) (x : List Nat) :
    emitterSteps p wordBound timeBound x ≤
      (emitterTimePolynomial p wordBound timeBound).eval (bitSize x) := by
  have hc := emitter_cleanupCost_le p wordBound timeBound x
  simp only [emitterSteps, emitterTimePolynomial,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X, Polynomial.eval_C]
  change
    4 * bitSize x +
        (simpleMajorantEvalCostPolynomial
          (clockPolynomial p wordBound timeBound)).eval (bitSize x) + 5 +
      1 + bitSize x + 1 + 1 + 1 +
      clockTokenCount p wordBound timeBound x + 1 +
      cleanupTotalCost
        (emitTapes
          (readyCfg (N := programArgumentBound p)
            (clockPolynomial p wordBound timeBound) x).stk
          [] [] (taggedInput p wordBound timeBound x)) + 1 ≤
    10 * bitSize x +
      (simpleMajorantEvalCostPolynomial
        (clockPolynomial p wordBound timeBound)).eval (bitSize x) +
      (polynomialSimpleMajorant
        (clockPolynomial p wordBound timeBound)).eval (bitSize x) + 30
  change _ ≤ _
  unfold clockTokenCount at *
  omega
/-- Mathlib's alphabet-renaming map is the identity for `Equiv.refl`. -/
theorem map_refl_invFun (xs : List Symbol) :
    List.map (Equiv.refl Symbol).invFun xs = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons]; rw [ih]; rfl

theorem initList_map_refl (N : Nat) (q : Polynomial Nat) (input : List Symbol) :
    Turing.initList (machine N q) (List.map (Equiv.refl Symbol).invFun input) =
      Turing.initList (machine N q) input :=
  congrArg _ (map_refl_invFun input)

theorem haltList_map_refl (N : Nat) (q : Polynomial Nat) (out : List Symbol) :
    Turing.haltList (machine N q) (List.map (Equiv.refl Symbol).invFun out) =
      Turing.haltList (machine N q) out :=
  congrArg _ (map_refl_invFun out)

theorem machine_initList (N : Nat) (q : Polynomial Nat) (input : List Symbol) :
    Turing.initList (machine N q) input = initialCfg (N := N) q input := by
  simp only [Turing.initList, machine, initialCfg, inputWidthCfg, mapLabelCfg,
    Option.map_some, embedWidth]
  congr 1
  funext k
  cases k with
  | input => simp [inputWidthInitialStacks] <;> rfl
  | output => simp [inputWidthInitialStacks]
  | core k => simp [inputWidthInitialStacks]

theorem machine_haltList (N : Nat) (q : Polynomial Nat)
    (base : (k : WrapperStack) → List (WrapperAlphabet k)) (out : List Symbol) :
    Turing.haltList (machine N q) out =
      mapLabelCfg embedCleanup
        (⟨none, default, cleanedStacks (emitTapes base [] [] out)⟩ :
          TM2.Cfg WrapperAlphabet (Sum Empty OutputAdapterLabel)
            (WrapperState N)) := by
  simp only [Turing.haltList, machine, mapLabelCfg, Option.map_none]
  congr 1
  funext k
  cases k with
  | input => simp [cleanedStacks] <;> rfl
  | output => simp [cleanedStacks, emitTapes]
  | core k => simp [cleanedStacks] <;> rfl

/-- End-to-end exact execution of the physical clock/input producer. -/
theorem emitter_run (p : Lax51Proofs.Microcode.Program)
    (wordBound timeBound : Polynomial Nat) (x : List Nat) :
    ((fun o => o.bind (TM2.step
      (program (N := programArgumentBound p)
        (clockPolynomial p wordBound timeBound))))^[
          emitterSteps p wordBound timeBound x])
      (some (initialCfg (N := programArgumentBound p)
        (clockPolynomial p wordBound timeBound) (encode x))) =
    some (Turing.haltList
      (machine (programArgumentBound p)
        (clockPolynomial p wordBound timeBound))
      (taggedInput p wordBound timeBound x)) := by
  let q := clockPolynomial p wordBound timeBound
  let c := readyCfg (N := programArgumentBound p) q x
  let count := clockTokenCount p wordBound timeBound x
  let tagged := taggedInput p wordBound timeBound x
  let finalTapes := emitTapes c.stk [] [] tagged
  have hwidth := width_complete (N := programArgumentBound p) q x
  have hbridge :
      ((fun o => o.bind (TM2.step
        (program (N := programArgumentBound p) q)))^[1])
        (some c) =
      some (emitCfg (q := q) .raw c.var c.stk
        (c.stk (.core .work0)) (c.stk (.core .work3)) (c.stk .output)) := by
    simpa [c] using width_ready_step (N := programArgumentBound p) q x
  have hraw₀ := raw_run (q := q) c.var c.stk
    (c.stk (.core .work0)) (c.stk (.core .work3)) (c.stk .output)
  have hwork0 : c.stk (.core .work0) =
      (encode x).reverse.map sparseOfInputSymbol := by
    simpa only [c, readyCfg, mapLabelCfg] using
      (inputWidthReadyCfg_work0 q x
        (default : WrapperState (programArgumentBound p)))
  have hwork3base : c.stk (.core .work3) =
      unaryMarkers (count + 1) := by
    simpa only [c, readyCfg, mapLabelCfg, q, count, clockPolynomial,
      clockTokenCount, simulationWordWidth] using
      (inputWidthReadyCfg_work3 q x
        (default : WrapperState (programArgumentBound p)))
  have hwork3 : c.stk (.core .work3) =
      .wordEnd :: unaryMarkers count := by
    rw [hwork3base]
    simp [unaryMarkers, List.replicate_succ]
  have hout : c.stk .output = [] := by
    simp [c, readyCfg, inputWidthReadyCfg, inputWidthPowerFinalCfg,
      mapLabelCfg, liftCoreCfg, wrapperCoreStacks, inputWidthScannedStacks]
  have hraw :
      ((fun o => o.bind (TM2.step
        (program (N := programArgumentBound p) q)))^[bitSize x])
        (some (emitCfg (q := q) .raw c.var c.stk
          (c.stk (.core .work0)) (c.stk (.core .work3)) (c.stk .output))) =
      some (emitCfg (q := q) .raw c.var c.stk []
        (.wordEnd :: unaryMarkers count) (encode x)) := by
    rw [hwork0, hwork3, hout] at hraw₀
    simpa [hwork0, hwork3, hout, bitSize, List.map_map,
      List.map_reverse, Function.comp_def] using hraw₀
  have hrawEnd :
      ((fun o => o.bind (TM2.step
        (program (N := programArgumentBound p) q)))^[1])
        (some (emitCfg (q := q) .raw c.var c.stk []
          (.wordEnd :: unaryMarkers count) (encode x))) =
      some (emitCfg (q := q) .separator c.var c.stk []
        (.wordEnd :: unaryMarkers count) (encode x)) := by
    simpa using raw_nil_step (q := q) c.var c.stk
      (.wordEnd :: unaryMarkers count) (encode x)
  have hsep :
      ((fun o => o.bind (TM2.step
        (program (N := programArgumentBound p) q)))^[1])
        (some (emitCfg (q := q) .separator c.var c.stk []
          (.wordEnd :: unaryMarkers count) (encode x))) =
      some (emitCfg (q := q) .drop c.var c.stk []
        (.wordEnd :: unaryMarkers count) (.separator :: encode x)) := by
    simpa using separator_step (q := q) c.var c.stk
      (.wordEnd :: unaryMarkers count) (encode x)
  have hdrop :
      ((fun o => o.bind (TM2.step
        (program (N := programArgumentBound p) q)))^[1])
        (some (emitCfg (q := q) .drop c.var c.stk []
          (.wordEnd :: unaryMarkers count) (.separator :: encode x))) =
      some (emitCfg (q := q) .clock c.var c.stk []
        (unaryMarkers count) (.separator :: encode x)) := by
    simpa using drop_step (q := q) c.var c.stk .wordEnd
      (unaryMarkers count) (.separator :: encode x)
  have hclock₀ := clock_run (q := q) c.var c.stk
    (unaryMarkers count) (.separator :: encode x)
  have hclock :
      ((fun o => o.bind (TM2.step
        (program (N := programArgumentBound p) q)))^[count])
        (some (emitCfg (q := q) .clock c.var c.stk []
          (unaryMarkers count) (.separator :: encode x))) =
      some (emitCfg (q := q) .clock c.var c.stk [] [] tagged) := by
    simpa [tagged, taggedInput, unaryMarkers] using hclock₀
  have hclockEnd :
      ((fun o => o.bind (TM2.step
        (program (N := programArgumentBound p) q)))^[1])
        (some (emitCfg (q := q) .clock c.var c.stk [] [] tagged)) =
      some (mapLabelCfg embedCleanup
        (outputAdapterCfg (L := Empty) (.cleanupPeek .input)
          (clearHeld c.var) finalTapes)) := by
    simpa [finalTapes] using clock_nil_step (q := q) c.var c.stk tagged
  have hcleanup := emitted_cleanup_run (N := programArgumentBound p) q
    (clearHeld c.var) finalTapes
  have h := chain_iterations _ hwidth hbridge
  have h := chain_iterations _ h hraw
  have h := chain_iterations _ h hrawEnd
  have h := chain_iterations _ h hsep
  have h := chain_iterations _ h hdrop
  have h := chain_iterations _ h hclock
  have h := chain_iterations _ h hclockEnd
  have h := chain_iterations _ h hcleanup
  rw [machine_haltList (base := c.stk)]
  exact h
/-- Bundled physical producer.  Semantically it returns the original numerical
list; its output encoding is the tagged clock/input tape consumed by stage B. -/
noncomputable def emitterMachine
    (p : Lax51Proofs.Microcode.Program)
    (wordBound timeBound : Polynomial Nat) :
    TM2ComputableInPolyTime encode
      (taggedInput p wordBound timeBound) id where
  tm := machine (programArgumentBound p)
    (clockPolynomial p wordBound timeBound)
  inputAlphabet := Equiv.refl Symbol
  outputAlphabet := Equiv.refl Symbol
  time := emitterTimePolynomial p wordBound timeBound
  outputsFun := by
    intro x
    refine ⟨⟨emitterSteps p wordBound timeBound x, ?_⟩,
      emitterSteps_le p wordBound timeBound x⟩
    have hrun := emitter_run p wordBound timeBound x
    rw [← machine_initList, ← initList_map_refl, ← haltList_map_refl] at hrun
    exact hrun
end

end Mathproof.Problem18P36ClockTagEmitter20261004
end

-- Module 1519/1686: Mathproof.Meta.Problem18P36FlaggedClock20261004
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# P36 fixed clock with an explicit timeout flag

The earlier fixed clock totalizes execution but erases whether the inner
machine halted before fuel exhaustion.  This literal refinement records that
single bit in the terminal label, so partial output can never be mistaken for
a successful `true` answer.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mathproof.Problem18P36FlaggedClock20261004

open Turing TM2
open Mathproof.Problem18TM2OperationalBridge20260930
open Mathproof.Problem18RAMAnswerCodec20261001
open Mathproof.Problem18FiniteTransducer20261001

inductive Phase | idle | restore (success : Bool) | exit (success : Bool)
  deriving DecidableEq, Fintype

variable {K Λ σ : Type} (Γ : K → Type)

def Alphabet : Sum K Bool → Type
  | .inl k => Γ k
  | .inr _ => Unit

instance [∀ k, Fintype (Γ k)] (k : Sum K Bool) : Fintype (Alphabet Γ k) := by
  cases k with
  | inl k => exact inferInstanceAs (Fintype (Γ k))
  | inr _ => exact inferInstanceAs (Fintype Unit)

def stackFn (s : ∀ k, List (Γ k)) (left right : List Unit) :
    ∀ k, List (Alphabet Γ k)
  | .inl k => s k
  | .inr false => left
  | .inr true => right

@[simp] theorem stackFn_inl (s : ∀ k, List (Γ k)) (left right : List Unit)
    (k : K) : stackFn Γ s left right (.inl k) = s k := rfl
@[simp] theorem stackFn_left (s : ∀ k, List (Γ k)) (left right : List Unit) :
    stackFn Γ s left right (.inr false) = left := rfl
@[simp] theorem stackFn_right (s : ∀ k, List (Γ k)) (left right : List Unit) :
    stackFn Γ s left right (.inr true) = right := rfl

def cfg (c : TM2.Cfg Γ Λ σ) (left right : List Unit) :
    TM2.Cfg (Alphabet Γ) (Sum Λ Phase) (σ × Bool) :=
  ⟨some (c.l.elim (.inr .idle) Sum.inl), (c.var, false),
    stackFn Γ c.stk left right⟩

def phaseCfg (v : σ) (s : ∀ k, List (Γ k)) (phase : Phase)
    (left right : List Unit) :
    TM2.Cfg (Alphabet Γ) (Sum Λ Phase) (σ × Bool) :=
  ⟨some (.inr phase), (v, false),
    stackFn Γ s left right⟩

variable [DecidableEq K]

/-- Lift one inner statement, routing an actual halt to the successful idle
state. -/
def liftStmt : TM2.Stmt Γ Λ σ →
    TM2.Stmt (Alphabet Γ) (Sum Λ Phase) (σ × Bool)
  | .push k f q => .push (.inl k) (fun s => f s.1) (liftStmt q)
  | .peek k f q => .peek (.inl k) (fun s a => (f s.1 a, s.2)) (liftStmt q)
  | .pop k f q => .pop (.inl k) (fun s a => (f s.1 a, s.2)) (liftStmt q)
  | .load f q => .load (fun s => (f s.1, s.2)) (liftStmt q)
  | .branch f a b => .branch (fun s => f s.1) (liftStmt a) (liftStmt b)
  | .goto f => .goto (fun s => .inl (f s.1))
  | .halt => .goto (fun _ => .inr .idle)

/-- One clocked statement.  Empty fuel selects the supplied success flag. -/
def tick (successOnEmpty : Bool)
    (q : TM2.Stmt (Alphabet Γ) (Sum Λ Phase) (σ × Bool)) :
    TM2.Stmt (Alphabet Γ) (Sum Λ Phase) (σ × Bool) :=
  .pop (.inr false) (fun s a => (s.1, a.isSome))
    (.branch Prod.snd
      (.push (.inr true) (fun _ => ()) (.load (fun s => (s.1, false)) q))
      (.goto (fun _ => .inr (.restore successOnEmpty))))

def program (statusStack : K) (statusSymbol : Bool → Γ statusStack)
    (M : Λ → TM2.Stmt Γ Λ σ) :
    Sum Λ Phase → TM2.Stmt (Alphabet Γ) (Sum Λ Phase) (σ × Bool)
  | .inl l => tick Γ false (liftStmt Γ (M l))
  | .inr .idle => tick Γ true (.goto (fun _ => .inr .idle))
  | .inr (.restore success) =>
      .pop (.inr true) (fun s a => (s.1, a.isSome))
        (.branch Prod.snd
          (.load (fun s => (s.1, false))
            (.goto (fun _ => .inr (.restore success))))
          (.goto (fun _ => .inr (.exit success))))
  | .inr (.exit success) =>
      .push (.inl statusStack) (fun _ => statusSymbol success) .halt

theorem update_stackFn (s : ∀ k, List (Γ k)) (left right : List Unit)
    (k : K) (v : List (Γ k)) :
    Function.update (stackFn Γ s left right) (.inl k) v =
      stackFn Γ (Function.update s k v) left right := by
  funext j
  cases j with
  | inl j =>
      by_cases h : j = k
      · subst j; simp [stackFn]
      · simp [stackFn, h]
  | inr j => cases j <;> simp [stackFn]

theorem update_left (s : ∀ k, List (Γ k)) (left right value : List Unit) :
    Function.update (stackFn Γ s left right) (.inr false) value =
      stackFn Γ s value right := by
  funext j
  cases j with
  | inl j => simp [stackFn]
  | inr j => cases j <;> simp [stackFn]

theorem update_right (s : ∀ k, List (Γ k)) (left right value : List Unit) :
    Function.update (stackFn Γ s left right) (.inr true) value =
      stackFn Γ s left value := by
  funext j
  cases j with
  | inl j => simp [stackFn]
  | inr j => cases j <;> simp [stackFn]

theorem replicate_transfer (n : Nat) (rest : List Unit) :
    List.replicate n () ++ (() :: rest) =
      List.replicate (n + 1) () ++ rest := by
  induction n <;> simp_all [List.replicate_succ]

theorem stepAux_liftStmt (q : TM2.Stmt Γ Λ σ) (v : σ)
    (s : ∀ k, List (Γ k)) (left right : List Unit) :
    TM2.stepAux (liftStmt Γ q) (v, false)
      (stackFn Γ s left right) =
    cfg Γ (TM2.stepAux q v s) left right := by
  induction q generalizing v s with
  | push k f q ih =>
      simp only [liftStmt, TM2.stepAux,
        stackFn_inl]
      rw [update_stackFn]
      exact ih _ _
  | peek k f q ih =>
      simpa only [liftStmt, TM2.stepAux,
        stackFn_inl] using ih (f v (s k).head?) s
  | pop k f q ih =>
      simp only [liftStmt, TM2.stepAux,
        stackFn_inl]
      rw [update_stackFn]
      exact ih _ _
  | load f q ih => simpa only [liftStmt, TM2.stepAux] using ih (f v) s
  | branch f a b iha ihb =>
      cases h : f v <;> simp [liftStmt, TM2.stepAux, h, iha, ihb]
  | goto f => rfl
  | halt => rfl

variable (statusStack : K) (statusSymbol : Bool → Γ statusStack)

theorem tick_step (M : Λ → TM2.Stmt Γ Λ σ) (c : TM2.Cfg Γ Λ σ)
    (left right : List Unit) :
    TM2.step (program Γ statusStack statusSymbol M)
      (cfg Γ c (() :: left) right) =
      some (cfg Γ (totalStep (TM2.step M) c) left (() :: right)) := by
  rcases c with ⟨l,v,s⟩
  cases l with
  | none =>
      simp [cfg, program, tick, TM2.step, TM2.stepAux, totalStep,
        update_left,
        update_right]
  | some l =>
      simpa [cfg, program, tick, TM2.step, TM2.stepAux, totalStep,
        update_left,
        update_right] using
        congrArg some (stepAux_liftStmt Γ (M l) v s left (() :: right))

/-- Empty fuel classifies the current embedded label before it is erased. -/
theorem empty_tick (M : Λ → TM2.Stmt Γ Λ σ) (c : TM2.Cfg Γ Λ σ)
    (right : List Unit) :
    TM2.step (program Γ statusStack statusSymbol M) (cfg Γ c [] right) =
      some (phaseCfg Γ c.var c.stk (.restore c.l.isNone) [] right) := by
  rcases c with ⟨l,v,s⟩
  cases l <;>
    simp [cfg, phaseCfg, program, tick, TM2.step, TM2.stepAux,
      update_left]

theorem restore_step (M : Λ → TM2.Stmt Γ Λ σ) (v : σ)
    (s : ∀ k, List (Γ k)) (success : Bool) (left right : List Unit) :
    TM2.step (program Γ statusStack statusSymbol M)
      (phaseCfg Γ v s (.restore success) left (() :: right)) =
    some (phaseCfg Γ v s (.restore success) left right) := by
  simp [phaseCfg, program, TM2.step, TM2.stepAux,
    update_left,
    update_right]

theorem restore_empty (M : Λ → TM2.Stmt Γ Λ σ) (v : σ)
    (s : ∀ k, List (Γ k)) (success : Bool) (left : List Unit) :
    TM2.step (program Γ statusStack statusSymbol M)
      (phaseCfg Γ v s (.restore success) left []) =
    some (phaseCfg Γ v s (.exit success) left []) := by
  simp [phaseCfg, program, TM2.step, TM2.stepAux,
    update_right]

/-- Total semantic sanitizer.  A timeout or malformed answer is `false`. -/
def sanitizedAnswer (success : Bool)
    (raw : List Lax51.BinaryWordEncoding.Symbol) : Bool :=
  if success then (run decoder .start raw).head?.getD false else false

@[simp] theorem sanitizedAnswer_timeout (raw) :
    sanitizedAnswer false raw = false := rfl

end Mathproof.Problem18P36FlaggedClock20261004
end

-- Module 1520/1686: Mathproof.Meta.Problem18P36ClockCleanup20261004
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# P36 post-clock cleanup

This is the concrete cleanup continuation used after the flagged clock has
prepended its status symbol.  It runs the existing Lax51 output-adapter cleanup
inside the flagged alphabet, preserves the public output tape, empties every
private Wrapper stack, empties both clock stacks, and resets machine state.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mathproof.Problem18P36ClockCleanup20261004

open Turing TM2
open Lax51.BinaryWordEncoding
open Lax51Proofs.RamToTM
open Mathproof.Problem18P36FlaggedClock20261004

abbrev CleanupLabel := Sum Empty OutputAdapterLabel
abbrev CleanupAlphabet := Alphabet WrapperAlphabet

/-- Lift an output-cleanup statement through the clock alphabet.  Unlike the
clock's instruction lift, an actual cleanup halt remains a halt. -/
def liftCleanupStmt {N : Nat} :
    TM2.Stmt WrapperAlphabet CleanupLabel (WrapperState N) →
      TM2.Stmt CleanupAlphabet CleanupLabel (WrapperState N × Bool)
  | .push k f q => .push (.inl k) (fun s => f s.1) (liftCleanupStmt q)
  | .peek k f q => .peek (.inl k) (fun s a => (f s.1 a, s.2))
      (liftCleanupStmt q)
  | .pop k f q => .pop (.inl k) (fun s a => (f s.1 a, s.2))
      (liftCleanupStmt q)
  | .load f q => .load (fun s => (f s.1, s.2)) (liftCleanupStmt q)
  | .branch f a b => .branch (fun s => f s.1)
      (liftCleanupStmt a) (liftCleanupStmt b)
  | .goto f => .goto (fun s => f s.1)
  | .halt => .halt

/-- Literal cleanup program: the already certified output-adapter cleanup,
lifted without changing its control labels. -/
def program {N : Nat} (label : CleanupLabel) :
    TM2.Stmt CleanupAlphabet CleanupLabel (WrapperState N × Bool) :=
  liftCleanupStmt
    ((liftCoreProgram (fun _ : Empty => .halt)
      (outputAdapterProgram (N := N) (L := Empty))) label)

/-- Configuration embedding.  The two clock stacks start and remain empty. -/
def cfg {N : Nat}
    (c : TM2.Cfg WrapperAlphabet CleanupLabel (WrapperState N)) :
    TM2.Cfg CleanupAlphabet CleanupLabel (WrapperState N × Bool) :=
  ⟨c.l, (c.var, false), stackFn WrapperAlphabet c.stk [] []⟩

variable {N : Nat}

@[simp] theorem stepAux_liftCleanupStmt
    (q : TM2.Stmt WrapperAlphabet CleanupLabel (WrapperState N))
    (v : WrapperState N)
    (s : (k : WrapperStack) → List (WrapperAlphabet k)) :
    TM2.stepAux (liftCleanupStmt q) (v, false)
      (stackFn WrapperAlphabet s [] []) =
    cfg (TM2.stepAux q v s) := by
  induction q generalizing v s with
  | push k f q ih =>
      simp only [liftCleanupStmt, TM2.stepAux, stackFn_inl]
      rw [update_stackFn]
      exact ih _ _
  | peek k f q ih =>
      simpa only [liftCleanupStmt, TM2.stepAux, stackFn_inl] using
        ih (f v (s k).head?) s
  | pop k f q ih =>
      simp only [liftCleanupStmt, TM2.stepAux, stackFn_inl]
      rw [update_stackFn]
      exact ih _ _
  | load f q ih => simpa only [liftCleanupStmt, TM2.stepAux] using ih (f v) s
  | branch f a b iha ihb =>
      cases h : f v <;> simp [liftCleanupStmt, TM2.stepAux, h, iha, ihb]
  | goto f => rfl
  | halt => rfl

@[simp] theorem step_cfg
    (c : TM2.Cfg WrapperAlphabet CleanupLabel (WrapperState N)) :
    TM2.step (program (N := N)) (cfg c) =
      (TM2.step (liftCoreProgram (fun _ : Empty => .halt)
        (outputAdapterProgram (N := N) (L := Empty))) c).map cfg := by
  rcases c with ⟨label, state, tapes⟩
  cases label with
  | none => rfl
  | some label =>
      simpa [program, cfg, TM2.step] using
        stepAux_liftCleanupStmt
          ((liftCoreProgram (fun _ : Empty => .halt)
            (outputAdapterProgram (N := N) (L := Empty))) label)
          state tapes

theorem iterate_bind_none {α : Type} (f : α → Option α) (n : Nat) :
    ((fun o : Option α => o.bind f)^[n]) none = none := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply]
      exact ih

/-- Every exact execution of the reused cleanup program lifts verbatim. -/
theorem iterate_cfg (steps : Nat)
    (c : TM2.Cfg WrapperAlphabet CleanupLabel (WrapperState N)) :
    ((fun o => o.bind (TM2.step (program (N := N))))^[steps]) (some (cfg c)) =
      (((fun o => o.bind (TM2.step
        (liftCoreProgram (fun _ : Empty => .halt)
          (outputAdapterProgram (N := N) (L := Empty)))))^[steps])
        (some c)).map cfg := by
  induction steps generalizing c with
  | zero => rfl
  | succ steps ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      simp only [Option.bind_some, step_cfg]
      cases h : TM2.step (liftCoreProgram (fun _ : Empty => .halt)
          (outputAdapterProgram (N := N) (L := Empty))) c with
      | none =>
          simp only [Option.map_none]
          rw [iterate_bind_none, iterate_bind_none]
          rfl
      | some d => simpa [h] using ih d

/-- Exact operational endpoint.  The public output is unchanged; all other
Wrapper tapes and the two clock tapes are empty, and state is default. -/
theorem cleanup_run (state : WrapperState N)
    (tapes : (k : WrapperStack) → List (WrapperAlphabet k)) :
    ((fun o => o.bind (TM2.step (program (N := N))))^[
        cleanupTotalCost tapes + 1])
      (some (cfg (outputAdapterCfg (L := Empty) (.cleanupPeek .input)
        state tapes))) =
    some (cfg ⟨none, default, cleanedStacks tapes⟩) := by
  rw [iterate_cfg]
  rw [output_cleanup_run]
  rfl

@[simp] theorem cleanup_final_clock_left (state : WrapperState N)
    (tapes : (k : WrapperStack) → List (WrapperAlphabet k)) :
    (cfg (N := N) (⟨none, (default : WrapperState N), cleanedStacks tapes⟩ :
      TM2.Cfg WrapperAlphabet CleanupLabel (WrapperState N))).stk (.inr false) = [] := rfl

@[simp] theorem cleanup_final_clock_right (state : WrapperState N)
    (tapes : (k : WrapperStack) → List (WrapperAlphabet k)) :
    (cfg (N := N) (⟨none, (default : WrapperState N), cleanedStacks tapes⟩ :
      TM2.Cfg WrapperAlphabet CleanupLabel (WrapperState N))).stk (.inr true) = [] := rfl

end Mathproof.Problem18P36ClockCleanup20261004
end

-- Module 1521/1686: Mathproof.Meta.Problem18P36TaggedClockMachine20261004
section
/-!
# P36 tagged-input clocked simulator

The machine consumes a unary clock prefix followed by one separator and the
ordinary physical RAM input.  It then executes the existing combined RAM
interpreter under the flagged clock, publishes timeout/success, and invokes the
existing complete Wrapper-stack cleanup.  Unexpected or truncated prefixes
still enter the finite clock with the remaining suffix, so execution is total.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mathproof.Problem18P36TaggedClockMachine20261004

open Turing TM2 Polynomial
open Lax51.BinaryWordEncoding
open Lax51Proofs.RamToTM Lax51Proofs.Microcode
open Mathproof.Problem18P36FlaggedClock20261004
open Mathproof.Problem18P36ClockCleanup20261004
open Mathproof.Problem18P36ClockTagEmitter20261004
open Mathproof.Problem18TM2OperationalBridge20260930
open Mathproof.Problem18P36ClockAllocator20261004
open Mathproof.Problem18EncodedTMComposition20261001

noncomputable section

inductive ParsePhase | scan
  deriving DecidableEq, Fintype, Inhabited

abbrev InnerLabel (p : Program) (wordBound : Polynomial Nat) :=
  CombinedLabel p (programArgumentBound p) wordBound

abbrev Label (p : Program) (wordBound : Polynomial Nat) :=
  Sum ParsePhase
    (Sum (Sum (InnerLabel p wordBound) Phase) CleanupLabel)

abbrev MachineAlphabet := CleanupAlphabet

def embedClock {p : Program} {wordBound : Polynomial Nat} :
    Sum (InnerLabel p wordBound) Phase → Label p wordBound :=
  fun l => .inr (.inl l)

def embedCleanup {p : Program} {wordBound : Polynomial Nat} :
    CleanupLabel → Label p wordBound :=
  fun l => .inr (.inr l)

/-- Change labels and replace an actual halt by a fixed continuation. -/
def continueStmt {K Λ Ω σ : Type} {Γ : K → Type}
    (embed : Λ → Ω) (done : Ω) :
    TM2.Stmt Γ Λ σ → TM2.Stmt Γ Ω σ
  | .push k f q => .push k f (continueStmt embed done q)
  | .peek k f q => .peek k f (continueStmt embed done q)
  | .pop k f q => .pop k f (continueStmt embed done q)
  | .load f q => .load f (continueStmt embed done q)
  | .branch f a b => .branch f
      (continueStmt embed done a) (continueStmt embed done b)
  | .goto f => .goto (embed ∘ f)
  | .halt => .goto fun _ => done

/-- `liftStmt` removes every inner halt, so replacing an outer halt by a
continuation has no effect on a lifted instruction. -/
theorem continue_liftStmt {K Λ Ω σ : Type} {Γ : K → Type}
    [DecidableEq K] (embed : Sum Λ Phase → Ω) (done : Ω)
    (q : TM2.Stmt Γ Λ σ) :
    continueStmt embed done
      (Mathproof.Problem18P36FlaggedClock20261004.liftStmt Γ q) =
    mapLabelStmt embed
      (Mathproof.Problem18P36FlaggedClock20261004.liftStmt Γ q) := by
  induction q <;> simp [continueStmt,
    Mathproof.Problem18P36FlaggedClock20261004.liftStmt,
    mapLabelStmt, Function.comp_def, *]

 theorem continue_tick {K Λ Ω σ : Type} {Γ : K → Type}
    [DecidableEq K] (embed : Sum Λ Phase → Ω) (done : Ω)
    (success : Bool)
    (q : TM2.Stmt (Alphabet Γ) (Sum Λ Phase) (σ × Bool))
    (hq : continueStmt embed done q = mapLabelStmt embed q) :
    continueStmt embed done (tick Γ success q) =
      mapLabelStmt embed (tick Γ success q) := by
  simp [tick, continueStmt, mapLabelStmt, hq, Function.comp_def]
/-- Prefix clock program used solely for the reusable execution proof.  The
exit label is a literal halt, so label-embedding lemmas may exclude it. -/
def clockPrefixProgram (p : Program) (wordBound : Polynomial Nat) :
    Sum (InnerLabel p wordBound) Phase →
      TM2.Stmt MachineAlphabet (Sum (InnerLabel p wordBound) Phase)
        (WrapperState (programArgumentBound p) × Bool)
  | .inr (.exit _) => .halt
  | label => Mathproof.Problem18P36FlaggedClock20261004.program
      WrapperAlphabet .output (fun b => if b then .one else .zero)
      (combinedProgram p (programArgumentBound p) le_rfl wordBound) label
def program (p : Program) (wordBound : Polynomial Nat) :
    Label p wordBound → TM2.Stmt MachineAlphabet (Label p wordBound)
      (WrapperState (programArgumentBound p) × Bool)
  | .inl .scan =>
      .pop (.inl .input)
        (fun s a => ({s.1 with heldInput := a}, false)) <|
      .branch (fun s => s.1.heldInput = some .one)
        (.push (.inr false) (fun _ => ()) <|
          .load (fun s => ({s.1 with heldInput := none}, false)) <|
          .goto fun _ => .inl .scan) <|
      .load (fun s => ({s.1 with heldInput := none}, false)) <|
      .goto fun _ => embedClock (.inl
        (ramSimulationTM p wordBound).main)
  | .inr (.inl label) =>
      continueStmt embedClock
        (embedCleanup (.inr (.cleanupPeek .input)))
        (Mathproof.Problem18P36FlaggedClock20261004.program
          WrapperAlphabet .output (fun b => if b then .one else .zero)
          (combinedProgram p (programArgumentBound p) le_rfl wordBound) label)
  | .inr (.inr label) =>
      mapLabelStmt embedCleanup
        (Mathproof.Problem18P36ClockCleanup20261004.program
          (N := programArgumentBound p) label)

/-- All non-exit prefix-clock statements are embedded literally.  The exit
label is excluded because its source statement is the literal halt. -/
theorem prefix_program_embeds (p : Program) (wordBound : Polynomial Nat)
    (label : Sum (InnerLabel p wordBound) Phase)
    (hn : clockPrefixProgram p wordBound label ≠ .halt) :
    program p wordBound (embedClock label) =
      mapLabelStmt embedClock (clockPrefixProgram p wordBound label) := by
  rcases label with inner | phase
  · apply continue_tick
    exact continue_liftStmt embedClock
      (embedCleanup (.inr (.cleanupPeek .input)))
      (combinedProgram p (programArgumentBound p) le_rfl wordBound inner)
  · cases phase with
    | idle =>
        apply continue_tick
        rfl
    | restore success =>
        simp [clockPrefixProgram, program, embedClock,
          Mathproof.Problem18P36FlaggedClock20261004.program,
          continueStmt, mapLabelStmt, Function.comp_def]
    | exit success =>
        simp [clockPrefixProgram] at hn
/-- Concrete finite machine underlying the second stage. -/
def machine (p : Program) (wordBound : Polynomial Nat) : FinTM2 where
  K := Sum WrapperStack Bool
  k₀ := .inl .input
  k₁ := .inl .output
  Γ := MachineAlphabet
  Λ := Label p wordBound
  main := .inl .scan
  σ := WrapperState (programArgumentBound p) × Bool
  initialState := (default, false)
  m := program p wordBound

/-- Inner initial configuration after consuming the physical prefix. -/
def innerStart (p : Program) (wordBound : Polynomial Nat)
    (raw : List Symbol) :
    TM2.Cfg WrapperAlphabet (InnerLabel p wordBound)
      (WrapperState (programArgumentBound p)) :=
  Turing.initList (ramSimulationTM p wordBound) raw

/-- Configurations of the concrete second-stage machine. -/
abbrev MachineCfg (p : Program) (wordBound : Polynomial Nat) :=
  TM2.Cfg MachineAlphabet (Label p wordBound)
    (WrapperState (programArgumentBound p) × Bool)

/-- Configuration at the beginning of the flagged clock. -/
def clockStart (p : Program) (wordBound : Polynomial Nat)
    (fuel : Nat) (raw : List Symbol) : MachineCfg p wordBound :=
  mapLabelCfg embedClock
    (Mathproof.Problem18P36FlaggedClock20261004.cfg WrapperAlphabet
      (innerStart p wordBound raw) (List.replicate fuel ()) [])

/-- Physical initial configuration. -/
def start (p : Program) (wordBound : Polynomial Nat)
    (input : List Symbol) : MachineCfg p wordBound :=
  Turing.initList (machine p wordBound) input

theorem innerStart_eq (p : Program) (wordBound : Polynomial Nat)
    (raw : List Symbol) :
    innerStart p wordBound raw =
      ⟨some (.inl (.inl (.inl .scan))), default, inputWidthInitialStacks raw⟩ := by
  simp only [innerStart, Turing.initList, ramSimulationTM]
  congr 1
  funext k
  cases k with
  | input => simp [inputWidthInitialStacks]
  | output => simp [inputWidthInitialStacks]
  | core k => simp [inputWidthInitialStacks]

theorem inputWidthInitialStacks_update (a : Symbol) (raw : List Symbol) :
    Function.update (inputWidthInitialStacks (a :: raw)) WrapperStack.input raw =
      inputWidthInitialStacks raw := by
  funext k
  cases k with
  | input => simp [inputWidthInitialStacks]
  | output => rw [Function.update_of_ne (by simp)]; rfl
  | core k => rw [Function.update_of_ne (by simp)]; rfl

theorem start_eq (p : Program) (wordBound : Polynomial Nat)
    (input : List Symbol) :
    start p wordBound input =
      ⟨some (.inl .scan), (default, false),
        stackFn WrapperAlphabet (inputWidthInitialStacks input) [] []⟩ := by
  simp only [start, Turing.initList, machine]
  congr 1
  funext k
  rcases k with k | b
  · cases k <;> simp [stackFn, inputWidthInitialStacks]
  · cases b <;> simp [stackFn]

@[simp] theorem parse_one_step (p : Program) (wordBound : Polynomial Nat)
    (rest : List Symbol) (left : List Unit) :
    TM2.step (program p wordBound)
      ⟨some (.inl .scan), (default, false),
        stackFn WrapperAlphabet
          (inputWidthInitialStacks (.one :: rest)) left []⟩ =
    some ⟨some (.inl .scan), (default, false),
      stackFn WrapperAlphabet (inputWidthInitialStacks rest) (() :: left) []⟩ := by
  simp [program, inputWidthInitialStacks, TM2.step, TM2.stepAux,
    update_stackFn, update_left, inputWidthInitialStacks_update]
  all_goals rfl

/-- Prefix parsing with an arbitrary pre-existing external clock suffix. -/
theorem parse_tagged_run_aux (p : Program) (wordBound : Polynomial Nat)
    (fuel : Nat) (raw : List Symbol) (left : List Unit) :
    ((fun o => o.bind (TM2.step (program p wordBound)))^[fuel + 1])
      (some ⟨some (.inl .scan), (default, false),
        stackFn WrapperAlphabet
          (inputWidthInitialStacks
            (List.replicate fuel .one ++ .separator :: raw)) left []⟩) =
    some (mapLabelCfg embedClock
      (Mathproof.Problem18P36FlaggedClock20261004.cfg WrapperAlphabet
        (innerStart p wordBound raw) (List.replicate fuel () ++ left) [])) := by
  induction fuel generalizing left with
  | zero =>
      rw [innerStart_eq]
      simp [program, inputWidthInitialStacks, TM2.step, TM2.stepAux,
        update_stackFn, inputWidthInitialStacks_update, ramSimulationTM,
        Mathproof.Problem18P36FlaggedClock20261004.cfg, mapLabelCfg, embedClock]
      all_goals rfl
  | succ fuel ih =>
      have hstep := parse_one_step p wordBound
        (List.replicate fuel .one ++ .separator :: raw) left
      have e1 : List.replicate (fuel + 1) Symbol.one ++ Symbol.separator :: raw =
          .one :: (List.replicate fuel .one ++ .separator :: raw) := rfl
      rw [Function.iterate_succ_apply, e1]
      simp only [Option.bind_some]
      rw [hstep, ih (() :: left), replicate_transfer]

/-- On producer output, parsing installs the exact intended clock and leaves
its original physical RAM input untouched. -/
theorem parse_tagged_run (p : Program) (wordBound : Polynomial Nat)
    (fuel : Nat) (raw : List Symbol) :
    ((fun o => o.bind (TM2.step (program p wordBound)))^[fuel + 1])
      (some (start p wordBound
        (List.replicate fuel .one ++ .separator :: raw))) =
    some (clockStart p wordBound fuel raw) := by
  have h := parse_tagged_run_aux p wordBound fuel raw []
  rw [List.append_nil] at h
  rw [start_eq]
  exact h

theorem cfg_not_exit {Λ σ : Type}
    (c : TM2.Cfg WrapperAlphabet Λ σ) (left right : List Unit) (s : Bool) :
    (Mathproof.Problem18P36FlaggedClock20261004.cfg WrapperAlphabet c left right).l ≠
      some (.inr (.exit s)) := by
  rcases c with ⟨_ | l, v, S⟩ <;>
    simp [Mathproof.Problem18P36FlaggedClock20261004.cfg]

theorem phaseCfg_restore_not_exit {Λ σ : Type} (v : σ)
    (S : (k : WrapperStack) → List (WrapperAlphabet k)) (success : Bool)
    (left right : List Unit) (s : Bool) :
    (phaseCfg (Λ := Λ) WrapperAlphabet v S (.restore success) left right).l ≠
      some (.inr (.exit s)) := by
  simp [phaseCfg]

variable (p : Program) (wordBound : Polynomial Nat)

/-- Away from the exit label, the prefix clock is literally the flagged clock. -/
theorem prefix_step_eq
    (c : TM2.Cfg MachineAlphabet (Sum (InnerLabel p wordBound) Phase)
      (WrapperState (programArgumentBound p) × Bool))
    (hc : ∀ s, c.l ≠ some (.inr (.exit s))) :
    TM2.step (clockPrefixProgram p wordBound) c =
      TM2.step (Mathproof.Problem18P36FlaggedClock20261004.program
        WrapperAlphabet .output (fun b => if b then .one else .zero)
        (combinedProgram p (programArgumentBound p) le_rfl wordBound)) c := by
  rcases c with ⟨_ | l, v, S⟩
  · rfl
  · rcases l with l | ph
    · rfl
    · cases ph with
      | idle => rfl
      | restore s => rfl
      | exit s => exact absurd rfl (hc s)

theorem prefix_tick_step
    (c : TM2.Cfg WrapperAlphabet (InnerLabel p wordBound)
      (WrapperState (programArgumentBound p)))
    (left right : List Unit) :
    TM2.step (clockPrefixProgram p wordBound)
      (Mathproof.Problem18P36FlaggedClock20261004.cfg WrapperAlphabet
        c (() :: left) right) =
    some (Mathproof.Problem18P36FlaggedClock20261004.cfg WrapperAlphabet
      (totalStep (TM2.step
        (combinedProgram p (programArgumentBound p) le_rfl wordBound)) c)
      left (() :: right)) := by
  rw [prefix_step_eq p wordBound _ (cfg_not_exit c (() :: left) right)]
  exact Mathproof.Problem18P36FlaggedClock20261004.tick_step WrapperAlphabet
    .output (fun b => if b then .one else .zero)
    (combinedProgram p (programArgumentBound p) le_rfl wordBound) c left right

theorem prefix_ticks_exact
    (c : TM2.Cfg WrapperAlphabet (InnerLabel p wordBound)
      (WrapperState (programArgumentBound p)))
    (n : Nat) (right : List Unit) :
    ((fun o => o.bind (TM2.step (clockPrefixProgram p wordBound)))^[n])
      (some (Mathproof.Problem18P36FlaggedClock20261004.cfg WrapperAlphabet
        c (List.replicate n ()) right)) =
    some (Mathproof.Problem18P36FlaggedClock20261004.cfg WrapperAlphabet
      ((totalStep (TM2.step
        (combinedProgram p (programArgumentBound p) le_rfl wordBound)))^[n] c)
      [] (List.replicate n () ++ right)) := by
  induction n generalizing c right with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply]
      simp only [List.replicate_succ, Option.bind_some, prefix_tick_step]
      rw [ih, Function.iterate_succ_apply, replicate_transfer]
      try rfl

theorem prefix_empty_tick
    (c : TM2.Cfg WrapperAlphabet (InnerLabel p wordBound)
      (WrapperState (programArgumentBound p))) (right : List Unit) :
    TM2.step (clockPrefixProgram p wordBound)
      (Mathproof.Problem18P36FlaggedClock20261004.cfg WrapperAlphabet c [] right) =
    some (phaseCfg WrapperAlphabet c.var c.stk (.restore c.l.isNone) [] right) := by
  rw [prefix_step_eq p wordBound _ (cfg_not_exit c [] right)]
  exact Mathproof.Problem18P36FlaggedClock20261004.empty_tick WrapperAlphabet
    .output (fun b => if b then .one else .zero)
    (combinedProgram p (programArgumentBound p) le_rfl wordBound) c right

theorem prefix_restore_step (state : WrapperState (programArgumentBound p))
    (tapes : (k : WrapperStack) → List (WrapperAlphabet k))
    (success : Bool) (left right : List Unit) :
    TM2.step (clockPrefixProgram p wordBound)
      (phaseCfg WrapperAlphabet state tapes (.restore success)
        left (() :: right)) =
    some (phaseCfg WrapperAlphabet state tapes (.restore success)
      left right) := by
  rw [prefix_step_eq p wordBound _
    (phaseCfg_restore_not_exit state tapes success left (() :: right))]
  exact Mathproof.Problem18P36FlaggedClock20261004.restore_step WrapperAlphabet
    .output (fun b => if b then .one else .zero)
    (combinedProgram p (programArgumentBound p) le_rfl wordBound)
    state tapes success left right

theorem prefix_restore_empty (state : WrapperState (programArgumentBound p))
    (tapes : (k : WrapperStack) → List (WrapperAlphabet k))
    (success : Bool) (left : List Unit) :
    TM2.step (clockPrefixProgram p wordBound)
      (phaseCfg WrapperAlphabet state tapes (.restore success) left []) =
    some (phaseCfg WrapperAlphabet state tapes (.exit success) left []) := by
  rw [prefix_step_eq p wordBound _
    (phaseCfg_restore_not_exit state tapes success left [])]
  exact Mathproof.Problem18P36FlaggedClock20261004.restore_empty WrapperAlphabet
    .output (fun b => if b then .one else .zero)
    (combinedProgram p (programArgumentBound p) le_rfl wordBound)
    state tapes success left

 theorem prefix_restore_exact (state : WrapperState (programArgumentBound p))
    (tapes : (k : WrapperStack) → List (WrapperAlphabet k))
    (success : Bool) (n : Nat) (left : List Unit) :
    ((fun o => o.bind (TM2.step (clockPrefixProgram p wordBound)))^[n + 1])
      (some (phaseCfg WrapperAlphabet state tapes (.restore success)
        left (List.replicate n ()))) =
    some (phaseCfg WrapperAlphabet state tapes (.exit success) left []) := by
  induction n generalizing left with
  | zero => simpa using prefix_restore_empty p wordBound state tapes success left
  | succ n ih =>
      rw [Function.iterate_succ_apply]
      simp only [List.replicate_succ, Option.bind_some, prefix_restore_step]
      exact ih left

/-- Exact finite clock execution, ending before the publishing continuation. -/
theorem prefix_execution
    (c : TM2.Cfg WrapperAlphabet (InnerLabel p wordBound)
      (WrapperState (programArgumentBound p))) (n : Nat) :
    ((fun o => o.bind (TM2.step (clockPrefixProgram p wordBound)))^[2*n + 2])
      (some (Mathproof.Problem18P36FlaggedClock20261004.cfg WrapperAlphabet
        c (List.replicate n ()) [])) =
    let d := (totalStep (TM2.step
      (combinedProgram p (programArgumentBound p) le_rfl wordBound)))^[n] c
    some (phaseCfg WrapperAlphabet d.var d.stk (.exit d.l.isNone) [] []) := by
  rw [show 2*n + 2 = (n + 2) + n by omega,
    Function.iterate_add_apply, prefix_ticks_exact]
  simp only [List.append_nil]
  rw [Function.iterate_succ_apply, Option.bind_some, prefix_empty_tick,
    prefix_restore_exact]

/-- The exact prefix-clock execution lifted into the complete second-stage
controller, ending immediately before status publication. -/
theorem outer_prefix_execution
    (c : TM2.Cfg WrapperAlphabet (InnerLabel p wordBound)
      (WrapperState (programArgumentBound p))) (n : Nat) :
    ((fun o => o.bind (TM2.step (program p wordBound)))^[2*n + 2])
      (some (mapLabelCfg embedClock
        (Mathproof.Problem18P36FlaggedClock20261004.cfg WrapperAlphabet
          c (List.replicate n ()) []))) =
    let d := (totalStep (TM2.step
      (combinedProgram p (programArgumentBound p) le_rfl wordBound)))^[n] c
    some (mapLabelCfg embedClock
      (phaseCfg WrapperAlphabet d.var d.stk (.exit d.l.isNone) [] [])) := by
  apply iterate_mapLabelProgram_until_exit
    (clockPrefixProgram p wordBound) (program p wordBound) embedClock
    (prefix_program_embeds p wordBound)
    (prefix_execution p wordBound c n)
  simp [phaseCfg, mapLabelCfg]

/-- Tapes after the status bit has been prefixed to the inner public output. -/
def statusTapes
    (tapes : (k : WrapperStack) → List (WrapperAlphabet k))
    (success : Bool) : (k : WrapperStack) → List (WrapperAlphabet k) :=
  Function.update tapes .output
    ((if success then Symbol.one else Symbol.zero) :: tapes .output)

theorem statusTapes_output
    (tapes : (k : WrapperStack) → List (WrapperAlphabet k)) (success : Bool) :
    statusTapes tapes success .output =
      (if success then Symbol.one else Symbol.zero) :: tapes .output := by
  simp [statusTapes]

/-- Cleanup never reads the public output tape, so prefixing the status bit
does not change its cost. -/
theorem cleanupTotalCost_statusTapes
    (tapes : (k : WrapperStack) → List (WrapperAlphabet k)) (success : Bool) :
    cleanupTotalCost (statusTapes tapes success) = cleanupTotalCost tapes := by
  simp only [cleanupTotalCost, statusTapes, ne_eq, reduceCtorEq,
    not_false_eq_true, Function.update_of_ne]

/-- Configuration entering the already certified complete cleanup. -/
def cleanupStart
    (state : WrapperState (programArgumentBound p))
    (tapes : (k : WrapperStack) → List (WrapperAlphabet k))
    (success : Bool) : MachineCfg p wordBound :=
  mapLabelCfg embedCleanup
    (Mathproof.Problem18P36ClockCleanup20261004.cfg
      (outputAdapterCfg (L := Empty) (.cleanupPeek .input) state
        (statusTapes tapes success)))

@[simp] theorem publish_to_cleanup_step
    (state : WrapperState (programArgumentBound p))
    (tapes : (k : WrapperStack) → List (WrapperAlphabet k))
    (success : Bool) :
    TM2.step (program p wordBound)
      (mapLabelCfg embedClock
        (phaseCfg WrapperAlphabet state tapes (.exit success) [] [])) =
    some (cleanupStart p wordBound state tapes success) := by
  simp [program, continueStmt, cleanupStart, embedClock,
    Mathproof.Problem18P36TaggedClockMachine20261004.embedCleanup,
    Mathproof.Problem18P36FlaggedClock20261004.program,
    Mathproof.Problem18P36ClockCleanup20261004.cfg,
    statusTapes, phaseCfg, outputAdapterCfg, mapLabelCfg,
    TM2.step, TM2.stepAux, update_stackFn]

/-- The post-clock cleanup executes unchanged under the final controller's
cleanup-label embedding. -/
theorem outer_cleanup_lift (steps : Nat)
    (c : TM2.Cfg CleanupAlphabet CleanupLabel
      (WrapperState (programArgumentBound p) × Bool)) :
    ((fun o => o.bind (TM2.step (program p wordBound)))^[steps])
      (some (mapLabelCfg embedCleanup c)) =
    (((fun o => o.bind (TM2.step
      (Mathproof.Problem18P36ClockCleanup20261004.program
        (N := programArgumentBound p))))^[steps])
      (some c)).map (mapLabelCfg embedCleanup) := by
  apply iterate_mapLabelProgram
  intro label
  rfl

/-- Physical status-prefixed result of the bounded interpreter. -/
def statusOutput (p : Program) (wordBound timeBound : Polynomial Nat)
    (x : List Nat) : List Symbol :=
  let d := Mathproof.Problem18P36ClockedRAMSemantics20261004.simulationAfterFuel
    p wordBound timeBound x
  (if d.l.isNone then .one else .zero) :: d.stk .output

/-- One totalized interpreter tick grows each stack by at most the fixed
program-wide push bound. -/
theorem totalStep_stack_length_le
    (p : Program) (wordBound : Polynomial Nat)
    (c : TM2.Cfg WrapperAlphabet (InnerLabel p wordBound)
      (WrapperState (programArgumentBound p))) (stack : WrapperStack) :
    ((totalStep (TM2.step
      (combinedProgram p (programArgumentBound p) le_rfl wordBound)) c).stk
        stack).length ≤
      (c.stk stack).length +
        programPushBound
          (combinedProgram p (programArgumentBound p) le_rfl wordBound) := by
  classical
  unfold totalStep
  cases h : TM2.step
      (combinedProgram p (programArgumentBound p) le_rfl wordBound) c with
  | none => simp
  | some d =>
      simpa [h] using step_stack_length_le
        (combinedProgram p (programArgumentBound p) le_rfl wordBound)
        c d h stack

theorem totalIterate_stack_length_le
    (p : Program) (wordBound : Polynomial Nat) (n : Nat)
    (c : TM2.Cfg WrapperAlphabet (InnerLabel p wordBound)
      (WrapperState (programArgumentBound p))) (stack : WrapperStack) :
    ((((totalStep (TM2.step
      (combinedProgram p (programArgumentBound p) le_rfl wordBound)))^[n]) c).stk
        stack).length ≤
      (c.stk stack).length + n *
        programPushBound
          (combinedProgram p (programArgumentBound p) le_rfl wordBound) := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply, add_one_mul]
      exact (ih _).trans (by
        have h := totalStep_stack_length_le p wordBound c stack
        omega)

 theorem innerStart_stack_length_le
    (p : Program) (wordBound : Polynomial Nat) (x : List Nat)
    (stack : WrapperStack) :
    ((innerStart p wordBound (encode x)).stk stack).length ≤ bitSize x := by
  cases stack with
  | input => simp [innerStart, ramSimulationTM, Turing.initList, bitSize]
  | output => simp [innerStart, ramSimulationTM, Turing.initList]
  | core stack =>
      cases stack <;> simp [innerStart, ramSimulationTM, Turing.initList]

/-- Coarse but explicit sanitation-cost bound after an arbitrary truncated
clocked run. -/
theorem status_cleanupCost_le
    (p : Program) (wordBound : Polynomial Nat) (x : List Nat) (fuel : Nat) :
    let d := (totalStep (TM2.step
      (combinedProgram p (programArgumentBound p) le_rfl wordBound)))^[fuel]
        (innerStart p wordBound (encode x))
    cleanupTotalCost (statusTapes d.stk d.l.isNone) ≤
      26 * (bitSize x + fuel *
        programPushBound
          (combinedProgram p (programArgumentBound p) le_rfl wordBound)) + 13 := by
  intro d
  have bound (stack : WrapperStack) :
      (d.stk stack).length ≤ bitSize x + fuel *
        programPushBound
          (combinedProgram p (programArgumentBound p) le_rfl wordBound) :=
    (totalIterate_stack_length_le p wordBound fuel
      (innerStart p wordBound (encode x)) stack).trans
      (Nat.add_le_add_right (innerStart_stack_length_le p wordBound x stack) _)
  have hinput := bound .input
  have hacc := bound (.core .accumulator)
  have hmem := bound (.core .memory)
  have hcin := bound (.core .input)
  have hcout := bound (.core .output)
  have h0 := bound (.core .work0)
  have h1 := bound (.core .work1)
  have h2 := bound (.core .work2)
  have h3 := bound (.core .work3)
  have h4 := bound (.core .work4)
  have h5 := bound (.core .work5)
  have h6 := bound (.core .work6)
  have h7 := bound (.core .work7)
  rw [cleanupTotalCost_statusTapes]
  unfold cleanupTotalCost
  omega

/-- Polynomial majorant for stage B, evaluated at the physical tagged-input
length. -/
noncomputable def taggedTimePolynomial
    (p : Program) (wordBound timeBound : Polynomial Nat) : Polynomial Nat :=
  let q := clockPolynomial p wordBound timeBound
  let pushes := programPushBound
    (combinedProgram p (programArgumentBound p) le_rfl wordBound)
  C 26 * X + C (3 + 26 * pushes) * polynomialSimpleMajorant q + C 30

theorem tagged_haltList (p : Program) (wordBound : Polynomial Nat)
    (tapes : (k : WrapperStack) → List (WrapperAlphabet k)) :
    Turing.haltList (machine p wordBound) (tapes .output) =
      mapLabelCfg (embedCleanup (p := p) (wordBound := wordBound))
        (Mathproof.Problem18P36ClockCleanup20261004.cfg
          (⟨none, default, cleanedStacks tapes⟩ :
            TM2.Cfg WrapperAlphabet CleanupLabel
              (WrapperState (programArgumentBound p)))) := by
  simp only [Turing.haltList, machine, mapLabelCfg,
    Mathproof.Problem18P36ClockCleanup20261004.cfg, Option.map_none]
  congr 1
  funext k
  rcases k with k | b
  · cases k <;> simp [stackFn, cleanedStacks] <;> rfl
  · cases b <;> simp [stackFn] <;> rfl

theorem tagged_initList_map_refl (p : Program) (wordBound : Polynomial Nat)
    (input : List Symbol) :
    Turing.initList (machine p wordBound)
        (List.map (Equiv.refl Symbol).invFun input) =
      Turing.initList (machine p wordBound) input :=
  congrArg _ (Mathproof.Problem18P36ClockTagEmitter20261004.map_refl_invFun input)

theorem tagged_haltList_map_refl (p : Program) (wordBound : Polynomial Nat)
    (out : List Symbol) :
    Turing.haltList (machine p wordBound)
        (List.map (Equiv.refl Symbol).invFun out) =
      Turing.haltList (machine p wordBound) out :=
  congrArg _ (Mathproof.Problem18P36ClockTagEmitter20261004.map_refl_invFun out)

/-- Exact full second-stage run on a well-tagged producer output. -/
theorem tagged_total_run (fuel : Nat) (raw : List Symbol) :
    let c := innerStart p wordBound raw
    let d := (totalStep (TM2.step
      (combinedProgram p (programArgumentBound p) le_rfl wordBound)))^[fuel] c
    let tapes := statusTapes d.stk d.l.isNone
    ((fun o => o.bind (TM2.step (program p wordBound)))^[
        (fuel + 1) + (2*fuel + 2) + 1 + (cleanupTotalCost tapes + 1)])
        (some (start p wordBound
          (List.replicate fuel .one ++ .separator :: raw))) =
      some (Turing.haltList (machine p wordBound) (tapes .output)) := by
  intro c d tapes
  have hparse := parse_tagged_run p wordBound fuel raw
  have hclock := outer_prefix_execution p wordBound c fuel
  have hpublish :
      ((fun o => o.bind (TM2.step (program p wordBound)))^[1])
        (some (mapLabelCfg embedClock
          (phaseCfg WrapperAlphabet d.var d.stk (.exit d.l.isNone) [] []))) =
      some (cleanupStart p wordBound d.var d.stk d.l.isNone) :=
    publish_to_cleanup_step p wordBound d.var d.stk d.l.isNone
  have hclean₀ := Mathproof.Problem18P36ClockCleanup20261004.cleanup_run
    (N := programArgumentBound p) d.var tapes
  have hclean :
      ((fun o => o.bind (TM2.step (program p wordBound)))^[
          cleanupTotalCost tapes + 1])
        (some (cleanupStart p wordBound d.var d.stk d.l.isNone)) =
      some (mapLabelCfg (embedCleanup (p := p) (wordBound := wordBound))
        (Mathproof.Problem18P36ClockCleanup20261004.cfg
          ⟨none, default, cleanedStacks tapes⟩)) := by
    rw [cleanupStart, outer_cleanup_lift]
    exact congrArg (Option.map (mapLabelCfg
      (embedCleanup (p := p) (wordBound := wordBound)))) hclean₀
  have h := chain_iterations _ hparse hclock
  have h := chain_iterations _ h hpublish
  have h := chain_iterations _ h hclean
  rw [tagged_haltList p wordBound tapes]
  exact h

theorem taggedFormula_le_time
    (p : Program) (wordBound timeBound : Polynomial Nat) (x : List Nat) :
    let fuel := clockTokenCount p wordBound timeBound x
    let d := Mathproof.Problem18P36ClockedRAMSemantics20261004.simulationAfterFuel
      p wordBound timeBound x
    let tapes := statusTapes d.stk d.l.isNone
    (fuel + 1) + (2*fuel + 2) + 1 + (cleanupTotalCost tapes + 1) ≤
      (taggedTimePolynomial p wordBound timeBound).eval
        (taggedInput p wordBound timeBound x).length := by
  intro fuel d tapes
  have hcleanup : cleanupTotalCost tapes ≤
      26 * (bitSize x + fuel * programPushBound
        (combinedProgram p (programArgumentBound p) le_rfl wordBound)) + 13 :=
    status_cleanupCost_le p wordBound x fuel
  have hlen : bitSize x ≤ (taggedInput p wordBound timeBound x).length := by
    simp only [taggedInput, bitSize, List.length_append, List.length_replicate,
      List.length_cons]
    omega
  have hmono := polynomial_eval_mono
    (polynomialSimpleMajorant (clockPolynomial p wordBound timeBound)) hlen
  have hf : fuel =
      (polynomialSimpleMajorant (clockPolynomial p wordBound timeBound)).eval
        (bitSize x) := rfl
  rw [← hf] at hmono
  simp only [taggedTimePolynomial, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  generalize programPushBound
    (combinedProgram p (programArgumentBound p) le_rfl wordBound) = P
    at hcleanup ⊢
  generalize (polynomialSimpleMajorant
    (clockPolynomial p wordBound timeBound)).eval
      (taggedInput p wordBound timeBound x).length = M at hmono ⊢
  generalize (taggedInput p wordBound timeBound x).length = L at hlen ⊢
  have hP : fuel * P ≤ M * P := Nat.mul_le_mul_right P hmono
  have hexp : (3 + 26 * P) * M = 3 * M + 26 * (M * P) := by ring
  omega

/-- Concrete total stage-B polynomial-time machine on the producer encoding. -/
noncomputable def taggedMachine
    (p : Program) (wordBound timeBound : Polynomial Nat) :
    TM2ComputableInPolyTime
      (taggedInput p wordBound timeBound) id
      (statusOutput p wordBound timeBound) where
  tm := machine p wordBound
  inputAlphabet := Equiv.refl Symbol
  outputAlphabet := Equiv.refl Symbol
  time := taggedTimePolynomial p wordBound timeBound
  outputsFun := by
    intro x
    refine ⟨⟨_, ?_⟩, taggedFormula_le_time p wordBound timeBound x⟩
    have hrun := tagged_total_run p wordBound
      (clockTokenCount p wordBound timeBound x) (encode x)
    dsimp only at hrun
    rw [statusTapes_output, start] at hrun
    rw [← tagged_initList_map_refl, ← tagged_haltList_map_refl] at hrun
    exact hrun

/-- Final generic clocked controller before the external parser/dispatcher:
producer, flagged simulator, and total status decoder. -/
noncomputable def clockedMachine
    (p : Program) (wordBound timeBound : Polynomial Nat) :
    TM2ComputableInPolyTime encode BitstringEncoding.bitEncode
      (Mathproof.Problem18P36ClockedRAMSemantics20261004.clockedDecision
        p wordBound timeBound) :=
  let first := TMComposition.computableInPolyTime
    (Mathproof.Problem18P36ClockTagEmitter20261004.emitterMachine
      p wordBound timeBound)
    (taggedMachine p wordBound timeBound)
  let second := TMComposition.computableInPolyTime first
    Mathproof.Problem18P36TotalAnswerCodec20261004.statusDecoderMachine
  { toTM2ComputableAux := second.toTM2ComputableAux
    time := second.time
    outputsFun := by
      intro x
      have hdecode :
          Mathproof.Problem18FiniteTransducer20261001.run
              Mathproof.Problem18P36TotalAnswerCodec20261004.statusDecoder .status
              (statusOutput p wordBound timeBound x) =
            BitstringEncoding.bitEncode
              (Mathproof.Problem18P36ClockedRAMSemantics20261004.clockedDecision
                p wordBound timeBound x) :=
        Mathproof.Problem18P36ClockedRAMSemantics20261004.status_decode_clockedDecision
          p wordBound timeBound x
      have h := second.outputsFun x
      try simp only [Function.comp_apply, id_eq] at h
      rw [hdecode] at h
      exact h }
end

end Mathproof.Problem18P36TaggedClockMachine20261004
end

-- Module 1522/1686: Mathproof.Meta.Problem18P36Closure20261004
section
/-!
# P36 concrete closure

This is the final dependency-free assembly of the literal routed IMP program,
its clocked total Turing-machine implementation, and the unchanged encoded
source-refinement root.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mathproof.Problem18P36Closure20261004

open Mathproof.Problem18P36ClockedRefinementAssembly20261004

/-- The concrete routed controller and its operational clock machine discharge
P36 for every cutoff required by the unchanged root. -/
theorem close :
    ∀ B : Nat, 8 ≤ B →
      ∃ recognize : List Bool → Bool,
        ComplexityTheory.IsPolyTime recognize ∧
        Mathproof.Problem18EncodedDensityClosure20261001.EncodedRefines
          B recognize := by
  intro B _hB
  exact close_one_from_source_assembly B
    (Mathproof.Problem18P36SourceAssembly20261004.sourceAssemblyClosed B)
    (fun p wordBound timeBound =>
      ⟨Mathproof.Problem18P36TaggedClockMachine20261004.clockedMachine
        p wordBound timeBound⟩)

end Mathproof.Problem18P36Closure20261004
end

-- Module 1523/1686: Mathproof.Meta.Problem18P38Closure20261004
section
/-! # P38 closure -/

set_option autoImplicit false

namespace Mathproof.Problem18P38Closure20261004

open Mathproof.Problem18P38Frozen20261004

theorem close : P38 := by
  obtain ⟨Bmin, hB, hc0, hC, h⟩ :=
    Mathproof.Problem18EncodedDensityClosure20261001.encoded_source_conclusions
  exact ⟨Bmin, _, _, hB, hc0, hC, h⟩

end Mathproof.Problem18P38Closure20261004
end

-- Module 1524/1686: Mathproof.Meta.Problem18P40Assembly20261004
section
/-!
# P40 root assembly

The unchanged frozen `AllFormatRoot` from the closed P36 recognizer, the closed
P38 source conclusions, and the frozen P37 machine. The only remaining hypothesis
is `P37` itself.
-/

set_option autoImplicit false

namespace Mathproof.Problem18P40Assembly20261004

open Mathproof.Problem18AllFormatRoot20260930

def P40 : Prop := AllFormatRoot

theorem p40_of_p37 (h37 : Mathproof.Problem18P37Frozen20261004.P37) : P40 := by
  obtain ⟨B₀, c₀, C, hB₀, hc₀, hC, hsrc⟩ := Mathproof.Problem18P38Closure20261004.close
  obtain ⟨recognize, hpoly, href⟩ := Mathproof.Problem18P36Closure20261004.close B₀ hB₀
  obtain ⟨M, tc, te, _, hM⟩ := h37 B₀ hB₀
  refine ⟨recognize, M, c₀, C, B₀, tc, te, hc₀, hC, by omega, hpoly, ?_⟩
  intro K _ _
  refine ⟨Mathproof.Problem18FieldPresentation20260930.exists_fieldPresentation K, ?_⟩
  intro F u q a b c hv ha hb hc
  obtain ⟨hinv, hden, hfail, hsmall⟩ := hsrc B₀ le_rfl recognize href K F u q a b c hv ha hb hc
  exact ⟨hinv, hden, hfail, hsmall, hM recognize href K F u q a b c hv ha hb hc⟩

end Mathproof.Problem18P40Assembly20261004
end

-- Module 1525/1686: Mathproof.Meta.Problem18P37LeadAudit20261004
section
theorem root_of_branchPrograms (br : Mathproof.Problem18P37BranchSlots20261004.BranchPrograms) : Mathproof.Problem18AllFormatRoot20260930.AllFormatRoot :=
  Mathproof.Problem18P40Assembly20261004.p40_of_p37 (Mathproof.Problem18P37Assembly20261004.p37_of_branchPrograms br)
end

-- Module 1534/1686: Mathproof.Meta.Problem18PairLargeInter20261004
section
/-!
# PAIR-LARGE: the intertwiner stage

Fresh native memory, both generator families loaded from the bank into the
dense-intertwiner input slots, then the uniform certified
`Problem18IMPDenseIntertwiner20261002.program`.  Its decoded kernel witness is
exactly `intertwiner S T`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Mathproof.Problem18PairLargeInter20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18PairLargeWords20261004 Mathproof.Problem18PairLargeBank20261004
open Mathproof.Problem18PairLargeStage20261004 Mathproof.Problem18PairLargeExpr20261004

/-! ## Flattened generator families -/

section Flat
variable {K : Type} [Field K]

def flat3 {m n : Nat} (S : Fin m → Matrix (Fin n) (Fin n) K) (i : Nat) : K :=
  if h : i < m * (n * n) then
    have hn : 0 < n * n := by
      rcases Nat.eq_zero_or_pos (n * n) with h0 | h0
      · rw [h0, Nat.mul_zero] at h; omega
      · exact h0
    have hn1 : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; simp at hn
      · exact h0
    S ⟨i / (n * n), (Nat.div_lt_iff_lt_mul hn).mpr h⟩
      ⟨i % (n * n) / n, (Nat.div_lt_iff_lt_mul hn1).mpr (Nat.mod_lt _ hn)⟩
      ⟨i % n, Nat.mod_lt _ hn1⟩
  else 0

theorem flat3_apply {m n : Nat} (S : Fin m → Matrix (Fin n) (Fin n) K)
    (j : Fin m) (a b : Fin n) :
    flat3 S (j.val * (n * n) + a.val * n + b.val) = S j a b := by
  have hb := b.isLt
  have ha := a.isLt
  have hj := j.isLt
  have hn1 : 0 < n := by omega
  have hab : a.val * n + b.val < n * n := by nlinarith
  have hlt : j.val * (n * n) + a.val * n + b.val < m * (n * n) := by nlinarith
  unfold flat3
  rw [dif_pos hlt]
  have h1 : (j.val * (n * n) + a.val * n + b.val) / (n * n) = j.val := by
    rw [Nat.add_assoc, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity),
      Nat.div_eq_of_lt hab, Nat.zero_add]
  have h2 : (j.val * (n * n) + a.val * n + b.val) % (n * n) = a.val * n + b.val := by
    rw [Nat.add_assoc, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hab]
  have h3 : (a.val * n + b.val) / n = a.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn1, Nat.div_eq_of_lt hb, Nat.zero_add]
  have h4 : (j.val * (n * n) + a.val * n + b.val) % n = b.val := by
    rw [Nat.add_comm, ← Nat.add_assoc, show b.val + j.val * (n * n) = b.val + (j.val * n) * n by ring,
      Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  simp only [h1, h2, h3, h4]

end Flat

/-! ## Native memory as a slot workspace -/

section Slots
variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

theorem slots_of_valid {W Sn : Nat} {σ : Env} {WS : String} (hv : ValidMemory F W σ)
    (hlen : (σ.arrs canonical.mem).length = F.e + 1 + Sn * F.e)
    (hws : σ.vars WS = F.e + 1) (hmod : σ.vars canonical.modBase = 0)
    (hscr : 16 * (F.e + 1) ≤ (σ.arrs canonical.scratch).length)
    (hexp : σ.vars canonical.exp < W) (hSn : Sn < W) (hwsr : WS ∉ regNames canonical) :
    Slots F canonical WS Sn W σ where
  base := {
    names := canonical_valid
    degree := hv.degree
    prime := hv.prime
    arithmetic_word := hv.arithmetic_word
    inverse_word := hv.inverse_word
    memory_word := hv.memory_word
    scratch_word := hv.scratch_word
    scratch_fit := hscr
    modulus_fit := by rw [hmod, hlen]; omega
    modulus_value := by
      intro i
      have := hv.modulus_value i
      unfold Problem18IMPFieldMultiplication20261001.sourceCoeff at this
      exact this
    exp_word := hexp
    priv := by decide }
  ws_reg := hwsr
  fit := by rw [hws, hlen] <;> omega
  modulus_apart := Or.inl (by rw [hmod, hws]; omega)
  canon := by
    intro s hs t
    simp only [slice]
    apply hv.coefficients
    rw [hlen, hws]
    have ht := t.isLt
    have := Nat.mul_le_mul_right F.e (Nat.succ_le_of_lt hs)
    rw [Nat.succ_mul] at this
    omega
  slots_word := hSn

end Slots

/-! ## The stage program -/

noncomputable section

def iN : String := "P18.pair.int.n"
def iM : String := "P18.pair.int.m"
def iS : String := "P18.pair.int.sOff"
def iT : String := "P18.pair.int.tOff"
def rSb : String := "P18.pair.int.sb"
def rTb : String := "P18.pair.int.tb"

def physE (s : Expr) : Expr :=
  .add (.add (.var canonical.e) (.lit 1)) (.mul s (.var canonical.e))

def famWords : Expr :=
  .mul (.var canonical.e) (.mul (.var iM) (.mul (.var iN) (.var iN)))

def interCore : Com :=
  .seq reset <|
  .seq (copyBlock bank canonical.mem (.var iS) (physE (.var rSb)) famWords) <|
  .seq (copyBlock bank canonical.mem (.var iT) (physE (.var rTb)) famWords) <|
  .seq (.assign canonical.exp (.lit 1)) <|
  .seq (.assign Problem18IMPIntertwinerScan20261001.q.WS
      (.add (.var canonical.e) (.lit 1))) <|
  .seq (.assign Problem18IMPDenseIntertwiner20261002.w.n (.var iN)) <|
  .seq (.assign Problem18IMPDenseIntertwiner20261002.w.m (.var iM)) <|
  .seq (.assign Problem18IMPDenseIntertwiner20261002.w.sB (.var rSb)) <|
  .seq (.assign Problem18IMPDenseIntertwiner20261002.w.tB (.var rTb)) <|
    Problem18IMPDenseIntertwiner20261002.program

/-- Registers owned by the pair program outside the copy loop. -/
def pairRegs : List String :=
  [iN, iM, iS, iT, rSb, rTb, memTail,
   "P18.pair.S", "P18.pair.cw", "P18.pair.A", "P18.pair.B", "P18.pair.C",
   "P18.pair.N", "P18.pair.slotK", "P18.pair.acc", "P18.pair.bit", "P18.pair.card2",
   "P18.pair.o0", "P18.pair.o1", "P18.pair.o2", "P18.pair.o3", "P18.pair.o4",
   "u", "q", "a", "b", "c"]

theorem program_keeps : ∀ x ∈ pairRegs ++ [canonical.e, canonical.p, canonical.modBase],
    x ∉ scalarWrites Problem18IMPDenseIntertwiner20261002.program := by decide

theorem program_keeps_ws : Problem18IMPIntertwinerScan20261001.q.WS ∉
    scalarWrites Problem18IMPDenseIntertwiner20261002.program := by decide

theorem pairRegs_not_wc : ∀ x ∈ pairRegs, x ∉ wcRegs := by decide

section Run
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

def interCost (Sn n m : Nat) : Nat :=
  20 * (1 + Sn * F.e) + 14 + 2 * (20 * (F.e * (m * (n * n))) + 40) + 60 +
    Problem18IMPDenseIntertwiner20261002.budget F n m

theorem decode_zero_words {w : Fin F.e → Nat} (h : ∀ t, w t = 0) : decode F w = 0 := by
  simp [decode, h]

theorem clean_var (x : String) (hx : x ∉ wcRegs) : Clean (.var x) := by
  simp only [wcRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
  exact ⟨fun h => hx.2.1 h, fun h => hx.2.2.1 h, fun h => hx.2.2.2 h⟩

theorem physE_eval {W Sn s : Nat} {σ : Env} {x : String} (he : σ.vars canonical.e = F.e)
    (hx : σ.vars x = s) (hs : s < Sn) (hW : F.e + 1 + Sn * F.e < W) :
    (physE (.var x)).evalB W σ = some (F.e + 1 + s * F.e) := by
  have hsW : s * F.e ≤ Sn * F.e := Nat.mul_le_mul_right _ (le_of_lt hs)
  have hsW' : s < W := by
    have : s ≤ s * F.e := Nat.le_mul_of_pos_right _ F.degree_pos
    omega
  have ee : (Expr.var canonical.e).evalB W σ = some F.e := by
    rw [← he]; exact evalB_var (by rw [he]; omega)
  have ex : (Expr.var x).evalB W σ = some s := by
    rw [← hx]; exact evalB_var (by rw [hx]; exact hsW')
  have e1 := evalB_bin (op := Bop.add) ee (evalB_lit (n := 1) (σ := σ) (by omega))
    (by show F.e + 1 < W; omega)
  have e2 := evalB_bin (op := Bop.mul) ex ee (by show s * F.e < W; omega)
  exact evalB_bin (op := Bop.add) e1 e2 (by show F.e + 1 + s * F.e < W; omega)

theorem program_keeps_bank : bank ∉ arrayWrites Problem18IMPDenseIntertwiner20261002.program := by
  decide

theorem setup_not_pair : ∀ x ∈ pairRegs, x ∉ [canonical.exp, Problem18IMPIntertwinerScan20261001.q.WS,
    Problem18IMPDenseIntertwiner20261002.w.n, Problem18IMPDenseIntertwiner20261002.w.m,
    Problem18IMPDenseIntertwiner20261002.w.sB, Problem18IMPDenseIntertwiner20261002.w.tB] := by
  decide

theorem clean_physE (x : String) (hx : x ∉ wcRegs) : Clean (physE (.var x)) := by
  simp only [wcRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
  obtain ⟨_, h1, h2, h3⟩ := hx
  simp only [Clean, physE, NoVar]
  refine ⟨⟨⟨?_, trivial⟩, ?_, ?_⟩, ⟨⟨?_, trivial⟩, ?_, ?_⟩, ⟨⟨?_, trivial⟩, ?_, ?_⟩⟩ <;>
    first | decide | assumption

theorem clean_famWords : Clean famWords := by
  simp only [Clean, famWords, NoVar]; decide

theorem slice_congr_frame {σ τ : Env} {base lo hi : Nat}
    (h : ∀ j, (j < lo ∨ hi ≤ j) → (τ.arrs canonical.mem).getD j 0 = (σ.arrs canonical.mem).getD j 0)
    (hd : base + F.e ≤ lo ∨ hi ≤ base) :
    slice F τ canonical base = slice F σ canonical base := by
  funext t
  have ht := t.isLt
  apply h
  rcases hd with hd | hd
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

theorem inter_run {W Sn bankLen n m so tO sb tb : Nat} {σ : Env}
    (hG : Glob F W Sn bankLen σ) (htail : σ.vars memTail = 1 + Sn * F.e)
    (hn : σ.vars iN = n) (hm : σ.vars iM = m) (hso : σ.vars iS = so) (hto : σ.vars iT = tO)
    (hsb : σ.vars rSb = sb) (htb : σ.vars rTb = tb)
    (S T : Fin m → Matrix (Fin n) (Fin n) K)
    (hSv : Vals F bank σ so (m * (n * n)) (flat3 S))
    (hTv : Vals F bank σ tO (m * (n * n)) (flat3 T))
    (hsoL : so + F.e * (m * (n * n)) ≤ bankLen) (htoL : tO + F.e * (m * (n * n)) ≤ bankLen)
    (hn1 : 1 ≤ n) (hm1 : 1 ≤ m) (hs3 : 3 ≤ sb)
    (hsS : sb + m * (n * n) ≤ tb) (htS : tb + m * (n * n) ≤ Sn)
    (hbS : 5 + n * n * (m * (n * n)) ≤ sb)
    (hcap : (n * n + 1) *
      Problem18IMPIntertwinerScan20261001.blockSize (m * (n * n)) (n * n) ≤ Sn)
    (hSnW : Sn < W) :
    ∃ τ, Run W interCore σ τ (interCost F Sn n m) ∧ Glob F W Sn bankLen τ ∧
      Slots F canonical Problem18IMPIntertwinerScan20261001.q.WS Sn W τ ∧
      τ.vars Problem18IMPIntertwinerScan20261001.q.WS = F.e + 1 ∧
      (Problem18IMPKernelWitness20261001.decoded F (m * (n * n)) (n * n) τ).map
        Problem18EliminationWords20260929.encoding.symm =
        Problem18ExecutableIntertwiner20261001.intertwiner S T ∧
      τ.arrs bank = σ.arrs bank ∧ (∀ x ∈ pairRegs, τ.vars x = σ.vars x) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have he := F.degree_pos
  have hlenW := hG.mem_word
  have hlen := hG.mem_len
  have hbW := hG.bank_word
  have hnn1 : 1 ≤ n * n := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hmn1 : 1 ≤ m * (n * n) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hSnE : Sn ≤ Sn * F.e := Nat.le_mul_of_pos_right _ he
  have hfamE : F.e * (m * (n * n)) ≤ Sn * F.e := by
    rw [Nat.mul_comm F.e]; exact Nat.mul_le_mul_right _ (by omega)
  -- reset
  obtain ⟨σ1, hr1, hG1, hV1, hz1, hv1, ha1, hi1, ho1⟩ := reset_run F hG htail
  have k1 : ∀ x ∈ pairRegs, σ1.vars x = σ.vars x := fun x hx => hv1 x (pairRegs_not_wc x hx)
  have he1 : σ1.vars canonical.e = F.e := hG1.e_reg
  have hb1 : σ1.arrs bank = σ.arrs bank := ha1 bank bank_ne_mem
  -- load S
  have hfw1 : famWords.evalB W σ1 = some (F.e * (m * (n * n))) := by
    have hev := evalB_mono (B := W) (σ := σ1) famWords
      (by simp only [famWords, Mono, evalN, Bop.apply, he1, k1 iN (by simp [pairRegs]),
            k1 iM (by simp [pairRegs]), hn, hm]
          exact ⟨trivial, ⟨trivial, ⟨trivial, trivial, hn1, hn1⟩, hm1, hnn1⟩, he, by
            nlinarith⟩)
      (by simp only [famWords, evalN, Bop.apply, he1, k1 iN (by simp [pairRegs]),
            k1 iM (by simp [pairRegs]), hn, hm]; omega)
    rw [hev]; simp only [famWords, evalN, Bop.apply, he1, k1 iN (by simp [pairRegs]),
      k1 iM (by simp [pairRegs]), hn, hm]
  have hs1 : (Expr.var iS).evalB W σ1 = some so := by
    rw [← hso, ← k1 iS (by simp [pairRegs])]
    exact evalB_var (by rw [k1 iS (by simp [pairRegs]), hso]; omega)
  have hd1 : (physE (.var rSb)).evalB W σ1 = some (F.e + 1 + sb * F.e) :=
    physE_eval F (Sn := Sn) he1 ((k1 rSb (by simp [pairRegs])).trans hsb) (by omega) (by omega)
  obtain ⟨σ2, hr2, hG2, hV2, hM2, hf2, hv2, ha2, hi2, ho2⟩ := load_run F hG1 hV1
    (clean_var iS (by decide)) (clean_physE rSb (by decide)) clean_famWords hs1 hd1 hfw1
    (vals_frame F hSv hb1) hsoL (by nlinarith)
    (by have := Nat.mul_le_mul_right F.e hsS; nlinarith)
  have k2 : ∀ x ∈ pairRegs, σ2.vars x = σ.vars x :=
    fun x hx => (hv2 x (pairRegs_not_wc x hx)).trans (k1 x hx)
  have he2 : σ2.vars canonical.e = F.e := hG2.e_reg
  have hb2 : σ2.arrs bank = σ.arrs bank := (ha2 bank bank_ne_mem).trans hb1
  -- load T
  have hfw2 : famWords.evalB W σ2 = some (F.e * (m * (n * n))) := by
    rw [← hfw1]
    apply evalB_congr famWords (by simp [famWords, NoGet])
    intro x hx
    simp only [famWords, reads, List.mem_append, List.mem_singleton] at hx
    rcases hx with h | (h | (h | h)) <;> subst h
    · rw [he2, he1]
    · rw [k2 iM (by simp [pairRegs]), k1 iM (by simp [pairRegs])]
    · rw [k2 iN (by simp [pairRegs]), k1 iN (by simp [pairRegs])]
    · rw [k2 iN (by simp [pairRegs]), k1 iN (by simp [pairRegs])]
  have ht2 : (Expr.var iT).evalB W σ2 = some tO := by
    rw [← hto, ← k2 iT (by simp [pairRegs])]
    exact evalB_var (by rw [k2 iT (by simp [pairRegs]), hto]; omega)
  have hd2 : (physE (.var rTb)).evalB W σ2 = some (F.e + 1 + tb * F.e) :=
    physE_eval F (Sn := Sn) he2 ((k2 rTb (by simp [pairRegs])).trans htb) (by omega) (by omega)
  obtain ⟨σ3, hr3, hG3, hV3, hM3, hf3, hv3, ha3, hi3, ho3⟩ := load_run F hG2 hV2
    (clean_var iT (by decide)) (clean_physE rTb (by decide)) clean_famWords ht2 hd2 hfw2
    (vals_frame F hTv hb2) htoL (by nlinarith)
    (by have := Nat.mul_le_mul_right F.e htS; nlinarith)
  have k3 : ∀ x ∈ pairRegs, σ3.vars x = σ.vars x :=
    fun x hx => (hv3 x (pairRegs_not_wc x hx)).trans (k2 x hx)
  have he3 : σ3.vars canonical.e = F.e := hG3.e_reg
  have hb3 : σ3.arrs bank = σ.arrs bank := (ha3 bank bank_ne_mem).trans hb2
  -- S survives the T load
  have hM2' : MemVals F σ3 (F.e + 1 + sb * F.e) (m * (n * n)) (flat3 S) := by
    intro i hi
    rw [slice_congr_frame F hf3 (Or.inl ?_)]
    · exact hM2 i hi
    · have := index_split (e := F.e) (t := 0) he hi
      have := Nat.mul_le_mul_right F.e hsS
      nlinarith
  -- register setup
  let σ4 := ((((((σ3.setVar canonical.exp 1).setVar Problem18IMPIntertwinerScan20261001.q.WS
    (F.e + 1)).setVar Problem18IMPDenseIntertwiner20261002.w.n n).setVar
    Problem18IMPDenseIntertwiner20261002.w.m m).setVar
    Problem18IMPDenseIntertwiner20261002.w.sB sb).setVar
    Problem18IMPDenseIntertwiner20261002.w.tB tb)
  have sv : ∀ (ρ : Env) (x y : String) (v : Nat), y ≠ x → (ρ.setVar x v).vars y = ρ.vars y :=
    fun ρ x y v h => by simp [Env.setVar, h]
  have ss : ∀ (ρ : Env) (x : String) (v : Nat), (ρ.setVar x v).vars x = v :=
    fun ρ x v => by simp [Env.setVar]
  have hWe : F.e + 1 < W := by omega
  let s1 := σ3.setVar canonical.exp 1
  let s2 := s1.setVar Problem18IMPIntertwinerScan20261001.q.WS (F.e + 1)
  let s3 := s2.setVar Problem18IMPDenseIntertwiner20261002.w.n n
  let s4 := s3.setVar Problem18IMPDenseIntertwiner20261002.w.m m
  let s5 := s4.setVar Problem18IMPDenseIntertwiner20261002.w.sB sb
  have r1 : Run W (.assign canonical.exp (.lit 1)) σ3 s1 2 :=
    Run.assign (evalB_lit (by omega))
  have es1 : s1.vars canonical.e = F.e := by rw [sv _ _ _ _ (by decide)]; exact he3
  have r2 : Run W (.assign Problem18IMPIntertwinerScan20261001.q.WS
      (.add (.var canonical.e) (.lit 1))) s1 s2 4 := by
    have := Run.assign (x := Problem18IMPIntertwinerScan20261001.q.WS) (σ := s1) (B := W)
      (evalB_bin (op := Bop.add) (evalB_var (σ := s1) (x := canonical.e) (by rw [es1]; omega))
        (evalB_lit (σ := s1) (n := 1) (by omega))
        (by show s1.vars canonical.e + 1 < W; rw [es1]; omega))
    simpa [es1, Expr.size] using this
  have hnW : n < W := by nlinarith
  have hmW : m < W := by nlinarith
  have vN : s2.vars iN = n := by
    rw [sv _ _ _ _ (by decide), sv _ _ _ _ (by decide), k3 iN (by simp [pairRegs]), hn]
  have r3 : Run W (.assign Problem18IMPDenseIntertwiner20261002.w.n (.var iN)) s2 s3 2 := by
    have := Run.assign (x := Problem18IMPDenseIntertwiner20261002.w.n) (σ := s2) (B := W)
      (evalB_var (σ := s2) (x := iN) (by rw [vN]; exact hnW))
    simpa [vN, Expr.size] using this
  have vM : s3.vars iM = m := by
    rw [sv _ _ _ _ (by decide), sv _ _ _ _ (by decide), sv _ _ _ _ (by decide),
      k3 iM (by simp [pairRegs]), hm]
  have r4 : Run W (.assign Problem18IMPDenseIntertwiner20261002.w.m (.var iM)) s3 s4 2 := by
    have := Run.assign (x := Problem18IMPDenseIntertwiner20261002.w.m) (σ := s3) (B := W)
      (evalB_var (σ := s3) (x := iM) (by rw [vM]; exact hmW))
    simpa [vM, Expr.size] using this
  have vS : s4.vars rSb = sb := by
    rw [sv _ _ _ _ (by decide), sv _ _ _ _ (by decide), sv _ _ _ _ (by decide),
      sv _ _ _ _ (by decide), k3 rSb (by simp [pairRegs]), hsb]
  have r5 : Run W (.assign Problem18IMPDenseIntertwiner20261002.w.sB (.var rSb)) s4 s5 2 := by
    have := Run.assign (x := Problem18IMPDenseIntertwiner20261002.w.sB) (σ := s4) (B := W)
      (evalB_var (σ := s4) (x := rSb) (by rw [vS]; omega))
    simpa [vS, Expr.size] using this
  have vT : s5.vars rTb = tb := by
    rw [sv _ _ _ _ (by decide), sv _ _ _ _ (by decide), sv _ _ _ _ (by decide),
      sv _ _ _ _ (by decide), sv _ _ _ _ (by decide), k3 rTb (by simp [pairRegs]), htb]
  have r6 : Run W (.assign Problem18IMPDenseIntertwiner20261002.w.tB (.var rTb)) s5 σ4 2 := by
    have := Run.assign (x := Problem18IMPDenseIntertwiner20261002.w.tB) (σ := s5) (B := W)
      (evalB_var (σ := s5) (x := rTb) (by rw [vT]; omega))
    simpa [vT, Expr.size] using this
  have harr4 : σ4.arrs = σ3.arrs := rfl
  have hV4 : ValidMemory F W σ4 := by
    repeat (first
      | exact hV3
      | apply Problem18IMPMatrixDot20261001.validMemory_setVar F <;> try decide)
  have hws4 : σ4.vars Problem18IMPIntertwinerScan20261001.q.WS = F.e + 1 := by
    simp only [σ4, s5, s4, s3, s2]
    rw [sv _ _ _ _ (by decide), sv _ _ _ _ (by decide), sv _ _ _ _ (by decide),
      sv _ _ _ _ (by decide), ss]
  have hmod4 : σ4.vars canonical.modBase = 0 := by
    simp only [σ4, s5, s4, s3, s2, s1]
    rw [sv _ _ _ _ (by decide), sv _ _ _ _ (by decide), sv _ _ _ _ (by decide),
      sv _ _ _ _ (by decide), sv _ _ _ _ (by decide), sv _ _ _ _ (by decide)]
    exact hG3.mod_reg
  have hexp4 : σ4.vars canonical.exp = 1 := by
    simp only [σ4, s5, s4, s3, s2, s1]
    rw [sv _ _ _ _ (by decide), sv _ _ _ _ (by decide), sv _ _ _ _ (by decide),
      sv _ _ _ _ (by decide), sv _ _ _ _ (by decide), ss]
  have hS4 : Slots F canonical Problem18IMPIntertwinerScan20261001.q.WS Sn W σ4 :=
    slots_of_valid F hV4 (by rw [harr4]; exact hG3.mem_len) hws4 hmod4
      (by rw [harr4]; exact hG3.scratch_fit) (by rw [hexp4]; omega) hSnW (by decide)
  -- the zero slot
  have hz4 : val F canonical Problem18IMPIntertwinerScan20261001.q.WS σ4 0 = 0 := by
    unfold val
    rw [hws4]
    apply decode_zero_words
    intro t
    have ht := t.isLt
    simp only [slice, harr4]
    rw [hf3 _ (Or.inl (by nlinarith)), hf2 _ (Or.inl (by nlinarith))]
    exact hz1 _ (by omega)
  have hval4 : ∀ (base : Nat) (v : Nat → K),
      MemVals F σ3 (F.e + 1 + base * F.e) (m * (n * n)) v →
      ∀ i < m * (n * n),
        val F canonical Problem18IMPIntertwinerScan20261001.q.WS σ4 (base + i) = v i := by
    intro base v hM i hi
    unfold val
    rw [hws4, show F.e + 1 + (base + i) * F.e = F.e + 1 + base * F.e + F.e * i by ring]
    exact hM i hi
  have hidx : ∀ (j : Fin m) (a b : Fin n),
      j.val * (n * n) + a.val * n + b.val < m * (n * n) := by
    intro j a b
    have := j.isLt; have := a.isLt; have := b.isLt
    have h1 : a.val * n + b.val < n * n := by nlinarith
    nlinarith
  obtain ⟨τ, hrun, hSτ, hdec, hiτ, hoτ⟩ :=
    Problem18IMPDenseIntertwiner20261002.dense_intertwiner_run F hS4 hz4
      (by simp only [σ4, s5, s4]; rw [sv _ _ _ _ (by decide), sv _ _ _ _ (by decide), sv _ _ _ _ (by decide), ss])
      (by simp only [σ4, s5]; rw [sv _ _ _ _ (by decide), sv _ _ _ _ (by decide), ss])
      (by simp only [σ4]; rw [sv _ _ _ _ (by decide), ss])
      (ss _ _ _) hnW hmW (by nlinarith) hs3 (by omega) (by omega) htS hbS (by omega) hcap S T
      (by
        intro j a b
        rw [show sb + j.val * (n * n) + a.val * n + b.val =
          sb + (j.val * (n * n) + a.val * n + b.val) by ring]
        rw [hval4 sb (flat3 S) hM2' _ (hidx j a b), flat3_apply])
      (by
        intro j a b
        rw [show tb + j.val * (n * n) + a.val * n + b.val =
          tb + (j.val * (n * n) + a.val * n + b.val) by ring]
        rw [hval4 tb (flat3 T) hM3 _ (hidx j a b), flat3_apply])
  have hfr := run_frame hrun
  have kp : ∀ x ∈ pairRegs ++ [canonical.e, canonical.p, canonical.modBase],
      τ.vars x = σ4.vars x := fun x hx => hfr.1 x (program_keeps x hx)
  have k4 : ∀ x ∈ pairRegs, σ4.vars x = σ3.vars x := by
    intro x hx
    have hne := setup_not_pair x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hne
    simp only [σ4, s5, s4, s3, s2, s1]
    rw [sv _ _ _ _ hne.2.2.2.2.2, sv _ _ _ _ hne.2.2.2.2.1, sv _ _ _ _ hne.2.2.2.1,
      sv _ _ _ _ hne.2.2.1, sv _ _ _ _ hne.2.1, sv _ _ _ _ hne.1]
  have k4e : ∀ x ∈ [canonical.e, canonical.p, canonical.modBase], σ4.vars x = σ3.vars x := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;>
    · simp only [σ4, s5, s4, s3, s2, s1]
      rw [sv _ _ _ _ (by decide), sv _ _ _ _ (by decide), sv _ _ _ _ (by decide),
        sv _ _ _ _ (by decide), sv _ _ _ _ (by decide), sv _ _ _ _ (by decide)]
  have hGτ : Glob F W Sn bankLen τ := by
    apply Glob.transfer F hG3
    · rw [kp _ (by simp), k4e _ (by simp)]
    · rw [kp _ (by simp), k4e _ (by simp)]
    · rw [kp _ (by simp), k4e _ (by simp)]
    · intro i
      have h1 := hSτ.base.modulus_value i
      rw [kp _ (by simp), hmod4, Nat.zero_add] at h1
      rw [h1, hG3.modulus i]
    · intro arr; rw [hfr.2.2.1 arr, harr4]
  refine ⟨τ, ?_, hGτ, hSτ, ?_, hdec, ?_, ?_, hiτ.trans (hi3.trans (hi2.trans hi1)), hoτ.trans (ho3.trans (ho2.trans ho1))⟩
  · have hall := hr1.seq (hr2.seq (hr3.seq (r1.seq (r2.seq (r3.seq (r4.seq (r5.seq
      (r6.seq hrun))))))))
    apply hall.mono
    simp only [interCost, Expr.size, physE, famWords]
    omega
  · rw [hfr.1 _ program_keeps_ws, hws4]
  · rw [hfr.2.1 _ program_keeps_bank, harr4, hb3]
  · intro x hx
    rw [kp x (by simp [hx]), k4 x hx, k3 x hx]

end Run

end

end Mathproof.Problem18PairLargeInter20261004
end

-- Module 1535/1686: Mathproof.Meta.Problem18PairLargeGather20261004
section
/-!
# PAIR-LARGE: re-gathering a bank tensor into the P36 lane state

A tensor stored in the bank (as raw coordinate words) is copied to the
external gather array, the header dimension registers are set, and P36's
certified sorted gather (`gather_post`) produces the exact `PostGather` state
consumed by the P36 covariant-family lanes.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Mathproof.Problem18PairLargeGather20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Problem18OrthogonalAssembly Problem18TensorSorting20261001
open Mathproof.Problem18PairLargeWords20261004 Mathproof.Problem18PairLargeBank20261004
open Mathproof.Problem18PairLargeStage20261004 Mathproof.Problem18PairLargeExpr20261004
open Mathproof.Problem18PairLargeInter20261004
open Mathproof.Problem18P36LargeState20261004
open Mathproof.Problem18P36RoutedAssembly20261003

noncomputable section

abbrev gmem : String := Problem18IMPTensorGather20261002.memory
abbrev gtotal : String := Problem18IMPTensorGather20261002.total

theorem bank_ne_gmem : bank ≠ gmem := by decide
theorem gmem_ne_mem : gmem ≠ canonical.mem := by decide
theorem gmem_ne_scratch : gmem ≠ canonical.scratch := by decide

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

structure GStore (W gLen : Nat) (σ : Env) : Prop where
  len : (σ.arrs gmem).length = gLen
  word : gLen < W
  vals : ∀ x < gLen, (σ.arrs gmem).getD x 0 < F.p

/-- Raw coordinate words of a tensor at offset `off` of array `arr`. -/
def TensorAt (arr : String) (σ : Env) (off : Nat) {a b c : Nat} (Z : RectTensor a b c K) :
    Prop :=
  ∀ j < a * b * c * F.e, (σ.arrs arr).getD (off + j) 0 = (tensorCoordinates F Z).getD j 0

theorem valid_congr {W : Nat} {σ τ : Env} (h : ValidMemory F W σ)
    (he : τ.vars canonical.e = σ.vars canonical.e)
    (hp : τ.vars canonical.p = σ.vars canonical.p)
    (hm : τ.vars canonical.modBase = σ.vars canonical.modBase)
    (ham : τ.arrs canonical.mem = σ.arrs canonical.mem)
    (has : τ.arrs canonical.scratch = σ.arrs canonical.scratch) : ValidMemory F W τ := by
  refine ⟨?_, ?_, h.arithmetic_word, h.inverse_word, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [he]; exact h.degree
  · rw [hp]; exact h.prime
  · rw [ham]; exact h.memory_word
  · rw [has]; exact h.scratch_word
  · rw [has]; exact h.scratch_fit
  · rw [ham, hm]; exact h.modulus_fit
  · intro i
    have := h.modulus_value i
    simp only [Problem18IMPFieldMultiplication20261001.sourceCoeff] at this ⊢
    rw [ham, hm]; exact this
  · rw [ham]; exact h.coefficients

theorem coords_lt {a b c : Nat} (Z : RectTensor a b c K) :
    ∀ j, (tensorCoordinates F Z).getD j 0 < F.p := by
  intro j
  have hp : 0 < F.p := F.prime.pos
  rw [List.getD_eq_getElem?_getD]
  cases h : (tensorCoordinates F Z)[j]? with
  | none => simpa using hp
  | some v =>
    have hv : v ∈ tensorCoordinates F Z := List.mem_of_getElem? h
    simp only [tensorCoordinates, List.mem_flatMap, List.mem_map, List.mem_finRange,
      true_and] at hv
    obtain ⟨k, i, j, t, rfl⟩ := hv
    simpa using (F.coordinate _ t).isLt

def tensorWords (x y z : String) : Expr :=
  .mul (.mul (.mul (.var x) (.var y)) (.var z)) (.var canonical.e)

/-- Copy a bank tensor to the gather array, install its dimensions as the
header, and run P36's sorted gather. -/
def gatherStage (oZ x y z : String) : Com :=
  .seq reset <|
  .seq (copyBlock bank gmem (.var oZ) (.lit 0) (tensorWords x y z)) <|
  .seq (.assign "a" (.var x)) <|
  .seq (.assign "b" (.var y)) <|
  .seq (.assign "c" (.var z)) <|
  .seq (.assign gtotal (tensorWords "a" "b" "c")) <|
    sortedTensorProgram

def gatherCost (Sn a b c : Nat) : Nat :=
  20 * (1 + Sn * F.e) + 14 + (20 * (a * b * c * F.e) + 30) + 30 +
    (Mathproof.Problem18IMPAssignments20261002.cost (gatherBindings (sortOrder a b c)) + 12 +
      210 * (a * b * c * F.e + 1))

theorem sorted_keeps_bank : bank ∉ arrayWrites sortedTensorProgram := by decide
theorem sorted_keeps_gmem : gmem ∉ arrayWrites sortedTensorProgram := by decide

theorem clean_tensorWords (x y z : String) (hx : x ∉ wcRegs) (hy : y ∉ wcRegs) (hz : z ∉ wcRegs) :
    Clean (tensorWords x y z) := by
  simp only [wcRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hx hy hz
  obtain ⟨_, x1, x2, x3⟩ := hx
  obtain ⟨_, y1, y2, y3⟩ := hy
  obtain ⟨_, z1, z2, z3⟩ := hz
  simp only [Clean, tensorWords, Problem18ClaudeIMPSlots20261001.NoVar]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩ <;>
    first | decide | assumption

theorem tensorWords_eval {W : Nat} {σ : Env} {x y z : String} {a b c : Nat}
    (hx : σ.vars x = a) (hy : σ.vars y = b) (hz : σ.vars z = c) (he : σ.vars canonical.e = F.e)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hW : a * b * c * F.e < W) :
    (tensorWords x y z).evalB W σ = some (a * b * c * F.e) := by
  have h := evalB_mono (B := W) (σ := σ) (tensorWords x y z)
    (by simp only [tensorWords, Mono, evalN, Bop.apply, hx, hy, hz, he]
        have := F.degree_pos
        refine ⟨⟨⟨trivial, trivial, ha, hb⟩, trivial, Nat.mul_pos ha hb, hc⟩, trivial,
          Nat.mul_pos (Nat.mul_pos ha hb) hc, this⟩)
    (by simp only [tensorWords, evalN, Bop.apply, hx, hy, hz, he]; exact hW)
  rw [h]; simp only [tensorWords, evalN, Bop.apply, hx, hy, hz, he]

theorem gatherStage_run {W Sn bankLen gLen a0 b0 c0 oz : Nat} {u : Bool} {q : Nat} {σ : Env}
    (oZ x y z : String) (hG : Glob F W Sn bankLen σ) (htail : σ.vars memTail = 1 + Sn * F.e)
    (hGS : GStore F W gLen σ) (Z : RectTensor a0 b0 c0 K) (hT : TensorAt F bank σ oz Z)
    (hozL : oz + a0 * b0 * c0 * F.e ≤ bankLen)
    (hoz : σ.vars oZ = oz) (hx : σ.vars x = a0) (hy : σ.vars y = b0) (hz : σ.vars z = c0)
    (hgl : a0 * b0 * c0 * F.e ≤ gLen) (ha : 0 < a0) (hb : 0 < b0) (hc : 0 < c0)
    (hu : σ.vars "u" = u.toNat) (hq : σ.vars "q" = q) (hqW : q < W)
    (hfit : layoutEndN a0 b0 c0 ≤ Sn) (hSnW : Sn < W)
    (hnames : ∀ v ∈ [oZ, x, y, z], v ∉ wcRegs) (hya : y ≠ "a") (hza : z ≠ "a")
    (hzb : z ≠ "b") :
    ∃ τ, Run W (gatherStage oZ x y z) σ τ (gatherCost F Sn a0 b0 c0) ∧
      PostGather F W Sn (shape (sortOrder a0 b0 c0) a0 b0 c0).1
        (shape (sortOrder a0 b0 c0) a0 b0 c0).2.1 (shape (sortOrder a0 b0 c0) a0 b0 c0).2.2
        u q (tensorEquiv (sortOrder a0 b0 c0) Z) τ ∧
      Glob F W Sn bankLen τ ∧ GStore F W gLen τ ∧ τ.arrs bank = σ.arrs bank ∧
      (∀ v, v ∉ wcRegs → v ∉ ["a", "b", "c", gtotal] →
        v ∉ scalarWrites sortedTensorProgram → τ.vars v = σ.vars v) ∧
      τ.vars "a" = a0 ∧ τ.vars "b" = b0 ∧ τ.vars "c" = c0 ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have he := F.degree_pos
  have hpW : F.p < W := by
    have : F.p + 1 ≤ (F.p + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
    have := hG.arith; omega
  have hNW : a0 * b0 * c0 * F.e < W := by have := hGS.word; omega
  have hB2 : 1 < W := by have := hG.mem_word; have := hG.mem_len; omega
  obtain ⟨hn1, hn2, hn3, hn4⟩ : oZ ∉ wcRegs ∧ x ∉ wcRegs ∧ y ∉ wcRegs ∧ z ∉ wcRegs :=
    ⟨hnames _ (by simp), hnames _ (by simp), hnames _ (by simp), hnames _ (by simp)⟩
  -- reset
  obtain ⟨σ1, hr1, hG1, hV1, -, hv1, ha1, hi1, ho1⟩ := reset_run F hG htail
  have hb1 : σ1.arrs bank = σ.arrs bank := ha1 bank bank_ne_mem
  have hg1 : σ1.arrs gmem = σ.arrs gmem := ha1 gmem gmem_ne_mem
  -- copy to the gather array
  obtain ⟨σ2, hr2, hv2, ha2, hl2, hd2, hi2, ho2⟩ := copyBlock_run (B := W) bank gmem bank_ne_gmem
    σ1 (s := .var oZ) (d := .lit 0) (n := tensorWords x y z) (sv := oz) (dv := 0)
    (nv := a0 * b0 * c0 * F.e) (clean_var oZ hn1) ⟨trivial, trivial, trivial⟩
    (clean_tensorWords x y z hn2 hn3 hn4)
    (by rw [← hoz, ← hv1 oZ hn1]; exact evalB_var (by rw [hv1 oZ hn1, hoz]; have := hG.bank_word; omega))
    (evalB_lit (by omega))
    (tensorWords_eval F ((hv1 x hn2).trans hx) ((hv1 y hn3).trans hy) ((hv1 z hn4).trans hz)
      hG1.e_reg ha hb hc hNW)
    (by rw [hb1, hG.bank_len]; exact hozL) (by rw [hg1, hGS.len]; omega)
    (by rw [hb1, hG.bank_len]; exact hG.bank_word) (by rw [hg1, hGS.len]; exact hGS.word)
    (by
      intro j hj
      rw [hb1, hT j hj]
      exact lt_trans (coords_lt F Z j) hpW) hB2
  have hm2 : σ2.arrs canonical.mem = σ1.arrs canonical.mem := ha2 _ (Ne.symm gmem_ne_mem)
  have hs2 : σ2.arrs canonical.scratch = σ1.arrs canonical.scratch := ha2 _ (Ne.symm gmem_ne_scratch)
  have hb2 : σ2.arrs bank = σ.arrs bank := (ha2 bank bank_ne_gmem).trans hb1
  -- header assignments
  let s3 := σ2.setVar "a" a0
  let s4 := s3.setVar "b" b0
  let s5 := s4.setVar "c" c0
  let σ6 := s5.setVar gtotal (a0 * b0 * c0 * F.e)
  have sv : ∀ (ρ : Env) (x y : String) (v : Nat), y ≠ x → (ρ.setVar x v).vars y = ρ.vars y :=
    fun ρ x y v h => by simp [Env.setVar, h]
  have ss : ∀ (ρ : Env) (x : String) (v : Nat), (ρ.setVar x v).vars x = v :=
    fun ρ x v => by simp [Env.setVar]
  have x2 : σ2.vars x = a0 := (hv2 x hn2).trans ((hv1 x hn2).trans hx)
  have y2 : σ2.vars y = b0 := (hv2 y hn3).trans ((hv1 y hn3).trans hy)
  have z2 : σ2.vars z = c0 := (hv2 z hn4).trans ((hv1 z hn4).trans hz)
  have haW : a0 < W := lt_of_le_of_lt (by
    have : a0 ≤ a0 * b0 := Nat.le_mul_of_pos_right _ hb
    have : a0 * b0 ≤ a0 * b0 * c0 := Nat.le_mul_of_pos_right _ hc
    have : a0 * b0 * c0 ≤ a0 * b0 * c0 * F.e := Nat.le_mul_of_pos_right _ he
    omega) hNW
  have hbW : b0 < W := lt_of_le_of_lt (by
    have : b0 ≤ a0 * b0 := Nat.le_mul_of_pos_left _ ha
    have : a0 * b0 ≤ a0 * b0 * c0 := Nat.le_mul_of_pos_right _ hc
    have : a0 * b0 * c0 ≤ a0 * b0 * c0 * F.e := Nat.le_mul_of_pos_right _ he
    omega) hNW
  have hcW : c0 < W := lt_of_le_of_lt (by
    have : c0 ≤ a0 * b0 * c0 := Nat.le_mul_of_pos_left _ (Nat.mul_pos ha hb)
    have : a0 * b0 * c0 ≤ a0 * b0 * c0 * F.e := Nat.le_mul_of_pos_right _ he
    omega) hNW
  have r3 : Run W (.assign "a" (.var x)) σ2 s3 2 := by
    have := Run.assign (x := "a") (σ := σ2) (B := W) (evalB_var (σ := σ2) (x := x) (by rw [x2]; exact haW))
    simpa [x2, Expr.size] using this
  have r4 : Run W (.assign "b" (.var y)) s3 s4 2 := by
    have hy3 : s3.vars y = b0 := by rw [sv _ _ _ _ hya, y2]
    have := Run.assign (x := "b") (σ := s3) (B := W) (evalB_var (σ := s3) (x := y) (by rw [hy3]; exact hbW))
    simpa [hy3, Expr.size] using this
  have r5 : Run W (.assign "c" (.var z)) s4 s5 2 := by
    have hz4 : s4.vars z = c0 := by rw [sv _ _ _ _ hzb, sv _ _ _ _ hza, z2]
    have := Run.assign (x := "c") (σ := s4) (B := W) (evalB_var (σ := s4) (x := z) (by rw [hz4]; exact hcW))
    simpa [hz4, Expr.size] using this
  have e5 : s5.vars canonical.e = F.e := by
    rw [sv _ _ _ _ (by decide), sv _ _ _ _ (by decide), sv _ _ _ _ (by decide),
      hv2 _ (by decide), hG1.e_reg]
  have r6 : Run W (.assign gtotal (tensorWords "a" "b" "c")) s5 σ6
      (1 + (tensorWords "a" "b" "c").size) := Run.assign
    (tensorWords_eval F (by rw [sv _ _ _ _ (by decide), sv _ _ _ _ (by decide), ss])
      (by rw [sv _ _ _ _ (by decide), ss]) (ss _ _ _) e5 ha hb hc hNW)
  have k6 : ∀ v, v ∉ ["a", "b", "c", gtotal] → σ6.vars v = σ2.vars v := by
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hv
    rw [sv _ _ _ _ hv.2.2.2, sv _ _ _ _ hv.2.2.1, sv _ _ _ _ hv.2.1, sv _ _ _ _ hv.1]
  have hV6 : ValidMemory F W σ6 := valid_congr F hV1
    (by rw [k6 _ (by decide), hv2 _ (by decide)]) (by rw [k6 _ (by decide), hv2 _ (by decide)])
    (by rw [k6 _ (by decide), hv2 _ (by decide)]) hm2 hs2
  have hgm6 : σ6.arrs gmem = σ2.arrs gmem := rfl
  have hsrc : GatherSource F W a0 b0 c0 Z σ6 := {
    hdr_a := by rw [sv _ _ _ _ (by decide), sv _ _ _ _ (by decide), sv _ _ _ _ (by decide), ss]
    hdr_b := by rw [sv _ _ _ _ (by decide), sv _ _ _ _ (by decide), ss]
    hdr_c := by rw [sv _ _ _ _ (by decide), ss]
    e_reg := by rw [sv _ _ _ _ (by decide)]; exact e5
    total := ss _ _ _
    fit := by rw [hgm6, hl2, hg1, hGS.len]; exact hgl
    word := by rw [hgm6, hl2, hg1, hGS.len]; exact hGS.word
    values := by
      intro j hj
      rw [hgm6, hd2]
      split_ifs with hin
      · rw [hb1, hT _ (by omega)]; exact lt_trans (coords_lt F Z _) hpW
      · rw [hg1]
        exact lt_trans (hGS.vals j (by rw [hgm6, hl2, hg1, hGS.len] at hj; exact hj)) hpW
    coords := by
      intro j hj
      rw [hgm6, hd2, if_pos (by omega), hb1, Nat.sub_zero]
      exact hT j hj }
  obtain ⟨τ, hgrun, hPG, hsrcτ, -, hiτ, hoτ⟩ :=
    Mathproof.Problem18P36LargePrefix20261004.gather_post F ha hb hc hV6
      (by rw [show σ6.arrs canonical.mem = σ1.arrs canonical.mem from hm2]; exact hG1.mem_len)
      (by rw [show σ6.arrs canonical.scratch = σ1.arrs canonical.scratch from hs2]; exact hG1.scratch_fit)
      hSnW hqW hfit
      (by rw [k6 _ (by decide), hv2 _ (by decide), hv1 _ (by decide)]; exact hu)
      (by rw [k6 _ (by decide), hv2 _ (by decide), hv1 _ (by decide)]; exact hq)
      (by rw [k6 _ (by decide), hv2 _ (by decide)]; exact hG1.mod_reg) hsrc
  have hfr := run_frame hgrun
  have hbτ : τ.arrs bank = σ.arrs bank := by rw [hfr.2.1 _ sorted_keeps_bank]; exact hb2
  have hgτ : τ.arrs gmem = σ2.arrs gmem := hfr.2.1 _ sorted_keeps_gmem
  have hGτ : Glob F W Sn bankLen τ := by
    apply Glob.transfer F hG1
    · rw [hPG.valid.degree, hG1.e_reg]
    · rw [hPG.valid.prime, hG1.p_reg]
    · rw [hPG.modBase, hG1.mod_reg]
    · intro i
      have h1 := hPG.valid.modulus_value i
      simp only [Problem18IMPFieldMultiplication20261001.sourceCoeff, hPG.modBase,
        Nat.zero_add] at h1
      rw [h1, hG1.modulus i]
    · intro arr
      rw [hfr.2.2.1 arr]
      show (σ2.arrs arr).length = _
      by_cases h : arr = gmem
      · subst h; exact hl2
      · rw [ha2 arr h]
  refine ⟨τ, ?_, hPG, hGτ, ?_, hbτ, ?_, hsrcτ.hdr_a, hsrcτ.hdr_b, hsrcτ.hdr_c,
    hiτ.trans (hi2.trans hi1), hoτ.trans (ho2.trans ho1)⟩
  · have hall := hr1.seq (hr2.seq (r3.seq (r4.seq (r5.seq (r6.seq hgrun)))))
    apply hall.mono
    simp only [gatherCost, Expr.size, tensorWords]
    omega
  · refine ⟨by rw [hgτ, hl2, hg1, hGS.len], hGS.word, ?_⟩
    intro j hj
    rw [hgτ, hd2]
    split_ifs with hin
    · rw [hb1, hT _ (by omega)]; exact coords_lt F Z _
    · rw [hg1]; exact hGS.vals j hj
  · intro v hw hh hs
    rw [hfr.1 v hs, k6 v hh, hv2 v hw, hv1 v hw]

end

end Mathproof.Problem18PairLargeGather20261004
end

