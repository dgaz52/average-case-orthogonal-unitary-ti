/-
Copyright (c) 2026 David Ganz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported to the module system in 2026. For third-party work see NOTICE.
-/
module
public import TI.M0008
public import TI.M0898
public import TI.M0919

@[expose] public section
set_option linter.all false

-- Module 1019/1686: Mathproof.Meta.Problem18P34AssemblyMatrixGatherSemantic20261003
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Mathproof.Problem18P34AssemblyMatrixGatherSemantic20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPresentation20261001
open Problem18IMPTensorGather20261002 Problem18TensorGatherRefinement20261002
open Problem18IMPTensorGatherStore20261002 Problem18IMPTensorGatherStoreMatrix20261002
open Problem18EncodedTensorSort20261001 Problem18TensorSorting20261001
open Problem18IMPFieldPrimitives20261001 Problem18ClaudeIMPSlots20261001
variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

/-- One actual gather execution with both all-axis tensor semantics and the
physical field-memory invariant needed by the subsequent matrix routines. -/
theorem run {B S a b c : Nat} {WS : String} (σ : Env) (sourceBase targetBase : Nat)
    (o : Order) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (A : RectTensor a b c K)
    (hl : (parameters sourceBase o a b c F.e).loaded σ)
    (hp : (parameters sourceBase o a b c F.e).bounded B)
    (hn : a*b*c*F.e < B) (hN : σ.vars total=a*b*c*F.e)
    (htarget : σ.vars dest=targetBase)
    (hdest : targetBase+a*b*c*F.e ≤ (σ.arrs canonical.mem).length)
    (hfit : sourceBase+a*b*c*F.e ≤ (σ.arrs memory).length)
    (hsourceWord : (σ.arrs memory).length < B)
    (hsourceValues : ∀x < (σ.arrs memory).length,(σ.arrs memory).getD x 0 < F.p)
    (hmem : ∀x < a*b*c*F.e,
      (σ.arrs memory).getD (sourceBase+x) 0=(tensorCoordinates F A).getD x 0)
    (hv : ValidMemory F B σ) (hs : Slots F canonical WS S B σ) (hws : WS≠index)
    (hmod : targetBase+a*b*c*F.e ≤ σ.vars canonical.modBase ∨ σ.vars canonical.modBase+F.e ≤ targetBase) :
    ∃τ,Run B Problem18IMPTensorGatherStore20261002.routine σ τ (210*(a*b*c*F.e+1)) ∧
      ValidMemory F B τ ∧ Slots F canonical WS S B τ ∧
      Problem18IMPMatrixMemory20261001.matrix F τ targetBase (shape o a b c).2.2
        ((shape o a b c).1*(shape o a b c).2.1)=
          (tensorEquiv o A).submatrix id finProdFinEquiv.symm ∧
      (∀j < (σ.arrs canonical.mem).length,(j < targetBase ∨ targetBase+a*b*c*F.e ≤ j) →
        (τ.arrs canonical.mem).getD j 0=(σ.arrs canonical.mem).getD j 0) ∧
      (∀x,x≠index → τ.vars x=σ.vars x) ∧
      (∀arr,arr≠canonical.mem → τ.arrs arr=σ.arrs arr) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨τ,hr,hvalid,hslots,hcells,hframe,hregs,harr,hi,ho⟩:=
    Problem18P34AssemblyMatrixGather20261003.run F (parameters sourceBase o a b c F.e) σ
      hl hp hn hN hv hs hws (by rw [htarget];exact hdest)
      (fun x hx=>(parameters_at_lt sourceBase o ha hb hc F.degree_pos hx).trans_le hfit)
      hsourceWord hsourceValues (by simpa [htarget] using hmod)
  have hpB:F.p < B:=by have hh:=hv.arithmetic_word;nlinarith
  obtain ⟨ξ,hξ,hmatrix,_,_,_,_⟩:=Problem18P34Input20261002Gather.gather_flattening_run F σ sourceBase targetBase
    o ha hb hc A hl hp hn hN htarget hdest hfit hsourceWord hv.memory_word
    (fun x hx=>(hsourceValues x hx).trans hpB) hmem
  have he:ξ=τ:=by
    obtain ⟨k,hk,hkr⟩:=hr.bigStep
    obtain ⟨l,hl,hlr⟩:=hξ.bigStep
    exact (hlr.unique hkr).1
  subst ξ
  exact ⟨τ,hr,hvalid,hslots,hmatrix,by simpa only [htarget] using hframe,hregs,harr,hi,ho⟩

end Mathproof.Problem18P34AssemblyMatrixGatherSemantic20261003
end

-- Module 1026/1686: Mathproof.Meta.Problem18P36BoundaryRoutedController20261003
section
/-!
# Fixed routed boundary controller: disjoint tensor and native banks

The routed tensor is intentionally kept in the existing external gather bank.
The fixed rectangular Gram program is transported to that bank by an actual
syntactic array renaming. Consequently the canonical native bank retains the
exact `slots n` extent required by the completed P36 boundary recognizer. No
profile is compiled into the program and no callback is used.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Mathproof.Problem18P36BoundaryRoutedController20261003

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPMatrixMemory20261001
open Problem18ClaudeIMPSlots20261001 Problem18IMPBoundaryCyclicLayout20261002

/-! ## Array-name transport for the fixed IMP language -/

def renameExpr (rho : String ≃ String) : Expr → Expr
  | .lit n => .lit n
  | .var x => .var x
  | .get a i => .get (rho a) (renameExpr rho i)
  | .bin op e f => .bin op (renameExpr rho e) (renameExpr rho f)

def renameCond (rho : String ≃ String) : Cond → Cond
  | .eq e f => .eq (renameExpr rho e) (renameExpr rho f)
  | .lt e f => .lt (renameExpr rho e) (renameExpr rho f)

def renameCom (rho : String ≃ String) : Com → Com
  | .skip => .skip
  | .assign x e => .assign x (renameExpr rho e)
  | .store a i e => .store (rho a) (renameExpr rho i) (renameExpr rho e)
  | .seq c d => .seq (renameCom rho c) (renameCom rho d)
  | .ite b c d => .ite (renameCond rho b) (renameCom rho c) (renameCom rho d)
  | .while b c => .while (renameCond rho b) (renameCom rho c)
  | .read x => .read x
  | .write e => .write (renameExpr rho e)

def renameEnv (rho : String ≃ String) (sigma : Env) : Env where
  vars := sigma.vars
  arrs := fun a => sigma.arrs (rho.symm a)
  inp := sigma.inp
  out := sigma.out

@[simp] theorem renameEnv_vars (rho : String ≃ String) (sigma : Env) :
    (renameEnv rho sigma).vars=sigma.vars := rfl
@[simp] theorem renameEnv_arrs (rho : String ≃ String) (sigma : Env) (a : String) :
    (renameEnv rho sigma).arrs a=sigma.arrs (rho.symm a) := rfl
@[simp] theorem renameEnv_inp (rho : String ≃ String) (sigma : Env) :
    (renameEnv rho sigma).inp=sigma.inp := rfl
@[simp] theorem renameEnv_out (rho : String ≃ String) (sigma : Env) :
    (renameEnv rho sigma).out=sigma.out := rfl

theorem env_ext {sigma tau : Env}
    (hv : sigma.vars=tau.vars) (ha : sigma.arrs=tau.arrs)
    (hi : sigma.inp=tau.inp) (ho : sigma.out=tau.out) : sigma=tau := by
  cases sigma
  cases tau
  simp_all

@[simp] theorem renameEnv_setVar (rho : String ≃ String) (sigma : Env)
    (x : String) (v : Nat) :
    renameEnv rho (sigma.setVar x v)=(renameEnv rho sigma).setVar x v := by
  rfl

@[simp] theorem renameEnv_setArr (rho : String ≃ String) (sigma : Env)
    (a : String) (i v : Nat) :
    renameEnv rho (sigma.setArr a i v)=
      (renameEnv rho sigma).setArr (rho a) i v := by
  apply env_ext
  · rfl
  · funext b
    simp only [renameEnv,Env.setArr]
    by_cases h : b=rho a
    · subst b
      simp
    · have h' : rho.symm b≠a := by
        intro hh
        apply h
        simpa using congrArg rho hh
      simp [h,h']
  · rfl
  · rfl

@[simp] theorem renameEnv_symm (rho : String ≃ String) (sigma : Env) :
    renameEnv rho.symm (renameEnv rho sigma)=sigma := by
  apply env_ext
  · rfl
  · funext a
    simp [renameEnv]
  · rfl
  · rfl

@[simp] theorem renameExpr_size (rho : String ≃ String) : ∀e,
    (renameExpr rho e).size=e.size := by
  intro e
  induction e <;> simp_all [renameExpr,Expr.size]

@[simp] theorem renameCond_size (rho : String ≃ String) : ∀b,
    (renameCond rho b).size=b.size := by
  intro b
  cases b <;> simp [renameCond,Cond.size]

@[simp] theorem renameExpr_evalB (rho : String ≃ String) (B : Nat) : ∀e sigma,
    (renameExpr rho e).evalB B (renameEnv rho sigma)=e.evalB B sigma := by
  intro e
  induction e with
  | lit n => intro sigma; rfl
  | var x => intro sigma; rfl
  | get a i ih =>
      intro sigma
      simp only [renameExpr,Expr.evalB,renameEnv_arrs,Equiv.symm_apply_apply]
      rw [ih sigma]
  | bin op e f ihe ihf =>
      intro sigma
      simp only [renameExpr,Expr.evalB]
      rw [ihe sigma,ihf sigma]

@[simp] theorem renameCond_evalB (rho : String ≃ String) (B : Nat) : ∀b sigma,
    (renameCond rho b).evalB B (renameEnv rho sigma)=b.evalB B sigma := by
  intro b sigma
  cases b <;> simp [renameCond,Cond.evalB]

theorem rename_bigStepB (rho : String ≃ String) {B : Nat} {c : Com}
    {sigma tau : Env} {k : Nat} (h : BigStepB B c sigma tau k) :
    BigStepB B (renameCom rho c) (renameEnv rho sigma) (renameEnv rho tau) k := by
  induction h with
  | skip => exact .skip
  | assign h =>
      simpa [renameCom] using
        (BigStepB.assign ((renameExpr_evalB rho B _ _).trans h))
  | store hi he hk =>
      simpa [renameCom] using
        (BigStepB.store ((renameExpr_evalB rho B _ _).trans hi)
          ((renameExpr_evalB rho B _ _).trans he) (by simpa [renameEnv] using hk))
  | seq _ _ ih ih' => exact .seq ih ih'
  | ite_true hb _ ih =>
      simpa [renameCom] using
        (BigStepB.ite_true ((renameCond_evalB rho B _ _).trans hb) ih)
  | ite_false hb _ ih =>
      simpa [renameCom] using
        (BigStepB.ite_false ((renameCond_evalB rho B _ _).trans hb) ih)
  | while_true hb _ _ ih ih' =>
      simpa [renameCom] using
        (BigStepB.while_true ((renameCond_evalB rho B _ _).trans hb) ih ih')
  | while_false hb =>
      simpa [renameCom] using
        (BigStepB.while_false ((renameCond_evalB rho B _ _).trans hb))
  | read h =>
      simpa [renameCom,renameEnv,Env.setVar] using
        (BigStepB.read (σ:=renameEnv rho _) h)
  | write h =>
      simpa [renameCom,renameEnv] using
        (BigStepB.write ((renameExpr_evalB rho B _ _).trans h))
theorem rename_run (rho : String ≃ String) {B : Nat} {c : Com}
    {sigma tau : Env} {K : Nat} (h : Run B c sigma tau K) :
    Run B (renameCom rho c) (renameEnv rho sigma) (renameEnv rho tau) K := by
  obtain ⟨k,hk,hr⟩:=h
  exact ⟨k,hk,rename_bigStepB rho hr⟩

/-! ## The fixed external-bank Gram stage -/

abbrev tensorBank : String := Problem18IMPTensorGather20261002.memory
def workBank : String := "P36.boundary.workBank"
def bankSwap : String ≃ String := Equiv.swap canonical.mem workBank

def assignAll : List (String × Expr) → Com
  | [] => .skip
  | (x,e)::xs => .seq (.assign x e) (assignAll xs)

def ordinaryGram : Com :=
  renameCom bankSwap Problem18P34AssemblyMatrixGram20261003.program

def unitaryGram : Com :=
  renameCom bankSwap Problem18P34AssemblyMatrixUnitaryGram20261003.program

def plainAdjointExpr : Expr := .bin .add (.var canonical.e) (.lit 1)
def rectangularCellsExpr : Expr :=
  .bin .mul (.var canonical.e)
    (.bin .mul (.var Problem18P36LargeCovariantController20261003.dimC)
      (.var Problem18IMPTensorGather20261002.cols))
def poweredAdjointExpr : Expr := .bin .add plainAdjointExpr rectangularCellsExpr
def sourceExpr : Expr := .bin .add poweredAdjointExpr rectangularCellsExpr
def squareCellsExpr : Expr :=
  .bin .mul (.var canonical.e)
    (.bin .mul (.var Problem18IMPTensorGather20261002.cols)
      (.var Problem18IMPTensorGather20261002.cols))
def destinationExpr : Expr := .bin .add sourceExpr rectangularCellsExpr
def gramWorkExpr : Expr := .bin .add destinationExpr squareCellsExpr

/-- The unitary path powers a saved plain transpose into a disjoint buffer.
This is the required `(A^q)ᵀ` orientation; in-place powering is deliberately
avoided because the verified power map requires disjoint input and output. -/
def unitarySetup : Com := assignAll
  [(canonical.exp,.var "q"),
   (Problem18IMPMatrixPowerMap20261001.inputBase,plainAdjointExpr),
   (Problem18IMPMatrixPowerMap20261001.outputBase,poweredAdjointExpr),
   (Problem18IMPMatrixPowerMap20261001.count,
     .bin .mul (.var Problem18IMPTensorGather20261002.cols)
       (.var Problem18P36LargeCovariantController20261003.dimC)),
   (Problem18P34AssemblyMatrixGramSetup20261003.adj,poweredAdjointExpr)]

/-- The one fixed Gram command selects ordinary or unitary arithmetic from the
runtime unitary header word. The ordinary pass also materializes the saved
plain transpose used by the unitary pass. -/
def gramProgram : Com :=
  .ite (.eq (.var "u") (.lit 0)) ordinaryGram
    (.seq ordinaryGram (.seq unitarySetup unitaryGram))

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  (F : FieldPresentation K)

abbrev externalState (sigma : Env) : Env := renameEnv bankSwap sigma

/-- The audited six-way gather itself, transported only at its destination bank.
Its source remains `tensorBank`, so the routed payload loader feeds it directly. -/
def gatherProgram : Com :=
  renameCom bankSwap Problem18IMPTensorGatherStore20261002.routine

theorem gather_run {B a b c : Nat} (sigma : Env)
    (sourceBase targetBase : Nat) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (A : Problem18OrthogonalAssembly.RectTensor a b c K)
    (hfirst : (Problem18TensorSorting20261001.shape
      (Problem18TensorSorting20261001.sortOrder a b c) a b c).1=1)
    (hl : (Problem18TensorGatherRefinement20261002.parameters sourceBase
      (Problem18TensorSorting20261001.sortOrder a b c) a b c F.e).loaded
        (externalState sigma))
    (hp : (Problem18TensorGatherRefinement20261002.parameters sourceBase
      (Problem18TensorSorting20261001.sortOrder a b c) a b c F.e).bounded B)
    (hn : a*b*c*F.e<B)
    (hN : (externalState sigma).vars Problem18IMPTensorGather20261002.total=a*b*c*F.e)
    (htarget : (externalState sigma).vars Problem18IMPTensorGatherStore20261002.dest=targetBase)
    (hdest : targetBase+a*b*c*F.e≤
      ((externalState sigma).arrs canonical.mem).length)
    (hfit : sourceBase+a*b*c*F.e≤
      ((externalState sigma).arrs tensorBank).length)
    (hsourceWord : ((externalState sigma).arrs tensorBank).length<B)
    (hdestWord : ((externalState sigma).arrs canonical.mem).length<B)
    (hv : ∀x<((externalState sigma).arrs tensorBank).length,
      ((externalState sigma).arrs tensorBank).getD x 0<B)
    (hmem : ∀x<a*b*c*F.e,
      ((externalState sigma).arrs tensorBank).getD (sourceBase+x) 0=
        (Problem18AllFormatRoot20260930.tensorCoordinates F A).getD x 0) :
    ∃tau,Run B gatherProgram sigma tau (210*(a*b*c*F.e+1)) ∧
      Problem18IMPMatrixMemory20261001.matrix F (externalState tau) targetBase
        (Problem18TensorSorting20261001.shape
          (Problem18TensorSorting20261001.sortOrder a b c) a b c).2.2
        (Problem18TensorSorting20261001.shape
          (Problem18TensorSorting20261001.sortOrder a b c) a b c).2.1=
      Problem18DimensionOneBoundary20260930.matrixOf
        (Problem18IMPBoundaryOrientationAdapter20261002.sortedBoundaryTensor
          (Problem18TensorSorting20261001.sortOrder a b c) A hfirst) ∧
      tau.inp=sigma.inp ∧ tau.out=sigma.out := by
  obtain ⟨eta,hr,hmat,hi,ho⟩ :=
    Problem18IMPTensorGatherStoreRefinement20261002.boundary_matrix_after_gather
      F (externalState sigma) sourceBase targetBase ha hb hc A hfirst hl hp hn hN
        htarget hdest hfit hsourceWord hdestWord hv hmem
  let tau:=renameEnv bankSwap eta
  have hsigma : renameEnv bankSwap (externalState sigma)=sigma := by
    simpa [externalState,bankSwap] using renameEnv_symm bankSwap sigma
  have htau : externalState tau=eta := by
    simpa [externalState,tau,bankSwap] using renameEnv_symm bankSwap eta
  refine ⟨tau,?_,?_,?_,?_⟩
  · simpa [gatherProgram,hsigma] using rename_run bankSwap hr
  · simpa only [htau] using hmat
  · simpa [tau,renameEnv] using hi
  · simpa [tau,renameEnv] using ho

/-- Concrete precondition for the ordinary external-bank Gram. It is exactly
the already audited P34 layout, read through the bank permutation. -/
abbrev OrdinaryReady (B S c n : Nat) (sigma : Env) : Prop :=
  Problem18P34AssemblyMatrixGram20261003.Input F B S c n (externalState sigma)

/-!
The remaining tail is also fixed syntax: a raw segment copy from the external
Gram output into the preallocated exact native bank, ABI installation, and the
completed P36 boundary recognizer. Its copy loop is runtime-indexed; no
dimension is unrolled into syntax.
-/

def copyIndex : String := "P36.boundary.gramCopy.index"
def copyCount : String := "P36.boundary.gramCopy.count"
def externalBase : String := "P36.boundary.gramCopy.externalBase"
def nativeBase : String := "P36.boundary.gramCopy.nativeBase"

def copyBody : Com :=
  .seq (.store canonical.mem (.bin .add (.var nativeBase) (.var copyIndex))
    (.get workBank (.bin .add (.var externalBase) (.var copyIndex))))
    (.assign copyIndex (.bin .add (.var copyIndex) (.lit 1)))

def copyGram : Com :=
  .seq (.assign copyIndex (.lit 0))
    (.while (.lt (.var copyIndex) (.var copyCount)) copyBody)

theorem getD_set_self {l : List Nat} {i v : Nat} (h : i<l.length) :
    (l.set i v).getD i 0=v := by
  simp [List.getD,List.getElem?_set_self h]

theorem getD_set_ne {l : List Nat} {i j v : Nat} (h : i≠j) :
    (l.set i v).getD j 0=l.getD j 0 := by
  simp [List.getD,List.getElem?_set_ne h]
/-- Runtime segment copy from the disjoint Gram bank into the exact native
workspace. This is a fixed loop; `count`, `externalBase`, and `nativeBase` are
runtime registers. -/
theorem copyGram_run {B n sourceBase targetBase : Nat} (sigma : Env)
    (hn : n<B) (hcount : sigma.vars copyCount=n)
    (hsource : sigma.vars externalBase=sourceBase)
    (htarget : sigma.vars nativeBase=targetBase)
    (hsourceB : sourceBase+n<B) (htargetB : targetBase+n<B)
    (hfitSource : sourceBase+n≤(sigma.arrs workBank).length)
    (hfitTarget : targetBase+n≤(sigma.arrs canonical.mem).length)
    (hword : ∀k<n,(sigma.arrs workBank).getD (sourceBase+k) 0<B) :
    ∃tau,Run B copyGram sigma tau (20*n+6) ∧
      (∀k<n,(tau.arrs canonical.mem).getD (targetBase+k) 0=
        (sigma.arrs workBank).getD (sourceBase+k) 0) ∧
      (∀k,(k<targetBase ∨ targetBase+n≤k) →
        (tau.arrs canonical.mem).getD k 0=(sigma.arrs canonical.mem).getD k 0) ∧
      (∀a,a≠canonical.mem→tau.arrs a=sigma.arrs a) ∧
      (∀x,x≠copyIndex→tau.vars x=sigma.vars x) ∧
      tau.inp=sigma.inp ∧ tau.out=sigma.out := by
  let I : Env→Prop:=fun rho=>rho.vars copyIndex≤n ∧ rho.vars copyCount=n ∧
    rho.vars externalBase=sourceBase ∧ rho.vars nativeBase=targetBase ∧
    rho.arrs workBank=sigma.arrs workBank ∧
    (rho.arrs canonical.mem).length=(sigma.arrs canonical.mem).length ∧
    (∀k< rho.vars copyIndex,
      (rho.arrs canonical.mem).getD (targetBase+k) 0=
        (sigma.arrs workBank).getD (sourceBase+k) 0) ∧
    (∀k,(k<targetBase ∨ targetBase+rho.vars copyIndex≤k)→
      (rho.arrs canonical.mem).getD k 0=(sigma.arrs canonical.mem).getD k 0)
  let V : Env→Nat:=fun rho=>n-rho.vars copyIndex
  have hdef : ∀rho,I rho →
      ∃v,(Cond.lt (.var copyIndex) (.var copyCount)).evalB B rho=some v := by
    intro rho h
    exact evalB_condLt_vars (by have:=h.1;omega) (by rw [h.2.1];exact hn)
  have hstep : ∀rho,I rho →
      (Cond.lt (.var copyIndex) (.var copyCount)).evalB B rho=some true →
      ∃tau,Run B copyBody rho tau 12 ∧ I tau ∧ V tau<V rho := by
    intro rho h hc
    have htest:=evalB_condLt
      (evalB_var (by have:=h.1;omega : rho.vars copyIndex<B))
      (evalB_var (by rw [h.2.1];exact hn : rho.vars copyCount<B))
    rw [hc,h.2.1] at htest
    have hi : rho.vars copyIndex<n:=by simpa using htest.symm
    let sourceAddress:=sourceBase+rho.vars copyIndex
    let targetAddress:=targetBase+rho.vars copyIndex
    let value:Nat:=(sigma.arrs workBank).getD sourceAddress 0
    have hv:value<B:=hword _ hi
    have hsa : (Expr.bin .add (.var externalBase) (.var copyIndex)).evalB B rho=
        some sourceAddress := by
      apply evalB_bin
      · simpa [h.2.2.1] using (evalB_var (by omega : rho.vars externalBase<B))
      · exact evalB_var (by omega)
      · dsimp [sourceAddress];omega
    have hta : (Expr.bin .add (.var nativeBase) (.var copyIndex)).evalB B rho=
        some targetAddress := by
      apply evalB_bin
      · simpa [h.2.2.2.1] using (evalB_var (by omega : rho.vars nativeBase<B))
      · exact evalB_var (by omega)
      · dsimp [targetAddress];omega
    have hget : (rho.arrs workBank)[sourceAddress]?=some value := by
      rw [h.2.2.2.2.1]
      have hs : sourceAddress<(sigma.arrs workBank).length := by
        dsimp [sourceAddress]
        omega
      simpa [value,List.getD,List.getElem?_eq_getElem hs]
    have hread : (Expr.get workBank
        (.bin .add (.var externalBase) (.var copyIndex))).evalB B rho=some value :=
      evalB_get hsa hget hv
    have hr1:=Run.store (a:=canonical.mem) hta hread
      (by rw [h.2.2.2.2.2.1];change targetBase+rho.vars copyIndex < _;omega)
    let rho1:=rho.setArr canonical.mem targetAddress value
    let tau:=rho1.setVar copyIndex (rho.vars copyIndex+1)
    have hinc : (Expr.bin .add (.var copyIndex) (.lit 1)).evalB B rho1=
        some (rho.vars copyIndex+1) :=
      evalB_bin (evalB_var (by change rho.vars copyIndex<B;omega))
        (evalB_lit (by omega)) (by change rho.vars copyIndex+1<B;omega)
    refine ⟨tau,?_,?_,?_⟩
    · simpa only [copyBody,rho1,tau,Expr.size,Nat.reduceAdd] using
        hr1.seq (Run.assign (x:=copyIndex) hinc)
    · refine ⟨by dsimp [tau];simp;omega,?_,?_,?_,?_,?_,?_,?_⟩
      · simpa [tau,rho1,copyIndex,copyCount] using h.2.1
      · simpa [tau,rho1,copyIndex,externalBase] using h.2.2.1
      · simpa [tau,rho1,copyIndex,nativeBase] using h.2.2.2.1
      · simpa [tau,rho1,show workBank≠canonical.mem by decide] using h.2.2.2.2.1
      · simpa [tau,rho1] using h.2.2.2.2.2.1
      · intro k hk
        have hk' : k< rho.vars copyIndex+1 := by simpa [tau,rho1] using hk
        by_cases heq:k=rho.vars copyIndex
        · subst k
          simp only [tau,rho1,arrs_setVar,arrs_setArr,if_pos rfl,ite_true]
          rw [getD_set_self (by rw [h.2.2.2.2.2.1];omega)]
        · rw [show (tau.arrs canonical.mem).getD (targetBase+k) 0=
              (rho.arrs canonical.mem).getD (targetBase+k) 0 by
            simp only [tau,rho1,arrs_setVar,arrs_setArr,if_pos rfl,ite_true]
            rw [getD_set_ne (by dsimp [targetAddress];omega)]]
          exact h.2.2.2.2.2.2.1 k (by omega)
      · intro k hk
        have hk' : k<targetBase ∨ targetBase+(rho.vars copyIndex+1)≤k := by
          simpa [tau,rho1] using hk
        have hne:targetAddress≠k:=by
          rcases hk' with hk'|hk' <;> dsimp [targetAddress] <;> omega
        rw [show (tau.arrs canonical.mem).getD k 0=
              (rho.arrs canonical.mem).getD k 0 by
            simp only [tau,rho1,arrs_setVar,arrs_setArr,if_pos rfl,ite_true]
            rw [getD_set_ne hne]]
        apply h.2.2.2.2.2.2.2
        rcases hk' with hk'|hk'
        · exact Or.inl hk'
        · exact Or.inr (by omega)
    · dsimp [V,tau,rho1];omega
  have hI : I (sigma.setVar copyIndex 0) := by
    refine ⟨by simp,?_,?_,?_,rfl,rfl,by simp,fun _ _=>rfl⟩
    · simpa [copyIndex,copyCount] using hcount
    · simpa [copyIndex,externalBase] using hsource
    · simpa [copyIndex,nativeBase] using htarget
  obtain ⟨tau,hr,hτ,hfalse⟩:=Run.while_count I V 12 hdef hstep hI
  have ht:=evalB_condLt
    (evalB_var (by have:=hτ.1;omega : tau.vars copyIndex<B))
    (evalB_var (by rw [hτ.2.1];exact hn : tau.vars copyCount<B))
  rw [hfalse,hτ.2.1] at ht
  have hi:tau.vars copyIndex=n:=by
    have hh:¬tau.vars copyIndex<n:=by simpa using ht.symm
    omega
  have hrun:Run B copyGram sigma tau (20*n+6) := by
    have hh:=(Run.assign (σ:=sigma) (x:=copyIndex)
      (evalB_lit (by omega : 0<B))).seq hr
    apply hh.mono
    simp only [copyGram,V,vars_setVar,if_pos rfl,ite_true,Cond.size,Expr.size]
    omega
  refine ⟨tau,hrun,?_,?_,?_,?_,?_,?_⟩
  · intro k hk
    exact hτ.2.2.2.2.2.2.1 k (by omega)
  · intro k hk
    exact hτ.2.2.2.2.2.2.2 k (by simpa [hi] using hk)
  · intro a ha
    apply (run_frame hrun).2.1 a
    simp [copyGram,copyBody,arrayWrites,ha]
  · intro x hx
    apply (run_frame hrun).1 x
    simp [copyGram,copyBody,scalarWrites,hx]
  · exact (run_frame hrun).2.2.2.1 (by simp [copyGram,copyBody,noRead])
  · exact (run_frame hrun).2.2.2.2 (by simp [copyGram,copyBody,Com.NoWrite])

/-- Copying a canonical external Gram segment preserves the complete concrete
field-memory invariant of the exact native bank. -/
theorem copyGram_valid {B n sourceBase targetBase : Nat} (sigma : Env)
    (hv : ValidMemory F B sigma)
    (hn : n<B) (hcount : sigma.vars copyCount=n)
    (hsource : sigma.vars externalBase=sourceBase)
    (htarget : sigma.vars nativeBase=targetBase)
    (hsourceB : sourceBase+n<B) (htargetB : targetBase+n<B)
    (hfitSource : sourceBase+n≤(sigma.arrs workBank).length)
    (hfitTarget : targetBase+n≤(sigma.arrs canonical.mem).length)
    (hmodsep : sigma.vars canonical.modBase+F.e≤targetBase)
    (hword : ∀k<n,(sigma.arrs workBank).getD (sourceBase+k) 0<B)
    (hprime : ∀k<n,(sigma.arrs workBank).getD (sourceBase+k) 0<F.p) :
    ∃tau,Run B copyGram sigma tau (20*n+6) ∧ ValidMemory F B tau ∧
      (∀k<n,(tau.arrs canonical.mem).getD (targetBase+k) 0=
        (sigma.arrs workBank).getD (sourceBase+k) 0) ∧
      (∀k,(k<targetBase ∨ targetBase+n≤k) →
        (tau.arrs canonical.mem).getD k 0=(sigma.arrs canonical.mem).getD k 0) ∧
      (∀x,x≠copyIndex→tau.vars x=sigma.vars x) ∧
      tau.inp=sigma.inp ∧ tau.out=sigma.out := by
  obtain ⟨tau,hr,hcopy,houtside,harr,hvars,hi,ho⟩:=
    copyGram_run sigma hn hcount hsource htarget hsourceB htargetB
      hfitSource hfitTarget hword
  have hlen : (tau.arrs canonical.mem).length=
      (sigma.arrs canonical.mem).length := (run_frame hr).2.2.1 _
  have hscratch : tau.arrs canonical.scratch=sigma.arrs canonical.scratch :=
    harr _ (by decide)
  have hmod : tau.vars canonical.modBase=sigma.vars canonical.modBase :=
    hvars _ (by decide)
  have he : tau.vars canonical.e=sigma.vars canonical.e := hvars _ (by decide)
  have hp : tau.vars canonical.p=sigma.vars canonical.p := hvars _ (by decide)
  have valid : ValidMemory F B tau := by
    refine {
      degree:=he.trans hv.degree
      prime:=hp.trans hv.prime
      arithmetic_word:=hv.arithmetic_word
      inverse_word:=hv.inverse_word
      memory_word:=by rw [hlen];exact hv.memory_word
      scratch_word:=by rw [hscratch];exact hv.scratch_word
      scratch_fit:=by rw [hscratch];exact hv.scratch_fit
      modulus_fit:=by rw [hmod,hlen];exact hv.modulus_fit
      modulus_value:=?_
      coefficients:=?_ }
    · intro i
      unfold Problem18IMPFieldMultiplication20261001.sourceCoeff
      rw [hmod,houtside]
      · exact hv.modulus_value i
      · left
        have hi:=i.isLt
        omega
    · intro j hj
      by_cases hlo:j<targetBase
      · rw [houtside j (Or.inl hlo)]
        exact hv.coefficients j (by rw [←hlen];exact hj)
      by_cases hhi:targetBase+n≤j
      · rw [houtside j (Or.inr hhi)]
        exact hv.coefficients j (by rw [←hlen];exact hj)
      · let k:=j-targetBase
        have hk:k<n:=by dsimp [k];omega
        have hjk:targetBase+k=j:=by dsimp [k];omega
        rw [←hjk,hcopy k hk]
        exact hprime k hk
  exact ⟨tau,hr,valid,hcopy,houtside,hvars,hi,ho⟩
def configureCore : Com :=
  .seq (.assign Problem18IMPBoundaryPhaseState20261002.workspaceName
    (.bin .add (.var canonical.e) (.lit 1)))
    (.assign Problem18IMPBoundaryPhaseMetadata20261002.dimName
      (.var Problem18IMPTensorGather20261002.cols))

/-- The product-buffer adapter is executable: copy the runtime-sized Gram
segment into the exact native matrix slots and install the two dynamic ABI
registers. -/
theorem copyGram_to_core {B n sourceBase : Nat}
    {S : Matrix (Fin n) (Fin n) K} (sigma : Env)
    (hS : Slots F canonical Problem18IMPBoundaryPhaseState20261002.workspaceName
      (Problem18IMPBoundaryCyclicLayout20261002.slots n) B sigma)
    (hv : ValidMemory F B sigma)
    (hn : n<B)
    (hcountB : n*n*F.e<B)
    (hworkspace : sigma.vars Problem18IMPBoundaryPhaseState20261002.workspaceName=F.e+1)
    (hcols : sigma.vars Problem18IMPTensorGather20261002.cols=n)
    (hcount : sigma.vars copyCount=n*n*F.e)
    (hsource : sigma.vars externalBase=sourceBase)
    (htarget : sigma.vars nativeBase=F.e+1+matrix n*F.e)
    (hsourceB : sourceBase+n*n*F.e<B)
    (htargetB : F.e+1+matrix n*F.e+n*n*F.e<B)
    (hfitSource : sourceBase+n*n*F.e≤(sigma.arrs workBank).length)
    (hmod : sigma.vars canonical.modBase=0)
    (hlen : (sigma.arrs canonical.mem).length=F.e+1+Problem18IMPBoundaryCyclicLayout20261002.slots n*F.e)
    (hword : ∀k<n*n*F.e,(sigma.arrs workBank).getD (sourceBase+k) 0<B)
    (hprime : ∀k<n*n*F.e,(sigma.arrs workBank).getD (sourceBase+k) 0<F.p)
    (hmat : Problem18IMPMatrixMemory20261001.matrix F (externalState sigma)
      sourceBase n n=S) :
    ∃tau,Run B (.seq copyGram configureCore) sigma tau (20*(n*n*F.e)+12) ∧
      Problem18IMPBoundarySweepState20261002.Core F B S tau ∧
      tau.inp=sigma.inp ∧ tau.out=sigma.out := by
  have hfitTarget : F.e+1+matrix n*F.e+n*n*F.e≤
      (sigma.arrs canonical.mem).length := by
    rw [hlen]
    have hm : matrix n + n*n ≤ slots n := by
      unfold slots orbitWork orbit productWork product temp action
      omega
    calc
      F.e+1+matrix n*F.e+n*n*F.e=F.e+1+(matrix n+n*n)*F.e := by ring
      _≤F.e+1+Problem18IMPBoundaryCyclicLayout20261002.slots n*F.e := Nat.add_le_add_left (Nat.mul_le_mul_right F.e hm) _
  obtain ⟨rho,hr,hvρ,hcopy,houtside,hvars,hi,ho⟩:=
    copyGram_valid F sigma hv hcountB hcount hsource htarget
      hsourceB htargetB hfitSource hfitTarget (by rw [hmod];omega) hword hprime
  have hlenρ : (rho.arrs canonical.mem).length=
      (sigma.arrs canonical.mem).length := (run_frame hr).2.2.1 _
  have hscratch : rho.arrs canonical.scratch=sigma.arrs canonical.scratch :=
    (run_frame hr).2.1 _ (by simp [copyGram,copyBody,arrayWrites];decide)
  have hbaseρ : Base F canonical B rho := {
    names:=hS.base.names
    degree:=(hvars canonical.e (by decide)).trans hS.base.degree
    prime:=(hvars canonical.p (by decide)).trans hS.base.prime
    arithmetic_word:=hS.base.arithmetic_word
    inverse_word:=hS.base.inverse_word
    memory_word:=by rw [hlenρ];exact hS.base.memory_word
    scratch_word:=by rw [hscratch];exact hS.base.scratch_word
    scratch_fit:=by rw [hscratch];exact hS.base.scratch_fit
    modulus_fit:=by
      rw [hvars canonical.modBase (by decide),hlenρ]
      exact hS.base.modulus_fit
    modulus_value:=by
      intro i
      rw [hvars canonical.modBase (by decide),
        houtside _ (Or.inl (by rw [hmod];have:=i.isLt;omega))]
      exact hS.base.modulus_value i
    exp_word:=by rw [hvars canonical.exp (by decide)];exact hS.base.exp_word
    priv:=hS.base.priv }
  have hwsρ : rho.vars Problem18IMPBoundaryPhaseState20261002.workspaceName=
      sigma.vars Problem18IMPBoundaryPhaseState20261002.workspaceName :=
    hvars _ (by decide)
  have hmodρ : rho.vars canonical.modBase=sigma.vars canonical.modBase :=
    hvars _ (by decide)
  have hslotsρ : Slots F canonical
      Problem18IMPBoundaryPhaseState20261002.workspaceName (Problem18IMPBoundaryCyclicLayout20261002.slots n) B rho := by
    refine ⟨hbaseρ,hS.ws_reg,?_,?_,?_,hS.slots_word⟩
    · rw [hwsρ,hlenρ];exact hS.fit
    · rw [hwsρ,hmodρ];exact hS.modulus_apart
    · intro s hs
      apply hvρ.slice_canonical
      unfold Fits
      have hh:=Nat.mul_le_mul_right F.e (show s + 1 ≤ slots n by omega)
      rw [hwsρ,hlenρ]
      have hf:=hS.fit
      nlinarith
  let eta:=rho.setVar Problem18IMPBoundaryPhaseState20261002.workspaceName (F.e+1)
  let tau:=eta.setVar Problem18IMPBoundaryPhaseMetadata20261002.dimName n
  have heB : F.e+1<B := by
    have hh:=Problem18ClaudeIMPSlots20261001.e_lt F canonical hS.base
    omega
  have hevar : (Expr.var canonical.e).evalB B rho=some F.e := by
    simpa [hbaseρ.degree] using
      (evalB_var (B:=B) (σ:=rho) (x:=canonical.e)
        (by rw [hbaseρ.degree];exact Problem18ClaudeIMPSlots20261001.e_lt F canonical hbaseρ))
  have heval : (Expr.bin .add (.var canonical.e) (.lit 1)).evalB B rho=some (F.e+1) :=
    evalB_bin hevar (evalB_lit (by omega)) heB
  have hcolRho : rho.vars Problem18IMPTensorGather20261002.cols=n :=
    (hvars _ (by decide)).trans hcols
  have hcolEta : eta.vars Problem18IMPTensorGather20261002.cols=n := by
    simpa [eta,Problem18IMPTensorGather20261002.cols,
      Problem18IMPBoundaryPhaseState20261002.workspaceName] using hcolRho
  have hnval : (Expr.var Problem18IMPTensorGather20261002.cols).evalB B eta=some n := by
    simpa [hcolEta] using
      (evalB_var (B:=B) (σ:=eta) (x:=Problem18IMPTensorGather20261002.cols)
        (by rw [hcolEta];exact hn))
  have hcfg : Run B configureCore rho tau 6 := by
    exact (Run.assign heval).seq (Run.assign hnval)
  have hworkspaceρ : rho.vars Problem18IMPBoundaryPhaseState20261002.workspaceName=F.e+1 :=
    (hvars _ (by decide)).trans hworkspace
  have heta : eta=rho := by
    apply env_ext
    · funext x
      by_cases hx:x=Problem18IMPBoundaryPhaseState20261002.workspaceName
      · subst x; simp [eta,hworkspaceρ]
      · simp [eta,hx]
    · rfl
    · rfl
    · rfl
  have hslotsEta : Slots F canonical
      Problem18IMPBoundaryPhaseState20261002.workspaceName (Problem18IMPBoundaryCyclicLayout20261002.slots n) B eta := by
    simpa [heta] using hslotsρ
  have hslotsTau : Slots F canonical
      Problem18IMPBoundaryPhaseState20261002.workspaceName (Problem18IMPBoundaryCyclicLayout20261002.slots n) B tau :=
    Slots.setVar F canonical hslotsEta (by decide) (by decide) n
  have hmatrixρ : ∀i j : Fin n,
      val F canonical Problem18IMPBoundaryPhaseState20261002.workspaceName rho
        (matrix n+i.val*n+j.val)=S i j := by
    intro i j
    rw [←hmat]
    unfold val Problem18IMPMatrixMemory20261001.matrix
    congr 1
    funext t
    unfold Problem18IMPFieldPresentation20261001.slice Problem18IMPMatrixMemory20261001.address
    have hij : i.val*n+j.val<n*n := Problem18IMPMatrixMemory20261001.index_lt i j
    have hk : (i.val*n+j.val)*F.e+t.val<n*n*F.e := by
      have ht:=t.isLt
      nlinarith
    rw [hwsρ,hworkspace]
    have hadd : F.e+1+(matrix n+i.val*n+j.val)*F.e+t.val=
        F.e+1+matrix n*F.e+((i.val*n+j.val)*F.e+t.val) := by ring
    rw [hadd,hcopy ((i.val*n+j.val)*F.e+t.val) hk]
    simp only [externalState,renameEnv_arrs]
    simp [bankSwap,workBank]
    congr 1
    ring
  have hcore : Problem18IMPBoundarySweepState20261002.Core F B S tau := by
    refine ⟨hslotsTau,?_,?_,?_,?_,?_⟩
    · simpa [tau,heta,Problem18IMPBoundaryPhaseState20261002.workspaceName,
        Problem18IMPBoundaryPhaseMetadata20261002.dimName] using hworkspaceρ
    · simp [tau,heta,Problem18IMPBoundaryPhaseMetadata20261002.dimName]
    · have hm0 : rho.vars canonical.modBase=0 := hmodρ.trans hmod
      simpa [tau,heta,Problem18IMPBoundaryPhaseMetadata20261002.dimName,
        Problem18IMPFieldLayout20261001.canonical] using hm0
    · simpa [tau,heta,hlenρ] using hlen
    · intro i j
      have htau : tau=rho.setVar Problem18IMPBoundaryPhaseMetadata20261002.dimName n := by
        simp [tau,heta]
      rw [htau,val_setVar F canonical (by decide)]
      exact hmatrixρ i j
  refine ⟨tau,?_,hcore,?_,?_⟩
  · exact (hr.seq hcfg).mono (by omega)
  · simpa [tau,eta] using hi
  · simpa [tau,eta] using ho
noncomputable def nativeTail : Com :=
  .seq (.seq copyGram configureCore)
    Problem18P35BoundaryCompleteNative20261003.program

/-- The final decision command always stores a Boolean word. -/
theorem finishProgram_result_bit {B t : Nat} {sigma tau : Env}
    (h : Run B Problem18P36BoundaryDecision20261002.finishProgram sigma tau t) :
    tau.vars Problem18P36BoundaryDecision20261002.resultReg=0 ∨
      tau.vars Problem18P36BoundaryDecision20261002.resultReg=1 := by
  obtain ⟨k,hk,hstep⟩:=h
  cases hstep with
  | ite_true _ h₁ =>
      cases h₁ with
      | ite_true _ h₂ =>
          cases h₂ with
          | ite_true _ ha =>
              cases ha with
              | assign hev =>
                  rw [evalB_lit_iff] at hev
                  exact Or.inr hev.1
          | ite_false _ ha =>
              cases ha with
              | assign hev =>
                  rw [evalB_lit_iff] at hev
                  exact Or.inl hev.1
      | ite_false _ ha =>
          cases ha with
          | assign hev =>
              rw [evalB_lit_iff] at hev
              exact Or.inl hev.1
  | ite_false _ ha =>
      cases ha with
      | assign hev =>
          rw [evalB_lit_iff] at hev
          exact Or.inl hev.1

/-- The fixed native tail ends in `finishProgram`, hence its result register is
an actual Boolean word independently of the semantic correctness theorem. -/
theorem nativeTail_result_bit {B t : Nat} {sigma tau : Env}
    (h : Run B nativeTail sigma tau t) :
    tau.vars Problem18P36BoundaryDecision20261002.resultReg=0 ∨
      tau.vars Problem18P36BoundaryDecision20261002.resultReg=1 := by
  obtain ⟨k,hk,hstep⟩:=h
  unfold nativeTail Problem18P35BoundaryCompleteNative20261003.program
    Problem18P36BoundaryDecision20261002.program at hstep
  cases hstep with
  | seq _ hcomplete =>
      cases hcomplete with
      | seq _ hdecision =>
          cases hdecision with
          | seq _ hrest =>
              cases hrest with
              | seq _ hrest' =>
                  cases hrest' with
                  | seq _ hfinish =>
                      exact finishProgram_result_bit ⟨_,le_rfl,hfinish⟩
/-! ## One literal routed boundary controller -/

open Problem18IMPBoundarySizeExpressions20261002

def capacitySize : SizeExpr :=
  .add (.add (.mul .dim .dim) .dim) (.lit 1)
def maxLengthSize : SizeExpr :=
  .add (.add (.lit 5) (.mul (.lit 2) .dim))
    (.mul .dim (.mul (.lit 2) .dim))
def scratchEndSize : SizeExpr :=
  .add
    (.add (.lit 20) (.mul (.add .dim (.lit 2)) maxLengthSize))
    (.add
      (.add (.lit 5) (.mul (.lit 4) capacitySize))
      (.add (.add (.lit 5) (.mul (.lit 3) capacitySize))
        (.mul capacitySize (.mul (.lit 3) capacitySize))))
def matrixSize : SizeExpr :=
  .add (.add scratchEndSize (.mul (.lit 3) capacitySize))
    (.mul (.lit 2) .dim)
def nativeMatrixBaseSize : SizeExpr :=
  .add (.add .degree (.lit 1)) (.mul matrixSize .degree)

theorem matrixSize_value (n e : Nat) :
    value matrixSize n e=
      Problem18IMPBoundaryCyclicLayout20261002.matrix n := by
  simp [matrixSize,scratchEndSize,maxLengthSize,capacitySize,value,
    Problem18IMPBoundaryCyclicLayout20261002.matrix,
    Problem18IMPBoundaryCyclicLayout20261002.seed,
    Problem18IMPBoundaryCyclicLayout20261002.candidate,
    Problem18IMPBoundaryCyclicLayout20261002.divisor,
    Problem18IMPBoundaryCyclicLayout20261002.factor,
    Problem18IMPBoundaryCyclicLayout20261002.first,
    Problem18IMPBoundaryCyclicLayout20261002.scratchEnd,
    Problem18IMPBoundaryCyclicLayout20261002.capacity,
    Problem18IMPBoundaryDependence20261001.maxLength,
    Problem18ClaudeIMPPivot20261001.rowStart]
  ring

def nativeMatrixBaseExpr : Expr :=
  expression Problem18IMPTensorGather20261002.cols canonical.e
    nativeMatrixBaseSize

theorem nativeMatrixBaseExpr_eval {B n e : Nat} {sigma : Env}
    (hn : sigma.vars Problem18IMPTensorGather20261002.cols=n)
    (he : sigma.vars canonical.e=e)
    (hb : majorant nativeMatrixBaseSize n e<B) :
    nativeMatrixBaseExpr.evalB B sigma=
      some (e+1+Problem18IMPBoundaryCyclicLayout20261002.matrix n*e) := by
  have h:=expression_eval nativeMatrixBaseSize
    Problem18IMPTensorGather20261002.cols canonical.e hn he hb
  simpa [nativeMatrixBaseExpr,nativeMatrixBaseSize,value,
    matrixSize_value] using h

def modulusCopySetup : Com := assignAll
  [(copyCount,.var canonical.e),(externalBase,.lit 0),(nativeBase,.lit 0)]
def modulusCopy : Com :=
  .seq modulusCopySetup (renameCom bankSwap copyGram)

def boundaryGather : Com :=
  .seq (.assign Problem18IMPTensorGatherStore20261002.dest sourceExpr) gatherProgram

def gramLayoutSetup : Com := assignAll
  [(Problem18P34AssemblyMatrixGramSetup20261003.height,
      .var Problem18P36LargeCovariantController20261003.dimC),
   (Problem18P34AssemblyMatrixGramSetup20261003.width,
      .var Problem18IMPTensorGather20261002.cols),
   (Problem18P34AssemblyMatrixGramSetup20261003.adj,plainAdjointExpr),
   (Problem18P34AssemblyMatrixGramSetup20261003.src,sourceExpr),
   (Problem18P34AssemblyMatrixGramSetup20261003.dst,destinationExpr),
   (Problem18P34AssemblyMatrixGramSetup20261003.work,gramWorkExpr),
   (Problem18P34AssemblyMatrixGramSetup20261003.ws,plainAdjointExpr)]

def nativeCopySetup : Com := assignAll
  [(copyCount,squareCellsExpr),(externalBase,destinationExpr),
   (nativeBase,nativeMatrixBaseExpr)]

noncomputable def boundaryController : Com :=
  .seq modulusCopy <| .seq boundaryGather <| .seq gramLayoutSetup <|
  .seq gramProgram <| .seq nativeCopySetup nativeTail
/-- Full fixed native tail: concrete product-buffer installation followed by the
completed uniform sweep and terminal decision. -/
theorem nativeTail_run {B n sourceBase : Nat}
    {S : Matrix (Fin n) (Fin n) K} (sigma : Env)
    (hS : Slots F canonical Problem18IMPBoundaryPhaseState20261002.workspaceName
      (Problem18IMPBoundaryCyclicLayout20261002.slots n) B sigma)
    (hv : ValidMemory F B sigma)
    (hn : n<B)
    (hcountB : n*n*F.e<B)
    (hworkspace : sigma.vars Problem18IMPBoundaryPhaseState20261002.workspaceName=F.e+1)
    (hcols : sigma.vars Problem18IMPTensorGather20261002.cols=n)
    (hcount : sigma.vars copyCount=n*n*F.e)
    (hsource : sigma.vars externalBase=sourceBase)
    (htarget : sigma.vars nativeBase=F.e+1+matrix n*F.e)
    (hsourceB : sourceBase+n*n*F.e<B)
    (htargetB : F.e+1+matrix n*F.e+n*n*F.e<B)
    (hfitSource : sourceBase+n*n*F.e≤(sigma.arrs workBank).length)
    (hmod : sigma.vars canonical.modBase=0)
    (hlen : (sigma.arrs canonical.mem).length=F.e+1+Problem18IMPBoundaryCyclicLayout20261002.slots n*F.e)
    (hword : ∀k<n*n*F.e,(sigma.arrs workBank).getD (sourceBase+k) 0<B)
    (hprime : ∀k<n*n*F.e,(sigma.arrs workBank).getD (sourceBase+k) 0<F.p)
    (hmat : Problem18IMPMatrixMemory20261001.matrix F (externalState sigma)
      sourceBase n n=S)
    (hb : Problem18IMPBoundarySweepStep20261002.WordBounds B n F.e)
    (hterminal : Problem18IMPBoundarySizeExpressions20261002.majorant
      Problem18P36BoundarySquarefree20261002.terminalBound n F.e<B) :
    ∃tau,Run B nativeTail sigma tau
        (20*(n*n*F.e)+12+Problem18P35BoundaryCompleteNative20261003.cost F n) ∧
      Slots F canonical Problem18IMPPolynomialProductCall20261002.WS
        (Problem18IMPBoundaryCyclicLayout20261002.slots n) B tau ∧
      (tau.vars Problem18P36BoundaryDecision20261002.resultReg=1 ↔
        Problem18CyclicBoundaryRecognizer20261002.guardedRegularCheck S=true) ∧
      tau.inp=sigma.inp ∧ tau.out=sigma.out := by
  obtain ⟨rho,hr,hcore,hi,ho⟩:=copyGram_to_core F sigma hS hv hn hcountB hworkspace hcols
    hcount hsource htarget hsourceB htargetB hfitSource hmod hlen hword hprime hmat
  obtain ⟨tau,ht,hslots,hresult,hti,hto⟩:=
    Problem18P35BoundaryCompleteNative20261003.run_at F hcore hb hterminal
  refine ⟨tau,?_,hslots,hresult,hti.trans hi,hto.trans ho⟩
  simpa [nativeTail] using hr.seq ht
end Mathproof.Problem18P36BoundaryRoutedController20261003

namespace Mathproof.Problem18P36BoundaryRoutedController20261003

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPMatrixMemory20261001
open Problem18ClaudeIMPSlots20261001 Problem18IMPBoundaryCyclicLayout20261002

variable {K : Type} [Field K] [Fintype K]

/-! ## Exact controller assembly

The following lemmas close the previously implicit prefix of the routed
boundary lane. In particular, the modulus copy is an actual execution of the
fixed copy loop into the external bank; it is not represented by a prepared
state or by an abstract loader.
-/

def modulusSetupState (F : FieldPresentation K) (sigma : Env) : Env :=
  ((sigma.setVar copyCount F.e).setVar externalBase 0).setVar nativeBase 0

theorem modulusCopySetup_run {B : Nat} (F : FieldPresentation K) (sigma : Env)
    (he : sigma.vars canonical.e=F.e) (heB : F.e<B) :
    Run B modulusCopySetup sigma (modulusSetupState F sigma) 7 := by
  have ee : (Expr.var canonical.e).evalB B sigma=some F.e := by
    rw [evalB_var_iff,he]
    exact ⟨rfl,heB⟩
  have ez1 : (Expr.lit 0).evalB B (sigma.setVar copyCount F.e)=some 0 :=
    evalB_lit (by omega)
  have ez2 : (Expr.lit 0).evalB B
      ((sigma.setVar copyCount F.e).setVar externalBase 0)=some 0 :=
    evalB_lit (by omega)
  exact ((Run.assign ee).seq ((Run.assign ez1).seq
    ((Run.assign ez2).seq Run.skip))).mono (by
      simp [modulusCopySetup,assignAll,modulusSetupState,Expr.size])

structure ModulusCopyInput {K : Type} [Field K] [Fintype K]
    (F : FieldPresentation K) (B : Nat) (sigma : Env) : Prop where
  nativeValid : ValidMemory F B sigma
  modBase_zero : sigma.vars canonical.modBase=0
  work_word : (sigma.arrs workBank).length<B
  work_fit : F.e≤(sigma.arrs workBank).length
  work_coefficients : ∀j<(sigma.arrs workBank).length,
    (sigma.arrs workBank).getD j 0<F.p

/-- The executable modulus prefix installs the canonical modulus in the
external work bank and establishes the complete field-memory invariant there.
It also leaves the native memory byte-for-byte unchanged. -/
theorem modulusCopy_run {K : Type} [Field K] [Fintype K]
    (F : FieldPresentation K) {B : Nat} (sigma : Env)
    (h : ModulusCopyInput F B sigma) :
    ∃tau, Run B modulusCopy sigma tau (20*F.e+13) ∧
      ValidMemory F B (externalState tau) ∧
      ((externalState tau).arrs canonical.mem).length=(sigma.arrs workBank).length ∧
      tau.arrs canonical.mem=sigma.arrs canonical.mem ∧
      (∀a,a≠workBank→tau.arrs a=sigma.arrs a) ∧
      (∀x,x≠copyIndex→x≠copyCount→x≠externalBase→x≠nativeBase→
        tau.vars x=sigma.vars x) ∧
      tau.inp=sigma.inp ∧ tau.out=sigma.out := by
  let rho:=modulusSetupState F sigma
  have heB : F.e<B:=h.nativeValid.degree_word
  have hsetup : Run B modulusCopySetup sigma rho 7 :=
    modulusCopySetup_run F sigma h.nativeValid.degree heB
  have hrhoe : rho.vars canonical.e=F.e := by
    simpa [rho,modulusSetupState,canonical,copyCount,externalBase,nativeBase] using
      h.nativeValid.degree
  have hcount : (externalState rho).vars copyCount=F.e := by
    simp [externalState,rho,modulusSetupState,copyCount,externalBase,nativeBase]
  have hsource : (externalState rho).vars externalBase=0 := by
    simp [externalState,rho,modulusSetupState,copyCount,externalBase,nativeBase]
  have htarget : (externalState rho).vars nativeBase=0 := by
    simp [externalState,rho,modulusSetupState,copyCount,externalBase,nativeBase]
  have hpB : F.p<B := by
    have hh:=h.nativeValid.arithmetic_word
    nlinarith
  have hsourceWord : ∀k<F.e,
      ((externalState rho).arrs workBank).getD (0+k) 0<B := by
    intro k hk
    have hkB : (sigma.arrs canonical.mem).getD k 0<B := (h.nativeValid.coefficients k (by
      have hf:=h.nativeValid.modulus_fit
      rw [h.modBase_zero] at hf
      omega)).trans hpB
    simpa [externalState,rho,modulusSetupState,bankSwap,workBank] using hkB
  obtain ⟨eta,hcopy,hcells,houtside,harrays,hvars,hi,ho⟩:=
    copyGram_run (B:=B) (n:=F.e) (sourceBase:=0) (targetBase:=0)
      (externalState rho) heB hcount hsource htarget
      (by omega)
      (by omega)
      (by simpa [externalState,rho,modulusSetupState,bankSwap,workBank,h.modBase_zero] using
        h.nativeValid.modulus_fit)
      (by simpa [externalState,rho,modulusSetupState,bankSwap,workBank] using h.work_fit)
      hsourceWord
  let tau:=renameEnv bankSwap eta
  have hrho : renameEnv bankSwap (externalState rho)=rho := by
    simpa [externalState,bankSwap] using renameEnv_symm bankSwap rho
  have htau : externalState tau=eta := by
    simpa [externalState,tau,bankSwap] using renameEnv_symm bankSwap eta
  have hrunCopy : Run B (renameCom bankSwap copyGram) rho tau (20*F.e+6) := by
    simpa [hrho,tau] using rename_run bankSwap hcopy
  have hetaLen : (eta.arrs canonical.mem).length=(sigma.arrs workBank).length := by
    calc
      (eta.arrs canonical.mem).length=
          ((externalState rho).arrs canonical.mem).length :=
        (run_frame hcopy).2.2.1 _
      _=(sigma.arrs workBank).length := by
        simp [externalState,rho,modulusSetupState,bankSwap,workBank]
  have hetaScratch : eta.arrs canonical.scratch=sigma.arrs canonical.scratch := by
    calc
      eta.arrs canonical.scratch=(externalState rho).arrs canonical.scratch :=
        harrays _ (by decide)
      _=sigma.arrs canonical.scratch := by
        change sigma.arrs (bankSwap.symm canonical.scratch)=sigma.arrs canonical.scratch
        congr 1
  have hetaMod : eta.vars canonical.modBase=0 := by
    rw [hvars _ (by decide)]
    simpa [externalState,rho,modulusSetupState,canonical,copyCount,externalBase,nativeBase]
      using h.modBase_zero
  have hetaE : eta.vars canonical.e=F.e := by
    rw [hvars _ (by decide)]
    exact hrhoe
  have hetaP : eta.vars canonical.p=F.p := by
    rw [hvars _ (by decide)]
    simpa [externalState,rho,modulusSetupState,canonical,copyCount,externalBase,nativeBase]
      using h.nativeValid.prime
  have hetaValid : ValidMemory F B eta := by
    refine {
      degree:=hetaE
      prime:=hetaP
      arithmetic_word:=h.nativeValid.arithmetic_word
      inverse_word:=h.nativeValid.inverse_word
      memory_word:=by rw [hetaLen];exact h.work_word
      scratch_word:=by rw [hetaScratch];exact h.nativeValid.scratch_word
      scratch_fit:=by rw [hetaScratch];exact h.nativeValid.scratch_fit
      modulus_fit:=by rw [hetaMod,hetaLen];simpa only [Nat.zero_add] using h.work_fit
      modulus_value:=?_
      coefficients:=?_ }
    · intro i
      unfold Problem18IMPFieldMultiplication20261001.sourceCoeff
      rw [hetaMod]
      rw [hcells i.val i.isLt]
      calc
        ((externalState rho).arrs workBank).getD (0+i.val) 0 =
            (sigma.arrs canonical.mem).getD i.val 0 := by
          simp [externalState,rho,modulusSetupState,bankSwap,workBank]
        _ = (F.modulus i).val := by
          simpa only [Problem18IMPFieldMultiplication20261001.sourceCoeff,
            h.modBase_zero,Nat.zero_add] using h.nativeValid.modulus_value i
    · intro j hj
      by_cases hlo:j<F.e
      · rw [show (eta.arrs canonical.mem).getD j 0=
          ((externalState rho).arrs workBank).getD j 0 by
            simpa only [Nat.zero_add] using hcells j hlo]
        simpa [externalState,rho,modulusSetupState,bankSwap,workBank] using
          h.nativeValid.coefficients j (by
          have hf:=h.nativeValid.modulus_fit
          rw [h.modBase_zero] at hf
          omega)
      · rw [houtside j (Or.inr (by omega))]
        apply h.work_coefficients j
        simpa [hetaLen] using hj
  refine ⟨tau,(hsetup.seq hrunCopy).mono (by omega),?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [htau] using hetaValid
  · simpa only [htau] using hetaLen
  · change eta.arrs (bankSwap canonical.mem)=sigma.arrs canonical.mem
    change eta.arrs workBank=sigma.arrs canonical.mem
    calc
      eta.arrs workBank=(externalState rho).arrs workBank := harrays _ (by decide)
      _=sigma.arrs canonical.mem := by
        simp [externalState,rho,modulusSetupState,bankSwap,workBank]
  · intro a ha
    change eta.arrs (bankSwap a)=sigma.arrs a
    by_cases hcan:a=canonical.mem
    · subst a
      simp [bankSwap,workBank]
      exact harrays workBank (by decide)
    · have hswap : bankSwap a≠canonical.mem := by
        intro hh
        have hback:=congrArg bankSwap hh
        simp [bankSwap,workBank] at hback
        exact ha hback
      rw [harrays _ hswap]
      simp [externalState,rho,modulusSetupState,bankSwap]
  · intro x hxi hxc hxe hxn
    change eta.vars x=sigma.vars x
    rw [hvars x hxi]
    simp [externalState,rho,modulusSetupState,hxc,hxe,hxn]
  · simpa [tau,renameEnv,externalState,rho,modulusSetupState] using hi
  · simpa [tau,renameEnv,externalState,rho,modulusSetupState] using ho

end Mathproof.Problem18P36BoundaryRoutedController20261003

namespace Mathproof.Problem18P36BoundaryRoutedController20261003

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPMatrixMemory20261001
open Problem18ClaudeIMPSlots20261001 Problem18IMPBoundaryCyclicLayout20261002
variable {K : Type} [Field K] [Fintype K]

def plainBase (e : Nat) : Nat := e+1
def rectangularCells (e d n : Nat) : Nat := e*(d*n)
def poweredBase (e d n : Nat) : Nat := plainBase e+rectangularCells e d n
def gatheredBase (e d n : Nat) : Nat := poweredBase e d n+rectangularCells e d n
def gramBase (e d n : Nat) : Nat := gatheredBase e d n+rectangularCells e d n
def gramScratchBase (e d n : Nat) : Nat := gramBase e d n+e*(n*n)

def gramSetupState (F : FieldPresentation K) (d n : Nat) (sigma : Env) : Env :=
  (((((((sigma.setVar Problem18P34AssemblyMatrixGramSetup20261003.height d).setVar
    Problem18P34AssemblyMatrixGramSetup20261003.width n).setVar
    Problem18P34AssemblyMatrixGramSetup20261003.adj (plainBase F.e)).setVar
    Problem18P34AssemblyMatrixGramSetup20261003.src (gatheredBase F.e d n)).setVar
    Problem18P34AssemblyMatrixGramSetup20261003.dst (gramBase F.e d n)).setVar
    Problem18P34AssemblyMatrixGramSetup20261003.work (gramScratchBase F.e d n)).setVar
    Problem18P34AssemblyMatrixGramSetup20261003.ws (plainBase F.e))

theorem gramSetupState_keep (F : FieldPresentation K) (d n : Nat) (sigma : Env)
    (x : String)
    (hheight : x≠Problem18P34AssemblyMatrixGramSetup20261003.height)
    (hwidth : x≠Problem18P34AssemblyMatrixGramSetup20261003.width)
    (hadj : x≠Problem18P34AssemblyMatrixGramSetup20261003.adj)
    (hsrc : x≠Problem18P34AssemblyMatrixGramSetup20261003.src)
    (hdst : x≠Problem18P34AssemblyMatrixGramSetup20261003.dst)
    (hwork : x≠Problem18P34AssemblyMatrixGramSetup20261003.work)
    (hws : x≠Problem18P34AssemblyMatrixGramSetup20261003.ws) :
    (gramSetupState F d n sigma).vars x=sigma.vars x := by
  simp [gramSetupState,hheight,hwidth,hadj,hsrc,hdst,hwork,hws]

theorem plainAdjointExpr_eval {B e : Nat} {sigma : Env}
    (he : sigma.vars canonical.e=e) (heB : e<B) (hep : e+1<B) :
    plainAdjointExpr.evalB B sigma=some (plainBase e) := by
  have ee : (Expr.var canonical.e).evalB B sigma=some e := by
    rw [evalB_var_iff,he]
    exact ⟨rfl,heB⟩
  exact evalB_bin ee (evalB_lit (by omega)) hep

theorem rectangularCellsExpr_eval {B e d n : Nat} {sigma : Env}
    (he : sigma.vars canonical.e=e)
    (hd : sigma.vars Problem18P36LargeCovariantController20261003.dimC=d)
    (hn : sigma.vars Problem18IMPTensorGather20261002.cols=n)
    (heB : e<B) (hdB : d<B) (hnB : n<B)
    (hdnB : d*n<B) (hrB : rectangularCells e d n<B) :
    rectangularCellsExpr.evalB B sigma=some (rectangularCells e d n) := by
  have ee : (Expr.var canonical.e).evalB B sigma=some e := by
    rw [evalB_var_iff,he];exact ⟨rfl,heB⟩
  have ed : (Expr.var Problem18P36LargeCovariantController20261003.dimC).evalB B sigma=
      some d := by rw [evalB_var_iff,hd];exact ⟨rfl,hdB⟩
  have en : (Expr.var Problem18IMPTensorGather20261002.cols).evalB B sigma=
      some n := by rw [evalB_var_iff,hn];exact ⟨rfl,hnB⟩
  exact evalB_bin ee (evalB_bin ed en hdnB) hrB

theorem poweredAdjointExpr_eval {B e d n : Nat} {sigma : Env}
    (hp : plainAdjointExpr.evalB B sigma=some (plainBase e))
    (hr : rectangularCellsExpr.evalB B sigma=some (rectangularCells e d n))
    (hb : poweredBase e d n<B) :
    poweredAdjointExpr.evalB B sigma=some (poweredBase e d n) :=
  evalB_bin hp hr hb

theorem sourceExpr_eval {B e d n : Nat} {sigma : Env}
    (hp : poweredAdjointExpr.evalB B sigma=some (poweredBase e d n))
    (hr : rectangularCellsExpr.evalB B sigma=some (rectangularCells e d n))
    (hb : gatheredBase e d n<B) :
    sourceExpr.evalB B sigma=some (gatheredBase e d n) :=
  evalB_bin hp hr hb

theorem squareCellsExpr_eval {B e n : Nat} {sigma : Env}
    (he : sigma.vars canonical.e=e)
    (hn : sigma.vars Problem18IMPTensorGather20261002.cols=n)
    (heB : e<B) (hnB : n<B) (hnnB : n*n<B) (hb : e*(n*n)<B) :
    squareCellsExpr.evalB B sigma=some (e*(n*n)) := by
  have ee : (Expr.var canonical.e).evalB B sigma=some e := by
    rw [evalB_var_iff,he];exact ⟨rfl,heB⟩
  have en : (Expr.var Problem18IMPTensorGather20261002.cols).evalB B sigma=
      some n := by rw [evalB_var_iff,hn];exact ⟨rfl,hnB⟩
  exact evalB_bin ee (evalB_bin en en hnnB) hb

theorem destinationExpr_eval {B e d n : Nat} {sigma : Env}
    (hs : sourceExpr.evalB B sigma=some (gatheredBase e d n))
    (hr : rectangularCellsExpr.evalB B sigma=some (rectangularCells e d n))
    (hb : gramBase e d n<B) :
    destinationExpr.evalB B sigma=some (gramBase e d n) :=
  evalB_bin hs hr hb

theorem gramWorkExpr_eval {B e d n : Nat} {sigma : Env}
    (hdst : destinationExpr.evalB B sigma=some (gramBase e d n))
    (hsq : squareCellsExpr.evalB B sigma=some (e*(n*n)))
    (hb : gramScratchBase e d n<B) :
    gramWorkExpr.evalB B sigma=some (gramScratchBase e d n) :=
  evalB_bin hdst hsq hb

/-- Exact execution of all seven fixed Gram-layout assignments. -/
theorem gramLayoutSetup_run {B d n : Nat} (F : FieldPresentation K) (sigma : Env)
    (he : sigma.vars canonical.e=F.e)
    (hd : sigma.vars Problem18P36LargeCovariantController20261003.dimC=d)
    (hn : sigma.vars Problem18IMPTensorGather20261002.cols=n)
    (heB : F.e<B) (hdB : d<B) (hnB : n<B)
    (hdnB : d*n<B) (hrB : rectangularCells F.e d n<B)
    (hpB : plainBase F.e<B) (hpowB : poweredBase F.e d n<B)
    (hsrcB : gatheredBase F.e d n<B) (hnnB : n*n<B)
    (hsqB : F.e*(n*n)<B) (hdstB : gramBase F.e d n<B)
    (hworkB : gramScratchBase F.e d n<B) :
    Run B gramLayoutSetup sigma (gramSetupState F d n sigma) 100 := by
  have noPlain (x : String) (he : canonical.e≠x) : NoVar x plainAdjointExpr := by
    simpa [NoVar,plainAdjointExpr] using he
  have noSource (x : String) (he : canonical.e≠x)
      (hd : Problem18P36LargeCovariantController20261003.dimC≠x)
      (hn : Problem18IMPTensorGather20261002.cols≠x) : NoVar x sourceExpr := by
    simp [NoVar,sourceExpr,poweredAdjointExpr,plainAdjointExpr,
      rectangularCellsExpr,he,hd,hn]
  have noDestination (x : String) (he : canonical.e≠x)
      (hd : Problem18P36LargeCovariantController20261003.dimC≠x)
      (hn : Problem18IMPTensorGather20261002.cols≠x) :
      NoVar x destinationExpr := by
    simp [NoVar,destinationExpr,sourceExpr,poweredAdjointExpr,plainAdjointExpr,
      rectangularCellsExpr,he,hd,hn]
  have noWork (x : String) (he : canonical.e≠x)
      (hd : Problem18P36LargeCovariantController20261003.dimC≠x)
      (hn : Problem18IMPTensorGather20261002.cols≠x) : NoVar x gramWorkExpr := by
    simp [NoVar,gramWorkExpr,destinationExpr,sourceExpr,poweredAdjointExpr,
      squareCellsExpr,plainAdjointExpr,rectangularCellsExpr,he,hd,hn]
  have ep:=plainAdjointExpr_eval he heB hpB
  have er:=rectangularCellsExpr_eval he hd hn heB hdB hnB hdnB hrB
  have epow:=poweredAdjointExpr_eval ep er hpowB
  have esrc:=sourceExpr_eval epow er hsrcB
  have esq:=squareCellsExpr_eval he hn heB hnB hnnB hsqB
  have edst:=destinationExpr_eval esrc er hdstB
  have ework:=gramWorkExpr_eval edst esq hworkB
  have hdv : (Expr.var Problem18P36LargeCovariantController20261003.dimC).evalB B sigma=
      some d := by rw [evalB_var_iff,hd];exact ⟨rfl,hdB⟩
  let s1:=sigma.setVar Problem18P34AssemblyMatrixGramSetup20261003.height d
  have hnv0 : (Expr.var Problem18IMPTensorGather20261002.cols).evalB B sigma=some n := by
    rw [evalB_var_iff,hn];exact ⟨rfl,hnB⟩
  have hnv : (Expr.var Problem18IMPTensorGather20261002.cols).evalB B s1=some n := by
    simpa [s1,Problem18P34AssemblyMatrixGramSetup20261003.height,
      Problem18IMPTensorGather20261002.cols] using hnv0
  let s2:=s1.setVar Problem18P34AssemblyMatrixGramSetup20261003.width n
  have ep2 : plainAdjointExpr.evalB B s2=some (plainBase F.e) := by
    unfold s2 s1
    rw [Problem18ClaudeIMPSlots20261001.evalB_setVar_noVar plainAdjointExpr
      (noPlain _ (by decide))]
    rw [Problem18ClaudeIMPSlots20261001.evalB_setVar_noVar plainAdjointExpr
      (noPlain _ (by decide))]
    exact ep
  let s3:=s2.setVar Problem18P34AssemblyMatrixGramSetup20261003.adj (plainBase F.e)
  have esrc3 : sourceExpr.evalB B s3=some (gatheredBase F.e d n) := by
    unfold s3 s2 s1
    rw [Problem18ClaudeIMPSlots20261001.evalB_setVar_noVar sourceExpr
      (noSource _ (by decide) (by decide) (by decide))]
    rw [Problem18ClaudeIMPSlots20261001.evalB_setVar_noVar sourceExpr
      (noSource _ (by decide) (by decide) (by decide))]
    rw [Problem18ClaudeIMPSlots20261001.evalB_setVar_noVar sourceExpr
      (noSource _ (by decide) (by decide) (by decide))]
    exact esrc
  let s4:=s3.setVar Problem18P34AssemblyMatrixGramSetup20261003.src (gatheredBase F.e d n)
  have edst4 : destinationExpr.evalB B s4=some (gramBase F.e d n) := by
    unfold s4 s3 s2 s1
    rw [Problem18ClaudeIMPSlots20261001.evalB_setVar_noVar destinationExpr
      (noDestination _ (by decide) (by decide) (by decide))]
    rw [Problem18ClaudeIMPSlots20261001.evalB_setVar_noVar destinationExpr
      (noDestination _ (by decide) (by decide) (by decide))]
    rw [Problem18ClaudeIMPSlots20261001.evalB_setVar_noVar destinationExpr
      (noDestination _ (by decide) (by decide) (by decide))]
    rw [Problem18ClaudeIMPSlots20261001.evalB_setVar_noVar destinationExpr
      (noDestination _ (by decide) (by decide) (by decide))]
    exact edst
  let s5:=s4.setVar Problem18P34AssemblyMatrixGramSetup20261003.dst (gramBase F.e d n)
  have ework5 : gramWorkExpr.evalB B s5=some (gramScratchBase F.e d n) := by
    unfold s5 s4 s3 s2 s1
    rw [Problem18ClaudeIMPSlots20261001.evalB_setVar_noVar gramWorkExpr
      (noWork _ (by decide) (by decide) (by decide))]
    rw [Problem18ClaudeIMPSlots20261001.evalB_setVar_noVar gramWorkExpr
      (noWork _ (by decide) (by decide) (by decide))]
    rw [Problem18ClaudeIMPSlots20261001.evalB_setVar_noVar gramWorkExpr
      (noWork _ (by decide) (by decide) (by decide))]
    rw [Problem18ClaudeIMPSlots20261001.evalB_setVar_noVar gramWorkExpr
      (noWork _ (by decide) (by decide) (by decide))]
    rw [Problem18ClaudeIMPSlots20261001.evalB_setVar_noVar gramWorkExpr
      (noWork _ (by decide) (by decide) (by decide))]
    exact ework
  let s6:=s5.setVar Problem18P34AssemblyMatrixGramSetup20261003.work (gramScratchBase F.e d n)
  have ep6 : plainAdjointExpr.evalB B s6=some (plainBase F.e) := by
    unfold s6 s5 s4 s3 s2 s1
    rw [Problem18ClaudeIMPSlots20261001.evalB_setVar_noVar plainAdjointExpr
      (noPlain _ (by decide))]
    rw [Problem18ClaudeIMPSlots20261001.evalB_setVar_noVar plainAdjointExpr
      (noPlain _ (by decide))]
    rw [Problem18ClaudeIMPSlots20261001.evalB_setVar_noVar plainAdjointExpr
      (noPlain _ (by decide))]
    rw [Problem18ClaudeIMPSlots20261001.evalB_setVar_noVar plainAdjointExpr
      (noPlain _ (by decide))]
    rw [Problem18ClaudeIMPSlots20261001.evalB_setVar_noVar plainAdjointExpr
      (noPlain _ (by decide))]
    rw [Problem18ClaudeIMPSlots20261001.evalB_setVar_noVar plainAdjointExpr
      (noPlain _ (by decide))]
    exact ep
  exact ((Run.assign hdv).seq ((Run.assign hnv).seq ((Run.assign ep2).seq
    ((Run.assign esrc3).seq ((Run.assign edst4).seq ((Run.assign ework5).seq
      ((Run.assign ep6).seq Run.skip))))))).mono (by
        simp [gramLayoutSetup,assignAll,gramSetupState,s1,s2,s3,s4,s5,s6,
          plainAdjointExpr,rectangularCellsExpr,poweredAdjointExpr,sourceExpr,
          squareCellsExpr,destinationExpr,gramWorkExpr,Expr.size])

end Mathproof.Problem18P36BoundaryRoutedController20261003

namespace Mathproof.Problem18P36BoundaryRoutedController20261003

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001
open Problem18IMPMatrixMemory20261001 Problem18ClaudeIMPSlots20261001
open Problem18TensorSorting20261001 Problem18TensorGatherRefinement20261002
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- Strong transported gather theorem. Unlike the earlier matrix-only wrapper,
this retains the field/slot invariant and the exact memory frames needed by the
following Gram controller. -/
theorem gather_full_run (F : FieldPresentation K)
    {B S a b c : Nat} {WS : String} (sigma : Env)
    (sourceBase targetBase : Nat) (o : Order)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (A : RectTensor a b c K)
    (hl : (parameters sourceBase o a b c F.e).loaded (externalState sigma))
    (hp : (parameters sourceBase o a b c F.e).bounded B)
    (hn : a*b*c*F.e<B)
    (hN : (externalState sigma).vars Problem18IMPTensorGather20261002.total=
      a*b*c*F.e)
    (htarget : (externalState sigma).vars
      Problem18IMPTensorGatherStore20261002.dest=targetBase)
    (hdest : targetBase+a*b*c*F.e≤
      ((externalState sigma).arrs canonical.mem).length)
    (hfit : sourceBase+a*b*c*F.e≤
      ((externalState sigma).arrs tensorBank).length)
    (hsourceWord : ((externalState sigma).arrs tensorBank).length<B)
    (hsourceValues : ∀x<((externalState sigma).arrs tensorBank).length,
      ((externalState sigma).arrs tensorBank).getD x 0<F.p)
    (hmem : ∀x<a*b*c*F.e,
      ((externalState sigma).arrs tensorBank).getD (sourceBase+x) 0=
        (tensorCoordinates F A).getD x 0)
    (hv : ValidMemory F B (externalState sigma))
    (hs : Slots F canonical WS S B (externalState sigma))
    (hws : WS≠Problem18IMPTensorGather20261002.index)
    (hmod : targetBase+a*b*c*F.e≤
        (externalState sigma).vars canonical.modBase ∨
      (externalState sigma).vars canonical.modBase+F.e≤targetBase) :
    ∃tau,Run B gatherProgram sigma tau (210*(a*b*c*F.e+1)) ∧
      ValidMemory F B (externalState tau) ∧
      Slots F canonical WS S B (externalState tau) ∧
      matrix F (externalState tau) targetBase (shape o a b c).2.2
        ((shape o a b c).1*(shape o a b c).2.1)=
          (tensorEquiv o A).submatrix id finProdFinEquiv.symm ∧
      (∀j<((externalState sigma).arrs canonical.mem).length,
        (j<targetBase ∨ targetBase+a*b*c*F.e≤j) →
        ((externalState tau).arrs canonical.mem).getD j 0=
          ((externalState sigma).arrs canonical.mem).getD j 0) ∧
      (∀x,x≠Problem18IMPTensorGather20261002.index→
        tau.vars x=sigma.vars x) ∧
      tau.arrs canonical.mem=sigma.arrs canonical.mem ∧
      (∀arr,arr≠workBank→tau.arrs arr=sigma.arrs arr) ∧
      tau.inp=sigma.inp ∧ tau.out=sigma.out := by
  obtain ⟨eta,hr,hvalid,hslots,hmat,hframe,hregs,harr,hi,ho⟩:=
    Problem18P34AssemblyMatrixGatherSemantic20261003.run F
      (externalState sigma) sourceBase targetBase o ha hb hc A hl hp hn hN
      htarget hdest hfit hsourceWord hsourceValues hmem hv hs hws hmod
  let tau:=renameEnv bankSwap eta
  have hsigma : renameEnv bankSwap (externalState sigma)=sigma := by
    simpa [externalState,bankSwap] using renameEnv_symm bankSwap sigma
  have htau : externalState tau=eta := by
    simpa [externalState,tau,bankSwap] using renameEnv_symm bankSwap eta
  refine ⟨tau,?_,by simpa only [htau] using hvalid,
    by simpa only [htau] using hslots,by simpa only [htau] using hmat,
    by simpa only [htau] using hframe,?_,?_,?_,?_,?_⟩
  · simpa [gatherProgram,hsigma] using rename_run bankSwap hr
  · intro x hx
    simpa [tau,renameEnv] using hregs x hx
  · change eta.arrs (bankSwap canonical.mem)=sigma.arrs canonical.mem
    change eta.arrs workBank=sigma.arrs canonical.mem
    calc
      eta.arrs workBank=(externalState sigma).arrs workBank := harr workBank (by decide)
      _=sigma.arrs canonical.mem := by simp [externalState,bankSwap,workBank]
  · intro arr ha
    change eta.arrs (bankSwap arr)=sigma.arrs arr
    by_cases hc:arr=canonical.mem
    · subst arr
      simp [bankSwap,workBank]
      exact harr workBank (by decide)
    · have hs : bankSwap arr≠canonical.mem := by
        intro hh
        have hback:=congrArg bankSwap hh
        simp [bankSwap,workBank] at hback
        exact ha hback
      rw [harr _ hs]
      simp [externalState,bankSwap]
  · simpa [tau,renameEnv] using hi
  · simpa [tau,renameEnv] using ho

end Mathproof.Problem18P36BoundaryRoutedController20261003

namespace Mathproof.Problem18P36BoundaryRoutedController20261003

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPMatrixMemory20261001
open Problem18ClaudeIMPSlots20261001
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- Full transported P34 ordinary-Gram contract, retaining every invariant and
frame needed by the unitary continuation and native tail. -/
theorem ordinaryGram_full_run (F : FieldPresentation K)
    {B S d n : Nat} (sigma : Env)
    (h : OrdinaryReady F B S d n sigma) :
    ∃tau, Run B ordinaryGram sigma tau
        (Problem18P34AssemblyMatrixGram20261003.cost F.e d n) ∧
      ValidMemory F B (externalState tau) ∧
      Slots F canonical Problem18P34AssemblyMatrixGramSetup20261003.ws
        S B (externalState tau) ∧
      matrix F (externalState tau)
        ((externalState sigma).vars Problem18P34AssemblyMatrixGramSetup20261003.dst)
        n n =
        (matrix F (externalState sigma)
          ((externalState sigma).vars Problem18P34AssemblyMatrixGramSetup20261003.src)
          d n).transpose *
        matrix F (externalState sigma)
          ((externalState sigma).vars Problem18P34AssemblyMatrixGramSetup20261003.src)
          d n ∧
      matrix F (externalState tau)
        ((externalState sigma).vars Problem18P34AssemblyMatrixGramSetup20261003.adj)
        n d =
        (matrix F (externalState sigma)
          ((externalState sigma).vars Problem18P34AssemblyMatrixGramSetup20261003.src)
          d n).transpose ∧
      (∀j<((externalState sigma).arrs canonical.mem).length,
        (j<(externalState sigma).vars Problem18P34AssemblyMatrixGramSetup20261003.adj ∨
          (externalState sigma).vars Problem18P34AssemblyMatrixGramSetup20261003.adj+
            F.e*(d*n)≤j) →
        (j<(externalState sigma).vars Problem18P34AssemblyMatrixGramSetup20261003.dst ∨
          (externalState sigma).vars Problem18P34AssemblyMatrixGramSetup20261003.dst+
            F.e*(n*n)≤j) →
        (j<(externalState sigma).vars Problem18P34AssemblyMatrixGramSetup20261003.work ∨
          (externalState sigma).vars Problem18P34AssemblyMatrixGramSetup20261003.work+
            3*F.e≤j) →
        ((externalState tau).arrs canonical.mem).getD j 0=
          ((externalState sigma).arrs canonical.mem).getD j 0) ∧
      (∀arr,(tau.arrs arr).length=(sigma.arrs arr).length) ∧
      tau.arrs canonical.mem=sigma.arrs canonical.mem ∧
      tau.inp=sigma.inp ∧ tau.out=sigma.out := by
  obtain ⟨eta,hr,hvalid,hslots,hgram,htranspose,hframe,hlens,hi,ho⟩:=
    Problem18P34AssemblyMatrixGram20261003.run F (externalState sigma) h
  let tau:=renameEnv bankSwap eta
  have hsigma : renameEnv bankSwap (externalState sigma)=sigma := by
    simpa [externalState,bankSwap] using renameEnv_symm bankSwap sigma
  have htau : externalState tau=eta := by
    simpa [externalState,tau,bankSwap] using renameEnv_symm bankSwap eta
  have hrun : Run B ordinaryGram sigma tau
      (Problem18P34AssemblyMatrixGram20261003.cost F.e d n) := by
    simpa [ordinaryGram,hsigma] using rename_run bankSwap hr
  refine ⟨tau,hrun,by simpa only [htau] using hvalid,
    by simpa only [htau] using hslots,by simpa only [htau] using hgram,
    by simpa only [htau] using htranspose,by simpa only [htau] using hframe,
    ?_,?_,?_,?_⟩
  · intro arr
    change (eta.arrs (bankSwap arr)).length=(sigma.arrs arr).length
    rw [hlens]
    simp [externalState,bankSwap]
  · exact (run_frame hrun).2.1 canonical.mem (by
      simp [ordinaryGram,renameCom,arrayWrites,bankSwap,workBank]
      decide)
  · simpa [tau,renameEnv] using hi
  · simpa [tau,renameEnv] using ho

end Mathproof.Problem18P36BoundaryRoutedController20261003

namespace Mathproof.Problem18P36BoundaryRoutedController20261003

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPMatrixMemory20261001
open Problem18ClaudeIMPSlots20261001
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- Full transported P34 unitary-Gram contract. -/
theorem unitaryGram_full_run (F : FieldPresentation K)
    {B S d n : Nat} (sigma : Env)
    (h : Problem18P34AssemblyMatrixMultiply20261003.Input F B S d n
      (externalState sigma))
    (hp : Problem18IMPMatrixPowerMap20261001.Input F B (externalState sigma))
    (hcount : (externalState sigma).vars
      Problem18IMPMatrixPowerMap20261001.count=n*d)
    (hout : (externalState sigma).vars
      Problem18IMPMatrixPowerMap20261001.outputBase=
        (externalState sigma).vars Problem18P34AssemblyMatrixGramSetup20261003.adj)
    (htrans : matrix F (externalState sigma)
      ((externalState sigma).vars Problem18IMPMatrixPowerMap20261001.inputBase)
      n d =
      (matrix F (externalState sigma)
        ((externalState sigma).vars Problem18P34AssemblyMatrixGramSetup20261003.src)
        d n).transpose) :
    ∃tau,Run B unitaryGram sigma tau
      (((Problem18IMPMatrixPowerMap20261001.stepCost F.e
          ((externalState sigma).vars canonical.exp)+4)*(n*d)+6)+
        (15+Problem18IMPMatrixProductLoop20261001.cost F.e n d n)) ∧
      ValidMemory F B (externalState tau) ∧
      Slots F canonical Problem18P34AssemblyMatrixGramSetup20261003.ws
        S B (externalState tau) ∧
      matrix F (externalState tau)
        ((externalState sigma).vars Problem18P34AssemblyMatrixGramSetup20261003.dst)
        n n =
        ((matrix F (externalState sigma)
          ((externalState sigma).vars Problem18P34AssemblyMatrixGramSetup20261003.src)
          d n).transpose.map
            (fun x=>x^(externalState sigma).vars canonical.exp)) *
        matrix F (externalState sigma)
          ((externalState sigma).vars Problem18P34AssemblyMatrixGramSetup20261003.src)
          d n ∧
      (∀arr,(tau.arrs arr).length=(sigma.arrs arr).length) ∧
      tau.arrs canonical.mem=sigma.arrs canonical.mem ∧
      tau.inp=sigma.inp ∧ tau.out=sigma.out := by
  obtain ⟨eta,hr,hvalid,hslots,hgram,-,hlens,hi,ho⟩:=
    Problem18P34AssemblyMatrixUnitaryGram20261003.run F
      (externalState sigma) h hp hcount hout htrans
  let tau:=renameEnv bankSwap eta
  have hsigma : renameEnv bankSwap (externalState sigma)=sigma := by
    simpa [externalState,bankSwap] using renameEnv_symm bankSwap sigma
  have htau : externalState tau=eta := by
    simpa [externalState,tau,bankSwap] using renameEnv_symm bankSwap eta
  have hrun : Run B unitaryGram sigma tau
      (((Problem18IMPMatrixPowerMap20261001.stepCost F.e
          ((externalState sigma).vars canonical.exp)+4)*(n*d)+6)+
        (15+Problem18IMPMatrixProductLoop20261001.cost F.e n d n)) := by
    simpa [unitaryGram,hsigma] using rename_run bankSwap hr
  refine ⟨tau,hrun,by simpa only [htau] using hvalid,
    by simpa only [htau] using hslots,by simpa only [htau] using hgram,?_,?_,?_,?_⟩
  · intro arr
    change (eta.arrs (bankSwap arr)).length=(sigma.arrs arr).length
    rw [hlens]
    simp [externalState,bankSwap]
  · exact (run_frame hrun).2.1 canonical.mem (by
      simp [unitaryGram,renameCom,arrayWrites,bankSwap,workBank]
      decide)
  · simpa [tau,renameEnv] using hi
  · simpa [tau,renameEnv] using ho

end Mathproof.Problem18P36BoundaryRoutedController20261003

namespace Mathproof.Problem18P36BoundaryRoutedController20261003

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPBoundarySizeExpressions20261002
variable {K : Type} [Field K] [Fintype K]

def nativeSetupState (F : FieldPresentation K) (d n : Nat) (sigma : Env) : Env :=
  ((sigma.setVar copyCount (n*n*F.e)).setVar externalBase
    (gramBase F.e d n)).setVar nativeBase
      (F.e+1+Problem18IMPBoundaryCyclicLayout20261002.matrix n*F.e)

/-- Exact execution of the three native-layout assignments. -/
theorem nativeCopySetup_run {B d n : Nat} (F : FieldPresentation K) (sigma : Env)
    (he : sigma.vars canonical.e=F.e)
    (hn : sigma.vars Problem18IMPTensorGather20261002.cols=n)
    (heB : F.e<B) (hnB : n<B) (hnnB : n*n<B)
    (hsquareB : n*n*F.e<B)
    (hdst : destinationExpr.evalB B sigma=some (gramBase F.e d n))
    (hmatrix : majorant nativeMatrixBaseSize n F.e<B) :
    Run B nativeCopySetup sigma (nativeSetupState F d n sigma) 10000 := by
  have esq:=squareCellsExpr_eval he hn heB hnB hnnB (by simpa [Nat.mul_comm] using hsquareB)
  have enative:=nativeMatrixBaseExpr_eval hn he hmatrix
  let s1:=sigma.setVar copyCount (F.e*(n*n))
  have edst1 : destinationExpr.evalB B s1=some (gramBase F.e d n) := by
    unfold s1
    rw [Problem18ClaudeIMPSlots20261001.evalB_setVar_noVar destinationExpr (by
      simp [Problem18ClaudeIMPSlots20261001.NoVar,destinationExpr,sourceExpr,
        poweredAdjointExpr,plainAdjointExpr,
        rectangularCellsExpr,copyCount,canonical,
        Problem18P36LargeCovariantController20261003.dimC,
        Problem18IMPTensorGather20261002.cols])]
    exact hdst
  let s2:=s1.setVar externalBase (gramBase F.e d n)
  have enative2 : nativeMatrixBaseExpr.evalB B s2=
      some (F.e+1+Problem18IMPBoundaryCyclicLayout20261002.matrix n*F.e) := by
    unfold s2 s1
    rw [Problem18ClaudeIMPSlots20261001.evalB_setVar_noVar nativeMatrixBaseExpr (by
      exact expression_noVar nativeMatrixBaseSize _ _ _ (by decide) (by decide))]
    rw [Problem18ClaudeIMPSlots20261001.evalB_setVar_noVar nativeMatrixBaseExpr (by
      exact expression_noVar nativeMatrixBaseSize _ _ _ (by decide) (by decide))]
    exact enative
  have hr := (Run.assign (x:=copyCount) esq).seq
    ((Run.assign (x:=externalBase) edst1).seq
      ((Run.assign (x:=nativeBase) enative2).seq Run.skip))
  have hr' : Run B nativeCopySetup sigma (nativeSetupState F d n sigma)
      ((1+squareCellsExpr.size)+((1+destinationExpr.size)+
        ((1+nativeMatrixBaseExpr.size)+1))) := by
    simpa [nativeCopySetup,assignAll,nativeSetupState,s1,s2,
      Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hr
  exact hr'.mono (by
    simp [squareCellsExpr,destinationExpr,sourceExpr,poweredAdjointExpr,
      plainAdjointExpr,rectangularCellsExpr,nativeMatrixBaseExpr,
      nativeMatrixBaseSize,matrixSize,scratchEndSize,maxLengthSize,capacitySize,
      expression,Expr.size])

end Mathproof.Problem18P36BoundaryRoutedController20261003

namespace Mathproof.Problem18P36BoundaryRoutedController20261003

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001
variable {K : Type} [Field K] [Fintype K]

def unitarySetupState (F : FieldPresentation K) (q d n : Nat) (sigma : Env) : Env :=
  (((((sigma.setVar canonical.exp q).setVar
    Problem18IMPMatrixPowerMap20261001.inputBase (plainBase F.e)).setVar
    Problem18IMPMatrixPowerMap20261001.outputBase (poweredBase F.e d n)).setVar
    Problem18IMPMatrixPowerMap20261001.count (n*d)).setVar
    Problem18P34AssemblyMatrixGramSetup20261003.adj (poweredBase F.e d n))

theorem unitarySetupState_keep (F : FieldPresentation K) (q d n : Nat)
    (sigma : Env) (x : String)
    (hexp : x≠canonical.exp)
    (hin : x≠Problem18IMPMatrixPowerMap20261001.inputBase)
    (hout : x≠Problem18IMPMatrixPowerMap20261001.outputBase)
    (hcount : x≠Problem18IMPMatrixPowerMap20261001.count)
    (hadj : x≠Problem18P34AssemblyMatrixGramSetup20261003.adj) :
    (unitarySetupState F q d n sigma).vars x=sigma.vars x := by
  simp [unitarySetupState,hexp,hin,hout,hcount,hadj]

theorem unitarySetupState_exp (F : FieldPresentation K) (q d n : Nat) (sigma : Env) :
    (unitarySetupState F q d n sigma).vars canonical.exp=q := by
  simp [unitarySetupState,canonical,Problem18IMPMatrixPowerMap20261001.inputBase,
    Problem18IMPMatrixPowerMap20261001.outputBase,Problem18IMPMatrixPowerMap20261001.count,
    Problem18P34AssemblyMatrixGramSetup20261003.adj]

theorem unitarySetupState_input (F : FieldPresentation K) (q d n : Nat) (sigma : Env) :
    (unitarySetupState F q d n sigma).vars
      Problem18IMPMatrixPowerMap20261001.inputBase=plainBase F.e := by
  simp [unitarySetupState,canonical,Problem18IMPMatrixPowerMap20261001.inputBase,
    Problem18IMPMatrixPowerMap20261001.outputBase,Problem18IMPMatrixPowerMap20261001.count,
    Problem18P34AssemblyMatrixGramSetup20261003.adj]

theorem unitarySetupState_output (F : FieldPresentation K) (q d n : Nat) (sigma : Env) :
    (unitarySetupState F q d n sigma).vars
      Problem18IMPMatrixPowerMap20261001.outputBase=poweredBase F.e d n := by
  simp [unitarySetupState,canonical,Problem18IMPMatrixPowerMap20261001.inputBase,
    Problem18IMPMatrixPowerMap20261001.outputBase,Problem18IMPMatrixPowerMap20261001.count,
    Problem18P34AssemblyMatrixGramSetup20261003.adj]

theorem unitarySetupState_count (F : FieldPresentation K) (q d n : Nat) (sigma : Env) :
    (unitarySetupState F q d n sigma).vars Problem18IMPMatrixPowerMap20261001.count=n*d := by
  simp [unitarySetupState,canonical,Problem18IMPMatrixPowerMap20261001.inputBase,
    Problem18IMPMatrixPowerMap20261001.outputBase,Problem18IMPMatrixPowerMap20261001.count,
    Problem18P34AssemblyMatrixGramSetup20261003.adj]

theorem unitarySetupState_adj (F : FieldPresentation K) (q d n : Nat) (sigma : Env) :
    (unitarySetupState F q d n sigma).vars Problem18P34AssemblyMatrixGramSetup20261003.adj=
      poweredBase F.e d n := by
  simp [unitarySetupState,canonical,Problem18IMPMatrixPowerMap20261001.inputBase,
    Problem18IMPMatrixPowerMap20261001.outputBase,Problem18IMPMatrixPowerMap20261001.count,
    Problem18P34AssemblyMatrixGramSetup20261003.adj]

/-- Exact execution of the q-power adapter between the plain Gram pass and the
unitary product pass. -/
theorem unitarySetup_run {B q d n : Nat} (F : FieldPresentation K) (sigma : Env)
    (he : sigma.vars canonical.e=F.e)
    (hq : sigma.vars "q"=q)
    (hd : sigma.vars Problem18P36LargeCovariantController20261003.dimC=d)
    (hn : sigma.vars Problem18IMPTensorGather20261002.cols=n)
    (heB : F.e<B) (hqB : q<B) (hdB : d<B) (hnB : n<B)
    (hdnB : d*n<B) (hrectB : rectangularCells F.e d n<B)
    (hplainB : plainBase F.e<B) (hpowerB : poweredBase F.e d n<B)
    (hndB : n*d<B) :
    Run B unitarySetup sigma (unitarySetupState F q d n sigma) 10000 := by
  have noPlain (x : String) (he : canonical.e≠x) : NoVar x plainAdjointExpr := by
    simpa [NoVar,plainAdjointExpr] using he
  have noPower (x : String) (he : canonical.e≠x)
      (hd : Problem18P36LargeCovariantController20261003.dimC≠x)
      (hn : Problem18IMPTensorGather20261002.cols≠x) :
      NoVar x poweredAdjointExpr := by
    simp [NoVar,poweredAdjointExpr,plainAdjointExpr,rectangularCellsExpr,he,hd,hn]
  have eqv : (Expr.var "q").evalB B sigma=some q := by
    rw [evalB_var_iff,hq]
    exact ⟨rfl,hqB⟩
  have eplain:=plainAdjointExpr_eval he heB hplainB
  have erect:=rectangularCellsExpr_eval he hd hn heB hdB hnB hdnB hrectB
  have epower:=poweredAdjointExpr_eval eplain erect hpowerB
  have en0 : (Expr.var Problem18IMPTensorGather20261002.cols).evalB B sigma=some n := by
    rw [evalB_var_iff,hn]
    exact ⟨rfl,hnB⟩
  have ed0 : (Expr.var Problem18P36LargeCovariantController20261003.dimC).evalB B sigma=some d := by
    rw [evalB_var_iff,hd]
    exact ⟨rfl,hdB⟩
  have ecount : (Expr.bin .mul
      (.var Problem18IMPTensorGather20261002.cols)
      (.var Problem18P36LargeCovariantController20261003.dimC)).evalB B sigma=
      some (n*d) := evalB_bin en0 ed0 hndB
  let s1:=sigma.setVar canonical.exp q
  have eplain1 : plainAdjointExpr.evalB B s1=some (plainBase F.e) := by
    unfold s1
    rw [Problem18ClaudeIMPSlots20261001.evalB_setVar_noVar plainAdjointExpr
      (noPlain _ (by decide))]
    exact eplain
  let s2:=s1.setVar Problem18IMPMatrixPowerMap20261001.inputBase (plainBase F.e)
  have epower2 : poweredAdjointExpr.evalB B s2=some (poweredBase F.e d n) := by
    unfold s2 s1
    rw [Problem18ClaudeIMPSlots20261001.evalB_setVar_noVar poweredAdjointExpr
      (noPower _ (by decide) (by decide) (by decide))]
    rw [Problem18ClaudeIMPSlots20261001.evalB_setVar_noVar poweredAdjointExpr
      (noPower _ (by decide) (by decide) (by decide))]
    exact epower
  let s3:=s2.setVar Problem18IMPMatrixPowerMap20261001.outputBase
    (poweredBase F.e d n)
  have ecount3 : (Expr.bin .mul
      (.var Problem18IMPTensorGather20261002.cols)
      (.var Problem18P36LargeCovariantController20261003.dimC)).evalB B s3=
      some (n*d) := by
    unfold s3 s2 s1
    rw [Problem18ClaudeIMPSlots20261001.evalB_setVar_noVar _ (by
      simp [NoVar,Problem18IMPMatrixPowerMap20261001.outputBase,
        Problem18IMPTensorGather20261002.cols,
        Problem18P36LargeCovariantController20261003.dimC])]
    rw [Problem18ClaudeIMPSlots20261001.evalB_setVar_noVar _ (by
      simp [NoVar,Problem18IMPMatrixPowerMap20261001.inputBase,
        Problem18IMPTensorGather20261002.cols,
        Problem18P36LargeCovariantController20261003.dimC])]
    rw [Problem18ClaudeIMPSlots20261001.evalB_setVar_noVar _ (by
      simp [NoVar,canonical,Problem18IMPTensorGather20261002.cols,
        Problem18P36LargeCovariantController20261003.dimC])]
    exact ecount
  let s4:=s3.setVar Problem18IMPMatrixPowerMap20261001.count (n*d)
  have epower4 : poweredAdjointExpr.evalB B s4=some (poweredBase F.e d n) := by
    unfold s4 s3 s2 s1
    rw [Problem18ClaudeIMPSlots20261001.evalB_setVar_noVar poweredAdjointExpr
      (noPower _ (by decide) (by decide) (by decide))]
    rw [Problem18ClaudeIMPSlots20261001.evalB_setVar_noVar poweredAdjointExpr
      (noPower _ (by decide) (by decide) (by decide))]
    rw [Problem18ClaudeIMPSlots20261001.evalB_setVar_noVar poweredAdjointExpr
      (noPower _ (by decide) (by decide) (by decide))]
    rw [Problem18ClaudeIMPSlots20261001.evalB_setVar_noVar poweredAdjointExpr
      (noPower _ (by decide) (by decide) (by decide))]
    exact epower
  exact ((Run.assign eqv).seq ((Run.assign eplain1).seq ((Run.assign epower2).seq
    ((Run.assign ecount3).seq ((Run.assign epower4).seq Run.skip))))).mono (by
      simp [unitarySetup,assignAll,unitarySetupState,s1,s2,s3,s4,
        poweredAdjointExpr,plainAdjointExpr,rectangularCellsExpr,Expr.size]
      )

end Mathproof.Problem18P36BoundaryRoutedController20261003

namespace Mathproof.Problem18P36BoundaryRoutedController20261003

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18ClaudeIMPSlots20261001
variable {K : Type} [Field K] [Fintype K]

/-- A zero-slot certificate is sufficient for the P34 matrix routines: their
actual byte regions are checked separately by their concrete Input records.
This avoids manufacturing an irrelevant large logical slot workspace. -/
theorem zeroSlots (F : FieldPresentation K) {B : Nat} {WS : String}
    (sigma : Env) (hv : ValidMemory F B sigma)
    (hmodfit : sigma.vars canonical.modBase+F.e+1≤
      (sigma.arrs canonical.mem).length)
    (hws : WS∉regNames canonical)
    (hwsB : sigma.vars WS≤(sigma.arrs canonical.mem).length)
    (hapart : sigma.vars canonical.modBase+F.e+1≤ sigma.vars WS)
    (hscratch : 16*(F.e+1)≤(sigma.arrs canonical.scratch).length)
    (hexp : sigma.vars canonical.exp<B) :
    Slots F canonical WS 0 B sigma := by
  have hbase : Base F canonical B sigma := {
    names:=canonical_valid
    degree:=hv.degree
    prime:=hv.prime
    arithmetic_word:=hv.arithmetic_word
    inverse_word:=hv.inverse_word
    memory_word:=hv.memory_word
    scratch_word:=hv.scratch_word
    scratch_fit:=hscratch
    modulus_fit:=hmodfit
    modulus_value:=by
      intro i
      simpa only [Problem18IMPFieldMultiplication20261001.sourceCoeff] using
        hv.modulus_value i
    exp_word:=hexp
    priv:=by decide }
  refine ⟨hbase,hws,?_,Or.inl hapart,?_,?_⟩
  · simpa using hwsB
  · intro s hs
    omega
  · have he:=hv.degree_word
    omega

end Mathproof.Problem18P36BoundaryRoutedController20261003

namespace Mathproof.Problem18P36BoundaryRoutedController20261003

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001
open Problem18ClaudeIMPSlots20261001 Problem18TensorSorting20261001
open Problem18TensorGatherRefinement20261002
open Problem18IMPBoundaryCyclicLayout20261002 Problem18IMPBoundarySizeExpressions20261002
variable {K : Type} [Field K] [Fintype K] [BEq K] [LawfulBEq K] [DecidableEq K]

def boundaryWidth (a b c : Nat) : Nat :=
  (shape (sortOrder a b c) a b c).2.1
def boundaryHeight (a b c : Nat) : Nat :=
  (shape (sortOrder a b c) a b c).2.2

/-- Concrete pre-boundary contract produced by the routed loader and
configureGather. Every field is a memory/layout fact about that literal state;
there is no supplied execution, branch callback, solver, or Gram oracle. -/
structure BoundaryInput (F : FieldPresentation K) (B a b c : Nat)
    (u : Bool) (q : Nat) (A : RectTensor a b c K) (sigma : Env) : Prop where
  a_pos : 0<a
  b_pos : 0<b
  c_pos : 0<c
  first : (shape (sortOrder a b c) a b c).1=1
  width_pos : 0<boundaryWidth a b c
  height_pos : 0<boundaryHeight a b c
  cells_eq : a*b*c=boundaryHeight a b c*boundaryWidth a b c
  nativeValid : ValidMemory F B sigma
  nativeSlots : Slots F canonical Problem18IMPBoundaryPhaseState20261002.workspaceName
    (Problem18IMPBoundaryCyclicLayout20261002.slots (boundaryWidth a b c)) B sigma
  workspace_eq : sigma.vars Problem18IMPBoundaryPhaseState20261002.workspaceName=F.e+1
  modBase_zero : sigma.vars canonical.modBase=0
  native_length : (sigma.arrs canonical.mem).length=
    F.e+1+Problem18IMPBoundaryCyclicLayout20261002.slots (boundaryWidth a b c)*F.e
  unitary_reg : sigma.vars "u"=u.toNat
  q_reg : sigma.vars "q"=q
  exponent_word : sigma.vars canonical.exp<B
  q_word : q<B
  cols_eq : sigma.vars Problem18IMPTensorGather20261002.cols=boundaryWidth a b c
  dimC_eq : sigma.vars Problem18P36LargeCovariantController20261003.dimC=
    boundaryHeight a b c
  total_eq : (externalState sigma).vars Problem18IMPTensorGather20261002.total=
    a*b*c*F.e
  gather_loaded : (parameters 0 (sortOrder a b c) a b c F.e).loaded
    (externalState sigma)
  gather_bounded : (parameters 0 (sortOrder a b c) a b c F.e).bounded B
  tensor_fit : a*b*c*F.e≤((externalState sigma).arrs tensorBank).length
  tensor_word : ((externalState sigma).arrs tensorBank).length<B
  tensor_coefficients : ∀x<((externalState sigma).arrs tensorBank).length,
    ((externalState sigma).arrs tensorBank).getD x 0<F.p
  tensor_value : ∀x<a*b*c*F.e,
    ((externalState sigma).arrs tensorBank).getD x 0=
      (tensorCoordinates F A).getD x 0
  work_word : (sigma.arrs workBank).length<B
  work_fit : gramScratchBase F.e (boundaryHeight a b c)
      (boundaryWidth a b c)+3*F.e≤(sigma.arrs workBank).length
  work_coefficients : ∀j<(sigma.arrs workBank).length,
    (sigma.arrs workBank).getD j 0<F.p
  degree_word : F.e<B
  height_word : boundaryHeight a b c<B
  width_word : boundaryWidth a b c<B
  height_width_word : boundaryHeight a b c*boundaryWidth a b c<B
  rectangular_word : rectangularCells F.e (boundaryHeight a b c)
      (boundaryWidth a b c)<B
  plain_word : plainBase F.e<B
  powered_word : poweredBase F.e (boundaryHeight a b c)
      (boundaryWidth a b c)<B
  gathered_word : gatheredBase F.e (boundaryHeight a b c)
      (boundaryWidth a b c)<B
  square_word : boundaryWidth a b c*boundaryWidth a b c<B
  square_cells_word : F.e*(boundaryWidth a b c*boundaryWidth a b c)<B
  gram_word : gramBase F.e (boundaryHeight a b c)
      (boundaryWidth a b c)<B
  scratch_word : gramScratchBase F.e (boundaryHeight a b c)
      (boundaryWidth a b c)<B
  source_segment_word : gramBase F.e (boundaryHeight a b c)
      (boundaryWidth a b c)+
        boundaryWidth a b c*boundaryWidth a b c*F.e<B
  native_segment_word : F.e+1+
      matrix (boundaryWidth a b c)*F.e+
      boundaryWidth a b c*boundaryWidth a b c*F.e<B
  native_base_majorant : majorant nativeMatrixBaseSize
      (boundaryWidth a b c) F.e<B
  boundary_words : Problem18IMPBoundarySweepStep20261002.WordBounds B
      (boundaryWidth a b c) F.e
  terminal_word : majorant
      Problem18P36BoundarySquarefree20261002.terminalBound
      (boundaryWidth a b c) F.e<B

end Mathproof.Problem18P36BoundaryRoutedController20261003

namespace Mathproof.Problem18P36BoundaryRoutedController20261003

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001
open Problem18ClaudeIMPSlots20261001 Problem18TensorSorting20261001
open Problem18TensorGatherRefinement20261002
variable {K : Type} [Field K] [Fintype K] [BEq K] [LawfulBEq K] [DecidableEq K]

structure BoundaryAfterModulus (F : FieldPresentation K) (B a b c : Nat)
    (u : Bool) (q : Nat) (A : RectTensor a b c K)
    (sigma rho : Env) : Prop where
  run : Run B modulusCopy sigma rho (20*F.e+13)
  externalValid : ValidMemory F B (externalState rho)
  externalSlots : Slots F canonical
    Problem18IMPBoundaryPhaseState20261002.workspaceName 0 B (externalState rho)
  modBase : (externalState rho).vars canonical.modBase=0
  external_length : ((externalState rho).arrs canonical.mem).length=
    (sigma.arrs workBank).length
  native_memory : rho.arrs canonical.mem=sigma.arrs canonical.mem
  loaded : (parameters 0 (sortOrder a b c) a b c F.e).loaded (externalState rho)
  bounded : (parameters 0 (sortOrder a b c) a b c F.e).bounded B
  total : (externalState rho).vars Problem18IMPTensorGather20261002.total=
    a*b*c*F.e
  tensor_fit : a*b*c*F.e≤((externalState rho).arrs tensorBank).length
  tensor_word : ((externalState rho).arrs tensorBank).length<B
  tensor_coefficients : ∀x<((externalState rho).arrs tensorBank).length,
    ((externalState rho).arrs tensorBank).getD x 0<F.p
  tensor_value : ∀x<a*b*c*F.e,
    ((externalState rho).arrs tensorBank).getD x 0=
      (tensorCoordinates F A).getD x 0
  cols : rho.vars Problem18IMPTensorGather20261002.cols=boundaryWidth a b c
  dimC : rho.vars Problem18P36LargeCovariantController20261003.dimC=
    boundaryHeight a b c
  unitary : rho.vars "u"=u.toNat
  exponent : rho.vars "q"=q
  exp_word : rho.vars canonical.exp<B
  input : rho.inp=sigma.inp
  output : rho.out=sigma.out

/-- The first monolithic segment discharges every loader-to-work-bank seam,
including construction of the external field invariant and zero-slot P34
certificate from the actually copied modulus. -/
theorem boundary_modulus_run (F : FieldPresentation K)
    {B a b c : Nat} {u : Bool} {q : Nat} {A : RectTensor a b c K}
    (sigma : Env) (h : BoundaryInput F B a b c u q A sigma) :
    ∃rho, BoundaryAfterModulus F B a b c u q A sigma rho := by
  have hm : ModulusCopyInput F B sigma := {
    nativeValid:=h.nativeValid
    modBase_zero:=h.modBase_zero
    work_word:=h.work_word
    work_fit:=by
      have hh:=h.work_fit
      unfold gramScratchBase gramBase gatheredBase poweredBase plainBase
        rectangularCells at hh
      omega
    work_coefficients:=h.work_coefficients }
  obtain ⟨rho,hr,hvalid,hextlen,hnative,harrays,hvars,hi,ho⟩:=
    modulusCopy_run F sigma hm
  have hkeep (x : String) (h1 : x≠copyIndex) (h2 : x≠copyCount)
      (h3 : x≠externalBase) (h4 : x≠nativeBase) :
      rho.vars x=sigma.vars x := hvars x h1 h2 h3 h4
  have hscratchLen : ((externalState rho).arrs canonical.scratch).length=
      (sigma.arrs canonical.scratch).length := by
    change (rho.arrs canonical.scratch).length=(sigma.arrs canonical.scratch).length
    rw [harrays canonical.scratch (by decide)]
  have hws : (externalState rho).vars
      Problem18IMPBoundaryPhaseState20261002.workspaceName=F.e+1 := by
    exact (hkeep _ (by decide) (by decide) (by decide) (by decide)).trans h.workspace_eq
  have hmod : (externalState rho).vars canonical.modBase=0 := by
    exact (hkeep _ (by decide) (by decide) (by decide) (by decide)).trans h.modBase_zero
  have hexp : (externalState rho).vars canonical.exp<B := by
    change rho.vars canonical.exp<B
    rw [hkeep _ (by decide) (by decide) (by decide) (by decide)]
    exact h.exponent_word
  have hzero : Slots F canonical
      Problem18IMPBoundaryPhaseState20261002.workspaceName 0 B
      (externalState rho) := by
    apply zeroSlots F (externalState rho) hvalid (by
      rw [hmod,hextlen]
      have hh:=h.work_fit
      unfold gramScratchBase gramBase gatheredBase poweredBase plainBase
        rectangularCells at hh
      omega) (by decide)
    · rw [hws,hextlen]
      have hh:=h.work_fit
      unfold gramScratchBase gramBase gatheredBase poweredBase plainBase
        rectangularCells at hh
      omega
    · rw [hmod,hws]
      omega
    · rw [hscratchLen]
      exact h.nativeSlots.base.scratch_fit
    · exact hexp
  have htensor : (externalState rho).arrs tensorBank=
      (externalState sigma).arrs tensorBank := by
    change rho.arrs tensorBank=sigma.arrs tensorBank
    exact harrays tensorBank (by decide)
  have hloaded : (parameters 0 (sortOrder a b c) a b c F.e).loaded
      (externalState rho) := by
    rcases h.gather_loaded with ⟨h0,h1,h2,h3,h4,h5,h6⟩
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      first
      | exact (hkeep _ (by decide) (by decide) (by decide) (by decide)).trans h0
      | exact (hkeep _ (by decide) (by decide) (by decide) (by decide)).trans h1
      | exact (hkeep _ (by decide) (by decide) (by decide) (by decide)).trans h2
      | exact (hkeep _ (by decide) (by decide) (by decide) (by decide)).trans h3
      | exact (hkeep _ (by decide) (by decide) (by decide) (by decide)).trans h4
      | exact (hkeep _ (by decide) (by decide) (by decide) (by decide)).trans h5
      | exact (hkeep _ (by decide) (by decide) (by decide) (by decide)).trans h6
  refine ⟨rho,{
    run:=hr
    externalValid:=hvalid
    externalSlots:=hzero
    modBase:=hmod
    external_length:=hextlen
    native_memory:=hnative
    loaded:=hloaded
    bounded:=h.gather_bounded
    total:=(hkeep _ (by decide) (by decide) (by decide) (by decide)).trans h.total_eq
    tensor_fit:=by rw [htensor];exact h.tensor_fit
    tensor_word:=by rw [htensor];exact h.tensor_word
    tensor_coefficients:=by
      intro x hx
      rw [htensor]
      exact h.tensor_coefficients x (by rw [←htensor];exact hx)
    tensor_value:=by
      intro x hx
      rw [htensor]
      exact h.tensor_value x hx
    cols:=(hkeep _ (by decide) (by decide) (by decide) (by decide)).trans h.cols_eq
    dimC:=(hkeep _ (by decide) (by decide) (by decide) (by decide)).trans h.dimC_eq
    unitary:=(hkeep _ (by decide) (by decide) (by decide) (by decide)).trans h.unitary_reg
    exponent:=(hkeep _ (by decide) (by decide) (by decide) (by decide)).trans h.q_reg
    exp_word:=hexp
    input:=hi
    output:=ho }⟩

end Mathproof.Problem18P36BoundaryRoutedController20261003

namespace Mathproof.Problem18P36BoundaryRoutedController20261003

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001
open Problem18ClaudeIMPSlots20261001 Problem18IMPMatrixMemory20261001
open Problem18TensorSorting20261001 Problem18TensorGatherRefinement20261002
variable {K : Type} [Field K] [Fintype K] [BEq K] [LawfulBEq K] [DecidableEq K]

def boundaryLayoutCost (F : FieldPresentation K) (a b c : Nat) : Nat :=
  20*F.e+13+100+210*(a*b*c*F.e+1)+100

structure BoundaryAfterLayout (F : FieldPresentation K) (B a b c : Nat)
    (u : Bool) (q : Nat) (A : RectTensor a b c K)
    (sigma gamma : Env) : Prop where
  run : Run B (.seq modulusCopy (.seq boundaryGather gramLayoutSetup))
    sigma gamma (boundaryLayoutCost F a b c)
  first : (shape (sortOrder a b c) a b c).1=1
  gramReady : OrdinaryReady F B 0 (boundaryHeight a b c)
    (boundaryWidth a b c) gamma
  adjBase : (externalState gamma).vars
      Problem18P34AssemblyMatrixGramSetup20261003.adj=
    plainBase F.e
  sourceBase : (externalState gamma).vars
      Problem18P34AssemblyMatrixGramSetup20261003.src=
    gatheredBase F.e (boundaryHeight a b c) (boundaryWidth a b c)
  destBase : (externalState gamma).vars
      Problem18P34AssemblyMatrixGramSetup20261003.dst=
    gramBase F.e (boundaryHeight a b c) (boundaryWidth a b c)
  workBase : (externalState gamma).vars
      Problem18P34AssemblyMatrixGramSetup20261003.work=
    gramScratchBase F.e (boundaryHeight a b c) (boundaryWidth a b c)
  modBase : gamma.vars canonical.modBase=0
  workspace : gamma.vars Problem18P34AssemblyMatrixGramSetup20261003.ws=plainBase F.e
  sourceMatrix : matrix F (externalState gamma)
      (gatheredBase F.e (boundaryHeight a b c) (boundaryWidth a b c))
      (boundaryHeight a b c) (boundaryWidth a b c)=
    Problem18DimensionOneBoundary20260930.matrixOf
      (Problem18IMPBoundaryOrientationAdapter20261002.sortedBoundaryTensor
        (sortOrder a b c) A first)
  native_memory : gamma.arrs canonical.mem=sigma.arrs canonical.mem
  work_length : ((externalState gamma).arrs canonical.mem).length=
    (sigma.arrs workBank).length
  dimC : gamma.vars Problem18P36LargeCovariantController20261003.dimC=
    boundaryHeight a b c
  cols : gamma.vars Problem18IMPTensorGather20261002.cols=boundaryWidth a b c
  unitary : gamma.vars "u"=u.toNat
  exponent : gamma.vars "q"=q
  exp_word : gamma.vars canonical.exp<B
  input : gamma.inp=sigma.inp
  output : gamma.out=sigma.out

/-- The actual gather plus all seven layout assignments establish the complete
P34 ordinary-Gram input and identify the gathered matrix with the sorted
singleton tensor. -/
theorem boundary_layout_run (F : FieldPresentation K)
    {B a b c : Nat} {u : Bool} {q : Nat} {A : RectTensor a b c K}
    (sigma : Env) (h : BoundaryInput F B a b c u q A sigma) :
    ∃gamma, BoundaryAfterLayout F B a b c u q A sigma gamma := by
  let n:=boundaryWidth a b c
  let d:=boundaryHeight a b c
  obtain ⟨rho,hrho⟩:=boundary_modulus_run F sigma h
  have he : rho.vars canonical.e=F.e := hrho.externalValid.degree
  have er:=rectangularCellsExpr_eval he hrho.dimC hrho.cols h.degree_word
    h.height_word h.width_word h.height_width_word h.rectangular_word
  have ep:=plainAdjointExpr_eval he h.degree_word h.plain_word
  have epow:=poweredAdjointExpr_eval ep er h.powered_word
  have esource:=sourceExpr_eval epow er h.gathered_word
  let delta:=rho.setVar Problem18IMPTensorGatherStore20261002.dest
    (gatheredBase F.e d n)
  have hdestRun : Run B
      (.assign Problem18IMPTensorGatherStore20261002.dest sourceExpr)
      rho delta 100 := by
    exact (Run.assign esource).mono (by
      simp [sourceExpr,poweredAdjointExpr,plainAdjointExpr,
        rectangularCellsExpr,Expr.size])
  have hvalidDelta : ValidMemory F B (externalState delta) := by
    simpa [delta,externalState] using
      (Problem18IMPMatrixDot20261001.validMemory_setVar F hrho.externalValid
        Problem18IMPTensorGatherStore20261002.dest (gatheredBase F.e d n)
        (by decide) (by decide) (by decide))
  have hslotsDelta : Slots F canonical
      Problem18IMPBoundaryPhaseState20261002.workspaceName 0 B
      (externalState delta) := by
    simpa [delta,externalState] using
      (Problem18P34AssemblyMatrixSetup20261003.slots_set F hrho.externalSlots
        Problem18IMPTensorGatherStore20261002.dest (gatheredBase F.e d n)
        (by decide) (by decide) (by decide) (by decide) (by decide))
  have hdeltaKeep (x : String)
      (hx : x≠Problem18IMPTensorGatherStore20261002.dest) :
      (externalState delta).vars x=(externalState rho).vars x := by
    simp [delta,externalState,hx]
  have hloadedDelta : (parameters 0 (sortOrder a b c) a b c F.e).loaded
      (externalState delta) := by
    rcases hrho.loaded with ⟨h0,h1,h2,h3,h4,h5,h6⟩
    refine ⟨(hdeltaKeep _ (by decide)).trans h0,
      (hdeltaKeep _ (by decide)).trans h1,
      (hdeltaKeep _ (by decide)).trans h2,
      (hdeltaKeep _ (by decide)).trans h3,
      (hdeltaKeep _ (by decide)).trans h4,
      (hdeltaKeep _ (by decide)).trans h5,
      (hdeltaKeep _ (by decide)).trans h6⟩
  have htotalDelta : (externalState delta).vars
      Problem18IMPTensorGather20261002.total=a*b*c*F.e :=
    (hdeltaKeep _ (by decide)).trans hrho.total
  have htensorDelta :
      (externalState delta).arrs tensorBank=(externalState rho).arrs tensorBank := rfl
  have hworkDelta : ((externalState delta).arrs canonical.mem).length=
      (sigma.arrs workBank).length := by
    simpa [delta,externalState,bankSwap,workBank] using hrho.external_length
  have hpB : F.p<B := by
    have hh:=h.nativeValid.arithmetic_word
    nlinarith
  have hdestFit : gatheredBase F.e d n+a*b*c*F.e≤
      ((externalState delta).arrs canonical.mem).length := by
    rw [hworkDelta,h.cells_eq]
    have hh:=h.work_fit
    simp only [d,n] at hh ⊢
    have hle : gatheredBase F.e (boundaryHeight a b c) (boundaryWidth a b c)+
        boundaryHeight a b c*boundaryWidth a b c*F.e≤
        gramScratchBase F.e (boundaryHeight a b c) (boundaryWidth a b c)+3*F.e := by
      unfold gramScratchBase gramBase rectangularCells
      ring_nf
      omega
    exact hle.trans hh
  obtain ⟨eta,hgather,hgvalid,hgslots,hgmatrix,hgframe,hgvars,hgnative,
      hgarrays,hgi,hgo⟩:=
    gather_full_run F delta 0 (gatheredBase F.e d n)
      (sortOrder a b c) h.a_pos h.b_pos h.c_pos A
      hloadedDelta hrho.bounded (by
        rw [h.cells_eq]
        simpa [rectangularCells,d,n,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
          h.rectangular_word)
      htotalDelta (by simp [delta,externalState])
      hdestFit
      (by rw [htensorDelta];simpa only [Nat.zero_add] using hrho.tensor_fit)
      (by rw [htensorDelta];exact hrho.tensor_word)
      (by
        intro x hx
        rw [htensorDelta] at hx ⊢
        exact hrho.tensor_coefficients x hx)
      (by
        intro x hx
        rw [htensorDelta]
        simpa only [Nat.zero_add] using hrho.tensor_value x hx)
      hvalidDelta hslotsDelta (by decide)
      (Or.inr (by
        rw [hdeltaKeep _ (by decide),hrho.modBase]
        unfold gatheredBase poweredBase plainBase rectangularCells
        omega))
  obtain ⟨eta',hgather',hboundary,-,-⟩:=
    gather_run F delta 0 (gatheredBase F.e d n)
      h.a_pos h.b_pos h.c_pos A h.first hloadedDelta hrho.bounded
      (by
        rw [h.cells_eq]
        simpa [rectangularCells,d,n,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
          h.rectangular_word) htotalDelta
      (by simp [delta,externalState])
      hdestFit
      (by rw [htensorDelta];simpa only [Nat.zero_add] using hrho.tensor_fit)
      (by rw [htensorDelta];exact hrho.tensor_word)
      (by
        change (rho.arrs workBank).length<B
        simpa [externalState,bankSwap,workBank] using
          (show ((externalState rho).arrs canonical.mem).length<B by
            rw [hrho.external_length]
            exact h.work_word))
      (by
        intro x hx
        exact (hrho.tensor_coefficients x hx).trans hpB)
      (by
        intro x hx
        rw [htensorDelta]
        simpa only [Nat.zero_add] using hrho.tensor_value x hx)
  have heta : eta'=eta := by
    obtain ⟨k,hk,hkr⟩:=hgather.bigStep
    obtain ⟨l,hl,hlr⟩:=hgather'.bigStep
    exact (hlr.unique hkr).1
  subst eta'
  have hdimEta : eta.vars Problem18P36LargeCovariantController20261003.dimC=d :=
    (hgvars _ (by decide)).trans
      ((hdeltaKeep _ (by decide)).trans hrho.dimC)
  have hcolsEta : eta.vars Problem18IMPTensorGather20261002.cols=n :=
    (hgvars _ (by decide)).trans
      ((hdeltaKeep _ (by decide)).trans hrho.cols)
  have hsetup:=gramLayoutSetup_run F eta
    (by exact hgvalid.degree)
    hdimEta hcolsEta
    h.degree_word h.height_word h.width_word h.height_width_word
    h.rectangular_word h.plain_word h.powered_word h.gathered_word
    h.square_word h.square_cells_word h.gram_word h.scratch_word
  let gamma:=gramSetupState F d n eta
  have hgammaValid : ValidMemory F B (externalState gamma) := by
    have v1:=Problem18IMPMatrixDot20261001.validMemory_setVar F hgvalid
      Problem18P34AssemblyMatrixGramSetup20261003.height d (by decide) (by decide) (by decide)
    have v2:=Problem18IMPMatrixDot20261001.validMemory_setVar F v1
      Problem18P34AssemblyMatrixGramSetup20261003.width n (by decide) (by decide) (by decide)
    have v3:=Problem18IMPMatrixDot20261001.validMemory_setVar F v2
      Problem18P34AssemblyMatrixGramSetup20261003.adj (plainBase F.e)
      (by decide) (by decide) (by decide)
    have v4:=Problem18IMPMatrixDot20261001.validMemory_setVar F v3
      Problem18P34AssemblyMatrixGramSetup20261003.src (gatheredBase F.e d n)
      (by decide) (by decide) (by decide)
    have v5:=Problem18IMPMatrixDot20261001.validMemory_setVar F v4
      Problem18P34AssemblyMatrixGramSetup20261003.dst (gramBase F.e d n)
      (by decide) (by decide) (by decide)
    have v6:=Problem18IMPMatrixDot20261001.validMemory_setVar F v5
      Problem18P34AssemblyMatrixGramSetup20261003.work (gramScratchBase F.e d n)
      (by decide) (by decide) (by decide)
    have v7:=Problem18IMPMatrixDot20261001.validMemory_setVar F v6
      Problem18P34AssemblyMatrixGramSetup20261003.ws (plainBase F.e)
      (by decide) (by decide) (by decide)
    simpa [gamma,gramSetupState,externalState,
      Problem18P34AssemblyMatrixGramSetup20261003.height,
      Problem18P34AssemblyMatrixGramSetup20261003.width,
      Problem18P34AssemblyMatrixGramSetup20261003.adj,
      Problem18P34AssemblyMatrixGramSetup20261003.src,
      Problem18P34AssemblyMatrixGramSetup20261003.dst,
      Problem18P34AssemblyMatrixGramSetup20261003.work,
      Problem18P34AssemblyMatrixGramSetup20261003.ws,
      Problem18ConcreteSolverNames20261002.names] using v7
  have hgammaScratch :
      ((externalState gamma).arrs canonical.scratch).length=
      (sigma.arrs canonical.scratch).length := by
    change (eta.arrs canonical.scratch).length=(sigma.arrs canonical.scratch).length
    rw [hgarrays canonical.scratch (by decide)]
    have harr := (run_frame hrho.run).2.1 canonical.scratch (by
      simp [modulusCopy,modulusCopySetup,assignAll,renameCom,copyGram,copyBody,
        arrayWrites,bankSwap,workBank]
      decide)
    exact congrArg List.length harr
  have hgammaMemLen : ((externalState gamma).arrs canonical.mem).length=
      (sigma.arrs workBank).length := by
    change (eta.arrs workBank).length=(sigma.arrs workBank).length
    rw [(run_frame hgather).2.2.1 workBank]
    exact hworkDelta
  have hgammaMod : (externalState gamma).vars canonical.modBase=0 := by
    have hdmod : delta.vars canonical.modBase=rho.vars canonical.modBase := by
      simpa [externalState] using hdeltaKeep canonical.modBase (by decide)
    change (gramSetupState F d n eta).vars canonical.modBase=0
    rw [gramSetupState_keep F d n eta canonical.modBase (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide),
      hgvars _ (by decide),hdmod]
    exact hrho.modBase
  have hgammaExp : (externalState gamma).vars canonical.exp<B := by
    have hdexp : delta.vars canonical.exp=rho.vars canonical.exp := by
      simpa [externalState] using hdeltaKeep canonical.exp (by decide)
    change (gramSetupState F d n eta).vars canonical.exp<B
    rw [gramSetupState_keep F d n eta canonical.exp (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide),
      hgvars _ (by decide),hdexp]
    exact hrho.exp_word
  have hgammaSlots : Slots F canonical
      Problem18P34AssemblyMatrixGramSetup20261003.ws 0 B
      (externalState gamma) := by
    apply zeroSlots F (externalState gamma) hgammaValid
      (by rw [hgammaMod,hgammaMemLen]
          have hh:=h.work_fit
          unfold gramScratchBase gramBase gatheredBase poweredBase plainBase
            rectangularCells at hh
          omega)
      (by decide)
    · rw [hgammaMemLen]
      simp [gamma,gramSetupState,externalState,plainBase,
        Problem18P34AssemblyMatrixGramSetup20261003.height,
        Problem18P34AssemblyMatrixGramSetup20261003.width,
        Problem18P34AssemblyMatrixGramSetup20261003.adj,
        Problem18P34AssemblyMatrixGramSetup20261003.src,
        Problem18P34AssemblyMatrixGramSetup20261003.dst,
        Problem18P34AssemblyMatrixGramSetup20261003.work,
        Problem18P34AssemblyMatrixGramSetup20261003.ws,
        Problem18ConcreteSolverNames20261002.names]
      have hh:=h.work_fit
      unfold gramScratchBase gramBase gatheredBase poweredBase plainBase
        rectangularCells at hh
      omega
    · rw [hgammaMod]
      simp [gamma,gramSetupState,externalState,plainBase,
        Problem18P34AssemblyMatrixGramSetup20261003.height,
        Problem18P34AssemblyMatrixGramSetup20261003.width,
        Problem18P34AssemblyMatrixGramSetup20261003.adj,
        Problem18P34AssemblyMatrixGramSetup20261003.src,
        Problem18P34AssemblyMatrixGramSetup20261003.dst,
        Problem18P34AssemblyMatrixGramSetup20261003.work,
        Problem18P34AssemblyMatrixGramSetup20261003.ws,
        Problem18ConcreteSolverNames20261002.names]
    · rw [hgammaScratch]
      exact h.nativeSlots.base.scratch_fit
    · exact hgammaExp
  have hready : OrdinaryReady F B 0 d n gamma := {
    valid:=hgammaValid
    slots:=hgammaSlots
    height_eq:=by simp [gamma,gramSetupState,externalState,
      Problem18P34AssemblyMatrixGramSetup20261003.height,
      Problem18P34AssemblyMatrixGramSetup20261003.width,
      Problem18P34AssemblyMatrixGramSetup20261003.adj,
      Problem18P34AssemblyMatrixGramSetup20261003.src,
      Problem18P34AssemblyMatrixGramSetup20261003.dst,
      Problem18P34AssemblyMatrixGramSetup20261003.work,
      Problem18P34AssemblyMatrixGramSetup20261003.ws,
      Problem18ConcreteSolverNames20261002.names]
    width_eq:=by simp [gamma,gramSetupState,externalState,
      Problem18P34AssemblyMatrixGramSetup20261003.height,
      Problem18P34AssemblyMatrixGramSetup20261003.width,
      Problem18P34AssemblyMatrixGramSetup20261003.adj,
      Problem18P34AssemblyMatrixGramSetup20261003.src,
      Problem18P34AssemblyMatrixGramSetup20261003.dst,
      Problem18P34AssemblyMatrixGramSetup20261003.work,
      Problem18P34AssemblyMatrixGramSetup20261003.ws,
      Problem18ConcreteSolverNames20261002.names]
    height_pos:=h.height_pos
    width_pos:=h.width_pos
    height_word:=h.height_word
    width_word:=h.width_word
    cells_word:=h.rectangular_word
    square_word:=h.square_word
    modulus_before:=by
      rw [hgammaMod]
      simp [gamma,gramSetupState,externalState,plainBase,
        Problem18P34AssemblyMatrixGramSetup20261003.height,
        Problem18P34AssemblyMatrixGramSetup20261003.width,
        Problem18P34AssemblyMatrixGramSetup20261003.adj,
        Problem18P34AssemblyMatrixGramSetup20261003.src,
        Problem18P34AssemblyMatrixGramSetup20261003.dst,
        Problem18P34AssemblyMatrixGramSetup20261003.work,
        Problem18P34AssemblyMatrixGramSetup20261003.ws,
      Problem18ConcreteSolverNames20261002.names]
    adj_before:=by
      simp [gamma,gramSetupState,externalState,plainBase,poweredBase,
        gatheredBase,rectangularCells,
        Problem18P34AssemblyMatrixGramSetup20261003.height,
        Problem18P34AssemblyMatrixGramSetup20261003.width,
        Problem18P34AssemblyMatrixGramSetup20261003.adj,
        Problem18P34AssemblyMatrixGramSetup20261003.src,
        Problem18P34AssemblyMatrixGramSetup20261003.dst,
        Problem18P34AssemblyMatrixGramSetup20261003.work,
        Problem18P34AssemblyMatrixGramSetup20261003.ws,
      Problem18ConcreteSolverNames20261002.names]
    source_before:=by
      simp [gamma,gramSetupState,externalState,gatheredBase,gramBase,
        rectangularCells,
        Problem18P34AssemblyMatrixGramSetup20261003.height,
        Problem18P34AssemblyMatrixGramSetup20261003.width,
        Problem18P34AssemblyMatrixGramSetup20261003.adj,
        Problem18P34AssemblyMatrixGramSetup20261003.src,
        Problem18P34AssemblyMatrixGramSetup20261003.dst,
        Problem18P34AssemblyMatrixGramSetup20261003.work,
        Problem18P34AssemblyMatrixGramSetup20261003.ws,
      Problem18ConcreteSolverNames20261002.names]
    output_before:=by
      simp [gamma,gramSetupState,externalState,gramBase,gramScratchBase,
        Problem18P34AssemblyMatrixGramSetup20261003.height,
        Problem18P34AssemblyMatrixGramSetup20261003.width,
        Problem18P34AssemblyMatrixGramSetup20261003.adj,
        Problem18P34AssemblyMatrixGramSetup20261003.src,
        Problem18P34AssemblyMatrixGramSetup20261003.dst,
        Problem18P34AssemblyMatrixGramSetup20261003.work,
        Problem18P34AssemblyMatrixGramSetup20261003.ws,
      Problem18ConcreteSolverNames20261002.names]
    work_fit:=by
      rw [hgammaMemLen]
      change gramScratchBase F.e d n+3*F.e≤(sigma.arrs workBank).length
      simpa [d,n] using h.work_fit }
  have hmatrix : matrix F (externalState gamma) (gatheredBase F.e d n) d n=
      Problem18DimensionOneBoundary20260930.matrixOf
        (Problem18IMPBoundaryOrientationAdapter20261002.sortedBoundaryTensor
          (sortOrder a b c) A h.first) := by
    simpa [gamma,gramSetupState,externalState,d,n,boundaryHeight,boundaryWidth,
      h.first] using hboundary
  have hprefix : Run B (.seq modulusCopy (.seq boundaryGather gramLayoutSetup))
      sigma gamma (boundaryLayoutCost F a b c) := by
    have hbg : Run B boundaryGather rho eta
        (100+210*(a*b*c*F.e+1)) := by
      simpa [boundaryGather] using hdestRun.seq hgather
    exact (hrho.run.seq (hbg.seq hsetup)).mono (by
      simp [boundaryLayoutCost]
      omega)
  refine ⟨gamma,{
    run:=hprefix
    first:=h.first
    gramReady:=hready
    adjBase:=by simp [gamma,gramSetupState,externalState,d,n,
      Problem18P34AssemblyMatrixGramSetup20261003.height,
      Problem18P34AssemblyMatrixGramSetup20261003.width,
      Problem18P34AssemblyMatrixGramSetup20261003.adj,
      Problem18P34AssemblyMatrixGramSetup20261003.src,
      Problem18P34AssemblyMatrixGramSetup20261003.dst,
      Problem18P34AssemblyMatrixGramSetup20261003.work,
      Problem18P34AssemblyMatrixGramSetup20261003.ws,
      Problem18ConcreteSolverNames20261002.names]
    sourceBase:=by simp [gamma,gramSetupState,externalState,d,n,
      Problem18P34AssemblyMatrixGramSetup20261003.height,
      Problem18P34AssemblyMatrixGramSetup20261003.width,
      Problem18P34AssemblyMatrixGramSetup20261003.adj,
      Problem18P34AssemblyMatrixGramSetup20261003.src,
      Problem18P34AssemblyMatrixGramSetup20261003.dst,
      Problem18P34AssemblyMatrixGramSetup20261003.work,
      Problem18P34AssemblyMatrixGramSetup20261003.ws,
      Problem18ConcreteSolverNames20261002.names]
    destBase:=by simp [gamma,gramSetupState,externalState,d,n,
      Problem18P34AssemblyMatrixGramSetup20261003.height,
      Problem18P34AssemblyMatrixGramSetup20261003.width,
      Problem18P34AssemblyMatrixGramSetup20261003.adj,
      Problem18P34AssemblyMatrixGramSetup20261003.src,
      Problem18P34AssemblyMatrixGramSetup20261003.dst,
      Problem18P34AssemblyMatrixGramSetup20261003.work,
      Problem18P34AssemblyMatrixGramSetup20261003.ws,
      Problem18ConcreteSolverNames20261002.names]
    workBase:=by simp [gamma,gramSetupState,externalState,d,n,
      Problem18P34AssemblyMatrixGramSetup20261003.height,
      Problem18P34AssemblyMatrixGramSetup20261003.width,
      Problem18P34AssemblyMatrixGramSetup20261003.adj,
      Problem18P34AssemblyMatrixGramSetup20261003.src,
      Problem18P34AssemblyMatrixGramSetup20261003.dst,
      Problem18P34AssemblyMatrixGramSetup20261003.work,
      Problem18P34AssemblyMatrixGramSetup20261003.ws,
      Problem18ConcreteSolverNames20261002.names]
    modBase:=by exact hgammaMod
    workspace:=by simp [gamma,gramSetupState,
      Problem18P34AssemblyMatrixGramSetup20261003.height,
      Problem18P34AssemblyMatrixGramSetup20261003.width,
      Problem18P34AssemblyMatrixGramSetup20261003.adj,
      Problem18P34AssemblyMatrixGramSetup20261003.src,
      Problem18P34AssemblyMatrixGramSetup20261003.dst,
      Problem18P34AssemblyMatrixGramSetup20261003.work,
      Problem18P34AssemblyMatrixGramSetup20261003.ws,
      Problem18ConcreteSolverNames20261002.names]
    sourceMatrix:=hmatrix
    native_memory:=by
      change eta.arrs canonical.mem=sigma.arrs canonical.mem
      exact hgnative.trans hrho.native_memory
    work_length:=hgammaMemLen
    dimC:=by
      change (gramSetupState F d n eta).vars
        Problem18P36LargeCovariantController20261003.dimC=boundaryHeight a b c
      rw [gramSetupState_keep F d n eta _ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)]
      exact hdimEta
    cols:=by
      change (gramSetupState F d n eta).vars
        Problem18IMPTensorGather20261002.cols=boundaryWidth a b c
      rw [gramSetupState_keep F d n eta _ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)]
      exact hcolsEta
    unitary:=by
      change (gramSetupState F d n eta).vars "u"=u.toNat
      rw [gramSetupState_keep F d n eta _ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)]
      exact (hgvars "u" (by decide)).trans
        ((hdeltaKeep "u" (by decide)).trans hrho.unitary)
    exponent:=by
      change (gramSetupState F d n eta).vars "q"=q
      rw [gramSetupState_keep F d n eta _ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)]
      exact (hgvars "q" (by decide)).trans
        ((hdeltaKeep "q" (by decide)).trans hrho.exponent)
    exp_word:=by exact hgammaExp
    input:=by simpa [gamma,gramSetupState] using hgi.trans hrho.input
    output:=by simpa [gamma,gramSetupState] using hgo.trans hrho.output }⟩

end Mathproof.Problem18P36BoundaryRoutedController20261003

namespace Mathproof.Problem18P36BoundaryRoutedController20261003

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18ClaudeIMPSlots20261001
variable {K : Type} [Field K] [Fintype K]

/-- Reinstall the native-bank invariants from byte preservation, scalar
preservation, and scratch-length preservation. -/
theorem restoreNativeInvariants (F : FieldPresentation K)
    {B S : Nat} {WS : String} {sigma tau : Env}
    (hv : ValidMemory F B sigma) (hs : Slots F canonical WS S B sigma)
    (hmem : tau.arrs canonical.mem=sigma.arrs canonical.mem)
    (hscratchWord : (tau.arrs canonical.scratch).length<B)
    (hscratchFit : 16*(F.e+1)≤(tau.arrs canonical.scratch).length)
    (he : tau.vars canonical.e=sigma.vars canonical.e)
    (hp : tau.vars canonical.p=sigma.vars canonical.p)
    (hmod : tau.vars canonical.modBase=sigma.vars canonical.modBase)
    (hws : tau.vars WS=sigma.vars WS)
    (hexp : tau.vars canonical.exp<B) :
    ValidMemory F B tau ∧ Slots F canonical WS S B tau := by
  have hvalid : ValidMemory F B tau := {
    degree:=he.trans hv.degree
    prime:=hp.trans hv.prime
    arithmetic_word:=hv.arithmetic_word
    inverse_word:=hv.inverse_word
    memory_word:=by rw [hmem];exact hv.memory_word
    scratch_word:=hscratchWord
    scratch_fit:=by omega
    modulus_fit:=by rw [hmod,hmem];exact hv.modulus_fit
    modulus_value:=by
      intro i
      unfold Problem18IMPFieldMultiplication20261001.sourceCoeff
      rw [hmod,hmem]
      exact hv.modulus_value i
    coefficients:=by
      intro j hj
      rw [hmem] at hj ⊢
      exact hv.coefficients j hj }
  have hbase : Base F canonical B tau := {
    names:=hs.base.names
    degree:=he.trans hs.base.degree
    prime:=hp.trans hs.base.prime
    arithmetic_word:=hs.base.arithmetic_word
    inverse_word:=hs.base.inverse_word
    memory_word:=by rw [hmem];exact hs.base.memory_word
    scratch_word:=hscratchWord
    scratch_fit:=hscratchFit
    modulus_fit:=by rw [hmod,hmem];exact hs.base.modulus_fit
    modulus_value:=by
      intro i
      rw [hmod,hmem]
      exact hs.base.modulus_value i
    exp_word:=hexp
    priv:=hs.base.priv }
  have hslots : Slots F canonical WS S B tau := {
    base:=hbase
    ws_reg:=hs.ws_reg
    fit:=by rw [hws,hmem];exact hs.fit
    modulus_apart:=by rw [hmod,hws];exact hs.modulus_apart
    canon:=by
      intro s hss
      unfold Problem18IMPFieldPresentation20261001.Canonical
      intro i
      unfold Problem18IMPFieldPresentation20261001.slice
      rw [hws,hmem]
      exact hs.canon s hss i
    slots_word:=hs.slots_word }
  exact ⟨hvalid,hslots⟩

end Mathproof.Problem18P36BoundaryRoutedController20261003

namespace Mathproof.Problem18P36BoundaryRoutedController20261003

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001
open Problem18ClaudeIMPSlots20261001 Problem18IMPMatrixMemory20261001
open Problem18TensorSorting20261001
variable {K : Type} [Field K] [Fintype K] [BEq K] [LawfulBEq K] [DecidableEq K]

def ordinaryBoundaryGramCost (F : FieldPresentation K) (a b c : Nat) : Nat :=
  boundaryLayoutCost F a b c+100+
    Problem18P34AssemblyMatrixGram20261003.cost F.e
      (boundaryHeight a b c) (boundaryWidth a b c)

def unitaryBoundaryGramCost (F : FieldPresentation K) (q a b c : Nat) : Nat :=
  boundaryLayoutCost F a b c+20000+
    Problem18P34AssemblyMatrixGram20261003.cost F.e
      (boundaryHeight a b c) (boundaryWidth a b c)+
    ((Problem18IMPMatrixPowerMap20261001.stepCost F.e q+4)*
      (boundaryWidth a b c*boundaryHeight a b c)+6)+
    (15+Problem18IMPMatrixProductLoop20261001.cost F.e
      (boundaryWidth a b c) (boundaryHeight a b c) (boundaryWidth a b c))

/-- Uniform explicit ceiling covering both the ordinary and unitary Gram lanes. -/
def boundaryGramCost (F : FieldPresentation K) (q a b c : Nat) : Nat :=
  ordinaryBoundaryGramCost F a b c+unitaryBoundaryGramCost F q a b c

structure BoundaryAfterGram (F : FieldPresentation K) (B a b c : Nat)
    (u : Bool) (q : Nat) (A : RectTensor a b c K)
    (sigma tau : Env) : Prop where
  run : ∃ runCost, runCost≤boundaryGramCost F q a b c ∧
    Run B (.seq (.seq modulusCopy (.seq boundaryGather gramLayoutSetup))
      gramProgram) sigma tau runCost
  first : (shape (sortOrder a b c) a b c).1=1
  externalValid : ValidMemory F B (externalState tau)
  externalSlots : Slots F canonical
    Problem18P34AssemblyMatrixGramSetup20261003.ws 0 B (externalState tau)
  gram : matrix F (externalState tau)
      (gramBase F.e (boundaryHeight a b c) (boundaryWidth a b c))
      (boundaryWidth a b c) (boundaryWidth a b c)=
    Problem18IMPBoundaryDispatchAdapter20261002.boundaryGram u q
      (Problem18IMPBoundaryOrientationAdapter20261002.sortedBoundaryTensor
        (sortOrder a b c) A first)
  native_memory : tau.arrs canonical.mem=sigma.arrs canonical.mem
  nativeValid : ValidMemory F B tau
  nativeSlots : Slots F canonical Problem18IMPBoundaryPhaseState20261002.workspaceName
    (Problem18IMPBoundaryCyclicLayout20261002.slots (boundaryWidth a b c)) B tau
  exp_word : tau.vars canonical.exp<B
  input : tau.inp=sigma.inp
  output : tau.out=sigma.out

/-- Ordinary formats execute the actual condition and the transported complete
P34 Gram program. -/
theorem boundary_ordinary_gram_run (F : FieldPresentation K)
    {B a b c : Nat} {q : Nat} {A : RectTensor a b c K}
    (sigma : Env) (h : BoundaryInput F B a b c false q A sigma) :
    ∃tau, BoundaryAfterGram F B a b c false q A sigma tau := by
  obtain ⟨gamma,hgamma⟩:=boundary_layout_run F sigma h
  obtain ⟨tau,hgram,hvalid,hslots,hproduct,-,-,hlens,hnative,hi,ho⟩:=
    ordinaryGram_full_run F gamma hgamma.gramReady
  have heq : gamma.vars "u"=0 := by simpa using hgamma.unitary
  have hzeroB : 0<B := by
    have hs:=h.nativeSlots.slots_word
    omega
  have hu : (Cond.eq (.var "u") (.lit 0)).evalB B gamma=some true := by
    have ev : (Expr.var "u").evalB B gamma=some 0 :=
      by simpa [heq] using
        (evalB_var (B:=B) (σ:=gamma) (x:="u") (by rw [heq];exact hzeroB))
    have ez : (Expr.lit 0).evalB B gamma=some 0 :=
      evalB_lit hzeroB
    simp [Cond.evalB,ev,ez]
  have hbranch : Run B gramProgram gamma tau
      (100+Problem18P34AssemblyMatrixGram20261003.cost F.e
        (boundaryHeight a b c) (boundaryWidth a b c)) := by
    exact (Run.ite_true hu hgram).mono (by
      simp [gramProgram,Cond.size])
  have hrun : Run B
      (.seq (.seq modulusCopy (.seq boundaryGather gramLayoutSetup)) gramProgram)
      sigma tau (ordinaryBoundaryGramCost F a b c) := by
    exact (hgamma.run.seq hbranch).mono (by
      simp [ordinaryBoundaryGramCost]
      omega)
  have hscalar (x : String) (hx : x∉scalarWrites
      (.seq (.seq modulusCopy (.seq boundaryGather gramLayoutSetup)) gramProgram)) :
      tau.vars x=sigma.vars x := (run_frame hrun).1 x hx
  have hmem : tau.arrs canonical.mem=sigma.arrs canonical.mem :=
    hnative.trans hgamma.native_memory
  have hexpTau : tau.vars canonical.exp=gamma.vars canonical.exp :=
    (run_frame hgram).1 canonical.exp (by
      simp [ordinaryGram,renameCom,scalarWrites]
      decide)
  have hexpBound : tau.vars canonical.exp<B := by
    rw [hexpTau]
    exact hgamma.exp_word
  have hscratch :=
    Problem18ClaudeIMPRunArrayLength20261002.Run.arrs_length hrun canonical.scratch
  have hninv:=restoreNativeInvariants F h.nativeValid h.nativeSlots hmem
    (by rw [hscratch]; exact h.nativeValid.scratch_word)
    (by rw [hscratch]; exact h.nativeSlots.base.scratch_fit)
    (hscalar canonical.e (by
      simp [modulusCopy,modulusCopySetup,boundaryGather,gramLayoutSetup,
        gramProgram,ordinaryGram,assignAll,renameCom,copyGram,copyBody,scalarWrites]
      decide))
    (hscalar canonical.p (by
      simp [modulusCopy,modulusCopySetup,boundaryGather,gramLayoutSetup,
        gramProgram,ordinaryGram,assignAll,renameCom,copyGram,copyBody,scalarWrites]
      decide))
    (hscalar canonical.modBase (by
      simp [modulusCopy,modulusCopySetup,boundaryGather,gramLayoutSetup,
        gramProgram,ordinaryGram,assignAll,renameCom,copyGram,copyBody,scalarWrites]
      decide))
    (hscalar Problem18IMPBoundaryPhaseState20261002.workspaceName (by
      simp [modulusCopy,modulusCopySetup,boundaryGather,gramLayoutSetup,
        gramProgram,ordinaryGram,assignAll,renameCom,copyGram,copyBody,scalarWrites]
      decide))
    hexpBound
  refine ⟨tau,{
    run:=⟨ordinaryBoundaryGramCost F a b c,Nat.le_add_right _ _,hrun⟩
    first:=h.first
    externalValid:=hvalid
    externalSlots:=hslots
    gram:=?_
    native_memory:=hmem
    nativeValid:=hninv.1
    nativeSlots:=hninv.2
    exp_word:=hexpBound
    input:=hi.trans hgamma.input
    output:=ho.trans hgamma.output }⟩
  have hp:=hproduct
  rw [hgamma.destBase,hgamma.sourceBase] at hp
  rw [hgamma.sourceMatrix] at hp
  simpa [Problem18IMPBoundaryDispatchAdapter20261002.boundaryGram] using hp

end Mathproof.Problem18P36BoundaryRoutedController20261003

namespace Mathproof.Problem18P36BoundaryRoutedController20261003

open Lax13Proofs.Imp Lax13Proofs.Reasoning Matrix
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001
open Problem18ClaudeIMPSlots20261001 Problem18IMPMatrixMemory20261001
open Problem18TensorSorting20261001
variable {K : Type} [Field K] [Fintype K] [BEq K] [LawfulBEq K] [DecidableEq K]

/-- Unitary formats execute the plain-transpose pass, the q-power adapter, and
the transported Hermitian product. -/
theorem boundary_unitary_gram_run (F : FieldPresentation K)
    {B a b c : Nat} {q : Nat} {A : RectTensor a b c K}
    (sigma : Env) (h : BoundaryInput F B a b c true q A sigma) :
    ∃tau, BoundaryAfterGram F B a b c true q A sigma tau := by
  let n:=boundaryWidth a b c
  let d:=boundaryHeight a b c
  obtain ⟨gamma,hgamma⟩:=boundary_layout_run F sigma h
  obtain ⟨eta,hordinary,hvalid,hslots,hordinaryGram,htranspose,hframe,hlens,
      hnative,hi,ho⟩:=ordinaryGram_full_run F gamma hgamma.gramReady
  have keep (x : String) (hx : x∉scalarWrites ordinaryGram) :
      eta.vars x=gamma.vars x := (run_frame hordinary).1 x hx
  have he : eta.vars canonical.e=F.e := by
    exact (keep _ (by simp [ordinaryGram,renameCom,scalarWrites];decide)).trans
      hgamma.gramReady.valid.degree
  have hd : eta.vars Problem18P36LargeCovariantController20261003.dimC=d := by
    exact (keep _ (by simp [ordinaryGram,renameCom,scalarWrites];decide)).trans hgamma.dimC
  have hn : eta.vars Problem18IMPTensorGather20261002.cols=n := by
    exact (keep _ (by simp [ordinaryGram,renameCom,scalarWrites];decide)).trans hgamma.cols
  have hheight : eta.vars Problem18P34AssemblyMatrixGramSetup20261003.height=d := by
    exact (keep _ (by simp [ordinaryGram,renameCom,scalarWrites];decide)).trans
      hgamma.gramReady.height_eq
  have hwidth : eta.vars Problem18P34AssemblyMatrixGramSetup20261003.width=n := by
    exact (keep _ (by simp [ordinaryGram,renameCom,scalarWrites];decide)).trans
      hgamma.gramReady.width_eq
  have hq : eta.vars "q"=q := by
    exact (keep _ (by simp [ordinaryGram,renameCom,scalarWrites];decide)).trans
      hgamma.exponent
  have hsetup:=unitarySetup_run F eta he hq hd hn h.degree_word h.q_word
    h.height_word h.width_word h.height_width_word h.rectangular_word
    h.plain_word h.powered_word (by simpa [Nat.mul_comm] using h.height_width_word)
  let zeta:=unitarySetupState F q d n eta
  have zkeep (x : String) (hexp : x≠canonical.exp)
      (hin : x≠Problem18IMPMatrixPowerMap20261001.inputBase)
      (hout : x≠Problem18IMPMatrixPowerMap20261001.outputBase)
      (hcount : x≠Problem18IMPMatrixPowerMap20261001.count)
      (hadj : x≠Problem18P34AssemblyMatrixGramSetup20261003.adj) :
      (externalState zeta).vars x=(externalState eta).vars x := by
    exact unitarySetupState_keep F q d n eta x hexp hin hout hcount hadj
  have hetaMod : (externalState eta).vars canonical.modBase=0 := by
    simpa [externalState] using
      ((keep _ (by simp [ordinaryGram,renameCom,scalarWrites];decide)).trans hgamma.modBase)
  have hetaWs : (externalState eta).vars
      Problem18P34AssemblyMatrixGramSetup20261003.ws=plainBase F.e := by
    simpa [externalState] using
      ((keep _ (by simp [ordinaryGram,renameCom,scalarWrites];decide)).trans hgamma.workspace)
  have hzMod : (externalState zeta).vars canonical.modBase=0 :=
    (zkeep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hetaMod
  have hzWs : (externalState zeta).vars Problem18P34AssemblyMatrixGramSetup20261003.ws=
      plainBase F.e :=
    (zkeep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hetaWs
  have hzHeight : (externalState zeta).vars
      Problem18P34AssemblyMatrixGramSetup20261003.height=d :=
    (zkeep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hheight
  have hzWidth : (externalState zeta).vars
      Problem18P34AssemblyMatrixGramSetup20261003.width=n :=
    (zkeep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hwidth
  have hzSrc : (externalState zeta).vars
      Problem18P34AssemblyMatrixGramSetup20261003.src=gatheredBase F.e d n :=
    (zkeep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((keep _ (by simp [ordinaryGram,renameCom,scalarWrites];decide)).trans hgamma.sourceBase)
  have hzDst : (externalState zeta).vars
      Problem18P34AssemblyMatrixGramSetup20261003.dst=gramBase F.e d n :=
    (zkeep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((keep _ (by simp [ordinaryGram,renameCom,scalarWrites];decide)).trans hgamma.destBase)
  have hzWork : (externalState zeta).vars
      Problem18P34AssemblyMatrixGramSetup20261003.work=gramScratchBase F.e d n :=
    (zkeep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((keep _ (by simp [ordinaryGram,renameCom,scalarWrites];decide)).trans hgamma.workBase)
  have hzAdj : (externalState zeta).vars
      Problem18P34AssemblyMatrixGramSetup20261003.adj=poweredBase F.e d n :=
    unitarySetupState_adj F q d n eta
  have hzMemLen : ((externalState zeta).arrs canonical.mem).length=
      (sigma.arrs workBank).length := by
    change (eta.arrs workBank).length=(sigma.arrs workBank).length
    rw [hlens workBank]
    exact hgamma.work_length
  have hzvalid : ValidMemory F B (externalState zeta) := by
    have v1:=Problem18IMPMatrixDot20261001.validMemory_setVar F hvalid
      canonical.exp q (by decide) (by decide) (by decide)
    have v2:=Problem18IMPMatrixDot20261001.validMemory_setVar F v1
      Problem18IMPMatrixPowerMap20261001.inputBase (plainBase F.e)
      (by decide) (by decide) (by decide)
    have v3:=Problem18IMPMatrixDot20261001.validMemory_setVar F v2
      Problem18IMPMatrixPowerMap20261001.outputBase (poweredBase F.e d n)
      (by decide) (by decide) (by decide)
    have v4:=Problem18IMPMatrixDot20261001.validMemory_setVar F v3
      Problem18IMPMatrixPowerMap20261001.count (n*d)
      (by decide) (by decide) (by decide)
    have v5:=Problem18IMPMatrixDot20261001.validMemory_setVar F v4
      Problem18P34AssemblyMatrixGramSetup20261003.adj (poweredBase F.e d n)
      (by decide) (by decide) (by decide)
    simpa [zeta,unitarySetupState,externalState] using v5
  have hzslots : Slots F canonical Problem18P34AssemblyMatrixGramSetup20261003.ws
      0 B (externalState zeta) := by
    apply zeroSlots F (externalState zeta) hzvalid
      (by rw [hzMod]
          have hf:=hslots.fit
          rw [hetaWs] at hf
          simpa [zeta,unitarySetupState,externalState,plainBase] using hf)
      (by decide)
    · rw [hzWs]
      have hf:=hslots.fit
      rw [hetaWs] at hf
      simpa [zeta,unitarySetupState,externalState] using hf
    · rw [hzMod,hzWs]
      simp [plainBase]
    · simpa [zeta,unitarySetupState,externalState] using hslots.base.scratch_fit
    · change (unitarySetupState F q d n eta).vars canonical.exp<B
      rw [unitarySetupState_exp]
      exact h.q_word
  have hmul : Problem18P34AssemblyMatrixMultiply20261003.Input F B 0 d n
      (externalState zeta) := {
    valid:=hzvalid
    slots:=hzslots
    height_eq:=hzHeight
    width_eq:=hzWidth
    height_pos:=h.height_pos
    width_pos:=h.width_pos
    height_word:=h.height_word
    width_word:=h.width_word
    square_word:=h.square_word
    modulus_before:=by
      rw [hzMod,hzAdj]
      unfold poweredBase plainBase rectangularCells
      omega
    adj_before:=by
      rw [hzAdj,hzSrc]
      simp [gatheredBase,poweredBase,rectangularCells,Nat.mul_assoc,
        Nat.mul_comm,Nat.mul_left_comm]
    source_before:=by
      rw [hzSrc,hzDst]
      simp [gramBase,gatheredBase,rectangularCells,Nat.mul_assoc,
        Nat.mul_comm,Nat.mul_left_comm]
    output_before:=by
      rw [hzDst,hzWork]
      simp [gramScratchBase,gramBase,Nat.mul_assoc,Nat.mul_comm,
        Nat.mul_left_comm]
    work_fit:=by
      rw [hzWork,hzMemLen]
      simpa [d,n] using h.work_fit }
  have hpower : Problem18IMPMatrixPowerMap20261001.Input F B
      (externalState zeta) := {
    valid:=hzvalid
    bound:=by
      change (unitarySetupState F q d n eta).vars
        Problem18IMPMatrixPowerMap20261001.count<B
      rw [unitarySetupState_count]
      simpa [Nat.mul_comm] using h.height_width_word
    exponent:=by
      change (unitarySetupState F q d n eta).vars canonical.exp<B
      rw [unitarySetupState_exp]
      exact h.q_word
    source:=by
      change (unitarySetupState F q d n eta).vars
          Problem18IMPMatrixPowerMap20261001.inputBase+
        F.e*(unitarySetupState F q d n eta).vars
          Problem18IMPMatrixPowerMap20261001.count≤
        ((externalState zeta).arrs canonical.mem).length
      rw [unitarySetupState_input,unitarySetupState_count,hzMemLen]
      exact (by
        dsimp only [d,n]
        have hh:=h.work_fit
        apply Nat.le_trans ?_ hh
        simp [gramScratchBase,gramBase,gatheredBase,poweredBase,plainBase,
          rectangularCells,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
        omega)
    output:=by
      change (unitarySetupState F q d n eta).vars
          Problem18IMPMatrixPowerMap20261001.outputBase+
        F.e*(unitarySetupState F q d n eta).vars
          Problem18IMPMatrixPowerMap20261001.count≤
        ((externalState zeta).arrs canonical.mem).length
      rw [unitarySetupState_output,unitarySetupState_count,hzMemLen]
      exact (by
        dsimp only [d,n]
        have hh:=h.work_fit
        apply Nat.le_trans ?_ hh
        simp [gramScratchBase,gramBase,gatheredBase,poweredBase,plainBase,
          rectangularCells,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
        omega)
    separate:=Or.inr (by
      change (unitarySetupState F q d n eta).vars
          Problem18IMPMatrixPowerMap20261001.inputBase+
        F.e*(unitarySetupState F q d n eta).vars
          Problem18IMPMatrixPowerMap20261001.count≤
        (unitarySetupState F q d n eta).vars
          Problem18IMPMatrixPowerMap20261001.outputBase
      rw [unitarySetupState_input,unitarySetupState_output,
        unitarySetupState_count]
      unfold poweredBase plainBase rectangularCells
      ring_nf
      omega)
    modulus:=Or.inr (by
      change (externalState zeta).vars canonical.modBase+F.e≤
        (unitarySetupState F q d n eta).vars
          Problem18IMPMatrixPowerMap20261001.outputBase
      rw [hzMod,unitarySetupState_output]
      unfold poweredBase plainBase rectangularCells
      omega) }
  have hcount : (externalState zeta).vars
      Problem18IMPMatrixPowerMap20261001.count=n*d := by
    exact unitarySetupState_count F q d n eta
  have hout : (externalState zeta).vars
      Problem18IMPMatrixPowerMap20261001.outputBase=
      (externalState zeta).vars Problem18P34AssemblyMatrixGramSetup20261003.adj := by
    change (unitarySetupState F q d n eta).vars
      Problem18IMPMatrixPowerMap20261001.outputBase=
      (unitarySetupState F q d n eta).vars
        Problem18P34AssemblyMatrixGramSetup20261003.adj
    exact (unitarySetupState_output F q d n eta).trans
      (unitarySetupState_adj F q d n eta).symm
  have htransZ : matrix F (externalState zeta)
      ((externalState zeta).vars Problem18IMPMatrixPowerMap20261001.inputBase)
      n d =
      (matrix F (externalState zeta)
        ((externalState zeta).vars Problem18P34AssemblyMatrixGramSetup20261003.src)
        d n).transpose := by
    have hsource : matrix F (externalState eta)
        (gatheredBase F.e d n) d n=
        matrix F (externalState gamma) (gatheredBase F.e d n) d n := by
      apply Problem18P34AssemblyMatrixMemory20261003.matrix_congr F
      intro j hj
      have hjRect : j< rectangularCells F.e d n := by
        simpa [rectangularCells,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
          using hj
      have hjGram : gatheredBase F.e d n+j<gramBase F.e d n := by
        simpa [gramBase] using Nat.add_lt_add_left hjRect (gatheredBase F.e d n)
      have hadjAway : plainBase F.e+F.e*(d*n)≤gatheredBase F.e d n+j := by
        unfold gatheredBase poweredBase rectangularCells
        omega
      apply hframe
      · rw [hgamma.work_length]
        exact hjGram.trans_le ((by
          unfold gramScratchBase; omega : gramBase F.e d n≤
            gramScratchBase F.e d n+3*F.e).trans h.work_fit)
      · right
        rw [hgamma.adjBase]
        simpa [d,n] using hadjAway
      · left
        rw [hgamma.destBase]
        simpa [d,n] using hjGram
      · left
        rw [hgamma.workBase]
        exact hjGram.trans_le (Nat.le_add_right _ _)
    have ht:=htranspose
    rw [hgamma.adjBase,hgamma.sourceBase,←hsource] at ht
    change matrix F (externalState zeta)
      ((unitarySetupState F q d n eta).vars
        Problem18IMPMatrixPowerMap20261001.inputBase) n d =
      (matrix F (externalState zeta)
        ((externalState zeta).vars Problem18P34AssemblyMatrixGramSetup20261003.src)
        d n).transpose
    rw [unitarySetupState_input,hzSrc]
    simpa [zeta,unitarySetupState,externalState] using ht
  obtain ⟨tau,hunitary,hunitValid,hunitSlots,hproduct,hunitLens,
      hunitNative,hui,huo⟩:=
    unitaryGram_full_run F zeta hmul hpower hcount hout htransZ
  have hexpz : (externalState zeta).vars canonical.exp=q :=
    unitarySetupState_exp F q d n eta
  rw [hexpz] at hunitary hproduct
  have heq : gamma.vars "u"=1 := by simpa using hgamma.unitary
  have hzeroB : 0<B := by
    have hs:=h.nativeSlots.slots_word
    omega
  have honeB : 1<B := by
    have hw:=h.nativeValid.arithmetic_word
    have h2:=F.prime.two_le
    nlinarith
  have hcond : (Cond.eq (.var "u") (.lit 0)).evalB B gamma=some false := by
    have ev : (Expr.var "u").evalB B gamma=some 1 :=
      by simpa [heq] using
        (evalB_var (B:=B) (σ:=gamma) (x:="u") (by rw [heq];exact honeB))
    have ez : (Expr.lit 0).evalB B gamma=some 0 :=
      evalB_lit hzeroB
    simp [Cond.evalB,ev,ez]
  have hbranch : Run B gramProgram gamma tau
      (20000+Problem18P34AssemblyMatrixGram20261003.cost F.e d n+
        (((Problem18IMPMatrixPowerMap20261001.stepCost F.e q+4)*(n*d)+6)+
          (15+Problem18IMPMatrixProductLoop20261001.cost F.e n d n))) := by
    have hseq:=hordinary.seq (hsetup.seq hunitary)
    exact (Run.ite_false hcond hseq).mono (by
      simp [gramProgram,d,n]
      omega)
  have hrun : Run B
      (.seq (.seq modulusCopy (.seq boundaryGather gramLayoutSetup)) gramProgram)
      sigma tau (unitaryBoundaryGramCost F q a b c) := by
    exact (hgamma.run.seq hbranch).mono (by
      simp [unitaryBoundaryGramCost,d,n]
      omega)
  have hscalar (x : String) (hx : x∉scalarWrites
      (.seq (.seq modulusCopy (.seq boundaryGather gramLayoutSetup)) gramProgram)) :
      tau.vars x=sigma.vars x := (run_frame hrun).1 x hx
  have hmem : tau.arrs canonical.mem=sigma.arrs canonical.mem :=
    (hunitNative.trans hnative).trans hgamma.native_memory
  have hexp : tau.vars canonical.exp<B := by
    rw [(run_frame hunitary).1 canonical.exp (by
      simp [unitaryGram,renameCom,scalarWrites]
      decide)]
    rw [show zeta.vars canonical.exp=q from unitarySetupState_exp F q d n eta]
    exact h.q_word
  have hscratch :=
    Problem18ClaudeIMPRunArrayLength20261002.Run.arrs_length hrun canonical.scratch
  have hninv:=restoreNativeInvariants F h.nativeValid h.nativeSlots hmem
    (by rw [hscratch]; exact h.nativeValid.scratch_word)
    (by rw [hscratch]; exact h.nativeSlots.base.scratch_fit)
    (hscalar canonical.e (by
      simp [modulusCopy,modulusCopySetup,boundaryGather,gramLayoutSetup,
        gramProgram,ordinaryGram,unitaryGram,unitarySetup,assignAll,renameCom,
        copyGram,copyBody,scalarWrites]
      decide))
    (hscalar canonical.p (by
      simp [modulusCopy,modulusCopySetup,boundaryGather,gramLayoutSetup,
        gramProgram,ordinaryGram,unitaryGram,unitarySetup,assignAll,renameCom,
        copyGram,copyBody,scalarWrites]
      decide))
    (hscalar canonical.modBase (by
      simp [modulusCopy,modulusCopySetup,boundaryGather,gramLayoutSetup,
        gramProgram,ordinaryGram,unitaryGram,unitarySetup,assignAll,renameCom,
        copyGram,copyBody,scalarWrites]
      decide))
    (hscalar Problem18IMPBoundaryPhaseState20261002.workspaceName (by
      simp [modulusCopy,modulusCopySetup,boundaryGather,gramLayoutSetup,
        gramProgram,ordinaryGram,unitaryGram,unitarySetup,assignAll,renameCom,
        copyGram,copyBody,scalarWrites]
      decide)) hexp
  refine ⟨tau,{
    run:=⟨unitaryBoundaryGramCost F q a b c,Nat.le_add_left _ _,hrun⟩
    first:=h.first
    externalValid:=hunitValid
    externalSlots:=hunitSlots
    gram:=?_
    native_memory:=hmem
    nativeValid:=hninv.1
    nativeSlots:=hninv.2
    exp_word:=hexp
    input:=(hui.trans hi).trans hgamma.input
    output:=(huo.trans ho).trans hgamma.output }⟩
  have hp:=hproduct
  rw [hzDst,hzSrc] at hp
  refine hp.trans ?_
  have hsourceZ : matrix F (externalState zeta)
      (gatheredBase F.e d n) d n=
      Problem18DimensionOneBoundary20260930.matrixOf
        (Problem18IMPBoundaryOrientationAdapter20261002.sortedBoundaryTensor
          (sortOrder a b c) A h.first) := by
    rw [←hgamma.sourceMatrix]
    apply Problem18P34AssemblyMatrixMemory20261003.matrix_congr F
    intro j hj
    have hjRect : j< rectangularCells F.e d n := by
      simpa [rectangularCells,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
        using hj
    have hjGram : gatheredBase F.e d n+j<gramBase F.e d n := by
      simpa [gramBase] using Nat.add_lt_add_left hjRect (gatheredBase F.e d n)
    have hadjAway : plainBase F.e+F.e*(d*n)≤gatheredBase F.e d n+j := by
      unfold gatheredBase poweredBase rectangularCells
      omega
    apply hframe
    · rw [hgamma.work_length]
      exact hjGram.trans_le ((by
        unfold gramScratchBase; omega : gramBase F.e d n≤
          gramScratchBase F.e d n+3*F.e).trans h.work_fit)
    · right
      rw [hgamma.adjBase]
      simpa [d,n] using hadjAway
    · left
      rw [hgamma.destBase]
      simpa [d,n] using hjGram
    · left
      rw [hgamma.workBase]
      exact hjGram.trans_le (Nat.le_add_right _ _)
  rw [hsourceZ]
  simp [Problem18IMPBoundaryDispatchAdapter20261002.boundaryGram,
    Problem18BinaryPower20260930.binaryPower_correct,Matrix.transpose_map]

end Mathproof.Problem18P36BoundaryRoutedController20261003

namespace Mathproof.Problem18P36BoundaryRoutedController20261003

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001
open Problem18ClaudeIMPSlots20261001 Problem18IMPMatrixMemory20261001
open Problem18TensorSorting20261001 Problem18IMPBoundarySizeExpressions20261002
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem boundary_gram_run (F : FieldPresentation K)
    {B a b c : Nat} {u : Bool} {q : Nat} {A : RectTensor a b c K}
    (sigma : Env) (h : BoundaryInput F B a b c u q A sigma) :
    ∃tau, BoundaryAfterGram F B a b c u q A sigma tau := by
  cases u with
  | false => exact boundary_ordinary_gram_run F sigma h
  | true => exact boundary_unitary_gram_run F sigma h

/-- Reassociate the five certified stages into the literal right-associated
syntax of boundaryController. -/
theorem boundary_reassociate {B k l : Nat} {sigma theta tau : Env}
    (h : Run B
      (.seq (.seq modulusCopy (.seq boundaryGather gramLayoutSetup)) gramProgram)
      sigma theta k)
    (h' : Run B (.seq nativeCopySetup nativeTail) theta tau l) :
    Run B boundaryController sigma tau (k+l) := by
  obtain ⟨kh,hkh,hbig⟩:=h
  obtain ⟨kl,hkl,hbig'⟩:=h'
  cases hbig with
  | seq hleft hgram =>
    cases hleft with
    | seq hmod hrest =>
      cases hrest with
      | seq hgather hlayout =>
        cases hbig' with
        | seq hnative htail =>
          refine ⟨_,Nat.add_le_add hkh hkl,?_⟩
          have hb:=BigStepB.seq hmod (BigStepB.seq hgather
            (BigStepB.seq hlayout (BigStepB.seq hgram
              (BigStepB.seq hnative htail))))
          convert hb using 1 <;> (try simp only [boundaryController]) <;> omega

/-- Explicit operation ceiling of the full routed boundary controller. -/
noncomputable def boundaryControllerCost (F : FieldPresentation K) (q a b c : Nat) : Nat :=
  boundaryGramCost F q a b c+
    (10000+(20*(boundaryWidth a b c*boundaryWidth a b c*F.e)+12+
      Problem18P35BoundaryCompleteNative20261003.cost F (boundaryWidth a b c)))

/-- Full routed boundary lane: modulus transport, sorted gather, ordinary or
unitary Gram, native-bank copy, and the completed fixed recognizer, with its
explicit cost ceiling. -/
theorem boundaryController_run_cost (F : FieldPresentation K)
    {B a b c : Nat} {u : Bool} {q : Nat} {A : RectTensor a b c K}
    (sigma : Env) (h : BoundaryInput F B a b c u q A sigma) :
    ∃tau t, t≤boundaryControllerCost F q a b c ∧
      Run B boundaryController sigma tau t ∧
      (tau.vars Problem18P36BoundaryDecision20261002.resultReg=1 ↔
        Problem18CyclicBoundaryRecognizer20261002.guardedRegularCheck
          (Problem18IMPBoundaryDispatchAdapter20261002.boundaryGram u q
            (Problem18IMPBoundaryOrientationAdapter20261002.sortedBoundaryTensor
              (sortOrder a b c) A h.first))=true) ∧
      (tau.vars Problem18P36BoundaryDecision20261002.resultReg=0 ∨
        tau.vars Problem18P36BoundaryDecision20261002.resultReg=1) ∧
      tau.vars Problem18P36BoundaryDecision20261002.resultReg<B ∧
      tau.inp=sigma.inp ∧ tau.out=sigma.out := by
  let n:=boundaryWidth a b c
  let d:=boundaryHeight a b c
  obtain ⟨theta,htheta⟩:=boundary_gram_run F sigma h
  obtain ⟨gramCost,hgramle,hgramrun⟩:=htheta.run
  have preserve (x : String) (hx : x∉scalarWrites
      (.seq (.seq modulusCopy (.seq boundaryGather gramLayoutSetup)) gramProgram)) :
      theta.vars x=sigma.vars x := (run_frame hgramrun).1 x hx
  have he : theta.vars canonical.e=F.e := by
    exact (preserve canonical.e (by
      simp [modulusCopy,modulusCopySetup,boundaryGather,gramLayoutSetup,
        gramProgram,unitarySetup,assignAll,renameCom,copyGram,copyBody,scalarWrites]
      decide)).trans h.nativeValid.degree
  have hn : theta.vars Problem18IMPTensorGather20261002.cols=n := by
    exact (preserve _ (by
      simp [modulusCopy,modulusCopySetup,boundaryGather,gramLayoutSetup,
        gramProgram,unitarySetup,assignAll,renameCom,copyGram,copyBody,scalarWrites]
      decide)).trans h.cols_eq
  have hd : theta.vars Problem18P36LargeCovariantController20261003.dimC=d := by
    exact (preserve _ (by
      simp [modulusCopy,modulusCopySetup,boundaryGather,gramLayoutSetup,
        gramProgram,unitarySetup,assignAll,renameCom,copyGram,copyBody,scalarWrites]
      decide)).trans h.dimC_eq
  have ep:=plainAdjointExpr_eval he h.degree_word h.plain_word
  have er:=rectangularCellsExpr_eval he hd hn h.degree_word h.height_word
    h.width_word h.height_width_word h.rectangular_word
  have epow:=poweredAdjointExpr_eval ep er h.powered_word
  have esource:=sourceExpr_eval epow er h.gathered_word
  have edst:=destinationExpr_eval esource er h.gram_word
  have hnativeSetup:=nativeCopySetup_run F theta he hn h.degree_word
    h.width_word h.square_word
    (by simpa [n,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h.square_cells_word)
    edst h.native_base_majorant
  let zeta:=nativeSetupState F d n theta
  have hzvalid : ValidMemory F B zeta := by
    have v1:=Problem18IMPMatrixDot20261001.validMemory_setVar F htheta.nativeValid
      copyCount (n*n*F.e) (by decide) (by decide) (by decide)
    have v2:=Problem18IMPMatrixDot20261001.validMemory_setVar F v1
      externalBase (gramBase F.e d n) (by decide) (by decide) (by decide)
    have v3:=Problem18IMPMatrixDot20261001.validMemory_setVar F v2
      nativeBase (F.e+1+Problem18IMPBoundaryCyclicLayout20261002.matrix n*F.e)
      (by decide) (by decide) (by decide)
    simpa [zeta,nativeSetupState] using v3
  have hzslots : Slots F canonical
      Problem18IMPBoundaryPhaseState20261002.workspaceName
      (Problem18IMPBoundaryCyclicLayout20261002.slots n) B zeta := by
    have s1:=Slots.setVar F canonical htheta.nativeSlots (x:=copyCount) (by decide) (by decide)
      (n*n*F.e)
    have s2:=Slots.setVar F canonical s1 (x:=externalBase) (by decide) (by decide)
      (gramBase F.e d n)
    have s3:=Slots.setVar F canonical s2 (x:=nativeBase) (by decide) (by decide)
      (F.e+1+Problem18IMPBoundaryCyclicLayout20261002.matrix n*F.e)
    simpa [zeta,nativeSetupState] using s3
  have hworkspace : zeta.vars Problem18IMPBoundaryPhaseState20261002.workspaceName=
      F.e+1 := by
    simpa [zeta,nativeSetupState,copyCount,externalBase,nativeBase,canonical,
      Problem18IMPBoundaryPhaseState20261002.workspaceName] using
      (preserve _ (by
        simp [modulusCopy,modulusCopySetup,boundaryGather,gramLayoutSetup,
          gramProgram,unitarySetup,assignAll,renameCom,copyGram,copyBody,scalarWrites]
        decide)).trans h.workspace_eq
  have hcols : zeta.vars Problem18IMPTensorGather20261002.cols=n := by
    simpa [zeta,nativeSetupState,copyCount,externalBase,nativeBase,
      Problem18IMPTensorGather20261002.cols] using hn
  have hmod : zeta.vars canonical.modBase=0 := by
    simpa [zeta,nativeSetupState,copyCount,externalBase,nativeBase,canonical] using
      (preserve _ (by
        simp [modulusCopy,modulusCopySetup,boundaryGather,gramLayoutSetup,
          gramProgram,unitarySetup,assignAll,renameCom,copyGram,copyBody,scalarWrites]
        decide)).trans h.modBase_zero
  have hlen : (zeta.arrs canonical.mem).length=F.e+1+Problem18IMPBoundaryCyclicLayout20261002.slots n*F.e := by
    simpa [zeta,nativeSetupState,htheta.native_memory] using h.native_length
  have hworkLen : (theta.arrs workBank).length=(sigma.arrs workBank).length :=
    (run_frame hgramrun).2.2.1 workBank
  have hfitSource : gramBase F.e d n+n*n*F.e≤
      (zeta.arrs workBank).length := by
    change gramBase F.e d n+n*n*F.e≤(theta.arrs workBank).length
    rw [hworkLen]
    have hle : gramBase F.e d n+n*n*F.e≤
        gramScratchBase F.e d n+3*F.e := by
      unfold gramScratchBase
      ring_nf
      omega
    exact hle.trans (by simpa [d,n] using h.work_fit)
  have hword : ∀k<n*n*F.e,
      (zeta.arrs workBank).getD (gramBase F.e d n+k) 0<B := by
    intro k hk
    have hlt : gramBase F.e d n+k<
        ((externalState theta).arrs canonical.mem).length := by
      change gramBase F.e d n+k<(theta.arrs workBank).length
      exact (show gramBase F.e d n+k<gramBase F.e d n+n*n*F.e by
        omega).trans_le hfitSource
    exact (htheta.externalValid.coefficients _ hlt).trans (by
      have hh:=h.nativeValid.arithmetic_word
      nlinarith)
  have hprime : ∀k<n*n*F.e,
      (zeta.arrs workBank).getD (gramBase F.e d n+k) 0<F.p := by
    intro k hk
    apply htheta.externalValid.coefficients
    change gramBase F.e d n+k<(theta.arrs workBank).length
    exact (show gramBase F.e d n+k<gramBase F.e d n+n*n*F.e by
      omega).trans_le hfitSource
  have hmat : matrix F (externalState zeta) (gramBase F.e d n) n n=
      Problem18IMPBoundaryDispatchAdapter20261002.boundaryGram u q
        (Problem18IMPBoundaryOrientationAdapter20261002.sortedBoundaryTensor
          (sortOrder a b c) A h.first) := by
    simpa [zeta,nativeSetupState,externalState] using htheta.gram
  obtain ⟨tau,htail,hfinalSlots,hresult,hi,ho⟩:=
    nativeTail_run F zeta hzslots hzvalid h.width_word
      (by simpa [n,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
        h.square_cells_word) hworkspace hcols
      (by simp [zeta,nativeSetupState,copyCount,externalBase,nativeBase,n])
      (by simp [zeta,nativeSetupState,copyCount,externalBase,nativeBase,d,n])
      (by simp [zeta,nativeSetupState,copyCount,externalBase,nativeBase,n])
      h.source_segment_word h.native_segment_word hfitSource hmod hlen
      hword hprime hmat h.boundary_words h.terminal_word
  have hpair : Run B (.seq nativeCopySetup nativeTail) theta tau
      (10000+(20*(n*n*F.e)+12+
        Problem18P35BoundaryCompleteNative20261003.cost F n)) := by
    exact (hnativeSetup.seq htail).mono (by omega)
  have hresultBit:=nativeTail_result_bit htail
  have hresultBound : tau.vars Problem18P36BoundaryDecision20261002.resultReg<B := by
    have hs:=hfinalSlots.slots_word
    have hslotsPos : 1<Problem18IMPBoundaryCyclicLayout20261002.slots n := by
      obtain ⟨_,h6,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=
        Problem18IMPBoundaryCyclicLayout20261002.allocation n
      omega
    rcases hresultBit with hzero|hone <;> omega
  refine ⟨tau,gramCost+
      (10000+(20*(n*n*F.e)+12+
        Problem18P35BoundaryCompleteNative20261003.cost F n)),?_,?_,hresult,
      hresultBit,hresultBound,hi.trans htheta.input,ho.trans htheta.output⟩
  · exact Nat.add_le_add_right hgramle _
  · exact boundary_reassociate hgramrun hpair

end Mathproof.Problem18P36BoundaryRoutedController20261003
end

-- Module 1027/1686: Mathproof.Meta.Problem18P34Input20261002Header
section
/-! Read the actual root query header without echoing it into the answer tape.
The remaining input is exactly the modulus followed by the two tensor payloads. -/
set_option autoImplicit false
namespace Mathproof.Problem18P34Input20261002Header
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18RootRetainedValidatorIMP20261001 Problem18IMPFieldLayout20261001
open Problem18RAMUniformRootRuntime20261001

def reads : List String → Com
  | []=>.skip
  | x::xs=>.seq (.read x) (reads xs)

theorem reads_run (ns : List String) (ws : List Nat) (σ : Env) (B : Nat)
    (hlen : ns.length≤ws.length) (hin : σ.inp=ws) :
    Run B (reads ns) σ (readEnv ns ws σ) (ns.length+1) := by
  induction ns generalizing ws σ with
  | nil=>exact Run.skip
  | cons x xs ih=>
    cases ws with
    | nil=>simp at hlen
    | cons w ws=>
      have hr : Run B (.read x) σ {σ.setVar x w with inp:=ws} 1 := Run.read hin
      have ht := ih ws {σ.setVar x w with inp:=ws} (by simpa using hlen) rfl
      simpa only [reads,readEnv,List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hr.seq ht

def headerNames : List String :=
  ["P34.input.length","tag","u","q",canonical.p,canonical.e,"a","b","c"]

def program : Com := reads headerNames

def after {K : Type} [Field K] (F : FieldPresentation K) (u : Bool) (q : Nat)
    {a b c : Nat} (A T : RectTensor a b c K) (ext : String→Nat) : Env :=
  readEnv headerNames ((queryWords F u q A T).length::queryWords F u q A T)
    (initEnv ext ((queryWords F u q A T).length::queryWords F u q A T))

theorem run {K : Type} [Field K] (F : FieldPresentation K) (u : Bool) (q : Nat)
    {a b c : Nat} (A T : RectTensor a b c K) (ext : String→Nat) (B : Nat) :
    Run B program (initEnv ext ((queryWords F u q A T).length::queryWords F u q A T))
      (after F u q A T ext) 10 := by
  apply reads_run
  · simp [headerNames,queryWords,header]
  · rfl

theorem input {K : Type} [Field K] (F : FieldPresentation K) (u : Bool) (q : Nat)
    {a b c : Nat} (A T : RectTensor a b c K) (ext : String→Nat) :
    (after F u q A T ext).inp=
      (List.finRange F.e).map (fun i=>(F.modulus i).val)++tensorCoordinates F A++tensorCoordinates F T := by
  simp [after,readEnv,headerNames,queryWords,header,List.append_assoc]

theorem fields {K : Type} [Field K] (F : FieldPresentation K) (u : Bool) (q : Nat)
    {a b c : Nat} (A T : RectTensor a b c K) (ext : String→Nat) :
    let σ:=after F u q A T ext
    σ.vars "tag"=1 ∧ σ.vars "u"=u.toNat ∧ σ.vars "q"=q ∧
    σ.vars canonical.p=F.p ∧ σ.vars canonical.e=F.e ∧
    σ.vars "a"=a ∧ σ.vars "b"=b ∧ σ.vars "c"=c ∧
    (∀ arr,σ.arrs arr=List.replicate (ext arr) 0) ∧ σ.out=[] := by
  simp [after,readEnv,headerNames,queryWords,header,List.append_assoc,canonical,initEnv]
end Mathproof.Problem18P34Input20261002Header
end

-- Module 1028/1686: Mathproof.Meta.Problem18P34Input20261002Payload
section
/-! Actual root query ingestion: presentation modulus and both tensor payloads.
No dense-system encoding is substituted for queryWords. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
namespace Mathproof.Problem18P34Input20261002Payload
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldIO20261001
open Problem18IMPFieldAddition20261001
open Problem18IMPTensorGather20261002 Problem18IMPRoutedPayloadLoader20261002
open Problem18RootRetainedValidatorIMP20261001 Problem18RAMUniformRootRuntime20261001
open Problem18P34Input20261002Header

def modIO : Names := ⟨canonical.mem,canonical.modBase,loadIndex,canonical.e,loadValue⟩
def totalExpr : Expr := .bin .mul (.lit 2)
  (.bin .mul (.bin .mul (.bin .mul (.var "a") (.var "b")) (.var "c")) (.var canonical.e))
def program : Com :=
  .seq Problem18P34Input20261002Header.program <|
  .seq (.assign canonical.modBase (.lit 0)) <|
  .seq (readBlock modIO) <|
  .seq (.assign base (.lit 0)) <|
  .seq (.assign total totalExpr) <| readBlock loadNames

variable {K : Type} [Field K] (F : FieldPresentation K)

def modWords : List Nat := (List.finRange F.e).map fun i=>(F.modulus i).val

def modPrepared (u : Bool) (q : Nat) {a b c : Nat} (A T : RectTensor a b c K) (ext : String→Nat) : Env :=
  (after F u q A T ext).setVar canonical.modBase 0

def modLoaded (u : Bool) (q : Nat) {a b c : Nat} (A T : RectTensor a b c K) (ext : String→Nat) : Env :=
  readState modIO (modPrepared F u q A T ext) (modWords F)
    (tensorCoordinates F A++tensorCoordinates F T) F.e

def prepared (u : Bool) (q : Nat) {a b c : Nat} (A T : RectTensor a b c K) (ext : String→Nat) : Env :=
  ((modLoaded F u q A T ext).setVar base 0).setVar total (2*(a*b*c*F.e))

def result (u : Bool) (q : Nat) {a b c : Nat} (A T : RectTensor a b c K) (ext : String→Nat) : Env :=
  readState loadNames (prepared F u q A T ext) (tensorCoordinates F A++tensorCoordinates F T) [] (2*(a*b*c*F.e))

theorem total_eval (B a b c e : Nat) (σ : Env) (ha : 0<a) (hb : 0<b) (hc : 0<c) (he : 0<e)
    (hbound : 2*(a*b*c*e)<B) (h2 : 2<B)
    (hva : σ.vars "a"=a) (hvb : σ.vars "b"=b) (hvc : σ.vars "c"=c) (hve : σ.vars canonical.e=e) :
    totalExpr.evalB B σ=some (2*(a*b*c*e)) := by
  have hab:=Nat.mul_pos ha hb
  have habc:=Nat.mul_pos hab hc
  have habce:=Nat.mul_pos habc he
  have habL : a*b≤a*b*c*e := (Nat.le_mul_of_pos_right _ hc).trans (Nat.le_mul_of_pos_right _ he)
  have habcL : a*b*c≤a*b*c*e := Nat.le_mul_of_pos_right _ he
  have haL : a≤a*b*c*e := (Nat.le_mul_of_pos_right _ hb).trans habL
  have hbL : b≤a*b*c*e := (Nat.le_mul_of_pos_left _ ha).trans habL
  have hcL : c≤a*b*c*e := (Nat.le_mul_of_pos_left _ hab).trans habcL
  have heL : e≤a*b*c*e := Nat.le_mul_of_pos_left _ habc
  have ev (x : String) (v : Nat) (hv : σ.vars x=v) (hb' : v<B) : (Expr.var x).evalB B σ=some v := by
    rw [←hv]; exact evalB_var (by rwa [hv])
  exact evalB_bin (op:=.mul) (evalB_lit h2)
    (evalB_bin (op:=.mul)
      (evalB_bin (op:=.mul)
        (evalB_bin (op:=.mul) (ev "a" a hva (by omega)) (ev "b" b hvb (by omega)) (by change a*b<B; omega))
        (ev "c" c hvc (by omega)) (by change a*b*c<B; omega))
      (ev canonical.e e hve (by omega)) (by change a*b*c*e<B; omega)) hbound

theorem run (u : Bool) (q : Nat) {a b c B : Nat} (A T : RectTensor a b c K) (ext : String→Nat)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (h2 : 2<B) (hp : F.p<B)
    (hcount : 2*(a*b*c*F.e)<B)
    (hmem : F.e≤ext canonical.mem) (hmemB : ext canonical.mem<B)
    (hsource : 2*(a*b*c*F.e)≤ext memory) (hsourceB : ext memory<B) :
    Run B program (initEnv ext ((queryWords F u q A T).length::queryWords F u q A T))
      (result F u q A T ext) (100*(F.e+2*(a*b*c*F.e)+1)) := by
  have hhead:=Problem18P34Input20261002Header.run F u q A T ext B
  have hmod:=Run.assign (x:=canonical.modBase) (σ:=after F u q A T ext) (evalB_lit (B:=B) (by omega : 0<B))
  have hmodNames : modIO.Valid := by unfold modIO Names.Valid; decide
  have hloadmod:=readBlock_run modIO hmodNames (B:=B) (modPrepared F u q A T ext) (modWords F)
    (tensorCoordinates F A++tensorCoordinates F T)
    (by simpa [modPrepared,modWords,List.append_assoc] using Problem18P34Input20261002Header.input F u q A T ext)
    (by simp [modWords]; omega)
    (by simp [modPrepared,after,readEnv,headerNames,queryWords,header,List.append_assoc,canonical,modIO,modWords])
    (by simpa [modPrepared,after,readEnv,headerNames,queryWords,header,List.append_assoc,canonical,modIO,modWords,initEnv] using hmem)
    (by simpa [modPrepared,after,readEnv,headerNames,queryWords,header,List.append_assoc,canonical,modIO,initEnv] using hmemB)
    (by intro v hv; obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hv; exact (F.modulus i).isLt.trans hp)
  simp only [modWords,List.length_map,List.length_finRange] at hloadmod
  have hbase:=Run.assign (x:=base) (σ:=modLoaded F u q A T ext) (evalB_lit (B:=B) (by omega : 0<B))
  have ht:=Run.assign (x:=total) (σ:=(modLoaded F u q A T ext).setVar base 0)
    (total_eval B a b c F.e _ ha hb hc F.degree_pos hcount h2
      (by simp [modLoaded,readState,pointState,Names.point,modIO,modPrepared,after,readEnv,headerNames,queryWords,header,List.append_assoc,canonical,loadIndex,loadValue,base])
      (by simp [modLoaded,readState,pointState,Names.point,modIO,modPrepared,after,readEnv,headerNames,queryWords,header,List.append_assoc,canonical,loadIndex,loadValue,base])
      (by simp [modLoaded,readState,pointState,Names.point,modIO,modPrepared,after,readEnv,headerNames,queryWords,header,List.append_assoc,canonical,loadIndex,loadValue,base])
      (by simp [modLoaded,readState,pointState,Names.point,modIO,modPrepared,after,readEnv,headerNames,queryWords,header,List.append_assoc,canonical,loadIndex,loadValue,base]))
  have hlen : (tensorCoordinates F A++tensorCoordinates F T).length=2*(a*b*c*F.e) := by
    simp [Problem18TensorGatherRefinement20261002.tensorCoordinates_length]; omega
  have hdata:=readBlock_run loadNames loadNames_valid (B:=B) (prepared F u q A T ext)
    (tensorCoordinates F A++tensorCoordinates F T) []
    (by simp [prepared,modLoaded,readState,modWords]) (by rwa [hlen])
    (by simp [prepared,loadNames,hlen])
    (by simpa [prepared,modLoaded,readState,pointState,Names.point,modIO,modPrepared,after,readEnv,headerNames,queryWords,header,List.append_assoc,canonical,initEnv,loadNames,memory,base,total,Problem18TensorGatherRefinement20261002.tensorCoordinates_length,two_mul] using hsource)
    (by simpa [prepared,modLoaded,readState,pointState,Names.point,modIO,modPrepared,after,readEnv,headerNames,queryWords,header,List.append_assoc,canonical,initEnv,loadNames,memory] using hsourceB)
    (by
      intro v hv
      rcases List.mem_append.mp hv with hv|hv
      all_goals
        simp only [tensorCoordinates,List.mem_flatMap,List.mem_map,List.mem_finRange,true_and] at hv
        obtain ⟨k,i,j,t,rfl⟩:=hv
        exact (F.coordinate _ t).isLt.trans hp)
  rw [hlen] at hdata
  apply (hhead.seq (hmod.seq (hloadmod.seq (hbase.seq (ht.seq hdata))))).mono
  simp [Expr.size,totalExpr]
  omega
end Mathproof.Problem18P34Input20261002Payload
end

-- Module 1029/1686: Mathproof.Meta.Problem18P36LargeNativeReset20261004
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# P36 large route: native-memory resets

Two tiny literal programs used by the large lane after the second P33 call,
whose memory effect outside its slots is not exported:

* `oneSlotReset addr` writes the exact canonical field one `1,0,...,0` into the
  `e` words starting at `addr` (`e` is the runtime register `canonical.e`);
* `gapClear` zeroes the native word `e`, the gap between the modulus
  (words `0..e-1` when `modBase = 0`) and the slot workspace `WS = e+1`.

Both come with exact costs and complete value/frame facts.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mathproof.Problem18P36LargeNativeReset20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18IMPFieldLayout20261001 Problem18IMPFieldAddition20261001

def resetBase : String := "P36.large.reset.base"
def resetIndex : String := "P36.large.reset.index"

/-- Field names steering the generic `pointState` bookkeeping. -/
def resetNames : FieldNames := { canonical with i := resetIndex, outBase := resetBase }

def resetBody : Com :=
  .seq (.store canonical.mem (.add (.var resetBase) (.var resetIndex)) (.lit 0))
    (.assign resetIndex (.add (.var resetIndex) (.lit 1)))

/-- Write the canonical field one `1,0,...,0` at the `e` words starting at `addr`. -/
def oneSlotReset (addr : Expr) : Com :=
  .seq (.assign resetBase addr) <|
  .seq (.assign resetIndex (.lit 0)) <|
  .seq (.while (.lt (.var resetIndex) (.var canonical.e)) resetBody) <|
    .store canonical.mem (.var resetBase) (.lit 1)

/-- Zero native word `e`. -/
def gapClear : Com := .store canonical.mem (.var canonical.e) (.lit 0)

/-- State after zeroing the first `j` words. -/
def zeroState (σ : Env) (j : Nat) : Env := pointState σ resetNames (fun _ => 0) j

theorem resetBody_run {B e j : Nat} (σ : Env)
    (hd : σ.vars resetBase + e ≤ (σ.arrs canonical.mem).length)
    (hlen : (σ.arrs canonical.mem).length < B) (hj : j < e) :
    Run B resetBody (zeroState σ j) (zeroState σ (j+1)) 9 := by
  let ξ := zeroState σ j
  have hi : ξ.vars resetIndex = j := by
    simp [ξ,zeroState,pointState,resetNames]
  have ho : ξ.vars resetBase = σ.vars resetBase := by
    simp [ξ,zeroState,pointState,resetNames,resetBase,resetIndex]
  have hdi : σ.vars resetBase + j < (σ.arrs canonical.mem).length := by omega
  have hdb : σ.vars resetBase + j < B := hdi.trans hlen
  have hde : (Expr.add (.var resetBase) (.var resetIndex)).evalB B ξ =
      some (σ.vars resetBase + j) := by
    exact evalB_bin (op:=Bop.add)
      (by simpa only [ho] using
        (evalB_var (σ:=ξ) (x:=resetBase) (by rw [ho]; omega)))
      (by simpa only [hi] using
        (evalB_var (σ:=ξ) (x:=resetIndex) (by rw [hi]; omega))) hdb
  have hs := Run.store (a:=canonical.mem) hde (evalB_lit (σ:=ξ) (show 0 < B by omega)) (by
    simp [ξ,zeroState,pointState,resetNames,writeValues_length,hdi])
  have einc : (Expr.add (.var resetIndex) (.lit 1)).evalB B
      (ξ.setArr canonical.mem (σ.vars resetBase + j) 0) = some (j+1) := by
    apply evalB_bin (op:=Bop.add)
    · simpa only [vars_setArr,hi] using
        (evalB_var (σ:=ξ.setArr canonical.mem (σ.vars resetBase + j) 0)
          (x:=resetIndex) (by change ξ.vars resetIndex < B; rw [hi]; omega))
    · exact evalB_lit (by omega)
    · change j+1 < B; omega
  have hr := hs.seq (Run.assign (x:=resetIndex) einc)
  have heq : ((ξ.setArr canonical.mem (σ.vars resetBase + j) 0).setVar resetIndex (j+1)) =
      zeroState σ (j+1) := pointState_next σ resetNames (fun _ => 0) j
  rw [heq] at hr
  exact hr.mono (by simp [Expr.size])

/-- Exact cost of `oneSlotReset addr` for a degree-`e` presentation. -/
def resetCost (addr : Expr) (e : Nat) : Nat :=
  (1 + addr.size) + (2 + (((9+4)*e+4) + 3))

/-- The reset writes exactly `1,0,...,0` into the `e` words at `addr`, and
changes nothing else except its two private registers. -/
theorem oneSlotReset_run {B d : Nat} (addr : Expr) (σ : Env)
    (haddr : addr.evalB B σ = some d)
    (hfit : d + σ.vars canonical.e ≤ (σ.arrs canonical.mem).length)
    (hpos : 0 < σ.vars canonical.e)
    (hlen : (σ.arrs canonical.mem).length < B) :
    ∃ τ, Run B (oneSlotReset addr) σ τ (resetCost addr (σ.vars canonical.e)) ∧
      (∀ k < σ.vars canonical.e,
        (τ.arrs canonical.mem).getD (d+k) 0 = if k = 0 then 1 else 0) ∧
      (∀ j, j < d ∨ d + σ.vars canonical.e ≤ j →
        (τ.arrs canonical.mem).getD j 0 = (σ.arrs canonical.mem).getD j 0) ∧
      (∀ x, x ≠ resetBase → x ≠ resetIndex → τ.vars x = σ.vars x) ∧
      (∀ a, a ≠ canonical.mem → τ.arrs a = σ.arrs a) ∧
      (∀ a, (τ.arrs a).length = (σ.arrs a).length) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  let e := σ.vars canonical.e
  let σ1 := σ.setVar resetBase d
  have hne1 : canonical.e ≠ resetBase := by decide
  have hne2 : canonical.e ≠ resetIndex := by decide
  have he1 : σ1.vars canonical.e = e := by simp [σ1,e,hne1]
  have hb1 : σ1.vars resetBase = d := by simp [σ1]
  have harr1 : σ1.arrs = σ.arrs := rfl
  have hfit1 : σ1.vars resetBase + e ≤ (σ1.arrs canonical.mem).length := by
    rw [hb1,harr1]; exact hfit
  have hlen1 : (σ1.arrs canonical.mem).length < B := by rw [harr1]; exact hlen
  have h1 : Run B (.assign resetBase addr) σ σ1 (1 + addr.size) := Run.assign haddr
  have heB : e < B := by
    have : e ≤ (σ.arrs canonical.mem).length := by omega
    omega
  have h2 : Run B (.assign resetIndex (.lit 0)) σ1 (zeroState σ1 0) 2 := by
    have hz : zeroState σ1 0 = σ1.setVar resetIndex 0 :=
      pointState_zero σ1 resetNames (fun _ => 0)
    rw [hz]
    exact Run.assign (evalB_lit (by omega))
  have h3 : Run B (.while (.lt (.var resetIndex) (.var canonical.e)) resetBody)
      (zeroState σ1 0) (zeroState σ1 e) ((9+4)*e+4) := by
    apply countedLoop_run resetIndex canonical.e resetBody (zeroState σ1)
    · intro i _
      simp [zeroState,pointState,resetNames]
    · intro i _
      simp [zeroState,pointState,resetNames,hne2,he1]
    · exact heB
    · intro i hi
      exact resetBody_run σ1 hfit1 hlen1 hi
  let ζ := zeroState σ1 e
  have hζb : ζ.vars resetBase = d := by
    show (if resetBase = resetIndex then e else σ1.vars resetBase) = d
    rw [if_neg (by decide)]
    exact hb1
  have hζmem : ζ.arrs canonical.mem =
      writeValues (σ.arrs canonical.mem) d (fun _ => 0) e := by
    simp [ζ,zeroState,pointState,resetNames,hb1,harr1]
  have hζlen : (ζ.arrs canonical.mem).length = (σ.arrs canonical.mem).length := by
    rw [hζmem,writeValues_length]
  have hdlt : d < (ζ.arrs canonical.mem).length := by
    rw [hζlen]; omega
  have h4 : Run B (.store canonical.mem (.var resetBase) (.lit 1)) ζ
      (ζ.setArr canonical.mem d 1) 3 := by
    have hv : (Expr.var resetBase).evalB B ζ = some d := by
      simpa only [hζb] using (evalB_var (σ:=ζ) (x:=resetBase) (by rw [hζb]; omega))
    exact (Run.store hv (evalB_lit (by omega)) hdlt).mono (by simp [Expr.size])
  let τ := ζ.setArr canonical.mem d 1
  have hτmem : τ.arrs canonical.mem =
      (writeValues (σ.arrs canonical.mem) d (fun _ => 0) e).set d 1 := by
    simp [τ,Env.setArr,hζmem]
  refine ⟨τ,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (h1.seq (h2.seq (h3.seq h4))).mono (by unfold resetCost; omega)
  · intro k hk
    rw [hτmem]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Nat.add_zero, if_true]
      exact getD_set_same _ _ _ (by rw [writeValues_length]; omega)
    · rw [if_neg hk0, getD_set_other _ _ _ _ (by rw [writeValues_length]; omega) (by omega)]
      exact writeValues_inside _ _ _ _ _ hfit hk
  · intro j hj
    by_cases hjl : j < (σ.arrs canonical.mem).length
    · rw [hτmem, getD_set_other _ _ _ _ (by rw [writeValues_length]; exact hjl) (by omega)]
      exact writeValues_outside _ _ _ _ _ hjl hj
    · have hτl : (τ.arrs canonical.mem).length = (σ.arrs canonical.mem).length := by
        rw [hτmem, List.length_set, writeValues_length]
      rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
  · intro x hx1 hx2
    simp [τ,ζ,zeroState,pointState,resetNames,Env.setArr,σ1,hx1,hx2]
  · intro a ha
    simp [τ,ζ,zeroState,pointState,resetNames,Env.setArr,σ1,ha]
  · intro a
    by_cases ha : a = canonical.mem
    · subst ha
      rw [hτmem, List.length_set, writeValues_length]
    · simp [τ,ζ,zeroState,pointState,resetNames,Env.setArr,σ1,ha]
  · simp [τ,ζ,zeroState,pointState,Env.setArr,σ1]
  · simp [τ,ζ,zeroState,pointState,Env.setArr,σ1]

end Mathproof.Problem18P36LargeNativeReset20261004
end

-- Module 1030/1686: Mathproof.Meta.Problem18P36RoutedAssembly20261003
section
/-!
# P36 concrete routed-controller assembly

This file freezes the literal controller being assembled for P36.  Every leaf
below is an existing `Com`; there is no branch function, executor, oracle, or
supplied trace.  The routed stream is read once, its tensor is stored, the
six-way memory gather installs the stable sorted tensor, and the routed branch
code selects acceptance, the fixed boundary controller, or the fixed large
covariant/algebra controller.

The program uses one explicit memory layout for both covariant families, calls
the write-free P33 core twice, and writes only their conjunction.  Its only
standalone malformed input is the dispatcher's `[0]` sentinel; all other runs
are restricted to the certified dispatcher range.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace Mathproof.Problem18P36RoutedAssembly20261003

open Lax13Proofs.Imp Lax13Proofs.Reasoning

open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldIO20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Problem18TensorSorting20261001 Problem18IMPSourceDispatch20261001
open Problem18IMPTensorGather20261002 Problem18IMPRoutedPayloadLoader20261002

/-- Registers retained from the ten-word routed header. -/
def lengthReg : String := "P36.routed.length"
def orderReg : String := "P36.routed.order"
def branchReg : String := "P36.routed.branch"
def savedSecond : String := "P36.large.second.result"
def finalResult : String := "P36.routed.result"

/-- The exact ten-word routed header following the external length prefix. -/
def routedHeaderNames : List String :=
  ["tag", "u", "q", canonical.p, canonical.e,
    "a", "b", "c", orderReg, branchReg]

/-- Field-element and machine-word sizes of the sorted tensor. -/
def tensorSlots : Expr :=
  .mul (.mul (.var "a") (.var "b")) (.var "c")
def tensorCells : Expr := .mul tensorSlots (.var canonical.e)

/-- Physical address of a canonical field slot when WS equals e+1. -/
def physicalSlot (slot : Expr) : Expr :=
  .add (.add (.var canonical.e) (.lit 1))
    (.mul slot (.var canonical.e))

/-- Sorted runtime dimensions installed by the gather (`shape (sortOrder a b c)`). -/
def dA : Expr := .var Problem18P36LargeCovariantController20261003.dimA
def dB : Expr := .var Problem18P36LargeCovariantController20261003.dimB
def dC : Expr := .var Problem18P36LargeCovariantController20261003.dimC

def secondSize : Expr := dA

def secondGenerators : Expr := .mul dB dB
def firstSize : Expr := dB

def firstGenerators : Expr := dC

/-- Layout capacities are symmetric in the routed header registers: the sum
`a+b+c` is invariant under the stable sort and bounds every sorted dimension, so
every region address is well defined before and after the gather installs the
sorted dimension registers (which only feed P33's ABI sizes). -/
def dimSum : Expr := .add (.add (.var "a") (.var "b")) (.var "c")
def capFlat : Expr := .mul dimSum dimSum
def capGen : Expr := .mul dimSum dimSum
def capSq : Expr := .mul capFlat capFlat

/-- Exact right endpoint of the P33 candidate region. -/
def candidateEnd (flat generators : Expr) : Expr :=
  .add (.add (.add (.lit 5) flat) (.mul flat flat))
    (.mul (.mul flat (.add generators (.lit 1))) flat)

/-- A deliberately bloated common prefix dominating both P33 candidate regions.
It is stated through the symmetric header bound (`candidateEnd` is monotone and
every sorted dimension is at most `a+b+c`), so the gather can place the sorted
tensor before the sorted dimension registers exist. -/
def algebraPrefix : Expr :=
  .add (candidateEnd capFlat capGen) (candidateEnd capFlat capGen)

def sortedSlot : Expr := algebraPrefix
def poweredSlot : Expr := .add sortedSlot tensorSlots
def transposedSlot : Expr := .add poweredSlot tensorSlots
def sortedBase : Expr := physicalSlot sortedSlot
def poweredBase : Expr := physicalSlot poweredSlot
def transposedBase : Expr := physicalSlot transposedSlot

/-! Raw-second/P33 slot layout. -/
def secondFamilySlot : Expr := .add transposedSlot tensorSlots
def secondRightSlot : Expr := .add secondFamilySlot (.mul capGen capFlat)
def secondOutputSlot : Expr := .add secondRightSlot capFlat
def secondScratchSlot : Expr := .add secondOutputSlot capFlat

/-! Raw-first power/family/P33 slot layout.  It reuses the large data region
after the second decision has been saved and the external tensor is gathered
again. -/
def firstGramSlot : Expr := .add transposedSlot tensorSlots
def firstPowerSlot : Expr := .add firstGramSlot capSq
def firstPowerCapacity : Expr := .mul (.mul (.lit 2) dimSum) capSq
def firstProductWorkSlot : Expr := .add firstPowerSlot firstPowerCapacity
def firstOneSlot : Expr := .add firstProductWorkSlot (.lit 3)
def firstFamilySlot : Expr := .add firstOneSlot (.lit 1)
def firstScratchSlot : Expr := .add firstFamilySlot (.mul capGen capFlat)
def firstRightSlot : Expr := .add firstScratchSlot (.lit 3)
def firstOutputSlot : Expr := .add firstRightSlot capFlat
def firstAlgebraScratchSlot : Expr := .add firstOutputSlot capFlat

abbrev seqAssignments : List (String × Expr) → Com :=
  Mathproof.Problem18IMPAssignments20261002.program

/-- Load the presentation modulus and untouched source payload only after the
total length guard has established that every read is available. -/
def loadPayloadProgram : Com :=
  .seq (.assign canonical.modBase (.lit 0)) <|
  .seq (readBlock Problem18P34Input20261002Payload.modIO) <|
  .seq (.assign Problem18IMPTensorGather20261002.base (.lit 0)) <|
  .seq (.assign Problem18IMPTensorGather20261002.total tensorCells) <|
    readBlock Problem18IMPRoutedPayloadLoader20261002.loadNames

/-- Runtime axes in stable sorted order. -/
def sortedAxes : Order → Expr × Expr × Expr
  | .abc => (.var "a", .var "b", .var "c")
  | .acb => (.var "a", .var "c", .var "b")
  | .bac => (.var "b", .var "a", .var "c")
  | .bca => (.var "b", .var "c", .var "a")
  | .cab => (.var "c", .var "a", .var "b")
  | .cba => (.var "c", .var "b", .var "a")

/-- Runtime source strides for the six stable permutations. -/
def sortedStrides : Order → Expr × Expr × Expr
  | .abc =>
      (.mul (.mul (.var "a") (.var "b")) (.var canonical.e),
       .mul (.var "b") (.var canonical.e), .var canonical.e)
  | .acb =>
      (.var canonical.e, .mul (.var "b") (.var canonical.e),
       .mul (.mul (.var "a") (.var "b")) (.var canonical.e))
  | .bac =>
      (.mul (.mul (.var "a") (.var "b")) (.var canonical.e),
       .var canonical.e, .mul (.var "b") (.var canonical.e))
  | .bca =>
      (.mul (.var "b") (.var canonical.e), .var canonical.e,
       .mul (.mul (.var "a") (.var "b")) (.var canonical.e))
  | .cab =>
      (.var canonical.e,
       .mul (.mul (.var "a") (.var "b")) (.var canonical.e),
       .mul (.var "b") (.var canonical.e))
  | .cba =>
      (.mul (.var "b") (.var canonical.e),
       .mul (.mul (.var "a") (.var "b")) (.var canonical.e),
       .var canonical.e)

/-- Scalar assignment ABI for one stable tensor permutation. -/
def gatherBindings (o : Order) : List (String × Expr) :=
  let d := sortedAxes o
  let s := sortedStrides o
  [(Problem18IMPTensorGather20261002.base, .lit 0),
   (Problem18IMPTensorGather20261002.degree, .var canonical.e),
   (Problem18IMPTensorGather20261002.rows, d.1),
   (Problem18IMPTensorGather20261002.cols, d.2.1),
   (Problem18IMPTensorGather20261002.strideK, s.1),
   (Problem18IMPTensorGather20261002.strideI, s.2.1),
   (Problem18IMPTensorGather20261002.strideJ, s.2.2),
   (Problem18IMPTensorGatherStore20261002.dest, sortedBase),
   (Problem18P36LargeCovariantController20261003.dimA, d.1),
   (Problem18P36LargeCovariantController20261003.dimB, d.2.1),
   (Problem18P36LargeCovariantController20261003.dimC, d.2.2)]

/-- Install the already verified gather-store ABI and the dimensions consumed
by both fixed large-covariant programs. -/
def configureGather (o : Order) : Com := seqAssignments (gatherBindings o)

/-- Fixed memory-to-memory sorting program.  Its exact refinement is
`tensor_gather_store_run`; the singleton specialization is
`boundary_matrix_after_gather`. -/
def sortedTensorProgram : Com :=
  .seq (sortCom configureGather)
    Problem18IMPTensorGatherStore20261002.routine

/-- Install the exact gather scalars and native workspace register required by
the fixed boundary controller, without executing the gather itself. -/
def configureBoundaryInput : Com :=
  .seq (sortCom configureGather)
    (.assign Problem18IMPBoundaryPhaseState20261002.workspaceName
      (.add (.var canonical.e) (.lit 1)))
/-- Ordinary formats use the identity adjoint, unitary formats the routed
Frobenius exponent. -/
def installAdjointExponent : Com :=
  .ite (.eq (.var "u") (.lit 1))
    (.assign canonical.exp (.var "q"))
    (.assign canonical.exp (.lit 1))

/-- Install the raw-second tensor/product buffers. -/
def configureSecondBuffers : Com :=
  seqAssignments
    [(Problem18P36LargeCovariantController20261003.sourceBase, sortedBase),
     (Problem18P36LargeCovariantController20261003.poweredBase, poweredBase),
     (Problem18P36LargeCovariantController20261003.transposedBase, transposedBase),
     (Problem18P36LargeCovariantController20261003.familyBase,
       physicalSlot secondFamilySlot),
     (Problem18P36LargeCovariantController20261003.scratchBase,
       physicalSlot secondRightSlot)]

/-- Install the raw-first Gram destination before computing (A^q)^T A. -/
def configureFirstGramBuffers : Com :=
  seqAssignments
    [(Problem18P36LargeCovariantController20261003.sourceBase, sortedBase),
     (Problem18P36LargeCovariantController20261003.poweredBase, poweredBase),
     (Problem18P36LargeCovariantController20261003.transposedBase, transposedBase),
     (Problem18P36LargeCovariantController20261003.familyBase,
       physicalSlot firstGramSlot),
     (Problem18P36LargeCovariantController20261003.scratchBase,
       physicalSlot firstPowerSlot)]

/-- Concrete runtime power/trace ABI for the certified raw-first controller. -/
def configureFirstController : Com :=
  seqAssignments
    [(Problem18P36LargeFirstController20261003.gramBase,
       physicalSlot firstGramSlot),
     (Problem18P36LargeFirstController20261003.poweredGramBase,
       physicalSlot firstPowerSlot),
     (Problem18P36LargeFirstController20261003.productWork,
       physicalSlot firstProductWorkSlot),
     (Problem18P36LargeFirstController20261003.oneBase,
       physicalSlot firstOneSlot),
     (Problem18P36LargeFirstController20261003.scratchBase,
       physicalSlot firstScratchSlot),
     (Problem18P36LargeFirstController20261003.familyBase,
       physicalSlot firstFamilySlot)]

/-- P33's exact scalar ABI.  The large candidate prefix precedes both concrete
generator families, and the right/output/scratch regions follow each family. -/
def algebraBindings (size generators generatorBase right output scratch : Expr) :
    List (String × Expr) :=
  [(Problem18IMPAlgebraProductAppend20261002.q.WS,
      .add (.var canonical.e) (.lit 1)),
   (Problem18IMPAlgebraProductAppend20261002.q.N, .mul size size),
   (Problem18IMPAlgebraProductCall20261002.sizeReg, size),
   (Problem18IMPAlgebraCandidateStep20261002.basisCount, .lit 0),
   (Problem18IMPAlgebraCandidateStep20261002.generatorCount, generators),
   (Problem18IMPAlgebraCandidateStep20261002.generatorBase, generatorBase),
   (Problem18IMPAlgebraProductCall20261002.rightReg, right),
   (Problem18IMPAlgebraProductCall20261002.outputReg, output),
   (Problem18IMPAlgebraProductCall20261002.scratchReg, scratch)]

def configureAlgebra (size generators generatorBase right output scratch : Expr) : Com :=
  seqAssignments (algebraBindings size generators generatorBase right output scratch)

/-- The scalar P33 ABI is installed by the existing generic assignment runner.
This is the exact execution bridge for both large covariant families; it is not
an assumed setup callback. -/
theorem configureAlgebra_run {B : Nat} (sigma : Env)
    (size generators generatorBase right output scratch : Expr)
    (v : Expr → Nat)
    (heval : ∀ p ∈ algebraBindings size generators generatorBase right output scratch,
      p.2.evalB B sigma = some (v p.2))
    (hfree : Mathproof.Problem18IMPAssignments20261002.Independent
      (algebraBindings size generators generatorBase right output scratch)) :
    Run B (configureAlgebra size generators generatorBase right output scratch)
      sigma
      (Mathproof.Problem18IMPAssignments20261002.applyValues
        (algebraBindings size generators generatorBase right output scratch) v sigma)
      (Mathproof.Problem18IMPAssignments20261002.cost
        (algebraBindings size generators generatorBase right output scratch)) := by
  exact Mathproof.Problem18IMPAssignments20261002.run_assignments
    _ v sigma heval hfree

def configureSecondAlgebra : Com :=
  configureAlgebra secondSize secondGenerators secondFamilySlot
    secondRightSlot secondOutputSlot secondScratchSlot

def configureFirstAlgebra : Com :=
  configureAlgebra firstSize firstGenerators firstFamilySlot
    firstRightSlot firstOutputSlot firstAlgebraScratchSlot

/-- Configure the already certified runtime matrix transpose on a runtime
`c × (a*b)` tensor buffer. -/
def configureTransposeFrom (source : Expr) : Com :=
  let n := .mul
    (.var Problem18P36LargeCovariantController20261003.dimA)
    (.var Problem18P36LargeCovariantController20261003.dimB)
  seqAssignments
    [(canonical.aBase, source),
     (canonical.outBase, transposedBase),
     (Problem18IMPMatrixTranspose20261001.rowCount,
       .var Problem18P36LargeCovariantController20261003.dimC),
     (Problem18IMPMatrixTranspose20261001.colCount, n),
     (Problem18IMPMatrixTranspose20261001.total,
       .mul (.var canonical.e)
         (.mul (.var Problem18P36LargeCovariantController20261003.dimC) n))]

/-- Raw-second uses `Aᵀ · A^q`, but its P33 ABI is generator-major
`(l,m,i,j)`, not the row-major `(i,l,j,m)` order of the full Gram product.
The existing direct runtime controller computes the same contraction directly
into contiguous `a × a` generator blocks. -/
def secondFamilyProgram : Com :=
  .seq installAdjointExponent <|
  .seq configureSecondBuffers <|
  .seq Problem18P36LargeCovariantController20261003.preparePowered <|
    Problem18P36LargeCovariantController20261003.program

/-- Raw-first and the singleton boundary Gram use `(A^q)ᵀ · A`: transpose the
powered source, then redirect the product controller's right factor to the raw
source.  This distinction is essential in unitary formats. -/
def firstGramProgram : Com :=
  .seq installAdjointExponent <|
  .seq configureFirstGramBuffers <|
  .seq Problem18P36LargeCovariantController20261003.preparePowered <|
  .seq (configureTransposeFrom poweredBase) <|
  .seq Problem18IMPMatrixTranspose20261001.routine <|
  .seq (.assign Problem18P36LargeCovariantController20261003.poweredBase
      sortedBase) <|
    Problem18P36LargeCovariantController20261003.productProgram
/-- Frozen concrete boundary interface, including modulus transport, sorted
singleton gather, correctly oriented Gram, native-layout copy, and decision. -/
noncomputable def boundaryLane : Com :=
  .seq Problem18P36BoundaryRoutedController20261003.boundaryController <|
    .write (.var Problem18P36BoundaryDecision20261002.resultReg)

/-- The P33 dense-generation core without its terminal write.  Both covariant
checks use this core so the routed controller produces exactly one output word. -/
noncomputable def algebraCore : Com :=
  Problem18IMPAlgebraDenseGeneration20261002.program

/-- Frozen concrete raw-second interface: the direct controller writes contiguous
generator blocks, then P33 tests their generated algebra. -/
noncomputable def secondCovariantLane : Com :=
  .seq secondFamilyProgram <|
  .seq configureSecondAlgebra algebraCore

/-- Install the canonical field one used by every raw-first trace dot product.
The whole `e`-word slot is rewritten, since the earlier P33 call may have used it. -/
def initializeOne : Com :=
  Mathproof.Problem18P36LargeNativeReset20261004.oneSlotReset (physicalSlot firstOneSlot)

/-- Frozen concrete raw-first interface: rebuild the correctly oriented Gram,
materialize all powers and traces, then run P33 on the resulting family. -/
noncomputable def firstCovariantLane : Com :=
  .seq firstGramProgram <|
  .seq configureFirstController <|
  .seq initializeOne <|
  .seq Problem18P36LargeFirstController20261003.fullProgram <|
  .seq configureFirstAlgebra algebraCore

/-- The literal large lane.  Each algebra result remains in P33's scalar result
register; only their conjunction is written.  Re-gathering the source before the
raw-first pass makes the second pass independent of P33's low workspace. -/
noncomputable def largeTail : Com :=
  .seq secondCovariantLane <|
  .seq (.assign savedSecond
      (.var Problem18IMPAlgebraGeneration20261002.result)) <|
  .seq Mathproof.Problem18P36LargeNativeReset20261004.gapClear <|
  .seq sortedTensorProgram <|
  .seq firstCovariantLane <|
  .seq (.assign finalResult
      (.mul (.var savedSecond)
        (.var Problem18IMPAlgebraGeneration20261002.result))) <|
    .write (.var finalResult)

/-- Branch 1 needs no payload.  The certified boundary controller performs its
own gather, while only the large branch needs the initial sorted tensor.  Moving
these phases under dispatch removes irrelevant work and proof obligations. -/
noncomputable def routedBranch : Com :=
  .ite (.eq (.var branchReg) (.lit 1)) (.write (.lit 1)) <|
  .ite (.eq (.var branchReg) (.lit 2))
    (.seq loadPayloadProgram (.seq configureBoundaryInput boundaryLane)) <|
  .ite (.eq (.var branchReg) (.lit 3))
    (.seq loadPayloadProgram (.seq sortedTensorProgram largeTail))
    (.write (.lit 0))

/-- Read the ten-word source route only on a non-sentinel dispatcher output.
Query tags are rejected before any payload allocation or arithmetic is entered. -/
noncomputable def guardedBody : Com :=
  .seq (Problem18P34Input20261002Header.reads routedHeaderNames) <|
  .ite (.eq (.var "tag") (.lit 0)) routedBranch (.write (.lit 0))

/-- Frozen controller over the certified dispatcher range.  The parser's sole
malformed output `[0]` is rejected before any header read. -/
noncomputable def program : Com :=
  .seq (.read lengthReg) <|
  .ite (.lt (.var lengthReg) (.lit 10))
    (.write (.lit 0)) guardedBody

/-- Exact numerical record emitted by the audited source dispatcher. -/
def routedSourceWords {K : Type} [Field K] [Fintype K]
    (F : FieldPresentation K) (cutoff : Nat) (u : Bool) (q : Nat)
    {a b c : Nat} (A : RectTensor a b c K) : List Nat :=
  [0,u.toNat,q,F.p,F.e,a,b,c] ++
    Mathproof.Problem18IMPSourceDispatch20261001.routeWords cutoff 0 a b c ++
    (List.finRange F.e).map (fun i => (F.modulus i).val) ++
    tensorCoordinates F A

/-- Its length is the fixed routed header, modulus, and coefficient payload. -/
theorem routedSourceWords_length {K : Type} [Field K] [Fintype K]
    (F : FieldPresentation K) (cutoff : Nat) (u : Bool) (q : Nat)
    {a b c : Nat} (A : RectTensor a b c K) :
    (routedSourceWords F cutoff u q A).length = 10 + F.e + a*b*c*F.e := by
  simp [routedSourceWords,
    Mathproof.Problem18IMPSourceDispatch20261001.routeWords_source,
    Problem18TensorGatherRefinement20261002.tensorCoordinates_length]
  omega
/-! ## Exact genuine-source wrapper execution -/

/-- Initial state after the controller consumes the external length word. -/
def afterLength (ext : String → Nat) (words : List Nat) : Env :=
  { (initEnv ext (words.length :: words)).setVar lengthReg words.length with
    inp := words }

/-- State after the literal routed header has been consumed. -/
def afterRoutedHeader (ext : String → Nat) (words : List Nat) : Env :=
  Problem18RootRetainedValidatorIMP20261001.readEnv routedHeaderNames words
    (afterLength ext words)
/-- Reading a genuine routed header installs its exact branch data and leaves
precisely the modulus and tensor coefficient payload. -/
theorem routedSourceHeader_fields {K : Type} [Field K] [Fintype K]
    (F : FieldPresentation K) (cutoff : Nat) (u : Bool) (q : Nat)
    {a b c : Nat} (A : RectTensor a b c K) (ext : String → Nat) :
    let words := routedSourceWords F cutoff u q A
    let sigma := afterRoutedHeader ext words
    sigma.vars "tag" = 0 ∧ sigma.vars "u" = u.toNat ∧
    sigma.vars "q" = q ∧ sigma.vars canonical.p = F.p ∧
    sigma.vars canonical.e = F.e ∧ sigma.vars "a" = a ∧
    sigma.vars "b" = b ∧ sigma.vars "c" = c ∧
    sigma.vars orderReg = Problem18IMPSourceDispatch20261001.orderCode
      (sortOrder a b c) ∧
    sigma.vars branchReg = Problem18EncodedSourceCheck20261001.branch
      cutoff a b c ∧
    sigma.inp = (List.finRange F.e).map (fun i => (F.modulus i).val) ++
      tensorCoordinates F A ∧
    (∀ arr, sigma.arrs arr = List.replicate (ext arr) 0) ∧ sigma.out = [] := by
  simp (config := {decide := true}) [routedSourceWords,afterRoutedHeader,afterLength,
    Problem18RootRetainedValidatorIMP20261001.readEnv,routedHeaderNames,
    Problem18IMPSourceDispatch20261001.routeWords_source,initEnv,
    branchReg,orderReg,lengthReg,canonical]

/-- Intermediate state after installing the modulus destination. -/
def sourceModPrepared (ext : String → Nat) (words : List Nat) : Env :=
  (afterRoutedHeader ext words).setVar canonical.modBase 0

/-- Intermediate state after reading the presentation modulus. -/
def sourceModLoaded {K : Type} [Field K] [Fintype K]
    (F : FieldPresentation K) (ext : String → Nat) (words rest : List Nat) : Env :=
  Problem18IMPFieldIO20261001.readState Problem18P34Input20261002Payload.modIO
    (sourceModPrepared ext words)
    ((List.finRange F.e).map (fun i => (F.modulus i).val)) rest F.e

/-- State immediately before the routed tensor read loop. -/
def sourcePayloadPrepared {K : Type} [Field K] [Fintype K]
    (F : FieldPresentation K) (ext : String → Nat) (words rest : List Nat)
    (a b c : Nat) : Env :=
  ((sourceModLoaded F ext words rest).setVar
    Problem18IMPTensorGather20261002.base 0).setVar
    Problem18IMPTensorGather20261002.total (a*b*c*F.e)
/-- Exact final state of the routed payload loader. -/
def sourcePayloadLoaded {K : Type} [Field K] [Fintype K]
    (F : FieldPresentation K) (ext : String → Nat) (words : List Nat)
    {a b c : Nat} (A : RectTensor a b c K) : Env :=
  Problem18IMPFieldIO20261001.readState
    Problem18IMPRoutedPayloadLoader20261002.loadNames
    (sourcePayloadPrepared F ext words (tensorCoordinates F A) a b c)
    (tensorCoordinates F A) [] (a*b*c*F.e)

/-- Every factor and partial product of a positive tensor cell count is bounded
by the full count. -/
theorem cell_factor_bounds {a b c e : Nat} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (he : 0 < e) :
    a ≤ a*b*c*e ∧ b ≤ a*b*c*e ∧ c ≤ a*b*c*e ∧ e ≤ a*b*c*e ∧
      a*b ≤ a*b*c*e ∧ a*b*c ≤ a*b*c*e := by
  have h1 : a ≤ a*b := Nat.le_mul_of_pos_right a hb
  have h2 : b ≤ a*b := Nat.le_mul_of_pos_left b ha
  have h3 : a*b ≤ a*b*c := Nat.le_mul_of_pos_right (a*b) hc
  have h4 : c ≤ a*b*c := Nat.le_mul_of_pos_left c (Nat.mul_pos ha hb)
  have h5 : a*b*c ≤ a*b*c*e := Nat.le_mul_of_pos_right (a*b*c) he
  have h6 : e ≤ a*b*c*e := Nat.le_mul_of_pos_left e (Nat.mul_pos (Nat.mul_pos ha hb) hc)
  omega

/-- The literal modulus-and-tensor loader runs from a genuine routed header.
The output gives the exact loaded coefficient buffer needed by the gather. -/
theorem sourcePayloadProgram_run {K : Type} [Field K] [Fintype K]
    (F : FieldPresentation K) (cutoff : Nat) (u : Bool) (q : Nat)
    {a b c W : Nat} (A : RectTensor a b c K) (ext : String → Nat)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hW : a*b*c*F.e < W) (hp : F.p < W)
    (hmodFit : F.e ≤ ext canonical.mem)
    (hmodWord : ext canonical.mem < W)
    (hsourceFit : a*b*c*F.e ≤
      ext Problem18IMPTensorGather20261002.memory)
    (hsourceWord : ext Problem18IMPTensorGather20261002.memory < W) :
    let words := routedSourceWords F cutoff u q A
    let tau := sourcePayloadLoaded F ext words A
    Run W loadPayloadProgram (afterRoutedHeader ext words) tau
      (100*(F.e+a*b*c*F.e+1)) ∧
    (∀ x < a*b*c*F.e,
      (tau.arrs Problem18IMPTensorGather20261002.memory).getD x 0 =
        (tensorCoordinates F A).getD x 0) ∧
    tau.inp = [] ∧ tau.out = [] := by
  intro words tau
  let sigma := afterRoutedHeader ext words
  let modList := (List.finRange F.e).map (fun i => (F.modulus i).val)
  let coords := tensorCoordinates F A
  obtain ⟨_htag,_hu,_hq,_hpf,hef,haf,hbf,hcf,_hord,_hbr,hin,harr,hout⟩ :=
    routedSourceHeader_fields F cutoff u q A ext
  have hdims := cell_factor_bounds ha hb hc F.degree_pos
  have hmodLen : modList.length = F.e := by simp [modList]
  let sigma1 := sourceModPrepared ext words
  have h1inp : sigma1.inp = modList ++ coords := by
    simpa [sigma1,sourceModPrepared,Env.setVar] using hin
  have h1e : sigma1.vars canonical.e = F.e := by
    simpa [sigma1,sourceModPrepared,Env.setVar,canonical] using hef
  have h1base : sigma1.vars canonical.modBase = 0 := by
    simp [sigma1,sourceModPrepared,Env.setVar]
  have h1arr : ∀ arr, sigma1.arrs arr = List.replicate (ext arr) 0 := by
    intro arr
    simpa [sigma1,sourceModPrepared,Env.setVar] using harr arr
  have hmodAssign : Run W (.assign canonical.modBase (.lit 0)) sigma sigma1 2 := by
    simpa [sigma1,sourceModPrepared,sigma] using
      (Run.assign (x:=canonical.modBase) (σ:=sigma) (evalB_lit (by omega : 0<W)))
  have hmodNames : Problem18P34Input20261002Payload.modIO.Valid := by
    unfold Problem18P34Input20261002Payload.modIO
      Problem18IMPFieldIO20261001.Names.Valid
    decide
  have hmodRead := Problem18IMPFieldIO20261001.readBlock_run
    Problem18P34Input20261002Payload.modIO hmodNames (B:=W) sigma1 modList coords
    h1inp (by rw [hmodLen]; omega)
    (by simpa [Problem18P34Input20261002Payload.modIO,hmodLen] using h1e)
    (by simp [Problem18P34Input20261002Payload.modIO,h1base,h1arr,hmodLen]; omega)
    (by simp [Problem18P34Input20261002Payload.modIO,h1arr]; omega)
    (by
      intro v hv
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
      exact (F.modulus i).isLt.trans hp)
  rw [hmodLen] at hmodRead
  let sigma2 := sourceModLoaded F ext words coords
  have hsig2 : Problem18IMPFieldIO20261001.readState
      Problem18P34Input20261002Payload.modIO sigma1 modList coords F.e = sigma2 := rfl
  rw [hsig2] at hmodRead
  have h2var (x : String)
      (hi : x ≠ Problem18P34Input20261002Payload.modIO.index)
      (hv : x ≠ Problem18P34Input20261002Payload.modIO.value) :
      sigma2.vars x = sigma1.vars x :=
    Problem18IMPFieldIO20261001.readState_vars _ _ _ _ _ x hi hv
  have h2a : sigma2.vars "a" = a := by
    rw [h2var "a" (by decide) (by decide)]
    simpa [sigma1,sourceModPrepared,Env.setVar,canonical] using haf
  have h2b : sigma2.vars "b" = b := by
    rw [h2var "b" (by decide) (by decide)]
    simpa [sigma1,sourceModPrepared,Env.setVar,canonical] using hbf
  have h2c : sigma2.vars "c" = c := by
    rw [h2var "c" (by decide) (by decide)]
    simpa [sigma1,sourceModPrepared,Env.setVar,canonical] using hcf
  have h2e : sigma2.vars canonical.e = F.e := by
    rw [h2var canonical.e (by decide) (by decide)]
    exact h1e
  have h2inp : sigma2.inp = coords := by
    simp [sigma2,sourceModLoaded,Problem18IMPFieldIO20261001.readState,
      List.drop_eq_nil_of_le (le_of_eq hmodLen)]
  have h2mem : sigma2.arrs Problem18IMPTensorGather20261002.memory =
      List.replicate (ext Problem18IMPTensorGather20261002.memory) 0 := by
    have hne : Problem18IMPTensorGather20261002.memory ≠
        Problem18P34Input20261002Payload.modIO.array := by decide
    simp [sigma2,sourceModLoaded,Problem18IMPFieldIO20261001.readState,
      Problem18IMPFieldAddition20261001.pointState,
      Problem18IMPFieldIO20261001.Names.point,Env.setVar,hne]
    exact h1arr _
  have h2out : sigma2.out = [] := by
    simpa [sigma2,sourceModLoaded,Problem18IMPFieldIO20261001.readState,
      Problem18IMPFieldAddition20261001.pointState,Env.setVar,sigma1,
      sourceModPrepared] using hout
  let sigma3 := sigma2.setVar Problem18IMPTensorGather20261002.base 0
  have hbase : Run W (.assign Problem18IMPTensorGather20261002.base (.lit 0))
      sigma2 sigma3 2 := Run.assign (evalB_lit (by omega : 0<W))
  have h3 (x : String) (hx : x ≠ Problem18IMPTensorGather20261002.base) :
      sigma3.vars x = sigma2.vars x := by simp [sigma3,Env.setVar,hx]
  have ea : (Expr.var "a").evalB W sigma3 = some a := by
    have h := evalB_var (B:=W) (σ:=sigma3) (x:="a")
      (by rw [h3 "a" (by decide), h2a]; omega)
    rwa [h3 "a" (by decide), h2a] at h
  have eb : (Expr.var "b").evalB W sigma3 = some b := by
    have h := evalB_var (B:=W) (σ:=sigma3) (x:="b")
      (by rw [h3 "b" (by decide), h2b]; omega)
    rwa [h3 "b" (by decide), h2b] at h
  have ec : (Expr.var "c").evalB W sigma3 = some c := by
    have h := evalB_var (B:=W) (σ:=sigma3) (x:="c")
      (by rw [h3 "c" (by decide), h2c]; omega)
    rwa [h3 "c" (by decide), h2c] at h
  have ee : (Expr.var canonical.e).evalB W sigma3 = some F.e := by
    have h := evalB_var (B:=W) (σ:=sigma3) (x:=canonical.e)
      (by rw [h3 canonical.e (by decide), h2e]; omega)
    rwa [h3 canonical.e (by decide), h2e] at h
  have htotalEval : tensorCells.evalB W sigma3 = some (a*b*c*F.e) := by
    unfold tensorCells tensorSlots
    exact evalB_bin (op:=.mul)
      (evalB_bin (op:=.mul) (evalB_bin (op:=.mul) ea eb (by show a*b < W; omega))
        ec (by show a*b*c < W; omega)) ee hW
  let sigma4 := sigma3.setVar Problem18IMPTensorGather20261002.total (a*b*c*F.e)
  have htotal : Run W (.assign Problem18IMPTensorGather20261002.total tensorCells)
      sigma3 sigma4 (1+tensorCells.size) := Run.assign htotalEval
  have hsig4 : sigma4 = sourcePayloadPrepared F ext words coords a b c := rfl
  have hpayload := Problem18IMPRoutedPayloadLoader20261002.payload_load_run
    F (B:=W) (sourceBase:=0) sigma4 A []
    (by simpa [sigma4,sigma3,Env.setVar] using h2inp)
    (by simp [sigma4,sigma3,Env.setVar,Problem18IMPTensorGather20261002.base,
      Problem18IMPTensorGather20261002.total])
    (by simp [sigma4,sigma3,Env.setVar])
    hW
    (by simp [sigma4,sigma3,Env.setVar,h2mem]; exact hsourceFit)
    (by simp [sigma4,sigma3,Env.setVar,h2mem]; exact hsourceWord)
    (by
      intro v hv
      simp only [tensorCoordinates,List.mem_flatMap,List.mem_map,
        List.mem_finRange,true_and] at hv
      obtain ⟨k,i,j,t,rfl⟩ := hv
      exact (F.coordinate _ t).isLt.trans hp)
  have htau : Problem18IMPFieldIO20261001.readState
      Problem18IMPRoutedPayloadLoader20261002.loadNames sigma4 coords [] (a*b*c*F.e) =
      tau := by rw [hsig4]; rfl
  obtain ⟨hrun,hvals,hinp,_,houtP⟩ := hpayload
  rw [htau] at hrun hvals hinp houtP
  have hchain := hmodAssign.seq (hmodRead.seq (hbase.seq (htotal.seq hrun)))
  refine ⟨hchain.mono ?_,?_,hinp,?_⟩
  · simp [loadPayloadProgram,Expr.size,tensorCells,tensorSlots]
    omega
  · intro x hx
    simpa using hvals x hx
  · rw [houtP]
    simp [sigma4,sigma3,Env.setVar,h2out]
/-- The outer length guard enters `guardedBody` on every genuine routed source.
This generic sequencing lemma is used only with an actual concrete body run. -/
theorem program_run_of_guardedBody {W : Nat} {ext : String → Nat}
    {words : List Nat} {tau : Env} {bodyCost : Nat}
    (hword : words.length < W) (hten : 10 < W) (hlong : 10 ≤ words.length)
    (hbody : Run W guardedBody (afterLength ext words) tau bodyCost) :
    Run W program (initEnv ext (words.length :: words)) tau (bodyCost+10) := by
  let sigma := initEnv ext (words.length :: words)
  have hread : Run W (.read lengthReg) sigma (afterLength ext words) 1 := by
    exact Run.read rfl
  have htest : (Cond.lt (.var lengthReg) (.lit 10)).evalB W
      (afterLength ext words) = some false := by
    have he := evalB_condLt
      (evalB_var (σ:=afterLength ext words) (x:=lengthReg)
        (by simpa [afterLength,Env.setVar] using hword)) (evalB_lit hten)
    simpa [afterLength,show ¬words.length<10 by omega] using he
  have hguard := Run.ite_false (c:=.write (.lit 0)) htest hbody
  exact (hread.seq hguard).mono (by simp [program,Cond.size,Expr.size]; omega)

/-- Once the ten header words are read and `tag=0` is established, the guarded
body executes the supplied literal payload/gather/branch suffix. -/
theorem guardedBody_run_of_sourceTail {W : Nat} {ext : String → Nat}
    {words : List Nat} {tau : Env} {tailCost : Nat}
    (hlen : routedHeaderNames.length ≤ words.length)
    (htag : (afterRoutedHeader ext words).vars "tag" = 0)
    (hzero : 0 < W)
    (htail : Run W routedBranch (afterRoutedHeader ext words) tau tailCost) :
    Run W guardedBody (afterLength ext words) tau (tailCost+20) := by
  have hheader := Problem18P34Input20261002Header.reads_run
    routedHeaderNames words (afterLength ext words) W hlen rfl
  have htest : (Cond.eq (.var "tag") (.lit 0)).evalB W
      (afterRoutedHeader ext words) = some true := by
    have he := evalB_condEq
      (evalB_var (σ:=afterRoutedHeader ext words) (x:="tag") (by rw [htag]; exact hzero))
      (evalB_lit hzero)
    simpa [htag] using he
  have hbranch := Run.ite_true (d:=.write (.lit 0)) htest htail
  exact (hheader.seq hbranch).mono
    (by simp [guardedBody,routedHeaderNames,Cond.size,Expr.size]; omega)

/-- Branch code 3 executes the fixed large tail when the routed header has
already installed that branch value. -/
theorem routedBranch_large_run {W : Nat} {sigma tau : Env} {tailCost : Nat}
    (hbranch : sigma.vars branchReg = 3) (hthree : 3 < W)
    (hone : 1 < W) (htwo : 2 < W)
    (htail : Run W (.seq loadPayloadProgram (.seq sortedTensorProgram largeTail))
      sigma tau tailCost) :
    Run W routedBranch sigma tau (tailCost+30) := by
  have e1 := evalB_condEq (evalB_var (σ:=sigma) (x:=branchReg) (by rw [hbranch]; exact hthree)) (evalB_lit hone)
  have e2 := evalB_condEq (evalB_var (σ:=sigma) (x:=branchReg) (by rw [hbranch]; exact hthree)) (evalB_lit htwo)
  have e3 := evalB_condEq (evalB_var (σ:=sigma) (x:=branchReg) (by rw [hbranch]; exact hthree)) (evalB_lit hthree)
  have r3 := Run.ite_true (d:=.write (.lit 0))
    (by rw [e3, hbranch]; rfl) htail
  have r2 := Run.ite_false (c:=.seq loadPayloadProgram (.seq configureBoundaryInput boundaryLane))
    (by rw [e2, hbranch]; rfl) r3
  have r1 := Run.ite_false (c:=.write (.lit 1))
    (by rw [e1, hbranch]; rfl) r2
  exact r1.mono (by simp [routedBranch,Cond.size,Expr.size]; omega)

/-- Branch code 2 executes the complete certified boundary lane. -/
theorem routedBranch_boundary_run {W : Nat} {sigma tau : Env} {tailCost : Nat}
    (hbranch : sigma.vars branchReg = 2) (htwo : 2 < W)
    (hone : 1 < W)
    (htail : Run W (.seq loadPayloadProgram (.seq configureBoundaryInput boundaryLane)) sigma tau tailCost) :
    Run W routedBranch sigma tau (tailCost+20) := by
  have e1 := evalB_condEq (evalB_var (σ:=sigma) (x:=branchReg) (by rw [hbranch]; exact htwo)) (evalB_lit hone)
  have e2 := evalB_condEq (evalB_var (σ:=sigma) (x:=branchReg) (by rw [hbranch]; exact htwo)) (evalB_lit htwo)
  have r2 := Run.ite_true
    (d:=.ite (.eq (.var branchReg) (.lit 3))
      (.seq loadPayloadProgram (.seq sortedTensorProgram largeTail))
      (.write (.lit 0)))
    (by rw [e2, hbranch]; rfl) htail
  have r1 := Run.ite_false (c:=.write (.lit 1))
    (by rw [e1, hbranch]; rfl) r2
  exact r1.mono (by simp [routedBranch,Cond.size,Expr.size]; omega)

/-- Branch code 1 writes the bounded-median acceptance bit immediately. -/
theorem routedBranch_small_run {W : Nat} {sigma : Env}
    (hbranch : sigma.vars branchReg = 1) (hone : 1 < W) :
    ∃ tau, Run W routedBranch sigma tau 20 ∧
      tau.out = sigma.out ++ [1] ∧ tau.inp = sigma.inp := by
  have e1 := evalB_condEq (evalB_var (σ:=sigma) (x:=branchReg) (by rw [hbranch]; exact hone)) (evalB_lit hone)
  let tau : Env := {sigma with out:=sigma.out++[1]}
  have hw : Run W (.write (.lit 1)) sigma tau 2 := Run.write (evalB_lit hone)
  have hr := Run.ite_true
    (d:=.ite (.eq (.var branchReg) (.lit 2))
      (.seq loadPayloadProgram (.seq configureBoundaryInput boundaryLane))
      (.ite (.eq (.var branchReg) (.lit 3))
        (.seq loadPayloadProgram (.seq sortedTensorProgram largeTail))
        (.write (.lit 0))))
    (by rw [e1, hbranch]; rfl) hw
  exact ⟨tau,hr.mono (by simp [routedBranch,Cond.size,Expr.size] <;> omega),rfl,rfl⟩
/-- Compiler layout generated from the literal syntax.  It deliberately retains
all duplicated scalar/array names introduced by the composed controllers. -/
noncomputable def layout : Lax13Proofs.Compile.Layout :=
  Mathproof.Problem18P34Machine20261002Layout.layout program

/-- The complete guarded controller is accepted by the existing IMP compiler. -/
theorem program_ok : Lax13Proofs.Compile.Com.Ok layout program :=
  Mathproof.Problem18P34Machine20261002Layout.layout_ok _

/-- Deliberately oversized global source bounds.  Degree ten dominates every
address polynomial in the two covariant layouts; degree twenty dominates their
sequential operation counts. -/
noncomputable def sourceWordPolynomial : Polynomial Nat :=
  1000000000 * (Polynomial.X + 1) ^ 10

@[simp] theorem sourceWordPolynomial_eval (n : Nat) :
    sourceWordPolynomial.eval n = 1000000000 * (n+1)^10 := by
  norm_num [sourceWordPolynomial]

/-- Common oversized capacity used for banks whose certified interfaces impose
only lower bounds. -/
def uniformCapacity (wordPolynomial : Polynomial Nat) (words : List Nat) : Nat :=
  2 ^ (wordPolynomial.eval (Lax51.BinaryWordEncoding.bitSize words) +
    Lax51.BinaryWordEncoding.bitSize words)

/-- Slot count of the canonical native bank outside the boundary route.  The
P33 slot interface needs the exact length `e + 1 + Sn * e`; this choice keeps it
below the common capacity while leaving exponentially many slots. -/
def nativeSlotCount (wordPolynomial : Polynomial Nat) (words : List Nat) : Nat :=
  uniformCapacity wordPolynomial words / (words.getD 4 0 + 1)

/-- Canonical named allocation determined solely by serialized words.  The
boundary controller requires the native bank to have one exact length; all
other banks use the common oversized capacity. -/
def canonicalExtent (wordPolynomial : Polynomial Nat) (words : List Nat) :
    String → Nat :=
  let e := words.getD 4 0
  let a := words.getD 5 0
  let b := words.getD 6 0
  let c := words.getD 7 0
  let branch := words.getD 9 0
  fun name =>
    if name = canonical.mem then
      if branch = 2 then
        e + 1 +
          Problem18IMPBoundaryCyclicLayout20261002.slots
            (Problem18P36BoundaryRoutedController20261003.boundaryWidth a b c) * e
      else e + 1 + nativeSlotCount wordPolynomial words * e
    else uniformCapacity wordPolynomial words

/-- On a boundary source record, the canonical native bank has exactly the
length required by `BoundaryInput.native_length`. -/
theorem canonicalExtent_boundary_mem {K : Type} [Field K] [Fintype K]
    (F : FieldPresentation K) (cutoff : Nat) (u : Bool) (q : Nat)
    {a b c : Nat} (A : RectTensor a b c K) (wordPolynomial : Polynomial Nat)
    (hbranch : Problem18EncodedSourceCheck20261001.branch cutoff a b c = 2) :
    canonicalExtent wordPolynomial (routedSourceWords F cutoff u q A)
      canonical.mem =
      F.e + 1 + Problem18IMPBoundaryCyclicLayout20261002.slots
        (Problem18P36BoundaryRoutedController20261003.boundaryWidth a b c) * F.e := by
  simp [canonicalExtent,routedSourceWords,
    Problem18IMPSourceDispatch20261001.routeWords_source,hbranch]

/-- Every non-native bank uses the common large deterministic capacity. -/
theorem canonicalExtent_other {wordPolynomial : Polynomial Nat}
    {words : List Nat} {name : String} (hne : name ≠ canonical.mem) :
    canonicalExtent wordPolynomial words name =
      uniformCapacity wordPolynomial words := by
  simp [canonicalExtent,hne]

/-- Outside branch 2 the native bank has the exact P33 slot-interface length. -/
theorem canonicalExtent_nonboundary_mem {wordPolynomial : Polynomial Nat}
    {words : List Nat} (hbranch : words.getD 9 0 ≠ 2) :
    canonicalExtent wordPolynomial words canonical.mem =
      words.getD 4 0 + 1 + nativeSlotCount wordPolynomial words * words.getD 4 0 := by
  unfold canonicalExtent
  rw [if_pos rfl, if_neg hbranch]

/-- A one-bit execution with the canonical input-dependent allocator.  This is
stronger than `OneBitRun`: it retains the initial environment needed to compare
runs arising from two field presentations of the same numerical record. -/
def CanonicalOneBitRun (c : Com) (wordPolynomial timePolynomial : Polynomial Nat)
    (words : List Nat) (result : Bool) : Prop :=
  ∃ (tau : Env) (cost : Nat),
    cost ≤ timePolynomial.eval (Lax51.BinaryWordEncoding.bitSize words) ∧
    Run (2 ^ (wordPolynomial.eval (Lax51.BinaryWordEncoding.bitSize words) +
      Lax51.BinaryWordEncoding.bitSize words + 1)) c
      (initEnv (canonicalExtent wordPolynomial words) (words.length :: words))
      tau cost ∧
    tau.out = Mathproof.Problem18RAMAnswerCodec20261001.answerWords (some result)

/-- Forgetting the canonical-allocation strengthening gives the compiler's
ordinary bounded one-bit execution certificate. -/
theorem CanonicalOneBitRun.oneBitRun {c : Com}
    {wordPolynomial timePolynomial : Polynomial Nat} {words : List Nat}
    {result : Bool}
    (h : CanonicalOneBitRun c wordPolynomial timePolynomial words result) :
    Mathproof.Problem18P36ControllerExtraction20261004.OneBitRun
      c wordPolynomial timePolynomial words result := by
  obtain ⟨tau,cost,hcost,hr,hout⟩ := h
  exact ⟨canonicalExtent wordPolynomial words,tau,cost,hcost,hr,hout⟩

/-- Determinism of IMP execution makes the output bit independent of which
semantic field presentation was used to prove the canonical run. -/
theorem canonicalOneBitRun_result_unique {c : Com}
    {wordPolynomial timePolynomial : Polynomial Nat} {words : List Nat}
    {left right : Bool}
    (hl : CanonicalOneBitRun c wordPolynomial timePolynomial words left)
    (hr : CanonicalOneBitRun c wordPolynomial timePolynomial words right) :
    left = right := by
  obtain ⟨tauL,costL,_hcostL,hrunL,houtL⟩ := hl
  obtain ⟨tauR,costR,_hcostR,hrunR,houtR⟩ := hr
  obtain ⟨_kL,_hkL,hbigL⟩ := hrunL.bigStep
  obtain ⟨_kR,_hkR,hbigR⟩ := hrunR.bigStep
  have henv : tauL = tauR := (BigStep.unique hbigL hbigR).1
  have hout : Mathproof.Problem18RAMAnswerCodec20261001.answerWords (some left) =
      Mathproof.Problem18RAMAnswerCodec20261001.answerWords (some right) := by
    rw [←houtL,←houtR,henv]
  revert hout
  cases left <;> cases right <;> simp [Mathproof.Problem18RAMAnswerCodec20261001.answerWords]

/-- Complete canonical execution of the small-median source branch.  This branch
never allocates, reads, or gathers the tensor payload. -/
theorem canonical_small_source_run {K : Type} [Field K] [Fintype K]
    [BEq K] [LawfulBEq K] [DecidableEq K]
    (F : FieldPresentation K) (cutoff : Nat) (u : Bool) (q : Nat)
    {a b c : Nat} (A : RectTensor a b c K)
    (wordPolynomial timePolynomial : Polynomial Nat)
    (hsmall : Problem18EncodedSourceCheck20261001.branch cutoff a b c = 1)
    (hwidth : let words := routedSourceWords F cutoff u q A
      let W := 2 ^ (wordPolynomial.eval
        (Lax51.BinaryWordEncoding.bitSize words) +
          Lax51.BinaryWordEncoding.bitSize words + 1)
      words.length < W ∧ 10 < W)
    (htime : 50 ≤ timePolynomial.eval
      (Lax51.BinaryWordEncoding.bitSize
        (routedSourceWords F cutoff u q A))) :
    CanonicalOneBitRun program wordPolynomial timePolynomial
      (routedSourceWords F cutoff u q A) true := by
  let words := routedSourceWords F cutoff u q A
  let W := 2 ^ (wordPolynomial.eval
    (Lax51.BinaryWordEncoding.bitSize words) +
      Lax51.BinaryWordEncoding.bitSize words + 1)
  let ext := canonicalExtent wordPolynomial words
  have h10 : 10 < W := hwidth.2
  have hlenW : words.length < W := hwidth.1
  have hf := routedSourceHeader_fields F cutoff u q A ext
  have hbranch : (afterRoutedHeader ext words).vars branchReg = 1 := by
    simpa [words] using hf.2.2.2.2.2.2.2.2.2.1.trans hsmall
  obtain ⟨tau,hroute,hout,hin⟩ :=
    routedBranch_small_run hbranch (by omega : 1<W)
  have hguard : Run W guardedBody (afterLength ext words) tau 40 := by
    apply guardedBody_run_of_sourceTail
    · simp [routedHeaderNames,words,routedSourceWords,
        Problem18IMPSourceDispatch20261001.routeWords_source]
    · simpa [words] using hf.1
    · omega
    · exact hroute.mono (by omega)
  have hfull : Run W program (initEnv ext (words.length::words)) tau 50 := by
    apply program_run_of_guardedBody hwidth.1 hwidth.2
    · rw [routedSourceWords_length]
      omega
    · exact hguard
  refine ⟨tau,50,htime,?_,?_⟩
  · simpa [W,ext,words] using hfull
  · have hsigmaOut : (afterRoutedHeader ext words).out = [] := by
      simpa [words] using hf.2.2.2.2.2.2.2.2.2.2.2.2
    simpa [Mathproof.Problem18RAMAnswerCodec20261001.answerWords,hsigmaOut]
      using hout

/-- The small branch's execution bit is exactly the typed source predicate. -/
theorem canonical_small_source_correct {K : Type} [Field K] [Fintype K]
    [BEq K] [LawfulBEq K] [DecidableEq K]
    (F : FieldPresentation K) (cutoff : Nat) (u : Bool) (q : Nat)
    {a b c : Nat} (A : RectTensor a b c K)
    (hsmall : Problem18EncodedSourceCheck20261001.branch cutoff a b c = 1) :
    true = Mathproof.Problem18TypedSourceCheck20261001.sourceCheck cutoff u q A := by
  symm
  apply Mathproof.Problem18TypedSourceCheck20261001.sourceCheck_small
  exact (Problem18EncodedSourceCheck20261001.branch_small cutoff a b c).mp hsmall
/-- The Boolean emitted by the fixed boundary lane is exactly `firstCheck` on
the stable sorted singleton tensor. -/
theorem boundary_guarded_eq_firstCheck {K : Type} [Field K] [Fintype K]
    [BEq K] [LawfulBEq K] [DecidableEq K]
    (u : Bool) (q : Nat) {a b c : Nat} (A : RectTensor a b c K)
    (hfirst : (shape (sortOrder a b c) a b c).1 = 1) :
    Problem18CyclicBoundaryRecognizer20261002.guardedRegularCheck
      (Problem18IMPBoundaryDispatchAdapter20261002.boundaryGram u q
        (hfirst ▸ tensorEquiv (sortOrder a b c) A)) =
      Problem18BoundaryRawChecks20261001.firstCheck u q
        (hfirst ▸ tensorEquiv (sortOrder a b c) A) := by
  rw [Problem18CyclicBoundaryRecognizer20261002.guardedRegularCheck_eq]
  unfold Problem18BoundaryRawChecks20261001.firstCheck
    Problem18BoundaryRawChecks20261001.orientedCheck
    Problem18BoundaryRawChecks20261001.rawCheck
    Problem18IMPBoundaryDispatchAdapter20261002.boundaryGram
  have hs := (Problem18TensorSorting20261001.sorted_shape a b c).2
  simp only [if_pos hs]
/-- Route code 2 unfolds the typed source predicate to the boundary check on
the stable sorted tensor. -/
theorem sourceCheck_of_boundary_branch {K : Type} [Field K] [Fintype K]
    [BEq K] [LawfulBEq K] [DecidableEq K]
    (cutoff : Nat) (u : Bool) (q : Nat) {a b c : Nat}
    (A : RectTensor a b c K)
    (hbranch : Problem18EncodedSourceCheck20261001.branch cutoff a b c = 2) :
    ∃ hfirst : (shape (sortOrder a b c) a b c).1 = 1,
      Mathproof.Problem18TypedSourceCheck20261001.sourceCheck cutoff u q A =
        Problem18BoundaryRawChecks20261001.firstCheck u q
          (hfirst ▸ tensorEquiv (sortOrder a b c) A) := by
  have hmiddle : ¬(shape (sortOrder a b c) a b c).2.1 < cutoff := by
    intro hm
    simp [Problem18EncodedSourceCheck20261001.branch,hm] at hbranch
  have hfirst : (shape (sortOrder a b c) a b c).1 = 1 := by
    by_contra hf
    simp [Problem18EncodedSourceCheck20261001.branch,hmiddle,hf] at hbranch
  refine ⟨hfirst,?_⟩
  simp [Mathproof.Problem18TypedSourceCheck20261001.sourceCheck,
    Mathproof.Problem18TypedSourceCheck20261001.sortedCheck,hmiddle,hfirst]

/-- Route code 3 unfolds the typed source predicate to the large raw covariant
check on the stable sorted tensor. -/
theorem sourceCheck_of_large_branch {K : Type} [Field K] [Fintype K]
    [BEq K] [LawfulBEq K] [DecidableEq K]
    (cutoff : Nat) (u : Bool) (q : Nat) {a b c : Nat}
    (A : RectTensor a b c K)
    (hbranch : Problem18EncodedSourceCheck20261001.branch cutoff a b c = 3) :
    Mathproof.Problem18TypedSourceCheck20261001.sourceCheck cutoff u q A =
      Problem18LargeRootPredicate20261001.rawCheck u q
        (tensorEquiv (sortOrder a b c) A) := by
  have hmiddle : ¬(shape (sortOrder a b c) a b c).2.1 < cutoff := by
    intro hm
    simp [Problem18EncodedSourceCheck20261001.branch,hm] at hbranch
  have hfirst : (shape (sortOrder a b c) a b c).1 ≠ 1 := by
    intro hf
    simp [Problem18EncodedSourceCheck20261001.branch,hmiddle,hf] at hbranch
  simp [Mathproof.Problem18TypedSourceCheck20261001.sourceCheck,
    Mathproof.Problem18TypedSourceCheck20261001.sortedCheck,hmiddle,hfirst]
/-- The two certified P33 result bits multiply to the exact large typed result.
This is the semantic endpoint of `largeTail` after its final scalar multiply. -/
theorem coordinate_rank_product_eq_rawCheck {K : Type} [Field K] [Fintype K]
    [DecidableEq K] (F : FieldPresentation K) (u : Bool) (q : Nat)
    {a b c : Nat} (A : RectTensor a b c K) :
    (if Mathproof.Problem18CoordinateAlgebra20261002.rankCheck F.p
        (Mathproof.Problem18CoordinateArithmetic20261002.modulusVector F)
        (fun t : Fin (b*b) =>
          Mathproof.Problem18CoordinateCovariants20261002.second F.p
            (Mathproof.Problem18CoordinateArithmetic20261002.modulusVector F)
            u q
            (Mathproof.Problem18CoordinateCovariants20261002.tensor
              F.e a b c (tensorCoordinates F A))
            (finProdFinEquiv.symm t))
      then 1 else 0) *
    (if Mathproof.Problem18CoordinateAlgebra20261002.rankCheck F.p
        (Mathproof.Problem18CoordinateArithmetic20261002.modulusVector F)
        (Mathproof.Problem18CoordinateCovariants20261002.first F.p
          (Mathproof.Problem18CoordinateArithmetic20261002.modulusVector F)
          u q
          (Mathproof.Problem18CoordinateCovariants20261002.tensor
            F.e a b c (tensorCoordinates F A)))
      then 1 else 0) =
    (if Mathproof.Problem18LargeRootPredicate20261001.rawCheck u q A
      then 1 else 0) := by
  have href := Mathproof.Problem18CoordinateCovariants20261002.largeCheck_refines
    F u q A
  unfold Mathproof.Problem18CoordinateCovariants20261002.largeCheck at href
  generalize hf : Mathproof.Problem18CoordinateAlgebra20261002.rankCheck F.p
    (Mathproof.Problem18CoordinateArithmetic20261002.modulusVector F)
    (Mathproof.Problem18CoordinateCovariants20261002.first F.p
      (Mathproof.Problem18CoordinateArithmetic20261002.modulusVector F) u q
      (Mathproof.Problem18CoordinateCovariants20261002.tensor
        F.e a b c (tensorCoordinates F A))) = first
  generalize hs : Mathproof.Problem18CoordinateAlgebra20261002.rankCheck F.p
    (Mathproof.Problem18CoordinateArithmetic20261002.modulusVector F)
    (fun t : Fin (b*b) =>
      Mathproof.Problem18CoordinateCovariants20261002.second F.p
        (Mathproof.Problem18CoordinateArithmetic20261002.modulusVector F) u q
        (Mathproof.Problem18CoordinateCovariants20261002.tensor
          F.e a b c (tensorCoordinates F A)) (finProdFinEquiv.symm t)) = second
  cases first <;> cases second <;> simp_all
/-- Source-only closure target used by the clock-totalized route.  Unlike
`RoutedAssemblyClosed`, it deliberately imposes no terminating IMP run on
syntactically accepted non-field records.  The canonical allocator makes the
source bit representation-independent. -/
def SourceAssemblyClosed (cutoff : Nat) : Prop :=
  ∃ wordPolynomial timePolynomial : Polynomial Nat,
    ∀ (K : Type) [Field K] [Fintype K] [BEq K] [LawfulBEq K]
      [DecidableEq K] (F : FieldPresentation K) (u : Bool)
      (q a b c : Nat), validSize K u q → 0 < a → 0 < b → 0 < c →
      ∀ A : RectTensor a b c K,
        ∃ result : Bool,
          CanonicalOneBitRun program wordPolynomial timePolynomial
              ([0,u.toNat,q,F.p,F.e,a,b,c] ++
                Mathproof.Problem18IMPSourceDispatch20261001.routeWords
                  cutoff 0 a b c ++
                (List.finRange F.e).map (fun i => (F.modulus i).val) ++
                tensorCoordinates F A) result ∧
          result = Mathproof.Problem18TypedSourceCheck20261001.sourceCheck
            cutoff u q A

/-- A canonical source-run family yields, at each genuine source record, one
ordinary one-bit run carrying the full collision-safe routed correctness fact. -/
theorem source_routed_witness {cutoff : Nat}
    {wordPolynomial timePolynomial : Polynomial Nat}
    (hsource : ∀ (K : Type) [Field K] [Fintype K] [BEq K] [LawfulBEq K]
      [DecidableEq K] (F : FieldPresentation K) (u : Bool)
      (q a b c : Nat), validSize K u q → 0 < a → 0 < b → 0 < c →
      ∀ A : RectTensor a b c K,
        ∃ result : Bool,
          CanonicalOneBitRun program wordPolynomial timePolynomial
            ([0,u.toNat,q,F.p,F.e,a,b,c] ++
              Mathproof.Problem18IMPSourceDispatch20261001.routeWords
                cutoff 0 a b c ++
              (List.finRange F.e).map (fun i => (F.modulus i).val) ++
              tensorCoordinates F A) result ∧
          result = Mathproof.Problem18TypedSourceCheck20261001.sourceCheck
            cutoff u q A)
    (K : Type) [Field K] [Fintype K] [BEq K] [LawfulBEq K]
    [DecidableEq K] (F : FieldPresentation K) (u : Bool)
    (q a b c : Nat) (hv : validSize K u q) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (A : RectTensor a b c K) :
    ∃ result : Bool,
      Mathproof.Problem18P36ControllerExtraction20261004.OneBitRun
        program wordPolynomial timePolynomial
          ([0,u.toNat,q,F.p,F.e,a,b,c] ++
            Mathproof.Problem18IMPSourceDispatch20261001.routeWords
              cutoff 0 a b c ++
            (List.finRange F.e).map (fun i => (F.modulus i).val) ++
            tensorCoordinates F A) result ∧
      Mathproof.Problem18P36ControllerExtraction20261004.RoutedBitCorrect cutoff
          ([0,u.toNat,q,F.p,F.e,a,b,c] ++
            Mathproof.Problem18IMPSourceDispatch20261001.routeWords
              cutoff 0 a b c ++
            (List.finRange F.e).map (fun i => (F.modulus i).val) ++
            tensorCoordinates F A) result := by
  let words := [0,u.toNat,q,F.p,F.e,a,b,c] ++
    Mathproof.Problem18IMPSourceDispatch20261001.routeWords cutoff 0 a b c ++
    (List.finRange F.e).map (fun i => (F.modulus i).val) ++
    tensorCoordinates F A
  obtain ⟨result,hrun,hresult⟩ := hsource K F u q a b c hv ha hb hc A
  refine ⟨result,hrun.oneBitRun,?_,?_⟩
  · intro hzero
    have hlen := congrArg List.length hzero
    simp only [words,List.length_cons,List.length_nil,List.length_append] at hlen
    omega
  · intro K' _ _ _ _ _ F' u' q' a' b' c' hv' ha' hb' hc' A' heq
    obtain ⟨result',hrun',hresult'⟩ :=
      hsource K' F' u' q' a' b' c' hv' ha' hb' hc' A'
    have hrunWords : CanonicalOneBitRun program wordPolynomial timePolynomial
        words result := by simpa [words] using hrun
    have hrunWords' : CanonicalOneBitRun program wordPolynomial timePolynomial
        words result' := by
      have hw : words = [0,u'.toNat,q',F'.p,F'.e,a',b',c'] ++
          Mathproof.Problem18IMPSourceDispatch20261001.routeWords cutoff 0 a' b' c' ++
          (List.finRange F'.e).map (fun i => (F'.modulus i).val) ++
          tensorCoordinates F' A' := heq
      rw [hw]
      exact hrun'
    have hsame : result = result' :=
      canonicalOneBitRun_result_unique hrunWords hrunWords'
    exact hsame.trans hresult'

end Mathproof.Problem18P36RoutedAssembly20261003
end

-- Module 1031/1686: Mathproof.Meta.Problem18P37HostProgram20261004
section
/-! The literal P37 dispatcher program. It copies the query tape into an array,
builds the routed source record, runs the unchanged P36 recognizer `program`
in an isolated name space, and on acceptance runs the P34 bounded solver or a
pair program, each isolated and reading the query array as a virtual tape. -/
set_option autoImplicit false
namespace Mathproof.Problem18P37HostProgram20261004
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18P37Isolation20261004

def qA : String := "P37#q"
def sA : String := "P37#s"
def soA : String := "P37#so"
def rL : String := "P37#L"
def ri : String := "P37#i"
def rx : String := "P37#x"
def rn : String := "P37#n"

def pre (tag : String) : String → String := fun y => "P37/" ++ tag ++ "/" ++ y

def IS : Iso := ⟨pre "S", sA, "P37#ps", soA, "P37#pso", true⟩
def IR : Iso := ⟨pre "R", qA, "P37#rin", sA, "P37#pr", true⟩
def IP : Iso := ⟨pre "P", qA, "P37#pP", "P37#Po", "P37#pPo", false⟩
def IB : Iso := ⟨pre "B", qA, "P37#pB", "P37#Bo", "P37#pBo", false⟩
def IL : Iso := ⟨pre "L", qA, "P37#pL", "P37#Lo", "P37#pLo", false⟩

/-- A host name. -/
def IsHost (x : String) : Prop := ∃ s, x = "P37#" ++ s

theorem pre_ne_host (tag y s : String) : pre tag y ≠ "P37#" ++ s := by
  intro h
  have := congrArg (fun t => t.toList.take 4) h
  simp [pre, String.toList_append] at this

theorem pre_inj (tag : String) : Function.Injective (pre tag) := by
  intro x y h
  have := congrArg String.toList h
  simp only [pre, String.toList_append, List.append_cancel_left_eq] at this
  exact String.toList_inj.mp this

theorem pre_S_ne_P (y y' : String) : pre "P" y ≠ pre "S" y' := by
  intro h
  have := congrArg (fun t => t.toList.take 5) h
  simp [pre, String.toList_append] at this

theorem pre_S_ne_B (y y' : String) : pre "B" y ≠ pre "S" y' := by
  intro h
  have := congrArg (fun t => t.toList.take 5) h
  simp [pre, String.toList_append] at this

theorem pre_S_ne_L (y y' : String) : pre "L" y ≠ pre "S" y' := by
  intro h
  have := congrArg (fun t => t.toList.take 5) h
  simp [pre, String.toList_append] at this

theorem pre_R_ne_S (y y' : String) : pre "S" y ≠ pre "R" y' := by
  intro h
  have := congrArg (fun t => t.toList.take 5) h
  simp [pre, String.toList_append] at this

theorem pre_R_ne_P (y y' : String) : pre "P" y ≠ pre "R" y' := by
  intro h
  have := congrArg (fun t => t.toList.take 5) h
  simp [pre, String.toList_append] at this

theorem pre_R_ne_B (y y' : String) : pre "B" y ≠ pre "R" y' := by
  intro h
  have := congrArg (fun t => t.toList.take 5) h
  simp [pre, String.toList_append] at this

theorem pre_R_ne_L (y y' : String) : pre "L" y ≠ pre "R" y' := by
  intro h
  have := congrArg (fun t => t.toList.take 5) h
  simp [pre, String.toList_append] at this

theorem fresh_of (tag tin pin tout pout : String) (r : Bool)
    (h1 : IsHost tin) (h2 : IsHost pin) (h3 : IsHost tout) (h4 : IsHost pout)
    (h5 : pin ≠ pout) (h6 : tin ≠ tout) : Fresh ⟨pre tag, tin, pin, tout, pout, r⟩ := by
  obtain ⟨a1, rfl⟩ := h1; obtain ⟨a2, rfl⟩ := h2
  obtain ⟨a3, rfl⟩ := h3; obtain ⟨a4, rfl⟩ := h4
  exact ⟨pre_inj tag, fun y => pre_ne_host _ _ _, fun y => pre_ne_host _ _ _,
    fun y => pre_ne_host _ _ _, fun y => pre_ne_host _ _ _, h5, h6⟩

theorem fresh_IS : Fresh IS :=
  fresh_of "S" sA "P37#ps" soA "P37#pso" true ⟨"s", rfl⟩ ⟨"ps", rfl⟩ ⟨"so", rfl⟩ ⟨"pso", rfl⟩
    (by decide) (by decide)
theorem fresh_IR : Fresh IR :=
  fresh_of "R" qA "P37#rin" sA "P37#pr" true ⟨"q", rfl⟩ ⟨"rin", rfl⟩ ⟨"s", rfl⟩ ⟨"pr", rfl⟩
    (by decide) (by decide)
theorem fresh_IP : Fresh IP :=
  fresh_of "P" qA "P37#pP" "P37#Po" "P37#pPo" false ⟨"q", rfl⟩ ⟨"pP", rfl⟩ ⟨"Po", rfl⟩
    ⟨"pPo", rfl⟩ (by decide) (by decide)
theorem fresh_IB : Fresh IB :=
  fresh_of "B" qA "P37#pB" "P37#Bo" "P37#pBo" false ⟨"q", rfl⟩ ⟨"pB", rfl⟩ ⟨"Bo", rfl⟩
    ⟨"pBo", rfl⟩ (by decide) (by decide)
theorem fresh_IL : Fresh IL :=
  fresh_of "L" qA "P37#pL" "P37#Lo" "P37#pLo" false ⟨"q", rfl⟩ ⟨"pL", rfl⟩ ⟨"Lo", rfl⟩
    ⟨"pLo", rfl⟩ (by decide) (by decide)

/-! ## The program -/

/-- Copy the whole input tape (length word first) into `qA`. -/
def parseBody : Com :=
  .seq (.read rx) (.seq (.store qA (.var ri) (.var rx)) (.assign ri (.add (.var ri) (.lit 1))))

def parseCond : Cond := .lt (.var ri) (.add (.var rL) (.lit 1))

def parse : Com :=
  .seq (.read rL) <| .seq (.store qA (.lit 0) (.var rL)) <| .seq (.assign ri (.lit 1)) <|
    .while parseCond parseBody

def qw (k : Nat) : Expr := .get qA (.lit k)

/-- `e + a*b*c*e` read from the query header. -/
def cells : Expr := .add (qw 5) (.mul (.mul (.mul (qw 6) (qw 7)) (qw 8)) (qw 5))

def copyBody : Com :=
  .seq (.store sA (.add (.lit 11) (.var ri)) (.get qA (.add (.lit 9) (.var ri))))
    (.assign ri (.add (.var ri) (.lit 1)))

def copyCond : Cond := .lt (.var ri) (.var rn)

def header : Com :=
  .seq (.store sA (.lit 0) (.add (.lit 10) cells)) <|
  .seq (.store sA (.lit 2) (qw 2)) <| .seq (.store sA (.lit 3) (qw 3)) <|
  .seq (.store sA (.lit 4) (qw 4)) <| .seq (.store sA (.lit 5) (qw 5)) <|
  .seq (.store sA (.lit 6) (qw 6)) <| .seq (.store sA (.lit 7) (qw 7)) <|
    .store sA (.lit 8) (qw 8)

/-- The route computation, run isolated on the query array as its tape: it reads
the nine leading words, declares a source tag, and runs the certified router. -/
def routeNames : List String := ["L","tag","u","q","p","e","a","b","c"]

def routeProg (B : Nat) : Com :=
  .seq (Mathproof.Problem18P34Input20261002Header.reads routeNames) <|
  .seq (.assign "tag" (.lit 0)) (Mathproof.Problem18IMPSourceDispatch20261001.routeCom B)

def copy : Com :=
  .seq (.assign rn cells) <| .seq (.assign ri (.lit 0)) (.while copyCond copyBody)

def build (B : Nat) : Com :=
  .seq header <| .seq (.assign "P37#pr" (.lit 9)) <| .seq (iso IR (routeProg B)) copy

noncomputable def check : Com := iso IS Mathproof.Problem18P36RoutedAssembly20261003.program

def dispatch (p34 bnd lrg : Com) : Com :=
  .ite (.eq (.get soA (.lit 0)) (.lit 1))
    (.ite (.eq (.get sA (.lit 10)) (.lit 1)) (iso IP p34)
      (.ite (.eq (.get sA (.lit 10)) (.lit 2)) (iso IB bnd) (iso IL lrg)))
    .skip

noncomputable def host (B : Nat) (p34 bnd lrg : Com) : Com :=
  .seq parse (.seq (build B) (.seq check (dispatch p34 bnd lrg)))

end Mathproof.Problem18P37HostProgram20261004
end

-- Module 1032/1686: Mathproof.Meta.Problem18P37HostParse20261004
section
/-! Execution of the P37 parse phase: the whole input tape is copied into the
host array `qA`. -/
set_option autoImplicit false
namespace Mathproof.Problem18P37HostParse20261004
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18P37Isolation20261004 Mathproof.Problem18P37HostProgram20261004

@[simp] theorem qA_ne_sA : qA ≠ sA := by decide

@[simp] theorem rL_ne_ri : rL ≠ ri := by decide

@[simp] theorem rL_ne_rx : rL ≠ rx := by decide

@[simp] theorem ri_ne_rx : ri ≠ rx := by decide

@[simp] theorem rn_ne_ri : rn ≠ ri := by decide

theorem evalB_parseCond {W : Nat} {σ : Env} (hi : σ.vars ri < W) (hl : σ.vars rL + 1 < W) :
    parseCond.evalB W σ = some (decide (σ.vars ri < σ.vars rL + 1)) := by
  simp [parseCond, Cond.evalB, Expr.evalB, fit, hi, hl, show 1 < W by omega,
    show σ.vars rL < W by omega]

theorem set_append_replicate (l : List Nat) (m v : Nat) :
    (l ++ List.replicate (m+1) 0).set l.length v = l ++ v :: List.replicate m 0 := by
  induction l with
  | nil => simp [List.replicate_succ]
  | cons w ws ih => simp [ih]

theorem evalB_var' {W : Nat} {σ : Env} {x : String} (h : σ.vars x < W) :
    (Expr.var x).evalB W σ = some (σ.vars x) := by simp [Expr.evalB, fit, h]

theorem evalB_lit' {W n : Nat} {σ : Env} (h : n < W) :
    (Expr.lit n).evalB W σ = some n := by simp [Expr.evalB, fit, h]

/-- Parse-loop invariant at step `j`. -/
def PInv (L : Nat) (ws : List Nat) (σ0 : Env) (σ : Env) : Prop :=
  ∃ j, j ≤ L ∧ σ.vars ri = j + 1 ∧ σ.vars rL = L ∧ σ.inp = ws.drop j ∧
    σ.arrs qA = (L :: ws.take j) ++ List.replicate (L - j) 0 ∧ σ.out = σ0.out ∧
    (∀ y, y ≠ ri → y ≠ rx → y ≠ rL → σ.vars y = σ0.vars y) ∧
    (∀ a, a ≠ qA → σ.arrs a = σ0.arrs a)

theorem parse_run {W : Nat} (ext : String → Nat) (ws : List Nat)
    (hext : ext qA = ws.length + 1) (hW : ws.length + 2 < W) (hval : ∀ v ∈ ws, v < W) :
    ∃ σ1, Run W parse (initEnv ext (ws.length :: ws)) σ1 (20 * (ws.length + 2)) ∧
      σ1.arrs qA = ws.length :: ws ∧ σ1.inp = [] ∧ σ1.out = [] ∧
      (∀ y, y ≠ ri → y ≠ rx → y ≠ rL → σ1.vars y = 0) ∧
      (∀ a, a ≠ qA → σ1.arrs a = List.replicate (ext a) 0) := by
  set L := ws.length with hL
  let σ0 := initEnv ext (L :: ws)
  -- read L
  have r1 : Run W (.read rL) σ0 { σ0.setVar rL L with inp := ws } 1 := Run.read rfl
  let σa := { σ0.setVar rL L with inp := ws }
  have haL : σa.vars rL = L := by simp [σa, Env.setVar]
  have r2 : Run W (.store qA (.lit 0) (.var rL)) σa (σa.setArr qA 0 L) (1 + 1 + 1) := by
    have := Run.store (B := W) (a := qA) (σ := σa) (evalB_lit' (n := 0) (by omega))
      (evalB_var' (by rw [haL]; omega)) (by simp [σa, σ0, initEnv, hext])
    simpa [haL, Expr.size] using this
  let σb := σa.setArr qA 0 L
  have r3 : Run W (.assign ri (.lit 1)) σb (σb.setVar ri 1) (1 + 1) := by
    simpa [Expr.size] using Run.assign (B := W) (x := ri) (σ := σb) (evalB_lit' (n := 1) (by omega))
  let σc := σb.setVar ri 1
  have hI0 : PInv L ws σ0 σc := by
    refine ⟨0, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [σc, Env.setVar]
    · simp [σc, σb, σa, Env.setVar, Env.setArr]
    · simp [σc, σb, σa, Env.setVar, Env.setArr]
    · simp [σc, σb, σa, σ0, Env.setVar, Env.setArr, initEnv, hext, List.replicate_succ]
    · simp [σc, σb, σa, Env.setVar, Env.setArr]
    · intro y h1 _ h3; simp [σc, σb, σa, Env.setVar, Env.setArr, h1, h3]
    · intro a ha; simp [σc, σb, σa, Env.setVar, Env.setArr, ha]
  have hdef : ∀ σ, PInv L ws σ0 σ → ∃ v, parseCond.evalB W σ = some v := by
    rintro σ ⟨j, hj, hi, hl, -⟩
    exact ⟨_, evalB_parseCond (by omega) (by omega)⟩
  have hstep : ∀ σ, PInv L ws σ0 σ → parseCond.evalB W σ = some true →
      ∃ σ', Run W parseBody σ σ' 8 ∧ PInv L ws σ0 σ' ∧
        L + 1 - σ'.vars ri < L + 1 - σ.vars ri := by
    rintro σ ⟨j, hj, hi, hl, hinp, harr, hout, hvars, harrs⟩ hc
    have hjL : j < L := by
      rw [evalB_parseCond (by omega) (by omega), hi, hl] at hc
      simp at hc; omega
    have hd : ws.drop j = ws[j] :: ws.drop (j+1) := List.drop_eq_getElem_cons hjL
    have hv : ws[j] < W := hval _ (List.getElem_mem hjL)
    have s1 : Run W (.read rx) σ { σ.setVar rx ws[j] with inp := ws.drop (j+1) } 1 :=
      Run.read (by rw [hinp, hd])
    let τ1 := { σ.setVar rx ws[j] with inp := ws.drop (j+1) }
    have hτ1i : τ1.vars ri = j + 1 := by simp [τ1, Env.setVar, hi]
    have hτ1x : τ1.vars rx = ws[j] := by simp [τ1, Env.setVar]
    have hlen : (τ1.arrs qA).length = L + 1 := by
      simp [τ1, Env.setVar, harr]; omega
    have s2 : Run W (.store qA (.var ri) (.var rx)) τ1 (τ1.setArr qA (j+1) ws[j]) 3 := by
      have := Run.store (B := W) (a := qA) (σ := τ1) (evalB_var' (by rw [hτ1i]; omega))
        (evalB_var' (by rw [hτ1x]; exact hv)) (by rw [hlen, hτ1i]; omega)
      simpa [hτ1i, hτ1x, Expr.size] using this
    let τ2 := τ1.setArr qA (j+1) ws[j]
    have hτ2i : τ2.vars ri = j + 1 := by simpa [τ2, Env.setArr] using hτ1i
    have s3 : Run W (.assign ri (.add (.var ri) (.lit 1))) τ2 (τ2.setVar ri (j+2)) 4 := by
      have he : (Expr.add (.var ri) (.lit 1)).evalB W τ2 = some (j+2) := by
        simp only [Expr.evalB, hτ2i]
        simp [fit, show j + 1 < W by omega, show 1 < W by omega, show j + 1 + 1 < W by omega]
      simpa [Expr.size] using Run.assign (B := W) (x := ri) he
    refine ⟨τ2.setVar ri (j+2), by simpa [parseBody] using s1.seq (s2.seq s3), ?_, ?_⟩
    · refine ⟨j+1, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [Env.setVar]
      · simp [τ2, τ1, Env.setVar, Env.setArr, hl]
      · simp [τ2, τ1, Env.setVar, Env.setArr]
      · have : L - j = (L - (j+1)) + 1 := by omega
        simp only [τ2, τ1, Env.setVar, Env.setArr, if_true]
        rw [harr, this]
        have hl2 : (L :: List.take j ws).length = j + 1 := by simp; omega
        have hs := set_append_replicate (L :: ws.take j) (L - (j+1)) ws[j]
        rw [hl2] at hs
        rw [hs]
        simp only [List.cons_append, List.cons.injEq, true_and]
        rw [List.take_succ_eq_append_getElem hjL, List.append_assoc]; rfl
      · simp [τ2, τ1, Env.setVar, Env.setArr, hout]
      · intro y h1 h2 h3; simp [τ2, τ1, Env.setVar, Env.setArr, h1, h2, hvars y h1 h2 h3]
      · intro a ha; simp [τ2, τ1, Env.setVar, Env.setArr, ha, harrs a ha]
    · simp [Env.setVar, hi]; omega
  obtain ⟨σ1, hr, hI1, hf⟩ := Run.while_count (B := W) (PInv L ws σ0) (fun σ => L + 1 - σ.vars ri) 8
    hdef hstep hI0
  obtain ⟨j, hj, hi, hl, hinp, harr, hout, hvars, harrs⟩ := hI1
  have hjL : j = L := by
    rw [evalB_parseCond (by omega) (by omega), hi, hl] at hf
    simp at hf; omega
  subst hjL
  refine ⟨σ1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := r1.seq (r2.seq (r3.seq hr))
    refine (by simpa [parse] using this : Run W parse σ0 σ1 _).mono ?_
    have hc : σc.vars ri = 1 := by simp [σc, Env.setVar]
    simp only [hc, parseCond, Cond.size, Expr.size]
    omega
  · rw [harr]; simp [hL]
  · rw [hinp]; simp [hL]
  · rw [hout]; rfl
  · intro y h1 h2 h3; rw [hvars y h1 h2 h3]; rfl
  · intro a ha; rw [harrs a ha]; rfl

end Mathproof.Problem18P37HostParse20261004
end

-- Module 1035/1686: Mathproof.Meta.Problem18P37Frozen20261004
section
/-! Frozen package-37 target: for every cutoff `B ≥ 8` (the P36 threshold),
one finite coin machine, chosen before the recognizer, fields and formats,
whose every finite halting trace prints the root's `requiredAnswer` for any
recognizer that encodes-refines the cutoff-`B` source check (in particular the
P36 recognizer), with the root's exact expected-step scale. This is the
operational conjunct of `FormatConclusion` verbatim. Specification only. -/
namespace Mathproof.Problem18P37Frozen20261004
open Mathproof.Problem18OperationalMachine20260930 Mathproof.Problem18AllFormatRoot20260930
open Problem18OrthogonalAssembly (RectTensor)

def P37 : Prop :=
  ∀ B : Nat, 8 ≤ B → ∃ (M : CoinMachine) (timeConstant timeExponent : Nat),
    (∀ bit, M.program bit = M.program false) ∧
    ∀ recognize : List Bool → Bool,
      Mathproof.Problem18EncodedDensityClosure20261001.EncodedRefines B recognize →
      ∀ (K : Type) [Field K] [Fintype K] (F : FieldPresentation K)
        (unitary : Bool) (q a b c : Nat),
        validSize K unitary q → 0 < a → 0 < b → 0 < c →
        ∀ A T : RectTensor a b c K,
          ZeroError M (queryBits F unitary q A T)
            (requiredAnswer F recognize unitary q A T) ∧
          ExpectedStepsLE M (queryBits F unitary q A T)
            (timeConstant * (((a*b*c+1)*(q.size+1)) : ℝ)^timeExponent)

end Mathproof.Problem18P37Frozen20261004
end

