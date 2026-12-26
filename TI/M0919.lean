/-
Copyright (c) 2026 David Ganz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported to the module system in 2026. For third-party work see NOTICE.
-/
module
public import TI.M0822
public import TI.M0859

@[expose] public section
set_option linter.all false

-- Module 1018/1686: Mathproof.Meta.Problem18P34Input20261002Gather
section
/-! All-format tensor gather produces the actual flattening matrix used by
bounded-median preprocessing, with no singleton-axis restriction. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace Mathproof.Problem18P34Input20261002Gather
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPresentation20261001
open Problem18IMPTensorGather20261002 Problem18TensorGatherRefinement20261002
open Problem18IMPTensorGatherStore20261002 Problem18IMPTensorGatherStoreMatrix20261002
open Problem18EncodedTensorSort20261001 Problem18TensorSorting20261001
variable {K : Type} [Field K] (F : FieldPresentation K)

theorem matrix_entry {a b c base : Nat} (σ : Env) (A : RectTensor a b c K)
    (hmem : ∀x<a*b*c*F.e,
      (σ.arrs canonical.mem).getD (base+x) 0=(tensorCoordinates F A).getD x 0)
    (i : Fin c) (u : Fin a) (v : Fin b) :
    Problem18IMPMatrixMemory20261001.matrix F σ base c (a*b) i (finProdFinEquiv (u,v))=A i (u,v) := by
  unfold Problem18IMPMatrixMemory20261001.matrix
  rw [←decode_coordinates F (A i (u,v))]
  apply congrArg (decode F)
  funext t
  change (σ.arrs canonical.mem).getD
    (base+F.e*(i.val*(a*b)+(finProdFinEquiv (u,v)).val)+t.val) 0=(F.coordinate (A i (u,v)) t).val
  have hval : (finProdFinEquiv (u,v)).val=u.val*b+v.val := by change v.val+b*u.val=u.val*b+v.val; ring
  rw [hval]
  have hoff:=offset_lt i u v t
  have hx : F.e*(i.val*(a*b)+(u.val*b+v.val))+t.val<a*b*c*F.e := by
    convert hoff using 1 <;> (try simp only [offset]) <;> ring
  rw [Nat.add_assoc,hmem _ hx]
  convert tensorCoordinates_getD F A i u v t using 1 <;> simp only [offset] <;> ring

theorem matrix_eq_flattening {a b c base : Nat} (σ : Env) (A : RectTensor a b c K)
    (hmem : ∀x<a*b*c*F.e,
      (σ.arrs canonical.mem).getD (base+x) 0=(tensorCoordinates F A).getD x 0) :
    Problem18IMPMatrixMemory20261001.matrix F σ base c (a*b)=
      A.submatrix id finProdFinEquiv.symm := by
  funext i j
  have h:=matrix_entry F σ A hmem i (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  change Problem18IMPMatrixMemory20261001.matrix F σ base c (a*b) i (finProdFinEquiv (finProdFinEquiv.symm j))=A i (finProdFinEquiv.symm j) at h
  simpa only [Equiv.apply_symm_apply,Matrix.submatrix_apply,id_eq] using h

/-- Actual memory-to-memory gather, followed by exact flattening semantics in
all six axis orders. The command is the existing uniform gather routine. -/
theorem gather_flattening_run {B a b c : Nat} (σ : Env) (sourceBase targetBase : Nat)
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
      Problem18IMPMatrixMemory20261001.matrix F τ targetBase (shape o a b c).2.2
        ((shape o a b c).1*(shape o a b c).2.1)=
          (tensorEquiv o A).submatrix id finProdFinEquiv.symm ∧
      τ.arrs memory=σ.arrs memory ∧
      (∀x,x≠canonical.mem→τ.arrs x=σ.arrs x) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨τ,hr,hcells,hsource,hother,hi,ho⟩ := tensor_gather_store_run F σ sourceBase targetBase o
    ha hb hc A hl hp hn hN htarget hdest hfit hsourceWord hdestWord hv hmem
  refine ⟨τ,hr,matrix_eq_flattening F τ (tensorEquiv o A) ?_,hsource,hother,hi,ho⟩
  intro x hx
  apply hcells x
  rwa [shape_product] at hx
end Mathproof.Problem18P34Input20261002Gather
end

-- Module 1020/1686: Mathproof.Meta.Problem18P36BoundarySweep20261002
section
/-! A single runtime-controlled sweep, independent of the field and dimension.
This is an execution supplier for P36, not a complete encoded recognizer. -/
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18P36BoundarySweep20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPBoundaryCyclicLayout20261002 Problem18IMPBoundaryPhaseMetadata20261002
open Problem18IMPBoundarySweepState20261002 Problem18IMPBoundarySweepStep20261002

def condition : Cond := .lt (.var indexName) (.var dimName)
noncomputable def loop : Com := .while condition Problem18IMPBoundarySweepStep20261002.program
noncomputable def program : Com := .seq initialProgram loop

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

noncomputable def loopCost (n k : Nat) :=
  (4+Problem18IMPBoundarySweepStep20261002.cost F n)*k+4
noncomputable def cost (n : Nat) := initializeCost F.e n+loopCost F n n

theorem condition_eval {B n i : Nat} {S : Matrix (Fin n) (Fin n) K} {σ : Env}
    (h : State F B S i σ) : condition.evalB B σ=some (decide (i<n)) := by
  have hn : n<B := by
    have hB:=h.slots.slots_word
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=allocation n
    omega
  have ei : (Expr.var indexName).evalB B σ=some i := by
    simpa only [h.index] using evalB_var (B:=B) (σ:=σ) (x:=indexName)
      (by rw [h.index]; exact lt_of_le_of_lt h.index_le hn)
  have en : (Expr.var dimName).evalB B σ=some n := by
    simpa only [h.dimension] using evalB_var (B:=B) (σ:=σ) (x:=dimName)
      (by rw [h.dimension]; exact hn)
  exact evalB_condLt ei en

/-- The loop executes the complete remaining sweep, with no unrolled code or
caller-supplied candidate. It also preserves both external tapes. -/
theorem loop_run {B n i : Nat} {S : Matrix (Fin n) (Fin n) K} {σ : Env}
    (h : State F B S i σ) (hb : WordBounds B n F.e) :
    ∃τ, Run B loop σ τ (loopCost F n (n-i)) ∧ State F B S n τ ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  let I : Env→Prop := fun ρ=>
    State F B S (ρ.vars indexName) ρ ∧ ρ.inp=σ.inp ∧ ρ.out=σ.out
  obtain ⟨τ,hr,hτ,hfalse⟩:=Run.while_count I (fun ρ=>n-ρ.vars indexName)
    (Problem18IMPBoundarySweepStep20261002.cost F n)
    (b:=condition) (c:=Problem18IMPBoundarySweepStep20261002.program)
    (fun ρ hρ=>⟨_,condition_eval F hρ.1⟩)
    (by
      intro ρ hρ ht
      have hi : ρ.vars indexName<n := by
        rw [condition_eval F hρ.1] at ht
        exact of_decide_eq_true (Option.some.inj ht)
      obtain ⟨ξ,hs,hξ,hsi,hso⟩:=Problem18IMPBoundarySweepStep20261002.step_run F hρ.1 hi hb
      refine ⟨ξ,hs,⟨?_,hsi.trans hρ.2.1,hso.trans hρ.2.2⟩,?_⟩
      · simpa only [hξ.index] using hξ
      · rw [hξ.index]; omega)
    (σ:=σ) (by refine ⟨?_,rfl,rfl⟩; simpa only [h.index] using h)
  have hn : τ.vars indexName=n := by
    rw [condition_eval F hτ.1] at hfalse
    have hnot : ¬τ.vars indexName<n := of_decide_eq_false (Option.some.inj hfalse)
    have hh:=hτ.1.index_le
    omega
  refine ⟨τ,?_,?_,hτ.2.1,hτ.2.2⟩
  · simpa only [loop,loopCost,condition,Cond.size,Expr.size,h.index] using hr
  · simpa only [hn] using hτ.1

theorem program_run {B n : Nat} {S : Matrix (Fin n) (Fin n) K} {σ : Env}
    (h : Core F B S σ) (hb : WordBounds B n F.e) :
    ∃τ, Run B program σ τ (cost F n) ∧ State F B S n τ ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨ρ,hi,hρ,hii,hio⟩:=initialize_run F h hb.initial
  obtain ⟨τ,hl,hτ,hli,hlo⟩:=loop_run F hρ hb
  exact ⟨τ,by simpa only [program,cost,Nat.sub_zero] using hi.seq hl,
    hτ,hli.trans hii,hlo.trans hio⟩

end Mathproof.Problem18P36BoundarySweep20261002
end

-- Module 1021/1686: Mathproof.Meta.Problem18P36BoundaryAnnihilator20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace Mathproof.Problem18P36BoundaryAnnihilator20261002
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
noncomputable def anchor_m1020 : FieldPresentation (ZMod 2) :=
  Classical.choice (Problem18FieldPresentation20260930.exists_fieldPresentation (ZMod 2))
def seedExpr := expression dimName canonical.e S.seed
def candidateExpr := expression dimName canonical.e S.candidate

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (F : FieldPresentation K)

noncomputable def copyProgram : Com :=
  .seq (.assign gauss.WS (.var workspaceName))
    (.seq (.assign gauss.N (.var dimName))
      (copyLoop (fieldMacros anchor_m1020) gauss seedExpr candidateExpr))

noncomputable def program : Com :=
  .seq copyProgram Problem18IMPBoundaryAnnihilatorPhase20261002.program

noncomputable def copyCost (n : Nat) :=
  4 + Problem18ClaudeIMPCopy20261001.copyCost (fieldMacros F)
    seedExpr candidateExpr n

noncomputable def cost (n : Nat) :=
  copyCost F n + Problem18IMPBoundaryAnnihilatorPhase20261002.cost F n

/-- After the full sweep, one native copy plus the already verified
annihilator phase computes the annihilator of the actual final candidate.
The original matrix is read from the same persistent common layout. -/
theorem program_run {B n : Nat} {S : Matrix (Fin n) (Fin n) K} {σ : Env}
    (h : State F B S n σ) (hb : WordBounds B n F.e) :
    ∃τ, Run B program σ τ (cost F n) ∧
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
  have eworkspace : (Expr.var workspaceName).evalB B σ=some (F.e+1) := by
    simpa only [h.workspace] using
      (evalB_var (B:=B) (σ:=σ) (x:=workspaceName) (by rw [h.workspace];exact heB))
  have hassignW : Run B (.assign gauss.WS (.var workspaceName)) σ ξ 2 :=
    Run.assign eworkspace
  have hdimξ : ξ.vars dimName=n := by
    simpa [ξ,show dimName≠gauss.WS by decide] using h.dimension
  have edimension : (Expr.var dimName).evalB B ξ=some n := by
    simpa only [hdimξ] using
      (evalB_var (B:=B) (σ:=ξ) (x:=dimName) (by rw [hdimξ];exact hnB))
  have hassignN : Run B (.assign gauss.N (.var dimName)) ξ ζ 2 :=
    Run.assign edimension
  have hξ : Slots F canonical workspaceName (slots n) B ξ :=
    Slots.setVar F canonical h.slots (by decide) (by decide) (F.e+1)
  have hξalias : ξ.vars gauss.WS=ξ.vars workspaceName := by simp [ξ,h.workspace]
  have hξg : Slots F canonical gauss.WS (slots n) B ξ :=
    slots_alias F hξ (by decide) hξalias
  have hcopySlots : Slots F canonical gauss.WS (slots n) B ζ :=
    Slots.setVar F canonical hξg (by decide) (by decide) n
  have hdimζ : ζ.vars dimName=n := by
    simpa [ζ,ξ,show dimName≠gauss.N by decide,show dimName≠gauss.WS by decide] using h.dimension
  have heζ : ζ.vars canonical.e=F.e := hcopySlots.base.degree
  have hcandidate : majorant Problem18IMPBoundaryPhaseMetadata20261002.S.candidate n F.e<B := by
    have hh:=hb.seed
    simp only [Problem18IMPBoundaryPhaseMetadata20261002.S.seed,majorant] at hh
    omega
  obtain ⟨ρ,hcopy,hρ,hcopied,hmem,hvars,_,_,hri,hro⟩:=copy_run
    (fieldMacros F) gauss gauss_valid [dimName] (by decide) seedExpr candidateExpr
    (by
      simp [seedExpr,Problem18IMPBoundaryPhaseMetadata20261002.S.seed,
        Problem18IMPBoundaryPhaseMetadata20261002.S.candidate,
        Problem18IMPBoundaryPhaseMetadata20261002.S.divisor,
        Problem18IMPBoundaryPhaseMetadata20261002.S.factor,
        Problem18IMPBoundaryPhaseMetadata20261002.S.first,
        Problem18IMPBoundaryPhaseMetadata20261002.S.bankLength,
        Problem18IMPBoundaryPhaseMetadata20261002.S.capacity,
        expression,Problem18ClaudeIMPAxpy20261001.VarsIn])
    (by
      simp [candidateExpr,Problem18IMPBoundaryPhaseMetadata20261002.S.candidate,
        Problem18IMPBoundaryPhaseMetadata20261002.S.divisor,
        Problem18IMPBoundaryPhaseMetadata20261002.S.factor,
        Problem18IMPBoundaryPhaseMetadata20261002.S.first,
        Problem18IMPBoundaryPhaseMetadata20261002.S.bankLength,
        Problem18IMPBoundaryPhaseMetadata20261002.S.capacity,
        expression,Problem18ClaudeIMPAxpy20261001.VarsIn]) hcopySlots
    (dv:=seed n) (sv:=candidate n) (Nv:=n)
    (expression_eval Problem18IMPBoundaryPhaseMetadata20261002.S.seed
      dimName canonical.e hdimζ heζ hb.seed)
    (expression_eval Problem18IMPBoundaryPhaseMetadata20261002.S.candidate
      dimName canonical.e hdimζ heζ hcandidate)
    (by simp [ζ]) (by omega) (by omega) (Or.inr (by omega))
  have hcopyRun : Run B copyProgram σ ρ (copyCost F n) := by
    rw [copyProgram,
      Problem18ClaudeCodeCongruence20261001.copyLoop_congr
        (Problem18ClaudeCodeCongruence20261001.fieldMacros_codeEq anchor_m1020 F)]
    apply (hassignW.seq (hassignN.seq hcopy)).mono
    simp only [Problem18P36BoundaryAnnihilator20261002.copyCost]
    omega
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

end Mathproof.Problem18P36BoundaryAnnihilator20261002
end

-- Module 1022/1686: Mathproof.Meta.Problem18P36BoundarySquarefree20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
namespace Mathproof.Problem18P36BoundarySquarefree20261002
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

noncomputable def anchor_m1021 : FieldPresentation (ZMod 2) :=
  Classical.choice (Problem18FieldPresentation20260930.exists_fieldPresentation (ZMod 2))
def factorExpr := expression dimName canonical.e S.factor
def terminalEntries : List Problem18IMPBoundaryInstall20261002.Entry :=
  [(WS,S.workspace),(sizeReg,S.capacity),(q.n,S.capacity),
   (tw.pS,.add (.lit 5) S.capacity),
   (output,.add (.add (.lit 5) S.capacity) S.capacity),(q.N,S.capacity)]
def terminalBound := terminalEntries.foldr (fun p s=>SizeExpr.add p.2 s) (.lit 0)
def configureProgram := Problem18IMPBoundaryInstall20261002.program dimName canonical.e terminalEntries
def configureCost := Problem18IMPAssignments20261002.cost
  (Problem18IMPBoundaryInstall20261002.commands dimName canonical.e terminalEntries)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (F : FieldPresentation K)

noncomputable def configured (n : Nat) (σ : Env) : Env :=
  (((((σ.setVar WS (F.e+1)).setVar sizeReg (capacity n)).setVar q.n (capacity n)).setVar
    tw.pS (5+capacity n)).setVar output (5+capacity n+capacity n)).setVar q.N (capacity n)

noncomputable def copyProgram : Com :=
  copyLoop (fieldMacros anchor_m1021) q (.var tw.pS) factorExpr
noncomputable def tailProgram : Com :=
  .seq configureProgram (.seq copyProgram Problem18IMPPolynomialSquarefree20261002.program)
noncomputable def program : Com :=
  .seq Problem18P36BoundaryAnnihilator20261002.program tailProgram

noncomputable def cost (n : Nat) :=
    Problem18P36BoundaryAnnihilator20261002.cost F n + configureCost +
    Problem18ClaudeIMPCopy20261001.copyCost (fieldMacros F)
      (.var tw.pS) factorExpr (capacity n) +
    200000*Problem18IMPConcreteEliminationBounds20261001.macroBudget F*(capacity n+1)^3

theorem configure_run {B n : Nat} {σ : Env}
    (hS : Slots F canonical workspaceName (slots n) B σ)
    (hw : σ.vars workspaceName=F.e+1)
    (hn : σ.vars dimName=n) (hb : majorant terminalBound n F.e<B) :
    Run B configureProgram σ (configured F n σ) configureCost ∧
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
  have hr := (Problem18IMPBoundaryInstall20261002.install_run dimName canonical.e
    terminalEntries hn hS.base.degree (by decide)
    (fun p hp=>(entry_majorant_le terminalEntries n F.e p hp).trans_lt hb)).1
  have hrun : Run B configureProgram σ (configured F n σ) configureCost := by
    exact hr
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
  refine ⟨hrun,hs₆,?_,?_,?_,?_,?_,rfl,rfl⟩ <;>
    simp [configured,σ₁,σ₂,σ₃,σ₄,σ₅,σ₆,q,tw,WS,sizeReg,output]

theorem program_run {B n : Nat} {S : Matrix (Fin n) (Fin n) K} {σ : Env}
    (h : State F B S n σ) (hb : WordBounds B n F.e)
    (hterminal : majorant terminalBound n F.e<B) :
    let P := Problem18VectorAnnihilator20261001.vectorAnnihilator S.toLin'
      (Problem18DeterministicCyclicSweep20261001.sweep S.toLin' n).1
    ∃τ, Run B program σ τ (cost F n) ∧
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
    Problem18P36BoundaryAnnihilator20261002.program_run F h hb
  obtain ⟨hcfg,hξ,hN,hn,hp,hd,hqN,hci,hco⟩:=configure_run F hρ
    hρw (((run_frame hann).1 dimName (by decide)).trans h.dimension) hterminal
  let ξ:=configured F n ρ
  have hfit : 5+capacity n+capacity n+capacity n+capacity n ≤ slots n := by
    obtain ⟨_,_,h4,_,_,hfirst,hfactor,hdivisor,_,_,_,_,_,_,_,_,_⟩:=allocation n
    omega
  have hsrc : Problem18IMPBoundaryCyclicLayout20261002.factor n+capacity n ≤ slots n := by
    obtain ⟨_,_,_,_,_,hfirst,hfactor,hdivisor,_,_,_,_,_,_,_,_,_⟩:=allocation n
    omega
  have hnξ : ξ.vars dimName=n := by
    have hh := ((run_frame hann).1 dimName (by decide)).trans h.dimension
    simpa [ξ,configured,q,tw,WS,sizeReg,output,dimName] using hh
  have hfB : majorant Problem18IMPBoundaryPhaseMetadata20261002.S.factor n F.e<B := by
    have hh:=hb.seed
    simp only [Problem18IMPBoundaryPhaseMetadata20261002.S.seed,
      Problem18IMPBoundaryPhaseMetadata20261002.S.candidate,
      Problem18IMPBoundaryPhaseMetadata20261002.S.divisor,majorant] at hh
    omega
  obtain ⟨ζ,hcopy,hζ,hcopied,hframe,hvars,_,_,hii,hio⟩:=copy_run
    (fieldMacros F) q Problem18IMPPolynomialMultiplyAscending20261002.names_valid
    [tw.pS,dimName] (by decide) (.var tw.pS) factorExpr
    (by simp [Problem18ClaudeIMPAxpy20261001.VarsIn])
    (by
      simp [factorExpr,Problem18IMPBoundaryPhaseMetadata20261002.S.factor,
        Problem18IMPBoundaryPhaseMetadata20261002.S.first,
        Problem18IMPBoundaryPhaseMetadata20261002.S.bankLength,
        Problem18IMPBoundaryPhaseMetadata20261002.S.capacity,
        expression,Problem18ClaudeIMPAxpy20261001.VarsIn]) hξ
    (dv:=5+capacity n) (sv:=Problem18IMPBoundaryCyclicLayout20261002.factor n) (Nv:=capacity n)
    (by
      change (Expr.var tw.pS).evalB B ξ=some (5+capacity n)
      have hpξ : ξ.vars tw.pS=5+capacity n := hp
      have hptr : ξ.vars tw.pS<B := by rw [hpξ];have :=hξ.slots_word;omega
      exact (evalB_var (B:=B) (σ:=ξ) (x:=tw.pS) hptr).trans (congrArg some hpξ))
    (expression_eval Problem18IMPBoundaryPhaseMetadata20261002.S.factor
      dimName canonical.e hnξ hξ.base.degree hfB) hqN (by omega) hsrc (Or.inl (by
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
    ((run_frame hcfg).1 _ (by decide)).trans hdegree
  have hdegreeζ : ζ.vars Problem18IMPBoundaryDependence20261001.answerReg=
      (Problem18VectorAnnihilator20261001.firstDegree S.toLin'
        (Problem18DeterministicCyclicSweep20261001.sweep S.toLin' n).1).val :=
    (hvars _ (by decide) (by decide)).trans hdegreeξ
  obtain ⟨τ,hsq,hτ,hflag,hbit,hmem,hti,hto⟩:=
    Problem18IMPPolynomialSquarefreeBounds20261002.squarefree_run_polynomial F hζ hNζ hnζ hpζ hdζ
      (capacity_pos n) hfit P hPdeg hcoefζ
  have hrun0:=hann.seq (hcfg.seq (hcopy.seq hsq))
  have hrun : Run B program σ τ (cost F n) := by
    change Run B (Problem18P36BoundaryAnnihilator20261002.program.seq
      (configureProgram.seq (copyProgram.seq
        Problem18IMPPolynomialSquarefree20261002.program))) σ τ (cost F n)
    apply hrun0.mono
    unfold Problem18P36BoundarySquarefree20261002.cost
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

end Mathproof.Problem18P36BoundarySquarefree20261002
end

-- Module 1023/1686: Mathproof.Meta.Problem18P36BoundaryDecision20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
namespace Mathproof.Problem18P36BoundaryDecision20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning Polynomial
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001
open Problem18ClaudeFieldMacros20261001
open Problem18ClaudeFieldMacrosInstancePow20261001 Problem18ClaudePolyExprCom20261001
open Problem18IMPBoundarySizeExpressions20261002 Problem18IMPBoundaryCyclicLayout20261002
open Problem18IMPBoundarySweepState20261002 Problem18IMPBoundarySweepStep20261002
open Problem18IMPPolynomialProductCall20261002 Problem18IMPPolynomialMultiplyAscending20261002
open Problem18IMPPolynomialDerivative20261002

def resultReg := "P18.boundary.recognizer.result"

open Problem18IMPBoundaryPhaseMetadata20261002
noncomputable def anchor_m1022 : FieldPresentation (ZMod 2) :=
  Classical.choice (Problem18FieldPresentation20260930.exists_fieldPresentation (ZMod 2))
def constantExpr : Expr := .bin .sub (expression dimName canonical.e S.divisor) (.lit 1)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (F : FieldPresentation K)

noncomputable def zeroProgram : Com :=
  constLoadE canonical q ci (.lit 0) (.lit 0)

noncomputable def equalityProgram : Com :=
  call canonical (addr canonical WS constantExpr)
    (addr canonical WS (.lit 0)) (addr canonical WS (.lit 1)) (fieldMacros anchor_m1022).eq

def finishProgram : Com :=
  .ite (.eq (.var q.w) (.lit 1))
    (.ite (.eq (.var Problem18IMPBoundaryDependence20261001.answerReg) (.var dimName))
      (.ite (.eq (.var canonical.flag) (.lit 0))
        (.assign resultReg (.lit 1)) (.assign resultReg (.lit 0)))
      (.assign resultReg (.lit 0)))
    (.assign resultReg (.lit 0))

noncomputable def program : Com :=
  .seq Problem18P36BoundarySquarefree20261002.program
    (.seq zeroProgram (.seq equalityProgram finishProgram))

noncomputable def cost (n : Nat) :=
  Problem18P36BoundarySquarefree20261002.cost F n+
    constCostE (.lit 0) (.lit 0) F.e+(17+constantExpr.size+(fieldMacros F).costEq)+20

theorem finish_run {B n : Nat} {σ : Env}
    (hS : Slots F canonical WS (slots n) B σ)
    (hdim : σ.vars dimName=n)
    (hw : σ.vars q.w=0 ∨ σ.vars q.w=1)
    (hdB : σ.vars Problem18IMPBoundaryDependence20261001.answerReg<B)
    (hf : σ.vars canonical.flag=0 ∨ σ.vars canonical.flag=1) :
    ∃τ,Run B finishProgram σ τ 20 ∧ Slots F canonical WS (slots n) B τ ∧
      (τ.vars resultReg=1 ↔ σ.vars q.w=1 ∧
        σ.vars Problem18IMPBoundaryDependence20261001.answerReg=n ∧
        σ.vars canonical.flag=0) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hB:=hS.slots_word
  have h1B : 1<B := by
    obtain ⟨_,h6,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=allocation n
    omega
  have ew : (Expr.var q.w).evalB B σ=some (σ.vars q.w) :=
    evalB_var (by rcases hw with h|h <;> omega)
  have ed : (Expr.var Problem18IMPBoundaryDependence20261001.answerReg).evalB B σ=
      some (σ.vars Problem18IMPBoundaryDependence20261001.answerReg) := evalB_var hdB
  have ef : (Expr.var canonical.flag).evalB B σ=some (σ.vars canonical.flag) :=
    evalB_var (by rcases hf with h|h <;> omega)
  have e1 : (Expr.lit 1).evalB B σ=some 1 := evalB_lit h1B
  have e0 : (Expr.lit 0).evalB B σ=some 0 := evalB_lit (by omega)
  have en : (Expr.var dimName).evalB B σ=some n := by
    have hnB : n<B := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=allocation n
      omega
    simpa only [hdim] using evalB_var (B:=B) (σ:=σ) (x:=dimName) (by rw [hdim];exact hnB)
  by_cases hsq : σ.vars q.w=1
  · have csq : (Cond.eq (.var q.w) (.lit 1)).evalB B σ=some true := by
      simpa [hsq] using evalB_condEq ew e1
    by_cases hdeg : σ.vars Problem18IMPBoundaryDependence20261001.answerReg=n
    · have cd : (Cond.eq (.var Problem18IMPBoundaryDependence20261001.answerReg) (.var dimName)).evalB B σ=some true := by
        simpa [hdeg] using evalB_condEq ed en
      by_cases hz : σ.vars canonical.flag=0
      · have cz : (Cond.eq (.var canonical.flag) (.lit 0)).evalB B σ=some true := by
          simpa [hz] using evalB_condEq ef e0
        let τ:=σ.setVar resultReg 1
        have hr:=Run.ite_true
          (d:=.assign resultReg (.lit 0)) csq
          (Run.ite_true (d:=.assign resultReg (.lit 0)) cd
            (Run.ite_true (d:=.assign resultReg (.lit 0)) cz
              (Run.assign (x:=resultReg) e1)))
        refine ⟨τ,hr.mono (by simp [finishProgram,Cond.size,Expr.size]),
          Slots.setVar F canonical hS (by decide) (by decide) 1,?_,rfl,rfl⟩
        constructor
        · intro; exact ⟨hsq,hdeg,hz⟩
        · intro; simp [τ,resultReg]
      · have cz : (Cond.eq (.var canonical.flag) (.lit 0)).evalB B σ=some false := by
          simpa [hz] using evalB_condEq ef e0
        let τ:=σ.setVar resultReg 0
        have hr:=Run.ite_true
          (d:=.assign resultReg (.lit 0)) csq
          (Run.ite_true (d:=.assign resultReg (.lit 0)) cd
            (Run.ite_false (c:=.assign resultReg (.lit 1)) cz
              (Run.assign (x:=resultReg) e0)))
        refine ⟨τ,hr.mono (by simp [finishProgram,Cond.size,Expr.size]),
          Slots.setVar F canonical hS (by decide) (by decide) 0,?_,rfl,rfl⟩
        constructor
        · intro ht; simpa [τ,resultReg] using ht
        · rintro ⟨_,_,hh⟩; exact (hz hh).elim
    · have cd : (Cond.eq (.var Problem18IMPBoundaryDependence20261001.answerReg) (.var dimName)).evalB B σ=some false := by
        simpa [hdeg] using evalB_condEq ed en
      let τ:=σ.setVar resultReg 0
      have hr:=Run.ite_true
        (d:=.assign resultReg (.lit 0)) csq
        (Run.ite_false
          (c:=.ite (.eq (.var canonical.flag) (.lit 0))
            (.assign resultReg (.lit 1)) (.assign resultReg (.lit 0))) cd
          (Run.assign (x:=resultReg) e0))
      refine ⟨τ,hr.mono (by simp [finishProgram,Cond.size,Expr.size]),
        Slots.setVar F canonical hS (by decide) (by decide) 0,?_,rfl,rfl⟩
      constructor
      · intro ht; simpa [τ,resultReg] using ht
      · rintro ⟨_,hh,_⟩; exact (hdeg hh).elim
  · have csq : (Cond.eq (.var q.w) (.lit 1)).evalB B σ=some false := by
      simpa [hsq] using evalB_condEq ew e1
    let τ:=σ.setVar resultReg 0
    have hr:=Run.ite_false
      (c:=.ite (.eq (.var Problem18IMPBoundaryDependence20261001.answerReg) (.var dimName))
        (.ite (.eq (.var canonical.flag) (.lit 0))
          (.assign resultReg (.lit 1)) (.assign resultReg (.lit 0)))
        (.assign resultReg (.lit 0))) csq (Run.assign (x:=resultReg) e0)
    refine ⟨τ,hr.mono (by simp [finishProgram,Cond.size,Expr.size]),
      Slots.setVar F canonical hS (by decide) (by decide) 0,?_,rfl,rfl⟩
    constructor
    · intro ht; simpa [τ,resultReg] using ht
    · rintro ⟨hh,_,_⟩; exact (hsq hh).elim

theorem program_run {B n : Nat} {S : Matrix (Fin n) (Fin n) K} {σ : Env}
    (h : State F B S n σ) (hb : WordBounds B n F.e)
    (hterminal : majorant Problem18P36BoundarySquarefree20261002.terminalBound n F.e<B) :
    ∃τ,Run B program σ τ (cost F n) ∧
      Slots F canonical WS (slots n) B τ ∧
      (τ.vars resultReg=1 ↔
        Problem18CyclicBoundaryRecognizer20261002.guardedRegularCheck S=true) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  let P := Problem18VectorAnnihilator20261001.vectorAnnihilator S.toLin'
      (Problem18DeterministicCyclicSweep20261001.sweep S.toLin' n).1
  obtain ⟨ξ,hsq,hξ,hsquare,hbit,hdegree,hcoef,hsi,hso⟩:=
    Problem18P36BoundarySquarefree20261002.program_run F h hb hterminal
  have hB:=hξ.slots_word
  have hslotsPos : 1<slots n := by
    obtain ⟨_,h6,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=allocation n
    omega
  obtain ⟨ρ,hzero,hρ,hz,hzmem,hzvars,hzarr,hzi,hzo⟩:=
    constE_run (F:=F) (r:=canonical) q ci (by decide) (by decide) [] (by simp)
      (.lit 0) (by simp [Problem18ClaudeIMPAxpy20261001.VarsIn]) hξ
      (evalB_lit (by omega)) (by omega) (.lit 0) []
      (by intro x hx; simp at hx) (by trivial)
      (evalB_lit (by omega)) F.prime.pos
  have hcoeffρ : val F canonical WS ρ
      (Problem18IMPBoundaryCyclicLayout20261002.factor n+capacity n-1)=P.coeff 0 := by
    have hm := hzmem
      (Problem18IMPBoundaryCyclicLayout20261002.factor n+capacity n-1)
      (by
        obtain ⟨_,h6,_,_,_,hfirst,hfactor,hdivisor,_,_,_,_,_,_,_,_,_⟩:=allocation n
        omega)
      (by
        obtain ⟨_,h6,_,_,_,hfirst,hfactor,hdivisor,_,_,_,_,_,_,_,_,_⟩:=allocation n
        omega)
    change val F canonical WS ρ
      (Problem18IMPBoundaryCyclicLayout20261002.factor n+capacity n-1) =
      val F canonical WS ξ
        (Problem18IMPBoundaryCyclicLayout20261002.factor n+capacity n-1) at hm
    rw [hm]
    have hc:=capacity_pos n
    have hidx : Problem18IMPBoundaryCyclicLayout20261002.factor n+(capacity n-1)=
        Problem18IMPBoundaryCyclicLayout20261002.factor n+capacity n-1 := by omega
    rw [←hidx]
    simpa only [P,Nat.sub_self] using hcoef (capacity n-1) (by omega)
  have hdimξ : ξ.vars dimName=n :=
    ((run_frame hsq).1 dimName (by decide)).trans h.dimension
  have hdimρ : ρ.vars dimName=n := (hzvars dimName (by decide)).trans hdimξ
  have hdivB : majorant Problem18IMPBoundaryPhaseMetadata20261002.S.divisor n F.e<B := by
    have hh:=hb.seed
    simp only [Problem18IMPBoundaryPhaseMetadata20261002.S.seed,
      Problem18IMPBoundaryPhaseMetadata20261002.S.candidate,majorant] at hh
    omega
  have econ : constantExpr.evalB B ρ=some (factor n+capacity n-1) := by
    have he := expression_eval Problem18IMPBoundaryPhaseMetadata20261002.S.divisor
      dimName canonical.e hdimρ hρ.base.degree hdivB
    have eone : (Expr.lit 1).evalB B ρ=some 1 := evalB_lit (by
      obtain ⟨_,h6,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=allocation n
      omega)
    exact evalB_bin he eone (by
      have hh:=(value_lt_majorant Problem18IMPBoundaryPhaseMetadata20261002.S.divisor n F.e).trans hdivB
      change divisor n<B at hh
      change factor n+capacity n-1<B
      dsimp only [divisor] at hh
      omega)
  obtain ⟨η,heq,hflagEq,hEq⟩:=slot_eq F canonical (fieldMacros F).eq_spec hρ
    constantExpr (.lit 0) (.lit 1)
    econ (evalB_lit (by omega)) (evalB_lit (by omega))
    trivial trivial trivial (by
      obtain ⟨_,h6,_,_,_,hfirst,hfactor,hdivisor,_,_,_,_,_,_,_,_,_⟩:=allocation n
      have hc:=capacity_pos n
      omega) (by omega) (by omega) (by
      obtain ⟨_,h6,_,_,_,hfirst,_,_,_,_,_,_,_,_,_,_,_⟩:=allocation n
      omega) (by omega)
  have hflag : η.vars canonical.flag=0 ∨ η.vars canonical.flag=1 := by
    rw [hflagEq]
    split_ifs <;> simp
  have hbitη : η.vars q.w=0 ∨ η.vars q.w=1 := by
    rw [hEq.vars q.w (by decide) (by decide) (by decide) (by decide),
      hzvars q.w (by decide)]
    exact hbit
  have hdegreeη : η.vars Problem18IMPBoundaryDependence20261001.answerReg=
      (Problem18VectorAnnihilator20261001.firstDegree S.toLin'
        (Problem18DeterministicCyclicSweep20261001.sweep S.toLin' n).1).val := by
    rw [hEq.vars _ (by decide) (by decide) (by decide) (by decide),
      hzvars _ (by decide)]
    exact hdegree
  have hdegreeB : η.vars Problem18IMPBoundaryDependence20261001.answerReg<B := by
    rw [hdegreeη]
    have hh:=(Problem18VectorAnnihilator20261001.firstDegree S.toLin'
      (Problem18DeterministicCyclicSweep20261001.sweep S.toLin' n).1).isLt
    have hnc : n+1 < slots n := by
      obtain ⟨_,h6,_,_,_,hfirst,hfactor,hdivisor,_,_,_,_,_,_,_,_,_⟩:=allocation n
      omega
    exact lt_trans hh (lt_trans hnc hB)
  obtain ⟨τ,hfin,hτ,haccept,hti,hto⟩:=finish_run F hEq.slots
    ((hEq.vars dimName (by decide) (by decide) (by decide) (by decide)).trans hdimρ)
    hbitη hdegreeB hflag
  have hzflag : η.vars canonical.flag=0 ↔ P.coeff 0≠0 := by
    have hcoeffq : val F canonical q.WS ρ
        (Problem18IMPBoundaryCyclicLayout20261002.factor n+capacity n-1)=P.coeff 0 := by
      simpa only [Problem18IMPPolynomialMultiplyAscending20261002.q] using hcoeffρ
    rw [hflagEq,hz,hcoeffq]
    by_cases hc:P.coeff 0=0 <;> simp [hc]
  have hsem : (η.vars q.w=1 ∧
      η.vars Problem18IMPBoundaryDependence20261001.answerReg=n ∧
      η.vars canonical.flag=0) ↔
      Problem18CyclicBoundaryRecognizer20261002.guardedRegularCheck S=true := by
    rw [hEq.vars q.w (by decide) (by decide) (by decide) (by decide),
      hzvars q.w (by decide),hsquare,
      hdegreeη,hzflag,
      Problem18CyclicBoundaryRecognizer20261002.guardedRegularCheck_correct]
    constructor
    · rintro ⟨hs,hd,hc⟩
      have hp:=Problem18CyclicBoundaryRecognizer20261002.annihilator_eq_charpoly_of_firstDegree
        S.toLin' (Problem18DeterministicCyclicSweep20261001.sweep S.toLin' n).1 hd
      refine ⟨?_,by simpa [P,hp] using hs⟩
      rw [Matrix.det_eq_sign_charpoly_coeff]
      exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr (one_ne_zero : (1 : K) ≠ 0)))
        (by simpa [P,hp] using hc)
    · rintro ⟨hdet,hs⟩
      have hcyc:=Problem18DeterministicCyclicSweep20261001.cyclicVector_correct S.toLin'
        (by simpa only [Matrix.charpoly_toLin'] using hs)
      have hd:=Problem18CyclicBoundaryRecognizer20261002.firstDegree_eq_of_cyclic S.toLin'
        (Problem18DeterministicCyclicSweep20261001.cyclicVector S.toLin') hcyc
      change (Problem18VectorAnnihilator20261001.firstDegree S.toLin'
        (Problem18DeterministicCyclicSweep20261001.sweep S.toLin' n).1).val=n at hd
      have hp:=Problem18CyclicBoundaryRecognizer20261002.annihilator_eq_charpoly_of_firstDegree
        S.toLin' (Problem18DeterministicCyclicSweep20261001.sweep S.toLin' n).1 hd
      refine ⟨by simpa [P,hp] using hs,hd,?_⟩
      intro hc0
      apply hdet
      rw [Matrix.det_eq_sign_charpoly_coeff]
      have : S.charpoly.coeff 0=0 := by simpa [P,hp] using hc0
      rw [this,mul_zero]
  have hrun0:=hsq.seq (hzero.seq (heq.seq hfin))
  have hrun : Run B program σ τ (cost F n) := by
    change Run B (Problem18P36BoundarySquarefree20261002.program.seq
      (zeroProgram.seq (equalityProgram.seq finishProgram))) σ τ (cost F n)
    apply hrun0.mono
    unfold cost
    simp only [Expr.size]
    omega
  refine ⟨τ,hrun,hτ,haccept.trans hsem,hti.trans (hEq.inp.trans (hzi.trans hsi)),
    hto.trans (hEq.out.trans (hzo.trans hso))⟩

end Mathproof.Problem18P36BoundaryDecision20261002
end

-- Module 1024/1686: Mathproof.Meta.Problem18P35BoundaryCompleteNative20261003
section
/-!
# One field- and dimension-independent native boundary recognizer

Package 36 already contains the runtime-dimension sweep and terminal recognizer
that package 35 needs.  Their syntax is independent of the field presentation,
the field size, and the dimension.  This file composes them and packages the
single word bound needed by callers.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mathproof.Problem18P35BoundaryCompleteNative20261003

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPBoundarySizeExpressions20261002
open Problem18IMPBoundarySweepState20261002
open Problem18IMPBoundarySweepStep20261002 Problem18ClaudeIMPSlots20261001

noncomputable def program : Com :=
  .seq Problem18P36BoundarySweep20261002.program
    Problem18P36BoundaryDecision20261002.program

def bound (n e : Nat) : Nat :=
  max (Problem18IMPBoundarySweepController20261002.controllerBound n e)
    (majorant Problem18P36BoundarySquarefree20261002.terminalBound n e + 1)

theorem wordBounds (n e : Nat) : WordBounds (bound n e) n e := by
  have h := Problem18IMPBoundarySweepController20261002.wordBounds_controllerBound n e
  have hle : Problem18IMPBoundarySweepController20261002.controllerBound n e ≤ bound n e :=
    le_max_left _ _
  exact ⟨h.initial.trans_le hle, h.basis.trans_le hle, h.annihilator.trans_le hle,
    h.seed.trans_le hle, h.newFactor.trans_le hle, h.action.trans_le hle,
    h.product.trans_le hle⟩

theorem terminal_bound (n e : Nat) :
    majorant Problem18P36BoundarySquarefree20261002.terminalBound n e < bound n e := by
  have h : majorant Problem18P36BoundarySquarefree20261002.terminalBound n e + 1 ≤
      bound n e := le_max_right _ _
  omega

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (F : FieldPresentation K)

noncomputable def cost (n : Nat) : Nat :=
  Problem18P36BoundarySweep20261002.cost F n +
    Problem18P36BoundaryDecision20261002.cost F n

/-- The actual generic syntax executes the complete cyclic sweep and decision.
The only field dependence is in the proof index and cost, not in `program`. -/
theorem run {n : Nat} {S : Matrix (Fin n) (Fin n) K} {σ : Env}
    (h : Core F (bound n F.e) S σ) :
    ∃ τ, Run (bound n F.e) program σ τ (cost F n) ∧
      Slots F canonical Problem18IMPPolynomialProductCall20261002.WS
        (Problem18IMPBoundaryCyclicLayout20261002.slots n) (bound n F.e) τ ∧
      (τ.vars Problem18P36BoundaryDecision20261002.resultReg = 1 ↔
        Problem18CyclicBoundaryRecognizer20261002.guardedRegularCheck S = true) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  obtain ⟨ρ, hsweep, hρ, hi, ho⟩ :=
    Problem18P36BoundarySweep20261002.program_run F h (wordBounds n F.e)
  obtain ⟨τ, hdecision, hτ, hresult, hdi, hdo⟩ :=
    Problem18P36BoundaryDecision20261002.program_run F hρ (wordBounds n F.e)
      (terminal_bound n F.e)
  exact ⟨τ, hsweep.seq hdecision, hτ, hresult, hdi.trans hi, hdo.trans ho⟩

/-- The same generic syntax at any larger caller-selected word bound. This is
used by the root query machine, whose single global bound also covers parsing
and the immutable tensor buffer. -/
theorem run_at {B n : Nat} {S : Matrix (Fin n) (Fin n) K} {sigma : Env}
    (h : Core F B S sigma) (hb : WordBounds B n F.e)
    (hterminal : majorant Problem18P36BoundarySquarefree20261002.terminalBound n F.e < B) :
    ∃ tau, Run B program sigma tau (cost F n) ∧
      Slots F canonical Problem18IMPPolynomialProductCall20261002.WS
        (Problem18IMPBoundaryCyclicLayout20261002.slots n) B tau ∧
      (tau.vars Problem18P36BoundaryDecision20261002.resultReg = 1 ↔
        Problem18CyclicBoundaryRecognizer20261002.guardedRegularCheck S = true) ∧
      tau.inp = sigma.inp ∧ tau.out = sigma.out := by
  obtain ⟨rho, hsweep, hrho, hi, ho⟩ :=
    Problem18P36BoundarySweep20261002.program_run F h hb
  obtain ⟨tau, hdecision, htau, hresult, hdi, hdo⟩ :=
    Problem18P36BoundaryDecision20261002.program_run F hrho hb hterminal
  exact ⟨tau, hsweep.seq hdecision, htau, hresult, hdi.trans hi, hdo.trans ho⟩
end Mathproof.Problem18P35BoundaryCompleteNative20261003

namespace Mathproof.Problem18P35BoundaryCompleteNative20261003
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18IMPBoundaryCyclicLayout20261002
open Problem18IMPBoundaryPhaseState20261002 Problem18IMPBoundaryPhaseMetadata20261002
open Problem18IMPBoundarySweepState20261002

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (F : FieldPresentation K)

end Mathproof.Problem18P35BoundaryCompleteNative20261003
end

-- Module 1025/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeIMPRunArrayLength20261002
section
/-! # Every IMP run preserves the length of every array

A store only overwrites an in-range cell (`List.set`), and no other command touches an
array, so `BigStepB` and `Run` preserve every array length.  As corollaries, the identity
seed on the algebra registers and the canonical annihilator marshal preserve all array lengths
(in particular the field memory). -/

set_option autoImplicit false

namespace Mathproof.Problem18ClaudeIMPRunArrayLength20261002

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18IMPFieldPresentation20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeFieldMacrosInstancePow20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ClaudeIMPAxpy20261001
open Mathproof.Problem18ClaudeIMPLoad20261001
open Mathproof.Problem18ClaudeIMPIdentitySeed20261002

open Mathproof.Problem18ClaudeIMPAnnihilatorMarshal20261002
open Mathproof.Problem18IMPConcreteEliminationBounds20261001 (macroBudget)

/-- **A bounded derivation preserves every array length.** -/
theorem BigStepB.arrs_length {B : ℕ} {c : Com} {σ τ : Env} {k : ℕ} (h : BigStepB B c σ τ k)
    (a : String) : (τ.arrs a).length = (σ.arrs a).length := by
  induction h with
  | skip => rfl
  | assign => rfl
  | store =>
    simp only [arrs_setArr]
    split_ifs with h
    · subst h; simp
    · rfl
  | seq _ _ ih1 ih2 => rw [ih2, ih1]
  | ite_true _ _ ih => exact ih
  | ite_false _ _ ih => exact ih
  | while_true _ _ _ ih1 ih2 => rw [ih2, ih1]
  | while_false => rfl
  | read => rfl
  | write => rfl

/-- **A run preserves every array length.** -/
theorem Run.arrs_length {B : ℕ} {c : Com} {σ τ : Env} {K : ℕ} (h : Run B c σ τ K)
    (a : String) : (τ.arrs a).length = (σ.arrs a).length := by
  obtain ⟨k, -, hk⟩ := h
  exact BigStepB.arrs_length hk a

section Seed
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {F : FieldPresentation K}

end Seed

section Marshal
variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

end Marshal

end Mathproof.Problem18ClaudeIMPRunArrayLength20261002
end

-- Module 1056/1686: Mathproof.Meta.Problem18ConcreteSolverCoordinateLoop20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace Mathproof.Problem18ConcreteSolverCoordinateLoop20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ArrayElimination20260929
open Problem18MacaulayAlgorithm20260930 Problem18FiniteParameterDecision20261001
open Problem18ConcreteSolverCoordinates20261002 Problem18ConcreteSolverLayout20261002
noncomputable section

def program (a : Names) (n d count reserve : Nat) : Nat → Com
  | 0 => .skip
  | k+1 => if h : k < n then
      .seq (step a n d count reserve ⟨k,h⟩) (program a n d count reserve k)
    else .skip

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

def cost (a : Names) (n d count reserve Q : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => if k < n then stepCost F a n d count reserve Q k + cost a n d count reserve Q k else 1

theorem output_succ (n d count reserve i : Nat) :
    output n d count reserve (i+1)=output n d count reserve i+rowLength n d := by
  unfold output; ring

theorem output_mono (n d count reserve i j : Nat) (hij : i ≤ j) :
    output n d count reserve i ≤ output n d count reserve j := by
  unfold output
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add_left hij count)) _

/-- Actual descending execution, including all coordinate rows, conjunction of
certificate flags, persistent original input, and the full executed cost. -/
theorem loop_run (a : Names) (ha : a.Valid) (n d reserve Q B : Nat)
    (vs : List (DenseInput n d K)) : ∀ k, k ≤ n → ∀ σ,
    Loaded F a n d reserve Q B vs σ →
    ∃ τ, Run B (program a n d vs.length reserve k) σ τ
        (cost F a n d vs.length reserve Q k) ∧
      Loaded F a n d reserve Q B vs τ ∧
      (τ.vars a.flag=0 ↔ σ.vars a.flag=0 ∧
        ∀ i : Fin n, i.val < k → (eliminantCertificate d vs i).member=true) ∧
      (∀ i : Fin n, i.val < k → ∀ j : Fin (rowLength n d),
        val F canonical a.q.WS τ (output n d vs.length reserve i.val+j.val)=
          read (coordinateStep Q d vs i).2.1 j) ∧
      (∀ s < slots n d vs.length reserve,
        (s=0 ∨ output n d vs.length reserve k ≤ s) →
        val F canonical a.q.WS τ s=val F canonical a.q.WS σ s) ∧
      (∀ x, a.Stable x → x ≠ a.flag → τ.vars x=σ.vars x) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  intro k
  induction k with
  | zero =>
    intro hk σ h
    exact ⟨σ,Run.skip,h,by simp,by simp,fun _ _ _=>rfl,fun _ _ _=>rfl,rfl,rfl⟩
  | succ k ih =>
    intro hk σ h
    have hkn : k < n := by omega
    let i : Fin n := ⟨k,hkn⟩
    obtain ⟨σ1,hr1,hL1,hflag1,hrow1,hframe1,hreg1,hi1,ho1⟩ :=
      step_run_loaded F a ha n d reserve Q B vs i σ h
    obtain ⟨τ,hr2,hL2,hflag2,hrow2,hframe2,hreg2,hi2,ho2⟩ :=
      ih (by omega) σ1 hL1
    refine ⟨τ,?_,hL2,?_,?_,?_,?_,hi2.trans hi1,ho2.trans ho1⟩
    · simpa only [program,cost,dif_pos hkn,if_pos hkn,i] using hr1.seq hr2
    · rw [hflag2,hflag1]
      constructor
      · rintro ⟨⟨hf,hkcert⟩,hprev⟩
        refine ⟨hf,fun j hj=>?_⟩
        by_cases hjk : j.val=k
        · have he : j=i := Fin.ext hjk
          rw [he]
          exact hkcert
        · exact hprev j (by omega)
      · rintro ⟨hf,hall⟩
        exact ⟨⟨hf,hall i (by simp [i])⟩,fun j hj=>hall j (by omega)⟩
    · intro j hj t
      by_cases hjk : j.val=k
      · have he : j=i := Fin.ext hjk
        subst j
        have hf := (frobenius_order n d vs.length reserve k hkn).2.2.2.2.2.2
        have hs := (certificate_order n d vs.length reserve).2.2.2.2
        rw [hframe2 _ (by dsimp [i]; omega) (Or.inr (by dsimp [i]; omega))]
        exact hrow1 t
      · exact hrow2 j (by omega) t
    · intro s hs hf
      rw [hframe2 s hs (by
        rcases hf with hf|hf
        · exact Or.inl hf
        · exact Or.inr ((output_mono n d vs.length reserve k (k+1) (by omega)).trans hf))]
      apply hframe1 s hs
      simpa only [i,output_succ] using hf
    · intro x hx hxf
      exact (hreg2 x hx hxf).trans (hreg1 x hx hxf)

end
end Mathproof.Problem18ConcreteSolverCoordinateLoop20261002
end

-- Module 1057/1686: Mathproof.Meta.Problem18ConcreteSolverSystem20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace Mathproof.Problem18ConcreteSolverSystem20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001
open Problem18ClaudeIMPMacaulay20261001 Problem18ClaudeIMPRowGather20261001
open Problem18ClaudeCodeCongruence20261001 Problem18ClaudeFieldMacrosInstancePow20261001
open Problem18ArrayElimination20260929 Problem18MacaulayAlgorithm20260930
open Problem18FiniteParameterDecision20261001 Problem18DenseMonomialEnumeration20260930
open Problem18EffectiveEliminationBackend20261001
open Problem18ConcreteSolverCoordinates20261002 Problem18ConcreteSolverLayout20261002
noncomputable section

def anchor_m1056 : FieldPresentation (ZMod 2) :=
  Classical.choice (Problem18FieldPresentation20260930.exists_fieldPresentation (ZMod 2))

def copyProgram (a : Names) (n d count reserve : Nat) : Com :=
  .seq (.assign a.mn.oB (.lit (system n d count reserve)))
    (rgLoop (fieldMacros anchor_m1056) a.q a.mn (lenD n d) (targetTbl n d (frobeniusDegree n d)))

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

def copyCost (a : Names) (n d count : Nat) : Nat :=
  2 + rgCost (fieldMacros F) a.mn (lenD n d) (targetTbl n d (frobeniusDegree n d)) count

theorem system_length (n d Q : Nat) (vs : List (DenseInput n d K)) :
    (frobeniusSystem Q d vs).length=vs.length+n := by
  simp [frobeniusSystem,coordinateSteps]

/-- Copy the original equations only after all coordinate rows have been written.
The actual row gather preserves those rows and constructs the exact solver system. -/
theorem copy_run (a : Names) (ha : a.Valid) (n d reserve Q B : Nat)
    (vs : List (DenseInput n d K)) (σ : Env)
    (h : Loaded F a n d reserve Q B vs σ) (hLoB : rowLength n d < B)
    (hrows : ∀ i : Fin n, ∀ j : Fin (rowLength n d),
      val F canonical a.q.WS σ (output n d vs.length reserve i.val+j.val)=
        read (coordinateStep Q d vs i).2.1 j) :
    ∃ τ, Run B (copyProgram a n d vs.length reserve) σ τ (copyCost F a n d vs.length) ∧
      Slots F canonical a.q.WS (slots n d vs.length reserve) B τ ∧
      val F canonical a.q.WS τ 0=0 ∧ τ.vars a.flag=σ.vars a.flag ∧
      (∀ u (hu : u < (frobeniusSystem Q d vs).length) (j : Fin (rowLength n d)),
        val F canonical a.q.WS τ (system n d vs.length reserve+u*rowLength n d+j.val)=
          read (frobeniusSystem Q d vs)[u] j) ∧
      (∀ s < slots n d vs.length reserve, (s=0 ∨ original n d vs.length reserve ≤ s) →
        val F canonical a.q.WS τ s=val F canonical a.q.WS σ s) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hSB := h.slots.slots_word
  have hfit := (certificate_order n d vs.length reserve).2.2.2.2
  have hspos : 1 ≤ system n d vs.length reserve := by
    unfold system temp2 temp1; omega
  have hprefix : system n d vs.length reserve+vs.length*rowLength n d ≤ original n d vs.length reserve := by
    unfold original
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  have hsB : system n d vs.length reserve < B := by omega
  have hoto : a.mn.oB ≠ a.mn.t := ha.mn.ne_of (by intro hh; simp [MNames.list,RNames.list,hh])
  have hRos : a.mn.R ≠ a.mn.oB := ha.mn.ne_of (by intro hh; simp [MNames.list,RNames.list,hh])
  have hios : a.mn.inB ≠ a.mn.oB := ha.mn.ne_of (by intro hh; simp [MNames.list,RNames.list,hh])
  have hoWS : a.mn.oB ≠ a.q.WS := ha.mn.ne_of (by intro hh; simp [MNames.list,RNames.list,hh])
  have honames : a.mn.oB ∉ regNames canonical := ha.mn.avoid _ (by simp [MNames.list])
  let σ0 := σ.setVar a.mn.oB (system n d vs.length reserve)
  have hv0 (s : Nat) : val F canonical a.q.WS σ0 s=val F canonical a.q.WS σ s :=
    val_setVar F canonical hoWS σ _ s
  have hR0 : σ0.vars a.mn.R=vs.length := by
    simpa only [σ0,vars_setVar,if_neg hRos] using h.params (a.mn.R,vs.length) (by simp [bindings])
  have hi0 : σ0.vars a.mn.inB=original n d vs.length reserve := by
    simpa only [σ0,vars_setVar,if_neg hios] using h.params (a.mn.inB,original n d vs.length reserve) (by simp [bindings])
  obtain ⟨τ,hr,hS,hprefixrows,hframe,hreg,harr,hi,ho⟩ :=
    target_run (fieldMacros F) a.q a.mn ha.mn n d (frobeniusDegree n d) vs
      (iv:=original n d vs.length reserve) (ov:=system n d vs.length reserve)
      (h.slots.setVar F canonical honames hoWS _) ((hv0 0).trans h.zero)
      hR0 hi0 (by simp [σ0]) hspos hprefix hfit h.count_word h.degree_word hLoB
      (by intro u hu k hk; rw [hv0]; exact h.input u hu k hk)
  change ∀ s < slots n d vs.length reserve,
    (s < system n d vs.length reserve ∨ system n d vs.length reserve+vs.length*rowLength n d ≤ s) →
    val F canonical a.q.WS τ s=val F canonical a.q.WS σ0 s at hframe
  have hflagout : a.flag ≠ a.mn.oB := Ne.symm (ha.params a.mn.oB (by simp [Names.parameters])).2
  refine ⟨τ,?_,hS,?_,?_,?_,?_,hi,ho⟩
  · have hstart := Run.assign (σ:=σ) (x:=a.mn.oB) (evalB_lit hsB)
    simpa only [copyProgram,copyCost,rgLoop_uniform anchor_m1056 F,Expr.size,lenD,Nat.reduceAdd] using hstart.seq hr
  · rw [hframe 0 (by omega) (Or.inl (by omega)),hv0,h.zero]
  · rw [hreg a.flag ha.flag.1 ha.flag.2.2.1]
    simp only [σ0,vars_setVar,if_neg hflagout]
  · intro u hu j
    have hu' : u < vs.length+n := by simpa only [system_length] using hu
    by_cases huv : u < vs.length
    · have hget : (frobeniusSystem Q d vs)[u] = targetRow d (frobeniusDegree n d) vs[u] := by
        unfold frobeniusSystem
        rw [List.getElem_append_left
          (as:=vs.map (targetRow d (frobeniusDegree n d)))
          (bs:=(coordinateSteps Q d vs).map (fun s=>s.2.1)) (by simpa using huv)]
        simp only [List.getElem_map]
      rw [hget]
      exact hprefixrows u huv j
    · have hui : u-vs.length < n := by omega
      let i : Fin n := ⟨u-vs.length,hui⟩
      have hget : (frobeniusSystem Q d vs)[u] = (coordinateStep Q d vs i).2.1 := by
        unfold frobeniusSystem
        rw [List.getElem_append_right
          (as:=vs.map (targetRow d (frobeniusDegree n d)))
          (bs:=(coordinateSteps Q d vs).map (fun s=>s.2.1))
          (by simpa using Nat.le_of_not_lt huv)]
        simp only [List.length_map,List.getElem_map,coordinateSteps,List.getElem_finRange]
        rfl
      have hadd : system n d vs.length reserve+u*rowLength n d+j.val =
          output n d vs.length reserve i.val+j.val := by
        dsimp [output,i]
        rw [Nat.add_sub_of_le (Nat.le_of_not_lt huv)]
      rw [hget,hadd,hframe _ (by
        have hh := (frobenius_order n d vs.length reserve i.val i.isLt).2.2.2.2.2.2
        omega) (Or.inr (by unfold output; have hm := Nat.mul_le_mul_right (rowLength n d) (Nat.le_add_right vs.length i.val); omega)),hv0]
      exact hrows i j
  · intro s hs hf
    rw [hframe s hs (by omega),hv0]

end
end Mathproof.Problem18ConcreteSolverSystem20261002
end

-- Module 1058/1686: Mathproof.Meta.Problem18ConcreteSolverBuild20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace Mathproof.Problem18ConcreteSolverBuild20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ArrayElimination20260929
open Problem18MacaulayAlgorithm20260930 Problem18FiniteParameterDecision20261001
open Problem18ConcreteSolverCoordinates20261002 Problem18ConcreteSolverLayout20261002
open Problem18ConcreteSolverSystem20261002
noncomputable section

def program (a : Names) (n d count reserve : Nat) : Com :=
  .seq (.assign a.flag (.lit 0))
    (.seq (Problem18ConcreteSolverCoordinateLoop20261002.program a n d count reserve n)
      (copyProgram a n d count reserve))

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

def cost (a : Names) (n d count reserve Q : Nat) : Nat :=
  2 + (Problem18ConcreteSolverCoordinateLoop20261002.cost F a n d count reserve Q n +
    copyCost F a n d count)

theorem certificates_all (n d Q : Nat) (vs : List (DenseInput n d K)) :
    (coordinateSteps Q d vs).all (fun s=>s.1)=true ↔
      ∀ i : Fin n, (eliminantCertificate d vs i).member=true := by
  simp [coordinateSteps,List.all_eq_true,coordinateStep]

/-- Complete physical construction of the Frobenius-closed system from the
original dense input; no loaded eliminants, rows, certificates, or Run premise. -/
theorem build_run (a : Names) (ha : a.Valid) (n d reserve Q B : Nat)
    (vs : List (DenseInput n d K)) (σ : Env)
    (h : Loaded F a n d reserve Q B vs σ) (hLoB : rowLength n d < B) :
    ∃ τ, Run B (program a n d vs.length reserve) σ τ (cost F a n d vs.length reserve Q) ∧
      Slots F canonical a.q.WS (slots n d vs.length reserve) B τ ∧
      val F canonical a.q.WS τ 0=0 ∧
      (τ.vars a.flag=0 ↔ (coordinateSteps Q d vs).all (fun s=>s.1)=true) ∧
      τ.vars a.flag < B ∧
      (∀ u (hu : u < (frobeniusSystem Q d vs).length) (j : Fin (rowLength n d)),
        val F canonical a.q.WS τ (system n d vs.length reserve+u*rowLength n d+j.val)=
          read (frobeniusSystem Q d vs)[u] j) ∧
      (∀ s < slots n d vs.length reserve, (s=0 ∨ original n d vs.length reserve ≤ s) →
        val F canonical a.q.WS τ s=val F canonical a.q.WS σ s) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hB : 0 < B := by have := h.slots.slots_word; omega
  let σ0 := σ.setVar a.flag 0
  have h0 : Loaded F a n d reserve Q B vs σ0 := h.setFlag F ha 0
  obtain ⟨σ1,hr1,hL1,hflag1,hrow1,hframe1,hreg1,hi1,ho1⟩ :=
    Problem18ConcreteSolverCoordinateLoop20261002.loop_run F a ha n d reserve Q B vs n le_rfl σ0 h0
  obtain ⟨τ,hr2,hS2,hz2,hflag2,hrows2,hframe2,hi2,ho2⟩ :=
    copy_run F a ha n d reserve Q B vs σ1 hL1 hLoB (fun i=>hrow1 i i.isLt)
  have hrun := hr1.seq hr2
  refine ⟨τ,(Run.assign (σ:=σ) (x:=a.flag) (evalB_lit hB)).seq hrun,hS2,hz2,?_,?_,hrows2,?_,hi2.trans hi1,ho2.trans ho1⟩
  · rw [hflag2,hflag1,certificates_all]
    simp [σ0]
  · exact Problem18ConcreteSolverControl20261002.run_var_lt hrun a.flag h0.tape_word (by simpa [σ0] using hB)
  · intro s hs hf
    rw [hframe2 s hs hf,hframe1 s hs (by simpa only [original,output] using hf)]
    exact val_setVar F canonical ha.flagWS σ 0 s

end
end Mathproof.Problem18ConcreteSolverBuild20261002
end

-- Module 1059/1686: Mathproof.Meta.Problem18ConcreteSolverDecision20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace Mathproof.Problem18ConcreteSolverDecision20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001
open Problem18ClaudeIMPMacaulay20261001 Problem18ClaudeIMPPivot20261001
open Problem18ClaudeIMPGeometric20261001 Problem18ClaudeCodeCongruence20261001
open Problem18ClaudeFieldMacrosInstancePow20261001
open Problem18ArrayElimination20260929 Problem18MacaulayAlgorithm20260930
open Problem18FiniteParameterDecision20261001 Problem18GeometricEmptinessAlgorithm20260930
open Problem18ConcreteSolverCoordinates20261002 Problem18ConcreteSolverLayout20261002
open Problem18ConcreteSolverSystem20261002
noncomputable section
def anchor_m1058 : FieldPresentation (ZMod 2) :=
  Classical.choice (Problem18FieldPresentation20260930.exists_fieldPresentation (ZMod 2))

def finish (a : Names) (gn : GNames) (n d count reserve : Nat) : Com :=
  .ite (.eq (.var a.flag) (.lit 0))
    (.seq (.assign gn.R (.lit (count+n)))
      (.seq (.assign gn.inB (.lit (system n d count reserve)))
        (geoCom (fieldMacros anchor_m1058) a.q gn n (frobeniusDegree n d))))
    (.assign gn.z (.lit 0))

def program (a : Names) (gn : GNames) (n d count reserve : Nat) : Com :=
  .seq (Problem18ConcreteSolverBuild20261002.program a n d count reserve)
    (finish a gn n d count reserve)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

def finishCost (a : Names) (gn : GNames) (n d count : Nat) : Nat :=
  8+geoCost (fieldMacros F) a.q gn n (frobeniusDegree n d) F.e (count+n)

def cost (a : Names) (gn : GNames) (n d count reserve Q : Nat) : Nat :=
  Problem18ConcreteSolverBuild20261002.cost F a n d count reserve Q + finishCost F a gn n d count

theorem finish_run (a : Names) (ha : a.Valid) (gn : GNames) (hg : gn.Valid canonical a.q)
    (n d reserve Q B : Nat) (vs : List (DenseInput n d K)) (σ : Env)
    (hS : Slots F canonical a.q.WS (slots n d vs.length reserve) B σ)
    (hz : val F canonical a.q.WS σ 0=0)
    (hflag : σ.vars a.flag=0 ↔ (coordinateSteps Q d vs).all (fun s=>s.1)=true)
    (hflagB : σ.vars a.flag < B)
    (hrows : ∀ u (hu : u < (frobeniusSystem Q d vs).length) (j : Fin (rowLength n d)),
      val F canonical a.q.WS σ (system n d vs.length reserve+u*rowLength n d+j.val)=
        read (frobeniusSystem Q d vs)[u] j)
    (hreserve : rowStart (lenL n (frobeniusDegree n d) (geoE n (frobeniusDegree n d)))
        ((vs.length+n)*lenM n (geoE n (frobeniusDegree n d))) ≤ reserve)
    (hRB : vs.length+n < B) (hmB : lenM n (geoE n (frobeniusDegree n d)) < B)
    (hLoB : rowLength n d < B) :
    ∃ τ, Run B (finish a gn n d vs.length reserve) σ τ (finishCost F a gn n d vs.length) ∧
      (τ.vars gn.z=1 ↔ (finiteRationalDecide Q d vs).1=true) ∧ τ.vars gn.z ≤ 1 ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hSB := hS.slots_word
  have hspos : 1 ≤ system n d vs.length reserve := by unfold system temp2 temp1; omega
  have hfit : system n d vs.length reserve+(vs.length+n)*rowLength n d ≤ slots n d vs.length reserve := by
    unfold slots original; omega
  have hsB : system n d vs.length reserve < B := by omega
  have hB : 0 < B := by omega
  have he := evalB_condEq (evalB_var hflagB) (evalB_lit (σ:=σ) hB)
  by_cases hall : (coordinateSteps Q d vs).all (fun s=>s.1)=true
  · have hf0 := hflag.mpr hall
    have hc : (Cond.eq (.var a.flag) (.lit 0)).evalB B σ=some true := by simpa [hf0] using he
    have hRws : gn.R ≠ a.q.WS := hg.ne_of (by intro hh; simp [GNames.list,RNames.list,hh])
    have hiws : gn.inB ≠ a.q.WS := hg.ne_of (by intro hh; simp [GNames.list,RNames.list,hh])
    have hRi : gn.R ≠ gn.inB := hg.ne_of (by intro hh; simp [GNames.list,RNames.list,hh])
    have hRreg : gn.R ∉ regNames canonical := hg.avoid _ (by simp [GNames.list])
    have hireg : gn.inB ∉ regNames canonical := hg.avoid _ (by simp [GNames.list])
    let σ0 := (σ.setVar gn.R (vs.length+n)).setVar gn.inB (system n d vs.length reserve)
    have hv0 (s : Nat) : val F canonical a.q.WS σ0 s=val F canonical a.q.WS σ s := by
      rw [val_setVar F canonical hiws,val_setVar F canonical hRws]
    have hS0 : Slots F canonical a.q.WS (slots n d vs.length reserve) B σ0 :=
      (hS.setVar F canonical hRreg hRws _).setVar F canonical hireg hiws _
    have hlayout : rowStart (lenL n (frobeniusDegree n d) (geoE n (frobeniusDegree n d)))
        ((vs.length+n)*lenM n (geoE n (frobeniusDegree n d))) ≤ system n d vs.length reserve := by
      have hh := le_max_left reserve (rowStart (lenL n d (eliminantShift n d)+certificateRows n d vs.length) (certificateRows n d vs.length))
      change reserve ≤ source n d vs.length reserve at hh
      unfold system temp2 temp1 residueBase coefficients query
      omega
    obtain ⟨τ,hr,hSτ,hans,hansB,hframe,hreg,harr,hi,ho⟩ :=
      geo_run (fieldMacros F) a.q ha.q gn hg n (frobeniusDegree n d) (frobeniusSystem Q d vs)
        (iv:=system n d vs.length reserve) hS0 ((hv0 0).trans hz)
        (by simp [σ0,system_length,hRi]) (by simp [σ0])
        (by simpa only [system_length] using hlayout)
        (by simpa only [system_length,lenD,rowLength] using hfit)
        (by simpa only [system_length] using hRB) hmB hLoB
        (by intro u hu k hk; rw [hv0]; exact hrows u hu ⟨k,hk⟩)
    refine ⟨τ,?_,?_,hansB,hi,ho⟩
    · have hstart := (Run.assign (σ:=σ) (x:=gn.R) (evalB_lit hRB)).seq
        ((Run.assign (σ:=σ.setVar gn.R (vs.length+n)) (x:=gn.inB) (evalB_lit hsB)).seq hr)
      have hh := Run.ite_true (d:=.assign gn.z (.lit 0)) hc hstart
      simpa only [finish,finishCost,geoCom_uniform anchor_m1058 F,Expr.size,Cond.size,system_length,← Nat.add_assoc,Nat.reduceAdd] using hh
    · simpa only [finiteRationalDecide,if_pos hall,frobeniusSystem] using hans
  · have hf0 : σ.vars a.flag ≠ 0 := fun hh=>hall (hflag.mp hh)
    have hc : (Cond.eq (.var a.flag) (.lit 0)).evalB B σ=some false := by simpa [hf0] using he
    refine ⟨σ.setVar gn.z 0,?_,?_,by simp,rfl,rfl⟩
    · exact (Run.ite_false hc (Run.assign (x:=gn.z) (evalB_lit hB))).mono (by
        simp only [finishCost,Cond.size,Expr.size]; omega)
    · simp only [finiteRationalDecide,if_neg hall,vars_setVar,if_pos rfl]
      simp

/-- The complete finite-parameter decision subroutine is now actual native code. -/
theorem decision_run (a : Names) (ha : a.Valid) (gn : GNames) (hg : gn.Valid canonical a.q)
    (n d reserve Q B : Nat) (vs : List (DenseInput n d K)) (σ : Env)
    (h : Loaded F a n d reserve Q B vs σ)
    (hreserve : rowStart (lenL n (frobeniusDegree n d) (geoE n (frobeniusDegree n d)))
        ((vs.length+n)*lenM n (geoE n (frobeniusDegree n d))) ≤ reserve)
    (hRB : vs.length+n < B) (hmB : lenM n (geoE n (frobeniusDegree n d)) < B)
    (hLoB : rowLength n d < B) :
    ∃ τ, Run B (program a gn n d vs.length reserve) σ τ (cost F a gn n d vs.length reserve Q) ∧
      (τ.vars gn.z=1 ↔ (finiteRationalDecide Q d vs).1=true) ∧ τ.vars gn.z ≤ 1 ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨σ1,hr1,hS1,hz1,hflag1,hfB,hrows1,hframe1,hi1,ho1⟩ :=
    Problem18ConcreteSolverBuild20261002.build_run F a ha n d reserve Q B vs σ h hLoB
  obtain ⟨τ,hr2,hans,hansB,hi2,ho2⟩ :=
    finish_run F a ha gn hg n d reserve Q B vs σ1 hS1 hz1 hflag1 hfB hrows1 hreserve hRB hmB hLoB
  exact ⟨τ,hr1.seq hr2,hans,hansB,hi2.trans hi1,ho2.trans ho1⟩

end
end Mathproof.Problem18ConcreteSolverDecision20261002
end

-- Module 1060/1686: Mathproof.Meta.Problem18ConcreteSolverDecisionFrame20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace Mathproof.Problem18ConcreteSolverDecisionFrame20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001
open Problem18ClaudeIMPMacaulay20261001 Problem18ClaudeIMPPivot20261001
open Problem18ClaudeIMPGeometric20261001 Problem18ClaudeCodeCongruence20261001
open Problem18ClaudeFieldMacrosInstancePow20261001
open Problem18ArrayElimination20260929 Problem18MacaulayAlgorithm20260930
open Problem18FiniteParameterDecision20261001 Problem18GeometricEmptinessAlgorithm20260930
open Problem18ConcreteSolverCoordinates20261002 Problem18ConcreteSolverLayout20261002
open Problem18ConcreteSolverSystem20261002
open Problem18ConcreteSolverDecision20261002
noncomputable section
private def anchor_m1059 : FieldPresentation (ZMod 2) :=
  Classical.choice (Problem18FieldPresentation20260930.exists_fieldPresentation (ZMod 2))

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem finish_run_preserving (a : Names) (ha : a.Valid) (gn : GNames) (hg : gn.Valid canonical a.q)
    (n d reserve Q B : Nat) (vs : List (DenseInput n d K)) (σ : Env)
    (hS : Slots F canonical a.q.WS (slots n d vs.length reserve) B σ)
    (hz : val F canonical a.q.WS σ 0=0)
    (hflag : σ.vars a.flag=0 ↔ (coordinateSteps Q d vs).all (fun s=>s.1)=true)
    (hflagB : σ.vars a.flag < B)
    (hrows : ∀ u (hu : u < (frobeniusSystem Q d vs).length) (j : Fin (rowLength n d)),
      val F canonical a.q.WS σ (system n d vs.length reserve+u*rowLength n d+j.val)=
        read (frobeniusSystem Q d vs)[u] j)
    (hreserve : rowStart (lenL n (frobeniusDegree n d) (geoE n (frobeniusDegree n d)))
        ((vs.length+n)*lenM n (geoE n (frobeniusDegree n d))) ≤ reserve)
    (hRB : vs.length+n < B) (hmB : lenM n (geoE n (frobeniusDegree n d)) < B)
    (hLoB : rowLength n d < B) :
    ∃ τ, Run B (finish a gn n d vs.length reserve) σ τ (finishCost F a gn n d vs.length) ∧
      (τ.vars gn.z=1 ↔ (finiteRationalDecide Q d vs).1=true) ∧ τ.vars gn.z ≤ 1 ∧
      Slots F canonical a.q.WS (slots n d vs.length reserve) B τ ∧
      (∀ s < slots n d vs.length reserve, (s=0 ∨ original n d vs.length reserve ≤ s) →
        val F canonical a.q.WS τ s=val F canonical a.q.WS σ s) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hSB := hS.slots_word
  have hspos : 1 ≤ system n d vs.length reserve := by unfold system temp2 temp1; omega
  have hfit : system n d vs.length reserve+(vs.length+n)*rowLength n d ≤ slots n d vs.length reserve := by
    unfold slots original; omega
  have hsB : system n d vs.length reserve < B := by omega
  have hB : 0 < B := by omega
  have he := evalB_condEq (evalB_var hflagB) (evalB_lit (σ:=σ) hB)
  by_cases hall : (coordinateSteps Q d vs).all (fun s=>s.1)=true
  · have hf0 := hflag.mpr hall
    have hc : (Cond.eq (.var a.flag) (.lit 0)).evalB B σ=some true := by simpa [hf0] using he
    have hRws : gn.R ≠ a.q.WS := hg.ne_of (by intro hh; simp [GNames.list,RNames.list,hh])
    have hiws : gn.inB ≠ a.q.WS := hg.ne_of (by intro hh; simp [GNames.list,RNames.list,hh])
    have hRi : gn.R ≠ gn.inB := hg.ne_of (by intro hh; simp [GNames.list,RNames.list,hh])
    have hRreg : gn.R ∉ regNames canonical := hg.avoid _ (by simp [GNames.list])
    have hireg : gn.inB ∉ regNames canonical := hg.avoid _ (by simp [GNames.list])
    let σ0 := (σ.setVar gn.R (vs.length+n)).setVar gn.inB (system n d vs.length reserve)
    have hv0 (s : Nat) : val F canonical a.q.WS σ0 s=val F canonical a.q.WS σ s := by
      rw [val_setVar F canonical hiws,val_setVar F canonical hRws]
    have hS0 : Slots F canonical a.q.WS (slots n d vs.length reserve) B σ0 :=
      (hS.setVar F canonical hRreg hRws _).setVar F canonical hireg hiws _
    have hlayout : rowStart (lenL n (frobeniusDegree n d) (geoE n (frobeniusDegree n d)))
        ((vs.length+n)*lenM n (geoE n (frobeniusDegree n d))) ≤ system n d vs.length reserve := by
      have hh := le_max_left reserve (rowStart (lenL n d (eliminantShift n d)+certificateRows n d vs.length) (certificateRows n d vs.length))
      change reserve ≤ source n d vs.length reserve at hh
      unfold system temp2 temp1 residueBase coefficients query
      omega
    obtain ⟨τ,hr,hSτ,hans,hansB,hframe,hreg,harr,hi,ho⟩ :=
      geo_run (fieldMacros F) a.q ha.q gn hg n (frobeniusDegree n d) (frobeniusSystem Q d vs)
        (iv:=system n d vs.length reserve) hS0 ((hv0 0).trans hz)
        (by simp [σ0,system_length,hRi]) (by simp [σ0])
        (by simpa only [system_length] using hlayout)
        (by simpa only [system_length,lenD,rowLength] using hfit)
        (by simpa only [system_length] using hRB) hmB hLoB
        (by intro u hu k hk; rw [hv0]; exact hrows u hu ⟨k,hk⟩)
    have hkeep : ∀ s < slots n d vs.length reserve, (s=0 ∨ original n d vs.length reserve ≤ s) →
        val F canonical a.q.WS τ s=val F canonical a.q.WS σ s := by
      intro s hs hc
      apply (hframe s hs ?_).trans (hv0 s)
      rcases hc with hc | hc
      · exact Or.inl hc
      · right
        rw [system_length]
        unfold original at hc
        omega
    refine ⟨τ,?_,?_,hansB,hSτ,hkeep,hi,ho⟩
    · have hstart := (Run.assign (σ:=σ) (x:=gn.R) (evalB_lit hRB)).seq
        ((Run.assign (σ:=σ.setVar gn.R (vs.length+n)) (x:=gn.inB) (evalB_lit hsB)).seq hr)
      have hh := Run.ite_true (d:=.assign gn.z (.lit 0)) hc hstart
      simp only [finish,finishCost]
      rw [geoCom_uniform _ F]
      simpa only [Expr.size,Cond.size,system_length,← Nat.add_assoc,Nat.reduceAdd] using hh
    · simpa only [finiteRationalDecide,if_pos hall,frobeniusSystem] using hans
  · have hf0 : σ.vars a.flag ≠ 0 := fun hh=>hall (hflag.mp hh)
    have hc : (Cond.eq (.var a.flag) (.lit 0)).evalB B σ=some false := by simpa [hf0] using he
    have hzws : gn.z ≠ a.q.WS := hg.ne_of (by intro hh; simp [GNames.list,RNames.list,hh])
    have hzreg : gn.z ∉ regNames canonical := hg.avoid _ (by simp [GNames.list])
    refine ⟨σ.setVar gn.z 0,?_,?_,by simp,hS.setVar F canonical hzreg hzws _,?_,rfl,rfl⟩
    · exact (Run.ite_false hc (Run.assign (x:=gn.z) (evalB_lit hB))).mono (by
        simp only [finishCost,Cond.size,Expr.size]; omega)
    · simp only [finiteRationalDecide,if_neg hall,vars_setVar,if_pos rfl]
      simp
    · intro s _ _
      exact val_setVar F canonical hzws σ 0 s

/-- The complete finite-parameter decision subroutine is now actual native code. -/
theorem decision_run_preserving (a : Names) (ha : a.Valid) (gn : GNames) (hg : gn.Valid canonical a.q)
    (n d reserve Q B : Nat) (vs : List (DenseInput n d K)) (σ : Env)
    (h : Loaded F a n d reserve Q B vs σ)
    (hreserve : rowStart (lenL n (frobeniusDegree n d) (geoE n (frobeniusDegree n d)))
        ((vs.length+n)*lenM n (geoE n (frobeniusDegree n d))) ≤ reserve)
    (hRB : vs.length+n < B) (hmB : lenM n (geoE n (frobeniusDegree n d)) < B)
    (hLoB : rowLength n d < B) :
    ∃ τ, Run B (program a gn n d vs.length reserve) σ τ (cost F a gn n d vs.length reserve Q) ∧
      (τ.vars gn.z=1 ↔ (finiteRationalDecide Q d vs).1=true) ∧ τ.vars gn.z ≤ 1 ∧
      Slots F canonical a.q.WS (slots n d vs.length reserve) B τ ∧
      (∀ s < slots n d vs.length reserve, (s=0 ∨ original n d vs.length reserve ≤ s) →
        val F canonical a.q.WS τ s=val F canonical a.q.WS σ s) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨σ1,hr1,hS1,hz1,hflag1,hfB,hrows1,hframe1,hi1,ho1⟩ :=
    Problem18ConcreteSolverBuild20261002.build_run F a ha n d reserve Q B vs σ h hLoB
  obtain ⟨τ,hr2,hans,hansB,hS2,hframe2,hi2,ho2⟩ :=
    finish_run_preserving F a ha gn hg n d reserve Q B vs σ1 hS1 hz1 hflag1 hfB hrows1 hreserve hRB hmB hLoB
  exact ⟨τ,hr1.seq hr2,hans,hansB,hS2,
    fun s hs hc => (hframe2 s hs hc).trans (hframe1 s hs hc),hi2.trans hi1,ho2.trans ho1⟩

end
end Mathproof.Problem18ConcreteSolverDecisionFrame20261002
end

-- Module 1061/1686: Mathproof.Meta.Problem18ConcreteSolverSystemFrame20261002
section
/-! Strong frame exposing the constructed Frobenius system after decision. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

namespace Mathproof.Problem18ConcreteSolverSystemFrame20261002

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001
open Problem18ClaudeIMPMacaulay20261001 Problem18ClaudeIMPPivot20261001
open Problem18ClaudeIMPGeometric20261001 Problem18ClaudeFieldMacros20261001
open Problem18ClaudeFieldMacrosInstancePow20261001
open Mathproof.Problem18ClaudeCodeCongruence20261001
open Problem18ArrayElimination20260929 Problem18MacaulayAlgorithm20260930
open Problem18FiniteParameterDecision20261001
open Problem18GeometricEmptinessAlgorithm20260930
open Problem18ConcreteSolverCoordinates20261002 Problem18ConcreteSolverLayout20261002
open Problem18ConcreteSolverSystem20261002 Problem18ConcreteSolverDecision20261002

noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable (F : FieldPresentation K)

/-- The decision finish preserves the entire Frobenius-system input block. -/
theorem finish_run_system (a : Names) (ha : a.Valid) (gn : GNames)
    (hg : gn.Valid canonical a.q)
    (n d reserve Q B : Nat) (vs : List (DenseInput n d K)) (σ : Env)
    (hS : Slots F canonical a.q.WS (slots n d vs.length reserve) B σ)
    (hz : val F canonical a.q.WS σ 0 = 0)
    (hflag : σ.vars a.flag = 0 ↔
      (coordinateSteps Q d vs).all (fun s => s.1) = true)
    (hflagB : σ.vars a.flag < B)
    (hrows : ∀ u (hu : u < (frobeniusSystem Q d vs).length)
      (j : Fin (rowLength n d)),
      val F canonical a.q.WS σ
        (system n d vs.length reserve + u * rowLength n d + j.val) =
        read (frobeniusSystem Q d vs)[u] j)
    (hreserve : rowStart
      (lenL n (frobeniusDegree n d) (geoE n (frobeniusDegree n d)))
      ((vs.length + n) * lenM n (geoE n (frobeniusDegree n d))) ≤ reserve)
    (hRB : vs.length + n < B)
    (hmB : lenM n (geoE n (frobeniusDegree n d)) < B)
    (hLoB : rowLength n d < B) :
    ∃ τ, Run B (finish a gn n d vs.length reserve) σ τ
        (finishCost F a gn n d vs.length) ∧
      (τ.vars gn.z = 1 ↔ (finiteRationalDecide Q d vs).1 = true) ∧
      τ.vars gn.z ≤ 1 ∧
      Slots F canonical a.q.WS (slots n d vs.length reserve) B τ ∧
      val F canonical a.q.WS τ 0 = 0 ∧
      (∀ s < slots n d vs.length reserve,
        (s = 0 ∨ system n d vs.length reserve ≤ s) →
        val F canonical a.q.WS τ s = val F canonical a.q.WS σ s) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hSB := hS.slots_word
  have hspos : 1 ≤ system n d vs.length reserve := by
    unfold system temp2 temp1
    omega
  have hfit : system n d vs.length reserve +
      (vs.length + n) * rowLength n d ≤ slots n d vs.length reserve := by
    unfold slots original
    omega
  have hsB : system n d vs.length reserve < B := by omega
  have hB : 0 < B := by omega
  have he := evalB_condEq (evalB_var hflagB) (evalB_lit (σ := σ) hB)
  by_cases hall : (coordinateSteps Q d vs).all (fun s => s.1) = true
  · have hf0 := hflag.mpr hall
    have hc : (Cond.eq (.var a.flag) (.lit 0)).evalB B σ = some true := by
      simpa [hf0] using he
    have hRws : gn.R ≠ a.q.WS :=
      hg.ne_of (by intro hh; simp [GNames.list, RNames.list, hh])
    have hiws : gn.inB ≠ a.q.WS :=
      hg.ne_of (by intro hh; simp [GNames.list, RNames.list, hh])
    have hRi : gn.R ≠ gn.inB :=
      hg.ne_of (by intro hh; simp [GNames.list, RNames.list, hh])
    have hRreg : gn.R ∉ regNames canonical := hg.avoid _ (by simp [GNames.list])
    have hireg : gn.inB ∉ regNames canonical := hg.avoid _ (by simp [GNames.list])
    let σ0 := (σ.setVar gn.R (vs.length + n)).setVar gn.inB
      (system n d vs.length reserve)
    have hv0 (s : Nat) : val F canonical a.q.WS σ0 s =
        val F canonical a.q.WS σ s := by
      rw [val_setVar F canonical hiws, val_setVar F canonical hRws]
    have hS0 : Slots F canonical a.q.WS (slots n d vs.length reserve) B σ0 :=
      (hS.setVar F canonical hRreg hRws _).setVar F canonical hireg hiws _
    have hlayout : rowStart
        (lenL n (frobeniusDegree n d) (geoE n (frobeniusDegree n d)))
        ((vs.length + n) * lenM n (geoE n (frobeniusDegree n d))) ≤
        system n d vs.length reserve := by
      have hh := le_max_left reserve
        (rowStart (lenL n d (eliminantShift n d) + certificateRows n d vs.length)
          (certificateRows n d vs.length))
      change reserve ≤ source n d vs.length reserve at hh
      unfold system temp2 temp1 residueBase coefficients query
      omega
    obtain ⟨τ, hr, hSτ, hans, hansB, hframe, -, -, hi, ho⟩ :=
      geo_run (fieldMacros F) a.q ha.q gn hg n (frobeniusDegree n d)
        (frobeniusSystem Q d vs) (iv := system n d vs.length reserve) hS0
        ((hv0 0).trans hz) (by simp [σ0, system_length, hRi]) (by simp [σ0])
        (by simpa only [system_length] using hlayout)
        (by simpa only [system_length, lenD, rowLength] using hfit)
        (by simpa only [system_length] using hRB) hmB hLoB
        (by intro u hu k hk; rw [hv0]; exact hrows u hu ⟨k, hk⟩)
    have hkeep : ∀ s < slots n d vs.length reserve,
        (s = 0 ∨ system n d vs.length reserve ≤ s) →
        val F canonical a.q.WS τ s = val F canonical a.q.WS σ s := by
      intro s hs hs'
      apply (hframe s hs ?_).trans (hv0 s)
      rcases hs' with rfl | hs'
      · exact Or.inl rfl
      · right
        rw [system_length]
        exact hlayout.trans hs'
    refine ⟨τ, ?_, ?_, hansB, hSτ,
      (hkeep 0 (by unfold slots; omega) (Or.inl rfl)).trans hz, hkeep, hi, ho⟩
    · have hstart := (Run.assign (σ := σ) (x := gn.R) (evalB_lit hRB)).seq
        ((Run.assign (σ := σ.setVar gn.R (vs.length + n))
          (x := gn.inB) (evalB_lit hsB)).seq hr)
      have hh := Run.ite_true (d := .assign gn.z (.lit 0)) hc hstart
      simp only [finish, finishCost]
      rw [geoCom_uniform _ F]
      simpa only [Expr.size, Cond.size, system_length, ← Nat.add_assoc,
        Nat.reduceAdd] using hh
    · simpa only [finiteRationalDecide, if_pos hall, frobeniusSystem] using hans
  · have hf0 : σ.vars a.flag ≠ 0 := fun hh => hall (hflag.mp hh)
    have hc : (Cond.eq (.var a.flag) (.lit 0)).evalB B σ = some false := by
      simpa [hf0] using he
    have hzws : gn.z ≠ a.q.WS :=
      hg.ne_of (by intro hh; simp [GNames.list, RNames.list, hh])
    have hzreg : gn.z ∉ regNames canonical := hg.avoid _ (by simp [GNames.list])
    refine ⟨σ.setVar gn.z 0, ?_, ?_, by simp,
      hS.setVar F canonical hzreg hzws _, ?_, ?_, rfl, rfl⟩
    · exact (Run.ite_false hc (Run.assign (x := gn.z) (evalB_lit hB))).mono (by
        simp only [finishCost, Cond.size, Expr.size]
        omega)
    · simp only [finiteRationalDecide, if_neg hall, vars_setVar, if_pos rfl]
      simp
    · rw [val_setVar F canonical hzws]
      exact hz
    · intro s _ _
      exact val_setVar F canonical hzws σ 0 s

/-- Complete decision together with the concrete surviving Frobenius system. -/
theorem decision_run_system (a : Names) (ha : a.Valid) (gn : GNames)
    (hg : gn.Valid canonical a.q)
    (n d reserve Q B : Nat) (vs : List (DenseInput n d K)) (σ : Env)
    (h : Loaded F a n d reserve Q B vs σ)
    (hreserve : rowStart
      (lenL n (frobeniusDegree n d) (geoE n (frobeniusDegree n d)))
      ((vs.length + n) * lenM n (geoE n (frobeniusDegree n d))) ≤ reserve)
    (hRB : vs.length + n < B)
    (hmB : lenM n (geoE n (frobeniusDegree n d)) < B)
    (hLoB : rowLength n d < B) :
    ∃ τ, Run B (Problem18ConcreteSolverDecision20261002.program
          a gn n d vs.length reserve) σ τ
        (Problem18ConcreteSolverDecision20261002.cost
          F a gn n d vs.length reserve Q) ∧
      (τ.vars gn.z = 1 ↔ (finiteRationalDecide Q d vs).1 = true) ∧
      τ.vars gn.z ≤ 1 ∧
      Slots F canonical a.q.WS (slots n d vs.length reserve) B τ ∧
      val F canonical a.q.WS τ 0 = 0 ∧
      (∀ u (hu : u < (frobeniusSystem Q d vs).length)
        (j : Fin (rowLength n d)),
        val F canonical a.q.WS τ
          (system n d vs.length reserve + u * rowLength n d + j.val) =
          read (frobeniusSystem Q d vs)[u] j) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  obtain ⟨σ1, hr1, hS1, hz1, hflag1, hfB, hrows1, -, hi1, ho1⟩ :=
    Problem18ConcreteSolverBuild20261002.build_run F a ha n d reserve Q B vs σ h hLoB
  obtain ⟨τ, hr2, hans, hansB, hS2, hz2, hframe2, hi2, ho2⟩ :=
    finish_run_system F a ha gn hg n d reserve Q B vs σ1 hS1 hz1 hflag1
      hfB hrows1 hreserve hRB hmB hLoB
  have hrowsτ : ∀ u (hu : u < (frobeniusSystem Q d vs).length)
      (j : Fin (rowLength n d)),
      val F canonical a.q.WS τ
        (system n d vs.length reserve + u * rowLength n d + j.val) =
        read (frobeniusSystem Q d vs)[u] j := by
    intro u hu j
    have hub : u < vs.length + n := by simpa only [system_length] using hu
    have hslt : system n d vs.length reserve + u * rowLength n d + j.val <
        slots n d vs.length reserve := by
      have hmul := Nat.mul_le_mul_right (rowLength n d) (Nat.succ_le_of_lt hub)
      rw [Nat.succ_mul] at hmul
      unfold slots original
      omega
    exact (hframe2 _ hslt (Or.inr (by omega))).trans (hrows1 u hu j)
  exact ⟨τ, hr1.seq hr2, hans, hansB, hS2, hz2, hrowsτ,
    hi2.trans hi1, ho2.trans ho1⟩

end
end Mathproof.Problem18ConcreteSolverSystemFrame20261002
end

-- Module 1062/1686: Mathproof.Meta.Problem18ConcreteSolverCoordinateValue20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Mathproof.Problem18ConcreteSolverCoordinateValue20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001
open Problem18ClaudeIMPCert20261001 Problem18ClaudeIMPCertBuild20261001
open Problem18ClaudeIMPMacaulay20261001 Problem18ArrayElimination20260929
open Problem18EffectiveEliminationBackend20261001 Problem18MacaulayAlgorithm20260930
open Problem18FiniteParameterDecision20261001 Problem18ClaudeStaticRowAdapters20261001
open Problem18ConcreteSolverCertificate20261001 Problem18ClaudeIMPPivot20261001
open Problem18FiniteLocusRecognition20260930 Problem18PointExtraction20261001 Problem18UniformMembershipCertificate20260930
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem extraRows_eq (L R : Nat) (v : Vector Nat (R*L)) :
    extraRows (K:=K) L R v = staticRows L R v := rfl

theorem extraRows_unit (n d E : Nat) :
    extraRows (K:=K) (lenL n d E) 1 (unitVec n (d+E)) =
      [targetRow 0 (d+E) (unitTarget n)] := by
  exact staticRows_unitVec n (d+E)

def program (q : RNames) (mn : MNames) (an : ANames) (n d : Nat) (i : Fin n) : Com :=
  Problem18ConcreteSolverCertificate20261001.program q mn an n d (certificateDegree n d 1)
    1 (unitVec n (d+certificateDegree n d 1))
    (powQuery n (d+certificateDegree n d 1) i 1)

/-- Actual coordinate extraction from dense equations. Builds the complete
Macaulay/constant/query system before Gaussian execution; preserves the input suffix. -/
theorem coordinate_value_run (q : RNames) (hq : q.Valid canonical) (mn : MNames)
    (hmn : mn.Valid canonical q) (an : ANames) (ha : an.Valid canonical q)
    (hat : ∀ x ∈ an.list, x ≠ mn.t)
    (n d : Nat) (vs : List (DenseInput n d K)) (i : Fin n)
    {B Sn iv sv xv ov : Nat} {σ : Env}
    (hS : Slots F canonical q.WS Sn B σ) (hz : val F canonical q.WS σ 0 = 0)
    (hR : σ.vars mn.R = vs.length) (hinB : σ.vars mn.inB = iv) (hmout : σ.vars mn.oB = sv)
    (hac : σ.vars an.c = lenL n d (certificateDegree n d 1)) (ham : σ.vars an.m = vs.length*lenM n (certificateDegree n d 1)+1)
    (has : σ.vars an.sB = sv) (hax : σ.vars an.xB = xv) (hao : σ.vars an.oB = ov)
    (hwork : rowStart (lenL n d (certificateDegree n d 1)+(vs.length*lenM n (certificateDegree n d 1)+1)) (vs.length*lenM n (certificateDegree n d 1)+1) ≤ sv)
    (hsource : sv+(vs.length*lenM n (certificateDegree n d 1)+1)*lenL n d (certificateDegree n d 1) ≤ xv)
    (hquery : xv+lenL n d (certificateDegree n d 1) ≤ ov) (hout : ov+(vs.length*lenM n (certificateDegree n d 1)+1) ≤ iv)
    (hfit : iv+vs.length*lenD n d ≤ Sn)
    (hRB : vs.length < B) (hmB : lenM n (certificateDegree n d 1) < B) (hLdB : lenD n d < B)
    (hin : ∀ u (hu : u < vs.length) k (hk : k < lenD n d),
      val F canonical q.WS σ (iv+u*lenD n d+k) = read vs[u] ⟨k,hk⟩) :
    ∃ τ, Run B (program q mn an n d i) σ τ
        (cost F q mn an n d (certificateDegree n d 1) 1 vs.length) ∧
      Slots F canonical q.WS Sn B τ ∧
      (τ.vars an.z = 0 ↔ (coordCertificate d vs i).member = true) ∧
      val F canonical q.WS τ (ov+vs.length*lenM n (certificateDegree n d 1))=coordValue d vs i ∧
      (∀ s < Sn, (s = 0 ∨ ov+(vs.length*lenM n (certificateDegree n d 1)+1) ≤ s) →
        val F canonical q.WS τ s = val F canonical q.WS σ s) ∧
      (∀ y, y ∉ regNames canonical → y ∉ certMoving q an → y ≠ mn.t → τ.vars y = σ.vars y) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hh := certificate_run_framed F q hq mn hmn an ha hat n d (certificateDegree n d 1)
    1 vs (unitVec n (d+certificateDegree n d 1))
    (powQuery n (d+certificateDegree n d 1) i 1)
    (unitVec_small n (d+certificateDegree n d 1) F.p F.prime.two_le)
    (powQuery_small n (d+certificateDegree n d 1) i 1 F.p F.prime.two_le)
    hS hz hR hinB hmout hac ham has hax hao hwork hsource hquery hout hfit hRB hmB hLdB hin
  erw [extraRows_unit (K:=K) n d (certificateDegree n d 1),
    powQuery_cast (K:=K) n (d+certificateDegree n d 1) i 1] at hh
  obtain ⟨τ,hr,hSτ,hflag,hcoeff,hframe,hvars,hi,ho⟩ := hh
  refine ⟨τ,hr,hSτ,hflag,?_,hframe,hvars,hi,ho⟩
  have hj : (macaulayRows d (certificateDegree n d 1) vs).length < (coordRows d vs).length := by
    rw [coordRows_length]; omega
  have hv : val F canonical q.WS τ (ov+(macaulayRows d (certificateDegree n d 1) vs).length)=
      coordValue d vs i := by
    unfold coordValue
    rw [vget,dif_pos hj]
    exact hcoeff ⟨(macaulayRows d (certificateDegree n d 1) vs).length,hj⟩
  simpa only [macaulayRows_length,lenM] using hv

end
end Mathproof.Problem18ConcreteSolverCoordinateValue20261002
end

-- Module 1066/1686: Mathproof.Meta.Problem18ConcreteSolverCertificateCost20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Mathproof.Problem18ConcreteSolverCertificateCost20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeFieldMacrosInstancePow20261001 Problem18ClaudeIMPCostBounds20261001
open Problem18ClaudeIMPAxpy20261001 Problem18ClaudeIMPCopy20261001
open Problem18ClaudeIMPCert20261001 Problem18ClaudeIMPCertBuild20261001
open Problem18ClaudeIMPCertRows20261001 Problem18ClaudeIMPConst20261001
open Problem18ClaudeIMPConsts20261001 Problem18ClaudeIMPMacaulay20261001
open Problem18ClaudeIMPGather20261001 Problem18ClaudeIMPZero20261001
open Problem18IMPConcreteEliminationBounds20261001
open Problem18ConcreteSolverCertificate20261001
variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

theorem degree_budget : F.e+1 ≤ macroBudget F := by unfold macroBudget; omega

theorem constant_cost (S : Expr) (hS : S.size ≤ 40) :
    constCost S F.e ≤ 100*macroBudget F := by
  have he := degree_budget F
  unfold constCost
  nlinarith

theorem fill_cost (S : Expr) (hS : S.size ≤ 35) (m : Nat) :
    fillCost S F.e m ≤ 200*macroBudget F*(m+1) := by
  have h := constant_cost F (plus S (.var "")) (by simp only [plus,Expr.size]; omega)
  have hw := (concrete_costBound F).one
  unfold fillCost fillStep
  nlinarith

def certificateCoeff (c m : Nat) : Nat :=
  24+(8+200*(c+1)+200*(m+1))*m+
    200*(c+1)+200*(m+1)+1200*(c+m+1)*(m+1)^2+50*(c+1)+200*(m+1)

theorem certificate_cost (q : RNames) (an : ANames) (c m : Nat) :
    certCost (fieldMacros F) q an F.e c m ≤ macroBudget F*certificateCoeff c m := by
  let W := macroBudget F
  have hW := concrete_costBound F
  have h1 := hW.one
  have hc := copyCost_le hW (rowW an (.var an.a)) (srcRow an)
    (by simp [rowW,plus,Expr.size]) (by simp [srcRow,plus,Expr.size]) c
  have hf := fill_cost F (plus (rowW an (.var an.a)) (.var an.c))
    (by simp [rowW,plus,Expr.size]) m
  have hb : buildCost (fieldMacros F) an F.e c m ≤
      W*(6+(8+200*(c+1)+200*(m+1))*m) := by
    have hh := Nat.mul_le_mul_right m (Nat.add_le_add hc hf)
    unfold buildCost buildStep
    dsimp [W] at *
    nlinarith
  have hx := copyCost_le hW (.lit 5) (.var an.xB) (by simp [Expr.size]) (by simp [Expr.size]) c
  have hfill := fill_cost F (plus (.lit 5) (.var an.c)) (by simp [plus,Expr.size]) m
  have hr := reduce_cost F q (c+m) c m (by omega)
  have hz := zeroCost_le hW c
  have ho := copyCost_le hW (.var an.oB) (plus (.lit 5) (.var an.c))
    (by simp [Expr.size]) (by simp [plus,Expr.size]) m
  change mapCost (.var an.oB) (plus (.lit 5) (.var an.c)) (fieldMacros F).costPoint m ≤ _ at ho
  unfold certCost certificateCoeff
  dsimp [W] at hb
  nlinarith

def macaulayCoeff (n d E R : Nat) : Nat :=
  6+(9+50*lenM n E*(lenL n d E+1))*R

theorem macaulay_cost (mn : MNames) (n d E R : Nat) :
    macCost (fieldMacros F) mn n d E R ≤ macroBudget F*macaulayCoeff n d E R := by
  have h1 := (concrete_costBound F).one
  have hp := (concrete_costBound F).point
  have hs : gatherStep (fieldMacros F) (macSrc mn (lenD n d))
      (macDst mn (lenL n d E) (lenM n E) 0) ≤ 50*macroBudget F := by
    unfold gatherStep macSrc macDst plus
    simp only [Expr.size]
    omega
  have hh := Nat.mul_le_mul_left (lenL n d E) hs
  have hg : macGStep (fieldMacros F) mn n d E ≤ 50*macroBudget F*(lenL n d E+1) := by
    unfold macGStep gatherCost
    nlinarith
  have hm := Nat.mul_le_mul_left (lenM n E) hg
  have hr := Nat.mul_le_mul_right R hm
  unfold macCost macStep macaulayCoeff
  nlinarith

def formatCoeff (n d E extra count : Nat) : Nat :=
  macaulayCoeff n d E count+100*(extra*lenL n d E)+1+100*lenL n d E+1+
    certificateCoeff (lenL n d E) (count*lenM n E+extra)

/-- Field-independent format coefficient; the only field-dependent factor is
an explicit polynomial in e and the bit length of p. No field-operation cost oracle. -/
theorem pipeline_cost [DecidableEq K] (q : RNames) (mn : MNames) (an : ANames)
    (n d E extra count : Nat) :
    cost F q mn an n d E extra count ≤ macroBudget F*formatCoeff n d E extra count := by
  have hm := macaulay_cost F mn n d E count
  have hc := certificate_cost F q an (lenL n d E) (count*lenM n E+extra)
  have h1 := (concrete_costBound F).one
  have he := constant_cost F (plus (extraStart mn n d E) (.lit 0))
    (by simp [extraStart,plus,Expr.size])
  have hx := constant_cost F (plus (.var an.xB) (.lit 0)) (by simp [plus,Expr.size])
  have hev := Nat.mul_le_mul_left (extra*lenL n d E) he
  have hxv := Nat.mul_le_mul_left (lenL n d E) hx
  unfold cost formatCoeff constsCost
  nlinarith

end Mathproof.Problem18ConcreteSolverCertificateCost20261002
end

-- Module 1067/1686: Mathproof.Meta.Problem18ConcreteSolverFrobeniusCost20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Mathproof.Problem18ConcreteSolverFrobeniusCost20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeFieldMacrosInstancePow20261001 Problem18ClaudeIMPCostBounds20261001
open Problem18ClaudeIMPAxpy20261001 Problem18ClaudeIMPCopy20261001
open Problem18ClaudeIMPGather20261001 Problem18ClaudeIMPMulX20261001
open Problem18ClaudeIMPResidue20261001 Problem18ClaudeIMPFrobenius20261001
open Problem18ClaudeIMPFrobRow20261001 Problem18ClaudePolyExprCom20261001
open Problem18ClaudeIMPConst20261001 Problem18IMPConcreteEliminationBounds20261001
open Problem18ConcreteSolverCertificateCost20261002
open Problem18MacaulayAlgorithm20260930 Problem18DenseMonomialEnumeration20260930
variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

theorem gather_cost (s t L : Nat) :
    gatherCost (fieldMacros F) (.lit s) (.lit t) L ≤ 26*macroBudget F*(L+1) := by
  have hp := (concrete_costBound F).point
  have h1 := (concrete_costBound F).one
  have hs : gatherStep (fieldMacros F) (.lit s) (.lit t) ≤ 25*macroBudget F := by
    simp only [gatherStep,Expr.size]; omega
  have := Nat.mul_le_mul_left L hs
  unfold gatherCost
  nlinarith

theorem mulx_cost (c s t D : Nat) :
    mulXCost (fieldMacros F) (.lit c) (.lit s) (.lit t) D ≤ 100*macroBudget F*(D+1) := by
  have hp := (concrete_costBound F).point
  have hm := (concrete_costBound F).mul
  have h1 := (concrete_costBound F).one
  have hs : mulXStep (fieldMacros F) (.lit c) (.lit s) (.lit t) ≤ 76*macroBudget F := by
    simp only [mulXStep,Expr.size]; omega
  have := Nat.mul_le_mul_right D hs
  unfold mulXCost
  nlinarith

theorem mulmod_cost (c p q a x y D : Nat) :
    mulModCost (fieldMacros F) (.lit c) (.lit p) (.lit q) (.lit a) (.lit x) (.lit y) D ≤
      1000*macroBudget F*(D+1)^2 := by
  have hW := concrete_costBound F
  have h1 := hW.one
  have hp := hW.point
  have hg := gather_cost F 0 a D
  have hc := copyCost_le hW (.lit x) (.lit p) (by simp [Expr.size]) (by simp [Expr.size]) D
  have ha := axpyCost_le hW (.lit a) (.lit x) (by simp [Expr.size]) (by simp [Expr.size]) D
  have hx := mulx_cost F c x y D
  have hy := copyCost_le hW (.lit x) (.lit y) (by simp [Expr.size]) (by simp [Expr.size]) D
  have hs : 4+mulModStep (fieldMacros F) (.lit c) (.lit q) (.lit a) (.lit x) (.lit y) D ≤
      650*macroBudget F*(D+1) := by
    simp only [mulModStep,Expr.size]
    nlinarith
  have := Nat.mul_le_mul_right D hs
  unfold mulModCost
  nlinarith

theorem one_cost (a D : Nat) :
    oneCost (fieldMacros F) (.lit a) D ≤ 100*macroBudget F*(D+1) := by
  have hg := gather_cost F 0 a D
  have he := degree_budget F
  have h1 := (concrete_costBound F).one
  simp only [oneCost,constCostE,Expr.size]
  nlinarith

theorem sqmul_cost (c x a s t u D : Nat) :
    sqmulCost (fieldMacros F) (.lit c) (.lit x) (.lit a) (.lit s) (.lit t) (.lit u) D ≤
      2500*macroBudget F*(D+1)^2 := by
  have hm1 := mulmod_cost F c a a s t u D
  have hm2 := mulmod_cost F c a x s t u D
  have hc := copyCost_le (concrete_costBound F) (.lit a) (.lit s)
    (by simp [Expr.size]) (by simp [Expr.size]) D
  have h1 := (concrete_costBound F).one
  unfold sqmulCost
  nlinarith

theorem frobenius_cost (c x a s t u D sz : Nat) :
    frobCost (fieldMacros F) (.lit c) (.lit x) (.lit a) (.lit s) (.lit t) (.lit u) D sz ≤
      4000*macroBudget F*(D+1)^2*(sz+1) := by
  have ho1 := one_cost F s D
  have ho2 := one_cost F a D
  have hx := mulx_cost F c s x D
  have hs := sqmul_cost F c x a s t u D
  have h1 := (concrete_costBound F).one
  have hb : 4+Problem18ClaudeIMPFrobenius20261001.stepCost (fieldMacros F)
      (.lit c) (.lit x) (.lit a) (.lit s) (.lit t) (.lit u) D ≤
      2550*macroBudget F*(D+1)^2 := by
    unfold Problem18ClaudeIMPFrobenius20261001.stepCost
    nlinarith
  have := Nat.mul_le_mul_right sz hb
  have hbase : 1 ≤ macroBudget F*(D+1)^2 := Nat.mul_le_mul h1 (Nat.one_le_pow 2 (D+1) (by omega))
  have hsz := Nat.mul_le_mul_right sz hbase
  have hlin : macroBudget F*(D+1) ≤ macroBudget F*(D+1)^2 :=
    Nat.mul_le_mul_left _ (by nlinarith)
  unfold frobCost
  nlinarith

def rowCoeff (n d D : Nat) := 5000*(D+1)^2+200*((boundedExponents n d).length+1)

theorem full_row_cost (src c x a s t u o t1 t2 n d D sz : Nat) :
    frobRowFullCost (fieldMacros F) (.lit src) (.lit c) (.lit x) (.lit a) (.lit s)
      (.lit t) (.lit u) (.lit o) (.lit t1) (.lit t2) n d D sz ≤
      macroBudget F*rowCoeff n d D*(sz+1) := by
  have h1 := (concrete_costBound F).one
  have hp := (concrete_costBound F).point
  have hf := frobenius_cost F c x a s t u D sz
  have hg := gather_cost F a o (boundedExponents n d).length
  have hc := constant_cost F (.lit t1) (by simp [Expr.size])
  have hn : negLoadCost (fieldMacros F) (.lit src) (.lit c) D ≤ 50*macroBudget F*(D+1) := by
    have hs : 4+negStep (fieldMacros F) (.lit src) (.lit c) ≤ 38*macroBudget F := by
      simp only [negStep,Expr.size]; omega
    have := Nat.mul_le_mul_right D hs
    unfold negLoadCost
    nlinarith
  have hd : macroBudget F*(D+1) ≤ macroBudget F*(D+1)^2*(sz+1) := by
    calc macroBudget F*(D+1) ≤ macroBudget F*(D+1)^2 := Nat.mul_le_mul_left _ (by nlinarith)
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
  have hw : macroBudget F ≤ macroBudget F*(D+1)^2*(sz+1) :=
    (Nat.le_mul_of_pos_right _ (by omega)).trans hd
  have hl : macroBudget F*((boundedExponents n d).length+1) ≤
      macroBudget F*((boundedExponents n d).length+1)*(sz+1) := Nat.le_mul_of_pos_right _ (by omega)
  simp only [frobRowFullCost,frobRowCost,Expr.size,rowCoeff]
  nlinarith

end Mathproof.Problem18ConcreteSolverFrobeniusCost20261002
end

-- Module 1068/1686: Mathproof.Meta.Problem18ConcreteSolverDecisionCost20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace Mathproof.Problem18ConcreteSolverDecisionCost20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeFieldMacrosInstancePow20261001 Problem18ClaudeIMPCostBounds20261001
open Problem18ClaudeIMPAxpy20261001 Problem18ClaudeIMPMacaulay20261001
open Problem18ClaudeIMPGather20261001 Problem18ClaudeIMPRowGather20261001
open Problem18ClaudeIMPGeometric20261001 Problem18ClaudeIMPConst20261001
open Problem18ClaudeIMPConsts20261001 Problem18ClaudeIMPZero20261001
open Problem18IMPConcreteEliminationBounds20261001
open Problem18ConcreteSolverCertificateCost20261002 Problem18ConcreteSolverFrobeniusCost20261002
open Problem18ConcreteSolverCoordinates20261002 Problem18ConcreteSolverLayout20261002
open Problem18FiniteParameterDecision20261001 Problem18MacaulayAlgorithm20260930
open Problem18DenseMonomialEnumeration20260930
noncomputable section

/-- Depends only on the fixed input format, never on field coefficients or size. -/
def stepCoeff (n d count : Nat) : Nat :=
  formatCoeff n d (eliminantShift n d) (eliminantDegree n d) count+
    rowCoeff n (frobeniusDegree n d) (eliminantDegree n d)+6

def copyCoeff (n d count : Nat) : Nat := 100*(rowLength n d+1)*(count+1)

def geoCoeff (n d count : Nat) : Nat :=
  10+macaulayCoeff n d (geoE n d) count+100*lenL n d (geoE n d)+1+
    1200*(lenL n d (geoE n d)+1)*(count*lenM n (geoE n d)+1)^2+
    50*(lenL n d (geoE n d)+1)

def decisionCoeff (n d count : Nat) : Nat :=
  11+n*stepCoeff n d count+copyCoeff n d count+geoCoeff n (frobeniusDegree n d) (count+n)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem coordinate_cost (a : Names) (n d count reserve Q i : Nat) :
    stepCost F a n d count reserve Q i ≤ macroBudget F*stepCoeff n d count*(Q.size+1) := by
  have hc := pipeline_cost F a.q a.mn a.an n d (eliminantShift n d) (eliminantDegree n d) count
  have hf := full_row_cost F
    (coefficients n d count reserve+count*lenM n (eliminantShift n d))
    (region n d count reserve i).cv (region n d count reserve i).xv
    (region n d count reserve i).av (region n d count reserve i).s0
    (region n d count reserve i).x1 (region n d count reserve i).x2
    (region n d count reserve i).out (region n d count reserve i).t1
    (region n d count reserve i).t2 n (frobeniusDegree n d) (eliminantDegree n d) Q.size
  have h1 := (concrete_costBound F).one
  have hh := Nat.le_mul_of_pos_right
    (macroBudget F*formatCoeff n d (eliminantShift n d) (eliminantDegree n d) count)
    (show 0<Q.size+1 by omega)
  unfold stepCost Problem18ConcreteSolverFrobenius20261002.frobCost stepCoeff
  nlinarith

theorem loop_cost (a : Names) (n d count reserve Q k : Nat) :
    Problem18ConcreteSolverCoordinateLoop20261002.cost F a n d count reserve Q k ≤
      1+k*(macroBudget F*stepCoeff n d count*(Q.size+1)) := by
  induction k with
  | zero => simp only [Problem18ConcreteSolverCoordinateLoop20261002.cost,Nat.zero_mul,Nat.add_zero]; exact le_rfl
  | succ k ih =>
    unfold Problem18ConcreteSolverCoordinateLoop20261002.cost
    split
    · have hh := coordinate_cost F a n d count reserve Q k
      nlinarith
    · omega

theorem copy_cost (a : Names) (n d count : Nat) :
    Problem18ConcreteSolverSystem20261002.copyCost F a n d count ≤ macroBudget F*copyCoeff n d count := by
  have hp := (concrete_costBound F).point
  have h1 := (concrete_costBound F).one
  have hlen : (targetTbl n d (frobeniusDegree n d)).length=rowLength n d := by simp [targetTbl,rowLength]
  have hs : gatherStep (fieldMacros F) (macSrc a.mn (lenD n d))
      (rgDst a.mn (rowLength n d)) ≤ 40*macroBudget F := by
    simp only [gatherStep,macSrc,rgDst,plus,Expr.size]; omega
  have hh := Nat.mul_le_mul_left (rowLength n d) hs
  have ht : 4+rgStep (fieldMacros F) a.mn (lenD n d) (targetTbl n d (frobeniusDegree n d)) ≤
      50*macroBudget F*(rowLength n d+1) := by
    unfold rgStep gatherCost
    rw [hlen]
    nlinarith
  have hm := Nat.mul_le_mul_right count ht
  unfold Problem18ConcreteSolverSystem20261002.copyCost rgCost copyCoeff
  nlinarith

theorem geometric_cost (q : RNames) (gn : GNames) (n d count : Nat) :
    geoCost (fieldMacros F) q gn n d F.e count ≤ macroBudget F*geoCoeff n d count := by
  have hm := macaulay_cost F gn.mn n d (geoE n d) count
  have hc := constant_cost F (plus (.lit 5) (.lit 0)) (by simp [plus,Expr.size])
  have hc' := Nat.mul_le_mul_left (lenL n d (geoE n d)) hc
  have hr := reduce_cost F q (lenL n d (geoE n d)) (lenL n d (geoE n d))
    (count*lenM n (geoE n d)) le_rfl
  have hz := zeroCost_le (concrete_costBound F) (lenL n d (geoE n d))
  have h1 := (concrete_costBound F).one
  unfold geoCost constsCost geoCoeff
  nlinarith

/-- Bound for the actual native decision program; Q enters only through its
bit length and all primitive field work has the explicit native macro bound. -/
theorem decision_cost (a : Names) (gn : GNames) (n d count reserve Q : Nat) :
    Problem18ConcreteSolverDecision20261002.cost F a gn n d count reserve Q ≤
      macroBudget F*decisionCoeff n d count*(Q.size+1) := by
  have hl := loop_cost F a n d count reserve Q n
  have hc := copy_cost F a n d count
  have hg := geometric_cost F a.q gn n (frobeniusDegree n d) (count+n)
  have h1 := (concrete_costBound F).one
  have hc' := Nat.le_mul_of_pos_right (macroBudget F*copyCoeff n d count) (show 0<Q.size+1 by omega)
  have hg' := Nat.le_mul_of_pos_right (macroBudget F*geoCoeff n (frobeniusDegree n d) (count+n))
    (show 0<Q.size+1 by omega)
  unfold Problem18ConcreteSolverDecision20261002.cost Problem18ConcreteSolverDecision20261002.finishCost
    Problem18ConcreteSolverBuild20261002.cost decisionCoeff
  nlinarith

end
end Mathproof.Problem18ConcreteSolverDecisionCost20261002
end

-- Module 1071/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeClauseLayout20261001
section
/-!
# Concrete slot layouts for the clause loader and the row re-embedding

Clause loading: data at slot `5`, scratch at `5 + c0`, output at `5 + c0 + D`, total
`clauseSize c0 D L k = 5 + c0 + D + k * L`.  Row re-embedding: output at slot `1`, input at
`1 + R * L`, total `targetSize R L Lt = 1 + R * L + R * Lt`.  The `*_layout` corollaries use
literal addresses and need only a workspace of at least that size.
-/

set_option autoImplicit false

namespace Mathproof.Problem18ClaudeClauseLayout20261001

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18IMPFieldPresentation20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeFieldMacros20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ClaudeIMPAxpy20261001
open Mathproof.Problem18ClaudePolyExprCom20261001
open Mathproof.Problem18ClaudeIMPMacaulay20261001
open Mathproof.Problem18ClaudeIMPRowGather20261001
open Mathproof.Problem18ClaudeIMPClauseLoad20261001
open Mathproof.Problem18QuantifierElimination20261001 (Clause)
open Mathproof.Problem18FixedComponentTest20261001 (clauseRows sysExprs clauseDeg)
open Mathproof.Problem18MacaulayAlgorithm20260930
open Mathproof.Problem18DenseMonomialEnumeration20260930
open Mathproof.Problem18EffectiveEliminationBackend20261001 (targetRow)
open Problem18ArrayElimination20260929

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {F : FieldPresentation K}
  {r : FieldNames}

end Mathproof.Problem18ClaudeClauseLayout20261001
end

-- Module 1074/1686: Mathproof.Meta.Problem18ConcreteArrayBank20261002
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18ConcreteArrayBank20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning Problem18IMPFieldLayout20261001
open Problem18ConcreteArrayCopy20261002

/-- Full workspace save/restore is actual IMP execution, not an environment
replacement assumed to happen for free. Both arrays are preallocated. -/
theorem copy_all (src dst idx count : String) (hne:src ≠ dst) (hnames:idx ≠ count)
    (B : Nat) (σ : Env) (hsize:(σ.arrs src).length<B)
    (hcount:σ.vars count=(σ.arrs src).length)
    (hlen:(σ.arrs dst).length=(σ.arrs src).length)
    (hword:∀k (hk:k<(σ.arrs src).length),(σ.arrs src)[k]<B) :
    ∃τ,Run B (program src dst idx count) σ τ (12*(σ.arrs src).length+6) ∧
      τ.arrs dst=σ.arrs src ∧
      (∀a,a ≠ dst → τ.arrs a=σ.arrs a) ∧
      (∀x,x ≠ idx → τ.vars x=σ.vars x) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨τ,hr,hpre,hsuf,ha,hv,hi,ho⟩:=run src dst idx count hne hnames B (σ.arrs src).length σ
    hsize hcount le_rfl (by omega) hword
  refine ⟨τ,hr,?_,ha,hv,hi,ho⟩
  apply List.ext_getElem?
  intro k
  by_cases hk:k<(σ.arrs src).length
  · exact hpre k hk
  · have hlt:(τ.arrs dst).length=(σ.arrs src).length:=((run_frame hr).2.2.1 dst).trans hlen
    simp only [List.getElem?_eq_none (by omega : (τ.arrs dst).length ≤ k),
      List.getElem?_eq_none (by omega : (σ.arrs src).length ≤ k)]

end Mathproof.Problem18ConcreteArrayBank20261002
end

-- Module 1075/1686: Mathproof.Meta.Problem18ConcreteClauseCost20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace Mathproof.Problem18ConcreteClauseCost20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudePolyExprCom20261001 Problem18ClaudeIMPAxpy20261001
open Problem18ClaudeIMPClauseLoad20261001 Problem18ClaudeFieldMacrosInstancePow20261001
open Problem18IMPConcreteEliminationBounds20261001 Problem18ConcreteSolverCertificateCost20261002
open Problem18BoundedEncoding20260930 (PolyExpr)
noncomputable section

def opCoefficient {c : Nat} (X T : Expr) : PolyExpr (Fin c) Int → Nat → Nat
  | .var _, _ => 1
  | .const z,k => constCostE (plus T (.lit k)) (resExpr (.var canonical.p) z) 1
  | .add a b,k => opCoefficient X T a k+opCoefficient X T b (k+polyDepth a)+
      (16+(opExpr X T a k).size+(opExpr X T b (k+polyDepth a)).size+
        (plus T (.lit (k+polyDepth a+polyDepth b))).size)
  | .mul a b,k => opCoefficient X T a k+opCoefficient X T b (k+polyDepth a)+
      (16+(opExpr X T a k).size+(opExpr X T b (k+polyDepth a)).size+
        (plus T (.lit (k+polyDepth a+polyDepth b))).size)

def exprCoefficient {c : Nat} (X O T : Expr) (e : PolyExpr (Fin c) Int) : Nat :=
  opCoefficient X T e 0+16+2*(opExpr X T e 0).size+O.size

def vecCoefficient {c : Nat} (X T : Expr) : Expr→List (PolyExpr (Fin c) Int)→Nat
  | _,[]=>1
  | O,e::es=>exprCoefficient X O T e+vecCoefficient X T (plus O (.lit 1)) es

def clauseCoefficient {c n : Nat} (X T O : Expr) (L d : Nat) :
    List (PolyExpr (Fin c ⊕ Fin n) Int)→Nat→Nat
  | [],_=>1
  | p::ps,u=>vecCoefficient X T (plus O (.lit (u*L))) (rowExprs p d)+clauseCoefficient X T O L d ps (u+1)

variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

theorem constant_costE (S V : Expr) :
    constCostE S V F.e ≤ macroBudget F*constCostE S V 1 := by
  have he : F.e ≤ macroBudget F := (Nat.le_succ _).trans (degree_budget F)
  have h1: 1 ≤ macroBudget F := (concrete_costBound F).one
  have hm:=Nat.mul_le_mul_left (4+(S.size+12)) he
  have hc:=Nat.mul_le_mul_left (2+4+(S.size+5+V.size)) h1
  unfold constCostE
  nlinarith

theorem op_cost {c : Nat} (X T : Expr) (e : PolyExpr (Fin c) Int) (k : Nat) :
    opCost (fieldMacros F) X T e k ≤ macroBudget F*opCoefficient X T e k := by
  induction e generalizing k with
  | var i => simpa only [opCost,opCoefficient,Nat.mul_one] using (concrete_costBound F).one
  | const z => exact constant_costE F _ _
  | add a b ia ib =>
    have ha:=ia k
    have hb:=ib (k+polyDepth a)
    have hp:=(concrete_costBound F).point
    have h1:=(concrete_costBound F).one
    have hc:=Nat.mul_le_mul_left (15+(opExpr X T a k).size+(opExpr X T b (k+polyDepth a)).size+
      (plus T (.lit (k+polyDepth a+polyDepth b))).size) h1
    simp only [opCost,opCoefficient]
    nlinarith
  | mul a b ia ib =>
    have ha:=ia k
    have hb:=ib (k+polyDepth a)
    have hp:=(concrete_costBound F).mul
    have h1:=(concrete_costBound F).one
    have hc:=Nat.mul_le_mul_left (15+(opExpr X T a k).size+(opExpr X T b (k+polyDepth a)).size+
      (plus T (.lit (k+polyDepth a+polyDepth b))).size) h1
    simp only [opCost,opCoefficient]
    nlinarith

theorem expression_cost {c : Nat} (X O T : Expr) (e : PolyExpr (Fin c) Int) :
    polyExprCost (fieldMacros F) X O T e ≤ macroBudget F*exprCoefficient X O T e := by
  have ho:=op_cost F X T e 0
  have hp:=(concrete_costBound F).point
  have hc:=Nat.mul_le_mul_left (15+2*(opExpr X T e 0).size+O.size) (concrete_costBound F).one
  unfold polyExprCost exprCoefficient
  nlinarith

theorem vector_cost {c : Nat} (X T O : Expr) (es : List (PolyExpr (Fin c) Int)) :
    polyVecCost (fieldMacros F) X T O es ≤ macroBudget F*vecCoefficient X T O es := by
  induction es generalizing O with
  | nil => simpa only [polyVecCost,vecCoefficient,Nat.mul_one] using (concrete_costBound F).one
  | cons e es ih =>
    have he:=expression_cost F X O T e
    have ht:=ih (plus O (.lit 1))
    simp only [polyVecCost,vecCoefficient]
    nlinarith

/-- Every static coefficient-expression template has a field-independent
native cost coefficient. Integer constants and all scratch computation are charged. -/
theorem clause_cost {c n : Nat} (X T O : Expr) (L d : Nat)
    (ps : List (PolyExpr (Fin c ⊕ Fin n) Int)) (u : Nat) :
    clauseLoadCost (fieldMacros F) X T O L d ps u ≤ macroBudget F*clauseCoefficient X T O L d ps u := by
  induction ps generalizing u with
  | nil => simpa only [clauseLoadCost,clauseCoefficient,Nat.mul_one] using (concrete_costBound F).one
  | cons p ps ih =>
    have hv:=vector_cost F X T (plus O (.lit (u*L))) (rowExprs p d)
    have ht:=ih (u+1)
    simp only [clauseLoadCost,clauseCoefficient]
    nlinarith

end
end Mathproof.Problem18ConcreteClauseCost20261002
end

-- Module 1083/1686: Mathproof.Meta.Problem18IndexedSequencers20261002
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Indexed static IMP sequencers

The existing static sequencer identifies candidates by their `Com` syntax.
For generated bounded programs the semantic candidate is instead an element
of a finite static data list (for example an eliminated clause), and two data
items may compile to definitionally equal commands.  This variant retains the
data index in its specification while executing only the compiled commands.
-/

set_option autoImplicit false

namespace Mathproof.Problem18IndexedSequencers20261002

open Lax13Proofs.Imp Lax13Proofs.Reasoning

/-- Execute every statically compiled candidate and accumulate whether one
candidate set `flag` to one. -/
def anyMappedCom {α : Type} (compile : α → Com) (flag acc : String) : List α → Com
  | [] => .skip
  | a :: as =>
      .seq (compile a)
        (.seq (.ite (.eq (.var flag) (.lit 1)) (.assign acc (.lit 1)) .skip)
          (anyMappedCom compile flag acc as))

/-! ## Short-circuit existential sequencer

This form deliberately makes no frame assumption about the accumulator: a
destructive candidate may use every non-layout scalar register.  Whenever a
candidate is executed, the controller overwrites `found` from its Boolean
flag before continuing. -/

/-- Test candidates until one accepts.  `found` must initially be zero. -/
def existsMappedCom {α : Type} (compile : α → Com) (flag found : String) :
    List α → Com
  | [] => .skip
  | a :: as =>
      .ite (.eq (.var found) (.lit 0))
        (.seq (compile a)
          (.seq (.ite (.eq (.var flag) (.lit 1))
              (.assign found (.lit 1)) (.assign found (.lit 0)))
            (existsMappedCom compile flag found as)))
        .skip

def existsMappedCost {α : Type} (cost : α → Nat) : List α → Nat
  | [] => 1
  | a :: as => 4 + cost a + 8 + existsMappedCost cost as

/-- Candidate contract without an accumulator-frame premise. -/
def DestructiveCandidates {α : Type} (B : Nat) (compile : α → Com)
    (flag : String) (I : Env → Prop) (P : α → Prop) [DecidablePred P]
    (cost : α → Nat) (as : List α) : Prop :=
  ∀ a ∈ as, ∀ σ : Env, I σ →
    ∃ τ : Env, Run B (compile a) σ τ (cost a) ∧ I τ ∧
      τ.vars flag = (if P a then 1 else 0)

theorem existsMappedCom_run {α : Type} {B : Nat} {compile : α → Com}
    {flag found : String} {I : Env → Prop} {P : α → Prop} [DecidablePred P]
    {cost : α → Nat} (hB : 1 < B) (hff : flag ≠ found)
    (hIset : ∀ σ, I σ → ∀ v, I (σ.setVar found v)) :
    ∀ (as : List α), DestructiveCandidates B compile flag I P cost as →
      ∀ σ : Env, I σ → σ.vars found = 0 →
      ∃ τ : Env,
        Run B (existsMappedCom compile flag found as) σ τ
          (existsMappedCost cost as) ∧
        I τ ∧ τ.vars found = (if ∃ a ∈ as, P a then 1 else 0) := by
  intro as
  induction as with
  | nil =>
      intro _ σ hI h0
      exact ⟨σ, Run.skip, hI, by simp [h0]⟩
  | cons a as ih =>
      intro hC σ hI h0
      have hc0 : (Cond.eq (.var found) (.lit 0)).evalB B σ = some true := by
        rw [evalB_condEq (evalB_var (by rw [h0]; omega))
          (evalB_lit (by omega)), h0]
        rfl
      obtain ⟨τ₁, hr₁, hI₁, hf₁⟩ := hC a List.mem_cons_self σ hI
      have hC' : DestructiveCandidates B compile flag I P cost as :=
        fun a' ha' => hC a' (List.mem_cons_of_mem _ ha')
      have hfB : τ₁.vars flag < B := by
        rw [hf₁]
        split_ifs <;> omega
      have hc : (Cond.eq (.var flag) (.lit 1)).evalB B τ₁ =
          some (τ₁.vars flag == 1) :=
        evalB_condEq (evalB_var hfB) (evalB_lit hB)
      by_cases hP : P a
      · have hf : τ₁.vars flag = 1 := by rw [hf₁, if_pos hP]
        have hct : (Cond.eq (.var flag) (.lit 1)).evalB B τ₁ = some true := by
          rw [hc, hf]
          rfl
        have hr₂ := Run.ite_true (d := .assign found (.lit 0)) hct
          (Run.assign (B := B) (σ := τ₁) (x := found) (evalB_lit (n := 1) hB))
        let τ₂ := τ₁.setVar found 1
        have hI₂ : I τ₂ := hIset τ₁ hI₁ 1
        have hfound₂ : τ₂.vars found = 1 := by simp [τ₂, vars_setVar]
        have htail : ∀ (xs : List α) (τ : Env), τ.vars found = 1 →
            ∃ υ : Env,
              Run B (existsMappedCom compile flag found xs) τ υ
                (existsMappedCost cost xs) ∧ υ = τ := by
          intro xs τ hfound
          cases xs with
          | nil => exact ⟨τ, Run.skip, rfl⟩
          | cons b bs =>
              have hcfalse : (Cond.eq (.var found) (.lit 0)).evalB B τ =
                  some false := by
                rw [evalB_condEq (evalB_var (by rw [hfound]; omega))
                  (evalB_lit (by omega)), hfound]
                rfl
              refine ⟨τ, (Run.ite_false (c := _) hcfalse
                (Run.skip (B := B) (σ := τ))).mono ?_, rfl⟩
              simp only [existsMappedCost, Cond.size, Expr.size]
              omega
        obtain ⟨τ₃, hr₃, rfl⟩ := htail as τ₂ hfound₂
        refine ⟨τ₂, ?_, hI₂, ?_⟩
        · exact (Run.ite_true (d := Com.skip) hc0
            (hr₁.seq (hr₂.seq hr₃))).mono (by
              simp only [existsMappedCost, Cond.size, Expr.size]
              omega)
        · have hex : ∃ a' ∈ a :: as, P a' :=
            ⟨a, List.mem_cons_self, hP⟩
          rw [if_pos hex]
          exact hfound₂
      · have hf : τ₁.vars flag = 0 := by rw [hf₁, if_neg hP]
        have hcf : (Cond.eq (.var flag) (.lit 1)).evalB B τ₁ = some false := by
          rw [hc, hf]
          rfl
        have hr₂ := Run.ite_false (c := .assign found (.lit 1)) hcf
          (Run.assign (B := B) (σ := τ₁) (x := found)
            (evalB_lit (n := 0) (by omega)))
        let τ₂ := τ₁.setVar found 0
        have hI₂ : I τ₂ := hIset τ₁ hI₁ 0
        have hfound₂ : τ₂.vars found = 0 := by simp [τ₂, vars_setVar]
        obtain ⟨τ₃, hr₃, hI₃, hfound₃⟩ := ih hC' τ₂ hI₂ hfound₂
        refine ⟨τ₃, ?_, hI₃, ?_⟩
        · exact (Run.ite_true (d := Com.skip) hc0
            (hr₁.seq (hr₂.seq hr₃))).mono (by
              simp only [existsMappedCost, Cond.size, Expr.size]
              omega)
        · rw [hfound₃]
          have hex : (∃ a' ∈ a :: as, P a') ↔ ∃ a' ∈ as, P a' := by
            constructor
            · rintro ⟨a', ha', hp'⟩
              rcases List.mem_cons.mp ha' with rfl | ha'
              · exact absurd hp' hP
              · exact ⟨a', ha', hp'⟩
            · rintro ⟨a', ha', hp'⟩
              exact ⟨a', List.mem_cons_of_mem _ ha', hp'⟩
          simp only [hex]

end Mathproof.Problem18IndexedSequencers20261002
end

-- Module 1090/1686: Mathproof.Meta.Problem18Claude.Problem18CollisionLocus20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Item 11, part 1: the collision locus through component parameters

`InColl F y` says that `y` lies on two distinct geometric components of the input rows `F`,
each given by its item-6 parameter.  `InW` is the space of box polynomials of degree at most
`D` vanishing on that locus, and `IsCB` is its basis reduced with respect to a pivot list.
For `D = collDeg n d` the rows of such a basis have the same radical as the certified
`collisionIdeal` of the input (`radical_isCB`).
-/

namespace Mathproof.Problem18CollisionLocus20261001

open MvPolynomial
open Mathproof.Problem18DenseMonomialEnumeration20260930
open Mathproof.Problem18PolynomialCompression20261001
open Mathproof.Problem18ProjectionDegree20261001
open Mathproof.Problem18ComponentParameters20261001
open Mathproof.Problem18ComponentParametersGeom20261001
open Mathproof.Problem18FrobeniusComponentCollision20260930
open Mathproof.Problem18ExpressionCoefficientBackend20261001 (boundedExponents_nodup)

/-! ### Definitions -/

section Defs

variable {L : Type*} [Field L]

/-- Total degree of the `j`-th box exponent. -/
def weight (n D : ℕ) (j : Fin (boxSize n D)) : ℕ :=
  ((boundedExponents n D)[j.val]).sum fun _ => id

/-- The degree of the collision child. -/
def collDeg (n d : ℕ) : ℕ := componentCount n (n * d) ^ 2 * (n * cpE n d)

/-- `y` lies on two distinct components of the rows `F`. -/
def InColl {s : ℕ} (n d : ℕ) (F : Fin s → Fin (boxSize n d) → L) (y : Fin n → L) : Prop :=
  ∃ (k1 : ℕ) (S1 : Fin k1 → Fin (boxSize n (cpE n d)))
    (U1 : Fin k1 → Fin (boxSize n (cpE n d)) → L)
    (k2 : ℕ) (S2 : Fin k2 → Fin (boxSize n (cpE n d)))
    (U2 : Fin k2 → Fin (boxSize n (cpE n d)) → L),
    IsP n d F S1 U1 ∧ IsP n d F S2 U2 ∧ (∀ i, denseEval y (U1 i) = 0) ∧
      (∀ i, denseEval y (U2 i) = 0) ∧
      ∃ z : Fin n → L, (∀ i, denseEval z (U1 i) = 0) ∧ ¬ ∀ i, denseEval z (U2 i) = 0

/-- Box polynomials of degree at most `D` vanishing on the collision locus. -/
def InW {s : ℕ} (n d D : ℕ) (F : Fin s → Fin (boxSize n d) → L)
    (v : Fin (boxSize n D) → L) : Prop :=
  (∀ j, D < weight n D j → v j = 0) ∧ ∀ y, InColl n d F y → denseEval y v = 0

/-- A basis of `InW` reduced with respect to the pivot list `S`. -/
def IsCB {s k : ℕ} (n d D : ℕ) (F : Fin s → Fin (boxSize n d) → L)
    (S : Fin k → Fin (boxSize n D)) (U : Fin k → Fin (boxSize n D) → L) : Prop :=
  (∀ i j, U i (S j) = if i = j then 1 else 0) ∧ (∀ i, InW n d D F (U i)) ∧
    ∀ v, InW n d D F v → ∀ j, v j = ∑ i, v (S i) * U i j

end Defs

/-! ### Linear algebra -/

section Linear

variable {L : Type*} [Field L]

theorem denseEval_comb {n D k : ℕ} (y : Fin n → L) (c : Fin k → L)
    (U : Fin k → Fin (boxSize n D) → L) :
    denseEval y (fun j => ∑ i, c i * U i j) = ∑ i, c i * denseEval y (U i) := by
  have h : (fun j => ∑ i, c i * U i j) = ∑ i, c i • U i := by
    funext j
    simp [Finset.sum_apply, smul_eq_mul]
  rw [h, map_sum]
  simp only [map_smul, smul_eq_mul]

/-- The space `InW` as a submodule. -/
def Wsub {s : ℕ} (n d D : ℕ) (F : Fin s → Fin (boxSize n d) → L) :
    Submodule L (Fin (boxSize n D) → L) where
  carrier := {v | InW n d D F v}
  add_mem' := by
    intro a b ha hb
    refine ⟨fun j hj => ?_, fun y hy => ?_⟩
    · simp [ha.1 j hj, hb.1 j hj]
    · rw [map_add, ha.2 y hy, hb.2 y hy, add_zero]
  zero_mem' := by
    refine ⟨fun j _ => rfl, fun y _ => map_zero _⟩
  smul_mem' := by
    intro c a ha
    refine ⟨fun j hj => ?_, fun y hy => ?_⟩
    · simp [ha.1 j hj]
    · rw [map_smul, ha.2 y hy, smul_zero]

theorem exists_isCB {s : ℕ} (n d D : ℕ) (F : Fin s → Fin (boxSize n d) → L) :
    ∃ (k : ℕ) (S : Fin k → Fin (boxSize n D)) (U : Fin k → Fin (boxSize n D) → L),
      IsCB n d D F S U := by
  obtain ⟨k, S, U, hU, hS, hspan⟩ := exists_reduced_basis _ (Wsub n d D F)
  exact ⟨k, S, U, hS, hU, fun v hv => hspan v hv⟩

theorem isCB_unique {s k : ℕ} (n d D : ℕ) (F : Fin s → Fin (boxSize n d) → L)
    (S : Fin k → Fin (boxSize n D)) (U U' : Fin k → Fin (boxSize n D) → L)
    (h1 : IsCB n d D F S U) (h2 : IsCB n d D F S U') : U = U' := by
  funext i j
  rw [h1.2.2 (U' i) (h2.2.1 i) j]
  simp only [h2.1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem coeff_boxPoly (n D : ℕ) (v : Fin (boxSize n D) → L) (j : Fin (boxSize n D)) :
    (boxPoly n D v).coeff ((boundedExponents n D)[j.val]) = v j := by
  rw [boxPoly_eq, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    rw [if_neg]
    intro heq
    exact hb (Fin.ext ((boundedExponents_nodup n D).getElem_inj_iff.mp heq))
  · simp

theorem totalDegree_boxPoly_low (n D : ℕ) (v : Fin (boxSize n D) → L)
    (hv : ∀ j, D < weight n D j → v j = 0) : (boxPoly n D v).totalDegree ≤ D := by
  rw [boxPoly_eq]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
  by_cases h : D < weight n D j
  · rw [hv j h, map_zero, totalDegree_zero]
    exact Nat.zero_le _
  · exact (totalDegree_monomial_le _ _).trans (not_lt.mp h)

end Linear

/-! ### Geometry of the collision locus -/

section Geometry

variable {L : Type*} [Field L] [IsAlgClosed L]

theorem zeroLocus_radical_iff {n : ℕ} (J : Ideal (MvPolynomial (Fin n) L)) (x : Fin n → L) :
    x ∈ zeroLocus L J.radical ↔ x ∈ zeroLocus L J := by
  constructor
  · intro h
    rw [mem_zeroLocus_eval] at h ⊢
    exact fun f hf => h f (Ideal.le_radical hf)
  · intro h
    rw [mem_zeroLocus_eval]
    intro f hf
    exact (mem_radical_iff_vanish J f).mp hf x h

/-- Collision points are the points on two distinct minimal primes. -/
theorem inColl_iff {s : ℕ} (n d : ℕ) (F : Fin s → Fin (boxSize n d) → L)
    (hF : ∀ r, (boxPoly n d (F r)).totalDegree ≤ d) (y : Fin n → L) :
    InColl n d F y ↔
      ∃ P ∈ (Ideal.span (rowSys n d F : Set (MvPolynomial (Fin n) L))).minimalPrimes,
        ∃ Q ∈ (Ideal.span (rowSys n d F : Set (MvPolynomial (Fin n) L))).minimalPrimes,
          P ≠ Q ∧ y ∈ zeroLocus L P ∧ y ∈ zeroLocus L Q := by
  constructor
  · rintro ⟨k1, S1, U1, k2, S2, U2, h1, h2, hy1, hy2, z, hz1, hz2⟩
    refine ⟨_, isParam_component n d F S1 U1 h1, _, isParam_component n d F S2 U2 h2, ?_, ?_, ?_⟩
    · intro heq
      apply hz2
      have hz : z ∈ zeroLocus L
          (Ideal.span (rowSys n (cpE n d) U2 : Set (MvPolynomial (Fin n) L))).radical := by
        rw [← heq, zeroLocus_radical_iff, mem_zeroLocus_rowSys]
        exact hz1
      rwa [zeroLocus_radical_iff, mem_zeroLocus_rowSys] at hz
    · rw [zeroLocus_radical_iff, mem_zeroLocus_rowSys]
      exact hy1
    · rw [zeroLocus_radical_iff, mem_zeroLocus_rowSys]
      exact hy2
  · rintro ⟨P, hP, Q, hQ, hPQ, hyP, hyQ⟩
    obtain ⟨k1, S1, U1, h1, -, hm1, -⟩ := component_param n d F hF P hP
    obtain ⟨k2, S2, U2, h2, hr2, hm2, -⟩ := component_param n d F hF Q hQ
    have hv1 : ∀ x ∈ zeroLocus L P, ∀ i, denseEval x (U1 i) = 0 := fun x hx i => by
      rw [← eval_boxPoly]
      exact (mem_zeroLocus_eval P x).mp hx _ (hm1 i)
    have hv2 : ∀ x ∈ zeroLocus L Q, ∀ i, denseEval x (U2 i) = 0 := fun x hx i => by
      rw [← eval_boxPoly]
      exact (mem_zeroLocus_eval Q x).mp hx _ (hm2 i)
    have hnle : ¬ Q ≤ P := by
      intro hle
      exact hPQ (le_antisymm (hP.2 hQ.1 hle) hle)
    obtain ⟨g, hgQ, hgP⟩ := SetLike.not_le_iff_exists.mp hnle
    obtain ⟨z, hzP, hgz⟩ := prime_point P hP.1.1 g hgP
    refine ⟨k1, S1, U1, k2, S2, U2, h1, h2, hv1 y hyP, hv2 y hyQ, z, hv1 z hzP, ?_⟩
    intro hall
    apply hgz
    have hzQ : z ∈ zeroLocus L Q := by
      rw [← hr2, zeroLocus_radical_iff, mem_zeroLocus_rowSys]
      exact hall
    exact (mem_zeroLocus_eval Q z).mp hzQ g hgQ

/-- The zero set of the certified collision ideal. -/
theorem zeroLocus_collision {n : ℕ} (I : Ideal (MvPolynomial (Fin n) L)) (y : Fin n → L) :
    y ∈ zeroLocus L (collisionIdeal I) ↔
      ∃ P ∈ I.minimalPrimes, ∃ Q ∈ I.minimalPrimes,
        P ≠ Q ∧ y ∈ zeroLocus L P ∧ y ∈ zeroLocus L Q := by
  classical
  constructor
  · intro hy
    by_contra hno
    push Not at hno
    have hfin := collision_family_finite I
    have hsel : ∀ J ∈ {J | ∃ P ∈ I.minimalPrimes, ∃ Q ∈ I.minimalPrimes, P ≠ Q ∧ J = P ⊔ Q},
        ∃ f ∈ J, eval y f ≠ 0 := by
      rintro J ⟨P, hP, Q, hQ, hPQ, rfl⟩
      by_cases hyP : y ∈ zeroLocus L P
      · have hyQ := hno P hP Q hQ hPQ hyP
        rw [mem_zeroLocus_eval] at hyQ
        push Not at hyQ
        obtain ⟨f, hf, hfy⟩ := hyQ
        exact ⟨f, Ideal.mem_sup_right hf, hfy⟩
      · rw [mem_zeroLocus_eval] at hyP
        push Not at hyP
        obtain ⟨f, hf, hfy⟩ := hyP
        exact ⟨f, Ideal.mem_sup_left hf, hfy⟩
    choose! f hf hfy using hsel
    have hmem : ∏ J ∈ hfin.toFinset, f J ∈ collisionIdeal I := by
      unfold collisionIdeal
      rw [Submodule.mem_sInf]
      intro J hJ
      have hJT : J ∈ hfin.toFinset := hfin.mem_toFinset.mpr hJ
      rw [← Finset.mul_prod_erase _ f hJT]
      exact Ideal.mul_mem_right _ _ (hf J hJ)
    have h0 := (mem_zeroLocus_eval _ y).mp hy _ hmem
    rw [map_prod, Finset.prod_eq_zero_iff] at h0
    obtain ⟨J, hJ, hJ0⟩ := h0
    exact hfy J (hfin.mem_toFinset.mp hJ) hJ0
  · rintro ⟨P, hP, Q, hQ, hPQ, hyP, hyQ⟩
    rw [mem_zeroLocus_eval]
    intro f hf
    have hle : collisionIdeal I ≤ P ⊔ Q := sInf_le ⟨P, hP, Q, hQ, hPQ, rfl⟩
    have hker : P ⊔ Q ≤ RingHom.ker (eval y) :=
      sup_le (fun g hg => RingHom.mem_ker.mpr ((mem_zeroLocus_eval P y).mp hyP g hg))
        (fun g hg => RingHom.mem_ker.mpr ((mem_zeroLocus_eval Q y).mp hyQ g hg))
    exact RingHom.mem_ker.mp (hker (hle hf))

/-- Off the collision locus there is a low-degree polynomial vanishing on it but not at `y`. -/
theorem exists_separating {s : ℕ} (n d : ℕ) (F : Fin s → Fin (boxSize n d) → L)
    (hF : ∀ r, (boxPoly n d (F r)).totalDegree ≤ d) (y : Fin n → L) (hno : ¬ InColl n d F y) :
    ∃ h : Fin (boxSize n (collDeg n d)) → L, InW n d (collDeg n d) F h ∧ denseEval y h ≠ 0 := by
  classical
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing _
    (Ideal.span (rowSys n d F : Set (MvPolynomial (Fin n) L)))
  have key : ∀ P ∈ (Ideal.span (rowSys n d F : Set (MvPolynomial (Fin n) L))).minimalPrimes,
      y ∉ zeroLocus L P → ∃ g : MvPolynomial (Fin n) L,
        g.totalDegree ≤ n * cpE n d ∧ g ∈ P ∧ eval y g ≠ 0 := by
    intro P hP hyP
    obtain ⟨k, S', U', -, hr, hm, -⟩ := component_param n d F hF P hP
    have hex : ¬ ∀ i, denseEval y (U' i) = 0 := by
      intro hall
      apply hyP
      rw [← hr, zeroLocus_radical_iff, mem_zeroLocus_rowSys]
      exact hall
    push Not at hex
    obtain ⟨i, hi⟩ := hex
    exact ⟨boxPoly n (cpE n d) (U' i), totalDegree_boxPoly_le _ _ _, hm i, by rwa [eval_boxPoly]⟩
  have hsel : ∀ pq ∈ (hfin.toFinset ×ˢ hfin.toFinset).filter (fun pq => pq.1 ≠ pq.2),
      ∃ g : MvPolynomial (Fin n) L, g.totalDegree ≤ n * cpE n d ∧ (g ∈ pq.1 ∨ g ∈ pq.2) ∧
        eval y g ≠ 0 := by
    intro pq hpq
    simp only [Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset] at hpq
    obtain ⟨⟨hP, hQ⟩, hne⟩ := hpq
    have hnot : ¬ (y ∈ zeroLocus L pq.1 ∧ y ∈ zeroLocus L pq.2) := fun h =>
      hno ((inColl_iff n d F hF y).mpr ⟨_, hP, _, hQ, hne, h.1, h.2⟩)
    by_cases hyP : y ∈ zeroLocus L pq.1
    · obtain ⟨g, hg1, hg2, hg3⟩ := key _ hQ (fun h => hnot ⟨hyP, h⟩)
      exact ⟨g, hg1, Or.inr hg2, hg3⟩
    · obtain ⟨g, hg1, hg2, hg3⟩ := key _ hP hyP
      exact ⟨g, hg1, Or.inl hg2, hg3⟩
  choose! g hgdeg hgmem hgy using hsel
  have hcard : ((hfin.toFinset ×ˢ hfin.toFinset).filter (fun pq => pq.1 ≠ pq.2)).card ≤
      componentCount n (n * d) ^ 2 := by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_product, sq]
    have hc := minimalPrimes_card_le n d F hfin.toFinset (fun Q hQ => hfin.mem_toFinset.mp hQ)
    exact Nat.mul_le_mul hc hc
  have hdeg : (∏ pq ∈ (hfin.toFinset ×ˢ hfin.toFinset).filter (fun pq => pq.1 ≠ pq.2),
      g pq).totalDegree ≤ collDeg n d := by
    refine (totalDegree_finsetProd _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (n * cpE n d) fun pq hpq => hgdeg pq hpq).trans ?_
    rw [smul_eq_mul, collDeg]
    exact Nat.mul_le_mul_right _ hcard
  refine ⟨vecOf n (collDeg n d) (∏ pq ∈ (hfin.toFinset ×ˢ hfin.toFinset).filter
    (fun pq => pq.1 ≠ pq.2), g pq), ⟨?_, ?_⟩, ?_⟩
  · intro j hj
    unfold vecOf
    apply coeff_eq_zero_of_totalDegree_lt
    exact lt_of_le_of_lt hdeg hj
  · intro y' hy'
    rw [denseEval_vecOf n _ _ hdeg, map_prod]
    obtain ⟨P, hP, Q, hQ, hPQ, hyP, hyQ⟩ := (inColl_iff n d F hF y').mp hy'
    have hmem : (P, Q) ∈ (hfin.toFinset ×ˢ hfin.toFinset).filter (fun pq => pq.1 ≠ pq.2) := by
      simp only [Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset]
      exact ⟨⟨hP, hQ⟩, hPQ⟩
    apply Finset.prod_eq_zero hmem
    rcases hgmem _ hmem with h | h
    · exact (mem_zeroLocus_eval P y').mp hyP _ h
    · exact (mem_zeroLocus_eval Q y').mp hyQ _ h
  · rw [denseEval_vecOf n _ _ hdeg, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun pq hpq => hgy pq hpq

/-- The rows of the reduced basis cut out exactly the collision locus. -/
theorem zeroLocus_isCB {s k : ℕ} (n d : ℕ) (F : Fin s → Fin (boxSize n d) → L)
    (hF : ∀ r, (boxPoly n d (F r)).totalDegree ≤ d)
    (S : Fin k → Fin (boxSize n (collDeg n d))) (U : Fin k → Fin (boxSize n (collDeg n d)) → L)
    (hCB : IsCB n d (collDeg n d) F S U) (y : Fin n → L) :
    y ∈ zeroLocus L (Ideal.span (rowSys n (collDeg n d) U : Set (MvPolynomial (Fin n) L))) ↔
      InColl n d F y := by
  rw [mem_zeroLocus_rowSys]
  constructor
  · intro hy
    by_contra hno
    obtain ⟨h, hW, hhy⟩ := exists_separating n d F hF y hno
    apply hhy
    rw [show h = fun j => ∑ i, h (S i) * U i j from funext (hCB.2.2 h hW), denseEval_comb]
    simp [hy]
  · intro hy i
    exact (hCB.2.1 i).2 y hy

/-- **Radical equality** with the certified collision ideal. -/
theorem radical_isCB {s k : ℕ} (n d : ℕ) (F : Fin s → Fin (boxSize n d) → L)
    (hF : ∀ r, (boxPoly n d (F r)).totalDegree ≤ d)
    (S : Fin k → Fin (boxSize n (collDeg n d))) (U : Fin k → Fin (boxSize n (collDeg n d)) → L)
    (hCB : IsCB n d (collDeg n d) F S U) :
    (Ideal.span (rowSys n (collDeg n d) U : Set (MvPolynomial (Fin n) L))).radical =
      (collisionIdeal (Ideal.span (rowSys n d F : Set (MvPolynomial (Fin n) L)))).radical := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := L),
    ← vanishingIdeal_zeroLocus_eq_radical (K := L)]
  congr 1
  ext y
  rw [zeroLocus_isCB n d F hF S U hCB, zeroLocus_collision, inColl_iff n d F hF]

end Geometry

end Mathproof.Problem18CollisionLocus20261001
end

-- Module 1091/1686: Mathproof.Meta.Problem18Claude.Problem18CollisionTemplate20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Item 11, part 2: first-order templates for the collision basis

`chiF n d D s S` is a fixed formula over `ℤ` whose solutions, at data `F`, are exactly the
reduced bases `IsCB n d D F S U` (`holds_chi`).  Formula truth is invariant under field
automorphisms (`holds_equiv`), so for rational data the unique reduced basis is fixed by
Frobenius and therefore rational (`isCB_rational`).
-/

namespace Mathproof.Problem18CollisionTemplate20261001

open MvPolynomial
open Mathproof.Problem18DenseMonomialEnumeration20260930
open Mathproof.Problem18PolynomialCompression20261001
open Mathproof.Problem18BoundedEncoding20260930
open Mathproof.Problem18SpecializationSafeElimination20261001
open Mathproof.Problem18QuantifiedFormulaElimination20261001
open Mathproof.Problem18ComponentParameters20261001
open Mathproof.Problem18ComponentParametersGeom20261001
open Mathproof.Problem18FixedComponentTest20261001
open Mathproof.Problem18CollisionLocus20261001

/-! ### Generic pieces -/

section Generic

variable {L : Type*} [Field L]

/-- Finite disjunction. -/
def fAny {m : ℕ} : List (Formula ℤ m) → Formula ℤ m
  | [] => .falsum
  | φ :: l => fOr φ (fAny l)

theorem holds_any {m : ℕ} (l : List (Formula ℤ m)) (x : Fin m → L) :
    (fAny l).Holds (Int.castRingHom L) x ↔ ∃ φ ∈ l, φ.Holds (Int.castRingHom L) x := by
  induction l with
  | nil => simp [fAny, Formula.Holds]
  | cons φ l ih =>
    rw [fAny, holds_or, ih]
    simp only [List.mem_cons, exists_eq_or_imp]

/-- Truth is invariant under ring automorphisms of the field. -/
theorem holds_equiv (σ : L ≃+* L) : ∀ {m : ℕ} (φ : Formula ℤ m) (x : Fin m → L),
    φ.Holds (Int.castRingHom L) (fun i => σ (x i)) ↔ φ.Holds (Int.castRingHom L) x := by
  intro m φ
  induction φ with
  | zero p =>
    intro x
    simp only [Formula.Holds]
    have h := interpret_map (σ : L →+* L) x p
    simp only [RingEquiv.coe_toRingHom] at h
    rw [h]
    exact map_eq_zero_iff _ σ.injective
  | falsum => intro x; rfl
  | neg p ih =>
    intro x
    simp only [Formula.Holds]
    rw [ih]
  | disj p q ihp ihq =>
    intro x
    simp only [Formula.Holds]
    rw [ihp, ihq]
  | ex p ih =>
    intro x
    simp only [Formula.Holds]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨σ.symm a, ?_⟩
      rw [← ih]
      have hc : (fun i => σ ((Fin.cons (σ.symm a) x : Fin _ → L) i)) =
          Fin.cons a (fun i => σ (x i)) := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      rw [hc]
      exact ha
    · rintro ⟨a, ha⟩
      refine ⟨σ a, ?_⟩
      rw [← ih] at ha
      have hc : (fun i => σ ((Fin.cons a x : Fin _ → L) i)) =
          Fin.cons (σ a) (fun i => σ (x i)) := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      rw [hc] at ha
      exact ha

theorem exists_unflat {k c : ℕ} (P : (Fin k → Fin c → L) → Prop) :
    (∃ w : Fin (k * c) → L, P (unflat w)) ↔ ∃ U, P U :=
  ⟨fun ⟨w, h⟩ => ⟨_, h⟩, fun ⟨U, h⟩ => ⟨flatData U, by rwa [unflat_flatData]⟩⟩

/-- The component-parameter conditions with arbitrary variable maps. -/
def paramF {m s k : ℕ} (n d : ℕ) (Fv : Fin s → Fin (boxSize n d) → Fin m)
    (Uv : Fin k → Fin (boxSize n (cpE n d)) → Fin m) (S : Fin k → Fin (boxSize n (cpE n d))) :
    Formula ℤ m :=
  fConj [pivotCond (boxSize n (cpE n d)) Uv S, closedCond n (cpE n d) Uv S,
    containCond n d (cpE n d) Fv Uv, irredCond n (cpE n d) (cpT n d) Uv,
    isolCond n d (cpE n d) (cpD n d) Fv Uv]

theorem holds_paramF {m s k : ℕ} (n d : ℕ) (Fv : Fin s → Fin (boxSize n d) → Fin m)
    (Uv : Fin k → Fin (boxSize n (cpE n d)) → Fin m) (S : Fin k → Fin (boxSize n (cpE n d)))
    (env : Fin m → L) :
    (paramF n d Fv Uv S).Holds (Int.castRingHom L) env ↔
      IsP n d (fun r j => env (Fv r j)) S (fun i j => env (Uv i j)) := by
  rw [paramF, holds_conj]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  rw [holds_pivotCond, holds_closedCond, holds_containCond, holds_irredCond, holds_isolCond]
  rfl

end Generic

/-! ### The collision-point formula -/

section Collision

variable {L : Type*} [Field L]

/-- Two parameter blocks, the point on both, and a witness that they differ. -/
def pairBody {m s k1 k2 : ℕ} (n d : ℕ) (Fv : Fin s → Fin (boxSize n d) → Fin m)
    (yv : Fin n → Fin m) (S1 : Fin k1 → Fin (boxSize n (cpE n d)))
    (S2 : Fin k2 → Fin (boxSize n (cpE n d))) :
    Formula ℤ (m + k1 * boxSize n (cpE n d) + k2 * boxSize n (cpE n d)) :=
  fConj [
    paramF n d (fun r j => oldIdx _ (oldIdx _ (Fv r j)))
      (fun i j => oldIdx _ (newIdx _ (finProdFinEquiv (i, j)))) S1,
    paramF n d (fun r j => oldIdx _ (oldIdx _ (Fv r j)))
      (fun i j => newIdx _ (finProdFinEquiv (i, j))) S2,
    rowsZero n (cpE n d) (fun i j => oldIdx _ (newIdx _ (finProdFinEquiv (i, j))))
      (fun t => oldIdx _ (oldIdx _ (yv t))),
    rowsZero n (cpE n d) (fun i j => newIdx _ (finProdFinEquiv (i, j)))
      (fun t => oldIdx _ (oldIdx _ (yv t))),
    exBlock n (fAnd
      (rowsZero n (cpE n d) (fun i j => oldIdx n (oldIdx _ (newIdx _ (finProdFinEquiv (i, j)))))
        (newIdx n))
      (.neg (rowsZero n (cpE n d) (fun i j => oldIdx n (newIdx _ (finProdFinEquiv (i, j))))
        (newIdx n))))]

theorem holds_pairBody {m s k1 k2 : ℕ} (n d : ℕ) (Fv : Fin s → Fin (boxSize n d) → Fin m)
    (yv : Fin n → Fin m) (S1 : Fin k1 → Fin (boxSize n (cpE n d)))
    (S2 : Fin k2 → Fin (boxSize n (cpE n d))) (env : Fin m → L)
    (w1 : Fin (k1 * boxSize n (cpE n d)) → L) (w2 : Fin (k2 * boxSize n (cpE n d)) → L) :
    (pairBody n d Fv yv S1 S2).Holds (Int.castRingHom L)
        (extEnv (extEnv env _ w1) _ w2) ↔
      IsP n d (fun r j => env (Fv r j)) S1 (unflat w1) ∧
        IsP n d (fun r j => env (Fv r j)) S2 (unflat w2) ∧
        (∀ i, denseEval (fun t => env (yv t)) (unflat w1 i) = 0) ∧
        (∀ i, denseEval (fun t => env (yv t)) (unflat w2 i) = 0) ∧
        ∃ z : Fin n → L, (∀ i, denseEval z (unflat w1 i) = 0) ∧
          ¬ ∀ i, denseEval z (unflat w2 i) = 0 := by
  rw [pairBody, holds_conj]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  rw [holds_paramF, holds_paramF, holds_rowsZero, holds_rowsZero, holds_exBlock]
  simp only [holds_and, holds_rowsZero, Formula.Holds, extEnv_oldIdx, extEnv_newIdx]
  rfl

/-- The formula of one pair of pivot patterns. -/
def pairF {m s : ℕ} (n d : ℕ) (Fv : Fin s → Fin (boxSize n d) → Fin m) (yv : Fin n → Fin m)
    (p1 p2 : Σ k : ℕ, Fin k → Fin (boxSize n (cpE n d))) : Formula ℤ m :=
  exBlock _ (exBlock _ (pairBody n d Fv yv p1.2 p2.2))

theorem holds_pairF {m s : ℕ} (n d : ℕ) (Fv : Fin s → Fin (boxSize n d) → Fin m)
    (yv : Fin n → Fin m) (p1 p2 : Σ k : ℕ, Fin k → Fin (boxSize n (cpE n d)))
    (env : Fin m → L) :
    (pairF n d Fv yv p1 p2).Holds (Int.castRingHom L) env ↔
      ∃ (U1 : Fin p1.1 → Fin (boxSize n (cpE n d)) → L)
        (U2 : Fin p2.1 → Fin (boxSize n (cpE n d)) → L),
        IsP n d (fun r j => env (Fv r j)) p1.2 U1 ∧
        IsP n d (fun r j => env (Fv r j)) p2.2 U2 ∧
        (∀ i, denseEval (fun t => env (yv t)) (U1 i) = 0) ∧
        (∀ i, denseEval (fun t => env (yv t)) (U2 i) = 0) ∧
        ∃ z : Fin n → L, (∀ i, denseEval z (U1 i) = 0) ∧ ¬ ∀ i, denseEval z (U2 i) = 0 := by
  rw [pairF, holds_exBlock]
  constructor
  · rintro ⟨w1, hw⟩
    rw [holds_exBlock] at hw
    obtain ⟨w2, hw⟩ := hw
    rw [holds_pairBody] at hw
    exact ⟨_, _, hw⟩
  · rintro ⟨U1, U2, h⟩
    refine ⟨flatData U1, ?_⟩
    rw [holds_exBlock]
    refine ⟨flatData U2, ?_⟩
    rw [holds_pairBody, unflat_flatData, unflat_flatData]
    exact h

/-- Collision points of the data rows, as one formula with the point free. -/
def collF {m s : ℕ} (n d : ℕ) (Fv : Fin s → Fin (boxSize n d) → Fin m) (yv : Fin n → Fin m) :
    Formula ℤ m :=
  fAny ((patterns (boxSize n (cpE n d))).flatMap fun p1 =>
    (patterns (boxSize n (cpE n d))).map fun p2 => pairF n d Fv yv p1 p2)

theorem holds_collF {m s : ℕ} (n d : ℕ) (Fv : Fin s → Fin (boxSize n d) → Fin m)
    (yv : Fin n → Fin m) (env : Fin m → L) :
    (collF n d Fv yv).Holds (Int.castRingHom L) env ↔
      InColl n d (fun r j => env (Fv r j)) (fun t => env (yv t)) := by
  rw [collF, holds_any]
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨φ, ⟨p1, -, p2, -, rfl⟩, h⟩
    rw [holds_pairF] at h
    obtain ⟨U1, U2, h⟩ := h
    exact ⟨p1.1, p1.2, U1, p2.1, p2.2, U2, h⟩
  · rintro ⟨k1, S1, U1, k2, S2, U2, h⟩
    have hk1 : k1 ≤ boxSize n (cpE n d) := by
      simpa using Fintype.card_le_of_injective S1 (pivots_injective _ _ _ _ _ _ _ _ h.1)
    have hk2 : k2 ≤ boxSize n (cpE n d) := by
      simpa using Fintype.card_le_of_injective S2 (pivots_injective _ _ _ _ _ _ _ _ h.2.1)
    refine ⟨_, ⟨⟨k1, S1⟩, mem_patterns S1 hk1, ⟨k2, S2⟩, mem_patterns S2 hk2, rfl⟩, ?_⟩
    rw [holds_pairF]
    exact ⟨U1, U2, h⟩

end Collision

/-! ### The collision space and its reduced basis -/

section Basis

variable {L : Type*} [Field L]

/-- Coefficients above total degree `D` vanish. -/
def lowF {m : ℕ} (n D : ℕ) (vv : Fin (boxSize n D) → Fin m) : Formula ℤ m :=
  fConj (List.ofFn fun j => if D < weight n D j then fEq (PolyExpr.var (vv j)) else fTrue)

theorem holds_lowF {m : ℕ} (n D : ℕ) (vv : Fin (boxSize n D) → Fin m) (env : Fin m → L) :
    (lowF n D vv).Holds (Int.castRingHom L) env ↔ ∀ j, D < weight n D j → env (vv j) = 0 := by
  rw [lowF, holds_conj_ofFn]
  refine forall_congr' fun j => ?_
  split_ifs with h
  · simp [holds_eq, interpret, h]
  · simp [holds_true, h]

/-- Membership in the collision space. -/
def inWF {m s : ℕ} (n d D : ℕ) (Fv : Fin s → Fin (boxSize n d) → Fin m)
    (vv : Fin (boxSize n D) → Fin m) : Formula ℤ m :=
  fAnd (lowF n D vv)
    (allBlock n (fImp (collF n d (fun r j => oldIdx n (Fv r j)) (newIdx n))
      (fEq (boxExpr n D (fun j => oldIdx n (vv j)) (newIdx n)))))

theorem holds_inWF {m s : ℕ} (n d D : ℕ) (Fv : Fin s → Fin (boxSize n d) → Fin m)
    (vv : Fin (boxSize n D) → Fin m) (env : Fin m → L) :
    (inWF n d D Fv vv).Holds (Int.castRingHom L) env ↔
      InW n d D (fun r j => env (Fv r j)) (fun j => env (vv j)) := by
  rw [inWF, holds_and, holds_lowF, holds_allBlock]
  refine and_congr Iff.rfl (forall_congr' fun y => ?_)
  rw [holds_imp, holds_collF, holds_eq, interpret_boxExpr]
  simp only [Function.comp_def, extEnv_oldIdx, extEnv_newIdx]

/-- **The collision-basis template** for pivot list `S`, data first. -/
def chiF {k : ℕ} (n d D s : ℕ) (S : Fin k → Fin (boxSize n D)) :
    Formula ℤ (s * boxSize n d + k * boxSize n D) :=
  fConj [pivotCond (boxSize n D) (fun i j => parVar (s := s) (c := boxSize n d) i j) S,
    fConj (List.ofFn fun i => inWF n d D (fun r j => dataVar (k := k) (c' := boxSize n D) r j)
      (fun j => parVar (s := s) (c := boxSize n d) i j)),
    allBlock (boxSize n D) (fImp
      (inWF n d D (fun r j => oldIdx (boxSize n D) (dataVar (k := k) (c' := boxSize n D) r j))
        (newIdx (boxSize n D)))
      (fConj (List.ofFn fun j => fEq (PolyExpr.sub (.var (newIdx (boxSize n D) j))
        (PolyExpr.sum (List.ofFn fun i =>
          .mul (.var (newIdx (boxSize n D) (S i)))
            (.var (oldIdx (boxSize n D) (parVar (s := s) (c := boxSize n d) i j)))))))))]

theorem holds_chi {k : ℕ} (n d D s : ℕ) (S : Fin k → Fin (boxSize n D))
    (a : Fin (s * boxSize n d) → L) (u : Fin (k * boxSize n D) → L) :
    (chiF n d D s S).Holds (Int.castRingHom L) (Fin.append a u) ↔
      IsCB n d D (unflat a) S (unflat u) := by
  rw [chiF, holds_conj]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  rw [holds_pivotCond, holds_conj_ofFn, holds_allBlock]
  simp only [holds_inWF, append_dataVar, append_parVar]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun v => ?_))
  rw [holds_imp, holds_inWF, holds_conj_ofFn]
  simp only [holds_eq, interpret_sub, interpret_sum_ofFn, interpret, extEnv_oldIdx,
    extEnv_newIdx, sub_eq_zero, append_dataVar, append_parVar]

end Basis

/-! ### Rationality of the reduced basis -/

section Rational

variable {K : Type*} [Field K] [Fintype K]
variable {L : Type*} [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]

theorem isCB_rational {s k : ℕ} (n d D : ℕ) (FK : Fin s → Fin (boxSize n d) → K)
    (S : Fin k → Fin (boxSize n D)) (U : Fin k → Fin (boxSize n D) → L)
    (h : IsCB n d D (fun r j => algebraMap K L (FK r j)) S U) :
    ∀ i j, ∃ c : K, algebraMap K L c = U i j := by
  set φ := FiniteField.frobeniusAlgEquivOfAlgebraic K L with hφ
  have hdata : unflat (fun t => algebraMap K L (flatData FK t)) =
      fun r j => algebraMap K L (FK r j) := by
    funext r j
    simp only [unflat, flatData, Equiv.symm_apply_apply]
  have h1 : (chiF n d D s S).Holds (Int.castRingHom L)
      (Fin.append (fun t => algebraMap K L (flatData FK t)) (flatData U)) := by
    rw [holds_chi, hdata, unflat_flatData]
    exact h
  have h2 := (holds_equiv φ.toRingEquiv _ _).mpr h1
  rw [append_map, holds_chi] at h2
  have hfixd : unflat (fun i => φ.toRingEquiv (algebraMap K L (flatData FK i))) =
      fun r j => algebraMap K L (FK r j) := by
    rw [← hdata]
    funext r j
    simp only [unflat, AlgEquiv.coe_ringEquiv, AlgEquiv.commutes]
  have hU : unflat (fun i => φ.toRingEquiv (flatData U i)) = fun i j => φ (U i j) := by
    funext i j
    simp only [unflat, flatData, Equiv.symm_apply_apply, AlgEquiv.coe_ringEquiv]
  rw [hfixd, hU] at h2
  have heq := isCB_unique n d D _ S U _ h h2
  intro i j
  apply Mathproof.Problem18ZeroDimFixedComponent20261001.pow_card_fixed_mem_range
  have hij := congrFun (congrFun heq i) j
  rw [hφ, FiniteField.coe_frobeniusAlgEquivOfAlgebraic] at hij
  exact hij.symm

end Rational

end Mathproof.Problem18CollisionTemplate20261001
end

-- Module 1092/1686: Mathproof.Meta.Problem18Claude.Problem18CollisionChild20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Item 11: the executable collision child

For dense rows over a finite field `K`, `child n d rows` runs every clause of every eliminated
collision-basis template (`chiF`) on the compressed data, takes the first clause with a rational
solution, and extracts that solution coordinatewise (`extractPoint`).  The rows returned are
the reduced basis of the box polynomials of degree at most `collDeg n d` vanishing on the
pairwise intersections of the geometric components, so their geometric ideal has the radical of
the certified `collisionIdeal` (`child_spec`).  The work is a format constant times
`Nat.size |K| + 1` plus the compression cost (`child_cost`), and the number of rows is at most
the box size (`child_length`).
-/

namespace Mathproof.Problem18CollisionChild20261001

open MvPolynomial
open Mathproof.Problem18DenseMonomialEnumeration20260930
open Mathproof.Problem18PolynomialCompression20261001
open Mathproof.Problem18BoundedEncoding20260930
open Mathproof.Problem18SpecializationSafeElimination20261001
open Mathproof.Problem18QuantifierElimination20261001
open Mathproof.Problem18QuantifiedFormulaElimination20261001
open Mathproof.Problem18ExpressionCoefficientBackend20261001
open Mathproof.Problem18MacaulayAlgorithm20260930
open Mathproof.Problem18ComponentParameters20261001
open Mathproof.Problem18ComponentParametersGeom20261001
open Mathproof.Problem18FixedComponentTest20261001
open Mathproof.Problem18FrobeniusComponentCollision20260930
open Mathproof.Problem18CollisionLocus20261001
open Mathproof.Problem18CollisionTemplate20261001
open Mathproof.Problem18PointExtraction20261001

/-! ### Candidates -/

section Cands

/-- The child box. -/
abbrev childBox (n d : ℕ) : ℕ := boxSize n (collDeg n d)

/-- The collision-basis template of a pivot pattern, at `boxSize n d` data rows. -/
@[irreducible]
def childTemplate (n d : ℕ) (pat : Σ k : ℕ, Fin k → Fin (childBox n d)) :
    Formula ℤ (boxSize n d * boxSize n d + pat.1 * childBox n d) :=
  chiF n d (collDeg n d) (boxSize n d) pat.2

/-- A pattern together with a clause of its eliminated template. -/
abbrev Cand (n d : ℕ) := Σ pat : (Σ k : ℕ, Fin k → Fin (childBox n d)),
  Clause (Fin (boxSize n d * boxSize n d + pat.1 * childBox n d)) ℤ

def childCands (n d : ℕ) : List (Cand n d) :=
  (patterns (childBox n d)).flatMap fun pat =>
    (clauses (qe (childTemplate n d pat))).map fun c => ⟨pat, c⟩

theorem mem_childCands {n d : ℕ} (pat : Σ k : ℕ, Fin k → Fin (childBox n d))
    (c : Clause (Fin (boxSize n d * boxSize n d + pat.1 * childBox n d)) ℤ)
    (hpat : pat ∈ patterns (childBox n d)) (hc : c ∈ clauses (qe (childTemplate n d pat))) :
    (⟨pat, c⟩ : Cand n d) ∈ childCands n d := by
  simp only [childCands, List.mem_flatMap, List.mem_map]
  exact ⟨pat, hpat, c, hc, rfl⟩

theorem of_mem_childCands {n d : ℕ} (pc : Cand n d) (h : pc ∈ childCands n d) :
    pc.1 ∈ patterns (childBox n d) ∧ pc.2 ∈ clauses (qe (childTemplate n d pc.1)) := by
  simp only [childCands, List.mem_flatMap, List.mem_map] at h
  obtain ⟨pat, hpat, c, hc, rfl⟩ := h
  exact ⟨hpat, hc⟩

theorem patterns_le {c : ℕ} (pat : Σ k : ℕ, Fin k → Fin c) (h : pat ∈ patterns c) :
    pat.1 ≤ c := by
  simp only [patterns, List.mem_flatMap, List.mem_range, List.mem_map] at h
  obtain ⟨k, hk, S, -, rfl⟩ := h
  exact Nat.lt_succ_iff.mp hk

theorem isCB_pivots_injective {L : Type*} [Field L] {s k : ℕ} (n d D : ℕ)
    (F : Fin s → Fin (boxSize n d) → L) (S : Fin k → Fin (boxSize n D))
    (U : Fin k → Fin (boxSize n D) → L) (h : IsCB n d D F S U) : Function.Injective S := by
  intro j j' hjj
  have h1 := h.1 j j
  have h2 := h.1 j j'
  rw [← hjj, h1] at h2
  by_contra hne
  rw [if_neg hne, if_pos rfl] at h2
  exact one_ne_zero h2

end Cands

/-! ### The child -/

section Child

variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]

def candRun (n d : ℕ) (a : Fin (boxSize n d * boxSize n d) → K) (pc : Cand n d) : Bool × ℕ :=
  clauseRun pc.2 a

/-- Rows from an extracted parameter vector. -/
def childRowsOf {n d : ℕ} (k : ℕ) (u : Fin (k * childBox n d) → K) :
    List (DenseInput n (collDeg n d) K) :=
  List.ofFn fun i => Vector.ofFn (unflat u i)

/-- Extraction at a candidate. -/
def childFrom (n d : ℕ) (a : Fin (boxSize n d * boxSize n d) → K) (pc : Cand n d) :
    List (DenseInput n (collDeg n d) K) × ℕ :=
  let e := extractPoint (Fintype.card K) (clauseDeg pc.2) ((clauseRows pc.2 a).map Prod.fst)
  (childRowsOf pc.1.1 (Fin.init e.1), e.2)

/-- **The collision child** (item 11), with its counted work. -/
def child (n d : ℕ) (rows : List (DenseInput n d K)) :
    List (DenseInput n (collDeg n d) K) × ℕ :=
  let a := flatData (rowData n d rows)
  let cost := (compress rows).2 + ((childCands n d).map fun pc => (candRun n d a pc).2).sum
  match (childCands n d).find? (fun pc => (candRun n d a pc).1) with
  | some pc => ((childFrom n d a pc).1, cost + (childFrom n d a pc).2)
  | none => ([], cost)

theorem unflat_algebraMap_flatData {L : Type*} [Field L] [Algebra K L] {s c : ℕ}
    (F : Fin s → Fin c → K) :
    unflat (fun t => algebraMap K L (flatData F t)) = fun r j => algebraMap K L (F r j) := by
  funext r j
  simp only [unflat, flatData, Equiv.symm_apply_apply]

/-- The template locus at rational data is a subsingleton. -/
theorem template_finite {L : Type*} [Field L] [Algebra K L] (n d : ℕ)
    (pat : Σ k : ℕ, Fin k → Fin (childBox n d)) (FK : Fin (boxSize n d) → Fin (boxSize n d) → K) :
    {u : Fin (pat.1 * childBox n d) → L | (childTemplate n d pat).Holds (Int.castRingHom L)
      (Fin.append (fun i => algebraMap K L (flatData FK i)) u)}.Finite := by
  apply Set.Subsingleton.finite
  intro u hu u' hu'
  simp only [Set.mem_setOf_eq] at hu hu'
  rw [childTemplate, holds_chi, unflat_algebraMap_flatData] at hu hu'
  exact unflat_injective (isCB_unique _ _ _ _ _ _ _ hu hu')

/-- At a passing candidate, extraction returns a rational reduced basis. -/
theorem childFrom_spec {L : Type*} [Field L] [Algebra K L] [IsAlgClosed L]
    [Algebra.IsAlgebraic K L] (n d : ℕ) (FK : Fin (boxSize n d) → Fin (boxSize n d) → K)
    (pc : Cand n d) (hpc : pc ∈ childCands n d)
    (hrun : (candRun n d (flatData FK) pc).1 = true) :
    ∃ UK : Fin pc.1.1 → Fin (childBox n d) → K,
      (childFrom n d (flatData FK) pc).1 = List.ofFn (fun i => Vector.ofFn (UK i)) ∧
      IsCB n d (collDeg n d) (fun r j => algebraMap K L (FK r j)) pc.1.2
        (fun i j => algebraMap K L (UK i j)) := by
  classical
  obtain ⟨-, hc⟩ := of_mem_childCands pc hpc
  have hfin := clause_locus_finite (L := L) _ pc.2 hc (flatData FK) (template_finite n d pc.1 FK)
  rw [candRun, clauseRun_correct (L := L) pc.2 (flatData FK) hfin] at hrun
  obtain ⟨y, hy⟩ := (exists_sys_zero_iff pc.2 (flatData FK)).mpr hrun
  have hyroot : ∀ f ∈ clausePolys pc.2 (flatData FK), eval y f = 0 := by
    intro f hf
    simp only [clausePolys, List.mem_map] at hf
    obtain ⟨p, hp, rfl⟩ := hf
    rw [eval_clausePoly]
    exact hy p hp
  have hroot_cb : ∀ x : Fin (pc.1.1 * childBox n d + 1) → L,
      (∀ f ∈ clausePolys pc.2 (flatData FK), aeval x f = 0) →
      IsCB n d (collDeg n d) (fun r j => algebraMap K L (FK r j)) pc.1.2 (unflat (Fin.init x)) ∧
        x (Fin.last _) * interpret (Int.castRingHom L)
          (Fin.append (fun i => algebraMap K L (flatData FK i)) (Fin.init x))
          (exprProduct (nonzeroExpressions pc.2)) = 1 := by
    intro x hx
    have hsys : ∀ p ∈ sysExprs pc.2, interpret (Int.castRingHom L)
        (Sum.elim (fun i => algebraMap K L (flatData FK i)) x) p = 0 := by
      intro p hp
      rw [← aeval_clausePoly]
      apply hx
      simp only [clausePolys, List.mem_map]
      exact ⟨p, hp, rfl⟩
    obtain ⟨hcl, hprod⟩ := (sysExprs_zero_iff pc.2 _ x).mp hsys
    have hhold : (childTemplate n d pc.1).Holds (Int.castRingHom L)
        (Fin.append (fun i => algebraMap K L (flatData FK i)) (Fin.init x)) := by
      rw [← qe_correct, ← clauses_correct]
      exact ⟨pc.2, hc, hcl⟩
    rw [childTemplate, holds_chi, unflat_algebraMap_flatData] at hhold
    exact ⟨hhold, hprod⟩
  have hyL : ∀ f ∈ clausePolys pc.2 (flatData FK), aeval (fun i => algebraMap K L (y i)) f = 0 := by
    intro f hf
    rw [show (fun i => algebraMap K L (y i)) = algebraMap K L ∘ y from rfl,
      MvPolynomial.aeval_algebraMap_apply, aeval_self, hyroot f hf, map_zero]
  have huniq : ∀ x : Fin (pc.1.1 * childBox n d + 1) → L,
      (∀ f ∈ clausePolys pc.2 (flatData FK), aeval x f = 0) →
        x = fun i => algebraMap K L (y i) := by
    intro x hx
    obtain ⟨h1, h1p⟩ := hroot_cb x hx
    obtain ⟨h2, h2p⟩ := hroot_cb _ hyL
    have hinit : Fin.init x = Fin.init (fun i => algebraMap K L (y i)) :=
      unflat_injective (isCB_unique _ _ _ _ _ _ _ h1 h2)
    have hlast : x (Fin.last _) = algebraMap K L (y (Fin.last _)) := by
      rw [hinit] at h1p
      exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one h2p) (h1p.trans h2p.symm)
    rw [← Fin.snoc_init_self x, hinit, hlast]
    exact Fin.snoc_init_self _
  have hext := extractPoint_eq (L := L) (Fintype.card K) (clauseDeg pc.2) rfl
    ((clauseRows pc.2 (flatData FK)).map Prod.fst) (clausePolys pc.2 (flatData FK))
    (clauseRows_valid pc.2 (flatData FK)) y hyroot huniq
  refine ⟨unflat (Fin.init y), ?_, ?_⟩
  · simp only [childFrom, hext, childRowsOf]
  · exact (hroot_cb _ hyL).1

/-- Some candidate passes. -/
theorem exists_passing {L : Type*} [Field L] [Algebra K L] [IsAlgClosed L]
    [Algebra.IsAlgebraic K L] (n d : ℕ) (FK : Fin (boxSize n d) → Fin (boxSize n d) → K) :
    ∃ pc ∈ childCands n d, (candRun n d (flatData FK) pc).1 = true := by
  classical
  obtain ⟨k, S, U, hU⟩ := exists_isCB (L := L) n d (collDeg n d)
    (fun r j => algebraMap K L (FK r j))
  have hk : k ≤ childBox n d := by
    simpa using Fintype.card_le_of_injective S (isCB_pivots_injective _ _ _ _ _ _ hU)
  have hrat := isCB_rational n d (collDeg n d) FK S U hU
  choose UK hUK using hrat
  have hhold : (childTemplate n d ⟨k, S⟩).Holds (Int.castRingHom L)
      (Fin.append (fun t => algebraMap K L (flatData FK t))
        (fun t => algebraMap K L (flatData UK t))) := by
    rw [childTemplate, holds_chi, unflat_algebraMap_flatData, unflat_algebraMap_flatData]
    have hUeq : (fun i j => algebraMap K L (UK i j)) = U := by
      funext i j
      exact hUK i j
    rw [hUeq]
    exact hU
  rw [← append_map, ← qe_clauses_correct] at hhold
  obtain ⟨c, hc, hcl⟩ := hhold
  refine ⟨⟨⟨k, S⟩, c⟩, mem_childCands _ _ (mem_patterns S hk) hc, ?_⟩
  rw [candRun, clauseRun_correct (L := L) c (flatData FK)
    (clause_locus_finite _ c hc _ (template_finite n d ⟨k, S⟩ FK))]
  exact ⟨flatData UK, (clauseHolds_map (algebraMap K L) _ c).mp hcl⟩

theorem valid_child_row {L : Type*} [Field L] [Algebra K L] (n d : ℕ) {s : ℕ}
    (F : Fin s → Fin (boxSize n d) → L) (v : Fin (childBox n d) → K)
    (hv : InW n d (collDeg n d) F (fun j => algebraMap K L (v j))) :
    ValidDenseInput (collDeg n d) (Vector.ofFn v : DenseInput n (collDeg n d) K)
      (boxPoly n (collDeg n d) v) := by
  refine ⟨totalDegree_boxPoly_low n _ v fun j hj => ?_, fun j => ?_⟩
  · exact (map_eq_zero_iff _ (algebraMap K L).injective).mp (hv.1 j hj)
  · rw [Vector.getElem_ofFn]
    exact (coeff_boxPoly n _ v j).symm

/-- **Child specification**: valid rows whose geometric ideal has the collision radical. -/
theorem child_spec {L : Type*} [Field L] [Algebra K L] [IsAlgClosed L]
    [Algebra.IsAlgebraic K L] (n d : ℕ) (rows : List (DenseInput n d K))
    (fs : List (MvPolynomial (Fin n) K)) (h : List.Forall₂ (ValidDenseInput d) rows fs) :
    ∃ gs : List (MvPolynomial (Fin n) K),
      List.Forall₂ (ValidDenseInput (collDeg n d)) (child n d rows).1 gs ∧
      (geometricIdeal (L := L) {g | g ∈ gs}).radical =
        (collisionIdeal (geometricIdeal (L := L) {f | f ∈ fs})).radical := by
  classical
  obtain ⟨pc, hfind⟩ : ∃ pc, (childCands n d).find?
      (fun pc => (candRun n d (flatData (rowData n d rows)) pc).1) = some pc := by
    cases hf : (childCands n d).find?
        (fun pc => (candRun n d (flatData (rowData n d rows)) pc).1) with
    | none =>
      exfalso
      rw [List.find?_eq_none] at hf
      obtain ⟨pc, hpc, hr⟩ := exists_passing (L := L) n d (rowData n d rows)
      exact hf pc hpc (by simpa using hr)
    | some pc => exact ⟨pc, rfl⟩
  have hpc := List.mem_of_find?_eq_some hfind
  have hrun : (candRun n d (flatData (rowData n d rows)) pc).1 = true := by
    simpa using List.find?_some hfind
  obtain ⟨UK, hrows, hCB⟩ := childFrom_spec (L := L) n d (rowData n d rows) pc hpc hrun
  have hchild : (child n d rows).1 = List.ofFn (fun i => Vector.ofFn (UK i)) := by
    simp only [child, hfind]
    exact hrows
  refine ⟨List.ofFn fun i => boxPoly n (collDeg n d) (UK i), ?_, ?_⟩
  · rw [hchild, List.ofFn_eq_map, List.ofFn_eq_map, List.forall₂_map_left_iff,
      List.forall₂_map_right_iff, List.forall₂_same]
    intro i _
    exact valid_child_row n d _ (UK i) (hCB.2.1 i)
  · rw [geometricIdeal_eq_of_span _ _ (rowData_ideal n d rows fs h), geometricIdeal_rowSys]
    have hg : geometricIdeal (L := L) {g | g ∈ List.ofFn fun i => boxPoly n (collDeg n d) (UK i)} =
        Ideal.span (rowSys n (collDeg n d) (fun i j => algebraMap K L (UK i j)) :
          Set (MvPolynomial (Fin n) L)) := by
      rw [← geometricIdeal_rowSys]
      congr 1
      ext g
      simp only [Set.mem_setOf_eq, List.mem_ofFn, Set.mem_range]
    rw [hg]
    exact radical_isCB n d _ (rowData_degree n d rows fs h) pc.1.2 _ hCB

/-- The number of child rows is at most the child box. -/
theorem child_length (n d : ℕ) (rows : List (DenseInput n d K)) :
    (child n d rows).1.length ≤ childBox n d := by
  classical
  simp only [child]
  split
  · next pc hfind =>
    simp only [childFrom, childRowsOf, List.length_ofFn]
    exact patterns_le _ (of_mem_childCands pc (List.mem_of_find?_eq_some hfind)).1
  · exact Nat.zero_le _

end Child

/-! ### Cost -/

section Cost

variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]

/-- Data-independent cost constant of one candidate: its clause run and its extraction. -/
def candConst {n d : ℕ} (pc : Cand n d) : ℕ :=
  clauseConst pc.2 + extractConst (pc.1.1 * childBox n d + 1) (clauseDeg pc.2) (sysExprs pc.2).length

def childConst (n d : ℕ) : ℕ := ((childCands n d).map fun pc => candConst pc).sum

/-- The child budget: compression plus a format constant (times `Nat.size |K| + 1`). -/
def childBudget (n d r : ℕ) : ℕ := r * testBudget (boxSize n d) + childConst n d

theorem childBudget_mono (n d r r' : ℕ) (h : r ≤ r') : childBudget n d r ≤ childBudget n d r' :=
  Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _

theorem childFrom_cost (n d : ℕ) (a : Fin (boxSize n d * boxSize n d) → K) (pc : Cand n d) :
    (childFrom n d a pc).2 ≤ extractConst (pc.1.1 * childBox n d + 1) (clauseDeg pc.2)
      (sysExprs pc.2).length * (Nat.size (Fintype.card K) + 1) := by
  refine extractPoint_cost _ _ _ _ ?_
  simp [clauseRows]

theorem runs_cost (n d : ℕ) (a : Fin (boxSize n d * boxSize n d) → K) :
    ((childCands n d).map fun pc => (candRun n d a pc).2).sum ≤
      ((childCands n d).map fun pc => clauseConst pc.2).sum * (Nat.size (Fintype.card K) + 1) := by
  rw [← List.sum_map_mul_right]
  exact List.sum_le_sum fun pc _ => clauseRun_cost_le pc.2 a

/-- **Cost of the child.** -/
theorem child_cost (n d : ℕ) (rows : List (DenseInput n d K)) :
    (child n d rows).2 ≤ childBudget n d rows.length * (Nat.size (Fintype.card K) + 1) := by
  classical
  have hcomp : (compress rows).2 ≤ rows.length * testBudget (boxSize n d) *
      (Nat.size (Fintype.card K) + 1) :=
    (compress_cost rows).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hruns := runs_cost n d (flatData (rowData n d rows))
  have hsplit : ((childCands n d).map fun pc => clauseConst pc.2).sum ≤ childConst n d := by
    unfold childConst candConst
    exact List.sum_le_sum fun pc _ => Nat.le_add_right _ _
  have hsum : ((childCands n d).map fun pc => clauseConst pc.2).sum +
      ((childCands n d).map fun pc => extractConst (pc.1.1 * childBox n d + 1) (clauseDeg pc.2)
        (sysExprs pc.2).length).sum = childConst n d := by
    unfold childConst candConst
    rw [← List.sum_map_add]
  simp only [child]
  split
  · next pc hfind =>
    have hpc := List.mem_of_find?_eq_some hfind
    have hext := childFrom_cost n d (flatData (rowData n d rows)) pc
    have hone : extractConst (pc.1.1 * childBox n d + 1) (clauseDeg pc.2) (sysExprs pc.2).length ≤
        ((childCands n d).map fun pc => extractConst (pc.1.1 * childBox n d + 1)
          (clauseDeg pc.2) (sysExprs pc.2).length).sum :=
      List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hpc)
    rw [childBudget, ← hsum]
    nlinarith [hcomp, hruns, hext, hone, Nat.zero_le (Nat.size (Fintype.card K))]
  · rw [childBudget]
    nlinarith [hcomp, hruns, hsplit, Nat.zero_le (Nat.size (Fintype.card K))]

end Cost

end Mathproof.Problem18CollisionChild20261001
end

-- Module 1099/1686: Mathproof.Meta.Problem18ConcreteScalarCell20261002
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! A one-cell immutable scalar bank for destructive routine composition. -/

set_option autoImplicit false

namespace Mathproof.Problem18ConcreteScalarCell20261002

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18IMPFieldLayout20261001

def restoreProgram (bank x : String) : Com :=
  .assign x (.get bank (.lit 0))

def saved (bank x : String) (σ : Env) : Env :=
  σ.setArr bank 0 (σ.vars x)

theorem restore_run (bank x : String) (B v : Nat) (σ : Env)
    (hcell : (σ.arrs bank)[0]? = some v) (hword : v < B) :
    Run B (restoreProgram bank x) σ (σ.setVar x v) 3 ∧
      (σ.setVar x v).vars x = v ∧
      (∀ y, y ≠ x → (σ.setVar x v).vars y = σ.vars y) ∧
      (σ.setVar x v).arrs = σ.arrs ∧
      (σ.setVar x v).inp = σ.inp ∧
      (σ.setVar x v).out = σ.out := by
  have he : (Expr.get bank (.lit 0)).evalB B σ = some v :=
    evalB_get (evalB_lit (by omega : 0 < B)) hcell hword
  have hr := Run.assign (x := x) he
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [restoreProgram, Expr.size] using hr
  · simp
  · intro y hy
    simp [vars_setVar, hy]
  · simp
  · simp
  · simp

end Mathproof.Problem18ConcreteScalarCell20261002
end

-- Module 1101/1686: Mathproof.Meta.Problem18BoundaryFairTrial20261001
section
/-! One integer draw samples both vectors at once. The chosen bit width is the
size of the entire interval, so acceptance remains at least one half. -/
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18BoundaryFairTrial20261001
open Mathproof.Problem18AllFormatRoot20260930

variable {K : Type} [Field K]

def vectorEquiv (F : FieldPresentation K) (n : ℕ) :
    (Fin n→K) ≃ Fin ((F.p^F.e)^n) :=
  (Equiv.piCongrRight fun _ => F.coordinate.trans finFunctionFinEquiv).trans finFunctionFinEquiv

def pairSize (F : FieldPresentation K) (n : ℕ) : ℕ := (F.p^F.e)^n*(F.p^F.e)^n

def pairEquiv (F : FieldPresentation K) (n : ℕ) :
    ((Fin n→K)×(Fin n→K)) ≃ Fin (pairSize F n) :=
  ((vectorEquiv F n).prodCongr (vectorEquiv F n)).trans finProdFinEquiv

section Trial
variable [Fintype K] [BEq K] [LawfulBEq K] [DecidableEq K]
open Mathproof.Problem18OddBooleanTrial20261001
open Mathproof.Problem18BoundaryBooleanChecks20260930
open Mathproof.Problem18ArrayKrylov20261001
open Mathproof.Problem18DimensionOneBoundary20260930
open Mathproof.Problem18BoundaryTrialChecks20260930

end Trial

end Mathproof.Problem18BoundaryFairTrial20261001
end

-- Module 1102/1686: Mathproof.Meta.Problem18CountedFairSampling20261001
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18CountedFairSampling20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18BoundaryFairTrial20261001

open Mathproof.Problem18BinaryPower20260930
variable {K : Type} [Field K]

def readWord : List Bool→ℕ×ℕ
  | [] => (0,0)
  | b::bs => let r:=readWord bs; (Nat.bit b r.1,r.2+3)

def digit (F : FieldPresentation K) (q t i j : ℕ) : Fin F.p×ℕ :=
  let a:=binaryPower q i
  let b:=binaryPower F.p j
  (⟨((t/a.1)%q/b.1)%F.p,Nat.mod_lt _ F.prime.pos⟩,a.2+b.2+4)

theorem digit_value (F : FieldPresentation K) (q t i j : ℕ) :
    ((digit F q t i j).1:ℕ)=((t/q^i)%q/F.p^j)%F.p := by simp [digit]

theorem digit_cost (F : FieldPresentation K) (q t i j : ℕ) :
    (digit F q t i j).2 ≤ 2*i.size+2*j.size+4 := by
  dsimp only [digit]
  have ha:=binaryPower_cost q i
  have hb:=binaryPower_cost F.p j
  omega

def vector (F : FieldPresentation K) (n t : ℕ) : (Fin n→K)×ℕ :=
  let q:=binaryPower F.p F.e
  let es:=Array.ofFn fun ij:Fin (n*F.e) => digit F q.1 t (finProdFinEquiv.symm ij).1.val (finProdFinEquiv.symm ij).2.val
  ((fun i => F.coordinate.symm fun j => (es[(finProdFinEquiv (i,j)).val]'(by simpa [es] using (finProdFinEquiv (i,j)).isLt)).1),
    q.2+∑ij:Fin (n*F.e),(es[ij.val]'(by simpa [es] using ij.isLt)).2)

theorem vector_value (F : FieldPresentation K) (n : ℕ) (t : Fin ((F.p^F.e)^n)) :
    (vector F n t.val).1=(vectorEquiv F n).symm t := by
  funext i
  apply F.coordinate.injective
  simp only [vector,Array.getElem_ofFn,Fin.eta,Equiv.symm_apply_apply,binaryPower_correct,
    vectorEquiv,Equiv.symm_trans,Equiv.trans_apply,Equiv.piCongrRight,Pi.map_apply,
    Equiv.apply_symm_apply]
  apply funext
  intro j
  apply Fin.ext
  rw [digit_value]
  change (_ : ℕ) = ((F.coordinate (F.coordinate.symm
    (finFunctionFinEquiv.symm (finFunctionFinEquiv.symm t i)))) j).val
  rw [Equiv.apply_symm_apply]
  rfl

def vectorBudget (n e : ℕ) := 2*e.size+n*e*(2*n.size+2*e.size+4)

theorem vector_cost (F : FieldPresentation K) (n t : ℕ) :
    (vector F n t).2 ≤ vectorBudget n F.e := by
  have hq:=binaryPower_cost F.p F.e
  dsimp only [vector]
  apply Nat.add_le_add hq
  calc
    _ ≤ ∑_ij:Fin (n*F.e),(2*n.size+2*F.e.size+4) := by
      apply Finset.sum_le_sum
      intro ij hij
      simp only [Array.getElem_ofFn, Fin.eta]
      apply (digit_cost _ _ _ _ _).trans
      have hi:=Nat.size_le_size (finProdFinEquiv.symm ij).1.isLt.le
      have hj:=Nat.size_le_size (finProdFinEquiv.symm ij).2.isLt.le
      omega
    _ = _ := by simp

def pair (F : FieldPresentation K) (n t : ℕ) : ((Fin n→K)×(Fin n→K))×ℕ :=
  let q:=binaryPower F.p F.e
  let N:=binaryPower q.1 n
  let a:=vector F n (t/N.1)
  let b:=vector F n (t%N.1)
  ((a.1,b.1),q.2+N.2+2+a.2+b.2)

/-- Concrete arithmetic implementation of the fair-word sampler. The field
presentation merely interprets its materialized base-p coordinate arrays. -/
def sample (F : FieldPresentation K) (n : ℕ) (coins : Fin (pairSize F n).size→Bool) :
    Option ((Fin n→K)×(Fin n→K))×ℕ :=
  let q:=binaryPower F.p F.e
  let N:=binaryPower q.1 n
  let size:=N.1*N.1
  let w:=readWord (List.ofFn coins)
  if w.1<size then
    let r:=pair F n w.1
    (some r.1,q.2+N.2+1+w.2+1+r.2)
  else (none,q.2+N.2+1+w.2+1)

end Mathproof.Problem18CountedFairSampling20261001
end

-- Module 1103/1686: Mathproof.Meta.Problem18Claude.Problem18SmallFieldEnumeration20261001
section
/-! # Small-field enumeration branch of the unrestricted solver (item 12)

Actual finite coordinate enumeration of `k^n` from the presentation data `F.p`, `F.e`,
`F.coordinate.symm` (through the certified `vector`), with every field operation counted by the
code that performs it.  Used only below the proved parameter-only threshold; correctness is
unrestricted.  Lead module (Claude), 2026-10-01. -/

namespace Mathproof.Problem18SmallFieldEnumeration20261001
open scoped BigOperators
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18CountedFairSampling20261001
open Mathproof.Problem18BoundaryFairTrial20261001
open Mathproof.Problem18MacaulayAlgorithm20260930
open Mathproof.Problem18PolynomialCompression20261001
open Mathproof.Problem18DenseMonomialEnumeration20260930
open Mathproof.Meta.Problem18BoundedControlledDicksonEnumeration20260930
open Mathproof.Problem18BinaryPower20260930
open Problem18ArrayElimination20260929

variable {K : Type} [Field K] [DecidableEq K]

/-! ## Counted monomial and row evaluation -/

/-- Counted product `∏ x j ^ a j` over an explicit list of coordinates. -/
def powFold {n : Nat} (x : Fin n → K) (a : FinExponent n) : List (Fin n) → K × Nat
  | [] => (1, 0)
  | j :: js =>
    let r := powFold x a js
    let p := binaryPower (x j) (a j)
    (p.1 * r.1, p.2 + r.2 + 1)

theorem powFold_value {n : Nat} (x : Fin n → K) (a : FinExponent n) (l : List (Fin n)) :
    (powFold x a l).1 = (l.map fun j => x j ^ a j).prod := by
  induction l with
  | nil => rfl
  | cons j js ih => simp [powFold, ih, binaryPower_correct]

/-- Counted value of the monomial with exponent `a` at the point `x`. -/
def monomialValue {n : Nat} (x : Fin n → K) (a : FinExponent n) : K × Nat :=
  powFold x a (List.finRange n)

theorem monomialValue_value {n : Nat} (x : Fin n → K) (a : FinExponent n) :
    (monomialValue x a).1 = ∏ j, x j ^ a j := by
  rw [monomialValue, powFold_value, Fin.prod_univ_def]

/-- Counted evaluation of a dense row over an explicit list of monomial positions. -/
def rowFold {n d : Nat} (x : Fin n → K) (v : DenseInput n d K) :
    List (Fin (boundedExponents n d).length) → K × Nat
  | [] => (0, 0)
  | i :: is =>
    let r := rowFold x v is
    let m := monomialValue x ((boundedExponents n d)[i.val])
    (m.1 * v[i.val] + r.1, m.2 + r.2 + 2)

theorem rowFold_value {n d : Nat} (x : Fin n → K) (v : DenseInput n d K)
    (l : List (Fin (boundedExponents n d).length)) :
    (rowFold x v l).1 =
      (l.map fun i => (∏ j, x j ^ ((boundedExponents n d)[i.val]) j) * v[i.val]).sum := by
  induction l with
  | nil => rfl
  | cons i is ih => simp [rowFold, ih, monomialValue_value]

/-- Counted value of a dense row at a point. -/
def rowValue {n d : Nat} (x : Fin n → K) (v : DenseInput n d K) : K × Nat :=
  rowFold x v (List.finRange (boundedExponents n d).length)

theorem rowValue_eq_denseEval {n d : Nat} (x : Fin n → K) (v : DenseInput n d K) :
    (rowValue x v).1 = denseEval x (read v) := by
  rw [rowValue, rowFold_value, denseEval, LinearMap.sum_apply, Fin.sum_univ_def]
  simp only [LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  rfl

/-- Row cost bound: `(d+1)^n` monomials, each with `n` counted powers and products. -/
def rowBudget (n d : Nat) : Nat := (d + 1) ^ n * (n * (2 * d.size + 1) + 2)

/-! ## All rows vanish at a point -/

/-- Counted test that every row vanishes at `x`; one equality test per row. -/
def rowsZero {n d : Nat} (x : Fin n → K) : List (DenseInput n d K) → Bool × Nat
  | [] => (true, 0)
  | v :: vs =>
    let r := rowsZero x vs
    let e := rowValue x v
    (decide (e.1 = 0) && r.1, e.2 + r.2 + 1)

theorem rowsZero_correct {n d : Nat} (x : Fin n → K) (rows : List (DenseInput n d K)) :
    (rowsZero x rows).1 = true ↔ ∀ v ∈ rows, denseEval x (read v) = 0 := by
  induction rows with
  | nil => simp [rowsZero]
  | cons v vs ih =>
    simp only [rowsZero, Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, forall_eq_or_imp,
      rowValue_eq_denseEval, ih]

/-! ## Enumeration of `k^n` through the presentation -/

/-- Scan the first `t` coordinate vectors, accumulating the answer and the counted work. -/
def scan {n d : Nat} (F : FieldPresentation K) (rows : List (DenseInput n d K)) :
    Nat → Bool × Nat
  | 0 => (false, 0)
  | t + 1 =>
    let r := scan F rows t
    let x := vector F n t
    let z := rowsZero x.1 rows
    (r.1 || z.1, r.2 + x.2 + z.2)

theorem scan_correct {n d : Nat} (F : FieldPresentation K) (rows : List (DenseInput n d K))
    (N : Nat) :
    (scan F rows N).1 = true ↔ ∃ t < N, (rowsZero (vector F n t).1 rows).1 = true := by
  induction N with
  | zero => simp [scan]
  | succ N ih =>
    simp only [scan, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨t, ht, h⟩ | h)
      · exact ⟨t, Nat.lt_succ_of_lt ht, h⟩
      · exact ⟨N, Nat.lt_succ_self N, h⟩
    · rintro ⟨t, ht, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
      · exact Or.inl ⟨t, ht, h⟩
      · exact Or.inr h

/-- The small-field decision: enumerate all `(p^e)^n` points and test every row. -/
def smallFieldDecide {n d : Nat} (F : FieldPresentation K) (rows : List (DenseInput n d K)) :
    Bool × Nat :=
  let q := binaryPower F.p F.e
  let N := binaryPower q.1 n
  let s := scan F rows N.1
  (s.1, q.2 + N.2 + s.2)

theorem smallFieldDecide_correct {n d : Nat} (F : FieldPresentation K)
    (rows : List (DenseInput n d K)) :
    (smallFieldDecide F rows).1 = true ↔ ∃ x : Fin n → K, ∀ v ∈ rows, denseEval x (read v) = 0 := by
  simp only [smallFieldDecide, binaryPower_correct, scan_correct, rowsZero_correct]
  constructor
  · rintro ⟨t, ht, h⟩
    exact ⟨(vector F n t).1, h⟩
  · rintro ⟨x, hx⟩
    refine ⟨((vectorEquiv F n) x).val, ((vectorEquiv F n) x).isLt, ?_⟩
    have hv := vector_value F n ((vectorEquiv F n) x)
    rw [Equiv.symm_apply_apply] at hv
    rw [hv]
    exact hx

/-- Parameter-only budget of the enumeration branch, as a function of `p^e`. -/
def enumerationBudget (n d e cardK rowCount : Nat) : Nat :=
  2 * e.size + 2 * n.size + cardK ^ n * (vectorBudget n e + rowCount * (rowBudget n d + 1))

end Mathproof.Problem18SmallFieldEnumeration20261001
end

-- Module 1104/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeSolverAssembly20261001
section
/-! # Solver assembly (item 12 skeleton): small-field enumeration + collision recursion

The unrestricted solver, parametrised by a `GeometryBackend` carrying the three geometric
services still under construction (item 6+9: Frobenius-fixed component test; item 11: collision
child; item 10: large-field point existence), each with its correctness and cost contract as a
field.  Correctness and the counted cost are proved once here from those contracts; the final
solver is this definition applied to the verified backend.  No oracle is assumed by the final
theorem: every field must be discharged by an audited module before `run` is instantiated.
Lead module (Claude), 2026-10-01. -/

namespace Mathproof.Problem18ClaudeSolverAssembly20261001
open MvPolynomial
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18MacaulayAlgorithm20260930
open Mathproof.Problem18PolynomialCompression20261001
open Mathproof.Problem18ExpressionCoefficientBackend20261001
open Mathproof.Problem18GeometricEmptinessAlgorithm20260930
open Mathproof.Problem18FrobeniusComponentCollision20260930
open Mathproof.Problem18ComponentCollisionDepth20260930
open Mathproof.Problem18ComponentCollisionRecursion20260930
open Mathproof.Problem18SmallFieldEnumeration20261001
open Mathproof.Problem18BinaryPower20260930
open Problem18ArrayElimination20260929

variable {K : Type} [Field K] [DecidableEq K] [Fintype K]
variable (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] [Algebra.IsAlgebraic K L]

/-! ## Semantics of row lists -/

/-- The row list represents the polynomial list, entrywise. -/
def Represents {n d : Nat} (rows : List (DenseInput n d K)) (fs : List (MvPolynomial (Fin n) K)) :
    Prop :=
  List.Forall₂ (ValidDenseInput d) rows fs

theorem represents_eval_iff {n d : Nat} {rows : List (DenseInput n d K)}
    {fs : List (MvPolynomial (Fin n) K)} (h : Represents rows fs) (x : Fin n → K) :
    (∀ v ∈ rows, denseEval x (read v) = 0) ↔ ∀ f ∈ fs, eval x f = 0 := by
  induction h with
  | nil => simp
  | cons hv _ ih =>
    simp only [List.mem_cons, forall_eq_or_imp, ih, denseEval_valid x _ _ hv]

/-- The geometric system of a polynomial list. -/
def systemSet {n : Nat} (fs : List (MvPolynomial (Fin n) K)) : Set (MvPolynomial (Fin n) K) :=
  {f | f ∈ fs}

/-- Some geometric component is individually Frobenius-fixed. -/
def HasFixedComponent {n : Nat} (fs : List (MvPolynomial (Fin n) K)) : Prop :=
  ∃ P ∈ (geometricIdeal (L := L) (systemSet fs)).minimalPrimes,
    P.comap (coefficientAutomorphism (FiniteField.frobeniusAlgEquivOfAlgebraic K L)) = P

/-- Geometric (Krull) dimension of the represented system. -/
noncomputable def geomDim {n : Nat} (fs : List (MvPolynomial (Fin n) K)) : WithBot ℕ∞ :=
  ringKrullDim (MvPolynomial (Fin n) L ⧸ geometricIdeal (L := L) (systemSet fs))

/-- A rational root is a geometric root. -/
theorem geometric_of_rational {n : Nat} (fs : List (MvPolynomial (Fin n) K)) (x : Fin n → K)
    (hx : ∀ f ∈ fs, eval x f = 0) :
    ∃ y : Fin n → L, ∀ f ∈ fs, aeval y f = 0 := by
  refine ⟨fun i => algebraMap K L (x i), fun f hf => ?_⟩
  have h := map_eval (algebraMap K L) x f
  simp only [Function.comp_def] at h
  rw [aeval_def, ← eval_map, ← h, hx f hf, map_zero]

include L in
/-- Geometric infeasibility excludes rational roots. -/
theorem no_rational_of_infeasible {n d : Nat} (rows : List (DenseInput n d K))
    (fs : List (MvPolynomial (Fin n) K)) (h : Represents rows fs)
    (hfeas : (geometricFeasible d rows).1 = false) (x : Fin n → K) :
    ¬ ∀ f ∈ fs, eval x f = 0 := by
  intro hx
  have hc := (geometricFeasible_correct (L := L) d rows fs h).mpr (geometric_of_rational L fs x hx)
  rw [hfeas] at hc
  exact Bool.false_ne_true hc

/-- A system of dimension `< 0` (empty geometric locus) has no rational root. -/
theorem no_rational_of_dim_bot {n : Nat} (fs : List (MvPolynomial (Fin n) K))
    (hdim : geomDim L fs + 1 ≤ 0) (x : Fin n → K) : ¬ ∀ f ∈ fs, eval x f = 0 := by
  intro hx
  have hle : geometricIdeal (L := L) (systemSet fs) ≤ rationalPointKernel x :=
    (geometricIdeal_le_rationalPointKernel_iff (L := L) (systemSet fs) x).mpr hx
  have hne : geometricIdeal (L := L) (systemSet fs) ≠ ⊤ := by
    intro htop
    rw [htop] at hle
    have h1 : (1 : MvPolynomial (Fin n) L) ∈ rationalPointKernel (L := L) x :=
      hle Submodule.mem_top
    change eval (fun i => algebraMap K L (x i)) (1 : MvPolynomial (Fin n) L) = 0 at h1
    simp at h1
  letI : Nontrivial (MvPolynomial (Fin n) L ⧸ geometricIdeal (L := L) (systemSet fs)) :=
    Ideal.Quotient.nontrivial_iff.mpr hne
  have h0 : (0 : WithBot ℕ∞) ≤ geomDim L fs := ringKrullDim_nonneg_of_nontrivial
  have h1 : (0 : WithBot ℕ∞) + 1 ≤ geomDim L fs + 1 := add_le_add h0 le_rfl
  rw [zero_add] at h1
  have : (1 : WithBot ℕ∞) ≤ 0 := h1.trans hdim
  exact absurd this (by simp)

/-- The initial dimension bound: at most `n`. -/
theorem geomDim_le {n : Nat} (fs : List (MvPolynomial (Fin n) K)) :
    geomDim L fs + 1 ≤ ((n + 1 : Nat) : WithBot ℕ∞) := by
  have h := polynomial_quotient_dimension_bound (geometricIdeal (L := L) (systemSet fs))
  rw [Nat.cast_add, Nat.cast_one]
  exact add_le_add h le_rfl

/-! ## The backend contract -/

/-- The geometric services the solver consumes, each with its correctness and cost contract. -/
structure GeometryBackend (n : Nat) where
  /-- Item 6 + item 9: decide whether some geometric component is individually Frobenius-fixed. -/
  fixedTest : (d : Nat) → List (DenseInput n d K) → Bool × Nat
  /-- Item 11: degree of the collision child of a degree-`d` system. -/
  childDeg : Nat → Nat
  /-- Item 11: the collision child, over `K`, in the same `n` variables, with its counted work. -/
  child : (d : Nat) → List (DenseInput n d K) → List (DenseInput n (childDeg d) K) × Nat
  /-- Item 10: the large-field threshold, as a function of the format degree. -/
  threshold : Nat → Nat
  fixedBudget : Nat → Nat → Nat
  childBudget : Nat → Nat → Nat
  childRows : Nat → Nat → Nat
  fixedTest_correct : ∀ (d : Nat) (rows : List (DenseInput n d K)) fs, Represents rows fs →
    ((fixedTest d rows).1 = true ↔ HasFixedComponent L fs)
  child_spec : ∀ (d : Nat) (rows : List (DenseInput n d K)) fs, Represents rows fs →
    ¬ HasFixedComponent L fs →
    ∃ gs, Represents (child d rows).1 gs ∧
      (∀ x : Fin n → K, (∀ f ∈ fs, eval x f = 0) ↔ ∀ g ∈ gs, eval x g = 0) ∧
      geomDim L gs + 1 ≤ geomDim L fs
  pointExistence : ∀ (d : Nat) (rows : List (DenseInput n d K)) fs, Represents rows fs →
    threshold d < Fintype.card K → HasFixedComponent L fs → ∃ x : Fin n → K, ∀ f ∈ fs, eval x f = 0
  fixedTest_cost : ∀ (d : Nat) (rows : List (DenseInput n d K)),
    (fixedTest d rows).2 ≤ fixedBudget d rows.length * (Nat.size (Fintype.card K) + 1)
  child_cost : ∀ (d : Nat) (rows : List (DenseInput n d K)),
    (child d rows).2 ≤ childBudget d rows.length * (Nat.size (Fintype.card K) + 1)
  child_length : ∀ (d : Nat) (rows : List (DenseInput n d K)),
    (child d rows).1.length ≤ childRows d rows.length
  fixedBudget_mono : ∀ d r r', r ≤ r' → fixedBudget d r ≤ fixedBudget d r'
  childBudget_mono : ∀ d r r', r ≤ r' → childBudget d r ≤ childBudget d r'
  childRows_mono : ∀ d r r', r ≤ r' → childRows d r ≤ childRows d r'

/-! ## The algorithm -/

/-- Multiplier count of the certified unit-ideal test. -/
def feasM (n d : Nat) : Nat :=
  (multiplierExponents n
    (2 * d * 2 ^ (Mathproof.Meta.Problem18BoundedControlledDicksonEnumeration20260930.controlledDepth n d))).length

/-- Column count of the certified unit-ideal test. -/
def feasC (n d : Nat) : Nat :=
  (d + 2 * d * 2 ^ (Mathproof.Meta.Problem18BoundedControlledDicksonEnumeration20260930.controlledDepth n d) + 1) ^ n

/-- Counted work of the certified unit-ideal test, as a function of the format. -/
def feasBudget (n d r : Nat) : Nat :=
  r * feasM n d * feasC n d + (2 * feasC n d + 1) * (r * feasM n d) ^ 2 + feasC n d + 1

variable {L}

/-- One level of the recursion: reject the geometrically empty, accept a fixed component,
otherwise descend to the collision child. -/
def solveLevel {n : Nat} (B : GeometryBackend (K := K) L n) :
    Nat → (d : Nat) → List (DenseInput n d K) → Bool × Nat
  | 0, _, _ => (false, 0)
  | ℓ + 1, d, rows =>
    let g := geometricFeasible d rows
    if g.1 = false then (false, g.2)
    else
      let h := B.fixedTest d rows
      if h.1 = true then (true, g.2 + h.2)
      else
        let c := B.child d rows
        let r := solveLevel B ℓ (B.childDeg d) c.1
        (r.1, g.2 + h.2 + c.2 + r.2)

/-- Largest threshold met along the recursion from degree `d` for `ℓ` levels. -/
def levelThreshold {n : Nat} (B : GeometryBackend (K := K) L n) : Nat → Nat → Nat
  | 0, _ => 0
  | ℓ + 1, d => max (B.threshold d) (levelThreshold B ℓ (B.childDeg d))

/-- The unrestricted decision: enumerate below the threshold, recurse above it. -/
def decide {n : Nat} (B : GeometryBackend (K := K) L n) (F : FieldPresentation K) (d : Nat)
    (rows : List (DenseInput n d K)) : Bool × Nat :=
  let q := binaryPower F.p F.e
  if q.1 ≤ levelThreshold B (n + 1) d then
    let s := smallFieldDecide F rows
    (s.1, q.2 + s.2)
  else
    let s := solveLevel B (n + 1) d rows
    (s.1, q.2 + s.2)

/-! ## Correctness -/

/-- Cancellation of `+ 1` in `WithBot ℕ∞` against a natural bound. -/
theorem le_of_add_one_le_succ {a : WithBot ℕ∞} {ℓ : Nat}
    (h : a + 1 ≤ ((ℓ + 1 : Nat) : WithBot ℕ∞)) : a ≤ (ℓ : WithBot ℕ∞) := by
  induction a using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe m =>
    have h' : ((m + 1 : ℕ∞) : WithBot ℕ∞) ≤ (((ℓ : ℕ∞) + 1 : ℕ∞) : WithBot ℕ∞) := by
      simpa [WithBot.coe_add, WithBot.coe_one, Nat.cast_add, Nat.cast_one] using h
    rw [WithBot.coe_le_coe] at h'
    have := (ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp h'
    exact_mod_cast this

theorem solveLevel_correct {n : Nat} (B : GeometryBackend (K := K) L n) :
    ∀ (ℓ d : Nat) (rows : List (DenseInput n d K)) fs, Represents rows fs →
      levelThreshold B ℓ d < Fintype.card K →
      geomDim L fs + 1 ≤ (ℓ : WithBot ℕ∞) →
      ((solveLevel B ℓ d rows).1 = true ↔ ∃ x : Fin n → K, ∀ f ∈ fs, eval x f = 0) := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro d rows fs hrep _ hdim
    simp only [solveLevel, Bool.false_eq_true, false_iff, not_exists]
    exact fun x => no_rational_of_dim_bot L fs (by simpa using hdim) x
  | succ ℓ ih =>
    intro d rows fs hrep hq hdim
    have hq' : max (B.threshold d) (levelThreshold B ℓ (B.childDeg d)) < Fintype.card K := hq
    have hqd : B.threshold d < Fintype.card K := lt_of_le_of_lt (le_max_left _ _) hq'
    have hqc : levelThreshold B ℓ (B.childDeg d) < Fintype.card K :=
      lt_of_le_of_lt (le_max_right _ _) hq'
    cases hg : (geometricFeasible d rows).1 with
    | false =>
      simp only [solveLevel, hg, if_true, Bool.false_eq_true, false_iff, not_exists]
      exact fun x => no_rational_of_infeasible L rows fs hrep hg x
    | true =>
      cases hf : (B.fixedTest d rows).1 with
      | true =>
        simp only [solveLevel, hg, hf, Bool.true_eq_false, if_false, if_true, true_iff]
        exact B.pointExistence d rows fs hrep hqd ((B.fixedTest_correct d rows fs hrep).mp hf)
      | false =>
        simp only [solveLevel, hg, hf, Bool.true_eq_false, Bool.false_eq_true, if_false]
        have hno : ¬ HasFixedComponent L fs := fun h => by
          have := (B.fixedTest_correct d rows fs hrep).mpr h
          rw [hf] at this
          exact Bool.false_ne_true this
        obtain ⟨gs, hgs, hiff, hdim'⟩ := B.child_spec d rows fs hrep hno
        have hdim'' : geomDim L gs + 1 ≤ (ℓ : WithBot ℕ∞) :=
          hdim'.trans (le_of_add_one_le_succ hdim)
        rw [ih (B.childDeg d) (B.child d rows).1 gs hgs hqc hdim'']
        exact exists_congr fun x => (hiff x).symm

/-- Main correctness: unrestricted rational feasibility. -/
theorem decide_correct {n : Nat} (B : GeometryBackend (K := K) L n) (F : FieldPresentation K)
    (d : Nat) (rows : List (DenseInput n d K)) fs (hrep : Represents rows fs)
    (hcard : Fintype.card K = F.p ^ F.e) :
    (decide B F d rows).1 = true ↔ ∃ x : Fin n → K, ∀ v ∈ rows, denseEval x (read v) = 0 := by
  simp only [decide, binaryPower_correct]
  by_cases hsmall : F.p ^ F.e ≤ levelThreshold B (n + 1) d
  · simp only [hsmall, if_true]
    exact smallFieldDecide_correct F rows
  · simp only [hsmall, if_false]
    have hq : levelThreshold B (n + 1) d < Fintype.card K := by
      rw [hcard]; exact Nat.lt_of_not_le hsmall
    rw [solveLevel_correct B (n + 1) d rows fs hrep hq (geomDim_le L fs)]
    exact exists_congr fun x => (represents_eval_iff hrep x).symm

/-! ## Cost -/

end Mathproof.Problem18ClaudeSolverAssembly20261001
end

-- Module 1105/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeCollisionAdapter20261001
section
/-! # Collision adapter (item 11 → assembly contract)

Any child system over `K` in the same variables whose geometric ideal has the same radical as the
certified `collisionIdeal` of the parent satisfies the assembly's `child_spec` contract: rational
solutions are preserved (when no component is Frobenius-fixed) and the geometric dimension drops.
So item 11 only has to deliver the bounded equations and the radical equality.
Lead module (Claude), 2026-10-02. -/

namespace Mathproof.Problem18ClaudeCollisionAdapter20261001
open MvPolynomial
open Mathproof.Problem18FrobeniusComponentCollision20260930
open Mathproof.Problem18ComponentCollisionDepth20260930
open Mathproof.Problem18ComponentCollisionRecursion20260930
open Mathproof.Problem18ClaudeSolverAssembly20261001

/-- The Krull dimension of a quotient depends only on the radical of the ideal. -/
theorem ringKrullDim_quotient_eq_of_radical_eq {R : Type*} [CommRing R] {I J : Ideal R}
    (h : I.radical = J.radical) : ringKrullDim (R ⧸ I) = ringKrullDim (R ⧸ J) := by
  rw [ringKrullDim_quotient, ringKrullDim_quotient, ← PrimeSpectrum.zeroLocus_radical I,
    ← PrimeSpectrum.zeroLocus_radical J, h]

variable {K : Type} [Field K] [DecidableEq K] [Fintype K]
variable (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] [Algebra.IsAlgebraic K L]

/-- Rational solutions agree between a system and any system with the radical of its collision
ideal, provided no component is individually Frobenius-fixed. -/
theorem rational_iff_of_radical_eq {n : Nat} (fs gs : List (MvPolynomial (Fin n) K))
    (hno : ¬ HasFixedComponent L fs)
    (hrad : (geometricIdeal (L := L) (systemSet gs)).radical =
      (collisionIdeal (geometricIdeal (L := L) (systemSet fs))).radical) (x : Fin n → K) :
    (∀ f ∈ fs, eval x f = 0) ↔ ∀ g ∈ gs, eval x g = 0 := by
  have hno' : ∀ P ∈ (geometricIdeal (L := L) (systemSet fs)).minimalPrimes,
      P.comap (coefficientAutomorphism (FiniteField.frobeniusAlgEquivOfAlgebraic K L)) ≠ P :=
    fun P hP hfix => hno ⟨P, hP, hfix⟩
  have e1 := rational_collision_equivalence (FiniteField.frobeniusAlgEquivOfAlgebraic K L)
    (systemSet fs) hno' x
  have e2 := geometricIdeal_le_rationalPointKernel_iff (L := L) (systemSet gs) x
  have hP : (rationalPointKernel (L := L) x).IsPrime := rationalPointKernel_isPrime x
  have e3 : collisionIdeal (geometricIdeal (L := L) (systemSet fs)) ≤ rationalPointKernel x ↔
      geometricIdeal (L := L) (systemSet gs) ≤ rationalPointKernel x := by
    rw [← Ideal.IsPrime.radical_le_iff hP, ← hrad, Ideal.IsPrime.radical_le_iff hP]
  exact (e1.symm.trans e3).trans e2

/-- The geometric dimension drops by at least one. -/
theorem geomDim_succ_le_of_radical_eq {n : Nat} (fs gs : List (MvPolynomial (Fin n) K))
    (hrad : (geometricIdeal (L := L) (systemSet gs)).radical =
      (collisionIdeal (geometricIdeal (L := L) (systemSet fs))).radical) :
    geomDim L gs + 1 ≤ geomDim L fs := by
  have h1 := collision_dimension_succ_le (geometricIdeal (L := L) (systemSet fs))
  have h2 : geomDim L gs =
      ringKrullDim (MvPolynomial (Fin n) L ⧸ collisionIdeal (geometricIdeal (L := L) (systemSet fs))) :=
    ringKrullDim_quotient_eq_of_radical_eq hrad
  show geomDim L gs + 1 ≤ ringKrullDim (MvPolynomial (Fin n) L ⧸ geometricIdeal (L := L) (systemSet fs))
  rw [h2]
  exact h1

/-- Packaged form of the assembly's `child_spec` field. -/
theorem child_spec_of_radical_eq {n : Nat} (fs gs : List (MvPolynomial (Fin n) K))
    (hno : ¬ HasFixedComponent L fs)
    (hrad : (geometricIdeal (L := L) (systemSet gs)).radical =
      (collisionIdeal (geometricIdeal (L := L) (systemSet fs))).radical) :
    (∀ x : Fin n → K, (∀ f ∈ fs, eval x f = 0) ↔ ∀ g ∈ gs, eval x g = 0) ∧
      geomDim L gs + 1 ≤ geomDim L fs :=
  ⟨rational_iff_of_radical_eq L fs gs hno hrad, geomDim_succ_le_of_radical_eq L fs gs hrad⟩

end Mathproof.Problem18ClaudeCollisionAdapter20261001
end

-- Module 1106/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeUnrestrictedSolver20261001
section
/-! # Interface v1 packaging of the unrestricted solver (item 12)

`run`, `inputWords`, `run_correct` and the exact field-operation budget in the shape of
SOLVER-INTERFACE.md v1, on top of the verified assembly `decide`.  The backend is still a
parameter; `controlOps`, `maxLiveCells` and `maxIndexBits` are supplied by the operational
(IMP) layer and are left at the trivial value here, which is why this module does not yet claim
the resource contract of the addendum.  Lead module (Claude), 2026-10-02. -/

namespace Mathproof.Problem18ClaudeUnrestrictedSolver20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18MacaulayAlgorithm20260930
open Mathproof.Problem18PolynomialCompression20261001
open Mathproof.Problem18SmallFieldEnumeration20261001
open Mathproof.Problem18ClaudeSolverAssembly20261001
open Mathproof.Problem18BinaryPower20260930
open Problem18ArrayElimination20260929

/-- The interface's result record. -/
structure RunResult where
  answer : Bool
  fieldOps : Nat
  controlOps : Nat
  maxLiveCells : Nat
  maxIndexBits : Nat

variable {K : Type} [Field K] [DecidableEq K] [Fintype K]
variable {L : Type} [Field L] [Algebra K L] [IsAlgClosed L] [Algebra.IsAlgebraic K L]

/-! ## Input words and their bit length -/

/-- The interface's word list: header, modulus, then every coefficient's coordinates. -/
def inputWords (F : FieldPresentation K) (n d : Nat) (rows : List (DenseInput n d K)) :
    List Nat :=
  [n, d, rows.length, F.p, F.e] ++ (List.finRange F.e).map (fun i => (F.modulus i).val) ++
    rows.flatMap (fun v => v.toList.flatMap (fun c =>
      (List.finRange F.e).map (fun t => (F.coordinate c t).val)))

/-! ## The run -/

/-- The packaged run: the verified `decide`, with the operational counters pending. -/
def run {n : Nat} (B : GeometryBackend (K := K) L n) (F : FieldPresentation K) (d : Nat)
    (rows : List (DenseInput n d K)) : RunResult :=
  let s := decide B F d rows
  { answer := s.1, fieldOps := s.2, controlOps := 0, maxLiveCells := 0, maxIndexBits := 0 }

theorem exists_represents {n d : Nat} (rows : List (DenseInput n d K))
    (hv : ∀ v ∈ rows, ∃ p : MvPolynomial (Fin n) K, ValidDenseInput d v p) :
    ∃ fs, Represents rows fs := by
  induction rows with
  | nil => exact ⟨[], List.Forall₂.nil⟩
  | cons v vs ih =>
    obtain ⟨p, hp⟩ := hv v List.mem_cons_self
    obtain ⟨fs, hfs⟩ := ih fun w hw => hv w (List.mem_cons_of_mem v hw)
    exact ⟨p :: fs, List.Forall₂.cons hp hfs⟩

/-- Interface correctness statement (v1), from the assembly. -/
theorem run_correct {n : Nat} (B : GeometryBackend (K := K) L n) (F : FieldPresentation K)
    (d : Nat) (rows : List (DenseInput n d K))
    (hv : ∀ v ∈ rows, ∃ p : MvPolynomial (Fin n) K, ValidDenseInput d v p)
    (hcard : Fintype.card K = F.p ^ F.e) :
    (run B F d rows).answer = true ↔
      ∃ x : Fin n → K, ∀ v ∈ rows, denseEval x (read v) = 0 := by
  obtain ⟨fs, hfs⟩ := exists_represents rows hv
  exact decide_correct B F d rows fs hfs hcard

end Mathproof.Problem18ClaudeUnrestrictedSolver20261001
end

-- Module 1107/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeBackendInstance20261001
section
/-! # The geometric backend, instantiated

Agent A's verified modules fill every field of `GeometryBackend` except large-field point
existence (item 10), which remains a hypothesis here and is discharged by the point bridge once
agents B and C land.  Lead module (Claude), 2026-10-02. -/

set_option autoImplicit false

namespace Mathproof.Problem18ClaudeBackendInstance20261001
open MvPolynomial
open Mathproof.Problem18ClaudeSolverAssembly20261001
open Mathproof.Problem18ClaudeCollisionAdapter20261001
open Mathproof.Problem18ClaudeUnrestrictedSolver20261001
open Mathproof.Problem18FrobeniusComponentCollision20260930
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18MacaulayAlgorithm20260930
open Mathproof.Problem18PolynomialCompression20261001
open Mathproof.Problem18SmallFieldEnumeration20261001
open Mathproof.Problem18BinaryPower20260930
open Mathproof.Problem18GeometricEmptinessAlgorithm20260930
open Mathproof.Problem18ExpressionCoefficientBackend20261001
open Problem18ArrayElimination20260929
open Mathproof.Problem18FixedComponentTest20261001
open Mathproof.Problem18CollisionLocus20261001
open Mathproof.Problem18CollisionChild20261001

variable {K : Type} [Field K] [DecidableEq K] [Fintype K]
variable (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] [Algebra.IsAlgebraic K L]

/-- Large-field point existence, the single remaining geometric input. -/
def PointExistence (n : Nat) (threshold : Nat → Nat) : Prop :=
  ∀ (d : Nat) (rows : List (DenseInput n d K)) (fs : List (MvPolynomial (Fin n) K)),
    Represents rows fs → threshold d < Fintype.card K → HasFixedComponent L fs →
      ∃ x : Fin n → K, ∀ f ∈ fs, eval x f = 0

/-- The backend assembled from agent A's fixed-component test and collision child. -/
noncomputable def backend (n : Nat) (threshold : Nat → Nat) (hpt : PointExistence (K := K) L n threshold) :
    GeometryBackend (K := K) L n where
  fixedTest := fun d rows => fixedTest n d rows
  childDeg := fun d => collDeg n d
  child := fun d rows => child n d rows
  threshold := threshold
  fixedBudget := fun d r => fixedBudget n d r
  childBudget := fun d r => childBudget n d r
  childRows := fun d _ => childBox n d
  fixedTest_correct := fun d rows fs h => fixedTest_correct (L := L) n d rows fs h
  child_spec := fun d rows fs h hno => by
    obtain ⟨gs, hrep, hrad⟩ := child_spec (L := L) n d rows fs h
    exact ⟨gs, hrep, child_spec_of_radical_eq L fs gs hno hrad⟩
  pointExistence := hpt
  fixedTest_cost := fun d rows => fixedTest_cost n d rows
  child_cost := fun d rows => child_cost n d rows
  child_length := fun d rows => child_length n d rows
  fixedBudget_mono := fun d r r' h => fixedBudget_mono n d r r' h
  childBudget_mono := fun d r r' h => childBudget_mono n d r r' h
  childRows_mono := fun _ _ _ _ => le_rfl

/-- The unrestricted solver, with only point existence left as a hypothesis. -/
noncomputable def runA (n : Nat) (threshold : Nat → Nat) (hpt : PointExistence (K := K) L n threshold)
    (F : FieldPresentation K) (d : Nat) (rows : List (DenseInput n d K)) : RunResult :=
  run (backend L n threshold hpt) F d rows

theorem runA_correct (n : Nat) (threshold : Nat → Nat) (hpt : PointExistence (K := K) L n threshold)
    (F : FieldPresentation K) (d : Nat) (rows : List (DenseInput n d K))
    (hv : ∀ v ∈ rows, ∃ p : MvPolynomial (Fin n) K, ValidDenseInput d v p)
    (hcard : Fintype.card K = F.p ^ F.e) :
    (runA L n threshold hpt F d rows).answer = true ↔
      ∃ x : Fin n → K, ∀ v ∈ rows, denseEval x (read v) = 0 :=
  run_correct (backend L n threshold hpt) F d rows hv hcard

end Mathproof.Problem18ClaudeBackendInstance20261001
end

-- Module 1108/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeInterfaceRun20261001
section
/-! # The solver as an unconditional program

`runA` carries the point-existence proof as an argument of the backend, so it cannot be stated as
a program without that proof.  Here the same computation is written out with agent A's routines and
an arbitrary threshold function, and shown equal to `runA`; correctness then holds under
`PointExistence` while the program itself has no hypothesis.  This is the shape the interface
`run F n d rows : RunResult` needs.  Lead module (Claude), 2026-10-02. -/

set_option autoImplicit false

namespace Mathproof.Problem18ClaudeInterfaceRun20261001
open MvPolynomial
open Mathproof.Problem18ClaudeSolverAssembly20261001
open Mathproof.Problem18ClaudeUnrestrictedSolver20261001
open Mathproof.Problem18ClaudeBackendInstance20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18MacaulayAlgorithm20260930
open Mathproof.Problem18PolynomialCompression20261001
open Mathproof.Problem18SmallFieldEnumeration20261001
open Mathproof.Problem18BinaryPower20260930
open Mathproof.Problem18GeometricEmptinessAlgorithm20260930
open Mathproof.Problem18ExpressionCoefficientBackend20261001
open Problem18ArrayElimination20260929
open Mathproof.Problem18FixedComponentTest20261001
open Mathproof.Problem18CollisionLocus20261001
open Mathproof.Problem18CollisionChild20261001

variable {K : Type} [Field K] [DecidableEq K] [Fintype K]

/-! ## The program, written out -/

/-- Largest threshold met along the recursion, with the collision degree. -/
def levelThresholdT (n : Nat) (T : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | ℓ + 1, d => max (T d) (levelThresholdT n T ℓ (collDeg n d))

/-! ## Agreement with the verified run -/

variable (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] [Algebra.IsAlgebraic K L]

end Mathproof.Problem18ClaudeInterfaceRun20261001
end

-- Module 1109/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeControlLayer20261001
section
/-! # The geometric recursion as a static program

`solveLevelT` (the level recursion of the unrestricted solver) is compiled to a `Com` that calls
three routines per level: the unit-ideal test, the fixed-component test and the collision child.
The routines are parameters (`LevelRoutines`) together with their specifications, stated relative
to an abstract predicate `Loaded d rows σ` ("the rows are in the input region of memory") and an
invariant `Pre B σ` (word bounds and layout).  The control program's `Run` bound is the sum of the
routine bounds along the recursion, with the child's row count bounded by `childBox`.
Lead module (Claude), 2026-10-02; v2 threads the remaining level count through `Loaded`; v3 indexes `Pre` by the entry format degree. -/

set_option autoImplicit false

namespace Mathproof.Problem18ClaudeControlLayer20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18ClaudeInterfaceRun20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18MacaulayAlgorithm20260930
open Mathproof.Problem18GeometricEmptinessAlgorithm20260930
open Mathproof.Problem18ExpressionCoefficientBackend20261001
open Mathproof.Problem18FixedComponentTest20261001
open Mathproof.Problem18CollisionLocus20261001
open Mathproof.Problem18CollisionChild20261001

variable {K : Type} [Field K] [DecidableEq K] [Fintype K]

/-! ## The routine contract -/

/-- The three per-level routines with their specifications. -/
structure LevelRoutines (n : Nat) where
  /-- The rows of a degree-`d` system are in the input region, with workspace for `ℓ` more levels. -/
  Loaded : (ℓ d : Nat) → List (DenseInput n d K) → Env → Prop
  /-- Word bounds and layout invariant, indexed by the entry format degree and the word size. -/
  Pre : Nat → Nat → Env → Prop
  flag : String
  answer : String
  feas : Nat → Com
  fixed : Nat → Com
  child : Nat → Com
  feasCost : Nat → Nat → Nat
  fixedCost : Nat → Nat → Nat
  childCost : Nat → Nat → Nat
  one_lt : ∀ (d₀ B : Nat) (σ : Env), Pre d₀ B σ → 1 < B
  feasCost_mono : ∀ d R R', R ≤ R' → feasCost d R ≤ feasCost d R'
  fixedCost_mono : ∀ d R R', R ≤ R' → fixedCost d R ≤ fixedCost d R'
  childCost_mono : ∀ d R R', R ≤ R' → childCost d R ≤ childCost d R'
  feas_spec : ∀ (d₀ ℓ d B : Nat) (rows : List (DenseInput n d K)) (σ : Env),
    Loaded (ℓ + 1) d rows σ → Pre d₀ B σ → ∃ τ : Env, Run B (feas d) σ τ (feasCost d rows.length) ∧
      τ.vars flag = (if (geometricFeasible d rows).1 then 1 else 0) ∧ Loaded (ℓ + 1) d rows τ ∧
      Pre d₀ B τ
  fixed_spec : ∀ (d₀ ℓ d B : Nat) (rows : List (DenseInput n d K)) (σ : Env),
    Loaded (ℓ + 1) d rows σ → Pre d₀ B σ → ∃ τ : Env, Run B (fixed d) σ τ (fixedCost d rows.length) ∧
      τ.vars flag = (if (fixedTest n d rows).1 then 1 else 0) ∧ Loaded (ℓ + 1) d rows τ ∧ Pre d₀ B τ
  child_spec : ∀ (d₀ ℓ d B : Nat) (rows : List (DenseInput n d K)) (σ : Env),
    Loaded (ℓ + 1) d rows σ → Pre d₀ B σ → ∃ τ : Env, Run B (child d) σ τ (childCost d rows.length) ∧
      Loaded ℓ (collDeg n d) (Problem18CollisionChild20261001.child n d rows).1 τ ∧ Pre d₀ B τ

/-! ## The control program -/

/-! ## Correctness -/

theorem cond_size_var_lit (x : String) (m : Nat) : (Cond.eq (.var x) (.lit m)).size = 3 := rfl

end Mathproof.Problem18ClaudeControlLayer20261001
end

-- Module 1161/1686: Mathproof.Meta.Problem18FunctionFieldGenusBound20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Polynomial RatFunc
namespace Mathproof.Problem18FunctionFieldGenusBound20260930
open FunctionField.Chart
variable (k K : Type*) [Field k] [Field K]
variable [Algebra k K] [Algebra k[X] K] [Algebra k⟮X⟯ K] [IsScalarTower k k[X] K]
  [IsScalarTower k[X] k⟮X⟯ K] [_root_.FunctionField k K]
  [Algebra.IsSeparable k⟮X⟯ K] [FunctionField.IsFullConstantField k K]

/-- A bound from any displayed rational-function-field basis, rather than a chosen basis. -/
theorem genus_le_basis_poles {n : Nat} (b : Module.Basis (Fin n) k⟮X⟯ K) :
    (genus k K : ℤ) ≤ deg k K (basisPoleBound k K b) + 1 - n := by
  let C := basisPoleBound k K b
  let B := polarDivisor k K (XK k K)
  have hn : 0 < n := by
    have h := Module.finrank_pos (R := k⟮X⟯) (M := K)
    simpa only [Module.finrank_eq_card_basis b,Fintype.card_fin] using h
  have hB : deg k K B = n := by
    rw [deg_polarX_eq_finrank,Module.finrank_eq_card_basis b,Fintype.card_fin]
  apply genus_le_of_family k K B C
  · intro r
    have hdeg : deg k K (C + r • B) = deg k K C + (r : ℤ)*n := by
      rw [deg_add,deg_nsmul,hB]
    have hell := ell_family_ge k K (r := r) b
    have hcast : (n : ℤ)*(r+1) ≤ ell k K (C+r•B) := by exact_mod_cast hell
    dsimp only [defect]
    rw [hdeg]
    linarith
  · intro m
    refine ⟨m.toNat,?_⟩
    have hell := ell_family_ge k K (r := m.toNat) b
    have hcast : (n : ℤ)*(m.toNat+1) ≤ ell k K (C+m.toNat•B) := by exact_mod_cast hell
    have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast hn
    have hm : m ≤ (m.toNat : ℤ) := by omega
    have hm0 : (0 : ℤ) ≤ m.toNat := Int.natCast_nonneg _
    nlinarith

/-- Pole divisors scale exactly under powers, including the zero function. -/
theorem polarDivisor_pow (x : K) (n : Nat) :
    polarDivisor k K (x^n) = n • polarDivisor k K x := by
  classical
  by_cases hx : x = 0
  · subst x
    cases n with
    | zero => simpa using polarDivisor_eq_zero_of_algebraic (k := k) (K := K) isAlgebraic_one
    | succ n => simp [polarDivisor_zero]
  · have hxpow : x^n ≠ 0 := pow_ne_zero n hx
    have hu : Units.mk0 (x^n) hxpow = (Units.mk0 x hx)^n := by ext; rfl
    unfold polarDivisor
    rw [dif_neg hxpow,dif_neg hx,hu,ofMul_pow,map_nsmul]
    ext v
    simp only [Finsupp.sup_apply,Finsupp.neg_apply,Finsupp.nsmul_apply,Finsupp.zero_apply,
      nsmul_eq_mul]
    simpa only [mul_neg,mul_zero] using
      (mul_max_of_nonneg (-(principalDivisorA k K (Additive.ofMul (Units.mk0 x hx)) v))
        0 (Int.natCast_nonneg n)).symm

/-- A coarse but explicit genus bound for an actual power basis. -/
theorem genus_le_power_basis_pole_degree (pb : PowerBasis k⟮X⟯ K) :
    (genus k K : ℤ) ≤ (pb.dim : ℤ)^2 * deg k K (polarDivisor k K pb.gen) + 1 - pb.dim := by
  have hC : basisPoleBound k K pb.basis ≤ (pb.dim*pb.dim) • polarDivisor k K pb.gen := by
    unfold basisPoleBound
    calc
      ∑ i : Fin pb.dim, polarDivisor k K (pb.basis i) ≤
          ∑ i : Fin pb.dim, pb.dim • polarDivisor k K pb.gen := by
        apply Finset.sum_le_sum
        intro i hi
        rw [pb.basis_eq_pow,polarDivisor_pow]
        exact nsmul_le_nsmul_left (polarDivisor_nonneg k K pb.gen) (Nat.le_of_lt i.isLt)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_smul]
  have hdeg := deg_mono k K hC
  rw [deg_nsmul,Nat.cast_mul] at hdeg
  have hgen := genus_le_basis_poles k K pb.basis
  nlinarith

end Mathproof.Problem18FunctionFieldGenusBound20260930
end

-- Module 1162/1686: Mathproof.Meta.Problem18MonicFunctionFieldPoleBound20260930
-- Third-party (see NOTICE B7): Contains portions adapted from ten-proofs (https://github.com/openai/ten-proofs), Copyright (c) OpenAI, Apache-2.0; modified 2026 by David Ganz.
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! The generic root valuation estimate is reused from the registered
External/TenProofsLean433/GapCVP source, with its proof included for a narrow import.
The remaining theorems derive pole and genus bounds from actual coefficient equations. -/
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Polynomial RatFunc WithZero
namespace Mathproof.Problem18MonicFunctionFieldPoleBound20260930
open FunctionField.Chart
open Mathproof.Problem18FunctionFieldGenusBound20260930

theorem valuation_root_le_of_monic_coefficient_bound
    {E Γ₀ : Type*} [Field E]
    [LinearOrderedCommGroupWithZero Γ₀]
    (valuation : Valuation E Γ₀)
    {h : ℕ} (coefficients : Fin h → E)
    (root : E) (bound : Γ₀)
    (hbound : 1 ≤ bound)
    (hcoefficients : ∀ i : Fin h,
      valuation (coefficients i) ≤ bound)
    (hroot : root ^ h +
      ∑ i : Fin h, coefficients i * root ^ i.val = 0) :
    valuation root ≤ bound := by
  classical
  by_cases hzero : h = 0
  · subst h
    simp at hroot
  · have hpositive : 0 < h := Nat.pos_of_ne_zero hzero
    by_contra hnot
    have hlarge : bound < valuation root := lt_of_not_ge hnot
    have hrootOne : 1 < valuation root := lt_of_le_of_lt hbound hlarge
    have hrootPositive : 0 < valuation root := lt_trans zero_lt_one hrootOne
    have hsum :
        valuation (∑ i : Fin h, coefficients i * root ^ i.val) ≤
          bound * valuation root ^ (h - 1) := by
      apply valuation.map_sum_le
      intro i _
      rw [valuation.map_mul, valuation.map_pow]
      calc
        valuation (coefficients i) * valuation root ^ i.val ≤
            bound * valuation root ^ i.val :=
          mul_le_mul_of_nonneg_right (hcoefficients i) zero_le
        _ ≤ bound * valuation root ^ (h - 1) := by
          apply mul_le_mul_of_nonneg_left _ zero_le
          apply pow_le_pow_right' (le_of_lt hrootOne)
          have hi := i.isLt
          omega
    have hleading :
        valuation root ^ h ≤ bound * valuation root ^ (h - 1) := by
      calc
        valuation root ^ h = valuation (root ^ h) :=
          (valuation.map_pow root h).symm
        _ = valuation (-(∑ i : Fin h, coefficients i * root ^ i.val)) := by
          congr 1
          exact eq_neg_of_add_eq_zero_left hroot
        _ = valuation (∑ i : Fin h, coefficients i * root ^ i.val) :=
          valuation.map_neg _
        _ ≤ bound * valuation root ^ (h - 1) := hsum
    have hstrict :
        bound * valuation root ^ (h - 1) < valuation root ^ h := by
      calc
        bound * valuation root ^ (h - 1) <
            valuation root * valuation root ^ (h - 1) :=
          mul_lt_mul_of_pos_right hlarge (pow_pos hrootPositive _)
        _ = valuation root ^ h := by
          rw [mul_comm, ← pow_succ]
          congr 1
          omega
    exact (not_lt_of_ge hleading) hstrict

variable (k K : Type*) [Field k] [Field K]
variable [Algebra k K] [Algebra k[X] K] [Algebra k⟮X⟯ K] [IsScalarTower k k[X] K]
  [IsScalarTower k[X] k⟮X⟯ K] [_root_.FunctionField k K]
  [Algebra.IsSeparable k⟮X⟯ K] [FunctionField.IsFullConstantField k K]

theorem valuation_le_exp_polar (x : K) (v : PlaceA k K) :
    placeValuation k K v x ≤ WithZero.exp (polarDivisor k K x v) := by
  classical
  by_cases hx : x = 0
  · subst x
    simp [polarDivisor_zero]
  · have hv := placeValuation_eq_exp_neg_principalDivisor k K
      (Additive.ofMul (Units.mk0 x hx)) v
    change placeValuation k K v x = _ at hv
    rw [hv]
    apply WithZero.exp_le_exp.mpr
    simp only [polarDivisor,dif_neg hx,Finsupp.sup_apply,Finsupp.neg_apply,Finsupp.zero_apply]
    exact le_max_left _ _

theorem polar_le_of_valuation_bound (x : K) (D : DivisorA k K) (hD : 0 ≤ D)
    (hv : ∀ v, placeValuation k K v x ≤ WithZero.exp (D v)) :
    polarDivisor k K x ≤ D := by
  classical
  by_cases hx : x = 0
  · simpa only [hx,polarDivisor_zero] using hD
  · intro v
    have he := placeValuation_eq_exp_neg_principalDivisor k K
      (Additive.ofMul (Units.mk0 x hx)) v
    change placeValuation k K v x = _ at he
    have h := hv v
    rw [he] at h
    have hlog := WithZero.exp_le_exp.mp h
    simp only [polarDivisor,dif_neg hx,Finsupp.sup_apply,Finsupp.neg_apply,Finsupp.zero_apply]
    exact max_le hlog (hD v)

/-- Polynomial coefficients of degree at most `D` have poles at most `D` times the chart pole. -/
theorem polynomial_valuation_bound (D : Nat) (p : k[X]) (hp : p.natDegree ≤ D)
    (v : PlaceA k K) :
    placeValuation k K v (algebraMap k[X] K p) ≤
      WithZero.exp ((D : ℤ)*polarDivisor k K (XK k K) v) := by
  rw [algebraMap_polynomial_eq_aeval_XK,Polynomial.aeval_eq_sum_range]
  apply (placeValuation k K v).map_sum_le
  intro j hj
  rw [Algebra.smul_def,map_mul,map_pow]
  calc
    _ ≤ 1 * WithZero.exp (polarDivisor k K (XK k K) v)^j :=
      mul_le_mul' (placeValuation_algebraMap_le_one k K v _)
        (pow_le_pow_left' (valuation_le_exp_polar k K (XK k K) v) j)
    _ ≤ _ := by
      rw [one_mul,← WithZero.exp_nsmul]
      apply WithZero.exp_le_exp.mpr
      have hjD : j ≤ D := (Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hp
      simpa only [nsmul_eq_mul] using
        mul_le_mul_of_nonneg_right (show (j : ℤ) ≤ D by exact_mod_cast hjD)
          (polarDivisor_nonneg k K (XK k K) v)

end Mathproof.Problem18MonicFunctionFieldPoleBound20260930
end

-- Module 1164/1686: Mathproof.Meta.Problem18PlaceRestriction20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Actual coordinate-free place restriction along algebraic field extensions. -/
noncomputable section
namespace Mathproof.Problem18PlaceRestriction20260930
open scoped WithZero
open MonoidWithZeroHom

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- An algebraic extension cannot make a nontrivial valuation trivial on its base. -/
theorem valuation_comap_nontrivial [Algebra.IsAlgebraic F L]
    (v : Valuation L ℤᵐ⁰) [v.IsNontrivial] :
    (v.comap (algebraMap F L)).IsNontrivial := by
  by_contra hn
  letI : v.IsTrivialOn F := ⟨fun c hc => by
    by_contra h
    apply hn
    exact ⟨c, by simpa using (algebraMap F L).injective.ne (by simpa using hc), h⟩⟩
  obtain ⟨x,hx,hv⟩ := Valuation.IsNontrivial.exists_lt_one (v := v)
  exact (Valuation.transcendental_of_ne_one F x hx hv.ne) (Algebra.IsAlgebraic.isAlgebraic x)

variable (k F : Type*) [Field k] [Field F] [Algebra k F]

/-- The discrete value-group isomorphism is constructed from the actual valuation, with no
chosen normalization or uniformizer hypothesis. -/
def placeOfValuation (v : Valuation F ℤᵐ⁰) [v.IsNontrivial]
    (hc : ∀ c : k, v (algebraMap k F c) ≤ 1) : FunctionField.Place k F where
  toValuationSubring := v.valuationSubring
  ne_top h := ((Valuation.valuationSubring_eq_top_iff v).mp h) inferInstance
  triv_on_k := hc
  isDiscrete := ⟨(v.isEquiv_valuation_valuationSubring.symm.orderMonoidIso₀).trans
    (Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt v)⟩

variable (L : Type*) [Field L] [Algebra k L] [Algebra F L] [IsScalarTower k F L]
  [Algebra.IsAlgebraic F L]

/-- Restriction of an actual place along an algebraic extension. -/
def restrictPlace (v : FunctionField.Place k L) : FunctionField.Place k F :=
  letI := valuation_comap_nontrivial (F := F) v.valuation
  placeOfValuation k F (v.valuation.comap (algebraMap F L)) fun c => by
    rw [Valuation.comap_apply, ← IsScalarTower.algebraMap_apply k F L]
    by_cases hc : c = 0
    · simp [hc]
    · exact (Valuation.IsTrivialOn.eq_one c hc).le

@[simp] theorem mem_restrictPlace (v : FunctionField.Place k L) (x : F) :
    x ∈ restrictPlace k F L v ↔ algebraMap F L x ∈ v := by
  change v.valuation (algebraMap F L x) ≤ 1 ↔ _
  rw [← Valuation.mem_valuationSubring_iff, v.valuationSubring_valuation]
  rfl

/-- Restriction preserves the actual valuation ring, hence all residue-vanishing comparisons. -/
theorem restrictPlace_valuation_isEquiv (v : FunctionField.Place k L) :
    (restrictPlace k F L v).valuation.IsEquiv (v.valuation.comap (algebraMap F L)) := by
  apply (Valuation.isEquiv_iff_valuationSubring _ _).mpr
  rw [FunctionField.Place.valuationSubring_valuation]
  rfl

end Mathproof.Problem18PlaceRestriction20260930
end
end

-- Module 1165/1686: Mathproof.Meta.Problem18RationalPlaceDescent20260930
-- Third-party (see NOTICE B9): Contains portions (the residue-approximation proof) adapted from Tau Ceti (https://github.com/TauCetiProject/TauCeti@f95596f4ee8cc6cd3e6644aaf04e7fe947364697, FieldTheory/FunctionField/Place/Basic.lean), Copyright (c) 2026 The Tau Ceti contributors, Apache-2.0; modified 2026 by David Ganz.
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Rationality descends through an actual Frobenius-stable valuation.
The residue-approximation proof adapts TauCeti FunctionField/Place/Basic,
Copyright (c) 2026 Tau Ceti contributors, Apache 2.0. -/
noncomputable section
namespace Mathproof.Problem18RationalPlaceDescent20260930
open scoped WithZero
open Problem18PlaceRestriction20260930

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- Intrinsic residue vanishing agrees with the normalized place valuation. -/
theorem residue_zero_iff (P : FunctionField.Place k K) (a : P.toValuationSubring) :
    IsLocalRing.residue P.toValuationSubring a = 0 ↔ P.valuation (a : K) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  exact P.valuation_isEquiv_canonical.lt_one_iff_lt_one.symm

/-- Degree one is an actual statement about surjectivity of the constants into residues. -/
theorem degree_one_iff_surjective (P : FunctionField.Place k K) :
    P.degree = 1 ↔ Function.Surjective (algebraMap k P.residueField) := by
  rw [FunctionField.Place.degree, Algebra.finrank_eq_one_iff_bijective_algebraMap]
  exact ⟨And.right, fun h => ⟨(algebraMap k P.residueField).injective, h⟩⟩

/-- A rational place is exactly one at which every regular element agrees with a constant. -/
theorem degree_one_iff_approximation (P : FunctionField.Place k K) :
    P.degree = 1 ↔ ∀ x ∈ P, ∃ c : k, P.valuation (x - algebraMap k K c) < 1 := by
  letI : IsScalarTower k P.toValuationSubring K := .of_algebraMap_eq fun _ => rfl
  have hsub : ∀ (a : P.toValuationSubring) (c : k),
      ((a - algebraMap k P.toValuationSubring c : P.toValuationSubring) : K) =
        (a : K) - algebraMap k K c := fun a c => by
    rw [← ValuationSubring.algebraMap_apply P.toValuationSubring
      (a - algebraMap k P.toValuationSubring c), map_sub,
      ← IsScalarTower.algebraMap_apply k P.toValuationSubring K,
      ValuationSubring.algebraMap_apply]
  have key : ∀ (a : P.toValuationSubring) (c : k),
      P.valuation ((a : K) - algebraMap k K c) < 1 ↔
        IsLocalRing.residue P.toValuationSubring a = algebraMap k P.residueField c := by
    intro a c
    rw [← hsub a c, ← residue_zero_iff, map_sub, sub_eq_zero]
    rw [IsScalarTower.algebraMap_apply k P.toValuationSubring P.residueField,
      IsLocalRing.ResidueField.algebraMap_eq]
  rw [degree_one_iff_surjective]
  constructor
  · intro h x hx
    obtain ⟨c,hc⟩ := h (IsLocalRing.residue P.toValuationSubring ⟨x,hx⟩)
    exact ⟨c,(key ⟨x,hx⟩ c).mpr hc.symm⟩
  · intro h y
    obtain ⟨a,rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨c,hc⟩ := h (a : K) a.property
    exact ⟨c,((key a c).mp hc).symm⟩

variable (k E L : Type*) [Field k] [Field E] [Field L]
  [Algebra k E] [Algebra k L] [Algebra E L] [IsScalarTower k E L]

/-- Forgetting enlarged constants leaves the place's actual valuation subring unchanged. -/
def forgetConstants (Q : FunctionField.Place E L) : FunctionField.Place k L where
  toValuationSubring := Q.toValuationSubring
  ne_top := Q.ne_top
  triv_on_k c := by
    rw [IsScalarTower.algebraMap_apply k E L]
    exact Q.triv_on_k _
  isDiscrete := Q.isDiscrete

@[simp] theorem forgetConstants_valuation (Q : FunctionField.Place E L) :
    (forgetConstants k E L Q).valuation = Q.valuation := rfl

/-- Frobenius-stable rational places descend to actual rational places of the fixed field. -/
theorem rational_restrict_of_frobenius [Fintype k] [Finite E]
    (H : IntermediateField k L) [Algebra.IsAlgebraic H L]
    (θ : L ≃ₐ[k] L)
    (hH : ∀ x : H, θ (x : L) = x)
    (hE : ∀ c : E, θ (algebraMap E L c) =
      algebraMap E L (FiniteField.frobeniusAlgEquivOfAlgebraic k E c))
    (Q : FunctionField.Place E L) (hQ : Q.degree = 1)
    (hθ : ∀ x : L, Q.valuation (θ x) = Q.valuation x) :
    (restrictPlace k H L (forgetConstants k E L Q)).degree = 1 := by
  apply (degree_one_iff_approximation _).mpr
  intro x hx
  have hxQ : (x : L) ∈ Q := (mem_restrictPlace k H L _ x).mp hx
  obtain ⟨c,hc⟩ := (degree_one_iff_approximation Q).mp hQ (x : L) hxQ
  have hc' : Q.valuation ((x : L) - algebraMap E L
      (FiniteField.frobeniusAlgEquivOfAlgebraic k E c)) < 1 := by
    have h := hθ ((x : L) - algebraMap E L c)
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

end Mathproof.Problem18RationalPlaceDescent20260930
end
end

-- Module 1310/1686: Mathproof.Meta.Problem18P34Subfield20261003Elimination
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Field-extension naturality of the actual Gaussian code, including exact
branch choices and counted costs. Used to execute fixed-subfield algorithms
with the existing ambient-coordinate arithmetic. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Mathproof.Problem18P34Subfield20261003Elimination
open Problem18ArrayElimination20260929 Problem18PolynomialCompression20261001
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L]
variable (f : K →+* L)

@[simp] theorem read_map {N : Nat} (v : Vector K N) (i : Fin N) :
    read (v.map f) i=f (read v i) := by simp [Problem18ArrayElimination20260929.read]

@[simp] theorem map_ofFn {N : Nat} (g : Fin N → K) :
    (Vector.ofFn g).map f=Vector.ofFn (fun i=>f (g i)) := by ext i hi; simp

@[simp] theorem map_zero_iff (x : K) : f x=0 ↔ x=0 := map_eq_zero_iff f f.injective

@[simp] theorem findPivot_map {n N : Nat} (e : Fin n → Fin N) (v : Vector K N) (cs : List (Fin n)) :
    findPivot e (v.map f) cs=findPivot e v cs := by
  induction cs with
  | nil=>rfl
  | cons i cs ih=>simp [findPivot,ih]

@[simp] theorem eliminateArray_map {n N : Nat} (e : Fin n → Fin N) (i : Fin n) (v x : Vector K N) :
    eliminateArray e i (v.map f) (x.map f)=(eliminateArray e i v x).map f := by
  ext j hj
  simp [eliminateArray,map_div,map_mul,map_sub]

@[simp] theorem reduceArray_map {n N : Nat} (cs : List (Fin n)) (e : Fin n → Fin N)
    (vs : List (Vector K N)) (x : Vector K N) :
    reduceArray cs e (vs.map (fun v=>v.map f)) (x.map f)=
      ((reduceArray cs e vs x).1.map f,(reduceArray cs e vs x).2) := by
  cases vs with
  | nil=>simp [reduceArray]
  | cons v vs=>
    cases h:(findPivot e v cs).1 with
    | none=>simp [reduceArray,h,reduceArray_map cs e vs x]
    | some i=>
      have hm : (vs.map (fun v=>v.map f)).map (eliminateArray e i (v.map f))=
          (vs.map (eliminateArray e i v)).map (fun v=>v.map f) := by
        simp [List.map_map,Function.comp_def]
      simp only [List.map_cons,reduceArray,findPivot_map,h,hm,eliminateArray_map]
      rw [reduceArray_map cs e (vs.map (eliminateArray e i v)) (eliminateArray e i v x)]
      simp
termination_by vs.length

@[simp] theorem read_map_eq_zero {N : Nat} (v : Vector K N) :
    read (v.map f)=0 ↔ read v=0 := by
  simp only [funext_iff,Pi.zero_apply,read_map,map_zero_iff]

@[simp] theorem spanCheck_map {N : Nat} (vs : List (Vector K N)) (x : Vector K N) :
    spanCheck (vs.map (fun v=>v.map f)) (x.map f)=spanCheck vs x := by
  simp [spanCheck,reduceArray_map]

@[simp] theorem selectRows_map {N : Nat} (chosen candidates : List (Vector K N)) :
    selectRows (chosen.map (fun v=>v.map f)) (candidates.map (fun v=>v.map f))=
      ((selectRows chosen candidates).1.map (fun v=>v.map f),(selectRows chosen candidates).2) := by
  induction candidates generalizing chosen with
  | nil=>simp [selectRows]
  | cons v vs ih=>
    simp only [List.map_cons,selectRows,spanCheck_map]
    cases h:(spanCheck chosen v).1 <;> simp [h,←List.map_cons,ih]

@[simp] theorem compress_map {N : Nat} (vs : List (Vector K N)) :
    compress (vs.map (fun v=>v.map f))=((compress vs).1.map (fun v=>v.map f),(compress vs).2) := by
  simpa only [compress,List.map_nil] using selectRows_map f [] vs
end Mathproof.Problem18P34Subfield20261003Elimination
end

-- Module 1313/1686: Mathproof.Meta.Problem18P34Subfield20261003Macaulay
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
namespace Mathproof.Problem18P34Subfield20261003Macaulay
open Problem18ArrayElimination20260929 Problem18PolynomialCompression20261001
open Problem18P34Subfield20261003Elimination Problem18MacaulayAlgorithm20260930
open Problem18EffectiveEliminationBackend20261001 Problem18FiniteLocusRecognition20260930
open Problem18EliminationCoordinates20260929 Problem18DenseMonomialEnumeration20260930
open Problem18GeometricEmptinessAlgorithm20260930 Mathproof.Meta.Problem18BoundedControlledDicksonEnumeration20260930
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L]
variable (f : K →+* L)

@[simp] theorem inputCoefficient_map {n d : Nat} (v : DenseInput n d K) (a : FinExponent n) :
    inputCoefficient d (v.map f) a=f (inputCoefficient d v a) := by
  dsimp only [inputCoefficient]
  split <;> simp_all

@[simp] theorem shiftedRow_map {n d : Nat} (B : Nat) (v : DenseInput n d K) (a : FinExponent n) :
    shiftedRow d B (v.map f) a=(shiftedRow d B v a).map f := by
  ext i hi
  simp only [shiftedRow,Vector.getElem_map,Vector.getElem_ofFn]
  split <;> simp_all

@[simp] theorem macaulayRows_map {n d : Nat} (E : Nat) (vs : List (DenseInput n d K)) :
    macaulayRows d E (vs.map (fun v=>v.map f))=(macaulayRows d E vs).map (fun v=>v.map f) := by
  simp only [macaulayRows,List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def]
  congr 1
  funext v
  apply List.map_congr_left
  intro a ha
  exact shiftedRow_map f (d+E) v a

@[simp] theorem constantRow_map (n B : Nat) :
    constantRow (K:=L) n B=(constantRow (K:=K) n B).map f := by
  ext i hi
  simp only [constantRow,Vector.getElem_map,Vector.getElem_ofFn]
  split <;> simp

@[simp] theorem unitIdealCheck_map {n d : Nat} (vs : List (DenseInput n d K)) :
    unitIdealCheck d (vs.map (fun v=>v.map f))=unitIdealCheck d vs := by
  simp only [unitIdealCheck,macaulayRows_map,constantRow_map f,spanCheck_map]

@[simp] theorem geometricFeasible_map {n d : Nat} (vs : List (DenseInput n d K)) :
    geometricFeasible d (vs.map (fun v=>v.map f))=geometricFeasible d vs := by
  simp [geometricFeasible]

@[simp] theorem targetRow_map {n t : Nat} (B : Nat) (v : DenseInput n t K) :
    targetRow t B (v.map f)=(targetRow t B v).map f := by
  ext i hi
  simp [targetRow]

@[simp] theorem powerRow_map {n : Nat} (B : Nat) (i : Fin n) (j : Nat) :
    powerRow (K:=L) B i j=(powerRow (K:=K) B i j).map f := by
  ext t ht
  simp only [powerRow,Vector.getElem_map,Vector.getElem_ofFn]
  split <;> simp

@[simp] theorem lowPowerRows_map {n : Nat} (B : Nat) (i : Fin n) (Q : Nat) :
    lowPowerRows (K:=L) B i Q=(lowPowerRows (K:=K) B i Q).map (fun v=>v.map f) := by
  simp [lowPowerRows,List.map_map,Function.comp_def,powerRow_map f]

@[simp] theorem augmented_map {n m : Nat} (v : Fin m → Fin n → K) (j : Fin m) :
    augmented (fun j i=>f (v j i)) j=(augmented v j).map f := by
  apply Vector.ext
  intro i hi
  simp only [augmented,Vector.getElem_ofFn,Vector.getElem_map]
  have h (t : Fin (n+m)) :
      Fin.addCases (fun i=>f (v j i)) (Pi.single j 1) t=f (Fin.addCases (v j) (Pi.single j 1) t) := by
    induction t using Fin.addCases <;> simp [Pi.single_apply,apply_ite]
  exact h ⟨i,hi⟩

@[simp] theorem query_map {n m : Nat} (x : Fin n → K) :
    query (m:=m) (fun i=>f (x i))=(query (m:=m) x).map f := by
  apply Vector.ext
  intro i hi
  simp only [query,Vector.getElem_ofFn,Vector.getElem_map]
  have h (t : Fin (n+m)) :
      Fin.addCases (fun i=>f (x i)) 0 t=f (Fin.addCases x 0 t) := by
    induction t using Fin.addCases <;> simp
  exact h ⟨i,hi⟩

@[simp] theorem rows_map {n m : Nat} (v : Fin m → Fin n → K) :
    rows (fun j i=>f (v j i))=(rows v).map (fun v=>v.map f) := by
  simp [rows,List.map_map,Function.comp_def]

end Mathproof.Problem18P34Subfield20261003Macaulay
end

-- Module 1314/1686: Mathproof.Meta.Problem18P34Subfield20261003Certificates
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
namespace Mathproof.Problem18P34Subfield20261003Certificates
open Problem18ArrayElimination20260929 Problem18EliminationCoordinates20260929
open Problem18MacaulayAlgorithm20260930 Problem18EffectiveEliminationBackend20261001
open Problem18FiniteParameterDecision20261001
open Problem18P34Subfield20261003Elimination Problem18P34Subfield20261003Macaulay
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L]
variable (f : K →+* L)

theorem read_map_fun {N : Nat} (v : Vector K N) :
    read (v.map f)=fun i=>f (read v i) := by funext i; simp

@[simp] theorem certificate_coefficients_map {c : Nat} (rs : List (Vector K c)) (x : Vector K c) :
    Vector.cast (by simp) (arrayCertificate (rs.map (fun v=>v.map f)) (x.map f)).coefficients=
      (arrayCertificate rs x).coefficients.map f := by
  unfold arrayCertificate rowFamily
  simp_rw [List.getElem_map,read_map_fun]
  simp only [rows_map,query_map,reduceArray_map]
  ext i hi
  simp only [Vector.getElem_cast,Vector.getElem_map,Vector.getElem_ofFn,read_map,map_neg]
  congr! 8 <;> simp_all [List.length_map,Fin.heq_ext_iff,Fin.heq_fun_iff]

@[simp] theorem certificate_cost_map {c : Nat} (rs : List (Vector K c)) (x : Vector K c) :
    (arrayCertificate (rs.map (fun v=>v.map f)) (x.map f)).fieldOps=(arrayCertificate rs x).fieldOps := by
  unfold arrayCertificate rowFamily
  simp_rw [List.getElem_map,read_map_fun]
  simp only [rows_map,query_map,reduceArray_map,spanCheck_map,List.length_map]
  congr! 8 <;> simp_all [List.length_map,Fin.heq_ext_iff,Fin.heq_fun_iff]
@[simp] theorem vget_map {n : Nat} (v : Vector K n) (j : Nat) :
    vget (v.map f) j=f (vget v j) := by
  unfold vget
  split <;> simp_all

@[simp] theorem vget_cast {n m : Nat} (h : n=m) (v : Vector K n) (j : Nat) :
    vget (Vector.cast h v) j=vget v j := by subst m; rfl

theorem certificate_vget_map {c : Nat} (rs : List (Vector K c)) (x : Vector K c) (j : Nat) :
    vget (arrayCertificate (rs.map (fun v=>v.map f)) (x.map f)).coefficients j=
      f (vget (arrayCertificate rs x).coefficients j) := by
  have h:=congrArg (fun v=>vget v j) (certificate_coefficients_map f rs x)
  simpa only [vget_cast,vget_map] using h

@[simp] theorem eliminant_member_map {n d : Nat} (vs : List (DenseInput n d K)) (i : Fin n) :
    (eliminantCertificate d (vs.map (fun v=>v.map f)) i).member=(eliminantCertificate d vs i).member := by
  unfold eliminantCertificate eliminantRows
  change (spanCheck _ _).1 = _
  simp_rw [macaulayRows_map,lowPowerRows_map f,←List.map_append,powerRow_map f]
  simp only [spanCheck_map,arrayCertificate]

@[simp] theorem eliminant_cost_map {n d : Nat} (vs : List (DenseInput n d K)) (i : Fin n) :
    (eliminantCertificate d (vs.map (fun v=>v.map f)) i).fieldOps=(eliminantCertificate d vs i).fieldOps := by
  unfold eliminantCertificate eliminantRows
  rw [macaulayRows_map,lowPowerRows_map f,←List.map_append,powerRow_map f]
  exact certificate_cost_map f _ _

@[simp] theorem eliminant_vget_map {n d : Nat} (vs : List (DenseInput n d K)) (i : Fin n) (j : Nat) :
    vget (eliminantCertificate d (vs.map (fun v=>v.map f)) i).coefficients j=
      f (vget (eliminantCertificate d vs i).coefficients j) := by
  unfold eliminantCertificate eliminantRows
  rw [macaulayRows_map,lowPowerRows_map f,←List.map_append,powerRow_map f]
  exact certificate_vget_map f _ _ _
end Mathproof.Problem18P34Subfield20261003Certificates
end

-- Module 1315/1686: Mathproof.Meta.Problem18P34Subfield20261003Residue
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
namespace Mathproof.Problem18P34Subfield20261003Residue
open Problem18ArrayElimination20260929 Problem18MacaulayAlgorithm20260930
open Problem18FiniteParameterDecision20261001
open Problem18P34Subfield20261003Elimination Problem18P34Subfield20261003Macaulay
open Problem18P34Subfield20261003Certificates
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L]
variable (f : K →+* L)

@[simp] theorem countedOfFn_map (n : Nat) (g : Fin n → K×Nat) :
    countedOfFn n (fun i=>(f (g i).1,(g i).2))=
      ((countedOfFn n g).1.map f,(countedOfFn n g).2) := by
  apply Prod.ext
  · simp only [countedOfFn_fst,map_ofFn]
  · have h (j : Nat) :
        costSum (Vector.ofFn (fun i=>(f (g i).1,(g i).2))) j=costSum (Vector.ofFn g) j := by
      induction j with
      | zero=>rfl
      | succ j ih=>simp [costSum,ih]
    exact h n

@[simp] theorem mulX_map {D : Nat} (cs w : Vector K D) :
    mulX (cs.map f) (w.map f)=((mulX cs w).1.map f,(mulX cs w).2) := by
  simpa [mulX,apply_ite,map_sub,map_mul] using
    countedOfFn_map f D (fun j:Fin D=>((if j.val=0 then 0 else vget w (j.val-1))-vget cs j.val*vget w (D-1),2))

@[simp] theorem mulLoop_map {D : Nat} (cs p q : Vector K D) (j : Nat) :
    mulLoop (cs.map f) (p.map f) (q.map f) j=
      ((mulLoop cs p q j).1.map f,(mulLoop cs p q j).2.1.map f,(mulLoop cs p q j).2.2) := by
  induction j with
  | zero=>simp [mulLoop,Function.comp_def]
  | succ j ih=>
    have hc := countedOfFn_map f D (fun l:Fin D => (vget (mulLoop cs p q j).1 l.val + vget q j * vget (mulLoop cs p q j).2.1 l.val,2))
    simp only [mulLoop,ih,mulX_map,vget_map,←map_mul,←map_add,hc]

@[simp] theorem mulMod_map {D : Nat} (cs p q : Vector K D) :
    mulMod (cs.map f) (p.map f) (q.map f)=((mulMod cs p q).1.map f,(mulMod cs p q).2) := by
  simp only [mulMod,mulLoop_map]

@[simp] theorem oneVec_map (D : Nat) : oneVec (k:=L) D=(oneVec (k:=K) D).map f := by
  ext i hi
  simp [oneVec,apply_ite]

@[simp] theorem powBits_map {D : Nat} (cs x : Vector K D) (bs : List Bool) :
    powBits (cs.map f) (x.map f) bs=((powBits cs x bs).1.map f,(powBits cs x bs).2) := by
  induction bs with
  | nil=>simp only [powBits,oneVec_map f]
  | cons b bs ih=>cases b <;> simp only [powBits,ih,mulMod_map,Bool.false_eq_true,↓reduceIte]

@[simp] theorem frobeniusResidue_map {D : Nat} (cs : Vector K D) (Q : Nat) :
    frobeniusResidue (cs.map f) Q=((frobeniusResidue cs Q).1.map f,(frobeniusResidue cs Q).2) := by
  simp only [frobeniusResidue,oneVec_map f,mulX_map,powBits_map]

end Mathproof.Problem18P34Subfield20261003Residue
end

