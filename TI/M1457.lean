/-
Copyright (c) 2026 David Ganz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported to the module system in 2026. For third-party work see NOTICE.
-/
module
public import TI.M1301
public import TI.M1371

@[expose] public section
set_option linter.all false

-- Module 1477/1686: Mathproof.Meta.Problem18P34AssemblyMatrixUnitResults20261003
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18P34AssemblyMatrixUnitResults20261003
open Matrix Problem18BoundedComputedPreprocessing20261001
open Problem18P34Frontend20261003UnitaryTemplates
open Problem18UnitaryRootField20260930 Problem18BoundedUnitarySystem20261001
open Problem18BoundedKernelGramBridge20260930 Problem18EliminationKernelFamily20261001
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {a b c q : Nat}

abbrev plain (A : Matrix (Fin c) (Fin a×Fin b) K) :=
  Problem18P34Frontend20261003UnitarySystem.matrix A

@[simp] theorem block0 (d : UnitaryFieldData (K:=K) q) (A G : Matrix (Fin c) (Fin a×Fin b) K) (i j : Fin (a*b)) :
    data d A G (0,i,j)=Problem18P34Frontend20261003Padding.padded (plain A) i j :=rfl

@[simp] theorem block1 (d : UnitaryFieldData (K:=K) q) (A G : Matrix (Fin c) (Fin a×Fin b) K) (i j : Fin (a*b)) :
    data d A G (1,i,j)=matrixKernelFamily (plain G) i j :=by
  simp only [data,Problem18BoundedUnitarySystem20261001.kernelFamily,Problem18BoundedComputedPreprocessing20261001.computedKernel,unencode,plain,
    Problem18P34Frontend20261003UnitarySystem.matrix,Function.comp_def]
  exact congrArg (matrixKernelFamily (plain G) i) (finProdFinEquiv.apply_symm_apply j)

@[simp] theorem block2 (d : UnitaryFieldData (K:=K) q) (A G : Matrix (Fin c) (Fin a×Fin b) K) (i j : Fin (a*b)) :
    data d A G (2,i,j)=((plain A).transpose.map (fun x=>x^q)*plain A) i j :=by
  simp [data,plain,Problem18P34Frontend20261003UnitarySystem.matrix,
    Problem18BoundedUnitarySystem20261001.gram,Matrix.mul_apply,Matrix.transpose_apply,Matrix.conjTranspose_apply,d.frobenius]

@[simp] theorem block3 (d : UnitaryFieldData (K:=K) q) (A G : Matrix (Fin c) (Fin a×Fin b) K) (i j : Fin (a*b)) :
    data d A G (3,i,j)=((plain G).transpose.map (fun x=>x^q)*plain G) i j :=by
  simp [data,plain,Problem18P34Frontend20261003UnitarySystem.matrix,
    Problem18BoundedUnitarySystem20261001.gram,Matrix.mul_apply,Matrix.transpose_apply,Matrix.conjTranspose_apply,d.frobenius]
end
end Mathproof.Problem18P34AssemblyMatrixUnitResults20261003
end

-- Module 1487/1686: Mathproof.Meta.Problem18P34Frontend20261003UnitaryLayout
section
set_option autoImplicit false
namespace Mathproof.Problem18P34Frontend20261003UnitaryLayout
open Problem18P34Frontend20261003UnitaryPacked
open Problem18AllFormatRoot20260930 Problem18UnitaryRootField20260930
open Problem18ExplicitFixedCoordinates20261001 Problem18RootQuadraticBasis20261001
open Problem18InvolutionNorm20260930
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {a b c q : Nat}

theorem matrix_address (z : UParams a b) :
    (matrixEquiv a b z).val=z.1.val*((a*b)*(a*b))+z.2.1.val*(a*b)+z.2.2.val := by
  simp [matrixEquiv,finProdFinEquiv,Nat.add_assoc,Nat.add_comm,Nat.mul_comm]

theorem trace (F : FieldPresentation K) (d : UnitaryFieldData (K:=K) q)
    (A T : Matrix (Fin c) (Fin a×Fin b) K) :
    values F d A T (paramEquiv a b (.inl 1))=rootTrace F d := by
  simp [values,coefficients,Problem18P34Frontend20261003StarTemplates.values]
  rfl

end
end Mathproof.Problem18P34Frontend20261003UnitaryLayout
end

-- Module 1488/1686: Mathproof.Meta.Problem18P34Frontend20261003CoordinateSelect
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Mathproof.Problem18P34Frontend20261003CoordinateSelect
open Problem18P34Frontend20261003UnitaryPacked
open Problem18AllFormatRoot20260930 Problem18UnitaryRootField20260930
open Problem18ExplicitFixedCoordinates20261001 Problem18InvolutionNorm20260930
open Problem18RootQuadraticBasis20261001
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {a b c q : Nat}

def count (a b : Nat) := 1+4*((a*b)*(a*b))
def matrixIndex (z : UParams a b) : Fin (count a b) :=
  ⟨1+(matrixEquiv a b z).val, by have :=(matrixEquiv a b z).isLt; unfold count; omega⟩
def pairEquiv (a b : Nat) : (Fin (count a b)×Fin 2) ≃ Fin (2*count a b) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm _ _))
def location (z : CParams a b) : Fin (count a b)×Fin 2 :=
  match z with
  | .inl i => (⟨0,by unfold count;omega⟩,i)
  | .inr (i,z) => (matrixIndex z,i)
def selector (a b : Nat) (i : Fin (2+2*(4*((a*b)*(a*b))))) : Fin (2*count a b) :=
  pairEquiv a b (location ((paramEquiv a b).symm i))

def component {E : Type} (v : E×E) (i : Fin 2) : E := if i=0 then v.1 else v.2

theorem pair_address (z : Fin (count a b)×Fin 2) :
    (pairEquiv a b z).val=2*z.1.val+z.2.val := by
  simp [pairEquiv,finProdFinEquiv,Nat.mul_comm,Nat.add_comm]

theorem matrix_address (i : Fin 2) (z : UParams a b) :
    (selector a b (paramEquiv a b (.inr (i,z)))).val=
      2+2*(matrixEquiv a b z).val+i.val := by
  simp [selector,location,pair_address,matrixIndex,Nat.mul_add,Nat.add_assoc]

/-- The single interleaved coordinate bank contains exactly the fixed-field
parameters required by the native solver, including both quadratic headers. -/
theorem values_selected (F : FieldPresentation K) (d : UnitaryFieldData (K:=K) q)
    (A T : Matrix (Fin c) (Fin a×Fin b) K) (bank : Fin (count a b)→K)
    (h0 : bank ⟨0,by unfold count;omega⟩=F.generator^2)
    (hm : ∀z,bank (matrixIndex z)=Problem18P34Frontend20261003UnitaryTemplates.data d A T z)
    (i : Fin (2+2*(4*((a*b)*(a*b))))) :
    component (rootCoordinates F d
      (bank ((pairEquiv a b).symm (selector a b i)).1))
      ((pairEquiv a b).symm (selector a b i)).2=values F d A T i := by
  obtain ⟨z,rfl⟩:=(paramEquiv a b).surjective i
  cases z with
  | inl j =>
    fin_cases j <;>
      simp [selector,location,component,h0,
        Problem18P34Frontend20261003CoordinateHeader.generator_square,
        values,coefficients,Problem18P34Frontend20261003StarTemplates.values] <;> rfl
  | inr z =>
    rcases z with ⟨j,z⟩
    fin_cases j <;>
      simp [selector,location,component,hm,
        values,coefficients,Problem18P34Frontend20261003StarTemplates.values] <;> rfl

end
end Mathproof.Problem18P34Frontend20261003CoordinateSelect
end

-- Module 1490/1686: Mathproof.Meta.Problem18P34Frontend20261003CoordinatePack
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace Mathproof.Problem18P34Frontend20261003CoordinatePack
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFixedCoordinates20261001
open Problem18UnitaryRootField20260930 Problem18ExplicitFixedCoordinates20261001
open Problem18IMPFieldPresentation20261001 Problem18P34Frontend20261003CoordinateStep
open Problem18ClaudeIMPSlots20261001 Problem18ConcreteSolverNames20261002
open Problem18P34Frontend20261003CoordinateSelect
open Problem18P34Frontend20261003UnitaryPacked
open Problem18InvolutionNorm20260930
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def program (F : FieldPresentation K) (a b o dest : Nat) : Com :=
  .seq (Problem18P34Frontend20261003CoordinateLoop.program (count a b))
    (.seq (.assign Problem18P34Frontend20261003Reindex.source (.lit o))
      (Problem18P34Frontend20261003Reindex.program F (selector a b) dest))

theorem run (F : FieldPresentation K) {a b c q B S : Nat} (d : UnitaryFieldData (K:=K) q)
    (A T : Matrix (Fin c) (Fin a×Fin b) K) (s w o dest : Nat) (σ : Env)
    (hv : ValidMemory F B σ) (hs : Slots F canonical names.q.WS S B σ)
    (hm : σ.vars canonical.modBase=0) (hbase : F.e ≤ σ.vars names.q.WS)
    (hsrc : σ.vars source=σ.vars names.q.WS+s*F.e)
    (hwork : σ.vars coordinateNames.workBase=σ.vars names.q.WS+w*F.e)
    (hdst : σ.vars target=σ.vars names.q.WS+o*F.e)
    (hsw : s+count a b ≤ w) (hwo : w+8 ≤ o) (ho : o+2*count a b ≤ S)
    (hd : dest+(2+2*(4*((a*b)*(a*b)))) ≤ S)
    (hsep : dest+(2+2*(4*((a*b)*(a*b)))) ≤ o)
    (hq : σ.vars canonical.exp=q) (hqB : q<B)
    (h0 : val F canonical names.q.WS σ s=F.generator^2)
    (hdata : ∀z:UParams a b,val F canonical names.q.WS σ (s+(matrixIndex z).val)=
      Problem18P34Frontend20261003UnitaryTemplates.data d A T z) :
    ∃τ,Run B (program F a b o dest) σ τ
        (count a b*(coordinateCost F q+20)+1+2+
          Problem18IMPConcreteEliminationBounds20261001.macroBudget F*
            Problem18P34Frontend20261003Reindex.coefficient (selector a b) dest) ∧
      Slots F canonical names.q.WS S B τ ∧
      (∀i,val F canonical names.q.WS τ (dest+i.val)=(values F d A T i:K)) ∧
      (∀j<S,(j<w ∨ w+8 ≤ j) → (j<o ∨ o+2*count a b ≤ j) →
        (j<dest ∨ dest+(2+2*(4*((a*b)*(a*b)))) ≤ j) →
        val F canonical names.q.WS τ j=val F canonical names.q.WS σ j) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out ∧
      (∀x,Protected x → x∉regNames canonical →
        x≠Problem18P34Frontend20261003Reindex.source → x≠Problem18P34Frontend20261003Reindex.ci →
        τ.vars x=σ.vars x) ∧
      (∀arr,arr≠canonical.mem → arr≠canonical.scratch → τ.arrs arr=σ.arrs arr) := by
  obtain ⟨ξ,hr,hvξ,hsξ,hvals,hmem,hfr⟩:=Problem18P34Frontend20261003CoordinateSlots.run
    F d s w o σ hv hs hm hbase hsrc hwork hdst hsw hwo ho hq hqB
  let γ:=ξ.setVar Problem18P34Frontend20261003Reindex.source o
  have hγ:Slots F canonical names.q.WS S B γ:=hsξ.setVar F canonical (by decide) (by decide) o
  have hvalγ (j : Nat):val F canonical names.q.WS γ j=val F canonical names.q.WS ξ j:=
    val_setVar F canonical (WS:=names.q.WS) (x:=Problem18P34Frontend20261003Reindex.source) (by decide) ξ o j
  have hp:γ.vars Problem18P34Frontend20261003Reindex.source=o:=by simp [γ]
  have ha:Run B (.assign Problem18P34Frontend20261003Reindex.source (.lit o)) ξ γ 2:=
    Run.assign (evalB_lit (by have :=hs.slots_word;omega))
  obtain ⟨τ,ht,hsτ,hout,hext,hvars,harr,hi,houtt⟩:=Problem18P34Frontend20261003Reindex.run
    F (selector a b) dest S B γ hγ (by rw [hp];exact ho) hd
    (by rw [hp];have :=hs.slots_word;omega) (by have :=hs.slots_word;omega)
    (by intro i hi j hj;rw [hp];omega)
  have pairval (z : Fin (count a b)×Fin 2):
      val F canonical names.q.WS ξ (o+(pairEquiv a b z).val)=
      (component (E:=fixedField d.automorphism) (rootCoordinates F d (val F canonical names.q.WS σ (s+z.1.val))) z.2:K) := by
    have hh:=hvals z.1
    rcases z with ⟨i,j⟩
    fin_cases j
    · simpa [pair_address,component] using congrArg Prod.fst hh
    · simpa [pair_address,component,Nat.add_assoc] using congrArg Prod.snd hh
  refine ⟨τ,?_,hsτ,?_,?_,hi.trans hfr.2.2.2.1,houtt.trans hfr.2.2.2.2,?_,?_⟩
  · simpa only [program,Nat.add_assoc] using hr.seq (ha.seq ht)
  · intro i
    rw [hout i,hp,hvalγ]
    have hh:=pairval ((pairEquiv a b).symm (selector a b i))
    rw [Equiv.apply_symm_apply] at hh
    rw [hh]
    exact congrArg (fun x:fixedField d.automorphism=>(x:K))
      (values_selected F d A T (fun j=>val F canonical names.q.WS σ (s+j.val))
        (by simpa using h0) hdata i)
  · intro j hj hw hp hd
    rw [hext j hj hd,hvalγ]
    exact hmem j hj hw hp
  · intro x hx hxreg hxsrc hxci
    rw [hvars x hxreg hxci]
    simp only [γ,vars_setVar,if_neg hxsrc]
    exact hfr.1 x hx
  · intro arr hm hs
    exact (harr arr hm hs).trans (hfr.2.1 arr hm hs)
end
end Mathproof.Problem18P34Frontend20261003CoordinatePack
end

-- Module 1493/1686: Mathproof.Meta.Problem18P34Frontend20261003CoordinatePrepare
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace Mathproof.Problem18P34Frontend20261003CoordinatePrepare
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFixedCoordinates20261001
open Problem18UnitaryRootField20260930 Problem18ExplicitFixedCoordinates20261001
open Problem18IMPFieldPresentation20261001 Problem18P34Frontend20261003CoordinateStep
open Problem18ClaudeIMPSlots20261001 Problem18ConcreteSolverNames20261002
open Problem18P34Frontend20261003CoordinateSelect Problem18P34Frontend20261003UnitaryPacked
open Problem18InvolutionNorm20260930 Problem18IMPFieldCircuit20261001
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def program (F : FieldPresentation K) (a b o dest : Nat) : Com :=
  .seq Problem18P34Frontend20261003GeneratorSquare.program
    (Problem18P34Frontend20261003CoordinatePack.program F a b o dest)

def cost (F : FieldPresentation K) (a b q dest : Nat) : Nat :=
  7+100*(F.e+1)+programCost Problem18P34Frontend20261003GeneratorSquare.locations F q
      Problem18P34Frontend20261003GeneratorSquare.instructions+
  (count a b*(coordinateCost F q+20)+1+2+
    Problem18IMPConcreteEliminationBounds20261001.macroBudget F*
      Problem18P34Frontend20261003Reindex.coefficient (selector a b) dest)

theorem run (F : FieldPresentation K) {a b c q B S : Nat} (d : UnitaryFieldData (K:=K) q)
    (A T : Matrix (Fin c) (Fin a×Fin b) K) (s w o dest : Nat) (σ : Env)
    (hv : ValidMemory F B σ) (hs : Slots F canonical names.q.WS S B σ)
    (hm : σ.vars canonical.modBase=0) (hbase : F.e ≤ σ.vars names.q.WS)
    (hsrc : σ.vars source=σ.vars names.q.WS+s*F.e)
    (hwork : σ.vars coordinateNames.workBase=σ.vars names.q.WS+w*F.e)
    (hdst : σ.vars target=σ.vars names.q.WS+o*F.e)
    (hsw : s+count a b ≤ w) (hwo : w+8 ≤ o) (ho : o+2*count a b ≤ S)
    (hd : dest+(2+2*(4*((a*b)*(a*b)))) ≤ S)
    (hsep : dest+(2+2*(4*((a*b)*(a*b)))) ≤ o)
    (hq : σ.vars canonical.exp=q) (hqB : q<B)
    (hdata : ∀z:UParams a b,val F canonical names.q.WS σ (s+(matrixIndex z).val)=
      Problem18P34Frontend20261003UnitaryTemplates.data d A T z) :
    ∃τ,Run B (program F a b o dest) σ τ (cost F a b q dest) ∧
      Slots F canonical names.q.WS S B τ ∧
      (∀i,val F canonical names.q.WS τ (dest+i.val)=(values F d A T i:K)) ∧
      (∀j<S,j≠s → j≠w → (j<w ∨ w+8 ≤ j) → (j<o ∨ o+2*count a b ≤ j) →
        (j<dest ∨ dest+(2+2*(4*((a*b)*(a*b)))) ≤ j) →
        val F canonical names.q.WS τ j=val F canonical names.q.WS σ j) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out ∧
      (∀x,Protected x → x∉regNames canonical → x∉callRegisters →
        x≠Problem18P34Frontend20261003Reindex.source → x≠Problem18P34Frontend20261003Reindex.ci →
        τ.vars x=σ.vars x) ∧
      (∀arr,arr≠canonical.mem → arr≠canonical.scratch → τ.arrs arr=σ.arrs arr) := by
  have hN:0<count a b:=by unfold count;omega
  obtain ⟨ξ,hr,hvξ,hsξ,hgen,hmem,hfr⟩:=Problem18P34Frontend20261003GeneratorSlots.run F d s w σ hv hs hm hbase hsrc hwork
    (by omega) (by omega) hq hqB
  have hws:ξ.vars names.q.WS=σ.vars names.q.WS:=hfr.1 _ (by decide)
  obtain ⟨τ,ht,hsτ,hparams,hext,hi,hout,hscalars,harrays⟩:=Problem18P34Frontend20261003CoordinatePack.run
    F d A T s w o dest ξ hvξ hsξ
    ((hfr.1 _ (by decide)).trans hm) (by rw [hws];exact hbase)
    (by rw [hfr.1 source (by decide),hws];exact hsrc)
    (by rw [hfr.1 coordinateNames.workBase (by decide),hws];exact hwork)
    (by rw [hfr.1 target (by decide),hws];exact hdst)
    hsw hwo ho hd hsep ((hfr.1 _ (by decide)).trans hq) hqB hgen (by
      intro z
      have hz:0<(matrixIndex z).val:=by simp [matrixIndex]
      have hzlt: (matrixIndex z).val<count a b:=(matrixIndex z).isLt
      rw [hmem _ (by omega) (by omega) (by omega)]
      exact hdata z)
  refine ⟨τ,hr.seq ht,hsτ,hparams,?_,hi.trans hfr.2.2.2.1,hout.trans hfr.2.2.2.2,?_,?_⟩
  · intro j hj hjs hjw hw hp hd
    exact (hext j hj hw hp hd).trans (hmem j hj hjs hjw)
  · intro x hx hxreg hxcall hxsrc hxci
    exact (hscalars x hx hxreg hxsrc hxci).trans (hfr.1 x hxcall)
  · intro arr hm hs
    exact (harrays arr hm hs).trans (hfr.2.1 arr hm hs)
end
end Mathproof.Problem18P34Frontend20261003CoordinatePrepare
end

-- Module 1494/1686: Mathproof.Meta.Problem18P34Frontend20261003UnitaryTail
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Mathproof.Problem18P34Frontend20261003UnitaryTail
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

def program [SolverSize K] [SolverBase K] (F : FieldPresentation K) (a b o : Nat) : Com :=
  .seq (Problem18P34Frontend20261003CoordinatePrepare.program F a b o (params (templates a b)))
    (Problem18P34Frontend20261003Unitary.program F a b)

theorem run (F : FieldPresentation K) (d : UnitaryFieldData (K:=K) q)
    (A T : Matrix (Fin c) (Fin a×Fin b) K) :
    letI : SolverSize K:=⟨q⟩
    letI : SolverBase K:=⟨fixedField d.automorphism⟩
    letI : StarRing K:=d.starRing
    ∀(s w o S B M : Nat) (σ : Env)
    (h : Problem18P34Frontend20261003SubfieldSolve.Storage F (2*(a*a+b*b)) (degree (templates a b)) S B M σ)
    (hv : ValidMemory F B σ)
    (hm : σ.vars canonical.modBase=0) (hbase : F.e ≤ σ.vars names.q.WS)
    (hsrc : σ.vars source=σ.vars names.q.WS+s*F.e)
    (hwork : σ.vars coordinateNames.workBase=σ.vars names.q.WS+w*F.e)
    (hdst : σ.vars target=σ.vars names.q.WS+o*F.e)
    (hspos : 0<s) (hsw : s+count a b ≤ w) (hwo : w+8 ≤ o) (ho : o+2*count a b ≤ S)
    (hd : params (templates a b)+(2+2*(4*((a*b)*(a*b)))) ≤ S)
    (hsep : params (templates a b)+(2+2*(4*((a*b)*(a*b)))) ≤ o)
    (hq : σ.vars canonical.exp=q) (hqB : q<B)
    (hdata : ∀z:UParams a b,val F canonical names.q.WS σ (s+(matrixIndex z).val)=
      Problem18P34Frontend20261003UnitaryTemplates.data d A T z)
    (hnpos : 0<2*(a*a+b*b)) (hspace : space (templates a b) ≤ S) (hconst : constant (templates a b) ≤ B)
    (hth : Problem18P34Control20261002Certificate.threshold (2*(a*a+b*b)) (degree (templates a b))+1<B)
    (hbox : Problem18ComponentParameters20261001.boxSize (2*(a*a+b*b)) (degree (templates a b))+1<B)
    (hsmallS : Problem18P34Subfield20261003SmallBounds.slots (2*(a*a+b*b)) (degree (templates a b)) ≤ S)
    (hsmallB : Problem18P34Subfield20261003SmallBounds.words (2*(a*a+b*b)) (degree (templates a b))<B)
    (hsource : σ.vars sourceRank=Problem18P34Frontend20261003Rank.unitary A)
    (htarget : σ.vars targetRank=Problem18P34Frontend20261003Rank.unitary T)
    (hsB : σ.vars sourceRank<B) (htB : σ.vars targetRank<B) (hout : σ.out=[]),
    ∃τ,Run B (program F a b o) σ τ
        (Problem18P34Frontend20261003CoordinatePrepare.cost F a b q (params (templates a b))+
          Problem18P34Frontend20261003Unitary.cost F a b M) ∧
      τ.out=Problem18RAMAnswerCodec20261001.answerWords
        (some (decide (Problem18Assembly.RectUnitaryEquivalent A T))) := by
  letI : SolverSize K:=⟨q⟩
  letI : SolverBase K:=⟨fixedField d.automorphism⟩
  letI : StarRing K:=d.starRing
  intro s w o S B M σ h hv hm hbase hsrc hwork hdst hspos hsw hwo ho hd hsep hq hqB hdata
    hnpos hspace hconst hth hbox hsmallS hsmallB hsource htarget hsB htB hout
  obtain ⟨ξ,hr,hsξ,hparams,hmem,hi,hoξ,hscalars,harrays⟩:=Problem18P34Frontend20261003CoordinatePrepare.run
    F d A T s w o (params (templates a b)) σ hv h.slots hm hbase hsrc hwork hdst hsw hwo ho hd hsep hq hqB hdata
  have hparam:0<params (templates a b):=by unfold params;omega
  have hz:val F canonical names.q.WS ξ 0=0:=by
    rw [hmem 0 (by omega) (by omega) (by omega) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl hparam)]
    exact h.zero
  have hcount:ξ.vars (Problem18P34Subfield20261003NRecursiveBankRebuild.config (2*(a*a+b*b)) M).count=
      σ.vars (Problem18P34Subfield20261003NRecursiveBankRebuild.config (2*(a*a+b*b)) M).count:=
    hscalars "P34.fixed.memory.count" (by unfold Protected;decide) (by decide) (by decide) (by decide) (by decide)
  have hcard:ξ.vars names.qr=σ.vars names.qr:=hscalars _
    (by unfold Protected;decide) (by decide) (by decide) (by decide) (by decide)
  have hs':ξ.vars sourceRank=σ.vars sourceRank:=hscalars _
    (by unfold Protected;decide) (by decide) (by decide) (by decide) (by decide)
  have ht':ξ.vars targetRank=σ.vars targetRank:=hscalars _
    (by unfold Protected;decide) (by decide) (by decide) (by decide) (by decide)
  have hξ:=Problem18P34Subfield20261003Storage.run_storage F h hr hsξ hz hcount hcard
  obtain ⟨τ,ht,hanswer⟩:=Problem18P34Frontend20261003Unitary.run F d A T S B M ξ hξ
    hnpos hspace hconst hth hbox hsmallS hsmallB hparams (hs'.trans hsource) (ht'.trans htarget)
    (hs' ▸ hsB) (ht' ▸ htB) (hoξ.trans hout)
  exact ⟨τ,hr.seq ht,hanswer⟩
end
end Mathproof.Problem18P34Frontend20261003UnitaryTail
end

-- Module 1496/1686: Mathproof.Meta.Problem18P34Frontend20261003UnitaryReady
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Mathproof.Problem18P34Frontend20261003UnitaryReady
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

def program [SolverSize K] [SolverBase K] (F : FieldPresentation K) (a b s w o : Nat) : Com :=
  .seq (Problem18P34Frontend20261003CoordinateSetup.program s w o)
    (Problem18P34Frontend20261003UnitaryTail.program F a b o)

theorem run (F : FieldPresentation K) (d : UnitaryFieldData (K:=K) q)
    (A T : Matrix (Fin c) (Fin a×Fin b) K) :
    letI : SolverSize K:=⟨q⟩
    letI : SolverBase K:=⟨fixedField d.automorphism⟩
    letI : StarRing K:=d.starRing
    ∀(s w o S B M : Nat) (σ : Env)
    (h : Problem18P34Frontend20261003SubfieldSolve.Storage F (2*(a*a+b*b)) (degree (templates a b)) S B M σ)
    (hv : ValidMemory F B σ)
    (hm : σ.vars canonical.modBase=0) (hbase : F.e ≤ σ.vars names.q.WS)
    (hspos : 0<s) (hsw : s+count a b ≤ w) (hwo : w+8 ≤ o) (ho : o+2*count a b ≤ S)
    (hd : params (templates a b)+(2+2*(4*((a*b)*(a*b)))) ≤ S)
    (hsep : params (templates a b)+(2+2*(4*((a*b)*(a*b)))) ≤ o)
    (hq : σ.vars canonical.exp=q) (hqB : q<B)
    (hdata : ∀z:UParams a b,val F canonical names.q.WS σ (s+(matrixIndex z).val)=
      Problem18P34Frontend20261003UnitaryTemplates.data d A T z)
    (hnpos : 0<2*(a*a+b*b)) (hspace : space (templates a b) ≤ S) (hconst : constant (templates a b) ≤ B)
    (hth : Problem18P34Control20261002Certificate.threshold (2*(a*a+b*b)) (degree (templates a b))+1<B)
    (hbox : Problem18ComponentParameters20261001.boxSize (2*(a*a+b*b)) (degree (templates a b))+1<B)
    (hsmallS : Problem18P34Subfield20261003SmallBounds.slots (2*(a*a+b*b)) (degree (templates a b)) ≤ S)
    (hsmallB : Problem18P34Subfield20261003SmallBounds.words (2*(a*a+b*b)) (degree (templates a b))<B)
    (hsource : σ.vars sourceRank=Problem18P34Frontend20261003Rank.unitary A)
    (htarget : σ.vars targetRank=Problem18P34Frontend20261003Rank.unitary T)
    (hsB : σ.vars sourceRank<B) (htB : σ.vars targetRank<B) (hout : σ.out=[]),
    ∃τ,Run B (program F a b s w o) σ τ
        (18+(Problem18P34Frontend20261003CoordinatePrepare.cost F a b q (params (templates a b))+
          Problem18P34Frontend20261003Unitary.cost F a b M)) ∧
      τ.out=Problem18RAMAnswerCodec20261001.answerWords
        (some (decide (Problem18Assembly.RectUnitaryEquivalent A T))) := by
  letI : SolverSize K:=⟨q⟩
  letI : SolverBase K:=⟨fixedField d.automorphism⟩
  letI : StarRing K:=d.starRing
  intro s w o S B M σ h hv hm hbase hspos hsw hwo ho hd hsep hq hqB hdata
    hnpos hspace hconst hth hbox hsmallS hsmallB hsource htarget hsB htB hout
  have hN:0<count a b:=by unfold count;omega
  let γ:=Problem18P34Frontend20261003CoordinateSetup.state s w o F.e σ
  have hr:=Problem18P34Frontend20261003CoordinateSetup.run F s w o σ h.slots (by omega) (by omega) (by omega)
  have hsγ:=Problem18P34Frontend20261003CoordinateSetup.slots F s w o σ h.slots
  have hvγ:=Problem18P34Frontend20261003CoordinateSetup.valid F s w o σ hv
  have hvars (x : String) (h1:x≠source) (h2:x≠coordinateNames.workBase) (h3:x≠target):γ.vars x=σ.vars x:=
    Problem18P34Frontend20261003CoordinateSetup.vars s w o F.e σ x h1 h2 h3
  have hvalues (j : Nat):val F canonical names.q.WS γ j=val F canonical names.q.WS σ j:=
    Problem18P34Frontend20261003CoordinateSetup.value F s w o σ j
  have hγ:=Problem18P34Subfield20261003Storage.run_storage F h hr hsγ ((hvalues 0).trans h.zero)
    (hvars "P34.fixed.memory.count" (by decide) (by decide) (by decide)) (hvars names.qr (by decide) (by decide) (by decide))
  have hws:γ.vars names.q.WS=σ.vars names.q.WS:=hvars _ (by decide) (by decide) (by decide)
  have hsrc:γ.vars source=γ.vars names.q.WS+s*F.e:=by
    rw [hws];simp [γ,Problem18P34Frontend20261003CoordinateSetup.state,source,target,coordinateNames]
  have hwork:γ.vars coordinateNames.workBase=γ.vars names.q.WS+w*F.e:=by
    rw [hws];simp [γ,Problem18P34Frontend20261003CoordinateSetup.state,source,target,coordinateNames]
  have hdst:γ.vars target=γ.vars names.q.WS+o*F.e:=by
    rw [hws];simp [γ,Problem18P34Frontend20261003CoordinateSetup.state]
  have hs':γ.vars sourceRank=σ.vars sourceRank:=hvars _ (by decide) (by decide) (by decide)
  have ht':γ.vars targetRank=σ.vars targetRank:=hvars _ (by decide) (by decide) (by decide)
  obtain ⟨τ,ht,hanswer⟩:=Problem18P34Frontend20261003UnitaryTail.run F d A T s w o S B M γ hγ hvγ
    ((hvars _ (by decide) (by decide) (by decide)).trans hm) (hws ▸ hbase) hsrc hwork hdst
    hspos hsw hwo ho hd hsep ((hvars _ (by decide) (by decide) (by decide)).trans hq) hqB
    (fun z=>(hvalues _).trans (hdata z)) hnpos hspace hconst hth hbox hsmallS hsmallB
    (hs'.trans hsource) (ht'.trans htarget) (hs' ▸ hsB) (ht' ▸ htB) hout
  exact ⟨τ,hr.seq ht,hanswer⟩
end
end Mathproof.Problem18P34Frontend20261003UnitaryReady
end

-- Module 1530/1686: Mathproof.Meta.Problem18PairLargeExpr20261004
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# PAIR-LARGE: register-only expressions

Address and size expressions of the pair program read only scalar registers.
Their bounded value is therefore preserved by any step that keeps those
registers, which is how stage lemmas transport evaluations across machines.
-/

set_option autoImplicit false

namespace Mathproof.Problem18PairLargeExpr20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning

/-- Registers read by an expression (array reads are reported separately). -/
def reads : Expr → List String
  | .lit _ => []
  | .var x => [x]
  | .get _ i => reads i
  | .bin _ e f => reads e ++ reads f

def NoGet : Expr → Prop
  | .lit _ => True
  | .var _ => True
  | .get _ _ => False
  | .bin _ e f => NoGet e ∧ NoGet f

theorem evalB_congr {B : Nat} {σ τ : Env} : ∀ (e : Expr), NoGet e →
    (∀ x ∈ reads e, τ.vars x = σ.vars x) → e.evalB B τ = e.evalB B σ
  | .lit _, _, _ => rfl
  | .var x, _, h => by simp only [Expr.evalB]; rw [h x (by simp [reads])]
  | .get _ _, hg, _ => absurd hg id
  | .bin op e f, hg, h => by
    simp only [Expr.evalB]
    rw [evalB_congr e hg.1 (fun x hx => h x (by simp [reads, hx])),
      evalB_congr f hg.2 (fun x hx => h x (by simp [reads, hx]))]

/-! ## Monotone register polynomials -/

/-- Unbounded value of a register polynomial. -/
def evalN (σ : Env) : Expr → Nat
  | .lit n => n
  | .var x => σ.vars x
  | .get _ _ => 0
  | .bin op e f => op.apply (evalN σ e) (evalN σ f)

/-- Sums and products whose factors are positive: every subterm is bounded
by the whole value. -/
def Mono (σ : Env) : Expr → Prop
  | .lit _ => True
  | .var _ => True
  | .get _ _ => False
  | .bin .add e f => Mono σ e ∧ Mono σ f
  | .bin .mul e f => Mono σ e ∧ Mono σ f ∧ 1 ≤ evalN σ e ∧ 1 ≤ evalN σ f
  | .bin _ _ _ => False

theorem evalB_mono {B : Nat} {σ : Env} : ∀ (e : Expr), Mono σ e → evalN σ e < B →
    e.evalB B σ = some (evalN σ e)
  | .lit n, _, h => evalB_lit h
  | .var x, _, h => evalB_var h
  | .get _ _, hm, _ => absurd hm id
  | .bin op e f, hm, h => by
    cases op with
    | add =>
      have he : evalN σ e < B := by simp only [evalN, Bop.apply] at h; omega
      have hf : evalN σ f < B := by simp only [evalN, Bop.apply] at h; omega
      exact evalB_bin (evalB_mono e hm.1 he) (evalB_mono f hm.2 hf) h
    | mul =>
      obtain ⟨hme, hmf, h1, h2⟩ := hm
      have hv : evalN σ (.bin .mul e f) = evalN σ e * evalN σ f := rfl
      have he : evalN σ e < B := by
        rw [hv] at h
        exact lt_of_le_of_lt (Nat.le_mul_of_pos_right _ h2) h
      have hf : evalN σ f < B := by
        rw [hv] at h
        exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ h1) h
      exact evalB_bin (evalB_mono e hme he) (evalB_mono f hmf hf) h
    | sub => exact absurd hm id
    | div => exact absurd hm id
    | and => exact absurd hm id
    | or => exact absurd hm id
    | xor => exact absurd hm id
    | shiftl => exact absurd hm id
    | shiftr => exact absurd hm id

end Mathproof.Problem18PairLargeExpr20261004
end

-- Module 1531/1686: Mathproof.Meta.Problem18IMPKernelWitness20261001
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Mathproof.Problem18IMPKernelWitness20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldAddition20261001 Problem18ClaudeFieldMacrosInstancePow20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001
open Problem18ClaudeIMPPivot20261001
open Problem18ClaudeIMPCertBuild20261001 Problem18IMPIntertwinerScan20261001
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

def source : Expr := plus (.lit 5) (.var q.n)
def destination : Expr := .var bank
def finish : Com := .seq (.assign bank (rowBase q (.var q.c)))
  (.seq (.assign q.N (.var q.c))
    (mapLoop canonical q (negRoutine canonical) destination source))
def program : Com := .seq Problem18IMPIntertwinerScan20261001.program finish

def cost (n m : ℕ) : ℕ := Problem18IMPIntertwinerScan20261001.cost F n m +
  mapCost destination source (fieldMacros F).costPoint m+20

def decoded (n m : ℕ) (τ : Env) : Option (Fin m → K) :=
  if τ.vars flag=0 then some (fun i=>val F canonical q.WS τ (blockSize n m+i.val)) else none

/-- The literal normalized-trial scan followed by a concrete negation macro
returns the existing deterministic finite kernel witness exactly. -/
theorem kernel_run {B Sn n m : ℕ} {σ : Env}
    (hS : Slots F canonical q.WS Sn B σ) (A : Matrix (Fin n) (Fin m) K)
    (hN : σ.vars q.N=(n+1)+m) (hn : σ.vars q.n=n+1) (hc : σ.vars q.c=m)
    (hfit : (m+1)*blockSize n m ≤ Sn) (hdata : Banks F A σ) :
    ∃τ, Run B program σ τ (cost F n m) ∧ Slots F canonical q.WS Sn B τ ∧
      decoded F n m τ=Problem18EliminationKernelWitness20261001.witness A ∧
      τ.vars flag ≤ 1 ∧ τ.vars bank=blockSize n m ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨ξ,hr,hξ,hflag,hnone,hcoords,hmem,hin,hout,hNξ,hnξ,hcξ⟩ :=
    scan_run_framed F hS A hN hn hc hfit hdata
  have hL : 0 < blockSize n m := by unfold blockSize rowStart; omega
  have hmL : m ≤ blockSize n m := by unfold blockSize rowStart; nlinarith
  have hLS : blockSize n m ≤ Sn := by nlinarith
  have hLB : blockSize n m < B := lt_of_le_of_lt hLS hS.slots_word
  have hmB : m < B := by omega
  have hdfit : blockSize n m+m ≤ Sn := by
    by_cases hm : m=0
    · simpa only [hm,Nat.add_zero] using hLS
    · nlinarith
  have hsfit : 5+(n+1)+m ≤ blockSize n m := by unfold blockSize rowStart; omega
  have hsource : 5+(n+1) < B := by omega
  have eL : (rowBase q (.var q.c)).evalB B ξ=some (blockSize n m) := by
    exact evalB_rowBase q (by rw [←hcξ]; exact evalB_var (by rw [hcξ]; exact hmB)) hNξ hLB
  let η := ξ.setVar bank (blockSize n m)
  have hη : Slots F canonical q.WS Sn B η := Slots.setVar F canonical hξ (by decide) (by decide) _
  have ec : (Expr.var q.c).evalB B η=some m := by
    have he : η.vars q.c=m := by simpa [η,q,bank] using hcξ
    rw [←he]; exact evalB_var (by rw [he]; exact hmB)
  let ζ := η.setVar q.N m
  have hζ : Slots F canonical q.WS Sn B ζ := Slots.setVar F canonical hη (by decide) (by decide) _
  have hnζ : ζ.vars q.n=n+1 := by simpa [ζ,η,q,bank] using hnξ
  have hbζ : ζ.vars bank=blockSize n m := by simp [ζ,η,q,bank]
  have ed : destination.evalB B ζ=some (blockSize n m) := by
    unfold destination
    rw [←hbζ]; exact evalB_var (by rw [hbζ]; exact hLB)
  have es : source.evalB B ζ=some (5+(n+1)) := by
    unfold source plus
    rw [←hnζ]
    exact evalB_bin (evalB_lit (show 5 < B by omega)) (evalB_var (by rw [hnζ]; omega))
      (by change 5+ζ.vars q.n < B; rw [hnζ]; exact hsource)
  obtain ⟨τ,hmap,hτ,hvalues,hframe,hregs,hj,harr,hin',hout'⟩ :=
    map_run (F:=F) (fieldMacros F).neg_spec q q_valid [bank,q.n] (by
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl | rfl <;> constructor <;> decide)
      destination source (by simp [destination,VarsIn]) (by simp [source,plus,VarsIn])
      hζ ed es (by simp [ζ]) hdfit (by omega) (Or.inr hsfit)
  have hfτ : τ.vars flag=ξ.vars flag := by
    rw [hregs flag (by decide) (by decide)]
    simp [ζ,η,flag,q,bank]
  have hbτ : τ.vars bank=blockSize n m := by
    rw [hregs bank (by decide) (by decide)]; exact hbζ
  refine ⟨τ,?_,hτ,?_,?_,hbτ,hin'.trans hin,hout'.trans hout⟩
  · have hh := hr.seq ((Run.assign (x:=bank) eL).seq ((Run.assign (x:=q.N) ec).seq hmap))
    change Run B program σ τ _ at hh
    exact hh.mono (by dsimp [cost,rowBase,plus,Expr.size]; omega)
  · by_cases hf : ξ.vars flag=0
    · obtain ⟨j,hfind,hsel,hv⟩:=hcoords hf
      have hd : (fun i : Fin m=>val F canonical q.WS τ (blockSize n m+i.val))=
          Problem18EliminationKernelWitness20261001.candidate A j := by
        funext i
        rw [hvalues i.val i.isLt]
        rw [val_setVar F canonical (show q.N≠q.WS by decide),
          val_setVar F canonical (show bank≠q.WS by decide)]
        change -val F canonical q.WS ξ (5+(n+1)+i.val)=_
        rw [Nat.add_assoc,hv,neg_neg]
      simp only [decoded,hfτ,hf,if_true,Problem18EliminationKernelWitness20261001.witness,hfind,Option.map_some,hd]
    · have hf1 : ξ.vars flag=1 := by omega
      rw [decoded,hfτ,if_neg hf,(hnone.mp hf1)]
  · rw [hfτ]; exact hflag

theorem cost_le (n m : ℕ) : cost F n m ≤
    4000*Problem18IMPConcreteEliminationBounds20261001.macroBudget F*(n+m+2)*(m+1)^3 := by
  let W:=Problem18IMPConcreteEliminationBounds20261001.macroBudget F
  have hW:1 ≤ W := (Problem18IMPConcreteEliminationBounds20261001.concrete_costBound F).one
  have hp : (fieldMacros F).costPoint ≤ W := (Problem18IMPConcreteEliminationBounds20261001.concrete_costBound F).point
  have hm : m+1 ≤ (m+1)^3 := by nlinarith [Nat.zero_le (m*m)]
  have hf : m+1 ≤ (n+m+2)*(m+1)^3 := by nlinarith
  have ht:=Nat.mul_le_mul_left W hf
  have hmap : mapCost destination source (fieldMacros F).costPoint m+20 ≤ 100*W*(m+1) := by
    dsimp [mapCost,mapStep,destination,source,plus,Expr.size]
    nlinarith
  have hscan:=Problem18IMPIntertwinerScan20261001.cost_le F n m
  change _ ≤ 3000*W*(n+m+2)*(m+1)^3 at hscan
  unfold cost
  nlinarith

end
end Mathproof.Problem18IMPKernelWitness20261001
end

-- Module 1532/1686: Mathproof.Meta.Problem18IMPUniformKernelFromMatrix20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace Mathproof.Problem18IMPUniformKernelFromMatrix20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPresentation20261001 Problem18ClaudeIMPSlots20261001
open Problem18ClaudeFieldMacrosInstancePow20261001 Problem18IMPIntertwinerScan20261001
open Problem18ClaudeIMPUniformBanks20261002
noncomputable section
def anchor_m1531 : FieldPresentation (ZMod 2) :=
  Classical.choice (Problem18FieldPresentation20260930.exists_fieldPresentation (ZMod 2))

/-- This syntax contains no dimension parameter or dimension-indexed unrolling. -/
def program : Com := .seq (ubankCom (fieldMacros anchor_m1531) q uw)
  Problem18IMPKernelWitness20261001.program
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

/-- Both terms are implementation-derived displayed polynomials. -/
def budget (n m : ℕ) : ℕ := ubankCost (fieldMacros F) uw n m+
  4000*Problem18IMPConcreteEliminationBounds20261001.macroBudget F*(n+m+2)*(m+1)^3

theorem kernel_from_matrix_run {n m B Sn : ℕ} (A : Matrix (Fin n) (Fin m) K) {σ : Env}
    (hS : Slots F canonical q.WS Sn B σ) (hn : σ.vars uw.nR=n) (hm : σ.vars uw.mR=m)
    (hcap : (m+1)*blockSize n m ≤ Sn)
    (hA : ∀t:Fin n,∀i:Fin m,val F canonical q.WS σ (5+i.val*n+t.val)=A t i) :
    ∃τ,Run B program σ τ (budget F n m) ∧ Slots F canonical q.WS Sn B τ ∧
      Problem18IMPKernelWitness20261001.decoded F n m τ=
        Problem18EliminationKernelWitness20261001.witness A ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨ξ,hr,hξ,hbanks,hdata,hmem,hN,hn',hm',hnR,hmR,hregs,harrays,hin,hout⟩:=
    ubank_run_canonical F A hS hn hm hcap hA
  obtain ⟨τ,hk,hτ,he,hflag,hbank,hi,ho⟩:=
    Problem18IMPKernelWitness20261001.kernel_run F hξ A hN hn' hm' hcap hbanks
  exact ⟨τ,hr.seq (hk.mono (Problem18IMPKernelWitness20261001.cost_le F n m)),hτ,he,hi.trans hin,ho.trans hout⟩

/-- The dense equation table is the only data premise; normalized banks are
constructed by the actual uniform loader inside this controller. -/
theorem intertwiner_from_equations_run {n m B Sn : ℕ}
    (S T : Fin m→Matrix (Fin n) (Fin n) K) {σ : Env}
    (hS : Slots F canonical q.WS Sn B σ)
    (hn : σ.vars uw.nR=m*(n*n)) (hm : σ.vars uw.mR=n*n)
    (hcap : (n*n+1)*blockSize (m*(n*n)) (n*n) ≤ Sn)
    (hA : ∀t:Fin (m*(n*n)),∀i:Fin (n*n),
      val F canonical q.WS σ (5+i.val*(m*(n*n))+t.val)=
        Problem18ExecutableIntertwiner20261001.equationMatrix S T t i) :
    ∃τ,Run B program σ τ (budget F (m*(n*n)) (n*n)) ∧ Slots F canonical q.WS Sn B τ ∧
      (Problem18IMPKernelWitness20261001.decoded F (m*(n*n)) (n*n) τ).map
        Problem18EliminationWords20260929.encoding.symm=
          Problem18ExecutableIntertwiner20261001.intertwiner S T ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨τ,hr,hτ,he,hi,ho⟩:=kernel_from_matrix_run F
    (Problem18ExecutableIntertwiner20261001.equationMatrix S T) hS hn hm hcap hA
  exact ⟨τ,hr,hτ,congrArg (Option.map Problem18EliminationWords20260929.encoding.symm) he,hi,ho⟩

end
end Mathproof.Problem18IMPUniformKernelFromMatrix20261002
end

-- Module 1533/1686: Mathproof.Meta.Problem18IMPDenseIntertwiner20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace Mathproof.Problem18IMPDenseIntertwiner20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPresentation20261001 Problem18IMPFieldPrimitives20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeFieldMacrosInstancePow20261001
open Problem18IMPIntertwinerScan20261001 Problem18ClaudeIMPUniformBanks20261002
open Problem18ClaudeIMPIntertwinerEquations20261002
noncomputable section
def anchor_m1532 : FieldPresentation (ZMod 2) :=
  Classical.choice (Problem18FieldPresentation20260930.exists_fieldPresentation (ZMod 2))
def w : IWNames := ⟨"P18.iw.n","P18.iw.m","P18.iw.sB","P18.iw.tB","P18.iw.aB","P18.iw.t"⟩
def square : Expr := .mul (.var w.n) (.var w.n)
def equations : Com := .seq (.assign w.aB (.lit 5)) (eqCom (fieldMacros anchor_m1532) q w)
def program : Com := .seq equations
  (.seq (.assign uw.nR (.mul (.var w.m) square))
    (.seq (.assign uw.mR square) Problem18IMPUniformKernelFromMatrix20261002.program))
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)
def budget (n m : ℕ) : ℕ := 12+eqCost (fieldMacros F) (n*n*(m*(n*n)))+
  Problem18IMPUniformKernelFromMatrix20261002.budget F (m*(n*n)) (n*n)
theorem w_valid : w.Valid canonical q := by constructor <;> decide

/-- A single literal controller constructs all intertwiner equations from the
actual two matrix families, constructs its elimination banks, and returns the
exact finite-kernel intertwiner. All dimensions are read at runtime. -/
theorem dense_intertwiner_run {B Sn n m sb tb : ℕ} {σ : Env}
    (hS : Slots F canonical q.WS Sn B σ) (hz : val F canonical q.WS σ 0=0)
    (hn : σ.vars w.n=n) (hm : σ.vars w.m=m)
    (hs : σ.vars w.sB=sb) (ht : σ.vars w.tB=tb)
    (hnB : n < B) (hmB : m < B) (hnn : n*n ≤ Sn)
    (hs3 : 3 ≤ sb) (ht3 : 3 ≤ tb)
    (hsS : sb+m*(n*n) ≤ Sn) (htS : tb+m*(n*n) ≤ Sn)
    (hbeforeS : 5+n*n*(m*(n*n)) ≤ sb) (hbeforeT : 5+n*n*(m*(n*n)) ≤ tb)
    (hcap : (n*n+1)*blockSize (m*(n*n)) (n*n) ≤ Sn)
    (S T : Fin m→Matrix (Fin n) (Fin n) K)
    (hSv : ∀j:Fin m,∀a b:Fin n,val F canonical q.WS σ (sb+j.val*(n*n)+a.val*n+b.val)=S j a b)
    (hTv : ∀j:Fin m,∀a b:Fin n,val F canonical q.WS σ (tb+j.val*(n*n)+a.val*n+b.val)=T j a b) :
    ∃τ,Run B program σ τ (budget F n m) ∧ Slots F canonical q.WS Sn B τ ∧
      (Problem18IMPKernelWitness20261001.decoded F (m*(n*n)) (n*n) τ).map
        Problem18EliminationWords20260929.encoding.symm=
          Problem18ExecutableIntertwiner20261001.intertwiner S T ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hSB:=hS.slots_word
  have h5:5 < B:=by omega
  let ζ:=σ.setVar w.aB 5
  have hζ:Slots F canonical q.WS Sn B ζ:=Slots.setVar F canonical hS (by decide) (by decide) _
  obtain ⟨ξ,he,hξ,hentries,hmem,hregs,harrays,hin,hout⟩:=
    eq_run (fieldMacros F) q w w_valid hζ
      (by rw [val_setVar F canonical (show w.aB≠q.WS by decide)]; exact hz)
      (by simpa [ζ,w] using hn) (by simpa [ζ,w] using hm)
      (by simpa [ζ,w] using hs) (by simpa [ζ,w] using ht) (by simp [ζ])
      hnB hmB hnn hs3 ht3 (by omega) hsS htS (by omega)
      (Or.inl hbeforeS) (Or.inl hbeforeT) S T
      (by intro j a b; rw [val_setVar F canonical (show w.aB≠q.WS by decide)]; exact hSv j a b)
      (by intro j a b; rw [val_setVar F canonical (show w.aB≠q.WS by decide)]; exact hTv j a b)
  have hnξ:ξ.vars w.n=n:=(hregs _ (by decide) (by decide)).trans (by simpa [ζ,w] using hn)
  have hmξ:ξ.vars w.m=m:=(hregs _ (by decide) (by decide)).trans (by simpa [ζ,w] using hm)
  have hN:n*n < B:=by omega
  have hR:m*(n*n) < B:=by omega
  have eN:square.evalB B ξ=some (n*n):=by
    exact evalB_bin (by rw [←hnξ]; exact evalB_var (by rw [hnξ]; exact hnB))
      (by rw [←hnξ]; exact evalB_var (by rw [hnξ]; exact hnB)) hN
  have eR:(Expr.mul (.var w.m) square).evalB B ξ=some (m*(n*n)):=
    evalB_bin (by rw [←hmξ]; exact evalB_var (by rw [hmξ]; exact hmB)) eN hR
  let ρ:=(ξ.setVar uw.nR (m*(n*n))).setVar uw.mR (n*n)
  have hρ:Slots F canonical q.WS Sn B ρ:=
    Slots.setVar F canonical (Slots.setVar F canonical hξ (by decide) (by decide) _)
      (by decide) (by decide) _
  have eN':square.evalB B (ξ.setVar uw.nR (m*(n*n)))=some (n*n):=by
    simpa [square,Expr.evalB,w,uw] using eN
  have hA:∀t:Fin (m*(n*n)),∀i:Fin (n*n),
      val F canonical q.WS ρ (5+i.val*(m*(n*n))+t.val)=
        Problem18ExecutableIntertwiner20261001.equationMatrix S T t i:=by
    intro t i
    obtain ⟨⟨j,ab⟩,rfl⟩:=finProdFinEquiv.surjective t
    obtain ⟨⟨a,b⟩,rfl⟩:=finProdFinEquiv.surjective ab
    obtain ⟨⟨u,v⟩,rfl⟩:=finProdFinEquiv.surjective i
    dsimp [ρ]
    rw [val_setVar F canonical (show uw.mR≠q.WS by decide),
      val_setVar F canonical (show uw.nR≠q.WS by decide)]
    simpa [finProdFinEquiv,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.mul_comm] using hentries j a b u v
  obtain ⟨τ,hk,hτ,hresult,hi,ho⟩:=
    Problem18IMPUniformKernelFromMatrix20261002.intertwiner_from_equations_run F S T hρ
      (by simp [ρ,uw]) (by simp [ρ]) hcap hA
  have hall:=((Run.assign (x:=w.aB) (evalB_lit h5)).seq he).seq
    ((Run.assign (x:=uw.nR) eR).seq ((Run.assign (x:=uw.mR) eN').seq hk))
  refine ⟨τ,hall.mono ?_,hτ,hresult,hi.trans hin,ho.trans hout⟩
  simp only [budget,Expr.size,square]
  omega
end
end Mathproof.Problem18IMPDenseIntertwiner20261002
end

-- Module 1539/1686: Mathproof.Meta.Problem18OrderedIsometry20260930
section
/-! Exact decision criteria for ordered adjoint-stable matrix families.
The scalar normalizer is a correctness witness, not a computational oracle. -/
namespace Problem18OrderedIsometry20260930
open Matrix
open Problem18OrderedRecovery20260930
variable {K i ι : Type*} [Field K] [StarRing K]
  [Fintype i] [DecidableEq i] [Nonempty i]

end Problem18OrderedIsometry20260930
end

-- Module 1540/1686: Mathproof.Meta.Problem18OrderedFiniteDecision20260930
section
namespace Problem18OrderedFiniteDecision20260930
open Matrix
variable {K i ι : Type*} [Field K] [StarRing K]
  [Fintype i] [DecidableEq i] [Nonempty i]

end Problem18OrderedFiniteDecision20260930
end

-- Module 1541/1686: Mathproof.Meta.Problem18TwoIntertwinerRecovery20261001
section
namespace Mathproof.Problem18TwoIntertwinerRecovery20261001
open Matrix FiniteFieldOrthogonalUnitaryTI
open Problem18ExecutableIntertwiner20261001 Problem18ExecutableAlgebra20261001
open Problem18LargeSourcePredicate20261001 Problem18OrderedRecovery20260930
open Problem18OrthogonalAssembly (RectTensor rectAction)
variable {K : Type*} [Field K] [DecidableEq K] [StarRing K] {a b c n m : ℕ}

def gramScalar (hn : 0<n) (X : Matrix (Fin n) (Fin n) K) : K :=
  (Xᴴ*X) ⟨0,hn⟩ ⟨0,hn⟩

def firstSolution (A B : RectTensor a b c K) : Option (Matrix (Fin b) (Fin b) K) :=
  intertwiner (firstFamily A) (firstFamily B)

def computedInverse (X : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  Matrix.ofArray (Problem18ArrayBirdCharpoly20260930.inverse n
    (Problem18ArrayBirdCharpoly20260930.arrayOf X))
    (Problem18ArrayBirdCharpoly20260930.inverse_size n _)

theorem computedInverse_eq (X : Matrix (Fin n) (Fin n) K) : computedInverse X=X⁻¹ := by
  rw [computedInverse,Problem18ArrayBirdCharpoly20260930.inverse_correct _
    (Problem18ArrayBirdCharpoly20260930.arrayOf_size X)]
  simp only [Problem18ArrayBirdCharpoly20260930.arrayOf,Matrix.ofArray_ofFn]

def undoFirst (B : RectTensor a b c K) (X : Matrix (Fin b) (Fin b) K) : RectTensor a b c K :=
  rectAction 1 (computedInverse X) 1 B

def secondTarget (B : RectTensor a b c K) (X : Matrix (Fin b) (Fin b) K) (d : K)
    (t : Fin (b*b)) : Matrix (Fin a) (Fin a) K :=
  d • secondIndexed (undoFirst B X) t

def secondSolution (hb : 0<b) (A B : RectTensor a b c K) (X : Matrix (Fin b) (Fin b) K) :
    Option (Matrix (Fin a) (Fin a) K) :=
  intertwiner (secondIndexed A) (secondTarget B X (gramScalar hb X))

theorem selected_scalar_gram (hn : 0<n) (S T : Fin m→Matrix (Fin n) (Fin n) K)
    (mate : Fin m→Fin m) (hS : ∀j,(S (mate j))ᴴ=S j) (hT : ∀j,(T (mate j))ᴴ=T j)
    (hg : Algebra.adjoin K (Set.range S)=⊤) (X : Matrix (Fin n) (Fin n) K)
    (hx : intertwiner S T=some X) :
    gramScalar hn X≠0 ∧ star (gramScalar hn X)=gramScalar hn X ∧ Xᴴ*X=gramScalar hn X • 1 := by
  letI : Nonempty (Fin n):=⟨⟨0,hn⟩⟩
  have h:=intertwiner_some S T X hx
  obtain ⟨d,hd0,hds,hd⟩:=ordered_scalar_gram S T mate hS hT hg X h.1 h.2
  have he : gramScalar hn X=d := by simp [gramScalar,hd]
  simpa only [he] using And.intro hd0 (And.intro hds hd)

theorem firstSolution_correct (hb : 0<b) (A B : RectTensor a b c K) (hA : Good A)
    (X : Matrix (Fin b) (Fin b) K) (hx : firstSolution A B=some X) :
    IsUnit X ∧ gramScalar hb X≠0 ∧ star (gramScalar hb X)=gramScalar hb X ∧
      Xᴴ*X=gramScalar hb X • 1 := by
  letI : Nonempty (Fin b):=⟨⟨0,hb⟩⟩
  exact ⟨intertwiner_isUnit _ _ hA.1 X hx,
    selected_scalar_gram hb _ _ id (firstFamily_mate A) (firstFamily_mate B) hA.1 X hx⟩

def secondMate (t : Fin (b*b)) : Fin (b*b) := finProdFinEquiv (finProdFinEquiv.symm t).swap

theorem secondIndexed_mate (A : RectTensor a b c K) (t : Fin (b*b)) :
    (secondIndexed A (secondMate t))ᴴ=secondIndexed A t := by
  simp only [secondIndexed,secondMate,Equiv.symm_apply_apply,secondFamily_mate]

theorem secondIndexed_generates (A : RectTensor a b c K) (hA : Good A) :
    Algebra.adjoin K (Set.range (secondIndexed A))=⊤ := by
  have he : Set.range (secondIndexed A)=Set.range (secondFamily A) := by
    ext X
    constructor
    · rintro ⟨t,rfl⟩; exact ⟨finProdFinEquiv.symm t,rfl⟩
    · rintro ⟨t,rfl⟩; exact ⟨finProdFinEquiv t,by simp [secondIndexed]⟩
  rw [he]
  exact hA.2

theorem secondSolution_correct (ha : 0<a) (hb : 0<b) (A B : RectTensor a b c K)
    (hA : Good A) (X : Matrix (Fin b) (Fin b) K) (hx : firstSolution A B=some X)
    (P : Matrix (Fin a) (Fin a) K) (hp : secondSolution hb A B X=some P) :
    IsUnit P ∧ gramScalar ha P≠0 ∧ star (gramScalar ha P)=gramScalar ha P ∧
      Pᴴ*P=gramScalar ha P • 1 := by
  letI : Nonempty (Fin a):=⟨⟨0,ha⟩⟩
  have hd:=(firstSolution_correct hb A B hA X hx).2.2.1
  have ht : ∀t,(secondTarget B X (gramScalar hb X) (secondMate t))ᴴ=
      secondTarget B X (gramScalar hb X) t := by
    intro t
    simp only [secondTarget,Matrix.conjTranspose_smul,hd,secondIndexed_mate]
  exact ⟨intertwiner_isUnit _ _ (secondIndexed_generates A hA) P hp,
    selected_scalar_gram ha _ _ secondMate (secondIndexed_mate A) ht
      (secondIndexed_generates A hA) P hp⟩

/-- Undoing an arbitrary scalar multiple of the first isometry scales all remaining slices. -/
theorem undoFirst_scalar (B : RectTensor a b c K) (Q : Matrix (Fin b) (Fin b) K)
    (hQ : IsUnitary Q) (z : K) (hz : z≠0) :
    undoFirst B (z • Q)=z⁻¹ • undoFirst B Q := by
  have hi : Q⁻¹=Qᴴ := Matrix.inv_eq_left_inv hQ
  have hs : (z • Q)⁻¹=z⁻¹ • Qᴴ := Matrix.inv_eq_left_inv (by
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,hQ,inv_mul_cancel₀ hz,one_smul])
  simp only [undoFirst,computedInverse_eq,rectAction,hi,hs,Matrix.kronecker,Matrix.kronecker_smul,Matrix.transpose_smul,
    Matrix.mul_smul]

/-- The d_b correction exactly cancels the first solution's arbitrary scalar. -/
theorem scalar_corrected_second (B : RectTensor a b c K) (Q : Matrix (Fin b) (Fin b) K)
    (hQ : IsUnitary Q) (z : K) (hz : z≠0) (kl : Fin b×Fin b) :
    (star z*z) • secondFamily (undoFirst B (z • Q)) kl=secondFamily (undoFirst B Q) kl := by
  rw [undoFirst_scalar B Q hQ z hz]
  have he : middleSlice (z⁻¹ • undoFirst B Q)=fun k=>z⁻¹ • middleSlice (undoFirst B Q) k := rfl
  simp only [secondFamily,he,Problem18CorrectedCrossGram20260930.crossGram_smul,smul_smul]
  have hc : (star z*z)*(star (z⁻¹)*z⁻¹)=1 := by
    rw [star_inv₀]
    field_simp [hz,star_ne_zero.mpr hz]
  rw [hc,one_smul]

theorem gramScalar_smul_unitary (hb : 0 < b) (Q : Matrix (Fin b) (Fin b) K)
    (hQ : IsUnitary Q) (z : K) : gramScalar hb (z • Q)=star z*z := by
  change Qᴴ*Q=1 at hQ
  simp only [gramScalar,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,hQ]
  simp [mul_comm]

/-- The correction computed from the returned first solution equals the correction
obtained from any genuine first isometry, with no scalar-root search. -/
theorem actual_second_correction (hb : 0 < b) (A B : RectTensor a b c K)
    (hA : Good A) (X Q : Matrix (Fin b) (Fin b) K)
    (hx : firstSolution A B=some X) (hQ : IsUnitary Q)
    (hQi : ∀j,Q*firstFamily A j=firstFamily B j*Q) :
    secondTarget B X (gramScalar hb X)=secondIndexed (undoFirst B Q) := by
  letI : Nonempty (Fin b):=⟨⟨0,hb⟩⟩
  have hh:=intertwiner_some _ _ X hx
  have hQ0 : Q≠0 := by
    intro he
    have hz : Qᴴ*Q=1:=hQ
    rw [he,Matrix.mul_zero] at hz
    exact zero_ne_one hz
  obtain ⟨z,hz⟩:=intertwiner_line (firstFamily A) (firstFamily B) Q X hQ0 hA.1 hQi hh.2
  have hz0 : z≠0 := by
    intro he
    apply hh.1
    simpa [he] using hz
  subst X
  ext t i j
  change (gramScalar hb (z • Q) • secondFamily (undoFirst B (z • Q))
    (finProdFinEquiv.symm t)) i j = _
  rw [gramScalar_smul_unitary hb Q hQ z,scalar_corrected_second B Q hQ z hz0]
  rfl

end Mathproof.Problem18TwoIntertwinerRecovery20261001
end

-- Module 1542/1686: Mathproof.Meta.Problem18LargeRecoveryCriterion20261001
section
namespace Mathproof.Problem18LargeRecoveryCriterion20261001
open Matrix FiniteFieldOrthogonalUnitaryTI
open Problem18OrthogonalAssembly (RectTensor rectAction)
open Problem18LargeSourcePredicate20261001 Problem18LargeSourceCovariance20261001
open Problem18TwoIntertwinerRecovery20261001 Problem18ExecutableIntertwiner20261001
open Problem18ExecutableAlgebra20261001 Problem18OrderedRecovery20260930
variable {K : Type*} [Field K] [DecidableEq K] [StarRing K] {a b c : ℕ}

def Equivalent (A B : RectTensor a b c K) : Prop :=
  ∃P Q R,IsUnitary P ∧ IsUnitary Q ∧ IsUnitary R ∧ rectAction P Q R A=B

theorem action_comp (A : RectTensor a b c K)
    (P P' : Matrix (Fin a) (Fin a) K) (Q Q' : Matrix (Fin b) (Fin b) K)
    (R R' : Matrix (Fin c) (Fin c) K) :
    rectAction P' Q' R' (rectAction P Q R A)=rectAction (P'*P) (Q'*Q) (R'*R) A := by
  simp only [rectAction,Matrix.kronecker,Matrix.mul_kronecker_mul,
    Matrix.transpose_mul,Matrix.mul_assoc]

theorem undoFirst_action (A : RectTensor a b c K)
    (P : Matrix (Fin a) (Fin a) K) (Q : Matrix (Fin b) (Fin b) K)
    (R : Matrix (Fin c) (Fin c) K) (hQ : IsUnitary Q) :
    undoFirst (rectAction P Q R A) Q=rectAction P 1 R A := by
  rw [undoFirst,computedInverse_eq,Matrix.inv_eq_left_inv hQ,action_comp]
  change rectAction (1*P) (Qᴴ*Q) (1*R) A=rectAction P 1 R A
  rw [show Qᴴ*Q=1 from hQ]
  simp

theorem second_undo_action (A : RectTensor a b c K)
    (P : Matrix (Fin a) (Fin a) K) (Q : Matrix (Fin b) (Fin b) K)
    (R : Matrix (Fin c) (Fin c) K) (hQ : IsUnitary Q) (hR : IsUnitary R)
    (t : Fin (b*b)) :
    secondIndexed (undoFirst (rectAction P Q R A) Q) t=P*secondIndexed A t*Pᴴ := by
  rw [undoFirst_action A P Q R hQ]
  unfold secondIndexed
  rw [secondFamily_action A P 1 R hR]
  simp [Matrix.one_apply,apply_ite]

theorem unitary_ne_zero {n : ℕ} (hn : 0 < n) (P : Matrix (Fin n) (Fin n) K)
    (hP : IsUnitary P) : P≠0 := by
  letI : Nonempty (Fin n):=⟨⟨0,hn⟩⟩
  intro hz
  have h : Pᴴ*P=1:=hP
  simp [hz] at h

/-- Every genuine tensor isomorphism lies on the two lines returned by the
actual Gaussian solvers. No full-rank hypothesis is used. -/
theorem returned_pair_lines (ha : 0 < a) (hb : 0 < b)
    (A B : RectTensor a b c K) (hA : Good A)
    (X : Matrix (Fin b) (Fin b) K) (Y : Matrix (Fin a) (Fin a) K)
    (hx : firstSolution A B=some X) (hy : secondSolution hb A B X=some Y)
    (P : Matrix (Fin a) (Fin a) K) (Q : Matrix (Fin b) (Fin b) K)
    (R : Matrix (Fin c) (Fin c) K) (hP : IsUnitary P) (hQ : IsUnitary Q)
    (hR : IsUnitary R) (hact : rectAction P Q R A=B) :
    ∃z w : K,z≠0 ∧ w≠0 ∧ X=z • Q ∧ Y=w • P := by
  letI : Nonempty (Fin a):=⟨⟨0,ha⟩⟩
  letI : Nonempty (Fin b):=⟨⟨0,hb⟩⟩
  have hQi : ∀j,Q*firstFamily A j=firstFamily B j*Q := by
    intro j
    rw [←hact,firstFamily_action A P Q R hP hQ hR]
    rw [Matrix.mul_assoc,show Qᴴ*Q=1 from hQ,Matrix.mul_one]
  have hxx:=intertwiner_some _ _ X hx
  obtain ⟨z,hz⟩:=intertwiner_line _ _ Q X (unitary_ne_zero hb Q hQ) hA.1 hQi hxx.2
  have he:=actual_second_correction hb A B hA X Q hx hQ hQi
  have hPi : ∀t,P*secondIndexed A t=secondTarget B X (gramScalar hb X) t*P := by
    intro t
    rw [he,←hact,second_undo_action A P Q R hQ hR]
    rw [Matrix.mul_assoc,show Pᴴ*P=1 from hP,Matrix.mul_one]
  have hyy:=intertwiner_some _ _ Y hy
  obtain ⟨w,hw⟩:=intertwiner_line _ _ P Y (unitary_ne_zero ha P hP)
    (secondIndexed_generates A hA) hPi hyy.2
  refine ⟨z,w,?_,?_,hz,hw⟩
  · intro h; apply hxx.1; simpa [h] using hz
  · intro h; apply hyy.1; simpa [h] using hw

/-- The two chosen lines suffice for the full tensor query. Scalar choices here
are mathematical witnesses, eliminated by the finite normalization/final tests. -/
theorem equivalent_iff_selected_lines (ha : 0 < a) (hb : 0 < b)
    (A B : RectTensor a b c K) (hA : Good A)
    (X : Matrix (Fin b) (Fin b) K) (Y : Matrix (Fin a) (Fin a) K)
    (hx : firstSolution A B=some X) (hy : secondSolution hb A B X=some Y) :
    Equivalent A B ↔ ∃z w : K,∃R : Matrix (Fin c) (Fin c) K,
      IsUnitary (z • Y) ∧ IsUnitary (w • X) ∧ IsUnitary R ∧
        rectAction (z • Y) (w • X) R A=B := by
  constructor
  · rintro ⟨P,Q,R,hP,hQ,hR,hact⟩
    obtain ⟨z,w,hz0,hw0,hz,hw⟩:=returned_pair_lines ha hb A B hA X Y hx hy P Q R hP hQ hR hact
    refine ⟨w⁻¹,z⁻¹,R,?_,?_,hR,?_⟩
    all_goals simp only [hz,hw,smul_smul,inv_mul_cancel₀ hz0,inv_mul_cancel₀ hw0,one_smul]
    · exact hP
    · exact hQ
    · exact hact
  · rintro ⟨z,w,R,hP,hQ,hR,hact⟩
    exact ⟨z • Y,w • X,R,hP,hQ,hR,hact⟩

def scalarNorm (z : K) : K := star z*z

theorem scalarNorm_mul (z w : K) : scalarNorm (z*w)=scalarNorm z*scalarNorm w := by
  simp only [scalarNorm,star_mul]
  ring

theorem scalarNorm_div (z w : K) : scalarNorm (z/w)=scalarNorm z/scalarNorm w := by
  simp only [scalarNorm,star_div₀]
  ring

theorem unitary_smul_of_norm {n : ℕ} (z : K) (R : Matrix (Fin n) (Fin n) K)
    (hz : scalarNorm z=1) (hR : IsUnitary R) : IsUnitary (z • R) := by
  change (z • R)ᴴ*(z • R)=1
  rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    show Rᴴ*R=1 from hR,show star z*z=1 from hz,one_smul]

theorem unitary_smul_iff {n : ℕ} (hn : 0 < n) (Y : Matrix (Fin n) (Fin n) K)
    (d : K) (hd : Yᴴ*Y=d • 1) (z : K) : IsUnitary (z • Y) ↔ scalarNorm z*d=1 := by
  change (z • Y)ᴴ*(z • Y)=1 ↔ _
  rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hd,smul_smul]
  constructor
  · intro h
    have hh:=congrArg (fun M : Matrix (Fin n) (Fin n) K=>M ⟨0,hn⟩ ⟨0,hn⟩) h
    simpa [scalarNorm] using hh
  · intro h
    rw [show star z*z*d=1 from h,one_smul]

def outerImage (A : RectTensor a b c K) (Y : Matrix (Fin a) (Fin a) K)
    (X : Matrix (Fin b) (Fin b) K) : RectTensor a b c K :=
  A*(Matrix.kronecker Y X).transpose

theorem action_scalars (A : RectTensor a b c K) (Y : Matrix (Fin a) (Fin a) K)
    (X : Matrix (Fin b) (Fin b) K) (R : Matrix (Fin c) (Fin c) K) (z w : K) :
    rectAction (z • Y) (w • X) R A=R*((z*w) • outerImage A Y X) := by
  simp only [rectAction,outerImage,Matrix.kronecker,Matrix.smul_kronecker,
    Matrix.kronecker_smul,smul_smul,Matrix.transpose_smul,Matrix.mul_smul,Matrix.mul_assoc]
  rw [mul_comm w z]

def FinalScalar (H B : RectTensor a b c K) (d : K) : Prop :=
  ∃u : K,scalarNorm u*d=1 ∧ ∃R : Matrix (Fin c) (Fin c) K,
    IsUnitary R ∧ R*(u • H)=B

theorem finalScalar_iff_fixed (H B : RectTensor a b c K) (d v : K)
    (hv : scalarNorm v*d=1) :
    FinalScalar H B d ↔ ∃R : Matrix (Fin c) (Fin c) K,IsUnitary R ∧ R*(v • H)=B := by
  have hv0 : v≠0 := by intro h; simp [h,scalarNorm] at hv
  have hd0 : d≠0 := by intro h; simp [h] at hv
  have hn0 : scalarNorm v≠0 := by intro h; simp [h] at hv
  constructor
  · rintro ⟨u,hu,R,hR,he⟩
    have hn : scalarNorm u=scalarNorm v:=mul_right_cancel₀ hd0 (hu.trans hv.symm)
    refine ⟨(u/v) • R,unitary_smul_of_norm _ R ?_ hR,?_⟩
    · rw [scalarNorm_div,hn,div_self hn0]
    · rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,div_mul_cancel₀ _ hv0]
      simpa only [Matrix.mul_smul] using he
  · rintro ⟨R,hR,he⟩
    exact ⟨v,hv,R,hR,he⟩

/-- Full scalar reduction of the recognized-source query for every target rank. -/
theorem equivalent_iff_scalar_tests (ha : 0 < a) (hb : 0 < b)
    (A B : RectTensor a b c K) (hA : Good A)
    (X : Matrix (Fin b) (Fin b) K) (Y : Matrix (Fin a) (Fin a) K)
    (hx : firstSolution A B=some X) (hy : secondSolution hb A B X=some Y) :
    Equivalent A B ↔ (∃z : K,scalarNorm z*gramScalar ha Y=1) ∧
      (∃w : K,scalarNorm w*gramScalar hb X=1) ∧
      FinalScalar (outerImage A Y X) B (gramScalar ha Y*gramScalar hb X) := by
  have hgY:=(secondSolution_correct ha hb A B hA X hx Y hy).2.2.2
  have hgX:=(firstSolution_correct hb A B hA X hx).2.2.2
  rw [equivalent_iff_selected_lines ha hb A B hA X Y hx hy]
  constructor
  · rintro ⟨z,w,R,hz,hw,hR,he⟩
    have hz':=(unitary_smul_iff ha Y _ hgY z).mp hz
    have hw':=(unitary_smul_iff hb X _ hgX w).mp hw
    refine ⟨⟨z,hz'⟩,⟨w,hw'⟩,z*w,?_,R,hR,?_⟩
    · rw [scalarNorm_mul]
      calc scalarNorm z*scalarNorm w*(gramScalar ha Y*gramScalar hb X)
          =(scalarNorm z*gramScalar ha Y)*(scalarNorm w*gramScalar hb X) := by ring
           _=1 := by rw [hz',hw',one_mul]
    · simpa only [action_scalars] using he
  · rintro ⟨⟨z,hz⟩,⟨w,hw⟩,hf⟩
    have hv : scalarNorm (z*w)*(gramScalar ha Y*gramScalar hb X)=1 := by
      rw [scalarNorm_mul]
      calc scalarNorm z*scalarNorm w*(gramScalar ha Y*gramScalar hb X)
          =(scalarNorm z*gramScalar ha Y)*(scalarNorm w*gramScalar hb X) := by ring
           _=1 := by rw [hz,hw,one_mul]
    obtain ⟨R,hR,he⟩:=(finalScalar_iff_fixed _ _ _ (z*w) hv).mp hf
    refine ⟨z,w,R,(unitary_smul_iff ha Y _ hgY z).mpr hz,
      (unitary_smul_iff hb X _ hgX w).mpr hw,hR,?_⟩
    simpa only [action_scalars] using he

end Mathproof.Problem18LargeRecoveryCriterion20261001
end

-- Module 1543/1686: Mathproof.Meta.Problem18KernelBoolean20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18KernelBoolean20261001
open Matrix Problem18ArrayElimination20260929 Problem18Elimination20260929
variable {K : Type*} [Field K] [DecidableEq K] {r s n : ℕ}

theorem dot_annihilates_kernel_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (M : Matrix κ ι K) (c : ι → K) :
    (∀ x ∈ LinearMap.ker M.mulVecLin, dotProduct c x = 0) ↔
      c ∈ LinearMap.range Mᵀ.mulVecLin := by
  constructor
  · intro hc
    have hmem : dotProductEquiv K ι c ∈ (LinearMap.ker M.mulVecLin).dualAnnihilator :=
      (Submodule.mem_dualAnnihilator _).mpr hc
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hmem
    obtain ⟨φ, hφ⟩ := hmem
    let v := (dotProductEquiv K κ).symm φ
    refine ⟨v, ?_⟩
    apply (dotProductEquiv K ι).injective
    apply LinearMap.ext
    intro x
    have he := congrArg (fun L : Module.Dual K (ι → K) => L x) hφ
    change φ (M *ᵥ x) = dotProduct c x at he
    change dotProduct (Mᵀ *ᵥ v) x = dotProduct c x
    rw [dotProduct_comm, Matrix.dotProduct_transpose_mulVec]
    have hv : dotProduct v (M *ᵥ x) = φ (M *ᵥ x) :=
      congrArg (fun L : Module.Dual K (κ → K) => L (M *ᵥ x))
        ((dotProductEquiv K κ).apply_symm_apply φ)
    exact hv.trans he
  · rintro ⟨v, rfl⟩ x hx
    change dotProduct (Mᵀ *ᵥ v) x = 0
    rw [dotProduct_comm, Matrix.dotProduct_transpose_mulVec]
    change M *ᵥ x = 0 at hx
    rw [hx, dotProduct_zero]

def rowCheck (A : Matrix (Fin r) (Fin n) K) (v : Fin n→K) : Bool×ℕ :=
  spanCheck ((List.finRange r).map (fun i=>Vector.ofFn (A i))) (Vector.ofFn v)

theorem rowCheck_correct (A : Matrix (Fin r) (Fin n) K) (v : Fin n→K) :
    (rowCheck A v).1=true ↔ ∀x∈LinearMap.ker A.toLin',dotProduct v x=0 := by
  rw [rowCheck,spanCheck_iff]
  simp only [read_ofFn,rowSpan,List.map_map,Function.comp_def]
  have he : {v | v∈(List.finRange r).map (fun i=>A i)}=Set.range (fun i=>A i) := by
    ext w
    simp only [Set.mem_setOf_eq,List.mem_map,List.mem_finRange,true_and,Set.mem_range]
  rw [he,Matrix.toLin'_apply',dot_annihilates_kernel_iff,Matrix.range_mulVecLin]
  rfl

def kernelLeCheck (A : Matrix (Fin r) (Fin n) K) (B : Matrix (Fin s) (Fin n) K) : Bool :=
  (List.finRange s).all (fun i=>(rowCheck A (B i)).1)

theorem kernelLeCheck_correct (A : Matrix (Fin r) (Fin n) K) (B : Matrix (Fin s) (Fin n) K) :
    kernelLeCheck A B=true ↔ LinearMap.ker A.toLin' ≤ LinearMap.ker B.toLin' := by
  simp only [kernelLeCheck,List.all_eq_true,List.mem_finRange,forall_true_left,rowCheck_correct]
  constructor
  · intro h x hx
    apply funext
    intro i
    exact h i x hx
  · intro h i x hx
    exact congrFun (h hx) i

def kernelEqCheck (A : Matrix (Fin r) (Fin n) K) (B : Matrix (Fin s) (Fin n) K) : Bool :=
  kernelLeCheck A B && kernelLeCheck B A

theorem kernelEqCheck_correct (A : Matrix (Fin r) (Fin n) K) (B : Matrix (Fin s) (Fin n) K) :
    kernelEqCheck A B=true ↔ LinearMap.ker A.toLin'=LinearMap.ker B.toLin' := by
  rw [kernelEqCheck,Bool.and_eq_true,kernelLeCheck_correct,kernelLeCheck_correct]
  exact ⟨fun h=>le_antisymm h.1 h.2,fun h=>⟨h.le,h.ge⟩⟩

end Mathproof.Problem18KernelBoolean20261001
end

-- Module 1544/1686: Mathproof.Meta.Problem18RectangularKernelChecks20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18RectangularKernelChecks20261001
open Matrix Problem18KernelBoolean20261001 Problem18MarkedRecovery20260929
variable {K ι : Type*} [Field K] [DecidableEq K] [Fintype ι] [DecidableEq ι] {r s n : ℕ}

def check (e : Fin n≃ι) (A : Matrix (Fin r) ι K) (B : Matrix (Fin s) ι K) : Bool :=
  kernelEqCheck (A.submatrix id e) (B.submatrix id e)

theorem submatrix_mulVec_coordinates (e : Fin n≃ι) (A : Matrix (Fin r) ι K) (x : ι→K) :
    (A.submatrix id e)*ᵥ(x ∘ e)=A*ᵥx := by
  rw [Matrix.submatrix_mulVec_equiv]
  simp [Function.comp_def]

theorem check_correct (e : Fin n≃ι) (A : Matrix (Fin r) ι K) (B : Matrix (Fin s) ι K) :
    check e A B=true ↔ LinearMap.ker A.toLin'=LinearMap.ker B.toLin' := by
  rw [check,kernelEqCheck_correct]
  constructor
  · intro h
    ext x
    have hh:=SetLike.ext_iff.mp h (x ∘ e)
    change (A.submatrix id e)*ᵥ(x ∘ e)=0 ↔ (B.submatrix id e)*ᵥ(x ∘ e)=0 at hh
    change A*ᵥx=0 ↔ B*ᵥx=0
    simpa only [submatrix_mulVec_coordinates] using hh
  · intro h
    ext x
    have hh:=SetLike.ext_iff.mp h (x ∘ e.symm)
    change A*ᵥ(x ∘ e.symm)=0 ↔ B*ᵥ(x ∘ e.symm)=0 at hh
    change (A.submatrix id e)*ᵥx=0 ↔ (B.submatrix id e)*ᵥx=0
    simpa only [Matrix.submatrix_mulVec_equiv,Function.comp_def,id_eq] using hh

def marked (A : Matrix (Fin r) ι K) (v : Fin r→K) : Matrix (Fin r) (ι⊕Fin 1) K :=
  fun i=>Sum.elim (A i) (fun _=>v i)

theorem marked_mulVec (A : Matrix (Fin r) ι K) (v : Fin r→K) (x : (ι⊕Fin 1)→K) :
    marked A v*ᵥx=augment A.toLin' v (x ∘ Sum.inl,x (Sum.inr 0)) := by
  ext i
  simp [marked,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,augment_apply,
    Matrix.toLin'_apply,Fin.sum_univ_one,smul_eq_mul,mul_comm]

theorem marked_kernel_iff (A : Matrix (Fin r) ι K) (B : Matrix (Fin r) ι K) (v : Fin r→K) :
    LinearMap.ker (marked A v).toLin'=LinearMap.ker (marked B v).toLin' ↔
      LinearMap.ker (augment A.toLin' v)=LinearMap.ker (augment B.toLin' v) := by
  constructor
  · intro h
    ext x
    have hh:=SetLike.ext_iff.mp h (Sum.elim x.1 (fun _ : Fin 1=>x.2))
    change marked A v*ᵥ_=0 ↔ marked B v*ᵥ_=0 at hh
    change augment A.toLin' v x=0 ↔ augment B.toLin' v x=0
    simpa only [marked_mulVec,Function.comp_def,Sum.elim_inl,Sum.elim_inr] using hh
  · intro h
    ext x
    change marked A v*ᵥx=0 ↔ marked B v*ᵥx=0
    rw [marked_mulVec,marked_mulVec]
    exact SetLike.ext_iff.mp h _

def markedCheck (e : Fin n≃ι) (A B : Matrix (Fin r) ι K) (v : Fin r→K) : Bool :=
  check (finSumFinEquiv.symm.trans (Equiv.sumCongr e (Equiv.refl (Fin 1)))) (marked A v) (marked B v)

theorem markedCheck_correct (e : Fin n≃ι) (A B : Matrix (Fin r) ι K) (v : Fin r→K) :
    markedCheck e A B v=true ↔
      LinearMap.ker (augment A.toLin' v)=LinearMap.ker (augment B.toLin' v) := by
  rw [markedCheck,check_correct,marked_kernel_iff]

end Mathproof.Problem18RectangularKernelChecks20261001
end

-- Module 1545/1686: Mathproof.Meta.Problem18CharTwoScaledRecovery20260930
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Explicit characteristic-two scalar recovery by powering. -/
namespace Mathproof.Problem18CharTwoScaledRecovery20260930
open Matrix Problem18OrthogonalAssembly Problem18MarkedRecovery20260929
open Mathproof.Problem18FinalFactor20260930
open Mathproof.Problem18ScaledFinalFactor20260930
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

def squareRoot (s : K) : K := s ^ (Fintype.card K / 2)

theorem squareRoot_sq (s : K) : squareRoot s * squareRoot s = s := by
  have he : Fintype.card K % 2 = 0 :=
    FiniteField.even_card_of_char_two (ringChar.eq K 2)
  have hc : Fintype.card K / 2 * 2 = Fintype.card K := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero he)
  rw [squareRoot, ← pow_two, ← pow_mul, hc, FiniteField.pow_card]

theorem squareRoot_unique (s u : K) (hu : u * u = s) : u = squareRoot s := by
  apply CharTwo.sq_injective
  simpa only [pow_two, hu] using (squareRoot_sq s).symm

/-- Exact marked test, with a concrete finite-field power instead of root search. -/
theorem explicit_scaled_factor_iff {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H D : Matrix (Fin n) ι K) (s : K) :
    (∃ u : K, u * u = s ∧ ∃ R : Matrix (Fin n) (Fin n) K,
      IsOrthogonal R ∧ R * (u • H) = D) ↔
      LinearMap.ker (augment (squareRoot s • H).toLin' (standardMarker n)) =
        LinearMap.ker (augment D.toLin' (standardMarker n)) ∧
      s • (H.transpose * H) = D.transpose * D := by
  constructor
  · rintro ⟨u, hu, hR⟩
    have he := squareRoot_unique s u hu
    subst u
    exact (scaled_marked_factor_iff H D (squareRoot s) s (squareRoot_sq s)).mp hR
  · intro h
    exact ⟨squareRoot s, squareRoot_sq s,
      (scaled_marked_factor_iff H D (squareRoot s) s (squareRoot_sq s)).mpr h⟩

end Mathproof.Problem18CharTwoScaledRecovery20260930
end

-- Module 1546/1686: Mathproof.Meta.Problem18LargeFinalChecks20261001
section
namespace Mathproof.Problem18LargeFinalChecks20261001
open Matrix FiniteFieldOrthogonalUnitaryTI
open Problem18OrthogonalAssembly (RectTensor)
open Problem18LargeRecoveryCriterion20261001 Problem18RectangularKernelChecks20261001
open Problem18ScaledFinalFactor20260930
variable {K : Type*} [Field K] [DecidableEq K] [StarRing K] {a b c : ℕ}

def oddNormalizer (card : ℕ) (d : K) : Bool := decide (d^(card/2)=1)

def unitaryFinal (H B : RectTensor a b c K) (d : K) : Bool :=
  check finProdFinEquiv.symm H B && decide (d⁻¹ • (Hᴴ*H)=Bᴴ*B)

def oddFinal (card : ℕ) (H B : RectTensor a b c K) (d : K) : Bool :=
  oddNormalizer card d⁻¹ && check finProdFinEquiv.symm H B &&
    decide (d⁻¹ • (H.transpose*H)=B.transpose*B)

def charTwoFinal (card : ℕ) (H B : RectTensor a b c K) (d : K) : Bool :=
  markedCheck finProdFinEquiv.symm (d⁻¹^(card/2) • H) B (fun _=>1) &&
    decide (d⁻¹ • (H.transpose*H)=B.transpose*B)

theorem scalarNorm_scale_iff (d z : K) (hd : d≠0) : scalarNorm z*d=1 ↔ scalarNorm z=d⁻¹ := by
  constructor
  · intro h
    calc scalarNorm z=(scalarNorm z*d)*d⁻¹ := by rw [mul_assoc,mul_inv_cancel₀ hd,mul_one]
         _=d⁻¹ := by rw [h,one_mul]
  · intro h
    rw [h,inv_mul_cancel₀ hd]

theorem finalScalar_norm_iff (H B : RectTensor a b c K) (d : K) (hd : d≠0) :
    FinalScalar H B d ↔ ∃u : K,star u*u=d⁻¹ ∧ ∃R : Matrix (Fin c) (Fin c) K,
      IsUnitary R ∧ R*(u • H)=B := by
  unfold FinalScalar
  simp_rw [scalarNorm_scale_iff d _ hd]
  rfl

theorem normalizer_iff_square [TrivialStar K] (d : K) (hd : d≠0) :
    (∃z : K,scalarNorm z*d=1) ↔ IsSquare d := by
  simp_rw [scalarNorm_scale_iff d _ hd]
  simp only [scalarNorm,star_trivial]
  rw [←isSquare_inv]
  exact ⟨fun ⟨z,hz⟩=>⟨z,hz.symm⟩,fun ⟨z,hz⟩=>⟨z,hz.symm⟩⟩

theorem oddNormalizer_correct [Fintype K] [TrivialStar K]
    (hchar : ringChar K≠2) (d : K) (hd : d≠0) :
    oddNormalizer (Fintype.card K) d=true ↔ ∃z : K,scalarNorm z*d=1 := by
  rw [oddNormalizer,decide_eq_true_eq,normalizer_iff_square d hd]
  exact (FiniteField.isSquare_iff hchar hd).symm

theorem unitary_normalizer [Fintype K] {F : Type*} [Field F] [Fintype F] [Algebra F K]
    (hc : Nat.card K=Nat.card F^2) (hs : ∀x : K,star x=x^Nat.card F)
    (d : K) (hd : d≠0) (hfix : star d=d) : ∃z : K,scalarNorm z*d=1 := by
  obtain ⟨z,hz⟩:=Problem18HermitianWitt20260929.hermitian_scalar_normalizer hc hs d hd hfix
  exact ⟨z,hz⟩

theorem charTwo_normalizer [Fintype K] [TrivialStar K] (hchar : ringChar K=2)
    (d : K) (hd : d≠0) : ∃z : K,scalarNorm z*d=1 :=
  (normalizer_iff_square d hd).mpr (FiniteField.isSquare_of_char_two hchar d)

theorem unitaryFinal_correct [Fintype K] {F : Type*} [Field F] [Fintype F] [Algebra F K]
    (hc : Nat.card K=Nat.card F^2) (hs : ∀x : K,star x=x^Nat.card F)
    (H B : RectTensor a b c K) (d : K) (hd : d≠0) (hfix : star d=d) :
    unitaryFinal H B d=true ↔ FinalScalar H B d := by
  rw [unitaryFinal,Bool.and_eq_true,check_correct,decide_eq_true_eq,finalScalar_norm_iff H B d hd]
  exact (scaled_unitary_factor_iff hc hs H B d⁻¹ (inv_ne_zero hd)
    (by simp only [star_inv₀,hfix])).symm

theorem oddFinal_correct [Fintype K] [TrivialStar K] [NeZero (2 : K)]
    (hchar : ringChar K≠2) (H B : RectTensor a b c K) (d : K) (hd : d≠0) :
    oddFinal (Fintype.card K) H B d=true ↔ FinalScalar H B d := by
  rw [oddFinal,Bool.and_eq_true,Bool.and_eq_true,oddNormalizer,decide_eq_true_eq,
    check_correct,decide_eq_true_eq,finalScalar_norm_iff H B d hd]
  rw [←FiniteField.isSquare_iff hchar (inv_ne_zero hd)]
  simp only [star_trivial,FiniteFieldOrthogonalUnitaryTI.IsUnitary,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  exact and_assoc.trans (scaled_odd_factor_iff H B d⁻¹ (inv_ne_zero hd)).symm

theorem charTwoFinal_correct [Fintype K] [TrivialStar K] [CharP K 2]
    (H B : RectTensor a b c K) (d : K) (hd : d≠0) :
    charTwoFinal (Fintype.card K) H B d=true ↔ FinalScalar H B d := by
  rw [charTwoFinal,Bool.and_eq_true,markedCheck_correct,decide_eq_true_eq,
    finalScalar_norm_iff H B d hd]
  simp only [star_trivial,FiniteFieldOrthogonalUnitaryTI.IsUnitary,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  simpa only [Problem18CharTwoScaledRecovery20260930.squareRoot,
    Problem18CharTwoOrthogonalColumn20260930.standardMarker_eq_one,
    Problem18OrthogonalAssembly.IsOrthogonal] using
    (Problem18CharTwoScaledRecovery20260930.explicit_scaled_factor_iff H B d⁻¹).symm

end Mathproof.Problem18LargeFinalChecks20261001
end

-- Module 1547/1686: Mathproof.Meta.Problem18LargeDecision20261001
section
namespace Mathproof.Problem18LargeDecision20261001
open Matrix FiniteFieldOrthogonalUnitaryTI
open Problem18OrthogonalAssembly (RectTensor rectAction)
open Problem18LargeSourcePredicate20261001 Problem18TwoIntertwinerRecovery20261001
open Problem18LargeRecoveryCriterion20261001 Problem18LargeFinalChecks20261001
open Problem18ExecutableIntertwiner20261001 Problem18ExecutableAlgebra20261001
variable {K : Type*} [Field K] [DecidableEq K] [StarRing K] {a b c : ℕ}

def largeCheck (ha : 0 < a) (hb : 0 < b) (u : Bool) (char card : ℕ)
    (A B : RectTensor a b c K) : Bool :=
  match firstSolution A B with
  | none=>false
  | some X=>match secondSolution hb A B X with
    | none=>false
    | some Y=>
      let dx:=gramScalar hb X
      let dy:=gramScalar ha Y
      let H:=outerImage A Y X
      if u then unitaryFinal H B (dy*dx)
      else if char=2 then charTwoFinal card H B (dy*dx)
      else oddNormalizer card dy && oddNormalizer card dx && oddFinal card H B (dy*dx)

theorem first_equivalent_intertwiner (A B : RectTensor a b c K)
    (P : Matrix (Fin a) (Fin a) K) (Q : Matrix (Fin b) (Fin b) K)
    (R : Matrix (Fin c) (Fin c) K) (hP : IsUnitary P) (hQ : IsUnitary Q)
    (hR : IsUnitary R) (he : rectAction P Q R A=B) :
    ∀j,Q*firstFamily A j=firstFamily B j*Q := by
  intro j
  rw [←he,firstFamily_action A P Q R hP hQ hR j,Matrix.mul_assoc,
    show Qᴴ*Q=1 from hQ,Matrix.mul_one]

theorem first_failure (hb : 0 < b) (A B : RectTensor a b c K)
    (hx : firstSolution A B=none) : ¬Equivalent A B := by
  rintro ⟨P,Q,R,hP,hQ,hR,he⟩
  exact unitary_ne_zero hb Q hQ ((intertwiner_none_iff _ _).mp hx Q
    (first_equivalent_intertwiner A B P Q R hP hQ hR he))

theorem second_failure (ha : 0 < a) (hb : 0 < b) (A B : RectTensor a b c K)
    (hA : Good A) (X : Matrix (Fin b) (Fin b) K)
    (hx : firstSolution A B=some X) (hy : secondSolution hb A B X=none) : ¬Equivalent A B := by
  rintro ⟨P,Q,R,hP,hQ,hR,he⟩
  have hi:=first_equivalent_intertwiner A B P Q R hP hQ hR he
  have hc:=actual_second_correction hb A B hA X Q hx hQ hi
  apply unitary_ne_zero ha P hP
  apply (intertwiner_none_iff _ _).mp hy P
  intro t
  rw [hc,←he,second_undo_action A P Q R hQ hR,Matrix.mul_assoc,
    show Pᴴ*P=1 from hP,Matrix.mul_one]

theorem largeCheck_unitary [Fintype K] {F : Type*} [Field F] [Fintype F] [Algebra F K]
    (hc : Nat.card K=Nat.card F^2) (hs : ∀x : K,star x=x^Nat.card F)
    (ha : 0 < a) (hb : 0 < b) (char card : ℕ)
    (A B : RectTensor a b c K) (hA : Good A) :
    largeCheck ha hb true char card A B=true ↔ Equivalent A B := by
  cases hx : firstSolution A B with
  | none => simp only [largeCheck,hx,Bool.false_eq_true]; exact (iff_false_intro (first_failure hb A B hx)).symm
  | some X =>
    cases hy : secondSolution hb A B X with
    | none => simp only [largeCheck,hx,hy,Bool.false_eq_true]; exact (iff_false_intro (second_failure ha hb A B hA X hx hy)).symm
    | some Y =>
      have hX:=firstSolution_correct hb A B hA X hx
      have hY:=secondSolution_correct ha hb A B hA X hx Y hy
      simp only [largeCheck,hx,hy,ite_true]
      rw [unitaryFinal_correct hc hs _ _ _ (mul_ne_zero hY.2.1 hX.2.1)
        (by simp only [star_mul,hY.2.2.1,hX.2.2.1]; ring)]
      rw [equivalent_iff_scalar_tests ha hb A B hA X Y hx hy]
      exact ⟨fun h=>⟨unitary_normalizer hc hs _ hY.2.1 hY.2.2.1,
        unitary_normalizer hc hs _ hX.2.1 hX.2.2.1,h⟩,fun h=>h.2.2⟩

theorem largeCheck_odd [Fintype K] [TrivialStar K] [NeZero (2 : K)]
    (hchar : ringChar K≠2) (ha : 0 < a) (hb : 0 < b)
    (A B : RectTensor a b c K) (hA : Good A) :
    largeCheck ha hb false (ringChar K) (Fintype.card K) A B=true ↔ Equivalent A B := by
  cases hx : firstSolution A B with
  | none => simp only [largeCheck,hx,Bool.false_eq_true]; exact (iff_false_intro (first_failure hb A B hx)).symm
  | some X =>
    cases hy : secondSolution hb A B X with
    | none => simp only [largeCheck,hx,hy,Bool.false_eq_true]; exact (iff_false_intro (second_failure ha hb A B hA X hx hy)).symm
    | some Y =>
      have hX:=firstSolution_correct hb A B hA X hx
      have hY:=secondSolution_correct ha hb A B hA X hx Y hy
      simp only [largeCheck,hx,hy,Bool.false_eq_true,ite_false,if_neg hchar,
        Bool.and_eq_true]
      rw [oddNormalizer_correct hchar _ hY.2.1,oddNormalizer_correct hchar _ hX.2.1,
        oddFinal_correct hchar _ _ _ (mul_ne_zero hY.2.1 hX.2.1),
        equivalent_iff_scalar_tests ha hb A B hA X Y hx hy]
      exact and_assoc

theorem largeCheck_charTwo [Fintype K] [TrivialStar K] [CharP K 2]
    (ha : 0 < a) (hb : 0 < b) (A B : RectTensor a b c K) (hA : Good A) :
    largeCheck ha hb false 2 (Fintype.card K) A B=true ↔ Equivalent A B := by
  cases hx : firstSolution A B with
  | none => simp only [largeCheck,hx,Bool.false_eq_true]; exact (iff_false_intro (first_failure hb A B hx)).symm
  | some X =>
    cases hy : secondSolution hb A B X with
    | none => simp only [largeCheck,hx,hy,Bool.false_eq_true]; exact (iff_false_intro (second_failure ha hb A B hA X hx hy)).symm
    | some Y =>
      have hX:=firstSolution_correct hb A B hA X hx
      have hY:=secondSolution_correct ha hb A B hA X hx Y hy
      simp only [largeCheck,hx,hy,Bool.false_eq_true,ite_false,ite_true]
      rw [charTwoFinal_correct _ _ _ (mul_ne_zero hY.2.1 hX.2.1),
        equivalent_iff_scalar_tests ha hb A B hA X Y hx hy]
      exact ⟨fun h=>⟨charTwo_normalizer (ringChar.eq K 2) _ hY.2.1,
        charTwo_normalizer (ringChar.eq K 2) _ hX.2.1,h⟩,fun h=>h.2.2⟩

end Mathproof.Problem18LargeDecision20261001
end

-- Module 1548/1686: Mathproof.Meta.Problem18LargeRootDecision20261001
section
namespace Mathproof.Problem18LargeRootDecision20261001
open Matrix FiniteFieldOrthogonalUnitaryTI
open Problem18OrthogonalAssembly (RectTensor)
open Problem18LargeRootPredicate20261001 Problem18LargeSourcePredicate20261001
open Problem18LargeDecision20261001 Problem18TwoIntertwinerRecovery20261001
open Problem18LargeRecoveryCriterion20261001 Problem18LargeFinalChecks20261001
open Problem18ExecutableIntertwiner20261001 Problem18ExecutableAlgebra20261001
open Problem18RectangularKernelChecks20261001 Problem18AllFormatRoot20260930
variable {K : Type} [Field K] [DecidableEq K] {a b c : ℕ}

def rawGram {n : ℕ} (hn : 0 < n) (u : Bool) (q : ℕ) (X : Matrix (Fin n) (Fin n) K) : K :=
  (rawAdjoint u q X*X) ⟨0,hn⟩ ⟨0,hn⟩

def rawSecondIndexed (u : Bool) (q : ℕ) (A : RectTensor a b c K) (t : Fin (b*b)) :
    Matrix (Fin a) (Fin a) K := rawSecond u q A (finProdFinEquiv.symm t)

/-- Literal field-operation program, parameterized by the characteristic and q
already present in the input; no involution or normalization oracle is supplied. -/
def rawLargeCheck (ha : 0 < a) (hb : 0 < b) (u : Bool) (p q : ℕ)
    (A B : RectTensor a b c K) : Bool :=
  let card:=if u then q*q else q
  match intertwiner (rawFirst u q A) (rawFirst u q B) with
  | none=>false
  | some X=>
    let dx:=rawGram hb u q X
    match intertwiner (rawSecondIndexed u q A)
      (fun t=>dx • rawSecondIndexed u q (undoFirst B X) t) with
    | none=>false
    | some Y=>
      let dy:=rawGram ha u q Y
      let H:=outerImage A Y X
      if u then check finProdFinEquiv.symm H B &&
        decide ((dy*dx)⁻¹ • (rawAdjoint u q H*H)=rawAdjoint u q B*B)
      else if p=2 then charTwoFinal card H B (dy*dx)
      else oddNormalizer card dy && oddNormalizer card dx && oddFinal card H B (dy*dx)

section Compatible
variable [StarRing K] (u : Bool) (q : ℕ) (hs : ∀x : K,(if u then x^q else x)=star x)
include hs

theorem rawGram_eq {n : ℕ} (hn : 0 < n) (X : Matrix (Fin n) (Fin n) K) :
    rawGram hn u q X=gramScalar hn X := by
  rw [rawGram,rawAdjoint_eq u q hs]
  rfl

theorem rawSecondIndexed_eq (A : RectTensor a b c K) : rawSecondIndexed u q A=secondIndexed A := by
  funext t
  rw [rawSecondIndexed,rawSecond_eq u q hs]
  rfl

theorem rawLargeCheck_eq (ha : 0 < a) (hb : 0 < b) (p : ℕ) (A B : RectTensor a b c K) :
    rawLargeCheck ha hb u p q A B=largeCheck ha hb u p (if u then q*q else q) A B := by
  simp only [rawLargeCheck,largeCheck,firstSolution,secondSolution,secondTarget,
    rawFirst_eq u q hs,rawSecondIndexed_eq u q hs,rawGram_eq u q hs,
    rawAdjoint_eq u q hs,unitaryFinal]
  rfl

theorem root_equivalent_iff (A B : RectTensor a b c K) :
    equivalent u q A B ↔ Equivalent A B := by
  simp only [equivalent,Equivalent,root_isometry_iff u q hs]
end Compatible

/-- Exact root-facing recognized-source query in both modes, every positive
format and every target rank. The supplied field presentation determines p. -/
theorem rawLargeCheck_correct [Fintype K] (F : FieldPresentation K)
    (ha : 0 < a) (hb : 0 < b) (u : Bool) (q : ℕ) (hv : validSize K u q)
    (A B : RectTensor a b c K) (hA : RawGood u q A) :
    rawLargeCheck ha hb u F.p q A B=true ↔ equivalent u q A B := by
  have hp : F.p=ringChar K := by
    letI : CharP K F.p:=F.characteristic
    exact (ringChar.eq K F.p).symm
  cases u with
  | false =>
    letI : StarRing K:=identityStar
    letI : TrivialStar K:=⟨fun _=>rfl⟩
    have hs : ∀x : K,(if false then x^q else x)=star x:=fun _=>rfl
    rw [rawLargeCheck_eq false q hs,root_equivalent_iff false q hs,hp]
    have hG:=(rawGood_iff false q hs A).mp hA
    have hcard : q=Fintype.card K:=hv
    simp only [Bool.false_eq_true,ite_false,hcard]
    by_cases ht : ringChar K=2
    · letI : CharP K 2:=ht ▸ inferInstanceAs (CharP K (ringChar K))
      rw [ht]
      exact largeCheck_charTwo ha hb A B hG
    · letI : NeZero (2 : K):=⟨by
        intro hz
        letI : CharP K 2:=(CharP.charP_iff_prime_eq_zero (R:=K) Nat.prime_two).mpr hz
        exact ht (ringChar.eq K 2)⟩
      exact largeCheck_odd ht ha hb A B hG
  | true =>
    let d:=Classical.choice (Problem18UnitaryRootField20260930.exists_unitaryFieldData q hv)
    letI : StarRing K:=d.starRing
    let L:=Problem18InvolutionNorm20260930.fixedField d.automorphism
    letI : Fintype L:=Fintype.ofFinite L
    have hs : ∀x : K,(if true then x^q else x)=star x:=fun x=>(d.star_eq_power x).symm
    rw [rawLargeCheck_eq true q hs,root_equivalent_iff true q hs]
    exact largeCheck_unitary (F:=L) d.quadratic_card d.star_eq_fixed_card ha hb F.p _ A B
      ((rawGood_iff true q hs A).mp hA)

end Mathproof.Problem18LargeRootDecision20261001
end

-- Module 1555/1686: Mathproof.Meta.Problem18PairLargeFinalLoop20261004
section
/-!
# PAIR-LARGE-FINAL: loop infrastructure

* `forLoop_run`: a generic counted loop `for idx < cnt do body` with an indexed invariant.
* `cmpLoop_run`: a raw-word comparison loop; it clears/sets a flag register unless all
  compared words agree.
* `loadA_run`, `storeA_run`: PAIR-LARGE's bank load/store for an arbitrary private array.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Mathproof.Problem18PairLargeFinalLoop20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Mathproof.Problem18PairLargeWords20261004 Mathproof.Problem18PairLargeBank20261004
open Mathproof.Problem18PairLargeStage20261004

/-! ## Generic counted loop -/

def incr (idx : String) : Com := .assign idx (.add (.var idx) (.lit 1))

def forLoop (idx cnt : String) (body : Com) : Com :=
  .seq (.assign idx (.lit 0)) (.while (.lt (.var idx) (.var cnt)) (.seq body (incr idx)))

theorem forLoop_run {B n P : ℕ} (idx cnt : String) (body : Com) (hic : idx ≠ cnt)
    (I : ℕ → Env → Prop) {σ : Env} (hn : σ.vars cnt = n) (hnB : n < B)
    (h0 : I 0 (σ.setVar idx 0))
    (hstep : ∀ i < n, ∀ ρ, I i ρ → ρ.vars idx = i → ρ.vars cnt = n →
      ∃ ρ', Run B body ρ ρ' P ∧ ρ'.vars idx = i ∧ ρ'.vars cnt = n ∧
        I (i+1) (ρ'.setVar idx (i+1))) :
    ∃ τ, Run B (forLoop idx cnt body) σ τ ((P+8)*n+6) ∧ I n τ ∧ τ.vars idx = n := by
  have hci : cnt ≠ idx := Ne.symm hic
  let J : Env → Prop := fun ρ => ∃ i ≤ n, ρ.vars idx = i ∧ ρ.vars cnt = n ∧ I i ρ
  have hJ0 : J (σ.setVar idx 0) := ⟨0, Nat.zero_le _, by simp, by simp [hci, hn], h0⟩
  have hdef : ∀ ρ, J ρ → ∃ v, (Cond.lt (.var idx) (.var cnt)).evalB B ρ = some v := by
    rintro ρ ⟨i, hi, hix, hc, _⟩
    exact evalB_condLt_vars (by omega) (by omega)
  have hstep' : ∀ ρ, J ρ → (Cond.lt (.var idx) (.var cnt)).evalB B ρ = some true →
      ∃ ρ', Run B (.seq body (incr idx)) ρ ρ' (P+4) ∧ J ρ' ∧
        n - ρ'.vars idx < n - ρ.vars idx := by
    rintro ρ ⟨i, hi, hix, hc, hI⟩ hcond
    have hcv := evalB_condLt (B := B) (evalB_var (σ := ρ) (x := idx) (by omega))
      (evalB_var (σ := ρ) (x := cnt) (by omega))
    rw [hcond, hix, hc] at hcv
    have hlt : i < n := by simpa using hcv.symm
    obtain ⟨ρ', hr, hix', hc', hI'⟩ := hstep i hlt ρ hI hix hc
    have he : (Expr.add (.var idx) (.lit 1)).evalB B ρ' = some (i+1) := by
      have := evalB_bin (op := Bop.add) (evalB_var (σ := ρ') (x := idx) (B := B) (by omega))
        (evalB_lit (σ := ρ') (B := B) (n := 1) (by omega)) (by show ρ'.vars idx + 1 < B; omega)
      simpa [hix'] using this
    refine ⟨ρ'.setVar idx (i+1), (hr.seq (Run.assign he)).mono (by simp [Expr.size]),
      ⟨i+1, by omega, by simp, by simp [hci, hc'], hI'⟩, ?_⟩
    simp; omega
  obtain ⟨τ, hr, ⟨i, hi, hix, hc, hI⟩, hf⟩ := Run.while_count J (fun ρ => n - ρ.vars idx) (P+4)
    hdef hstep' hJ0
  have hcv := evalB_condLt (B := B) (evalB_var (σ := τ) (x := idx) (by omega))
    (evalB_var (σ := τ) (x := cnt) (by omega))
  rw [hf, hix, hc] at hcv
  have hge : ¬ i < n := by simpa using hcv.symm
  have hin : i = n := by omega
  subst hin
  refine ⟨τ, ((Run.assign (evalB_lit (σ := σ) (n := 0) (by omega))).seq hr).mono ?_, hI, hix⟩
  simp [Cond.size, Expr.size]
  nlinarith

/-! ## Word comparison loop -/

def cIdx : String := "P18.pair.final.cmp.idx"
def cS : String := "P18.pair.final.cmp.s"
def cD : String := "P18.pair.final.cmp.d"
def cCnt : String := "P18.pair.final.cmp.cnt"

def cmpBody (arr flag : String) (rhs : Expr) (v : ℕ) : Com :=
  .ite (.eq (.get arr (.add (.var cS) (.var cIdx))) rhs) .skip (.assign flag (.lit v))

def cmpLoop (arr flag : String) (rhs : Expr) (v : ℕ) : Com :=
  forLoop cIdx cCnt (cmpBody arr flag rhs v)

/-- Compare against the word at `d + idx` of the same array. -/
def rhsPair (arr : String) : Expr := .get arr (.add (.var cD) (.var cIdx))

open Classical in
theorem cmpLoop_run {B n s : ℕ} (arr flag : String) (rhs : Expr) (v : ℕ) {σ : Env}
    (hf1 : flag ≠ cIdx) (hf2 : flag ≠ cCnt) (hf3 : flag ≠ cS)
    (hS : σ.vars cS = s) (hn : σ.vars cCnt = n)
    (hlen : s + n ≤ (σ.arrs arr).length) (hlenB : (σ.arrs arr).length < B)
    (hwords : ∀ j < n, (σ.arrs arr).getD (s+j) 0 < B) (hv : v < B)
    (R : ℕ → ℕ)
    (hR : ∀ ρ : Env, ρ.arrs = σ.arrs → (∀ x, x ≠ cIdx → x ≠ flag → ρ.vars x = σ.vars x) →
      ρ.vars cIdx < n → rhs.evalB B ρ = some (R (ρ.vars cIdx))) :
    ∃ τ, Run B (cmpLoop arr flag rhs v) σ τ ((rhs.size+16)*n+6) ∧
      τ.vars flag = (if ∀ j < n, (σ.arrs arr).getD (s+j) 0 = R j then σ.vars flag else v) ∧
      (∀ x, x ≠ cIdx → x ≠ flag → τ.vars x = σ.vars x) ∧ τ.arrs = σ.arrs ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  let L : ℕ → ℕ := fun j => (σ.arrs arr).getD (s+j) 0
  let I : ℕ → Env → Prop := fun i ρ =>
    ρ.arrs = σ.arrs ∧ (∀ x, x ≠ cIdx → x ≠ flag → ρ.vars x = σ.vars x) ∧
    ρ.vars flag = (if ∀ j < i, L j = R j then σ.vars flag else v) ∧
    ρ.inp = σ.inp ∧ ρ.out = σ.out
  have hnB : n < B := by omega
  have h0 : I 0 (σ.setVar cIdx 0) := by
    refine ⟨rfl, ?_, ?_, rfl, rfl⟩
    · intro x hx _; simp [hx]
    · simp [hf1]
  obtain ⟨τ, hr, hI, _⟩ := forLoop_run (B := B) (n := n) (P := rhs.size + 8) cIdx cCnt
    (cmpBody arr flag rhs v) (by decide) I hn hnB h0 (by
      intro i hi ρ hρ hix hc
      obtain ⟨ha, hvars, hfl, hin, hout⟩ := hρ
      have hsρ : ρ.vars cS = s := (hvars cS (by decide) (Ne.symm hf3)).trans hS
      have eA : (Expr.add (.var cS) (.var cIdx)).evalB B ρ = some (s+i) := by
        have := evalB_bin (op := Bop.add) (evalB_var (σ := ρ) (x := cS) (B := B)
          (by rw [hsρ]; omega)) (evalB_var (σ := ρ) (x := cIdx) (B := B) (by omega))
          (by show ρ.vars cS + ρ.vars cIdx < B; rw [hsρ, hix]; omega)
        simpa [hsρ, hix] using this
      have hget : (ρ.arrs arr)[s+i]? = some (L i) := by
        rw [ha, List.getElem?_eq_getElem (show s+i < (σ.arrs arr).length by omega)]
        simp [L, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show s+i < (σ.arrs arr).length by omega)]
      have eL : (Expr.get arr (.add (.var cS) (.var cIdx))).evalB B ρ = some (L i) :=
        evalB_get eA hget (hwords i hi)
      have eR : rhs.evalB B ρ = some (R i) := by
        have := hR ρ ha hvars (by omega); rwa [hix] at this
      have hc := evalB_condEq eL eR
      have hcs : (Cond.eq (.get arr (.add (.var cS) (.var cIdx))) rhs).size = rhs.size + 5 := by
        simp [Cond.size, Expr.size]; omega
      by_cases heq : L i = R i
      · have hcT : (Cond.eq (.get arr (.add (.var cS) (.var cIdx))) rhs).evalB B ρ = some true := by
          rw [hc]; simp [heq]
        refine ⟨ρ, (Run.ite_true hcT Run.skip).mono (by omega), hix, ((hvars cCnt (by decide) (Ne.symm hf2)).trans hn), ?_⟩
        refine ⟨by simp [ha], ?_, ?_, by simp [hin], by simp [hout]⟩
        · intro x hx1 hx2; simp [hx1]; exact hvars x hx1 hx2
        · simp only [vars_setVar, if_neg hf1]
          rw [hfl]
          by_cases hall : ∀ j < i, L j = R j
          · have hall' : ∀ j < i+1, L j = R j := by
              intro j hj
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
              · exact hall j h
              · subst h; exact heq
            rw [if_pos hall, if_pos hall']
          · have hall' : ¬ ∀ j < i+1, L j = R j := fun h => hall (fun j hj => h j (by omega))
            rw [if_neg hall, if_neg hall']
      · have hcF : (Cond.eq (.get arr (.add (.var cS) (.var cIdx))) rhs).evalB B ρ = some false := by
          rw [hc]; simp [heq]
        refine ⟨ρ.setVar flag v, (Run.ite_false hcF (Run.assign (evalB_lit hv))).mono
          (by simp [Expr.size]; omega), by simp [hf1.symm, hix], ?_, ?_⟩
        · simp [Ne.symm hf2]; exact ((hvars cCnt (by decide) (Ne.symm hf2)).trans hn)
        refine ⟨by simp [ha], ?_, ?_, by simp [hin], by simp [hout]⟩
        · intro x hx1 hx2; simp [hx1, hx2]; exact hvars x hx1 hx2
        · have hall' : ¬ ∀ j < i+1, L j = R j := fun h => heq (h i (by omega))
          simp only [vars_setVar, if_true, if_neg hf1]
          rw [if_neg hall'])
  obtain ⟨ha, hvars, hfl, hin, hout⟩ := hI
  exact ⟨τ, hr.mono (by nlinarith), hfl, hvars, ha, hin, hout⟩

/-! ## Load / store against an arbitrary private array -/

variable {K : Type} [Field K] (F : FieldPresentation K)

theorem loadA_run {W Sn bankLen L : Nat} (arr : String) (harr : arr ≠ canonical.mem)
    {σ : Env} (hG : Glob F W Sn bankLen σ)
    (hV : ValidMemory F W σ) {s d n : Expr} {sv dv nv : Nat} {v : Nat → K}
    (hcs : Clean s) (hcd : Clean d) (hcn : Clean n)
    (hs : s.evalB W σ = some sv) (hd : d.evalB W σ = some dv)
    (hn : n.evalB W σ = some (F.e * nv))
    (hlenA : (σ.arrs arr).length = L) (hLW : L < W)
    (hbank : Vals F arr σ sv nv v)
    (hsl : sv + F.e * nv ≤ L) (hdlo : F.e ≤ dv)
    (hdl : dv + F.e * nv ≤ F.e + 1 + Sn * F.e) :
    ∃ τ, Run W (copyBlock arr canonical.mem s d n) σ τ
        (20 * (F.e * nv) + 13 + s.size + d.size + n.size) ∧
      Glob F W Sn bankLen τ ∧ ValidMemory F W τ ∧
      MemVals F τ dv nv v ∧
      (∀ j, (j < dv ∨ dv + F.e * nv ≤ j) →
        (τ.arrs canonical.mem).getD j 0 = (σ.arrs canonical.mem).getD j 0) ∧
      (∀ x, x ∉ wcRegs → τ.vars x = σ.vars x) ∧
      (∀ a, a ≠ canonical.mem → τ.arrs a = σ.arrs a) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hB2 : 1 < W := by have := hG.mem_word; have := hG.mem_len; have := F.degree_pos; omega
  have hlt := vals_lt F hbank
  have hpW : F.p < W := by
    have : F.p + 1 ≤ (F.p + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
    have := hG.arith; omega
  obtain ⟨τ, hr, hv, ha, hl, hdata, hi, ho⟩ := copyBlock_run (B := W) arr canonical.mem
    harr σ hcs hcd hcn hs hd hn (by rw [hlenA]; exact hsl)
    (by rw [hG.mem_len]; exact hdl) (by rw [hlenA]; exact hLW) hG.mem_word
    (by intro j hj; have h1 := hlt j hj; omega) hB2
  have hregs : ∀ x ∈ [canonical.e, canonical.p, canonical.modBase], x ∉ wcRegs := by decide
  have hG' : Glob F W Sn bankLen τ := Glob.transfer F hG
    (hv _ (hregs _ (by simp))) (hv _ (hregs _ (by simp))) (hv _ (hregs _ (by simp)))
    (by intro i; rw [hdata, if_neg (by have := i.isLt; omega)])
    (by intro a; by_cases ha' : a = canonical.mem
        · subst ha'; exact hl
        · rw [ha a ha'])
  have hframe : ∀ j, (j < dv ∨ dv + F.e * nv ≤ j) →
      (τ.arrs canonical.mem).getD j 0 = (σ.arrs canonical.mem).getD j 0 := by
    intro j hj; rw [hdata, if_neg (by omega)]
  refine ⟨τ, hr, hG', hG'.valid F ?_, ?_, hframe, hv, ha, hi, ho⟩
  · intro j hj
    rw [hdata]
    split_ifs with hin
    · exact hlt (j - dv) (by omega)
    · exact hV.coefficients j (by rw [← hl]; exact hj)
  · intro i hi'
    exact decode_of_copy F hbank hdata i hi'

theorem storeA_run {W Sn bankLen L : Nat} (arr : String) (harr : arr ≠ canonical.mem)
    (hab : arr ≠ bank) {σ : Env} (hG : Glob F W Sn bankLen σ)
    {s d n : Expr} {sv dv nv : Nat} {v : Nat → K}
    (hcs : Clean s) (hcd : Clean d) (hcn : Clean n)
    (hs : s.evalB W σ = some sv) (hd : d.evalB W σ = some dv)
    (hn : n.evalB W σ = some (F.e * nv))
    (hmem : MemVals F σ sv nv v)
    (hcan : ∀ j < F.e * nv, (σ.arrs canonical.mem).getD (sv + j) 0 < F.p)
    (hsl : sv + F.e * nv ≤ F.e + 1 + Sn * F.e)
    (hlenA : (σ.arrs arr).length = L) (hLW : L < W)
    (hdl : dv + F.e * nv ≤ L) :
    ∃ τ, Run W (copyBlock canonical.mem arr s d n) σ τ
        (20 * (F.e * nv) + 13 + s.size + d.size + n.size) ∧
      Glob F W Sn bankLen τ ∧
      Vals F arr τ dv nv v ∧
      (∀ j, (j < dv ∨ dv + F.e * nv ≤ j) →
        (τ.arrs arr).getD j 0 = (σ.arrs arr).getD j 0) ∧
      (τ.arrs arr).length = L ∧
      (∀ x, x ∉ wcRegs → τ.vars x = σ.vars x) ∧
      (∀ a, a ≠ arr → τ.arrs a = σ.arrs a) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hB2 : 1 < W := by have := hG.mem_word; have := hG.mem_len; have := F.degree_pos; omega
  have hpW : F.p < W := by
    have : F.p + 1 ≤ (F.p + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
    have := hG.arith; omega
  obtain ⟨τ, hr, hv, ha, hl, hdata, hi, ho⟩ := copyBlock_run (B := W) canonical.mem arr
    (Ne.symm harr) σ hcs hcd hcn hs hd hn (by rw [hG.mem_len]; exact hsl)
    (by rw [hlenA]; exact hdl) hG.mem_word (by rw [hlenA]; exact hLW)
    (by intro j hj; have := hcan j hj; omega) hB2
  have hregs : ∀ x ∈ [canonical.e, canonical.p, canonical.modBase], x ∉ wcRegs := by decide
  have hG' : Glob F W Sn bankLen τ := Glob.transfer F hG
    (hv _ (hregs _ (by simp))) (hv _ (hregs _ (by simp))) (hv _ (hregs _ (by simp)))
    (by intro i; rw [ha _ (Ne.symm harr)])
    (by intro a; by_cases ha' : a = arr
        · subst ha'; exact hl
        · rw [ha a ha'])
  refine ⟨τ, hr, hG', ?_, ?_, hl.trans hlenA, hv, ha, hi, ho⟩
  · exact vals_of_copy F hcan (fun i hi' => hmem i hi') hdata
  · intro j hj; rw [hdata, if_neg (by omega)]

end Mathproof.Problem18PairLargeFinalLoop20261004
end

-- Module 1556/1686: Mathproof.Meta.Problem18PairLargeFinalEval20261004
section
/-!
# PAIR-LARGE-FINAL: register expressions, names and the stage state

* `Fine`: every intermediate value of a register expression is below the word bound;
  then `evalB` returns the unbounded value `evalN` (`evalB_fine`).
* `slots_of_valid`: the P33 slot interface from PAIR-LARGE's valid native memory, for any
  workspace register.
* names of the final stage and the stage invariant `FState`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mathproof.Problem18PairLargeFinalEval20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Mathproof.Problem18PairLargeWords20261004 Mathproof.Problem18PairLargeBank20261004
open Mathproof.Problem18PairLargeStage20261004 Mathproof.Problem18PairLargeExpr20261004
open Problem18ClaudeIMPSlots20261001

/-! ## Bounded evaluation -/

def Fine (B : Nat) (σ : Env) : Expr → Prop
  | .lit n => n < B
  | .var x => σ.vars x < B
  | .get _ _ => False
  | .bin op e f => Fine B σ e ∧ Fine B σ f ∧ op.apply (evalN σ e) (evalN σ f) < B

theorem evalB_fine {B : Nat} {σ : Env} : ∀ (e : Expr), Fine B σ e → e.evalB B σ = some (evalN σ e)
  | .lit _, h => evalB_lit h
  | .var _, h => evalB_var h
  | .get _ _, h => absurd h id
  | .bin _ e f, h => evalB_bin (evalB_fine e h.1) (evalB_fine f h.2.1) h.2.2

theorem evalN_congr {σ τ : Env} : ∀ (e : Expr), (∀ x ∈ reads e, τ.vars x = σ.vars x) →
    evalN τ e = evalN σ e
  | .lit _, _ => rfl
  | .var x, h => h x (by simp [reads])
  | .get _ _, _ => rfl
  | .bin op e f, h => by
    simp only [evalN]
    rw [evalN_congr e (fun x hx => h x (by simp [reads, hx])),
      evalN_congr f (fun x hx => h x (by simp [reads, hx]))]

theorem fine_congr {B : Nat} {σ τ : Env} : ∀ (e : Expr), (∀ x ∈ reads e, τ.vars x = σ.vars x) →
    Fine B σ e → Fine B τ e
  | .lit _, _, h => h
  | .var x, hr, h => by simp only [Fine] at h ⊢; rw [hr x (by simp [reads])]; exact h
  | .get _ _, _, h => h
  | .bin op e f, hr, h => by
    have he : ∀ x ∈ reads e, τ.vars x = σ.vars x := fun x hx => hr x (by simp [reads, hx])
    have hf : ∀ x ∈ reads f, τ.vars x = σ.vars x := fun x hx => hr x (by simp [reads, hx])
    exact ⟨fine_congr e he h.1, fine_congr f hf h.2.1, by
      rw [evalN_congr e he, evalN_congr f hf]; exact h.2.2⟩

/-- Evaluation transported along a register agreement. -/
theorem evalB_transport {B : Nat} {σ τ : Env} (e : Expr) (hr : ∀ x ∈ reads e, τ.vars x = σ.vars x)
    (h : Fine B σ e) : e.evalB B τ = some (evalN σ e) := by
  rw [evalB_fine e (fine_congr e hr h), evalN_congr e hr]

/-! ## Slots from valid native memory -/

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

/-! ## Names -/

def work : String := "P18.pair.final.work"

theorem work_ne_mem : work ≠ canonical.mem := by decide
theorem work_ne_bank : work ≠ bank := by decide
theorem work_ne_scratch : work ≠ canonical.scratch := by decide

/-- Inputs. -/
def rA : String := "P18.pair.final.a"
def rB : String := "P18.pair.final.b"
def rC : String := "P18.pair.final.c"
def rU : String := "P18.pair.final.u"
def rQ : String := "P18.pair.final.q"
def rH : String := "P18.pair.final.H"
def rT : String := "P18.pair.final.T"
def rDx : String := "P18.pair.final.dx"
def rDy : String := "P18.pair.final.dy"
/-- Output. -/
def rRes : String := "P18.pair.final.res"

/-- Internal registers. -/
def rN : String := "P18.pair.final.N"
def rW : String := "P18.pair.final.w"
def rEx : String := "P18.pair.final.ex"
def rSi : String := "P18.pair.final.sIdx"
def rNf : String := "P18.pair.final.nflag"
def rGf : String := "P18.pair.final.gflag"
def rKf : String := "P18.pair.final.kflag"
def rNz : String := "P18.pair.final.nz"
/-- Stage parameters. -/
def pSrc : String := "P18.pair.final.pSrc"
def pSc : String := "P18.pair.final.pSc"
def pOut : String := "P18.pair.final.pOut"
def pP : String := "P18.pair.final.pP"
def pQ : String := "P18.pair.final.pQ"
def kI : String := "P18.pair.final.kI"

/-- Physical native address of slot expression `k`: `e + 1 + e*k`. -/
def ph (k : Expr) : Expr := .add (.add (.var canonical.e) (.lit 1)) (.mul (.var canonical.e) k)

/-- Word offset `e*k`. -/
def wo (k : Expr) : Expr := .mul (.var canonical.e) k

theorem evalN_ph (σ : Env) (k : Expr) :
    evalN σ (ph k) = σ.vars canonical.e + 1 + σ.vars canonical.e * evalN σ k := rfl

theorem evalN_wo (σ : Env) (k : Expr) :
    evalN σ (wo k) = σ.vars canonical.e * evalN σ k := rfl

/-! ## Stage invariant -/

section State
variable {K : Type} [Field K] (F : FieldPresentation K)

structure FState (W Sn bankLen workLen : Nat) (σ : Env) : Prop where
  glob : Glob F W Sn bankLen σ
  tail : σ.vars memTail = 1 + Sn * F.e
  wlen : (σ.arrs work).length = workLen
  wword : workLen < W

theorem FState.transfer {W Sn bankLen workLen : Nat} {σ τ : Env}
    (h : FState F W Sn bankLen workLen σ) (hG : Glob F W Sn bankLen τ)
    (ht : τ.vars memTail = σ.vars memTail) (hw : (τ.arrs work).length = (σ.arrs work).length) :
    FState F W Sn bankLen workLen τ :=
  ⟨hG, ht.trans h.tail, hw.trans h.wlen, h.wword⟩

theorem FState.p_lt {W Sn bankLen workLen : Nat} {σ : Env} (h : FState F W Sn bankLen workLen σ) :
    F.p < W := by
  have : F.p + 1 ≤ (F.p + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  have := h.glob.arith; omega

theorem FState.mem_lt {W Sn bankLen workLen : Nat} {σ : Env} (h : FState F W Sn bankLen workLen σ) :
    F.e + 1 + Sn * F.e < W := by
  have := h.glob.mem_word; rw [h.glob.mem_len] at this; exact this

end State

end Mathproof.Problem18PairLargeFinalEval20261004
end

-- Module 1561/1686: Mathproof.Meta.Problem18PairLargeFinalOp20261004
section
/-!
# PAIR-LARGE-FINAL: the generic work-array operation stage

`opStage op`: reset native memory, load `n` values `va` from `work[oA..]` into slots
`0..n`, load `bc` values `vb` from `work[oB..]` into slots `n..n+bc`, run one field map
`out[i] = op(va i, vb (bs*i))` into slots `2n..3n` (`bs = 0` broadcasts `vb 0`), and store
the `n` results to `work[oO..]`.  All counts and offsets are registers.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Mathproof.Problem18PairLargeFinalOp20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Problem18IMPFieldCircuit20261001
open Mathproof.Problem18PairLargeWords20261004 Mathproof.Problem18PairLargeBank20261004
open Mathproof.Problem18PairLargeStage20261004 Mathproof.Problem18PairLargeExpr20261004
open Mathproof.Problem18PairLargeFieldMap20261004
open Mathproof.Problem18PairLargeFinalLoop20261004 Mathproof.Problem18PairLargeFinalEval20261004
open Problem18ClaudeIMPSlots20261001

/-! ## Small tools -/

theorem noVar_of_reads (y : String) : ∀ (e : Expr), y ∉ reads e → NoVar y e
  | .lit _, _ => trivial
  | .var x, h => by simp [reads] at h; exact fun h' => h h'.symm
  | .get _ i, h => noVar_of_reads y i (by simpa [reads] using h)
  | .bin _ e f, h => by
    simp only [reads, List.mem_append, not_or] at h
    exact ⟨noVar_of_reads y e h.1, noVar_of_reads y f h.2⟩

theorem clean_of (e : Expr) (h : ∀ x ∈ reads e, x ∉ wcRegs) : Clean e := by
  refine ⟨noVar_of_reads _ e ?_, noVar_of_reads _ e ?_, noVar_of_reads _ e ?_⟩ <;>
    intro hm <;> have := h _ hm <;> simp [wcRegs] at this

section
variable {K : Type} [Field K] (F : FieldPresentation K)

theorem Glob.setVar {W Sn bankLen : Nat} {σ : Env} (h : Glob F W Sn bankLen σ) (x : String)
    (v : Nat) (he : x ≠ canonical.e) (hp : x ≠ canonical.p) (hm : x ≠ canonical.modBase) :
    Glob F W Sn bankLen (σ.setVar x v) :=
  Glob.transfer F h (by simp [Ne.symm he]) (by simp [Ne.symm hp]) (by simp [Ne.symm hm])
    (fun _ => rfl) (fun _ => rfl)

theorem FState.setVar {W Sn bankLen workLen : Nat} {σ : Env}
    (h : FState F W Sn bankLen workLen σ) (x : String) (v : Nat) (he : x ≠ canonical.e)
    (hp : x ≠ canonical.p) (hm : x ≠ canonical.modBase) (ht : x ≠ memTail) :
    FState F W Sn bankLen workLen (σ.setVar x v) :=
  FState.transfer F h (Glob.setVar F h.glob x v he hp hm) (by simp [Ne.symm ht]) rfl

/-- Decoded slot `k` of native memory. -/
noncomputable def sv (σ : Env) (k : Nat) : K := decode F (slice F σ canonical (F.e + 1 + F.e * k))

theorem slice_frame {σ τ : Env} {base lo hi : Nat}
    (h : ∀ j, (j < lo ∨ hi ≤ j) → (τ.arrs canonical.mem).getD j 0 = (σ.arrs canonical.mem).getD j 0)
    (hd : base + F.e ≤ lo ∨ hi ≤ base) :
    slice F τ canonical base = slice F σ canonical base := by
  funext t
  have ht := t.isLt
  apply h
  rcases hd with hd | hd
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

/-- One field map against PAIR-LARGE's stage invariant. -/
theorem map_glob {W Sn bankLen : Nat} (op : Primitive) (fa fb : Expr) {A Bf : Nat → Nat}
    {n o : Nat} {σ : Env} (hG : Glob F W Sn bankLen σ) (hV : ValidMemory F W σ)
    (hcnt : σ.vars mCnt = n) (hout : σ.vars mOut = o) (hexp : σ.vars canonical.exp < W)
    (ho : F.e + 1 ≤ o) (hofit : o + F.e * n ≤ F.e + 1 + Sn * F.e)
    (ha_fit : ∀ i < n, A i + F.e ≤ F.e + 1 + Sn * F.e)
    (hb_fit : ∀ i < n, Bf i + F.e ≤ F.e + 1 + Sn * F.e)
    (ha_sep : ∀ i < n, A i + F.e ≤ o ∨ o + F.e * n ≤ A i)
    (hb_sep : ∀ i < n, Bf i + F.e ≤ o ∨ o + F.e * n ≤ Bf i)
    (ha_eval : ∀ ρ, Agree σ ρ → ρ.vars mIdx < n → fa.evalB W ρ = some (A (ρ.vars mIdx)))
    (hb_eval : ∀ ρ, Agree σ ρ → ρ.vars mIdx < n → fb.evalB W ρ = some (Bf (ρ.vars mIdx))) :
    ∃ τ, Run W (mapLoop op fa fb) σ τ (mapCost F op fa fb (σ.vars canonical.exp) n) ∧
      Glob F W Sn bankLen τ ∧ ValidMemory F W τ ∧
      (∀ x, x ≠ mIdx → x ∉ callRegisters → τ.vars x = σ.vars x) ∧
      (∀ arr, arr ≠ canonical.mem → arr ≠ canonical.scratch → τ.arrs arr = σ.arrs arr) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out ∧
      (∀ j, (j < o ∨ o + F.e * n ≤ j) →
        (τ.arrs canonical.mem).getD j 0 = (σ.arrs canonical.mem).getD j 0) ∧
      (∀ i < n, decode F (slice F τ canonical (o + F.e * i)) =
        op.value (σ.vars canonical.exp) (decode F (slice F σ canonical (A i)))
          (decode F (slice F σ canonical (Bf i)))) := by
  have hlen := hG.mem_len
  have hmod := hG.mod_reg
  have hin : MapInput F W fa fb A Bf n o σ :=
    { valid := hV, cnt := hcnt, out := hout, exp_word := hexp,
      out_fit := by rw [hlen]; exact hofit,
      out_mod := Or.inr (by rw [hmod]; omega),
      a_fit := fun i hi => by rw [hlen]; exact ha_fit i hi,
      b_fit := fun i hi => by rw [hlen]; exact hb_fit i hi,
      a_sep := ha_sep, b_sep := hb_sep, a_eval := ha_eval, b_eval := hb_eval }
  obtain ⟨τ, hr, hV', hvars, harr, hlens, hi, hoo, hfr, hval⟩ := mapLoop_run F op fa fb hin
  have hfr' : ∀ j, (j < o ∨ o + F.e * n ≤ j) →
      (τ.arrs canonical.mem).getD j 0 = (σ.arrs canonical.mem).getD j 0 := by
    intro j hj
    by_cases hjl : j < (σ.arrs canonical.mem).length
    · exact hfr j hjl hj
    · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by rw [hlens]; omega), List.getElem?_eq_none (by omega)]
  have hG' : Glob F W Sn bankLen τ := Glob.transfer F hG
    (hvars _ (by decide) (by decide)) (hvars _ (by decide) (by decide))
    (hvars _ (by decide) (by decide))
    (fun i => hfr' _ (Or.inl (by have := i.isLt; omega))) hlens
  exact ⟨τ, hr, hG', hV', hvars, harr, hi, hoo, hfr', hval⟩

end

/-! ## The stage -/

def oA : String := "P18.pair.final.op.a"
def oB : String := "P18.pair.final.op.b"
def oO : String := "P18.pair.final.op.o"
def oN : String := "P18.pair.final.op.n"
def oBc : String := "P18.pair.final.op.bc"
def oBs : String := "P18.pair.final.op.bs"

def faOp : Expr := ph (.var mIdx)
def fbOp : Expr := ph (.add (.var oN) (.mul (.var oBs) (.var mIdx)))
def outOp : Expr := ph (.add (.var oN) (.var oN))

def opStage (op : Primitive) : Com :=
  .seq reset <|
  .seq (copyBlock work canonical.mem (.var oA) (ph (.lit 0)) (wo (.var oN))) <|
  .seq (copyBlock work canonical.mem (.var oB) (ph (.var oN)) (wo (.var oBc))) <|
  .seq (.assign mOut outOp) <|
  .seq (.assign mCnt (.var oN)) <|
  .seq (mapLoop op faOp fbOp) <|
    copyBlock canonical.mem work outOp (.var oO) (wo (.var oN))

section Run
variable {K : Type} [Field K] (F : FieldPresentation K)

def opCost (Sn : Nat) (op : Primitive) (x n bc : Nat) : Nat :=
  20 * (1 + Sn * F.e) + 14 + (20 * (F.e * n) + 30) + (20 * (F.e * bc) + 30) + 20 +
    mapCost F op faOp fbOp x n + (20 * (F.e * n) + 40)

theorem opStage_run {W Sn bankLen workLen : Nat} (op : Primitive) {n bc bs a b o : Nat}
    {va vb : Nat → K} {σ : Env} (hS : FState F W Sn bankLen workLen σ)
    (ha : σ.vars oA = a) (hb : σ.vars oB = b) (ho : σ.vars oO = o) (hn : σ.vars oN = n)
    (hbcr : σ.vars oBc = bc) (hbsr : σ.vars oBs = bs)
    (hbs : (bs = 1 ∧ bc = n) ∨ (bs = 0 ∧ bc = 1)) (hn1 : 1 ≤ n)
    (hva : Vals F work σ a n va) (hvb : Vals F work σ b bc vb)
    (hafit : a + F.e * n ≤ workLen) (hbfit : b + F.e * bc ≤ workLen)
    (hofit : o + F.e * n ≤ workLen) (hcap : 3 * n ≤ Sn)
    (hexp : σ.vars canonical.exp < W) :
    ∃ τ, Run W (opStage op) σ τ (opCost F Sn op (σ.vars canonical.exp) n bc) ∧
      FState F W Sn bankLen workLen τ ∧
      Vals F work τ o n (fun i => op.value (σ.vars canonical.exp) (va i) (vb (bs * i))) ∧
      (∀ j, (j < o ∨ o + F.e * n ≤ j) → (τ.arrs work).getD j 0 = (σ.arrs work).getD j 0) ∧
      (∀ arr, arr ≠ canonical.mem → arr ≠ canonical.scratch → arr ≠ work →
        τ.arrs arr = σ.arrs arr) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have he := F.degree_pos
  have hG := hS.glob
  have hmemW := hS.mem_lt
  have hwW := hS.wword
  have hbc1 : bc ≤ n := by rcases hbs with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hnS : F.e * (3 * n) ≤ F.e * Sn := Nat.mul_le_mul_left _ hcap
  have hSe : F.e * Sn = Sn * F.e := Nat.mul_comm _ _
  have hn3 : F.e * (3 * n) = F.e * n + F.e * n + F.e * n := by ring
  have hbcn : F.e * bc ≤ F.e * n := Nat.mul_le_mul_left _ hbc1
  have hnW : F.e * n < W := by omega
  have hnW' : n ≤ F.e * n := Nat.le_mul_of_pos_left n he
  -- reset
  obtain ⟨σ1, hr1, hG1, hV1, hz1, hv1, ha1, hi1, ho1⟩ := reset_run F hG hS.tail
  have hw1 : σ1.arrs work = σ.arrs work := ha1 _ work_ne_mem
  have k1 : ∀ x ∈ [oA, oB, oO, oN, oBc, oBs, canonical.exp, memTail], σ1.vars x = σ.vars x :=
    fun x hx => hv1 x (by revert hx x; decide)
  have he1 : σ1.vars canonical.e = F.e := hG1.e_reg
  -- load A
  have eA1 : (Expr.var oA).evalB W σ1 = some a := by
    rw [← ha, ← k1 oA (by simp)]; exact evalB_var (by rw [k1 oA (by simp), ha]; omega)
  have eD1 : (ph (.lit 0)).evalB W σ1 = some (F.e + 1 + F.e * 0) := by
    have := evalB_fine (B := W) (σ := σ1) (ph (.lit 0))
      (by simp only [Fine, ph, evalN, Bop.apply, he1]; omega)
    simpa [ph, evalN, he1] using this
  have eN1 : (wo (.var oN)).evalB W σ1 = some (F.e * n) := by
    have := evalB_fine (B := W) (σ := σ1) (wo (.var oN))
      (by simp only [Fine, wo, evalN, Bop.apply, he1, k1 oN (by simp), hn]; omega)
    simpa [wo, evalN, he1, k1 oN (by simp), hn] using this
  obtain ⟨σ2, hr2, hG2, hV2, hM2, hf2, hv2, ha2, hi2, ho2⟩ := loadA_run F work work_ne_mem hG1 hV1
    (clean_of _ (by decide)) (clean_of _ (by decide)) (clean_of _ (by decide)) eA1 eD1 eN1
    (by rw [hw1]; exact hS.wlen) hwW (vals_frame F hva hw1) hafit (by omega) (by omega)
  have hw2 : σ2.arrs work = σ.arrs work := (ha2 _ work_ne_mem).trans hw1
  have k2 : ∀ x ∈ [oA, oB, oO, oN, oBc, oBs, canonical.exp, memTail], σ2.vars x = σ.vars x :=
    fun x hx => (hv2 x (by revert hx x; decide)).trans (k1 x hx)
  have he2 : σ2.vars canonical.e = F.e := hG2.e_reg
  -- load B
  have eB2 : (Expr.var oB).evalB W σ2 = some b := by
    rw [← hb, ← k2 oB (by simp)]; exact evalB_var (by rw [k2 oB (by simp), hb]; omega)
  have eD2 : (ph (.var oN)).evalB W σ2 = some (F.e + 1 + F.e * n) := by
    have := evalB_fine (B := W) (σ := σ2) (ph (.var oN))
      (by simp only [Fine, ph, evalN, Bop.apply, he2, k2 oN (by simp), hn]; omega)
    simpa [ph, evalN, he2, k2 oN (by simp), hn] using this
  have eC2 : (wo (.var oBc)).evalB W σ2 = some (F.e * bc) := by
    have := evalB_fine (B := W) (σ := σ2) (wo (.var oBc))
      (by simp only [Fine, wo, evalN, Bop.apply, he2, k2 oBc (by simp), hbcr]; omega)
    simpa [wo, evalN, he2, k2 oBc (by simp), hbcr] using this
  obtain ⟨σ3, hr3, hG3, hV3, hM3, hf3, hv3, ha3, hi3, ho3⟩ := loadA_run F work work_ne_mem hG2 hV2
    (clean_of _ (by decide)) (clean_of _ (by decide)) (clean_of _ (by decide)) eB2 eD2 eC2
    (by rw [hw2]; exact hS.wlen) hwW (vals_frame F hvb hw2) hbfit (by omega) (by omega)
  have hw3 : σ3.arrs work = σ.arrs work := (ha3 _ work_ne_mem).trans hw2
  have k3 : ∀ x ∈ [oA, oB, oO, oN, oBc, oBs, canonical.exp, memTail], σ3.vars x = σ.vars x :=
    fun x hx => (hv3 x (by revert hx x; decide)).trans (k2 x hx)
  have he3 : σ3.vars canonical.e = F.e := hG3.e_reg
  have hM2' : MemVals F σ3 (F.e + 1 + F.e * 0) n va := by
    intro i hi
    rw [slice_frame F hf3 (Or.inl ?_)]
    · exact hM2 i hi
    · have := Nat.mul_le_mul_left F.e (Nat.succ_le_of_lt hi)
      rw [Nat.mul_succ] at this; omega
  -- registers for the map
  have hnn : F.e * (n + n) = F.e * n + F.e * n := by ring
  have eO3 : outOp.evalB W σ3 = some (F.e + 1 + F.e * (n + n)) := by
    have := evalB_fine (B := W) (σ := σ3) outOp
      (by simp only [Fine, outOp, ph, evalN, Bop.apply, he3, k3 oN (by simp), hn]
          repeat' apply And.intro
          all_goals omega)
    simpa [outOp, ph, evalN, he3, k3 oN (by simp), hn] using this
  let σ4 := σ3.setVar mOut (F.e + 1 + F.e * (n + n))
  have r4 : Run W (.assign mOut outOp) σ3 σ4 (1 + outOp.size) := Run.assign eO3
  have eN4 : (Expr.var oN).evalB W σ4 = some n := by
    have h : σ4.vars oN = n := by simp [σ4, show oN ≠ mOut by decide, k3 oN (by simp), hn]
    rw [← h]; exact evalB_var (by rw [h]; omega)
  let σ5 := σ4.setVar mCnt n
  have r5 : Run W (.assign mCnt (.var oN)) σ4 σ5 2 := Run.assign eN4
  have hG5 : Glob F W Sn bankLen σ5 :=
    Glob.setVar F (Glob.setVar F hG3 _ _ (by decide) (by decide) (by decide)) _ _
      (by decide) (by decide) (by decide)
  have hV5 : ValidMemory F W σ5 :=
    Problem18IMPMatrixDot20261001.validMemory_setVar F
      (Problem18IMPMatrixDot20261001.validMemory_setVar F hV3 _ _ (by decide) (by decide)
        (by decide)) _ _ (by decide) (by decide) (by decide)
  have h5 : ∀ x ∈ [oA, oB, oO, oN, oBc, oBs, canonical.exp, memTail], σ5.vars x = σ.vars x := by
    intro x hx
    have hx1 : x ≠ mCnt := by revert hx x; decide
    have hx2 : x ≠ mOut := by revert hx x; decide
    simp only [σ5, σ4, vars_setVar, if_neg hx1, if_neg hx2]
    exact k3 x hx
  have he5 : σ5.vars canonical.e = F.e := hG5.e_reg
  have hexp5 : σ5.vars canonical.exp = σ.vars canonical.exp := h5 _ (by simp)
  -- the map
  let A : Nat → Nat := fun i => F.e + 1 + F.e * i
  let Bf : Nat → Nat := fun i => F.e + 1 + F.e * (n + bs * i)
  have hbsi : ∀ i < n, bs * i < bc := by
    intro i hi; rcases hbs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [one_mul, zero_mul] <;> omega
  have hbsi' : ∀ i < n, F.e * (n + bs * i) + F.e ≤ F.e * (n + n) := by
    intro i hi
    have h := hbsi i hi
    have := Nat.mul_le_mul_left F.e (show n + bs * i + 1 ≤ n + n by omega)
    rw [Nat.mul_succ] at this; exact this
  have hAi : ∀ i < n, F.e * i + F.e ≤ F.e * n := by
    intro i hi
    have := Nat.mul_le_mul_left F.e (Nat.succ_le_of_lt hi); rw [Nat.mul_succ] at this; exact this
  have hagree : ∀ ρ, Agree σ5 ρ → ρ.vars canonical.e = F.e ∧ ρ.vars oN = n ∧ ρ.vars oBs = bs := by
    intro ρ hρ
    refine ⟨(hρ _ (by decide) (by decide)).trans he5, ?_, ?_⟩
    · rw [hρ _ (by decide) (by decide), h5 oN (by simp), hn]
    · rw [hρ _ (by decide) (by decide), h5 oBs (by simp), hbsr]
  obtain ⟨σ6, hr6, hG6, hV6, hv6, ha6, hi6, ho6, hf6, hval6⟩ := map_glob F op faOp fbOp
    (A := A) (Bf := Bf) (n := n) (o := F.e + 1 + F.e * (n + n)) hG5 hV5
    (by simp [σ5]) (by simp [σ5, σ4, show mOut ≠ mCnt by decide])
    (by rw [hexp5]; exact hexp) (by omega) (by omega)
    (fun i hi => by have := hAi i hi; simp only [A]; omega)
    (fun i hi => by have := hbsi' i hi; simp only [Bf]; omega)
    (fun i hi => by have := hAi i hi; simp only [A]; omega)
    (fun i hi => by have := hbsi' i hi; simp only [Bf]; omega)
    (by
      intro ρ hρ hi
      obtain ⟨hre, -, -⟩ := hagree ρ hρ
      have hAi' := hAi _ hi
      have := evalB_fine (B := W) (σ := ρ) faOp
        (by simp only [Fine, faOp, ph, evalN, Bop.apply, hre]; omega)
      simpa [faOp, ph, evalN, hre, A] using this)
    (by
      intro ρ hρ hi
      obtain ⟨hre, hrn, hrb⟩ := hagree ρ hρ
      have hB' := hbsi' _ hi
      have hbm : bs * ρ.vars mIdx ≤ n := by have := hbsi _ hi; omega
      have hbm' : bs * ρ.vars mIdx ≤ F.e * (bs * ρ.vars mIdx) := Nat.le_mul_of_pos_left _ he
      have := evalB_fine (B := W) (σ := ρ) fbOp
        (by simp only [Fine, fbOp, ph, evalN, Bop.apply, hre, hrn, hrb]
            repeat' apply And.intro
            all_goals omega)
      simpa [fbOp, ph, evalN, hre, hrn, hrb, Bf] using this)
  have hw6 : σ6.arrs work = σ.arrs work := (ha6 _ work_ne_mem work_ne_scratch).trans hw3
  have k6 : ∀ x ∈ [oA, oB, oO, oN, oBc, oBs, canonical.exp, memTail], σ6.vars x = σ.vars x :=
    fun x hx => (hv6 x (by revert hx x; decide) (by revert hx x; decide)).trans (h5 x hx)
  have he6 : σ6.vars canonical.e = F.e := hG6.e_reg
  -- output values
  have hOut : MemVals F σ6 (F.e + 1 + F.e * (n + n)) n
      (fun i => op.value (σ.vars canonical.exp) (va i) (vb (bs * i))) := by
    intro i hi
    rw [hval6 i hi, hexp5]
    congr 1
    · show decode F (slice F σ3 canonical (F.e + 1 + F.e * i)) = va i
      have h1 := hM2' i hi
      rwa [Nat.mul_zero, Nat.add_zero] at h1
    · show decode F (slice F σ3 canonical (F.e + 1 + F.e * (n + bs * i))) = vb (bs * i)
      have h1 := hM3 (bs * i) (hbsi i hi)
      rw [Nat.mul_add, ← Nat.add_assoc]; exact h1
  -- store
  have eS6 : outOp.evalB W σ6 = some (F.e + 1 + F.e * (n + n)) := by
    have := evalB_fine (B := W) (σ := σ6) outOp
      (by simp only [Fine, outOp, ph, evalN, Bop.apply, he6, k6 oN (by simp), hn]
          repeat' apply And.intro
          all_goals omega)
    simpa [outOp, ph, evalN, he6, k6 oN (by simp), hn] using this
  have eO6 : (Expr.var oO).evalB W σ6 = some o := by
    rw [← ho, ← k6 oO (by simp)]; exact evalB_var (by rw [k6 oO (by simp), ho]; omega)
  have eN6 : (wo (.var oN)).evalB W σ6 = some (F.e * n) := by
    have := evalB_fine (B := W) (σ := σ6) (wo (.var oN))
      (by simp only [Fine, wo, evalN, Bop.apply, he6, k6 oN (by simp), hn]; omega)
    simpa [wo, evalN, he6, k6 oN (by simp), hn] using this
  obtain ⟨σ7, hr7, hG7, hW7, hf7, hl7, hv7, ha7, hi7, ho7⟩ := storeA_run F work work_ne_mem
    work_ne_bank hG6 (clean_of _ (by decide)) (clean_of _ (by decide)) (clean_of _ (by decide))
    eS6 eO6 eN6 hOut (fun j _ => hV6.coefficients _ (by rw [hG6.mem_len]; omega))
    (by omega) (by rw [hw6]; exact hS.wlen) hwW hofit
  have k7 : σ7.vars memTail = σ.vars memTail :=
    (hv7 _ (by decide)).trans (k6 _ (by simp))
  refine ⟨σ7, ?_, FState.transfer F hS hG7 k7 (by rw [hl7, hS.wlen]), hW7, ?_, ?_,
    hi7.trans (hi6.trans (by simp [σ5, σ4, hi3, hi2, hi1])),
    ho7.trans (ho6.trans (by simp [σ5, σ4, ho3, ho2, ho1]))⟩
  · have hall := hr1.seq (hr2.seq (hr3.seq (r4.seq (r5.seq (hr6.seq hr7)))))
    apply hall.mono
    rw [hexp5]
    simp only [opCost, outOp, ph, wo, Expr.size]
    omega
  · intro j hj
    rw [hf7 j hj, hw6]
  · intro arr h1 h2 h3
    rw [ha7 arr h3, ha6 arr h1 h2]
    show σ3.arrs arr = σ.arrs arr
    rw [ha3 arr h1, ha2 arr h1, ha1 arr h1]

end Run

end Mathproof.Problem18PairLargeFinalOp20261004
end

-- Module 1563/1686: Mathproof.Meta.Problem18PairLargeFinalScalar20261004
section
/-!
# PAIR-LARGE-FINAL: work-array helpers and the scalar stage

* `setOp_run`: install the six operand registers of `opStage`.
* `vals_keep`, `vals_one`, `vals_of_ones`: frames and single-value views of `Vals`.
* `bankCopy_run`: bank words into the work array.
* `cmpW_run`: compare two stored field values word by word.
* `scalStage`: `work[0..8) = dx, dy, d⁻¹, d, dx^(q/2), dy^(q/2), (d⁻¹)^(q/2), 1` with
  `d = dy*dx`, and the normaliser flag.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Mathproof.Problem18PairLargeFinalScalar20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Problem18IMPFieldCircuit20261001
open Mathproof.Problem18PairLargeWords20261004 Mathproof.Problem18PairLargeBank20261004
open Mathproof.Problem18PairLargeStage20261004 Mathproof.Problem18PairLargeExpr20261004
open Mathproof.Problem18PairLargeFieldMap20261004
open Mathproof.Problem18PairLargeFinalLoop20261004 Mathproof.Problem18PairLargeFinalEval20261004
open Mathproof.Problem18PairLargeFinalOp20261004
open Problem18ClaudeIMPSlots20261001

/-! ## Operand registers -/

def opRegs : List String := [oA, oB, oO, oN, oBc, oBs]

def setOp (a b o n bc bs : Expr) : Com :=
  .seq (.assign oA a) <| .seq (.assign oB b) <| .seq (.assign oO o) <|
  .seq (.assign oN n) <| .seq (.assign oBc bc) <| .assign oBs bs

def setOpCost (a b o n bc bs : Expr) : Nat :=
  6 + a.size + b.size + o.size + n.size + bc.size + bs.size

def opState (σ : Env) (a b o n bc bs : Nat) : Env :=
  (((((σ.setVar oA a).setVar oB b).setVar oO o).setVar oN n).setVar oBc bc).setVar oBs bs

theorem setOp_run {W : Nat} {σ : Env} (a b o n bc bs : Expr)
    (hr : ∀ e ∈ [a, b, o, n, bc, bs], ∀ x ∈ reads e, x ∉ opRegs)
    (ha : Fine W σ a) (hb : Fine W σ b) (ho : Fine W σ o) (hn : Fine W σ n)
    (hbc : Fine W σ bc) (hbs : Fine W σ bs) :
    Run W (setOp a b o n bc bs) σ
      (opState σ (evalN σ a) (evalN σ b) (evalN σ o) (evalN σ n) (evalN σ bc) (evalN σ bs))
      (setOpCost a b o n bc bs) := by
  have keep : ∀ (e : Expr), e ∈ [a, b, o, n, bc, bs] → ∀ (ρ : Env),
      (∀ x, x ∉ opRegs → ρ.vars x = σ.vars x) → Fine W σ e → e.evalB W ρ = some (evalN σ e) := by
    intro e he ρ hρ hf
    exact evalB_transport e (fun x hx => hρ x (hr e he x hx)) hf
  have s : ∀ (ρ : Env) (y : String) (v : Nat), y ∈ opRegs →
      (∀ x, x ∉ opRegs → ρ.vars x = σ.vars x) →
      (∀ x, x ∉ opRegs → (ρ.setVar y v).vars x = σ.vars x) := by
    intro ρ y v hy hρ x hx
    have : x ≠ y := fun h => hx (h ▸ hy)
    simp [this, hρ x hx]
  have h0 : ∀ x, x ∉ opRegs → σ.vars x = σ.vars x := fun _ _ => rfl
  have h1 := s σ oA (evalN σ a) (by simp [opRegs]) h0
  have h2 := s _ oB (evalN σ b) (by simp [opRegs]) h1
  have h3 := s _ oO (evalN σ o) (by simp [opRegs]) h2
  have h4 := s _ oN (evalN σ n) (by simp [opRegs]) h3
  have h5 := s _ oBc (evalN σ bc) (by simp [opRegs]) h4
  have r := (Run.assign (x := oA) (keep a (by simp) σ h0 ha)).seq
    ((Run.assign (x := oB) (keep b (by simp) _ h1 hb)).seq
    ((Run.assign (x := oO) (keep o (by simp) _ h2 ho)).seq
    ((Run.assign (x := oN) (keep n (by simp) _ h3 hn)).seq
    ((Run.assign (x := oBc) (keep bc (by simp) _ h4 hbc)).seq
    (Run.assign (x := oBs) (keep bs (by simp) _ h5 hbs))))))
  exact r.mono (by simp only [setOpCost]; omega)

@[simp] theorem opState_arrs (σ : Env) (a b o n bc bs : Nat) :
    (opState σ a b o n bc bs).arrs = σ.arrs := rfl
@[simp] theorem opState_inp (σ : Env) (a b o n bc bs : Nat) :
    (opState σ a b o n bc bs).inp = σ.inp := rfl
@[simp] theorem opState_out (σ : Env) (a b o n bc bs : Nat) :
    (opState σ a b o n bc bs).out = σ.out := rfl

section
variable {K : Type} [Field K] (F : FieldPresentation K)

theorem FState.op_state {W Sn bankLen workLen : Nat} {σ : Env}
    (h : FState F W Sn bankLen workLen σ) (a b o n bc bs : Nat) :
    FState F W Sn bankLen workLen (opState σ a b o n bc bs) := by
  unfold opState
  repeat (apply FState.setVar F <;> try decide)
  exact h

/-! ## Values -/

theorem vals_keep {arr : String} {σ τ : Env} {off n o m : Nat} {v : Nat → K}
    (hv : Vals F arr σ off n v)
    (hf : ∀ j, (j < o ∨ o + m ≤ j) → (τ.arrs arr).getD j 0 = (σ.arrs arr).getD j 0)
    (hd : off + F.e * n ≤ o ∨ o + m ≤ off) : Vals F arr τ off n v := by
  intro i hi t
  have := index_split (e := F.e) t.isLt hi
  rw [hf _ (by omega)]
  exact hv i hi t

theorem vals_eq {arr : String} {σ τ : Env} {off n : Nat} {v : Nat → K}
    (hv : Vals F arr σ off n v) (h : τ.arrs arr = σ.arrs arr) : Vals F arr τ off n v :=
  vals_frame F hv h

theorem vals_one {arr : String} {σ : Env} {off n : Nat} {v : Nat → K}
    (hv : Vals F arr σ off n v) (i : Nat) (hi : i < n) :
    Vals F arr σ (off + F.e * i) 1 (fun _ => v i) := by
  intro j hj t
  have hj0 : j = 0 := by omega
  subst hj0
  have := hv i hi t
  simpa using this

theorem vals_of_ones {arr : String} {σ : Env} {off n : Nat} {v : Nat → K}
    (h : ∀ i < n, Vals F arr σ (off + F.e * i) 1 (fun _ => v i)) :
    Vals F arr σ off n v := by
  intro i hi t
  have := h i hi 0 (by omega) t
  simpa using this

theorem vals_congr_fun {arr : String} {σ : Env} {off n : Nat} {v w : Nat → K}
    (hv : Vals F arr σ off n v) (h : ∀ i < n, v i = w i) : Vals F arr σ off n w := by
  intro i hi t; rw [← h i hi]; exact hv i hi t

/-- Words of two stored values agree iff the values do. -/
theorem words_eq_iff {arr : String} {σ : Env} {s d : Nat} {x y : K}
    (hx : Vals F arr σ s 1 (fun _ => x)) (hy : Vals F arr σ d 1 (fun _ => y)) :
    (∀ j < F.e, (σ.arrs arr).getD (s + j) 0 = (σ.arrs arr).getD (d + j) 0) ↔ x = y := by
  constructor
  · intro h
    apply F.coordinate.injective
    funext t
    apply Fin.ext
    have h1 := hx 0 (by omega) t
    have h2 := hy 0 (by omega) t
    simp only [Nat.mul_zero, Nat.add_zero] at h1 h2
    rw [← h1, ← h2]
    exact h t.val t.isLt
  · rintro rfl j hj
    have h1 := hx 0 (by omega) ⟨j, hj⟩
    have h2 := hy 0 (by omega) ⟨j, hj⟩
    simp only [Nat.mul_zero, Nat.add_zero] at h1 h2
    rw [h1, h2]

/-! ## Bank to work copy -/

theorem vals_of_data {src dst : String} {σ τ : Env} {s d n : Nat} {v : Nat → K}
    (hv : Vals F src σ s n v)
    (hdata : ∀ j, (τ.arrs dst).getD j 0 =
        if d ≤ j ∧ j < d + F.e * n then (σ.arrs src).getD (s + (j - d)) 0
        else (σ.arrs dst).getD j 0) : Vals F dst τ d n v := by
  intro i hi t
  have := index_split (e := F.e) t.isLt hi
  rw [hdata, if_pos (by omega), show s + (d + F.e * i + t.val - d) = s + F.e * i + t.val by omega]
  exact hv i hi t

theorem bankCopy_run {W Sn bankLen workLen : Nat} {σ : Env}
    (hS : FState F W Sn bankLen workLen σ) {s d n : Expr} {sv dv nv : Nat} {v : Nat → K}
    (hcs : Clean s) (hcd : Clean d) (hcn : Clean n)
    (hs : s.evalB W σ = some sv) (hd : d.evalB W σ = some dv)
    (hn : n.evalB W σ = some (F.e * nv))
    (hv : Vals F bank σ sv nv v) (hsl : sv + F.e * nv ≤ bankLen)
    (hdl : dv + F.e * nv ≤ workLen) :
    ∃ τ, Run W (copyBlock bank work s d n) σ τ
        (20 * (F.e * nv) + 13 + s.size + d.size + n.size) ∧
      FState F W Sn bankLen workLen τ ∧ Vals F work τ dv nv v ∧
      (∀ j, (j < dv ∨ dv + F.e * nv ≤ j) → (τ.arrs work).getD j 0 = (σ.arrs work).getD j 0) ∧
      (∀ x, x ∉ wcRegs → τ.vars x = σ.vars x) ∧
      (∀ a, a ≠ work → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hG := hS.glob
  have hB2 : 1 < W := by have := hS.mem_lt; have := F.degree_pos; omega
  have hlt := vals_lt F hv
  have hpW := hS.p_lt
  obtain ⟨τ, hr, hvv, ha, hl, hdata, hi, ho⟩ := copyBlock_run (B := W) bank work
    (Ne.symm work_ne_bank) σ hcs hcd hcn hs hd hn (by rw [hG.bank_len]; exact hsl)
    (by rw [hS.wlen]; exact hdl) (by rw [hG.bank_len]; exact hG.bank_word)
    (by rw [hS.wlen]; exact hS.wword) (by intro j hj; have := hlt j hj; omega) hB2
  have hregs : ∀ x ∈ [canonical.e, canonical.p, canonical.modBase, memTail], x ∉ wcRegs := by
    decide
  have hG' : Glob F W Sn bankLen τ := Glob.transfer F hG
    (hvv _ (hregs _ (by simp))) (hvv _ (hregs _ (by simp))) (hvv _ (hregs _ (by simp)))
    (by intro i; rw [ha _ (Ne.symm work_ne_mem)])
    (by intro a; by_cases ha' : a = work
        · subst ha'; exact hl
        · rw [ha a ha'])
  refine ⟨τ, hr, FState.transfer F hS hG' (hvv _ (hregs _ (by simp))) hl,
    vals_of_data F hv hdata, ?_, hvv, ha, hi, ho⟩
  intro j hj; rw [hdata, if_neg (by omega)]

/-! ## Word comparison of two stored values -/

def cmpW (flag : String) (s d : Expr) : Com :=
  .seq (.assign cS s) <| .seq (.assign cD d) <| .seq (.assign cCnt (.var canonical.e)) <|
    cmpLoop work flag (rhsPair work) 0

def cmpWCost (s d : Expr) (e : Nat) : Nat := s.size + d.size + 4 + ((5 + 16) * e + 6)

theorem cmpW_run [DecidableEq K] {W Sn bankLen workLen : Nat} (flag : String) {σ : Env}
    (hS : FState F W Sn bankLen workLen σ) (s d : Expr) {sv dv : Nat} {x y : K}
    (hf : flag ∉ [cIdx, cS, cD, cCnt]) (hrs : ∀ z ∈ reads s ++ reads d, z ∉ [cS, cD, cCnt])
    (hs : Fine W σ s) (hd : Fine W σ d) (hsv : evalN σ s = sv) (hdv : evalN σ d = dv)
    (hx : Vals F work σ sv 1 (fun _ => x)) (hy : Vals F work σ dv 1 (fun _ => y))
    (hsfit : sv + F.e ≤ workLen) (hdfit : dv + F.e ≤ workLen) :
    ∃ τ, Run W (cmpW flag s d) σ τ (cmpWCost s d F.e) ∧
      τ.vars flag = (if x = y then σ.vars flag else 0) ∧
      (∀ z, z ∉ [cIdx, cS, cD, cCnt, flag] → τ.vars z = σ.vars z) ∧ τ.arrs = σ.arrs ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hf' : flag ≠ cIdx ∧ flag ≠ cS ∧ flag ≠ cD ∧ flag ≠ cCnt := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hf; exact hf
  have hG := hS.glob
  have hWw := hS.wword
  have he := F.degree_pos
  have hpW := hS.p_lt
  have n1 : cS ≠ cCnt := by decide
  have n2 : cS ≠ cD := by decide
  have n3 : cD ≠ cCnt := by decide
  have hlen' : (σ.arrs work).length = workLen := hS.wlen
  let σ1 := σ.setVar cS sv
  have e1 : s.evalB W σ = some sv := hsv ▸ evalB_fine s hs
  have e2 : d.evalB W σ1 = some dv := by
    rw [← hdv]; apply evalB_transport d _ hd
    intro z hz; have := hrs z (by simp [hz]); simp [σ1, show z ≠ cS by intro h; simp_all]
  let σ2 := σ1.setVar cD dv
  have e3 : (Expr.var canonical.e).evalB W σ2 = some F.e := by
    have h : σ2.vars canonical.e = F.e := by simp [σ2, σ1]; exact hG.e_reg
    rw [← h]; exact evalB_var (by rw [h]; have := hS.mem_lt; omega)
  let σ3 := σ2.setVar cCnt F.e
  have hw3 : σ3.arrs = σ.arrs := rfl
  have hlen : (σ3.arrs work).length = workLen := hS.wlen
  obtain ⟨τ, hr, hfl, hvars, harr, hi, ho⟩ := cmpLoop_run (B := W) (n := F.e) (s := sv) work flag
    (rhsPair work) 0 (σ := σ3) hf'.1 hf'.2.2.2 hf'.2.1 (by simp [σ3, σ2, σ1, n1, n2])
    (by simp [σ3]) (by rw [hlen]; exact hsfit) (by rw [hlen]; exact hWw)
    (by intro j hj; have := vals_lt F hx j (by omega); show (σ.arrs work).getD (sv+j) 0 < W; omega) (by omega)
    (fun j => (σ.arrs work).getD (dv + j) 0) (by
      intro ρ hρa hρv hρi
      have hd' : ρ.vars cD = dv := by
        rw [hρv cD (by decide) (Ne.symm hf'.2.2.1)]; simp [σ3, σ2, n3]
      have eI : (Expr.add (.var cD) (.var cIdx)).evalB W ρ = some (dv + ρ.vars cIdx) := by
        have := evalB_bin (op := Bop.add) (evalB_var (σ := ρ) (x := cD) (B := W)
          (by rw [hd']; omega)) (evalB_var (σ := ρ) (x := cIdx) (B := W) (by omega))
          (by show ρ.vars cD + ρ.vars cIdx < W; rw [hd']; omega)
        simpa [hd'] using this
      apply evalB_get eI
      · rw [hρa, hw3, List.getElem?_eq_getElem (by rw [hlen']; omega)]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
          (show dv + ρ.vars cIdx < (σ.arrs work).length by rw [hlen']; omega)]
      · have := vals_lt F hy (ρ.vars cIdx) (by omega); omega)
  refine ⟨τ, ?_, ?_, ?_, harr.trans hw3, hi, ho⟩
  · have hall := (Run.assign (x := cS) e1).seq ((Run.assign (x := cD) e2).seq
      ((Run.assign (x := cCnt) e3).seq hr))
    apply hall.mono
    simp only [cmpWCost, rhsPair, Expr.size]; omega
  · rw [hfl]
    have hflag : σ3.vars flag = σ.vars flag := by
      simp [σ3, σ2, σ1, hf'.2.1, hf'.2.2.1, hf'.2.2.2]
    rw [hflag]
    congr 1
    exact propext (words_eq_iff F (σ := σ3) hx hy)
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
    rw [hvars z hz.1 hz.2.2.2.2]
    simp [σ3, σ2, σ1, hz.2.1, hz.2.2.1, hz.2.2.2.1]

end

end Mathproof.Problem18PairLargeFinalScalar20261004
end

-- Module 1564/1686: Mathproof.Meta.Problem18PairLargeFinalNorm20261004
section
/-!
# PAIR-LARGE-FINAL: one operand setup plus one op stage, and the scalar stage

`scalStage` leaves `work[0..8) = dx, dy, d⁻¹, d, dx^(q/2), dy^(q/2), (d⁻¹)^(q/2), 1`
(`d = dy*dx`) and the normaliser flag `rNf = [dx^(q/2)=1 ∧ dy^(q/2)=1 ∧ (d⁻¹)^(q/2)=1]`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

namespace Mathproof.Problem18PairLargeFinalNorm20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Problem18IMPFieldCircuit20261001
open Mathproof.Problem18PairLargeWords20261004 Mathproof.Problem18PairLargeBank20261004
open Mathproof.Problem18PairLargeStage20261004 Mathproof.Problem18PairLargeExpr20261004
open Mathproof.Problem18PairLargeFieldMap20261004
open Mathproof.Problem18PairLargeFinalLoop20261004 Mathproof.Problem18PairLargeFinalEval20261004
open Mathproof.Problem18PairLargeFinalOp20261004 Mathproof.Problem18PairLargeFinalScalar20261004
open Problem18ClaudeIMPSlots20261001

theorem opState_other (σ : Env) (a b o n bc bs : Nat) (x : String) (hx : x ∉ opRegs) :
    (opState σ a b o n bc bs).vars x = σ.vars x := by
  simp only [opRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
  simp [opState, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2]

theorem opState_regs (σ : Env) (a b o n bc bs : Nat) :
    (opState σ a b o n bc bs).vars oA = a ∧ (opState σ a b o n bc bs).vars oB = b ∧
    (opState σ a b o n bc bs).vars oO = o ∧ (opState σ a b o n bc bs).vars oN = n ∧
    (opState σ a b o n bc bs).vars oBc = bc ∧ (opState σ a b o n bc bs).vars oBs = bs := by
  simp only [opState, vars_setVar]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp (config := { decide := true })

def opCall (op : Primitive) (a b o n bc bs : Expr) : Com := .seq (setOp a b o n bc bs) (opStage op)

section
variable {K : Type} [Field K] (F : FieldPresentation K)

theorem opCall_run {W Sn bankLen workLen : Nat} (op : Primitive) (a b o n bc bs : Expr)
    {av bv ov nv bcv bsv : Nat} {va vb : Nat → K} {σ : Env}
    (hS : FState F W Sn bankLen workLen σ)
    (hr : ∀ e ∈ [a, b, o, n, bc, bs], ∀ x ∈ reads e, x ∉ opRegs)
    (ha : Fine W σ a) (hb : Fine W σ b) (ho : Fine W σ o) (hn : Fine W σ n)
    (hbc : Fine W σ bc) (hbs : Fine W σ bs)
    (hav : evalN σ a = av) (hbv : evalN σ b = bv) (hov : evalN σ o = ov) (hnv : evalN σ n = nv)
    (hbcv : evalN σ bc = bcv) (hbsv : evalN σ bs = bsv)
    (hmode : (bsv = 1 ∧ bcv = nv) ∨ (bsv = 0 ∧ bcv = 1)) (hn1 : 1 ≤ nv)
    (hva : Vals F work σ av nv va) (hvb : Vals F work σ bv bcv vb)
    (hafit : av + F.e * nv ≤ workLen) (hbfit : bv + F.e * bcv ≤ workLen)
    (hofit : ov + F.e * nv ≤ workLen) (hcap : 3 * nv ≤ Sn)
    (hexp : σ.vars canonical.exp < W) :
    ∃ τ, Run W (opCall op a b o n bc bs) σ τ
        (setOpCost a b o n bc bs + opCost F Sn op (σ.vars canonical.exp) nv bcv) ∧
      FState F W Sn bankLen workLen τ ∧
      Vals F work τ ov nv (fun i => op.value (σ.vars canonical.exp) (va i) (vb (bsv * i))) ∧
      (∀ j, (j < ov ∨ ov + F.e * nv ≤ j) → (τ.arrs work).getD j 0 = (σ.arrs work).getD j 0) ∧
      (∀ arr, arr ≠ canonical.mem → arr ≠ canonical.scratch → arr ≠ work →
        τ.arrs arr = σ.arrs arr) ∧
      (∀ x, x ∉ scalarWrites (opCall op a b o n bc bs) → τ.vars x = σ.vars x) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have r1 := setOp_run a b o n bc bs hr ha hb ho hn hbc hbs
  set σ1 := opState σ (evalN σ a) (evalN σ b) (evalN σ o) (evalN σ n) (evalN σ bc) (evalN σ bs)
  have hS1 : FState F W Sn bankLen workLen σ1 := FState.op_state F hS _ _ _ _ _ _
  have hex1 : σ1.vars canonical.exp = σ.vars canonical.exp := opState_other _ _ _ _ _ _ _ _ (by decide)
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := opState_regs σ (evalN σ a) (evalN σ b) (evalN σ o) (evalN σ n)
    (evalN σ bc) (evalN σ bs)
  obtain ⟨τ, r2, hS2, hv, hf, harr, hi, ho'⟩ := opStage_run F op (n := nv) (bc := bcv) (bs := bsv)
    (a := av) (b := bv) (o := ov) (va := va) (vb := vb) hS1
    (q1.trans hav) (q2.trans hbv) (q3.trans hov) (q4.trans hnv) (q5.trans hbcv) (q6.trans hbsv) hmode hn1 hva hvb hafit hbfit hofit hcap
    (by rw [hex1]; exact hexp)
  have hrun := r1.seq r2
  refine ⟨τ, by rw [hex1] at hrun; exact hrun, hS2, by rw [hex1] at hv; exact hv, hf, harr,
    (run_frame hrun).1, hi, ho'⟩

end

/-! ## The scalar stage -/

def scalStage : Com :=
  .seq (.assign canonical.exp (.lit 0)) <|
  .seq (copyBlock bank work (.var rDx) (.lit 0) (.var canonical.e)) <|
  .seq (copyBlock bank work (.var rDy) (wo (.lit 1)) (.var canonical.e)) <|
  .seq (opCall .multiply (wo (.lit 1)) (.lit 0) (wo (.lit 3)) (.lit 1) (.lit 1) (.lit 0)) <|
  .seq (.assign canonical.exp (.lit 0)) <|
  .seq (opCall .inverse (wo (.lit 3)) (wo (.lit 3)) (wo (.lit 2)) (.lit 1) (.lit 1) (.lit 0)) <|
  .seq (.assign canonical.exp (.div (.var rQ) (.lit 2))) <|
  .seq (opCall .power (.lit 0) (.lit 0) (wo (.lit 4)) (.lit 3) (.lit 1) (.lit 0)) <|
  .seq (.assign canonical.exp (.lit 0)) <|
  .seq (opCall .power (.lit 0) (.lit 0) (wo (.lit 7)) (.lit 1) (.lit 1) (.lit 0)) <|
  .seq (.assign rNf (.lit 1)) <|
  .seq (cmpW rNf (wo (.lit 4)) (wo (.lit 7))) <|
  .seq (cmpW rNf (wo (.lit 5)) (wo (.lit 7))) <|
    cmpW rNf (wo (.lit 6)) (wo (.lit 7))

section
variable {K : Type} [Field K] (F : FieldPresentation K)

def scalVals (dx dy : K) (q : Nat) : Nat → K
  | 0 => dx
  | 1 => dy
  | 2 => (dy*dx)⁻¹
  | 3 => dy*dx
  | 4 => dx^(q/2)
  | 5 => dy^(q/2)
  | 6 => (dy*dx)⁻¹^(q/2)
  | _ => 1

def scalCost (Sn q : Nat) : Nat :=
  2 + 2 * (20 * (F.e * 1) + 13 + 4) +
  (setOpCost (wo (.lit 1)) (.lit 0) (wo (.lit 3)) (.lit 1) (.lit 1) (.lit 0) +
    opCost F Sn .multiply 0 1 1) + 2 +
  (setOpCost (wo (.lit 3)) (wo (.lit 3)) (wo (.lit 2)) (.lit 1) (.lit 1) (.lit 0) +
    opCost F Sn .inverse 0 1 1) + 5 +
  (setOpCost (.lit 0) (.lit 0) (wo (.lit 4)) (.lit 3) (.lit 1) (.lit 0) +
    opCost F Sn .power (q/2) 3 1) + 2 +
  (setOpCost (.lit 0) (.lit 0) (wo (.lit 7)) (.lit 1) (.lit 1) (.lit 0) +
    opCost F Sn .power 0 1 1) + 2 +
  3 * cmpWCost (wo (.lit 4)) (wo (.lit 7)) F.e


-- `omega` on a pruned context: the long proof below accumulates ~160 hypotheses, and
-- `omega` over all of them is what made this module need 18 GB.
set_option hygiene false in
local macro "somega" xs:(ppSpace colGt ident)* : tactic =>
  `(tactic| (clear * - he hw hWw hbW hmW hcap hqW hxf hyf hW1 $xs*; omega))

theorem scal_run [DecidableEq K] {W Sn bankLen workLen xo yo q : Nat} {dx dy : K} {σ : Env}
    (hS : FState F W Sn bankLen workLen σ) (hxr : σ.vars rDx = xo) (hyr : σ.vars rDy = yo)
    (hqr : σ.vars rQ = q) (hqW : q < W)
    (hbx : Vals F bank σ xo 1 (fun _ => dx)) (hby : Vals F bank σ yo 1 (fun _ => dy))
    (hxf : xo + F.e ≤ bankLen) (hyf : yo + F.e ≤ bankLen)
    (hw : F.e * 8 ≤ workLen) (hcap : 9 ≤ Sn) :
    ∃ τ, Run W scalStage σ τ (scalCost F Sn q) ∧ FState F W Sn bankLen workLen τ ∧
      Vals F work τ 0 8 (scalVals dx dy q) ∧
      τ.vars rNf = (if dx^(q/2) = 1 ∧ dy^(q/2) = 1 ∧ (dy*dx)⁻¹^(q/2) = 1 then 1 else 0) ∧
      (∀ j, F.e * 8 ≤ j → (τ.arrs work).getD j 0 = (σ.arrs work).getD j 0) ∧
      (∀ arr, arr ≠ canonical.mem → arr ≠ canonical.scratch → arr ≠ work →
        τ.arrs arr = σ.arrs arr) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have he := F.degree_pos
  have hWw := hS.wword
  have hbW := hS.glob.bank_word
  have hmW := hS.mem_lt
  have hW1 : 1 < W := by omega
  -- Every intermediate state is an opaque variable with the equations it needs
  -- (no `let`), so no tactic below unfolds an update chain.
  -- step 0
  obtain ⟨σ0, hσ0⟩ : ∃ s : Env, s = σ.setVar canonical.exp 0 := ⟨_, rfl⟩
  have r0 : Run W (.assign canonical.exp (.lit 0)) σ σ0 2 := by
    subst hσ0; exact Run.assign (evalB_lit (by somega))
  have hS0 : FState F W Sn bankLen workLen σ0 := by
    subst hσ0; exact FState.setVar F hS _ _ (by decide) (by decide) (by decide) (by decide)
  have hσ0v : ∀ y, σ0.vars y = if y = canonical.exp then 0 else σ.vars y := by
    subst hσ0; intro y; rfl
  have hσ0a : σ0.arrs = σ.arrs := by subst hσ0; rfl
  have hσ0i : σ0.inp = σ.inp := by subst hσ0; rfl
  have hσ0o : σ0.out = σ.out := by subst hσ0; rfl
  clear hσ0
  have e0 : σ0.vars canonical.e = F.e := hS0.glob.e_reg
  -- step 1: dx
  have ex1 : (Expr.var rDx).evalB W σ0 = some xo := by
    have h : σ0.vars rDx = xo := by
      rw [hσ0v, if_neg (show rDx ≠ canonical.exp by decide), hxr]
    rw [← h]; exact evalB_var (by rw [h]; somega)
  have en1 : (Expr.var canonical.e).evalB W σ0 = some (F.e * 1) := by
    rw [Nat.mul_one, ← e0]; exact evalB_var (by rw [e0]; somega)
  obtain ⟨τ1, r1, hS1, hv1, hf1, hk1, ha1, hi1, ho1⟩ := bankCopy_run F hS0
    (clean_of _ (by decide)) (clean_of _ (by decide)) (clean_of _ (by decide))
    ex1 (evalB_lit (σ := σ0) (n := 0) (by somega)) en1 (vals_eq F hbx (by rw [hσ0a]))
    (by somega) (by somega)
  have e1 : τ1.vars canonical.e = F.e := hS1.glob.e_reg
  -- step 2: dy
  have ey2 : (Expr.var rDy).evalB W τ1 = some yo := by
    have h : τ1.vars rDy = yo := by
      rw [hk1 _ (by decide), hσ0v, if_neg (show rDy ≠ canonical.exp by decide), hyr]
    rw [← h]; exact evalB_var (by rw [h]; somega)
  have ed2 : (wo (.lit 1)).evalB W τ1 = some (F.e * 1) := by
    have := evalB_fine (B := W) (σ := τ1) (wo (.lit 1))
      (by simp only [Fine, wo, evalN, Bop.apply, e1]; somega)
    simpa [wo, evalN, e1] using this
  have en2 : (Expr.var canonical.e).evalB W τ1 = some (F.e * 1) := by
    rw [Nat.mul_one, ← e1]; exact evalB_var (by rw [e1]; somega)
  obtain ⟨τ2, r2, hS2, hv2, hf2, hk2, ha2, hi2, ho2⟩ := bankCopy_run F hS1
    (clean_of _ (by decide)) (clean_of _ (by decide)) (clean_of _ (by decide))
    ey2 ed2 en2 (vals_eq F hby (by rw [ha1 _ (Ne.symm work_ne_bank), hσ0a])) (by somega) (by somega)
  have e2 : τ2.vars canonical.e = F.e := hS2.glob.e_reg
  have x2 : τ2.vars canonical.exp = 0 := by
    rw [hk2 _ (by decide), hk1 _ (by decide), hσ0v, if_pos rfl]
  have vdx2 : Vals F work τ2 0 1 (fun _ => dx) := vals_keep F hv1 hf2 (by somega)
  -- step 3: d = dy*dx
  obtain ⟨τ3, r3, hS3, hv3, hf3, ha3, hk3, hi3, ho3⟩ := opCall_run F .multiply
    (wo (.lit 1)) (.lit 0) (wo (.lit 3)) (.lit 1) (.lit 1) (.lit 0)
    (av := F.e * 1) (bv := 0) (ov := F.e * 3) (nv := 1) (bcv := 1) (bsv := 0)
    (va := fun _ => dy) (vb := fun _ => dx) hS2 (by decide)
    (by simp only [Fine, wo, evalN, Bop.apply, e2]; somega) (by simp only [Fine]; somega)
    (by simp only [Fine, wo, evalN, Bop.apply, e2]; somega) (by simp only [Fine]; somega)
    (by simp only [Fine]; somega) (by simp only [Fine]; somega)
    (by simp [wo, evalN, e2]) rfl (by simp [wo, evalN, e2]) rfl rfl rfl (Or.inr ⟨rfl, rfl⟩) le_rfl
    hv2 vdx2 (by somega) (by somega) (by somega) (by somega) (by rw [x2]; somega)
  have e3 : τ3.vars canonical.e = F.e := hS3.glob.e_reg
  -- step 4: exp := 0, d⁻¹
  obtain ⟨τ3', hτ3'⟩ : ∃ s : Env, s = τ3.setVar canonical.exp 0 := ⟨_, rfl⟩
  have r3' : Run W (.assign canonical.exp (.lit 0)) τ3 τ3' 2 := by
    subst hτ3'; exact Run.assign (evalB_lit (by somega))
  have hS3' : FState F W Sn bankLen workLen τ3' := by
    subst hτ3'; exact FState.setVar F hS3 _ _ (by decide) (by decide) (by decide) (by decide)
  have hτ3'v : ∀ y, τ3'.vars y = if y = canonical.exp then 0 else τ3.vars y := by
    subst hτ3'; intro y; rfl
  have hτ3'a : τ3'.arrs = τ3.arrs := by subst hτ3'; rfl
  have hτ3'i : τ3'.inp = τ3.inp := by subst hτ3'; rfl
  have hτ3'o : τ3'.out = τ3.out := by subst hτ3'; rfl
  clear hτ3'
  have x3' : τ3'.vars canonical.exp = 0 := by rw [hτ3'v, if_pos rfl]
  have e3' : τ3'.vars canonical.e = F.e := hS3'.glob.e_reg
  have vd3 : Vals F work τ3' (F.e * 3) 1 (fun _ => dy * dx) := vals_eq F hv3 (by rw [hτ3'a])
  obtain ⟨τ4, r4, hS4, hv4, hf4, ha4, hk4, hi4, ho4⟩ := opCall_run F .inverse
    (wo (.lit 3)) (wo (.lit 3)) (wo (.lit 2)) (.lit 1) (.lit 1) (.lit 0)
    (av := F.e * 3) (bv := F.e * 3) (ov := F.e * 2) (nv := 1) (bcv := 1) (bsv := 0)
    (va := fun _ => dy * dx) (vb := fun _ => dy * dx) hS3' (by decide)
    (by simp only [Fine, wo, evalN, Bop.apply, e3']; somega)
    (by simp only [Fine, wo, evalN, Bop.apply, e3']; somega)
    (by simp only [Fine, wo, evalN, Bop.apply, e3']; somega) (by simp only [Fine]; somega)
    (by simp only [Fine]; somega) (by simp only [Fine]; somega)
    (by simp [wo, evalN, e3']) (by simp [wo, evalN, e3']) (by simp [wo, evalN, e3'])
    rfl rfl rfl (Or.inr ⟨rfl, rfl⟩) le_rfl
    vd3 vd3 (by somega) (by somega) (by somega) (by somega) (by rw [x3']; somega)
  have e4 : τ4.vars canonical.e = F.e := hS4.glob.e_reg
  -- step 5: exp := q/2
  have hq4 : τ4.vars rQ = q := by
    rw [hk4 _ (by decide), hτ3'v, if_neg (show rQ ≠ canonical.exp by decide),
      hk3 _ (by decide), hk2 _ (by decide), hk1 _ (by decide), hσ0v,
      if_neg (show rQ ≠ canonical.exp by decide), hqr]
  have hq2 : q / 2 < W := by have := Nat.div_le_self q 2; somega
  have eq5 : (Expr.div (.var rQ) (.lit 2)).evalB W τ4 = some (q / 2) := by
    have := evalB_bin (op := Bop.div) (evalB_var (σ := τ4) (x := rQ) (B := W) (by rw [hq4]; somega))
      (evalB_lit (σ := τ4) (B := W) (n := 2) (by somega))
      (by show τ4.vars rQ / 2 < W; rw [hq4]; exact hq2)
    simpa [hq4] using this
  obtain ⟨τ5, hτ5⟩ : ∃ s : Env, s = τ4.setVar canonical.exp (q / 2) := ⟨_, rfl⟩
  have r5 : Run W (.assign canonical.exp (.div (.var rQ) (.lit 2))) τ4 τ5 (1 + 3) := by
    subst hτ5; have := Run.assign (x := canonical.exp) eq5; simpa [Expr.size] using this
  have hS5 : FState F W Sn bankLen workLen τ5 := by
    subst hτ5; exact FState.setVar F hS4 _ _ (by decide) (by decide) (by decide) (by decide)
  have hτ5v : ∀ y, τ5.vars y = if y = canonical.exp then q / 2 else τ4.vars y := by
    subst hτ5; intro y; rfl
  have hτ5a : τ5.arrs = τ4.arrs := by subst hτ5; rfl
  have hτ5i : τ5.inp = τ4.inp := by subst hτ5; rfl
  have hτ5o : τ5.out = τ4.out := by subst hτ5; rfl
  clear hτ5
  have e5 : τ5.vars canonical.e = F.e := hS5.glob.e_reg
  have x6 : τ5.vars canonical.exp = q / 2 := by rw [hτ5v, if_pos rfl]
  -- values at τ5
  have vx3 : Vals F work τ3 0 1 (fun _ => dx) := vals_keep F vdx2 hf3 (by somega)
  have vx3' : Vals F work τ3' 0 1 (fun _ => dx) := vals_eq F vx3 (by rw [hτ3'a])
  have vx4 : Vals F work τ4 0 1 (fun _ => dx) := vals_keep F vx3' hf4 (by somega)
  have vx5 : Vals F work τ5 0 1 (fun _ => dx) := vals_eq F vx4 (by rw [hτ5a])
  have vy3 : Vals F work τ3 (F.e * 1) 1 (fun _ => dy) := vals_keep F hv2 hf3 (by somega)
  have vy3' : Vals F work τ3' (F.e * 1) 1 (fun _ => dy) := vals_eq F vy3 (by rw [hτ3'a])
  have vy4 : Vals F work τ4 (F.e * 1) 1 (fun _ => dy) := vals_keep F vy3' hf4 (by somega)
  have vy5 : Vals F work τ5 (F.e * 1) 1 (fun _ => dy) := vals_eq F vy4 (by rw [hτ5a])
  have vi5 : Vals F work τ5 (F.e * 2) 1 (fun _ => (dy * dx)⁻¹) := vals_eq F hv4 (by rw [hτ5a])
  have vd4 : Vals F work τ4 (F.e * 3) 1 (fun _ => dy * dx) := vals_keep F vd3 hf4 (by somega)
  have vd5 : Vals F work τ5 (F.e * 3) 1 (fun _ => dy * dx) := vals_eq F vd4 (by rw [hτ5a])
  have v3 : Vals F work τ5 0 3 (scalVals dx dy q) := by
    apply vals_of_ones F
    intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by somega hi) with rfl | rfl | rfl
    · simpa [scalVals] using vx5
    · simpa [scalVals] using vy5
    · simpa [scalVals] using vi5
  -- step 6: powers
  obtain ⟨τ6, r6, hS6, hv6, hf6, ha6, hk6, hi6, ho6⟩ := opCall_run F .power
    (.lit 0) (.lit 0) (wo (.lit 4)) (.lit 3) (.lit 1) (.lit 0)
    (av := 0) (bv := 0) (ov := F.e * 4) (nv := 3) (bcv := 1) (bsv := 0)
    (va := scalVals dx dy q) (vb := fun _ => dx) hS5 (by decide)
    (by simp only [Fine]; somega) (by simp only [Fine]; somega)
    (by simp only [Fine, wo, evalN, Bop.apply, e5]; somega) (by simp only [Fine]; somega)
    (by simp only [Fine]; somega) (by simp only [Fine]; somega)
    rfl rfl (by simp [wo, evalN, e5]) rfl rfl rfl (Or.inr ⟨rfl, rfl⟩) (by somega)
    v3 vx5 (by somega) (by somega) (by somega) (by somega) (by rw [x6]; exact hq2)
  rw [x6] at hv6
  have e6 : τ6.vars canonical.e = F.e := hS6.glob.e_reg
  -- step 7: exp := 0, one
  obtain ⟨τ7, hτ7⟩ : ∃ s : Env, s = τ6.setVar canonical.exp 0 := ⟨_, rfl⟩
  have r7 : Run W (.assign canonical.exp (.lit 0)) τ6 τ7 2 := by
    subst hτ7; exact Run.assign (evalB_lit (by somega))
  have hS7 : FState F W Sn bankLen workLen τ7 := by
    subst hτ7; exact FState.setVar F hS6 _ _ (by decide) (by decide) (by decide) (by decide)
  have hτ7v : ∀ y, τ7.vars y = if y = canonical.exp then 0 else τ6.vars y := by
    subst hτ7; intro y; rfl
  have hτ7a : τ7.arrs = τ6.arrs := by subst hτ7; rfl
  have hτ7i : τ7.inp = τ6.inp := by subst hτ7; rfl
  have hτ7o : τ7.out = τ6.out := by subst hτ7; rfl
  clear hτ7
  have e7 : τ7.vars canonical.e = F.e := hS7.glob.e_reg
  have x8 : τ7.vars canonical.exp = 0 := by rw [hτ7v, if_pos rfl]
  have vx6 : Vals F work τ6 0 1 (fun _ => dx) := vals_keep F vx5 hf6 (by somega)
  have vx7 : Vals F work τ7 0 1 (fun _ => dx) := vals_eq F vx6 (by rw [hτ7a])
  obtain ⟨τ8, r8, hS8, hv8, hf8, ha8, hk8, hi8, ho8⟩ := opCall_run F .power
    (.lit 0) (.lit 0) (wo (.lit 7)) (.lit 1) (.lit 1) (.lit 0)
    (av := 0) (bv := 0) (ov := F.e * 7) (nv := 1) (bcv := 1) (bsv := 0)
    (va := fun _ => dx) (vb := fun _ => dx) hS7 (by decide)
    (by simp only [Fine]; somega) (by simp only [Fine]; somega)
    (by simp only [Fine, wo, evalN, Bop.apply, e7]; somega) (by simp only [Fine]; somega)
    (by simp only [Fine]; somega) (by simp only [Fine]; somega)
    rfl rfl (by simp [wo, evalN, e7]) rfl rfl rfl (Or.inr ⟨rfl, rfl⟩) le_rfl
    vx7 vx7 (by somega) (by somega) (by somega) (by somega) (by rw [x8]; somega)
  rw [x8] at hv8
  have e8 : τ8.vars canonical.e = F.e := hS8.glob.e_reg
  -- all eight values at τ8
  have k78 : ∀ {off n : Nat} {v : Nat → K}, Vals F work τ6 off n v →
      off + F.e * n ≤ F.e * 7 → Vals F work τ8 off n v := fun h hd =>
    vals_keep F (vals_eq F h (by rw [hτ7a])) hf8 (Or.inl hd)
  have v8 : Vals F work τ8 0 8 (scalVals dx dy q) := by
    apply vals_of_ones F
    intro i hi
    have hp : ∀ k < 3, Vals F work τ8 (0 + F.e * (4 + k)) 1
        (fun _ => scalVals dx dy q (4 + k)) := by
      intro k hk
      have h := vals_one F (k78 hv6 (by somega hk)) k hk
      have hk' : F.e * 4 + F.e * k = 0 + F.e * (4 + k) := by ring
      rw [hk'] at h
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by somega hk) with rfl | rfl | rfl <;>
        simpa [Primitive.value, scalVals] using h
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by somega hi) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [scalVals] using k78 (vals_keep F vx5 hf6 (by somega)) (by somega)
    · simpa [scalVals] using k78 (vals_keep F vy5 hf6 (by somega)) (by somega)
    · simpa [scalVals] using k78 (vals_keep F vi5 hf6 (by somega)) (by somega)
    · simpa [scalVals] using k78 (vals_keep F vd5 hf6 (by somega)) (by somega)
    · exact hp 0 (by somega)
    · exact hp 1 (by somega)
    · exact hp 2 (by somega)
    · simpa [scalVals, Primitive.value] using hv8
  -- step 9: flag := 1
  obtain ⟨τ9, hτ9⟩ : ∃ s : Env, s = τ8.setVar rNf 1 := ⟨_, rfl⟩
  have r9 : Run W (.assign rNf (.lit 1)) τ8 τ9 2 := by
    subst hτ9; exact Run.assign (evalB_lit (by somega))
  have hS9' : FState F W Sn bankLen workLen τ9 := by
    subst hτ9; exact FState.setVar F hS8 _ _ (by decide) (by decide) (by decide) (by decide)
  have h9 : τ9.vars rNf = 1 := by subst hτ9; simp
  have hτ9a : τ9.arrs = τ8.arrs := by subst hτ9; rfl
  have hτ9i : τ9.inp = τ8.inp := by subst hτ9; rfl
  have hτ9o : τ9.out = τ8.out := by subst hτ9; rfl
  clear hτ9
  have e9 : τ9.vars canonical.e = F.e := hS9'.glob.e_reg
  have v9 : Vals F work τ9 0 8 (scalVals dx dy q) := vals_eq F v8 (by rw [hτ9a])
  have one9 : Vals F work τ9 (F.e * 7) 1 (fun _ => (1 : K)) := by
    have := vals_one F v9 7 (by somega); simpa [scalVals] using this
  -- comparisons
  obtain ⟨τ10, r10, hfl10, hk10, ha10, hi10, ho10⟩ := cmpW_run F rNf hS9' (wo (.lit 4))
    (wo (.lit 7)) (sv := F.e * 4) (dv := F.e * 7) (x := dx^(q/2)) (y := 1) (by decide) (by decide)
    (by simp only [Fine, wo, evalN, Bop.apply, e9]; somega)
    (by simp only [Fine, wo, evalN, Bop.apply, e9]; somega)
    (by simp [wo, evalN, e9]) (by simp [wo, evalN, e9])
    (by have := vals_one F v9 4 (by somega); simpa [scalVals] using this) one9
    (by somega) (by somega)
  -- the flag equation has an `if` on a field equality: hide it from `somega`
  have F10 : Unit → τ10.vars rNf = (if dx^(q/2) = 1 then τ9.vars rNf else 0) :=
    fun _ => hfl10
  clear hfl10
  have hS10 : FState F W Sn bankLen workLen τ10 :=
    FState.transfer F hS9' (Glob.transfer F hS9'.glob (hk10 _ (by decide)) (hk10 _ (by decide))
      (hk10 _ (by decide)) (by intro i; rw [ha10]) (by intro a; rw [ha10]))
      (hk10 _ (by decide)) (by rw [ha10])
  have e10 : τ10.vars canonical.e = F.e := hS10.glob.e_reg
  have v10 : Vals F work τ10 0 8 (scalVals dx dy q) := vals_eq F v9 (by rw [ha10])
  have one10 : Vals F work τ10 (F.e * 7) 1 (fun _ => (1 : K)) := vals_eq F one9 (by rw [ha10])
  obtain ⟨τ11, r11, hfl11, hk11, ha11, hi11, ho11⟩ := cmpW_run F rNf hS10 (wo (.lit 5))
    (wo (.lit 7)) (sv := F.e * 5) (dv := F.e * 7) (x := dy^(q/2)) (y := 1) (by decide) (by decide)
    (by simp only [Fine, wo, evalN, Bop.apply, e10]; somega)
    (by simp only [Fine, wo, evalN, Bop.apply, e10]; somega)
    (by simp [wo, evalN, e10]) (by simp [wo, evalN, e10])
    (by have := vals_one F v10 5 (by somega); simpa [scalVals] using this) one10
    (by somega) (by somega)
  -- the flag equation has an `if` on a field equality: hide it from `somega`
  have F11 : Unit → τ11.vars rNf = (if dy^(q/2) = 1 then τ10.vars rNf else 0) :=
    fun _ => hfl11
  clear hfl11
  have hS11 : FState F W Sn bankLen workLen τ11 :=
    FState.transfer F hS10 (Glob.transfer F hS10.glob (hk11 _ (by decide)) (hk11 _ (by decide))
      (hk11 _ (by decide)) (by intro i; rw [ha11]) (by intro a; rw [ha11]))
      (hk11 _ (by decide)) (by rw [ha11])
  have e11 : τ11.vars canonical.e = F.e := hS11.glob.e_reg
  have v11 : Vals F work τ11 0 8 (scalVals dx dy q) := vals_eq F v10 (by rw [ha11])
  have one11 : Vals F work τ11 (F.e * 7) 1 (fun _ => (1 : K)) := vals_eq F one10 (by rw [ha11])
  obtain ⟨τ12, r12, hfl12, hk12, ha12, hi12, ho12⟩ := cmpW_run F rNf hS11 (wo (.lit 6))
    (wo (.lit 7)) (sv := F.e * 6) (dv := F.e * 7) (x := (dy*dx)⁻¹^(q/2)) (y := 1) (by decide) (by decide)
    (by simp only [Fine, wo, evalN, Bop.apply, e11]; somega)
    (by simp only [Fine, wo, evalN, Bop.apply, e11]; somega)
    (by simp [wo, evalN, e11]) (by simp [wo, evalN, e11])
    (by have := vals_one F v11 6 (by somega); simpa [scalVals] using this) one11
    (by somega) (by somega)
  -- the flag equation has an `if` on a field equality: hide it from `somega`
  have F12 : Unit → τ12.vars rNf = (if (dy*dx)⁻¹^(q/2) = 1 then τ11.vars rNf else 0) :=
    fun _ => hfl12
  clear hfl12
  have hS12 : FState F W Sn bankLen workLen τ12 :=
    FState.transfer F hS11 (Glob.transfer F hS11.glob (hk12 _ (by decide)) (hk12 _ (by decide))
      (hk12 _ (by decide)) (by intro i; rw [ha12]) (by intro a; rw [ha12]))
      (hk12 _ (by decide)) (by rw [ha12])
  refine ⟨τ12, ?_, hS12, vals_eq F v11 (by rw [ha12]), ?_, ?_, ?_, ?_, ?_⟩
  · have hall := r0.seq (r1.seq (r2.seq (r3.seq (r3'.seq (r4.seq (r5.seq (r6.seq (r7.seq
      (r8.seq (r9.seq (r10.seq (r11.seq r12))))))))))))
    apply hall.mono
    rw [x2, x3', x6, x8]
    simp only [scalCost, cmpWCost, wo, Expr.size]
    linarith
  · rw [F12 (), F11 (), F10 (), h9]
    by_cases h1 : dx^(q/2) = 1 <;> by_cases h2 : dy^(q/2) = 1 <;>
      by_cases h3 : (dy*dx)⁻¹^(q/2) = 1 <;> simp [h1, h2, h3]
  · intro j hj
    rw [ha12, ha11, ha10, hτ9a, hf8 j (by somega hj), hτ7a, hf6 j (by somega hj), hτ5a,
      hf4 j (by somega hj), hτ3'a, hf3 j (by somega hj), hf2 j (by somega hj), hf1 j (by somega hj), hσ0a]
  · intro arr h1 h2 h3
    rw [ha12, ha11, ha10, hτ9a, ha8 arr h1 h2 h3, hτ7a, ha6 arr h1 h2 h3, hτ5a,
      ha4 arr h1 h2 h3, hτ3'a, ha3 arr h1 h2 h3, ha2 arr h3, ha1 arr h3, hσ0a]
  · rw [hi12, hi11, hi10, hτ9i, hi8, hτ7i, hi6, hτ5i, hi4, hτ3'i, hi3, hi2, hi1, hσ0i]
  · rw [ho12, ho11, ho10, hτ9o, ho8, hτ7o, ho6, hτ5o, ho4, hτ3'o, ho3, ho2, ho1, hσ0o]

end

end Mathproof.Problem18PairLargeFinalNorm20261004
end

-- Module 1571/1686: Mathproof.Meta.Problem18PairLargeFinalGram20261004
section
/-!
# PAIR-LARGE-FINAL: the Gram stage

`gramCore`: from `c×N` values `vX` (row-major) in the work array, compute
`G = (X^ex)ᵀ * X` (`N×N`, row-major) with the transposed power map and the certified
rectangular product, and store it back to the work array:
`G[t*N+t'] = Σ_{k<c} vX(k*N+t)^ex * vX(k*N+t')` (`gramF`).
Also: assignment lists and the multi-value word comparison.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

namespace Mathproof.Problem18PairLargeFinalGram20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldPresentation20261001
open Problem18IMPFieldCircuit20261001
open Mathproof.Problem18PairLargeWords20261004 Mathproof.Problem18PairLargeBank20261004
open Mathproof.Problem18PairLargeStage20261004 Mathproof.Problem18PairLargeExpr20261004
open Mathproof.Problem18PairLargeFieldMap20261004
open Mathproof.Problem18PairLargeFinalLoop20261004 Mathproof.Problem18PairLargeFinalEval20261004
open Mathproof.Problem18PairLargeFinalOp20261004 Mathproof.Problem18PairLargeFinalScalar20261004
open Mathproof.Problem18PairLargeFinalNorm20261004
open Problem18ClaudeIMPSlots20261001

/-! ## Assignment lists -/

open Problem18IMPAssignments20261002 in
theorem assigns_run {W : Nat} (xs : List (String × Expr)) (σ : Env)
    (hr : ∀ p ∈ xs, ∀ x ∈ reads p.2, x ∉ xs.map Prod.fst)
    (hf : ∀ p ∈ xs, Fine W σ p.2) :
    Run W (program xs) σ (applyValues xs (evalN σ) σ) (cost xs) := by
  apply run_assignments xs (evalN σ) σ (fun p hp => evalB_fine _ (hf p hp))
  intro p hp q hq
  apply noVar_of_reads
  intro hm
  exact hr q hq p.1 hm (List.mem_map.mpr ⟨p, hp, rfl⟩)

open Problem18IMPAssignments20261002 in
theorem applyValues_of_mem (xs : List (String × Expr)) (v : Expr → Nat) (σ : Env)
    (hnd : (xs.map Prod.fst).Nodup) (x : String) (e : Expr) (h : (x, e) ∈ xs) :
    (applyValues xs v σ).vars x = v e := by
  induction xs generalizing σ with
  | nil => simp at h
  | cons p rest ih =>
    rw [applyValues_cons]
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h with h | h
    · subst h
      rw [applyValues_vars rest v _ x hnd.1]
      simp
    · exact ih _ hnd.2 h

/-! ## Multi-value word comparison -/

section
variable {K : Type} [Field K] (F : FieldPresentation K)

theorem words_eq_iff_n {arr : String} {σ : Env} {s d n : Nat} {x y : Nat → K}
    (hx : Vals F arr σ s n x) (hy : Vals F arr σ d n y) :
    (∀ j < F.e * n, (σ.arrs arr).getD (s + j) 0 = (σ.arrs arr).getD (d + j) 0) ↔
      ∀ i < n, x i = y i := by
  constructor
  · intro h i hi
    apply (words_eq_iff F (vals_one F hx i hi) (vals_one F hy i hi)).mp
    intro j hj
    have := index_split (e := F.e) hj hi
    have h' := h (F.e * i + j) this
    rw [← Nat.add_assoc, ← Nat.add_assoc] at h'
    exact h'
  · intro h j hj
    have he := F.degree_pos
    have hi : j / F.e < n := by
      rw [Nat.div_lt_iff_lt_mul he]; rw [Nat.mul_comm] at hj; exact hj
    have ht : j % F.e < F.e := Nat.mod_lt _ he
    have hj' : j = F.e * (j / F.e) + j % F.e := (Nat.div_add_mod j F.e).symm
    have := (words_eq_iff F (vals_one F hx _ hi) (vals_one F hy _ hi)).mpr (h _ hi) (j % F.e) ht
    rw [hj', ← Nat.add_assoc, ← Nat.add_assoc]
    exact this

def cmpV (flag : String) (s d n : Expr) : Com :=
  .seq (.assign cS s) <| .seq (.assign cD d) <| .seq (.assign cCnt n) <|
    cmpLoop work flag (rhsPair work) 0

def cmpVCost (s d n : Expr) (m : Nat) : Nat := s.size + d.size + n.size + 3 + ((5 + 16) * m + 6)

theorem cmpV_run [DecidableEq K] {W Sn bankLen workLen : Nat} (flag : String) {σ : Env}
    (hS : FState F W Sn bankLen workLen σ) (s d n : Expr) {sv dv nv : Nat} {x y : Nat → K}
    (hf : flag ∉ [cIdx, cS, cD, cCnt])
    (hrs : ∀ z ∈ reads s ++ reads d ++ reads n, z ∉ [cS, cD, cCnt])
    (hs : Fine W σ s) (hd : Fine W σ d) (hn : Fine W σ n)
    (hsv : evalN σ s = sv) (hdv : evalN σ d = dv) (hnv : evalN σ n = F.e * nv)
    (hx : Vals F work σ sv nv x) (hy : Vals F work σ dv nv y)
    (hsfit : sv + F.e * nv ≤ workLen) (hdfit : dv + F.e * nv ≤ workLen) :
    ∃ τ, Run W (cmpV flag s d n) σ τ (cmpVCost s d n (F.e * nv)) ∧
      τ.vars flag = (if ∀ i < nv, x i = y i then σ.vars flag else 0) ∧
      (∀ z, z ∉ [cIdx, cS, cD, cCnt, flag] → τ.vars z = σ.vars z) ∧ τ.arrs = σ.arrs ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  classical
  have hf' : flag ≠ cIdx ∧ flag ≠ cS ∧ flag ≠ cD ∧ flag ≠ cCnt := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hf; exact hf
  have hWw := hS.wword
  have hpW := hS.p_lt
  have n1 : cS ≠ cCnt := by decide
  have n2 : cS ≠ cD := by decide
  have n3 : cD ≠ cCnt := by decide
  have hlen' : (σ.arrs work).length = workLen := hS.wlen
  let σ1 := σ.setVar cS sv
  have e1 : s.evalB W σ = some sv := hsv ▸ evalB_fine s hs
  have e2 : d.evalB W σ1 = some dv := by
    rw [← hdv]; apply evalB_transport d _ hd
    intro z hz; have := hrs z (by simp [hz]); simp [σ1, show z ≠ cS by intro h; simp_all]
  let σ2 := σ1.setVar cD dv
  have e3 : n.evalB W σ2 = some (F.e * nv) := by
    rw [← hnv]; apply evalB_transport n _ hn
    intro z hz; have := hrs z (by simp [hz])
    simp [σ2, σ1, show z ≠ cS by intro h; simp_all, show z ≠ cD by intro h; simp_all]
  let σ3 := σ2.setVar cCnt (F.e * nv)
  have hw3 : σ3.arrs = σ.arrs := rfl
  have hlen : (σ3.arrs work).length = workLen := hS.wlen
  obtain ⟨τ, hr, hfl, hvars, harr, hi, ho⟩ := cmpLoop_run (B := W) (n := F.e * nv) (s := sv) work
    flag (rhsPair work) 0 (σ := σ3) hf'.1 hf'.2.2.2 hf'.2.1 (by simp [σ3, σ2, σ1, n1, n2])
    (by simp [σ3]) (by rw [hlen]; exact hsfit) (by rw [hlen]; exact hWw)
    (by intro j hj; have := vals_lt F hx j hj; show (σ.arrs work).getD (sv+j) 0 < W; omega)
    (by omega)
    (fun j => (σ.arrs work).getD (dv + j) 0) (by
      intro ρ hρa hρv hρi
      have hd' : ρ.vars cD = dv := by
        rw [hρv cD (by decide) (Ne.symm hf'.2.2.1)]; simp [σ3, σ2, n3]
      have eI : (Expr.add (.var cD) (.var cIdx)).evalB W ρ = some (dv + ρ.vars cIdx) := by
        have := evalB_bin (op := Bop.add) (evalB_var (σ := ρ) (x := cD) (B := W)
          (by rw [hd']; omega)) (evalB_var (σ := ρ) (x := cIdx) (B := W) (by omega))
          (by show ρ.vars cD + ρ.vars cIdx < W; rw [hd']; omega)
        simpa [hd'] using this
      apply evalB_get eI
      · rw [hρa, hw3, List.getElem?_eq_getElem (by rw [hlen']; omega)]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
          (show dv + ρ.vars cIdx < (σ.arrs work).length by rw [hlen']; omega)]
      · have := vals_lt F hy (ρ.vars cIdx) (by omega); omega)
  refine ⟨τ, ?_, ?_, ?_, harr.trans hw3, hi, ho⟩
  · have hall := (Run.assign (x := cS) e1).seq ((Run.assign (x := cD) e2).seq
      ((Run.assign (x := cCnt) e3).seq hr))
    apply hall.mono
    simp only [cmpVCost, rhsPair, Expr.size]; omega
  · rw [hfl]
    have hflag : σ3.vars flag = σ.vars flag := by
      simp [σ3, σ2, σ1, hf'.2.1, hf'.2.2.1, hf'.2.2.2]
    rw [hflag, show σ3.arrs work = σ.arrs work from rfl]
    by_cases hall : ∀ i < nv, x i = y i
    · rw [if_pos hall, if_pos ((words_eq_iff_n F (σ := σ) hx hy).mpr hall)]
    · rw [if_neg hall, if_neg (fun h => hall ((words_eq_iff_n F (σ := σ) hx hy).mp h))]
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
    rw [hvars z hz.1 hz.2.2.2.2]
    simp [σ3, σ2, σ1, hz.2.1, hz.2.2.1, hz.2.2.2.1]

end

/-! ## The Gram core -/

def gS : String := "P18.pair.final.gS"
def gO : String := "P18.pair.final.gO"

def cNe : Expr := .mul (.var rC) (.var rN)
def modC : Expr := .sub (.var mIdx) (.mul (.div (.var mIdx) (.var rC)) (.var rC))
def faT : Expr := ph (.add cNe (.add (.mul modC (.var rN)) (.div (.var mIdx) (.var rC))))
def outG : Expr := ph (.add cNe cNe)
def wsG : Expr := ph (.add (.add cNe cNe) (.mul (.var rN) (.var rN)))

def prodRegs : List (String × Expr) :=
  [(Problem18IMPMatrixProductLoop20261001.rows, .var rN),
   (Problem18IMPMatrixDot20261001.count, .var rC),
   (Problem18IMPMatrixProductLoop20261001.columns, .var rN),
   (canonical.aBase, ph (.lit 0)), (canonical.bBase, ph cNe), (canonical.outBase, outG),
   (Problem18IMPMatrixProductLoop20261001.workBase, wsG)]

def gramCore : Com :=
  .seq reset <|
  .seq (copyBlock work canonical.mem (.var gS) (ph cNe) (wo cNe)) <|
  .seq (.assign mOut (ph (.lit 0))) <|
  .seq (.assign mCnt cNe) <|
  .seq (mapLoop .power faT faT) <|
  .seq (Problem18IMPAssignments20261002.program prodRegs) <|
  .seq Problem18IMPMatrixProductLoop20261001.routine <|
    copyBlock canonical.mem work outG (.var gO) (wo (.mul (.var rN) (.var rN)))

section GramRun
variable {K : Type} [Field K] (F : FieldPresentation K)

/-- `G[t*N+t'] = Σ_{k<c} v(k*N+t)^ex * v(k*N+t')`. -/
def gramF (ex c N : Nat) (v : Nat → K) (idx : Nat) : K :=
  ∑ k ∈ Finset.range c, v (k * N + idx / N) ^ ex * v (k * N + idx % N)

def gramCost (Sn N c ex : Nat) : Nat :=
  20 * (1 + Sn * F.e) + 14 +
  (20 * (F.e * (c * N)) + 13 + (Expr.var gS).size + (ph cNe).size + (wo cNe).size) +
  (1 + (ph (.lit 0)).size) + (1 + cNe.size) + mapCost F .power faT faT ex (c * N) +
  Problem18IMPAssignments20261002.cost prodRegs +
  Problem18IMPMatrixProductLoop20261001.cost F.e N c N +
  (20 * (F.e * (N * N)) + 13 + outG.size + (Expr.var gO).size + (wo (.mul (.var rN) (.var rN))).size)

theorem idx_trans_lt {c N i : Nat} (hi : i < c * N) (hc : 0 < c) : i % c * N + i / c < c * N := by
  have h1 : i / c < N := by rw [Nat.div_lt_iff_lt_mul hc]; rw [Nat.mul_comm] at hi; exact hi
  have h2 : i % c < c := Nat.mod_lt _ hc
  have h3 : (i % c + 1) * N ≤ c * N := Nat.mul_le_mul_right _ h2
  rw [Nat.add_mul, Nat.one_mul] at h3
  omega

theorem gram_run {W Sn bankLen workLen N c s o ex : Nat} {vX : Nat → K} {σ : Env}
    (hS : FState F W Sn bankLen workLen σ) (hN : σ.vars rN = N) (hc : σ.vars rC = c)
    (hs : σ.vars gS = s) (ho : σ.vars gO = o) (hex : σ.vars canonical.exp = ex) (hexW : ex < W)
    (hN1 : 1 ≤ N) (hc1 : 1 ≤ c) (hX : Vals F work σ s (c * N) vX)
    (hsfit : s + F.e * (c * N) ≤ workLen) (hofit : o + F.e * (N * N) ≤ workLen)
    (hcap : 2 * (c * N) + N * N + 3 ≤ Sn) :
    ∃ τ, Run W gramCore σ τ (gramCost F Sn N c ex) ∧ FState F W Sn bankLen workLen τ ∧
      Vals F work τ o (N * N) (gramF ex c N vX) ∧
      (∀ j, (j < o ∨ o + F.e * (N * N) ≤ j) → (τ.arrs work).getD j 0 = (σ.arrs work).getD j 0) ∧
      (∀ arr, arr ≠ canonical.mem → arr ≠ canonical.scratch → arr ≠ work →
        τ.arrs arr = σ.arrs arr) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have he := F.degree_pos
  have hG := hS.glob
  have hmemW := hS.mem_lt
  have hwW := hS.wword
  have hP1 : 1 ≤ c * N := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hNN1 : 1 ≤ N * N := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hcapE : F.e * (2 * (c * N) + N * N + 3) ≤ Sn * F.e := by
    rw [Nat.mul_comm Sn]; exact Nat.mul_le_mul_left _ hcap
  have hsplit : F.e * (2 * (c * N) + N * N + 3) =
      F.e * (c * N) + F.e * (c * N) + F.e * (N * N) + 3 * F.e := by ring
  have hPle : c * N ≤ F.e * (c * N) := Nat.le_mul_of_pos_left _ he
  have hNle : N * N ≤ F.e * (N * N) := Nat.le_mul_of_pos_left _ he
  have hNc : N ≤ c * N := Nat.le_mul_of_pos_left _ hc1
  have hcN : c ≤ c * N := Nat.le_mul_of_pos_right _ hN1
  have hNNN : N ≤ N * N := Nat.le_mul_of_pos_left _ hN1
  have hcomm : N * c = c * N := Nat.mul_comm _ _
  -- reset
  obtain ⟨σ1, hr1, hG1, hV1, hz1, hv1, ha1, hi1, ho1⟩ := reset_run F hG hS.tail
  have hw1 : σ1.arrs work = σ.arrs work := ha1 _ work_ne_mem
  have k1 : ∀ x ∈ [rN, rC, gS, gO, canonical.exp, memTail], σ1.vars x = σ.vars x :=
    fun x hx => hv1 x (by revert hx x; decide)
  have he1 : σ1.vars canonical.e = F.e := hG1.e_reg
  -- load X into slots [cN, 2cN)
  have eS1 : (Expr.var gS).evalB W σ1 = some s := by
    rw [← hs, ← k1 gS (by simp)]; exact evalB_var (by rw [k1 gS (by simp), hs]; omega)
  have eD1 : (ph cNe).evalB W σ1 = some (F.e + 1 + F.e * (c * N)) := by
    have := evalB_fine (B := W) (σ := σ1) (ph cNe)
      (by simp only [Fine, ph, cNe, evalN, Bop.apply, he1, k1 rN (by simp), k1 rC (by simp), hN, hc]
          repeat' apply And.intro
          all_goals omega)
    simpa [ph, cNe, evalN, he1, k1 rN (by simp), k1 rC (by simp), hN, hc] using this
  have eN1 : (wo cNe).evalB W σ1 = some (F.e * (c * N)) := by
    have := evalB_fine (B := W) (σ := σ1) (wo cNe)
      (by simp only [Fine, wo, cNe, evalN, Bop.apply, he1, k1 rN (by simp), k1 rC (by simp), hN, hc]
          repeat' apply And.intro
          all_goals omega)
    simpa [wo, cNe, evalN, he1, k1 rN (by simp), k1 rC (by simp), hN, hc] using this
  obtain ⟨σ2, hr2, hG2, hV2, hM2, hf2, hv2, ha2, hi2, ho2⟩ := loadA_run F work work_ne_mem hG1 hV1
    (clean_of _ (by decide)) (clean_of _ (by decide)) (clean_of _ (by decide)) eS1 eD1 eN1
    (by rw [hw1]; exact hS.wlen) hwW (vals_frame F hX hw1) hsfit (by omega) (by omega)
  have hw2 : σ2.arrs work = σ.arrs work := (ha2 _ work_ne_mem).trans hw1
  have k2 : ∀ x ∈ [rN, rC, gS, gO, canonical.exp, memTail], σ2.vars x = σ.vars x :=
    fun x hx => (hv2 x (by revert hx x; decide)).trans (k1 x hx)
  have he2 : σ2.vars canonical.e = F.e := hG2.e_reg
  -- map registers
  have eO2 : (ph (.lit 0)).evalB W σ2 = some (F.e + 1 + F.e * 0) := by
    have := evalB_fine (B := W) (σ := σ2) (ph (.lit 0))
      (by simp only [Fine, ph, evalN, Bop.apply, he2]; omega)
    simpa [ph, evalN, he2] using this
  let σ3 := σ2.setVar mOut (F.e + 1 + F.e * 0)
  have r3 : Run W (.assign mOut (ph (.lit 0))) σ2 σ3 (1 + (ph (.lit 0)).size) := Run.assign eO2
  have eC3 : cNe.evalB W σ3 = some (c * N) := by
    have h1 : σ3.vars rC = c := by
      simp [σ3, show rC ≠ mOut by decide, k2 rC (by simp), hc]
    have h2 : σ3.vars rN = N := by
      simp [σ3, show rN ≠ mOut by decide, k2 rN (by simp), hN]
    have := evalB_fine (B := W) (σ := σ3) cNe
      (by simp only [Fine, cNe, evalN, Bop.apply, h1, h2]
          repeat' apply And.intro
          all_goals omega)
    simpa [cNe, evalN, h1, h2] using this
  let σ4 := σ3.setVar mCnt (c * N)
  have r4 : Run W (.assign mCnt cNe) σ3 σ4 (1 + cNe.size) := Run.assign eC3
  have hG4 : Glob F W Sn bankLen σ4 :=
    Glob.setVar F (Glob.setVar F hG2 _ _ (by decide) (by decide) (by decide)) _ _
      (by decide) (by decide) (by decide)
  have hV4 : ValidMemory F W σ4 :=
    Problem18IMPMatrixDot20261001.validMemory_setVar F
      (Problem18IMPMatrixDot20261001.validMemory_setVar F hV2 _ _ (by decide) (by decide)
        (by decide)) _ _ (by decide) (by decide) (by decide)
  have k4 : ∀ x ∈ [rN, rC, gS, gO, canonical.exp, memTail], σ4.vars x = σ.vars x := by
    intro x hx
    have hx1 : x ≠ mCnt := by revert hx x; decide
    have hx2 : x ≠ mOut := by revert hx x; decide
    simp only [σ4, σ3, vars_setVar, if_neg hx1, if_neg hx2]
    exact k2 x hx
  have he4 : σ4.vars canonical.e = F.e := hG4.e_reg
  -- transposed power map into slots [0, cN)
  let A : Nat → Nat := fun i => F.e + 1 + F.e * (c * N + (i % c * N + i / c))
  have hAfit : ∀ i < c * N, A i + F.e ≤ F.e + 1 + F.e * (c * N) + F.e * (c * N) := by
    intro i hi
    have h1 := idx_trans_lt hi hc1
    have h2 := Nat.mul_le_mul_left F.e (show c * N + (i % c * N + i / c) + 1 ≤ c * N + c * N by omega)
    simp only [A]
    rw [Nat.mul_add F.e (c * N) (c * N), Nat.mul_succ] at h2
    omega
  have hAlo : ∀ i, F.e + 1 + F.e * (c * N) ≤ A i := by
    intro i; simp only [A]
    have := Nat.mul_le_mul_left F.e (Nat.le_add_right (c * N) (i % c * N + i / c))
    omega
  obtain ⟨σ5, hr5, hG5, hV5, hv5, ha5, hi5, ho5, hf5, hval5⟩ := map_glob F .power faT faT
    (A := A) (Bf := A) (n := c * N) (o := F.e + 1 + F.e * 0) hG4 hV4
    (by simp [σ4]) (by simp [σ4, σ3, show mOut ≠ mCnt by decide])
    (by rw [k4 _ (by simp), hex]; exact hexW) (by omega) (by omega)
    (fun i hi => by have := hAfit i hi; omega) (fun i hi => by have := hAfit i hi; omega)
    (fun i _ => Or.inr (by have := hAlo i; omega)) (fun i _ => Or.inr (by have := hAlo i; omega))
    (by
      intro ρ hρ hi
      have hre : ρ.vars canonical.e = F.e := (hρ _ (by decide) (by decide)).trans he4
      have hrc : ρ.vars rC = c := (hρ _ (by decide) (by decide)).trans ((k4 rC (by simp)).trans hc)
      have hrn : ρ.vars rN = N := (hρ _ (by decide) (by decide)).trans ((k4 rN (by simp)).trans hN)
      obtain ⟨i, hi_def⟩ : ∃ i, i = ρ.vars mIdx := ⟨_, rfl⟩
      rw [← hi_def] at hi ⊢
      have hmod : i - i / c * c = i % c := by have := Nat.div_add_mod' i c; omega
      have hdc : i / c * c ≤ i := Nat.div_mul_le_self i c
      have hlt := idx_trans_lt hi hc1
      have hmN : i % c * N ≤ c * N := le_trans (Nat.le_add_right _ _) hlt.le
      have hdiv : i / c ≤ i := Nat.div_le_self i c
      have hb1 := Nat.mul_le_mul_left F.e (show c * N + (i % c * N + i / c) ≤ c * N + c * N by omega)
      rw [Nat.mul_add F.e (c * N) (c * N)] at hb1
      have := evalB_fine (B := W) (σ := ρ) faT
        (by simp only [Fine, faT, ph, cNe, modC, evalN, Bop.apply, hre, hrc, hrn, ← hi_def, hmod]
            repeat' apply And.intro
            all_goals omega)
      simpa [faT, ph, cNe, modC, evalN, hre, hrc, hrn, ← hi_def, hmod, A] using this)
    (by
      intro ρ hρ hi
      have hre : ρ.vars canonical.e = F.e := (hρ _ (by decide) (by decide)).trans he4
      have hrc : ρ.vars rC = c := (hρ _ (by decide) (by decide)).trans ((k4 rC (by simp)).trans hc)
      have hrn : ρ.vars rN = N := (hρ _ (by decide) (by decide)).trans ((k4 rN (by simp)).trans hN)
      obtain ⟨i, hi_def⟩ : ∃ i, i = ρ.vars mIdx := ⟨_, rfl⟩
      rw [← hi_def] at hi ⊢
      have hmod : i - i / c * c = i % c := by have := Nat.div_add_mod' i c; omega
      have hdc : i / c * c ≤ i := Nat.div_mul_le_self i c
      have hlt := idx_trans_lt hi hc1
      have hmN : i % c * N ≤ c * N := le_trans (Nat.le_add_right _ _) hlt.le
      have hdiv : i / c ≤ i := Nat.div_le_self i c
      have hb1 := Nat.mul_le_mul_left F.e (show c * N + (i % c * N + i / c) ≤ c * N + c * N by omega)
      rw [Nat.mul_add F.e (c * N) (c * N)] at hb1
      have := evalB_fine (B := W) (σ := ρ) faT
        (by simp only [Fine, faT, ph, cNe, modC, evalN, Bop.apply, hre, hrc, hrn, ← hi_def, hmod]
            repeat' apply And.intro
            all_goals omega)
      simpa [faT, ph, cNe, modC, evalN, hre, hrc, hrn, ← hi_def, hmod, A] using this)
  have hexp4 : σ4.vars canonical.exp = ex := (k4 _ (by simp)).trans hex
  have k5 : ∀ x ∈ [rN, rC, gS, gO, canonical.exp, memTail], σ5.vars x = σ.vars x :=
    fun x hx => (hv5 x (by revert hx x; decide) (by revert hx x; decide)).trans (k4 x hx)
  have he5 : σ5.vars canonical.e = F.e := hG5.e_reg
  -- transposed values and kept X values at σ5
  have hXT : ∀ i < c * N, decode F (slice F σ5 canonical (F.e + 1 + F.e * 0 + F.e * i)) =
      vX (i % c * N + i / c) ^ ex := by
    intro i hi
    rw [hval5 i hi, hexp4]
    show (decode F (slice F σ2 canonical (A i))) ^ ex = _
    have h1 := hM2 _ (idx_trans_lt hi hc1)
    have hAi : A i = F.e + 1 + F.e * (c * N) + F.e * (i % c * N + i / c) := by
      simp only [A]; ring
    rw [hAi, h1]
  have hXk : ∀ j < c * N, decode F (slice F σ5 canonical (F.e + 1 + F.e * (c * N) + F.e * j)) =
      vX j := by
    intro j hj
    rw [slice_frame F hf5 (Or.inr ?_)]
    · exact hM2 j hj
    · simp only [Nat.mul_zero, Nat.add_zero]; omega
  -- product registers
  have hsplit2 : F.e * (c * N + c * N + N * N) = F.e * (c * N) + F.e * (c * N) + F.e * (N * N) := by
    ring
  have hsplit3 : F.e * (c * N + c * N) = F.e * (c * N) + F.e * (c * N) := by ring
  have fine5 : ∀ p ∈ prodRegs, Fine W σ5 p.2 := by
    have h1 : σ5.vars rC = c := (k5 rC (by simp)).trans hc
    have h2 : σ5.vars rN = N := (k5 rN (by simp)).trans hN
    intro p hp
    simp only [prodRegs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Fine, ph, cNe, outG, wsG, evalN, Bop.apply, he5, h1, h2, hsplit2, hsplit3] <;>
      (repeat' apply And.intro) <;> omega
  have r6 := assigns_run prodRegs σ5 (by decide) fine5
  set σ6 := Problem18IMPAssignments20261002.applyValues prodRegs (evalN σ5) σ5 with hσ6
  have hnd : (prodRegs.map Prod.fst).Nodup := by decide
  have v6 : ∀ x e, (x, e) ∈ prodRegs → σ6.vars x = evalN σ5 e :=
    fun x e h => applyValues_of_mem prodRegs (evalN σ5) σ5 hnd x e h
  have o6 : ∀ x, x ∉ prodRegs.map Prod.fst → σ6.vars x = σ5.vars x :=
    fun x hx => Problem18IMPAssignments20261002.applyValues_vars prodRegs (evalN σ5) σ5 x hx
  have a6 : σ6.arrs = σ5.arrs := Problem18IMPAssignments20261002.applyValues_arrs _ _ _
  have h5c : σ5.vars rC = c := (k5 rC (by simp)).trans hc
  have h5n : σ5.vars rN = N := (k5 rN (by simp)).trans hN
  have hG6 : Glob F W Sn bankLen σ6 := Glob.transfer F hG5 (o6 _ (by decide)) (o6 _ (by decide))
    (o6 _ (by decide)) (by intro i; rw [a6]) (by intro a; rw [a6])
  have hV6 : ValidMemory F W σ6 := hG6.valid F (by
    intro j hj; rw [a6] at hj ⊢; exact hV5.coefficients j hj)
  have vA : σ6.vars canonical.aBase = F.e + 1 + F.e * 0 := by
    rw [v6 _ (ph (.lit 0)) (by simp [prodRegs])]; simp [ph, evalN, he5]
  have vB : σ6.vars canonical.bBase = F.e + 1 + F.e * (c * N) := by
    rw [v6 _ (ph cNe) (by simp [prodRegs])]; simp [ph, cNe, evalN, he5, h5c, h5n]
  have vO : σ6.vars canonical.outBase = F.e + 1 + F.e * (c * N + c * N) := by
    rw [v6 _ outG (by simp [prodRegs])]; simp [outG, ph, cNe, evalN, he5, h5c, h5n]
  have vW : σ6.vars Problem18IMPMatrixProductLoop20261001.workBase =
      F.e + 1 + F.e * (c * N + c * N + N * N) := by
    rw [v6 _ wsG (by simp [prodRegs])]; simp [wsG, ph, cNe, evalN, he5, h5c, h5n]
  have hpk : Problem18IMPRectangularProductLayout20261002.Packed F W N c N σ6 := {
    valid := hV6
    rows_eq := by rw [v6 _ (.var rN) (by simp [prodRegs])]; simp [evalN, h5n]
    inner_eq := by rw [v6 _ (.var rC) (by simp [prodRegs])]; simp [evalN, h5c]
    cols_eq := by rw [v6 _ (.var rN) (by simp [prodRegs])]; simp [evalN, h5n]
    rows_pos := by omega
    inner_pos := by omega
    cols_pos := by omega
    rows_word := by omega
    inner_word := by omega
    cols_word := by omega
    output_word := by omega
    exponent := by rw [o6 _ (by decide), k5 _ (by simp), hex]; exact hexW
    modulus_before := by rw [vA, hG6.mod_reg]; omega
    left_before := by rw [vA, vB, hcomm]; omega
    right_before := by rw [vB, vO, hsplit3]; omega
    output_before := by rw [vO, vW, hsplit3, hsplit2]; omega
    work_fit := by rw [vW, hG6.mem_len, hsplit2]; omega }
  obtain ⟨σ7, r7, hV7, hprod⟩ := Problem18IMPRectangularProductLayout20261002.packed_mul_run F hpk
  have hfr7 := run_frame r7
  have hG7 : Glob F W Sn bankLen σ7 := by
    apply Glob.transfer F hG6 (hfr7.1 _ (by decide)) (hfr7.1 _ (by decide))
      (hfr7.1 _ (by decide))
    · intro i
      have h1 := hV7.modulus_value i
      have h2 := hG6.modulus i
      unfold Problem18IMPFieldMultiplication20261001.sourceCoeff at h1
      rw [hfr7.1 _ (by decide), hG6.mod_reg, Nat.zero_add] at h1
      rw [h1, h2]
    · exact hfr7.2.2.1
  have hw7 : σ7.arrs work = σ.arrs work := by
    rw [hfr7.2.1 _ (by decide), a6, ha5 _ work_ne_mem work_ne_scratch]; exact hw2
  have k7 : ∀ x ∈ [rN, rC, gS, gO, canonical.exp, memTail], σ7.vars x = σ.vars x := by
    intro x hx
    rw [hfr7.1 x (by revert hx x; decide), o6 x (by revert hx x; decide)]
    exact k5 x hx
  have he7 : σ7.vars canonical.e = F.e := hG7.e_reg
  -- output values
  have hOut : MemVals F σ7 (F.e + 1 + F.e * (c * N + c * N)) (N * N) (gramF ex c N vX) := by
    intro idx hidx
    have hNpos : 0 < N := by omega
    have hq : idx / N < N := by rw [Nat.div_lt_iff_lt_mul hNpos]; exact hidx
    have hr : idx % N < N := Nat.mod_lt _ hNpos
    have hm := congrFun (congrFun hprod ⟨idx / N, hq⟩) ⟨idx % N, hr⟩
    simp only [Problem18IMPMatrixMemory20261001.matrix, Problem18IMPMatrixMemory20261001.address,
      Matrix.mul_apply, vO, vA, vB] at hm
    rw [Nat.div_add_mod' idx N] at hm
    rw [hm, gramF, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k _
    have hk := k.isLt
    have h1 : (idx / N * c + k.val) % c = k.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
    have h2 : (idx / N * c + k.val) / c = idx / N := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hk, Nat.zero_add]
    have hlt1 : idx / N * c + k.val < c * N := by
      have := Nat.mul_le_mul_right c (Nat.succ_le_of_lt hq)
      rw [Nat.succ_mul] at this; rw [Nat.mul_comm c N]; omega
    have hlt2 : k.val * N + idx % N < c * N := by
      have := Nat.mul_le_mul_right N (Nat.succ_le_of_lt hk)
      rw [Nat.succ_mul] at this; omega
    have hT := hXT _ hlt1
    rw [h1, h2] at hT
    have hK := hXk _ hlt2
    show decode F (slice F σ5 canonical _) * decode F (slice F σ5 canonical _) = _
    rw [hT, hK]
  -- store
  have eS7 : outG.evalB W σ7 = some (F.e + 1 + F.e * (c * N + c * N)) := by
    have h1 : σ7.vars rC = c := (k7 rC (by simp)).trans hc
    have h2 : σ7.vars rN = N := (k7 rN (by simp)).trans hN
    have := evalB_fine (B := W) (σ := σ7) outG
      (by simp only [Fine, outG, ph, cNe, evalN, Bop.apply, he7, h1, h2]
          repeat' apply And.intro
          all_goals omega)
    simpa [outG, ph, cNe, evalN, he7, h1, h2] using this
  have eO7 : (Expr.var gO).evalB W σ7 = some o := by
    rw [← ho, ← k7 gO (by simp)]; exact evalB_var (by rw [k7 gO (by simp), ho]; omega)
  have eN7 : (wo (.mul (.var rN) (.var rN))).evalB W σ7 = some (F.e * (N * N)) := by
    have h2 : σ7.vars rN = N := (k7 rN (by simp)).trans hN
    have := evalB_fine (B := W) (σ := σ7) (wo (.mul (.var rN) (.var rN)))
      (by simp only [Fine, wo, evalN, Bop.apply, he7, h2]
          repeat' apply And.intro
          all_goals omega)
    simpa [wo, evalN, he7, h2] using this
  obtain ⟨σ8, r8, hG8, hW8, hf8, hl8, hv8, ha8, hi8, ho8⟩ := storeA_run F work work_ne_mem
    work_ne_bank hG7 (clean_of _ (by decide)) (clean_of _ (by decide)) (clean_of _ (by decide))
    eS7 eO7 eN7 hOut (fun j _ => hV7.coefficients _ (by rw [hG7.mem_len]; omega))
    (by omega) (by rw [hw7]; exact hS.wlen) hwW hofit
  have k8 : σ8.vars memTail = σ.vars memTail := (hv8 _ (by decide)).trans (k7 _ (by simp))
  have hin7 : σ7.inp = σ6.inp := hfr7.2.2.2.1 (by repeat' constructor)
  have hout7 : σ7.out = σ6.out := hfr7.2.2.2.2 (by repeat' constructor)
  refine ⟨σ8, ?_, FState.transfer F hS hG8 k8 (by rw [hl8, hS.wlen]), hW8, ?_, ?_, ?_, ?_⟩
  · have hall := hr1.seq (hr2.seq (r3.seq (r4.seq (hr5.seq (r6.seq (r7.seq r8))))))
    apply hall.mono
    rw [hexp4]
    simp only [gramCost]
    omega
  · intro j hj
    rw [hf8 j hj, hw7]
  · intro arr h1 h2 h3
    rw [ha8 arr h3, hfr7.2.1 arr (by
      intro hm
      have : arr ∈ ({canonical.mem, canonical.scratch} : Finset String) := by
        have hsub : Problem18IMPFieldLayout20261001.arrayWrites
            Problem18IMPMatrixProductLoop20261001.routine ⊆ {canonical.mem, canonical.scratch} := by
          decide
        exact hsub hm
      simp at this; rcases this with h | h <;> contradiction), a6, ha5 arr h1 h2]
    show σ2.arrs arr = σ.arrs arr
    rw [ha2 arr h1, ha1 arr h1]
  · rw [hi8, hin7, Problem18IMPAssignments20261002.applyValues_inp, hi5]
    simp [σ4, σ3, hi2, hi1]
  · rw [ho8, hout7, Problem18IMPAssignments20261002.applyValues_out, ho5]
    simp [σ4, σ3, ho2, ho1]

end GramRun

end Mathproof.Problem18PairLargeFinalGram20261004
end

-- Module 1592/1686: Mathproof.Meta.Problem18PairBoundaryCopy20261004
section
/-!
# Pair boundary: a generic runtime segment copy

`segCopy src dst idx cnt sb db` copies `src[sb+k]` to `dst[db+k]` for `k < cnt`.
All four quantities are runtime registers; the syntax is fixed.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mathproof.Problem18PairBoundaryCopy20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18IMPFieldLayout20261001

def segBody (src dst idx sb db : String) : Com :=
  .seq (.store dst (.bin .add (.var db) (.var idx))
    (.get src (.bin .add (.var sb) (.var idx))))
    (.assign idx (.bin .add (.var idx) (.lit 1)))

def segCopy (src dst idx cnt sb db : String) : Com :=
  .seq (.assign idx (.lit 0))
    (.while (.lt (.var idx) (.var cnt)) (segBody src dst idx sb db))

theorem getD_set_self {l : List Nat} {i v : Nat} (h : i<l.length) :
    (l.set i v).getD i 0=v := by
  simp [List.getD,List.getElem?_set_self h]

theorem getD_set_ne {l : List Nat} {i j v : Nat} (h : i≠j) :
    (l.set i v).getD j 0=l.getD j 0 := by
  simp [List.getD,List.getElem?_set_ne h]

/-- Generic segment copy between two distinct arrays. -/
theorem segCopy_run {src dst idx cnt sb db : String}
    (hsd : src≠dst) (hic : idx≠cnt) (his : idx≠sb) (hid : idx≠db)
    {B n sourceBase targetBase : Nat} (sigma : Env)
    (hn : n<B) (hcount : sigma.vars cnt=n)
    (hsource : sigma.vars sb=sourceBase)
    (htarget : sigma.vars db=targetBase)
    (hsourceB : sourceBase+n<B) (htargetB : targetBase+n<B)
    (hfitSource : sourceBase+n≤(sigma.arrs src).length)
    (hfitTarget : targetBase+n≤(sigma.arrs dst).length)
    (hword : ∀k<n,(sigma.arrs src).getD (sourceBase+k) 0<B) :
    ∃tau,Run B (segCopy src dst idx cnt sb db) sigma tau (20*n+6) ∧
      (∀k<n,(tau.arrs dst).getD (targetBase+k) 0=
        (sigma.arrs src).getD (sourceBase+k) 0) ∧
      (∀k,(k<targetBase ∨ targetBase+n≤k) →
        (tau.arrs dst).getD k 0=(sigma.arrs dst).getD k 0) ∧
      (∀a,a≠dst→tau.arrs a=sigma.arrs a) ∧
      ((tau.arrs dst).length=(sigma.arrs dst).length) ∧
      (∀x,x≠idx→tau.vars x=sigma.vars x) ∧
      tau.inp=sigma.inp ∧ tau.out=sigma.out := by
  let I : Env→Prop:=fun rho=>rho.vars idx≤n ∧ rho.vars cnt=n ∧
    rho.vars sb=sourceBase ∧ rho.vars db=targetBase ∧
    rho.arrs src=sigma.arrs src ∧
    (rho.arrs dst).length=(sigma.arrs dst).length ∧
    (∀k< rho.vars idx,
      (rho.arrs dst).getD (targetBase+k) 0=
        (sigma.arrs src).getD (sourceBase+k) 0) ∧
    (∀k,(k<targetBase ∨ targetBase+rho.vars idx≤k)→
      (rho.arrs dst).getD k 0=(sigma.arrs dst).getD k 0)
  let V : Env→Nat:=fun rho=>n-rho.vars idx
  have hdef : ∀rho,I rho →
      ∃v,(Cond.lt (.var idx) (.var cnt)).evalB B rho=some v := by
    intro rho h
    exact evalB_condLt_vars (by have:=h.1;omega) (by rw [h.2.1];exact hn)
  have hstep : ∀rho,I rho →
      (Cond.lt (.var idx) (.var cnt)).evalB B rho=some true →
      ∃tau,Run B (segBody src dst idx sb db) rho tau 12 ∧ I tau ∧ V tau<V rho := by
    intro rho h hc
    have htest:=evalB_condLt
      (evalB_var (by have:=h.1;omega : rho.vars idx<B))
      (evalB_var (by rw [h.2.1];exact hn : rho.vars cnt<B))
    rw [hc,h.2.1] at htest
    have hi : rho.vars idx<n:=by simpa using htest.symm
    let sourceAddress:=sourceBase+rho.vars idx
    let targetAddress:=targetBase+rho.vars idx
    let value:Nat:=(sigma.arrs src).getD sourceAddress 0
    have hv:value<B:=hword _ hi
    have hsa : (Expr.bin .add (.var sb) (.var idx)).evalB B rho=
        some sourceAddress := by
      apply evalB_bin
      · simpa [h.2.2.1] using (evalB_var (by omega : rho.vars sb<B))
      · exact evalB_var (by omega)
      · dsimp [sourceAddress];omega
    have hta : (Expr.bin .add (.var db) (.var idx)).evalB B rho=
        some targetAddress := by
      apply evalB_bin
      · simpa [h.2.2.2.1] using (evalB_var (by omega : rho.vars db<B))
      · exact evalB_var (by omega)
      · dsimp [targetAddress];omega
    have hget : (rho.arrs src)[sourceAddress]?=some value := by
      rw [h.2.2.2.2.1]
      have hs : sourceAddress<(sigma.arrs src).length := by
        dsimp [sourceAddress]
        omega
      simpa [value,List.getD,List.getElem?_eq_getElem hs]
    have hread : (Expr.get src
        (.bin .add (.var sb) (.var idx))).evalB B rho=some value :=
      evalB_get hsa hget hv
    have hr1:=Run.store (a:=dst) hta hread
      (by rw [h.2.2.2.2.2.1];change targetBase+rho.vars idx < _;omega)
    let rho1:=rho.setArr dst targetAddress value
    let tau:=rho1.setVar idx (rho.vars idx+1)
    have hinc : (Expr.bin .add (.var idx) (.lit 1)).evalB B rho1=
        some (rho.vars idx+1) :=
      evalB_bin (evalB_var (by change rho.vars idx<B;omega))
        (evalB_lit (by omega)) (by change rho.vars idx+1<B;omega)
    refine ⟨tau,?_,?_,?_⟩
    · simpa only [segBody,rho1,tau,Expr.size,Nat.reduceAdd] using
        hr1.seq (Run.assign (x:=idx) hinc)
    · refine ⟨by dsimp [tau];simp;omega,?_,?_,?_,?_,?_,?_,?_⟩
      · simpa [tau,rho1,Ne.symm hic] using h.2.1
      · simpa [tau,rho1,Ne.symm his] using h.2.2.1
      · simpa [tau,rho1,Ne.symm hid] using h.2.2.2.1
      · simpa [tau,rho1,hsd] using h.2.2.2.2.1
      · simpa [tau,rho1] using h.2.2.2.2.2.1
      · intro k hk
        have hk' : k< rho.vars idx+1 := by simpa [tau,rho1] using hk
        by_cases heq:k=rho.vars idx
        · subst k
          simp only [tau,rho1,arrs_setVar,arrs_setArr,if_pos rfl,ite_true]
          rw [getD_set_self (by rw [h.2.2.2.2.2.1];omega)]
        · rw [show (tau.arrs dst).getD (targetBase+k) 0=
              (rho.arrs dst).getD (targetBase+k) 0 by
            simp only [tau,rho1,arrs_setVar,arrs_setArr,if_pos rfl,ite_true]
            rw [getD_set_ne (by dsimp [targetAddress];omega)]]
          exact h.2.2.2.2.2.2.1 k (by omega)
      · intro k hk
        have hk' : k<targetBase ∨ targetBase+(rho.vars idx+1)≤k := by
          simpa [tau,rho1] using hk
        have hne:targetAddress≠k:=by
          rcases hk' with hk'|hk' <;> dsimp [targetAddress] <;> omega
        rw [show (tau.arrs dst).getD k 0=
              (rho.arrs dst).getD k 0 by
            simp only [tau,rho1,arrs_setVar,arrs_setArr,if_pos rfl,ite_true]
            rw [getD_set_ne hne]]
        apply h.2.2.2.2.2.2.2
        rcases hk' with hk'|hk'
        · exact Or.inl hk'
        · exact Or.inr (by omega)
    · have htv : tau.vars idx=rho.vars idx+1 := by simp [tau]
      show n-tau.vars idx<n-rho.vars idx
      rw [htv];omega
  have hI : I (sigma.setVar idx 0) := by
    refine ⟨by simp,?_,?_,?_,rfl,rfl,by simp,fun _ _=>rfl⟩
    · simpa [Ne.symm hic] using hcount
    · simpa [Ne.symm his] using hsource
    · simpa [Ne.symm hid] using htarget
  obtain ⟨tau,hr,hτ,hfalse⟩:=Run.while_count I V 12 hdef hstep hI
  have ht:=evalB_condLt
    (evalB_var (by have:=hτ.1;omega : tau.vars idx<B))
    (evalB_var (by rw [hτ.2.1];exact hn : tau.vars cnt<B))
  rw [hfalse,hτ.2.1] at ht
  have hi:tau.vars idx=n:=by
    have hh:¬tau.vars idx<n:=by simpa using ht.symm
    omega
  have hrun:Run B (segCopy src dst idx cnt sb db) sigma tau (20*n+6) := by
    have hh:=(Run.assign (σ:=sigma) (x:=idx)
      (evalB_lit (by omega : 0<B))).seq hr
    apply hh.mono
    simp only [segCopy,V,vars_setVar,if_pos rfl,ite_true,Cond.size,Expr.size]
    omega
  refine ⟨tau,hrun,?_,?_,?_,hτ.2.2.2.2.2.1,?_,?_,?_⟩
  · intro k hk
    exact hτ.2.2.2.2.2.2.1 k (by omega)
  · intro k hk
    exact hτ.2.2.2.2.2.2.2 k (by simpa [hi] using hk)
  · intro a ha
    apply (run_frame hrun).2.1 a
    simp [segCopy,segBody,arrayWrites,ha]
  · intro x hx
    apply (run_frame hrun).1 x
    simp [segCopy,segBody,scalarWrites,hx]
  · exact (run_frame hrun).2.2.2.1 (by simp [segCopy,segBody,noRead])
  · exact (run_frame hrun).2.2.2.2 (by simp [segCopy,segBody,Com.NoWrite])

end Mathproof.Problem18PairBoundaryCopy20261004

namespace Mathproof.Problem18PairBoundaryCopy20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18IMPFieldLayout20261001

def idxReg : String := "P18.pairBoundary.copy.idx"
def cntReg : String := "P18.pairBoundary.copy.cnt"
def sbReg : String := "P18.pairBoundary.copy.sb"
def dbReg : String := "P18.pairBoundary.copy.db"

/-- Copy `cnt` words from `src[sb..]` to `dst[db..]`, all three runtime expressions. -/
def copyBlock (src dst : String) (cntE sbE dbE : Expr) : Com :=
  .seq (.assign cntReg cntE) <| .seq (.assign sbReg sbE) <| .seq (.assign dbReg dbE)
    (segCopy src dst idxReg cntReg sbReg dbReg)

def copyRegs : List String := [idxReg,cntReg,sbReg,dbReg]

theorem copyBlock_run {src dst : String} (hsd : src≠dst) {cntE sbE dbE : Expr}
    {B n sourceBase targetBase : Nat} (sigma : Env)
    (hc : cntE.evalB B sigma=some n)
    (hs : sbE.evalB B (sigma.setVar cntReg n)=some sourceBase)
    (hd : dbE.evalB B ((sigma.setVar cntReg n).setVar sbReg sourceBase)=some targetBase)
    (hn : n<B) (hsourceB : sourceBase+n<B) (htargetB : targetBase+n<B)
    (hfitSource : sourceBase+n≤(sigma.arrs src).length)
    (hfitTarget : targetBase+n≤(sigma.arrs dst).length)
    (hword : ∀k<n,(sigma.arrs src).getD (sourceBase+k) 0<B) :
    ∃tau,Run B (copyBlock src dst cntE sbE dbE) sigma tau
        (20*n+9+cntE.size+sbE.size+dbE.size) ∧
      (∀k<n,(tau.arrs dst).getD (targetBase+k) 0=
        (sigma.arrs src).getD (sourceBase+k) 0) ∧
      (∀k,(k<targetBase ∨ targetBase+n≤k) →
        (tau.arrs dst).getD k 0=(sigma.arrs dst).getD k 0) ∧
      (∀a,a≠dst→tau.arrs a=sigma.arrs a) ∧
      ((tau.arrs dst).length=(sigma.arrs dst).length) ∧
      (∀x,x∉copyRegs→tau.vars x=sigma.vars x) ∧
      tau.inp=sigma.inp ∧ tau.out=sigma.out := by
  let s1:=sigma.setVar cntReg n
  let s2:=s1.setVar sbReg sourceBase
  let s3:=s2.setVar dbReg targetBase
  have r1:Run B (.assign cntReg cntE) sigma s1 (1+cntE.size):=Run.assign hc
  have r2:Run B (.assign sbReg sbE) s1 s2 (1+sbE.size):=Run.assign hs
  have r3:Run B (.assign dbReg dbE) s2 s3 (1+dbE.size):=Run.assign hd
  obtain ⟨tau,hr,hcopy,hout,harr,hlen,hvars,hi,ho⟩:=
    segCopy_run (src:=src) (dst:=dst) (idx:=idxReg) (cnt:=cntReg) (sb:=sbReg) (db:=dbReg)
      hsd (by decide) (by decide) (by decide) (B:=B) (n:=n) (sourceBase:=sourceBase)
      (targetBase:=targetBase) s3 hn (by simp [s3,s2,s1,cntReg,sbReg,dbReg])
      (by simp [s3,s2,s1,cntReg,sbReg,dbReg]) (by simp [s3])
      hsourceB htargetB (by simpa [s3,s2,s1] using hfitSource)
      (by simpa [s3,s2,s1] using hfitTarget) (by simpa [s3,s2,s1] using hword)
  refine ⟨tau,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact ((r1.seq (r2.seq (r3.seq hr))).mono (by omega))
  · simpa [s3,s2,s1] using hcopy
  · simpa [s3,s2,s1] using hout
  · intro a ha;rw [harr a ha];simp [s3,s2,s1]
  · rw [hlen];simp [s3,s2,s1]
  · intro x hx
    have h1 : x≠idxReg := fun h=>hx (by simp [copyRegs,h])
    have h2 : x≠cntReg := fun h=>hx (by simp [copyRegs,h])
    have h3 : x≠sbReg := fun h=>hx (by simp [copyRegs,h])
    have h4 : x≠dbReg := fun h=>hx (by simp [copyRegs,h])
    rw [hvars x h1]
    simp [s3,s2,s1,h2,h3,h4,Ne.symm h2,Ne.symm h3,Ne.symm h4]
  · simpa [s3,s2,s1] using hi
  · simpa [s3,s2,s1] using ho

end Mathproof.Problem18PairBoundaryCopy20261004
end

-- Module 1593/1686: Mathproof.Meta.Problem18PairBoundaryStage20261004
section
/-!
# Pair boundary: one tensor stage up to the end of the cyclic sweep

`stageController` is the P36 routed boundary controller with its terminal
decision removed: modulus transport, sorted gather, ordinary/unitary Gram,
native copy, ABI installation and the full runtime-dimension sweep. Its result
is the semantic sweep invariant `State`, i.e. the native bank holds the Gram,
the final sweep vector and the final sweep polynomial.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 200000

namespace Mathproof.Problem18PairBoundaryStage20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18OrthogonalAssembly
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001
open Problem18ClaudeIMPSlots20261001 Problem18IMPMatrixMemory20261001
open Problem18TensorSorting20261001
open Mathproof.Problem18P36BoundaryRoutedController20261003

noncomputable def sweepTail : Com :=
  .seq (.seq copyGram configureCore) Problem18P36BoundarySweep20261002.program

noncomputable def stageController : Com :=
  .seq modulusCopy <| .seq boundaryGather <| .seq gramLayoutSetup <|
  .seq gramProgram <| .seq nativeCopySetup sweepTail

variable {K : Type} [Field K] [Fintype K] [BEq K] [LawfulBEq K] [DecidableEq K]

/-- The sorted, oriented Gram matrix the stage computes. -/
noncomputable def stageGram (u : Bool) (q : Nat) {a b c : Nat} (A : RectTensor a b c K)
    (h : (shape (sortOrder a b c) a b c).1=1) :
    Matrix (Fin (boundaryWidth a b c)) (Fin (boundaryWidth a b c)) K :=
  Problem18IMPBoundaryDispatchAdapter20261002.boundaryGram u q
    (Problem18IMPBoundaryOrientationAdapter20261002.sortedBoundaryTensor
      (sortOrder a b c) A h)

theorem sweepTail_run (F : FieldPresentation K) {B n sourceBase : Nat}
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
    (htarget : sigma.vars nativeBase=F.e+1+Problem18IMPBoundaryCyclicLayout20261002.matrix n*F.e)
    (hsourceB : sourceBase+n*n*F.e<B)
    (htargetB : F.e+1+Problem18IMPBoundaryCyclicLayout20261002.matrix n*F.e+n*n*F.e<B)
    (hfitSource : sourceBase+n*n*F.e≤(sigma.arrs workBank).length)
    (hmod : sigma.vars canonical.modBase=0)
    (hlen : (sigma.arrs canonical.mem).length=F.e+1+Problem18IMPBoundaryCyclicLayout20261002.slots n*F.e)
    (hword : ∀k<n*n*F.e,(sigma.arrs workBank).getD (sourceBase+k) 0<B)
    (hprime : ∀k<n*n*F.e,(sigma.arrs workBank).getD (sourceBase+k) 0<F.p)
    (hmat : Problem18IMPMatrixMemory20261001.matrix F (externalState sigma)
      sourceBase n n=S)
    (hb : Problem18IMPBoundarySweepStep20261002.WordBounds B n F.e) :
    ∃tau,Run B sweepTail sigma tau
        (20*(n*n*F.e)+12+Problem18P36BoundarySweep20261002.cost F n) ∧
      Problem18IMPBoundarySweepState20261002.State F B S n tau ∧
      tau.inp=sigma.inp ∧ tau.out=sigma.out := by
  obtain ⟨rho,hr,hcore,hi,ho⟩:=copyGram_to_core F sigma hS hv hn hcountB hworkspace hcols
    hcount hsource htarget hsourceB htargetB hfitSource hmod hlen hword hprime hmat
  obtain ⟨tau,ht,hstate,hti,hto⟩:=
    Problem18P36BoundarySweep20261002.program_run F hcore hb
  exact ⟨tau,by simpa [sweepTail] using hr.seq ht,hstate,hti.trans hi,hto.trans ho⟩

theorem stage_reassociate {B k l : Nat} {sigma theta tau : Env}
    (h : Run B
      (.seq (.seq modulusCopy (.seq boundaryGather gramLayoutSetup)) gramProgram)
      sigma theta k)
    (h' : Run B (.seq nativeCopySetup sweepTail) theta tau l) :
    Run B stageController sigma tau (k+l) := by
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
          convert hb using 1 <;> (try simp only [stageController]) <;> omega

noncomputable def stageCost (F : FieldPresentation K) (q a b c : Nat) : Nat :=
  boundaryGramCost F q a b c+
    (10000+(20*(boundaryWidth a b c*boundaryWidth a b c*F.e)+12+
      Problem18P36BoundarySweep20261002.cost F (boundaryWidth a b c)))

/-- One complete tensor stage ends in the semantic sweep invariant for the
sorted oriented Gram matrix. -/
theorem stageController_run (F : FieldPresentation K)
    {B a b c : Nat} {u : Bool} {q : Nat} {A : RectTensor a b c K}
    (sigma : Env) (h : BoundaryInput F B a b c u q A sigma) :
    ∃tau t, t ≤ stageCost F q a b c ∧
      Run B stageController sigma tau t ∧
      Problem18IMPBoundarySweepState20261002.State F B
        (stageGram u q A h.first) (boundaryWidth a b c) tau ∧
      (∀j<(tau.arrs workBank).length,(tau.arrs workBank).getD j 0<F.p) ∧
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
      stageGram u q A h.first := by
    simpa [zeta,nativeSetupState,externalState,stageGram] using htheta.gram
  obtain ⟨tau,htail,hstate,hi,ho⟩:=
    sweepTail_run F zeta hzslots hzvalid h.width_word
      (by simpa [n,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
        h.square_cells_word) hworkspace hcols
      (by simp [zeta,nativeSetupState,copyCount,externalBase,nativeBase,n])
      (by simp [zeta,nativeSetupState,copyCount,externalBase,nativeBase,d,n])
      (by simp [zeta,nativeSetupState,copyCount,externalBase,nativeBase,n])
      h.source_segment_word h.native_segment_word hfitSource hmod hlen
      hword hprime hmat h.boundary_words
  have hpair : Run B (.seq nativeCopySetup sweepTail) theta tau
      (10000+(20*(n*n*F.e)+12+
        Problem18P36BoundarySweep20261002.cost F n)) := by
    exact (hnativeSetup.seq htail).mono (by omega)
  have hworkTail : tau.arrs workBank=theta.arrs workBank := by
    have h1:=(run_frame hpair).2.1 workBank (by decide)
    exact h1
  have hworkTheta : ∀j<(theta.arrs workBank).length,(theta.arrs workBank).getD j 0<F.p := by
    intro j hj
    have hc:=htheta.externalValid.coefficients j (by simpa [externalState,bankSwap] using hj)
    simpa [externalState,bankSwap] using hc
  refine ⟨tau,gramCost+
      (10000+(20*(n*n*F.e)+12+
        Problem18P36BoundarySweep20261002.cost F n)),?_,?_,hstate,
      (by rw [hworkTail];exact hworkTheta),
      hi.trans htheta.input,ho.trans htheta.output⟩
  · exact Nat.add_le_add_right hgramle _
  · exact stage_reassociate hgramrun hpair

def targetBank : String := "P18.pairBoundary.targetBank"
def pairBank : String := "P18.pairBoundary.pairBank"

/-- Registers that the stage never assigns. -/
def stageProtected : List String :=
  ["u","q",canonical.e,canonical.p,canonical.modBase,
   Problem18IMPTensorGather20261002.cols,Problem18IMPTensorGather20261002.rows,
   Problem18IMPTensorGather20261002.base,Problem18IMPTensorGather20261002.degree,
   Problem18IMPTensorGather20261002.strideK,Problem18IMPTensorGather20261002.strideI,
   Problem18IMPTensorGather20261002.strideJ,Problem18IMPTensorGather20261002.total,
   Problem18P36LargeCovariantController20261003.dimC]

theorem stage_protected : ∀x∈stageProtected,x∉scalarWrites stageController := by
  decide

theorem stage_arrays : ∀a∈[tensorBank,targetBank,pairBank],a∉arrayWrites stageController := by
  decide

end Mathproof.Problem18PairBoundaryStage20261004
end

-- Module 1594/1686: Mathproof.Meta.Problem18PairBoundaryTransfer20261004
section
/-!
# Pair boundary: transporting native-bank invariants across frame-preserving code
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mathproof.Problem18PairBoundaryTransfer20261004

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930
open Problem18IMPFieldLayout20261001 Problem18IMPFieldPrimitives20261001
open Problem18ClaudeIMPSlots20261001

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

/-- The native memory agrees except possibly at one address `j` lying strictly
between the modulus and the slot workspace. -/
structure MemAgree (W : String) (j : Nat) (σ τ : Env) : Prop where
  length : (τ.arrs canonical.mem).length=(σ.arrs canonical.mem).length
  other : ∀k,k≠j→(τ.arrs canonical.mem).getD k 0=(σ.arrs canonical.mem).getD k 0
  below : j<σ.vars W
  above : σ.vars canonical.modBase+F.e≤j
  scratch_length : (τ.arrs canonical.scratch).length=(σ.arrs canonical.scratch).length
  e : τ.vars canonical.e=σ.vars canonical.e
  p : τ.vars canonical.p=σ.vars canonical.p
  modBase : τ.vars canonical.modBase=σ.vars canonical.modBase
  exp : τ.vars canonical.exp=σ.vars canonical.exp
  ws : τ.vars W=σ.vars W

theorem MemAgree.slice {W : String} {j : Nat} {σ τ : Env} (h : MemAgree F W j σ τ)
    (base : Nat) (hb : σ.vars W≤base) :
    Problem18IMPFieldPresentation20261001.slice F τ canonical base=
      Problem18IMPFieldPresentation20261001.slice F σ canonical base := by
  funext i
  unfold Problem18IMPFieldPresentation20261001.slice
  exact h.other _ (by have:=h.below;omega)

theorem MemAgree.val {W : String} {j : Nat} {σ τ : Env} (h : MemAgree F W j σ τ) (s : Nat) :
    val F canonical W τ s=val F canonical W σ s := by
  unfold Problem18ClaudeIMPSlots20261001.val
  rw [h.ws,h.slice F _ (by omega)]

theorem MemAgree.slots {W : String} {j S B : Nat} {σ τ : Env} (h : MemAgree F W j σ τ)
    (hs : Slots F canonical W S B σ) : Slots F canonical W S B τ := by
  have hbase : Base F canonical B τ := {
    names:=hs.base.names
    degree:=h.e.trans hs.base.degree
    prime:=h.p.trans hs.base.prime
    arithmetic_word:=hs.base.arithmetic_word
    inverse_word:=hs.base.inverse_word
    memory_word:=by rw [h.length];exact hs.base.memory_word
    scratch_word:=by rw [h.scratch_length];exact hs.base.scratch_word
    scratch_fit:=by rw [h.scratch_length];exact hs.base.scratch_fit
    modulus_fit:=by rw [h.modBase,h.length];exact hs.base.modulus_fit
    modulus_value:=by
      intro i
      rw [h.modBase,h.other _ (by have:=h.above;have:=i.isLt;omega)]
      exact hs.base.modulus_value i
    exp_word:=by rw [h.exp];exact hs.base.exp_word
    priv:=hs.base.priv }
  refine ⟨hbase,hs.ws_reg,?_,?_,?_,hs.slots_word⟩
  · rw [h.ws,h.length];exact hs.fit
  · rw [h.modBase,h.ws];exact hs.modulus_apart
  · intro s hss
    rw [h.ws,h.slice F _ (by omega)]
    exact hs.canon s hss

/-- Every word of an exactly allocated native bank is a canonical digit, once the
single gap word `e` is known to be canonical. -/
theorem validMemory_of_slots {W : String} {S B : Nat} {σ : Env}
    (hs : Slots F canonical W S B σ)
    (hW : σ.vars W=F.e+1) (hmod : σ.vars canonical.modBase=0)
    (hlen : (σ.arrs canonical.mem).length=F.e+1+S*F.e)
    (hgap : (σ.arrs canonical.mem).getD F.e 0<F.p)
    (hscratch : 5*F.e≤(σ.arrs canonical.scratch).length) :
    ValidMemory F B σ := by
  have hp : 0<F.p := lt_of_le_of_lt (Nat.zero_le _) hgap
  refine {
    degree:=hs.base.degree
    prime:=hs.base.prime
    arithmetic_word:=hs.base.arithmetic_word
    inverse_word:=hs.base.inverse_word
    memory_word:=hs.base.memory_word
    scratch_word:=hs.base.scratch_word
    scratch_fit:=hscratch
    modulus_fit:=by rw [hmod,hlen];omega
    modulus_value:=by
      intro i
      unfold Problem18IMPFieldMultiplication20261001.sourceCoeff
      simpa [hmod] using hs.base.modulus_value i
    coefficients:=?_ }
  intro j hj
  by_cases hjm : j<F.e
  · have hv:=hs.base.modulus_value ⟨j,hjm⟩
    rw [hmod,Nat.zero_add] at hv
    rw [hv]
    have := (F.modulus ⟨j,hjm⟩).isLt
    exact this
  · by_cases hje : j=F.e
    · subst j;exact hgap
    · have he0 : 0<F.e := by
        rcases Nat.eq_zero_or_pos F.e with h0|h0
        · rw [hlen,h0] at hj;simp at hj;omega
        · exact h0
      have hk : F.e+1≤j := by omega
      let s:=(j-(F.e+1))/F.e
      let i:=(j-(F.e+1))%F.e
      have hjs : j=F.e+1+s*F.e+i := by
        have:=Nat.div_add_mod (j-(F.e+1)) F.e
        dsimp [s,i];rw [Nat.mul_comm];omega
      have hi : i<F.e := Nat.mod_lt _ he0
      have hsS : s<S := by
        by_contra hc
        have : S*F.e ≤ s*F.e := Nat.mul_le_mul_right _ (by omega)
        omega
      have hc:=hs.canon s hsS ⟨i,hi⟩
      unfold Problem18IMPFieldPresentation20261001.slice at hc
      rw [hW] at hc
      rw [hjs];exact hc

end Mathproof.Problem18PairBoundaryTransfer20261004
end

-- Module 1595/1686: Mathproof.Meta.Problem18IMPMatrixInverseBypass20261002
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18IMPMatrixInverseBypass20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeFieldMacrosInstancePow20261001 Problem18ClaudeIMPSlots20261001
open Problem18ClaudeIMPReduce20261001 Problem18ClaudeIMPAxpy20261001
open Problem18ClaudeIMPPivot20261001
open Problem18IMPConcreteElimination20261001
open Problem18Elimination20260929 Problem18ArrayElimination20260929
open Problem18EliminationCoordinates20260929

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  (F : FieldPresentation K)

/-- Every use of a materialized inverse can instead solve for coordinates in
the column basis. The literal Gaussian program returns the unique basis
coordinates with its implementation-derived polynomial bound, including
dimension zero. -/
theorem basis_coordinates_run (q : RNames) (hq : q.Valid canonical)
    {B Sn n : Nat} {σ : Env} (hS : Slots F canonical q.WS Sn B σ)
    (b : Module.Basis (Fin n) K (Fin n→K)) (x : Fin n→K)
    (hN : σ.vars q.N=n+n) (hn : σ.vars q.n=n) (hc : σ.vars q.c=n)
    (hfit : rowStart (n+n) n≤Sn) (hz : val F canonical q.WS σ 0=0) (hnB:n<B)
    (hrows : restRows (val F canonical q.WS σ) (n+n) n 0=
      (rows (fun j=>b j)).map read)
    (hx : rowVec (val F canonical q.WS σ) 5 (n+n)=
      read (query (m:=n) x)) :
    ∃τ,Run B (reduceProgram q) σ τ
        (1200*Problem18IMPConcreteEliminationBounds20261001.macroBudget F*
          (n+n+1)*(n+1)^2) ∧
      Slots F canonical q.WS Sn B τ ∧
      (∀j:Fin n,val F canonical q.WS τ (5+(n+j.val))=-b.repr x j) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨τ,hr,hτ,hv,hmem,hvars,harr,hi,ho⟩:=
    Problem18IMPCoordinates20261001.coordinates_framed_polynomial F q hq hS
      (fun j=>b j) x hN hn hc hfit hz hnB hrows hx
  refine ⟨τ,hr,hτ,?_,hi,ho⟩
  intro j
  rw [hv j]
  congr 1
  exact congrFun (coordinates_eq_basis_repr b x) j

end Mathproof.Problem18IMPMatrixInverseBypass20261002
end

-- Module 1596/1686: Mathproof.Meta.Problem18IMPBoundaryCharacteristicBypass20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
namespace Mathproof.Problem18IMPBoundaryCharacteristicBypass20261002
open Matrix Polynomial CompPoly
open Problem18CyclicBoundaryRecognizer20261002

variable {K : Type} [Field K] [Fintype K] [BEq K] [LawfulBEq K] [DecidableEq K]

theorem accepted_candidates_equal_iff
    {n : Nat} (A C : Matrix (Fin n) (Fin n) K)
    (hA : guardedRegularCheck A=true) (hC : guardedRegularCheck C=true) :
    candidatePolynomial A=candidatePolynomial C ↔
      Problem18BoundaryBooleanChecks20260930.matrixCharacteristic A=
        Problem18BoundaryBooleanChecks20260930.matrixCharacteristic C := by
  rw [accepted_characteristic A hA,accepted_characteristic C hC]

end Mathproof.Problem18IMPBoundaryCharacteristicBypass20261002
end

-- Module 1597/1686: Mathproof.Meta.Problem18P33MatrixClosure20261003
section
/-!
# Problem 18, package 33: the matrix half

This deliberately bloated facade freezes the concrete matrix programs already
used by the Problem 18 branches. It does not introduce an implementation
callback. The exported aliases below retain the full memory, frame, semantic,
and cost conclusions of the audited suppliers.

The characteristic-polynomial consumer does not need a general-purpose native
characteristic-polynomial implementation: the guarded recognizer computes the
annihilator of a verified cyclic vector and proves that it is the characteristic
polynomial on every accepted input. Likewise, callers needing an inverse use
the certified coordinate solver rather than materialising an inverse matrix.
-/

set_option backward.isDefEq.respectTransparency false

namespace Mathproof.Problem18P33MatrixClosure20261003

open Matrix
open Lax13Proofs.Imp
open Problem18AllFormatRoot20260930
open Problem18IMPFieldLayout20261001
open Problem18ClaudeIMPReduce20261001
open Problem18IMPConcreteElimination20261001

/-! ## Literal programs -/

/-- The exact static multiplication program certified below. -/
noncomputable def productProgram : Com :=
  Problem18IMPMatrixProductLoop20261001.routine

/-- The exact static row-major transpose program certified below. -/
def transposeProgram : Com :=
  Problem18IMPMatrixTranspose20261001.routine

/-- The exact static all-rank column-compression/rank program. -/
noncomputable def rankProgram (q : Problem18ClaudeIMPAxpy20261001.RNames) (cn : Problem18ClaudeIMPCompress20261001.CNames) : Com :=
  Problem18IMPConcreteElimination20261001.compressProgram q cn

/-- The exact static flattened-matrix span-membership program. -/
noncomputable def spanProgram (q : Problem18ClaudeIMPAxpy20261001.RNames) (z k : String) : Com :=
  Problem18IMPSpanMembership20261001.program q z k

/-- The exact static augmented Gaussian program used for coordinates, kernel
witnesses, and the inverse-by-coordinate replacement. -/
noncomputable def coordinateProgram (q : Problem18ClaudeIMPAxpy20261001.RNames) : Com :=
  Problem18IMPConcreteElimination20261001.reduceProgram q

/-! ## Semantic algorithms independent of the storage ABI -/

noncomputable def gram_correct :=
  @Problem18CountedMatrixProducts20261001.gram_correct

noncomputable def accepted_characteristic :=
  @Problem18CyclicBoundaryRecognizer20261002.accepted_characteristic

/-! ## Exact machine certificates

These aliases intentionally preserve the suppliers' complete types. Thus the
empty-dimension cases, singular/all-rank cases, storage hypotheses, preservation
conclusions, and explicit polynomial instruction bounds remain visible without
restating or weakening them here.
-/

noncomputable def product_machine_run :=
  @Problem18IMPMatrixProduct20261001.routine_run

noncomputable def product_machine_memory_frame :=
  @Problem18IMPMatrixProductFrame20261001.routine_memory_frame

noncomputable def transpose_machine_run :=
  @Problem18IMPMatrixTranspose20261001.transpose_run

noncomputable def rank_machine_run :=
  @Problem18IMPConcreteElimination20261001.matrix_rank_run

noncomputable def rank_machine_polynomial :=
  @Problem18IMPConcreteEliminationBounds20261001.matrix_rank_run_polynomial

noncomputable def span_machine_run :=
  @Problem18IMPSpanMembership20261001.matrixSpanCheck_run

noncomputable def span_machine_polynomial :=
  @Problem18IMPConcreteEliminationBounds20261001.matrix_span_run_polynomial

noncomputable def coordinates_machine_run :=
  @Problem18IMPCoordinates20261001.coordinates_run

noncomputable def kernel_witness_machine_run :=
  @Problem18IMPCoordinates20261001.kernel_trial_run

noncomputable def coordinates_machine_framed_polynomial :=
  @Problem18IMPCoordinates20261001.coordinates_framed_polynomial

noncomputable def inverse_by_coordinates_machine_run :=
  @Problem18IMPMatrixInverseBypass20261002.basis_coordinates_run

noncomputable def characteristic_machine_run :=
  @Problem18IMPBoundaryNativeRecognizer20261002.program_run

/-! ## Frozen package -/

/-- A concrete inventory of the static programs. The equality fields let
callers rewrite to the exact audited program before applying the certificates. -/
structure Package where
  product : Com
  transpose : Com
  rank : Problem18ClaudeIMPAxpy20261001.RNames → Problem18ClaudeIMPCompress20261001.CNames → Com
  span : Problem18ClaudeIMPAxpy20261001.RNames → String → String → Com
  coordinates : Problem18ClaudeIMPAxpy20261001.RNames → Com
  product_eq : product = Problem18IMPMatrixProductLoop20261001.routine
  transpose_eq : transpose = Problem18IMPMatrixTranspose20261001.routine
  rank_eq : rank = fun q cn => Problem18IMPConcreteElimination20261001.compressProgram q cn
  span_eq : span = fun q z k => Problem18IMPSpanMembership20261001.program q z k
  coordinates_eq : coordinates = fun q => Problem18IMPConcreteElimination20261001.reduceProgram q

/-- The package contains only literal existing programs; no oracle, callback,
or assumed arithmetic implementation occurs in its construction. -/
noncomputable def package : Package where
  product := productProgram
  transpose := transposeProgram
  rank := rankProgram
  span := spanProgram
  coordinates := coordinateProgram
  product_eq := rfl
  transpose_eq := rfl
  rank_eq := rfl
  span_eq := rfl
  coordinates_eq := rfl

end Mathproof.Problem18P33MatrixClosure20261003
end

-- Module 1598/1686: Mathproof.Meta.Problem18IMPPolynomialGCDCallBounds20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
namespace Mathproof.Problem18IMPPolynomialGCDCallBounds20261002
open Lax13Proofs.Imp
open Problem18AllFormatRoot20260930 Problem18IMPConcreteEliminationBounds20261001
open Problem18ClaudeIMPCopy20261001 Problem18ClaudeFieldMacrosInstancePow20261001
open Problem18ClaudePolyExprCom20261001 Problem18IMPPolynomialGCDBounds20261002
open Problem18IMPBoundaryGCDCall20261002
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem caller_cost_le (N : Nat) : cost F N ≤ 200000*macroBudget F*(N+1)^3 := by
  have hg:=gcd_budget_le F q N
  have hrest : loadCost F N+2+copyCost (fieldMacros F) (.var outReg) firstExpr N ≤
      10000*macroBudget F*(N+1) := by
    simp only [loadCost,copy_cost_formula,constCostE,firstExpr,secondExpr,
      Problem18ClaudeIMPAxpy20261001.plus,Expr.size,macroBudget]
    ring_nf
    omega
  have hp : N+1 ≤ (N+1)^3 := by nlinarith only [Nat.zero_le (N^3),Nat.zero_le (N^2)]
  have hh:=Nat.mul_le_mul_left (10000*macroBudget F) hp
  unfold cost
  nlinarith only [hg,hrest,hh,Nat.zero_le (macroBudget F*(N+1)^3)]

end Mathproof.Problem18IMPPolynomialGCDCallBounds20261002
end

-- Module 1599/1686: Mathproof.Meta.Problem18IMPPolynomialMultiplyBounds20261002
section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace Mathproof.Problem18IMPPolynomialMultiplyBounds20261002
open Lax13Proofs.Imp
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPConcreteEliminationBounds20261001
open Problem18ClaudeCodeCongruenceToeplitz20261002
open Problem18IMPPolynomialProductCall20261002
open Problem18ClaudeIMPToeplitzBank20261002
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

/-- The actual rectangular product cost is quadratic in coefficient capacity. -/
theorem matrix_cost_le (N : Nat) :
    Problem18IMPMatrixProductLoop20261001.cost F.e 1 N (3*N) ≤
      1000*macroBudget F*(N+1)^2 := by
  let W:=macroBudget F
  have hW : 1 ≤ W := by dsimp [W];unfold macroBudget;omega
  have hA : 38+10000*(F.e+1)^2+2000*(F.e+1) ≤ 40*W := by
    dsimp [W];unfold macroBudget;omega
  have hB : 2000*(F.e+1)+110 ≤ 111*W := by
    dsimp [W];unfold macroBudget;omega
  have hA' := Nat.mul_le_mul_right N hA
  have hinner : (38+10000*(F.e+1)^2+2000*(F.e+1))*N+2000*(F.e+1)+110 ≤
      151*W*(N+1) := by
    calc
      _ ≤ 40*W*N+111*W := Nat.add_le_add hA' hB
      _ ≤ _ := by nlinarith only [Nat.zero_le (W*N)]
  have hp := Nat.mul_le_mul (show 3*N ≤ 3*(N+1) by omega) hinner
  have hunit : 1 ≤ W*(N+1)^2 := Nat.mul_le_mul hW (Nat.one_le_pow _ _ (by omega))
  unfold Problem18IMPMatrixProductLoop20261001.cost
  change 1*(3*N)*((38+10000*(F.e+1)^2+2000*(F.e+1))*N+2000*(F.e+1)+110)+150 ≤ 1000*W*(N+1)^2
  nlinarith only [hp,hunit]

/-- Implementation-derived polynomial ceiling for the complete scalar product. -/
theorem multiply_budget_le (N : Nat) :
    Problem18IMPPolynomialMultiply20261002.budget F N ≤
      3000*macroBudget F*(N+1)^2 := by
  have ht:=toeplitzCost_le F N
  have hm:=matrix_cost_le F N
  have hc:=rcopyCost_le F (.var tw.pS) (.var outputReg) (by decide) (by decide) N
  have hW : 1 ≤ macroBudget F := by unfold macroBudget;omega
  have hN : N+1 ≤ (N+1)^2 := by nlinarith
  have hmul:=Nat.mul_le_mul_left (200*macroBudget F) hN
  have hunit : 1 ≤ macroBudget F*(N+1)^2 := Nat.mul_le_mul hW (Nat.one_le_pow _ _ (by omega))
  unfold Problem18IMPPolynomialMultiply20261002.budget
    Problem18IMPPolynomialMultiplyAscending20261002.budget
  nlinarith only [ht,hm,hc,hmul,hunit]

end Mathproof.Problem18IMPPolynomialMultiplyBounds20261002
end

-- Module 1600/1686: Mathproof.Meta.Problem18CountedBoundaryDegreeTests20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18CountedBoundaryDegreeTests20261001
open Matrix Polynomial CompPoly
open Mathproof.Problem18CountedPolynomialArithmetic20261001
open Mathproof.Problem18CountedPolynomialLoops20261001
open Mathproof.Problem18CountedPolynomialDivision20261001
open Mathproof.Problem18CountedBoundaryMatrices20261001
open Mathproof.Problem18ArrayPolynomialEval20260930 (matrix matrix_arrayOf)

open Mathproof.Problem18BinaryPower20260930
variable {K : Type*} [Field K] [BEq K] [LawfulBEq K] [DecidableEq K]

def frobeniusGcd (f : CPolynomial K) (q d : ℕ) : CPolynomial K×ℕ :=
  let e := binaryPower q d
  let r := modularPower f CPolynomial.X e.1
  let s := sub r.1 CPolynomial.X
  let g := Mathproof.Problem18CountedPolynomialLoops20261001.gcd f s.1
  (g.1,e.2+r.2+s.2+g.2)

def frobeniusBudget (n q d : ℕ) := 2*d.size+(d*q.size+2)*modularBudget n+2*(n+1)+(n+1)*remainderBudget n

def zeroCheck {n : ℕ} (M : Matrix (Fin n) (Fin n) K) : Bool×ℕ :=
  let rows := List.ofFn fun i:Fin n => List.ofFn fun j:Fin n => M i j==0
  (rows.all (fun row => row.all id),(rows.map List.length).sum)

def degreeCheck (n : ℕ) (A D : Array K) (f : CPolynomial K) (q d : ℕ) : Bool×ℕ :=
  let g := frobeniusGcd f q d
  let h := divide f g.1
  let H := evaluate n A h.1
  let e := binaryPower q d
  let P := power n D (e.1/2)
  let S := addScalar n P.1 (-1)
  let M := multiply n S.1 H.1
  let Z := zeroCheck (matrix n M.1)
  (Z.1,g.2+h.2+H.2+e.2+P.2+1+S.2+M.2+Z.2)

def divideBudget (n : ℕ) := (n+1)+(n+1)*(3*(n+1)+1)+(n+1)+2

def degreeBudget (n q d : ℕ) := frobeniusBudget n q d+divideBudget n+
  (n+1)*(2*n*n*n+n*n)+2*d.size+(d*q.size+1)*(4*n*n*n)+1+n*n+2*n*n*n+n*n

def allChecks (n : ℕ) (A D : Array K) (f : CPolynomial K) (q : ℕ) : Bool×ℕ :=
  let results := List.ofFn fun i:Fin n => degreeCheck n A D f q (i.val+1)
  (results.all Prod.fst,(results.map Prod.snd).sum)

end Mathproof.Problem18CountedBoundaryDegreeTests20261001
end

-- Module 1601/1686: Mathproof.Meta.Problem18IMPModularPowerProgram20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18IMPModularPowerProgram20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning Lax13Proofs.Compile
open Mathproof.Problem18IMPModularPower20261001
open Mathproof.Problem18IMPModularArithmetic20261001
open Mathproof.Problem18IMPPolynomialCompiler20261001
open Lax51.BinaryWordEncoding Lax51.RamPolytime

def powerFunction : List ℕ → List ℕ
  | [p,a,e] => if p=0 then [0] else [a^e%p]
  | _ => [0]

def finishPower : Com := .ite (.eq (.var "p") (.lit 0))
  (.write (.lit 0)) (.seq modPowRoutine (.write (.var "r")))
def readPower : Com := .seq (.read "p")
  (.seq (.read "a") (.seq (.read "e") finishPower))
def powerProgram : Com := .seq (.read "len")
  (.ite (.eq (.var "len") (.lit 3)) readPower (.write (.lit 0)))
def powerLayout : Layout := ⟨["len","p","a","e","r"],[],32⟩

theorem powerProgram_ok : Com.Ok powerLayout powerProgram := by
  simp [powerLayout,powerProgram,readPower,finishPower,modPowRoutine,powLoop,
    powBody,modExpr,Com.Ok,Cond.Ok,Expr.Ok,condExpr,Expr.mul,Expr.div]

/-- The actual parser and bounded binary loop terminate also on malformed input. -/
theorem powerProgram_run {B n : ℕ} (xs : List ℕ)
    (h3 : 3<B) (hlen : xs.length<B)
    (hvalues : ∀v∈xs,v<B) (hsquare : ∀v∈xs,v*v≤B)
    (hsize : ∀v∈xs,v.size≤n) :
    ∃ τ,Run B powerProgram (initEnv (fun _ => 0) (xs.length::xs)) τ (100*n+100) ∧
      τ.out=powerFunction xs := by
  let σ := initEnv (fun _ => 0) (xs.length::xs)
  let σ₁ : Env := {σ.setVar "len" xs.length with inp:=xs}
  have hr : Run B (.read "len") σ σ₁ 1 := Run.read rfl
  by_cases hl : xs.length=3
  · obtain ⟨p,a,e,rfl⟩ := List.length_eq_three.mp hl
    let σ₂ : Env := {σ₁.setVar "p" p with inp:=[a,e]}
    let σ₃ : Env := {σ₂.setVar "a" a with inp:=[e]}
    let σ₄ : Env := {σ₃.setVar "e" e with inp:=[]}
    have h₂ : Run B (.read "p") σ₁ σ₂ 1 := Run.read rfl
    have h₃ : Run B (.read "a") σ₂ σ₃ 1 := Run.read rfl
    have h₄ : Run B (.read "e") σ₃ σ₄ 1 := Run.read rfl
    have hpB : p<B := hvalues p (by simp)
    have haB : a<B := hvalues a (by simp)
    have heB : e<B := hvalues e (by simp)
    have hpp : p*p≤B := hsquare p (by simp)
    have hen : e.size≤n := hsize e (by simp)
    have hvp : σ₄.vars "p"=p := by simp [σ₄,σ₃,σ₂]
    have hva : σ₄.vars "a"=a := by simp [σ₄,σ₃]
    have hve : σ₄.vars "e"=e := by simp [σ₄]
    have hout₄ : σ₄.out=[] := rfl
    have hb : (Cond.eq (.var "len") (.lit 3)).evalB B σ₁=some true := by
      simp [σ₁,σ,initEnv,Expr.evalB,Cond.evalB,fit,h3]
    have hf : ∃ τ,Run B finishPower σ₄ τ (84*e.size+40) ∧
        τ.out=powerFunction [p,a,e] := by
      by_cases hp : p=0
      · have htest : (Cond.eq (.var "p") (.lit 0)).evalB B σ₄=some true := by
          simp [evalB_condEq_iff,hvp,hp] <;> omega
        have hw := Run.write (σ:=σ₄) (evalB_lit (by omega : 0<B))
        refine ⟨_,(Run.ite_true htest hw).mono ?_,?_⟩
        · simp [Cond.size,Expr.size] <;> omega
        · simp [powerFunction,hp,hout₄]
      · obtain ⟨τ,ht,ho⟩ := modPowRoutine_run (B:=B) σ₄ (by omega)
          (by simpa only [hvp] using Nat.pos_of_ne_zero hp)
          (by simpa only [hvp] using hpB) (by simpa only [hvp] using hpp)
          (by simpa only [hva] using haB) (by simpa only [hve] using heB)
        rw [hvp,hva,hve] at ho
        have hτr : τ.vars "r"<B := by rw [ho]; exact (Nat.mod_lt _ (Nat.pos_of_ne_zero hp)).trans hpB
        have hτout : τ.out=[] := (ht.out_eq (by simp [Com.NoWrite,modPowRoutine,powLoop,powBody])).trans hout₄
        have hw := Run.write (evalB_var hτr)
        have htest : (Cond.eq (.var "p") (.lit 0)).evalB B σ₄=some false := by
          simp [evalB_condEq_iff,hvp,hp,hpB]; omega
        refine ⟨_,(Run.ite_false htest (ht.seq hw)).mono ?_,?_⟩
        · simp [Cond.size,Expr.size,hve]; omega
        · simp [powerFunction,hp,hτout,ho]
    obtain ⟨τ,ht,ho⟩ := hf
    refine ⟨τ,?_,ho⟩
    have hh := hr.seq (Run.ite_true (d:=.write (.lit 0)) hb (h₂.seq (h₃.seq (h₄.seq ht))))
    exact hh.mono (by simp [Cond.size,Expr.size] <;> omega)
  · have hb : (Cond.eq (.var "len") (.lit 3)).evalB B σ₁=some false := by
      simp [evalB_condEq_iff,σ₁,hlen,h3,hl]
    have hw := Run.write (σ:=σ₁) (evalB_lit (by omega : 0<B))
    refine ⟨_,(hr.seq (Run.ite_false hb hw)).mono ?_,?_⟩
    · simp [Cond.size,Expr.size] <;> omega
    · have hf : powerFunction xs=[0] := by
        cases xs with
        | nil => rfl
        | cons a xs => cases xs with
          | nil => rfl
          | cons b xs => cases xs with
            | nil => rfl
            | cons c xs => cases xs with
              | nil => simp at hl
              | cons d xs => rfl
      simpa [σ₁,σ,initEnv] using hf.symm

/-- A concrete total modular-power function is polynomial-time on word-RAM,
including its parser, zero-modulus branch, and malformed-input branch. -/
theorem powerFunction_ramPolytime : RamPolytime powerFunction := by
  apply ramPolytime_of_bounded_imp powerLayout powerProgram powerFunction
    (2*Polynomial.X+4) (100*Polynomial.X+100) powerProgram_ok
  intro xs
  let n := bitSize xs
  let B := 2^(3*n+5)
  have hpow : 2^(n+1)≤B := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 3<B := by
    have hh : 2^2≤B := Nat.pow_le_pow_right (by omega) (by omega)
    norm_num at hh ⊢
    omega
  have hlen : xs.length<B :=
    (Lax51Proofs.Encoding.length_lt_two_pow_bitSize_add_one xs).trans_le hpow
  have hv : ∀v∈xs,v<B := fun v h =>
    (Lax51Proofs.Encoding.mem_lt_two_pow_bitSize_add_one h).trans_le hpow
  have hs : ∀v∈xs,v*v≤B := by
    intro v h
    have hh := (Lax51Proofs.Encoding.mem_lt_two_pow_bitSize_add_one h).le
    calc v*v≤2^(n+1)*2^(n+1) := Nat.mul_le_mul hh hh
         _=2^((n+1)+(n+1)) := (pow_add _ _ _).symm
         _≤B := Nat.pow_le_pow_right (by omega) (by omega)
  have hz : ∀v∈xs,v.size≤n := by
    intro v h
    have hh := Lax51Proofs.Encoding.bits_length_add_one_le_bitSize_of_mem h
    rw [Nat.size_eq_bits_len] at hh
    omega
  obtain ⟨τ,hr,ho⟩ := powerProgram_run xs h3 hlen hv hs hz
  refine ⟨(fun _ => 0),τ,?_,ho⟩
  convert hr using 1
  · change 2^((2*Polynomial.X+4 : Polynomial ℕ).eval (bitSize xs)+bitSize xs+1)=2^(3*n+5)
    apply congrArg (2^·)
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat]
    dsimp [n]
    omega
  · simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat]
    rfl

end Mathproof.Problem18IMPModularPowerProgram20261001
end

-- Module 1602/1686: Mathproof.Meta.Problem18P33PolynomialClosure20261003
section
/-!
# Problem 18, package 33: polynomial closure

This file is deliberately a broad reuse layer. It freezes the literal programs
already certified in the tree and re-exports their exact execution, frame,
semantic, and cost theorems under one package namespace. No callback arithmetic,
solver, or execution premise is introduced here.
-/

set_option backward.isDefEq.respectTransparency false
set_option linter.defProp false

namespace Mathproof.Problem18P33PolynomialClosure20261003

noncomputable section

open Lax13Proofs.Imp
open Problem18AllFormatRoot20260930
open Problem18IMPFieldLayout20261001

abbrev derivativeProgram : Com :=
  Problem18IMPPolynomialDerivativeController20261002.program
abbrev remainderProgram (q : Problem18ClaudeIMPAxpy20261001.RNames) : Com :=
  Problem18IMPPolynomialRemainderSetup20261001.routine q
abbrev monicProgram (q : Problem18ClaudeIMPAxpy20261001.RNames) : Com :=
  Problem18IMPPolynomialMonicSetup20261001.routine q
abbrev gcdProgram (q : Problem18ClaudeIMPAxpy20261001.RNames)
    (counter : String) : Com :=
  Problem18IMPPolynomialGCD20261001.routine q counter
abbrev exactQuotientProgram (q : Problem18ClaudeIMPAxpy20261001.RNames) : Com :=
  Problem18IMPPolynomialExactQuotient20261002.routine q
abbrev multiplyProgram : Com :=
  Problem18IMPPolynomialMultiply20261002.program
abbrev squarefreeProgram : Com :=
  Problem18IMPPolynomialSquarefree20261002.program
abbrev hornerProgram : Com :=
  Problem18IMPBoundaryHornerController20261002.routine
abbrev modularPowerProgram : Com :=
  Problem18IMPModularPowerProgram20261001.powerProgram

/-! Exact machine certificates and implementation-derived bounds. -/
def derivative_run :=
  @Problem18IMPPolynomialDerivativeComplete20261002.derivative_run
def derivative_budget_le :=
  @Problem18IMPPolynomialDerivativeBounds20261002.derivative_budget_le
def remainder_run_framed :=
  @Problem18IMPPolynomialRemainderSetupFrame20261002.routine_run_framed
def monic_run_framed :=
  @Problem18IMPPolynomialMonicSetupFrame20261002.routine_run_framed
def gcd_run_framed :=
  @Problem18IMPPolynomialGCDFullFrame20261002.routine_run_framed
def gcd_budget_le :=
  @Problem18IMPPolynomialGCDBounds20261002.gcd_budget_le
def gcd_caller_cost_le :=
  @Problem18IMPPolynomialGCDCallBounds20261002.caller_cost_le
def exact_quotient_run :=
  @Problem18IMPPolynomialExactQuotient20261002.routine_run
def multiply_run :=
  @Problem18IMPPolynomialMultiply20261002.multiply_run
def multiply_budget_le :=
  @Problem18IMPPolynomialMultiplyBounds20261002.multiply_budget_le
def squarefree_run :=
  @Problem18IMPPolynomialSquarefreeBounds20261002.squarefree_run_polynomial
def squarefree_cost_le :=
  @Problem18IMPPolynomialSquarefreeBounds20261002.cost_le
def horner_action_run :=
  @Problem18IMPBoundaryHornerController20261002.polynomial_action_run

/-! Characteristic replacement and the actual finite degree-test loop. -/
def characteristic_replacement_correct :=
  @Problem18CyclicBoundaryRecognizer20261002.guardedRegularCheck_correct

def accepted_characteristic :=
  @Problem18CyclicBoundaryRecognizer20261002.accepted_characteristic
def accepted_candidates_equal_iff :=
  @Problem18IMPBoundaryCharacteristicBypass20261002.accepted_candidates_equal_iff
def native_characteristic_squarefree_run :=
  @Problem18IMPBoundaryNativeRecognizer20261002.program_run

/-! Common scalar modular-power machine. -/
def modular_power_run :=
  @Problem18IMPModularPowerProgram20261001.powerProgram_run
def modular_power_ram_polytime :=
  Problem18IMPModularPowerProgram20261001.powerFunction_ramPolytime

/-- A closed proposition retained inside the package.  Each field below is
instantiated by the exact imported supplier theorem, so the package carries the
machine contracts rather than merely naming the program syntax. -/
structure Certificate where
  contract : Prop
  certified : contract

structure Programs where
  derivative : Com
  remainder : Problem18ClaudeIMPAxpy20261001.RNames → Com
  monic : Problem18ClaudeIMPAxpy20261001.RNames → Com
  gcd : Problem18ClaudeIMPAxpy20261001.RNames → String → Com
  exactQuotient : Problem18ClaudeIMPAxpy20261001.RNames → Com
  multiply : Com
  squarefree : Com
  horner : Com
  modularPower : Com
  derivativeCert : Certificate
  derivativeBoundCert : Certificate
  remainderCert : Certificate
  monicCert : Certificate
  gcdCert : Certificate
  gcdBoundCert : Certificate
  gcdCallerBoundCert : Certificate
  exactQuotientCert : Certificate
  multiplyCert : Certificate
  multiplyBoundCert : Certificate
  squarefreeCert : Certificate
  squarefreeBoundCert : Certificate
  hornerCert : Certificate
  characteristicCert : Certificate
  characteristicBypassCert : Certificate
  nativeRecognizerCert : Certificate
  modularPowerCert : Certificate
  modularPowerPolytimeCert : Certificate
  derivative_eq : derivative = derivativeProgram
  remainder_eq : remainder = remainderProgram
  monic_eq : monic = monicProgram
  gcd_eq : gcd = gcdProgram
  exactQuotient_eq : exactQuotient = exactQuotientProgram
  multiply_eq : multiply = multiplyProgram
  squarefree_eq : squarefree = squarefreeProgram
  horner_eq : horner = hornerProgram
  modularPower_eq : modularPower = modularPowerProgram

def programs : Programs where
  derivative := derivativeProgram
  remainder := remainderProgram
  monic := monicProgram
  gcd := gcdProgram
  exactQuotient := exactQuotientProgram
  multiply := multiplyProgram
  squarefree := squarefreeProgram
  horner := hornerProgram
  modularPower := modularPowerProgram
  derivativeCert := ⟨_, @derivative_run⟩
  derivativeBoundCert := ⟨_, @derivative_budget_le⟩
  remainderCert := ⟨_, @remainder_run_framed⟩
  monicCert := ⟨_, @monic_run_framed⟩
  gcdCert := ⟨_, @gcd_run_framed⟩
  gcdBoundCert := ⟨_, @gcd_budget_le⟩
  gcdCallerBoundCert := ⟨_, @gcd_caller_cost_le⟩
  exactQuotientCert := ⟨_, @exact_quotient_run⟩
  multiplyCert := ⟨_, @multiply_run⟩
  multiplyBoundCert := ⟨_, @multiply_budget_le⟩
  squarefreeCert := ⟨_, @squarefree_run⟩
  squarefreeBoundCert := ⟨_, @squarefree_cost_le⟩
  hornerCert := ⟨_, @horner_action_run⟩
  characteristicCert := ⟨_, @characteristic_replacement_correct⟩
  characteristicBypassCert := ⟨_, @accepted_candidates_equal_iff⟩
  nativeRecognizerCert := ⟨_, @native_characteristic_squarefree_run⟩
  modularPowerCert := ⟨_, @modular_power_run⟩
  modularPowerPolytimeCert := ⟨_, @modular_power_ram_polytime⟩
  derivative_eq := rfl
  remainder_eq := rfl
  monic_eq := rfl
  gcd_eq := rfl
  exactQuotient_eq := rfl
  multiply_eq := rfl
  squarefree_eq := rfl
  horner_eq := rfl
  modularPower_eq := rfl

/-- Closed polynomial subpackage of P33. The operation certificates above are
exact aliases of the verified suppliers and the data bundle fixes their literal
program bodies. -/
def P33Polynomial : Prop := Nonempty Programs

theorem complete : P33Polynomial := ⟨programs⟩

end

end Mathproof.Problem18P33PolynomialClosure20261003
end

