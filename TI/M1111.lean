/-
Copyright (c) 2026 David Ganz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported to the module system in 2026. For third-party work see NOTICE.
-/
module
public import TI.M1001
public import TI.M1184

@[expose] public section
set_option linter.all false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 160000

-- Module 1111/1686: Mathproof.Meta.Problem18ConcreteFeasLevelAdapter20261002
section
set_option autoImplicit false
set_option maxHeartbeats 5000000

namespace Mathproof.Problem18ConcreteFeasLevelAdapter20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18ClaudeFieldMacros20261001
open Mathproof.Problem18ClaudeFieldMacrosInstancePow20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ClaudeIMPAxpy20261001
open Mathproof.Problem18ClaudeIMPPivot20261001
open Mathproof.Problem18ClaudeIMPLoad20261001
open Mathproof.Problem18ClaudeIMPLoaded20261001
open Mathproof.Problem18ClaudeIMPCompress20261001
open Mathproof.Problem18ClaudeIMPFeas20261001
open Mathproof.Problem18ClaudeIMPMacaulay20261001
open Mathproof.Problem18ClaudeIMPGeometric20261001
open Mathproof.Problem18ComponentParameters20261001
open Mathproof.Problem18MacaulayAlgorithm20260930
open Mathproof.Problem18GeometricEmptinessAlgorithm20260930
open Mathproof.Problem18DenseMonomialEnumeration20260930
open Mathproof.Problem18ConcreteSolverNames20261002
open Mathproof.Problem18ConcreteFixedLevelRoutine20261002
open Mathproof.Problem18ConcreteClauseSandbox20261002
open Mathproof.Problem18ConcreteFixedReferenceLoader20261002
open Mathproof.Problem18ConcreteFixedLevelAdapter20261002
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def feasCost (P : Config) (F : FieldPresentation K) (n : Nat)
    (gn : GNames) (d R : Nat) : Nat :=
  rawMaterializeCost P d R +
    Mathproof.Problem18ClaudeIMPFeas20261001.feasCost
      (fieldMacros F) names.q gn n d F.e R

theorem feasCost_mono (P : Config) (F : FieldPresentation K) (n : Nat)
    (gn : GNames) (d R R' : Nat) (h : R ≤ R') :
    feasCost P F n gn d R ≤ feasCost P F n gn d R' := by
  unfold feasCost
  have h₁ := rawMaterializeCost_mono P d R R' h
  have h₂ := Mathproof.Problem18ClaudeIMPFeas20261001.feasCost_mono
    (fieldMacros F) names.q gn n d F.e h
  omega

end
end Mathproof.Problem18ConcreteFeasLevelAdapter20261002
end

-- Module 1113/1686: Mathproof.Meta.Problem18ConcreteLevelRoutinesSkeleton20261002
section
set_option autoImplicit false
set_option maxHeartbeats 5000000

namespace Mathproof.Problem18ConcreteLevelRoutinesSkeleton20261002

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ClaudeIMPAxpy20261001
open Mathproof.Problem18ClaudeIMPCompress20261001
open Mathproof.Problem18ClaudeIMPGeometric20261001
open Mathproof.Problem18ClaudeControlLayer20261001
open Mathproof.Problem18CollisionLocus20261001
open Mathproof.Problem18CollisionChild20261001
open Mathproof.Problem18MacaulayAlgorithm20260930
open Mathproof.Problem18ConcreteSolverNames20261002
open Mathproof.Problem18ConcreteClauseSandbox20261002
open Mathproof.Problem18ConcreteFixedLevelRoutine20261002
open Mathproof.Problem18ConcreteFixedLevelAdapter20261002

noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

abbrev cn : CNames := Mathproof.Problem18ConcreteFixedDataLoader20261002.cn
abbrev gn : GNames := Mathproof.Problem18ConcreteFiniteParameterSolver20261002.geoNames

def rowCountBank : String := "P34.controller.rowCount"
def thresholdBank : String := "P34.controller.threshold"
def rawRowsBank : String := "P34.controller.rawRows"

private theorem cn_valid_m1112 : cn.Valid canonical names.q :=
  Mathproof.Problem18ConcreteFixedDataLoader20261002.cn_valid

/-- Three purely syntactic frame facts for the generated fixed program.  They
are separated from the only semantic remaining routine. -/
structure StaticFrames (n : Nat) (memoryCap : Nat → Nat → Nat)
    (hmono : ∀ d R R', R ≤ R' → memoryCap d R ≤ memoryCap d R') : Prop where
  threshold : ∀ d, thresholdBank ∉
    arrayWrites ((controlConfig n memoryCap hmono).program n d)
  rowCount : ∀ d, rowCountBank ∉
    arrayWrites ((controlConfig n memoryCap hmono).program n d)
  rawRows : ∀ d, rawRowsBank ∉
    arrayWrites ((controlConfig n memoryCap hmono).program n d)

/-- The literal child-only semantic contract left after concrete feasibility
and fixed-component assembly. -/
structure Remaining (F : FieldPresentation K) (answer : String)
    (n : Nat) (memoryCap : Nat → Nat → Nat)
    (hmono : ∀ d R R', R ≤ R' → memoryCap d R ≤ memoryCap d R') where
  child : Nat → Com
  childCost : Nat → Nat → Nat
  childCost_mono : ∀ d R R', R ≤ R' → childCost d R ≤ childCost d R'
  child_spec : ∀ (d0 l d B : Nat) (rows : List (DenseInput n d K)) (σ : Env),
    ControllerLoaded (controlConfig n memoryCap hmono) F cn
        rowCountBank thresholdBank rawRowsBank n (l + 1) d rows σ →
      ControlPre F thresholdBank d0 B σ →
      ∃ τ, Run B (child d) σ τ (childCost d rows.length) ∧
        ControllerLoaded (controlConfig n memoryCap hmono) F cn
          rowCountBank thresholdBank rawRowsBank n l (collDeg n d)
          (Problem18CollisionChild20261001.child n d rows).1 τ ∧
        ControlPre F thresholdBank d0 B τ

end
end Mathproof.Problem18ConcreteLevelRoutinesSkeleton20261002
end

-- Module 1116/1686: Mathproof.Meta.Problem18FirstMappedScan20261002
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Indexed first-match scan. Candidates may destroy arbitrary temporary registers;
only the shared invariant is required. Acceptance records the actual list index. -/
set_option autoImplicit false
namespace Mathproof.Problem18FirstMappedScan20261002
open Lax13Proofs.Imp Lax13Proofs.Reasoning

def select {α : Type} (p : α → Bool) : Nat → List α → Option (Nat × α)
  | _, [] => none
  | i, a :: as => if p a then some (i,a) else select p (i+1) as

def program {α : Type} (test : α → Com) (flag index : String) : Nat → List α → Com
  | _, [] => .assign flag (.lit 0)
  | i, a :: as => .seq (test a)
      (.ite (.eq (.var flag) (.lit 1)) (.assign index (.lit i))
        (program test flag index (i+1) as))

def cost {α : Type} (testCost : α → Nat) : List α → Nat
  | [] => 2
  | a :: as => testCost a + 6 + cost testCost as

theorem select_find {α : Type} (p : α → Bool) (i : Nat) (as : List α) :
    (select p i as).map Prod.snd = as.find? p := by
  induction as generalizing i with
  | nil => rfl
  | cons a as ih =>
    simp only [select, List.find?_cons]
    split <;> simp_all

theorem select_index {α : Type} (p : α → Bool) (i : Nat) (as : List α)
    (j : Nat) (a : α) (h : select p i as = some (j,a)) :
    ∃ k, j=i+k ∧ as[k]?=some a := by
  induction as generalizing i with
  | nil => simp [select] at h
  | cons x xs ih =>
    simp only [select] at h
    split at h
    · cases h
      exact ⟨0,by omega,rfl⟩
    · obtain ⟨k,hj,hk⟩ := ih (i+1) h
      exact ⟨k+1,by omega,by simpa using hk⟩

theorem run {α : Type} {B : Nat} {test : α → Com} {flag index : String}
    {I : Env → Prop} {p : α → Bool} {testCost : α → Nat}
    (hB : 1<B) (hfi : flag ≠ index)
    (hIset : ∀ σ, I σ → ∀ v, I (σ.setVar index v))
    (hIflag : ∀ σ, I σ → I (σ.setVar flag 0)) :
    ∀ (as : List α) (i : Nat), i+as.length<B →
      (∀ a∈as, ∀ σ, I σ → ∃ τ, Run B (test a) σ τ (testCost a) ∧ I τ ∧
        τ.vars flag=(if p a then 1 else 0)) →
      ∀ σ, I σ → ∃ τ, Run B (program test flag index i as) σ τ (cost testCost as) ∧
        I τ ∧ (match select p i as with
          | none => τ.vars flag=0
          | some (j,_) => τ.vars flag=1 ∧ τ.vars index=j) := by
  intro as
  induction as with
  | nil =>
    intro i hi hC σ hI
    refine ⟨σ.setVar flag 0,Run.assign (evalB_lit (by omega)),hIflag σ hI,?_⟩
    simp [select]
  | cons a as ih =>
    intro i hi hC σ hI
    obtain ⟨ξ,hr,hξ,hflag⟩ := hC a List.mem_cons_self σ hI
    have hflagB : ξ.vars flag<B := by rw [hflag]; split <;> omega
    have hcond := evalB_condEq (evalB_var hflagB) (evalB_lit hB)
    by_cases hp : p a = true
    · have hf : ξ.vars flag=1 := by simpa [hp] using hflag
      have hc : (Cond.eq (.var flag) (.lit 1)).evalB B ξ=some true := by
        rw [hcond,hf]; rfl
      let τ := ξ.setVar index i
      have ha := Run.assign (B:=B) (σ:=ξ) (x:=index) (evalB_lit (n:=i) (by simp only [List.length_cons] at hi; omega))
      refine ⟨τ,?_,hIset ξ hξ i,?_⟩
      · exact (hr.seq (Run.ite_true (d:=program test flag index (i+1) as) hc ha)).mono (by
          simp only [cost,Cond.size,Expr.size]; omega)
      · simp [select,hp,τ,vars_setVar,hfi,hf]
    · have hf : ξ.vars flag=0 := by simpa [hp] using hflag
      have hc : (Cond.eq (.var flag) (.lit 1)).evalB B ξ=some false := by
        rw [hcond,hf]; rfl
      obtain ⟨τ,hrt,hτ,hout⟩ := ih (i+1) (by simp only [List.length_cons] at hi; omega)
        (fun x hx => hC x (List.mem_cons_of_mem a hx)) ξ hξ
      refine ⟨τ,?_,hτ,?_⟩
      · exact (hr.seq (Run.ite_false (c:=.assign index (.lit i)) hc hrt)).mono (by
          simp only [cost,Cond.size,Expr.size]; omega)
      · simpa [select,hp] using hout

end Mathproof.Problem18FirstMappedScan20261002
end

-- Module 1122/1686: Mathproof.Meta.Problem18RecursiveFixedData20261002
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace Mathproof.Problem18RecursiveFixedData20261002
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
      τ.inp=σ.inp ∧ τ.out=σ.out := by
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
    ho4.trans (by simp [σ3, ho2, ho1, σ0])⟩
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

end
end Mathproof.Problem18RecursiveFixedData20261002
end

-- Module 1147/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeSlotPow20261001
section
/-! # The powering macro on slots

`slot_pow`: one call of a `PowSpec` macro on three workspace slots, exponent taken from the register
`r.exp`; `slot_pow_lit`: the same with the exponent first set to a literal.  The proof mirrors
`slot_call` of `Problem18ClaudeIMPSlots20261001` (the `MacroInput` construction is identical), with the
output value `val sa ^ exp`.  Lead module (Claude), 2026-10-02. -/

set_option autoImplicit false

namespace Mathproof.Problem18ClaudeSlotPow20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18IMPFieldAddition20261001
open Mathproof.Problem18IMPFieldPresentation20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeFieldMacros20261001
open Mathproof.Problem18ClaudeIMPSlots20261001

variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K) (r : FieldNames)

/-- **One powering call on three slots**, exponent in `r.exp`. -/
theorem slot_pow {c : Com} {cost : ℕ → ℕ} (hspec : PowSpec F r c cost)
    {WS : String} {S B : ℕ} {σ : Env} (hS : Slots F r WS S B σ)
    (a b o : Expr) {sa sb so : ℕ}
    (ha : a.evalB B σ = some sa) (hb : b.evalB B σ = some sb) (ho : o.evalB B σ = some so)
    (hba : NoVar r.aBase b) (hoa : NoVar r.aBase o) (hob : NoVar r.bBase o)
    (hsa : sa < S) (hsb : sb < S) (hso : so < S) (hne1 : so ≠ sa) (hne2 : so ≠ sb) :
    ∃ τ, Run B (call r (addr r WS a) (addr r WS b) (addr r WS o) c) σ τ
        (15 + a.size + b.size + o.size + cost (σ.vars r.exp)) ∧
      val F r WS τ so = val F r WS σ sa ^ σ.vars r.exp ∧
      CallResult F r WS S B σ τ so := by
  obtain ⟨heA, heB, heO, hpA, hpB, hpO, hmA, hmB, hmO, hxA, hxB, hxO, hAB, hAO, hBO, heC, hpC,
    hmC, hxC⟩ := names_ne r hS.base.names hS.base.priv
  have hws := hS.ws_reg
  have hwsA : WS ≠ r.aBase := by
    intro h; apply hws; rw [h]; simp [regNames, scalarNames]
  have hwsB : WS ≠ r.bBase := by
    intro h; apply hws; rw [h]; simp [regNames, scalarNames]
  have hwsO : WS ≠ r.outBase := by
    intro h; apply hws; rw [h]; simp [regNames, scalarNames]
  have hwsC : WS ∉ clobbered r := fun h => hws (clobbered_reg r WS h)
  set av := σ.vars WS + sa * F.e
  set bv := σ.vars WS + sb * F.e
  set ov := σ.vars WS + so * F.e
  have hA := evalB_addr F r hS ha hsa
  have hnoAb : NoVar r.aBase (addr r WS b) := ⟨hwsA, hba, heA⟩
  have hnoAo : NoVar r.aBase (addr r WS o) := ⟨hwsA, hoa, heA⟩
  have hnoBo : NoVar r.bBase (addr r WS o) := ⟨hwsB, hob, heB⟩
  have hB : (addr r WS b).evalB B (σ.setVar r.aBase av) = some bv := by
    rw [evalB_setVar_noVar _ hnoAb σ]; exact evalB_addr F r hS hb hsb
  have hO : (addr r WS o).evalB B ((σ.setVar r.aBase av).setVar r.bBase bv) = some ov := by
    rw [evalB_setVar_noVar _ hnoBo, evalB_setVar_noVar _ hnoAo σ]; exact evalB_addr F r hS ho hso
  have hw : ∀ x, x ≠ r.aBase → x ≠ r.bBase → x ≠ r.outBase →
      (withArgs r σ av bv ov).vars x = σ.vars x := by
    intro x h1 h2 h3
    simp only [withArgs, vars_setVar, if_neg h1, if_neg h2, if_neg h3]
  have hwA : (withArgs r σ av bv ov).vars r.aBase = av := by
    simp only [withArgs, vars_setVar, if_neg hAO, if_neg hAB, if_true]
  have hwB : (withArgs r σ av bv ov).vars r.bBase = bv := by
    simp only [withArgs, vars_setVar, if_neg hBO, if_true]
  have hwO : (withArgs r σ av bv ov).vars r.outBase = ov := by
    simp only [withArgs, vars_setVar, if_true]
  have hwX : (withArgs r σ av bv ov).vars r.exp = σ.vars r.exp := hw _ hxA hxB hxO
  have hsa' : sa * F.e + F.e ≤ S * F.e := by
    have := Nat.mul_le_mul_right F.e (Nat.succ_le_of_lt hsa); rw [Nat.succ_mul] at this; exact this
  have hsb' : sb * F.e + F.e ≤ S * F.e := by
    have := Nat.mul_le_mul_right F.e (Nat.succ_le_of_lt hsb); rw [Nat.succ_mul] at this; exact this
  have hso' : so * F.e + F.e ≤ S * F.e := by
    have := Nat.mul_le_mul_right F.e (Nat.succ_le_of_lt hso); rw [Nat.succ_mul] at this; exact this
  have hfit := hS.fit
  have hmod : ov + F.e ≤ σ.vars r.modBase ∨ σ.vars r.modBase + F.e + 1 ≤ ov := by
    rcases hS.modulus_apart with h | h
    · right; omega
    · left; omega
  have hin : MacroInput F r B (withArgs r σ av bv ov) := by
    refine ⟨hS.base.names, ?_, ?_, hS.base.arithmetic_word, hS.base.inverse_word,
      hS.base.memory_word, hS.base.scratch_word, hS.base.scratch_fit, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · rw [hw _ heA heB heO]; exact hS.base.degree
    · rw [hw _ hpA hpB hpO]; exact hS.base.prime
    · rw [withArgs_arrs, hw _ hmA hmB hmO]
      exact hS.base.modulus_fit
    · intro i
      rw [withArgs_arrs, hw _ hmA hmB hmO]
      exact hS.base.modulus_value i
    · rw [withArgs_arrs, hwA]; omega
    · rw [withArgs_arrs, hwB]; omega
    · rw [withArgs_arrs, hwO]; omega
    · rw [hwO, hwA]; exact slot_disjoint hne1 _
    · rw [hwO, hwB]; exact slot_disjoint hne2 _
    · rw [hwO, hw _ hmA hmB hmO]; exact hmod
    · rw [hwA, slice_withArgs]; exact hS.canon sa hsa
    · rw [hwB, slice_withArgs]; exact hS.canon sb hsb
    · rw [hw _ hxA hxB hxO]
      exact hS.base.exp_word
  obtain ⟨τ, hrun0, hval, hcan, hfr⟩ := hspec B (withArgs r σ av bv ov) hin
  simp only [hwO, hwA, hwX, slice_withArgs] at hval
  simp only [hwO, slice_withArgs] at hcan
  rw [hwX] at hrun0
  have hrun := call_run r (addr r WS a) (addr r WS b) (addr r WS o) c hA hB hO hrun0
  have hvar : ∀ x, x ∉ clobbered r → x ≠ r.aBase → x ≠ r.bBase → x ≠ r.outBase →
      τ.vars x = σ.vars x := fun x h0 h1 h2 h3 => (hfr.vars x h0).trans (hw x h1 h2 h3)
  have hWS : τ.vars WS = σ.vars WS := hvar WS hwsC hwsA hwsB hwsO
  have hlen : (τ.arrs r.mem).length = (σ.arrs r.mem).length := by
    rw [hfr.mem_length, withArgs_arrs]
  have hcell : ∀ j, j < (σ.arrs r.mem).length → (j < ov ∨ ov + F.e ≤ j) →
      (τ.arrs r.mem).getD j 0 = (σ.arrs r.mem).getD j 0 := by
    intro j hj hsep
    have := hfr.mem_outside j (by rw [withArgs_arrs]; exact hj) (by rw [hwO]; exact hsep)
    rw [withArgs_arrs] at this
    exact this
  have hothers : ∀ s < S, s ≠ so →
      slice F τ r (τ.vars WS + s * F.e) = slice F σ r (σ.vars WS + s * F.e) := by
    intro s hs hne
    have hs' : s * F.e + F.e ≤ S * F.e := by
      have := Nat.mul_le_mul_right F.e (Nat.succ_le_of_lt hs); rw [Nat.succ_mul] at this; exact this
    funext i
    simp only [slice, hWS]
    apply hcell
    · have := i.isLt; omega
    · have := i.isLt
      rcases slot_disjoint hne (σ.vars WS) (e := F.e) with h | h <;> [left; right] <;> omega
  refine ⟨τ, ?_, ?_, ?_⟩
  · have hsz := addr_size r WS a; have hsz2 := addr_size r WS b; have hsz3 := addr_size r WS o
    exact hrun.mono (by omega)
  · unfold val; rw [hWS]; exact hval
  · refine ⟨⟨⟨hS.base.names, ?_, ?_, hS.base.arithmetic_word, hS.base.inverse_word, ?_, ?_, ?_,
      ?_, ?_, ?_, hS.base.priv⟩, hS.ws_reg, ?_, ?_, ?_, hS.slots_word⟩, hothers, hvar, ?_, ?_, ?_⟩
    · rw [hvar _ heC heA heB heO]; exact hS.base.degree
    · rw [hvar _ hpC hpA hpB hpO]
      exact hS.base.prime
    · rw [hlen]; exact hS.base.memory_word
    · rw [hfr.scratch_length, withArgs_arrs]; exact hS.base.scratch_word
    · rw [hfr.scratch_length, withArgs_arrs]; exact hS.base.scratch_fit
    · rw [hlen, hvar _ hmC hmA hmB hmO]
      exact hS.base.modulus_fit
    · intro i
      rw [hvar _ hmC hmA hmB hmO]
      rw [hcell]
      · exact hS.base.modulus_value i
      · have := hS.base.modulus_fit; have := i.isLt; omega
      · have := i.isLt
        rcases hmod with h | h
        · right; omega
        · left; omega
    · rw [hvar _ hxC hxA hxB hxO]
      exact hS.base.exp_word
    · rw [hWS, hlen]; exact hfit
    · rw [hWS, hvar _ hmC hmA hmB hmO]
      exact hS.modulus_apart
    · intro s hs
      by_cases hss : s = so
      · subst hss; rw [hWS]; exact hcan
      · rw [hothers s hs hss]; exact hS.canon s hs
    · intro arr h1 h2; rw [hfr.arrays arr h1 h2, withArgs_arrs]
    · rw [hfr.inp, withArgs_inp]
    · rw [hfr.out, withArgs_out]

/-! ### Setting the exponent register -/

theorem Slots.setExp {WS : String} {S B : ℕ} {σ : Env} (hS : Slots F r WS S B σ) {x : ℕ}
    (hx : x < B) : Slots F r WS S B (σ.setVar r.exp x) := by
  obtain ⟨heA, heB, heO, hpA, hpB, hpO, hmA, hmB, hmO, hxA, hxB, hxO, hAB, hAO, hBO, heC, hpC,
    hmC, hxC⟩ := names_ne r hS.base.names hS.base.priv
  have hnd := hS.base.names.1
  have hex : r.e ≠ r.exp := by
    intro h
    have : [r.e, r.exp].Sublist (scalarNames r) := by
      simp only [scalarNames]
      exact List.Sublist.cons _ (List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.cons _
        (List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.cons_cons _ (List.nil_sublist _)))))))
    have := hnd.sublist this
    simp [h] at this
  have hpx : r.p ≠ r.exp := by
    intro h
    have : [r.p, r.exp].Sublist (scalarNames r) := by
      simp only [scalarNames]
      exact List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.cons _
        (List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.cons_cons _ (List.nil_sublist _)))))))
    have := hnd.sublist this
    simp [h] at this
  have hmx : r.modBase ≠ r.exp := by
    intro h
    have : [r.modBase, r.exp].Sublist (scalarNames r) := by
      simp only [scalarNames]
      exact List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.cons_cons _ (List.Sublist.cons _
        (List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.cons_cons _ (List.nil_sublist _)))))))
    have := hnd.sublist this
    simp [h] at this
  have hwx : WS ≠ r.exp := by
    intro h; apply hS.ws_reg; rw [h]; simp [regNames, scalarNames]
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩, hws, hfit, hmod, hcan, hsw⟩ := hS
  refine ⟨⟨h1, ?_, ?_, h4, h5, h6, h7, h8, ?_, ?_, ?_, h12⟩, hws, ?_, ?_, ?_, hsw⟩ <;>
    simp only [vars_setVar, arrs_setVar, if_neg hex, if_neg hpx, if_neg hmx, if_neg hwx, if_true] <;>
    first | assumption | (intro i; exact h10 i) | (intro s hs; exact hcan s hs)

/-- The powering call with a literal exponent. -/
def powLit (x : ℕ) (a b o : Expr) (WS : String) (c : Com) : Com :=
  .seq (.assign r.exp (.lit x)) (call r (addr r WS a) (addr r WS b) (addr r WS o) c)

/-- **Powering by a literal exponent on slots.**  Argument expressions must not read `r.exp`.
The register frame excludes `r.exp` (which ends holding the exponent). -/
theorem slot_pow_lit {c : Com} {cost : ℕ → ℕ} (hspec : PowSpec F r c cost)
    {WS : String} {S B : ℕ} {σ : Env} (hS : Slots F r WS S B σ) (x : ℕ) (hx : x < B)
    (a b o : Expr) {sa sb so : ℕ}
    (ha : a.evalB B σ = some sa) (hb : b.evalB B σ = some sb) (ho : o.evalB B σ = some so)
    (hxa : NoVar r.exp a) (hxb : NoVar r.exp b) (hxo : NoVar r.exp o)
    (hba : NoVar r.aBase b) (hoa : NoVar r.aBase o) (hob : NoVar r.bBase o)
    (hsa : sa < S) (hsb : sb < S) (hso : so < S) (hne1 : so ≠ sa) (hne2 : so ≠ sb) :
    ∃ τ, Run B (powLit r x a b o WS c) σ τ (17 + a.size + b.size + o.size + cost x) ∧
      val F r WS τ so = val F r WS σ sa ^ x ∧
      Slots F r WS S B τ ∧
      (∀ s < S, s ≠ so → val F r WS τ s = val F r WS σ s) ∧
      (∀ y, y ∉ clobbered r → y ≠ r.aBase → y ≠ r.bBase → y ≠ r.outBase → y ≠ r.exp →
        τ.vars y = σ.vars y) ∧
      (∀ arr, arr ≠ r.mem → arr ≠ r.scratch → τ.arrs arr = σ.arrs arr) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out ∧ τ.vars r.exp = x := by
  have hwx : WS ≠ r.exp := by
    intro h; apply hS.ws_reg; rw [h]; simp [regNames, scalarNames]
  have h1 := Run.assign (B := B) (σ := σ) (x := r.exp) (evalB_lit (n := x) hx)
  have hS' := Slots.setExp F r hS hx
  have hexp : (σ.setVar r.exp x).vars r.exp = x := by simp [vars_setVar]
  obtain ⟨τ, hrun, hval, hres⟩ := slot_pow F r hspec hS' a b o
    (by rw [evalB_setVar_noVar _ hxa]; exact ha) (by rw [evalB_setVar_noVar _ hxb]; exact hb)
    (by rw [evalB_setVar_noVar _ hxo]; exact ho) hba hoa hob hsa hsb hso hne1 hne2
  rw [hexp] at hrun hval
  rw [val_setVar F r hwx.symm] at hval
  obtain ⟨heA, heB, heO, hpA, hpB, hpO, hmA, hmB, hmO, hxA, hxB, hxO, hAB, hAO, hBO, heC, hpC,
    hmC, hxC⟩ := names_ne r hS.base.names hS.base.priv
  refine ⟨τ, ?_, hval, hres.slots, ?_, ?_, hres.arrays, hres.inp, hres.out, ?_⟩
  · have := h1.seq hrun
    exact this.mono (by simp only [Expr.size]; omega)
  · intro s hs hne
    have h := val_setVar F r hwx.symm σ x s
    unfold val at h ⊢
    rw [hres.others s hs hne]
    exact h
  · intro y hy h1' h2' h3' h4'
    rw [hres.vars y hy h1' h2' h3', vars_setVar, if_neg h4']
  · rw [hres.vars r.exp hxC hxA hxB hxO, hexp]

end Mathproof.Problem18ClaudeSlotPow20261001
end

-- Module 1148/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeMonomialCom20261001
section
/-! # Evaluating a monomial on the coordinate slots

`monoCom M WS ms a` computes `∏ i, x_i ^ a_i` for a static exponent vector `a : Fin n → ℕ`, the
coordinates being in slots `ms.X + i`: the accumulator starts as the constant `1` (slot `ms.ONE`),
and each step powers one coordinate into the temporary slot `ms.T` and multiplies into the other
accumulator (`ms.A0`/`ms.A1` alternate).  Static code; cost `monoCost`.  Lead module (Claude),
2026-10-02. -/

set_option autoImplicit false

namespace Mathproof.Problem18ClaudeMonomialCom20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18IMPFieldPresentation20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeFieldMacros20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ClaudeSlotPow20261001

variable {K : Type} [Field K] [Fintype K] {F : FieldPresentation K} {r : FieldNames}
  (M : FieldMacros F r)

/-- The slots of the monomial routine. -/
structure MonoSlots where
  X : ℕ
  A0 : ℕ
  A1 : ℕ
  T : ℕ
  ONE : ℕ

/-- The accumulator of parity `b`. -/
def MonoSlots.acc (ms : MonoSlots) (b : Bool) : ℕ := if b then ms.A1 else ms.A0

/-- Distinctness and fit of the slots for `n` coordinates in a workspace of size `S`. -/
structure MonoSlots.Valid (ms : MonoSlots) (n S : ℕ) : Prop where
  fit : ms.X + n ≤ S
  a0 : ms.A0 < S
  a1 : ms.A1 < S
  t : ms.T < S
  one : ms.ONE < S
  pos : 0 < S
  a0_a1 : ms.A0 ≠ ms.A1
  t_a0 : ms.T ≠ ms.A0
  t_a1 : ms.T ≠ ms.A1
  t_zero : ms.T ≠ 0
  a0_zero : ms.A0 ≠ 0
  a1_zero : ms.A1 ≠ 0
  a0_one : ms.A0 ≠ ms.ONE
  t_x : ∀ i < n, ms.T ≠ ms.X + i
  a0_x : ∀ i < n, ms.A0 ≠ ms.X + i
  a1_x : ∀ i < n, ms.A1 ≠ ms.X + i

/-- Parity after `k` flips. -/
def parity (b : Bool) : ℕ → Bool
  | 0 => b
  | k + 1 => parity (!b) k

theorem flip_succ (b : Bool) (k : ℕ) : parity b (k + 1) = parity (!b) k := rfl

/-- The steps over a list of coordinates, starting with accumulator parity `b`. -/
def monoSteps (WS : String) (ms : MonoSlots) {n : ℕ} (a : Fin n → ℕ) :
    List (Fin n) → Bool → Com
  | [], _ => .skip
  | i :: is, b =>
    .seq (powLit r (a i) (.lit (ms.X + i.val)) (.lit 0) (.lit ms.T) WS M.pow)
      (.seq (call r (addr r WS (.lit (ms.acc b))) (addr r WS (.lit ms.T))
          (addr r WS (.lit (ms.acc (!b)))) M.mul)
        (monoSteps WS ms a is (!b)))

/-- Cost of one step. -/
def stepCost {n : ℕ} (a : Fin n → ℕ) (i : Fin n) : ℕ := 38 + M.costPow (a i) + M.costMul

/-- Cost of the steps. -/
def monoStepsCost {n : ℕ} (a : Fin n → ℕ) : List (Fin n) → ℕ
  | [] => 1
  | i :: is => stepCost M a i + monoStepsCost a is

/-- The monomial routine: accumulator `A0 := 1`, then the steps over all coordinates. -/
def monoCom (WS : String) (ms : MonoSlots) {n : ℕ} (a : Fin n → ℕ) : Com :=
  .seq (call r (addr r WS (.lit ms.ONE)) (addr r WS (.lit 0)) (addr r WS (.lit ms.A0)) M.copy)
    (monoSteps M WS ms a (List.finRange n) false)

/-- Its cost. -/
def monoCost {n : ℕ} (a : Fin n → ℕ) : ℕ :=
  18 + M.costPoint + monoStepsCost M a (List.finRange n)

/-- The slot receiving the monomial value. -/
def MonoSlots.out (ms : MonoSlots) (n : ℕ) : ℕ := ms.acc (parity false n)

/-- The register frame of the monomial routine. -/
def MonoFrame (σ τ : Env) : Prop :=
  ∀ y, y ∉ clobbered r → y ≠ r.aBase → y ≠ r.bBase → y ≠ r.outBase → y ≠ r.exp →
    τ.vars y = σ.vars y

theorem val_of_slice_eq {WS : String} {σ τ : Env} {s : ℕ}
    (h : slice F τ r (τ.vars WS + s * F.e) = slice F σ r (σ.vars WS + s * F.e)) :
    val F r WS τ s = val F r WS σ s := by
  unfold val; rw [h]

theorem acc_lt {ms : MonoSlots} {n S : ℕ} (hv : ms.Valid n S) (b : Bool) : ms.acc b < S := by
  cases b <;> simp [MonoSlots.acc, hv.a0, hv.a1]

theorem acc_ne_acc {ms : MonoSlots} {n S : ℕ} (hv : ms.Valid n S) (b : Bool) :
    ms.acc (!b) ≠ ms.acc b := by
  cases b <;> simp [MonoSlots.acc, hv.a0_a1, hv.a0_a1.symm]

theorem acc_ne_t {ms : MonoSlots} {n S : ℕ} (hv : ms.Valid n S) (b : Bool) : ms.acc b ≠ ms.T := by
  cases b <;> simp [MonoSlots.acc, hv.t_a0.symm, hv.t_a1.symm]

theorem acc_ne_x {ms : MonoSlots} {n S : ℕ} (hv : ms.Valid n S) (b : Bool) {i : ℕ} (hi : i < n) :
    ms.acc b ≠ ms.X + i := by
  cases b <;> simp [MonoSlots.acc, hv.a0_x i hi, hv.a1_x i hi]

theorem ne_a0_a1_of_acc {ms : MonoSlots} {s : ℕ} (h0 : s ≠ ms.A0) (h1 : s ≠ ms.A1) (b : Bool) :
    s ≠ ms.acc b := by
  cases b <;> simp [MonoSlots.acc, h0, h1]

/-- **The steps.** -/
theorem monoSteps_run {WS : String} {S B n : ℕ} (ms : MonoSlots) (hv : ms.Valid n S)
    (a : Fin n → ℕ) (hd : ∀ i, a i < B) :
    ∀ (l : List (Fin n)) (b : Bool) (σ : Env), Slots F r WS S B σ →
    ∃ τ : Env, Run B (monoSteps M WS ms a l b) σ τ (monoStepsCost M a l) ∧
      Slots F r WS S B τ ∧
      val F r WS τ (ms.acc (parity b l.length)) =
        val F r WS σ (ms.acc b) * (l.map fun i => val F r WS σ (ms.X + i.val) ^ a i).prod ∧
      (∀ s < S, s ≠ ms.A0 → s ≠ ms.A1 → s ≠ ms.T → val F r WS τ s = val F r WS σ s) ∧
      MonoFrame (r := r) σ τ ∧
      (∀ arr, arr ≠ r.mem → arr ≠ r.scratch → τ.arrs arr = σ.arrs arr) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  intro l
  induction l with
  | nil =>
    intro b σ hS
    refine ⟨σ, Run.skip, hS, ?_, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl,
      fun _ _ _ => rfl, rfl, rfl⟩
    simp [parity]
  | cons i is ih =>
    intro b σ hS
    have hSB := hS.slots_word
    have hxi : ms.X + i.val < S := by have := i.isLt; have := hv.fit; omega
    have hpos := hv.pos
    -- power the coordinate into `T`
    obtain ⟨τ₁, hrun₁, hval₁, hS₁, hoth₁, hvars₁, harr₁, hinp₁, hout₁, -⟩ :=
      slot_pow_lit F r M.pow_spec hS (a i) (hd i) (.lit (ms.X + i.val)) (.lit 0) (.lit ms.T)
        (evalB_lit (by omega)) (evalB_lit (by omega)) (evalB_lit (by have := hv.t; omega))
        trivial trivial trivial trivial trivial trivial hxi hpos hv.t (hv.t_x _ i.isLt) hv.t_zero
    -- multiply into the other accumulator
    obtain ⟨τ₂, hrun₂, hval₂, hres₂⟩ :=
      slot_call F r M.mul_spec hS₁ (.lit (ms.acc b)) (.lit ms.T) (.lit (ms.acc (!b)))
        (evalB_lit (by have := acc_lt hv b; omega)) (evalB_lit (by have := hv.t; omega))
        (evalB_lit (by have := acc_lt hv (!b); omega)) trivial trivial trivial
        (acc_lt hv b) hv.t (acc_lt hv (!b)) (acc_ne_acc hv b) (acc_ne_t hv (!b))
    -- the remaining steps
    obtain ⟨τ₃, hrun₃, hS₃, hval₃, hoth₃, hvars₃, harr₃, hinp₃, hout₃⟩ := ih (!b) τ₂ hres₂.slots
    have hx₂ : ∀ j : Fin n, val F r WS τ₂ (ms.X + j.val) = val F r WS σ (ms.X + j.val) := by
      intro j
      have hj : ms.X + j.val < S := by have := j.isLt; have := hv.fit; omega
      rw [val_of_slice_eq (hres₂.others _ hj (acc_ne_x hv (!b) j.isLt).symm)]
      exact hoth₁ _ hj (hv.t_x _ j.isLt).symm
    have hacc₁ : val F r WS τ₁ (ms.acc b) = val F r WS σ (ms.acc b) :=
      hoth₁ _ (acc_lt hv b) (acc_ne_t hv b)
    refine ⟨τ₃, ?_, hS₃, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := hrun₁.seq (hrun₂.seq hrun₃)
      refine h.mono ?_
      simp only [monoStepsCost, stepCost, Expr.size]
      omega
    · rw [List.length_cons, flip_succ, hval₃, hval₂, hval₁, hacc₁, List.map_cons, List.prod_cons]
      rw [List.map_congr_left (fun j _ => by rw [hx₂ j])]
      ring
    · intro s hs h0 h1 ht
      rw [hoth₃ s hs h0 h1 ht, val_of_slice_eq (hres₂.others s hs (ne_a0_a1_of_acc h0 h1 (!b))),
        hoth₁ s hs ht]
    · intro y hy h1 h2 h3 h4
      rw [hvars₃ y hy h1 h2 h3 h4, hres₂.vars y hy h1 h2 h3, hvars₁ y hy h1 h2 h3 h4]
    · intro arr h1 h2
      rw [harr₃ arr h1 h2, hres₂.arrays arr h1 h2, harr₁ arr h1 h2]
    · rw [hinp₃, hres₂.inp, hinp₁]
    · rw [hout₃, hres₂.out, hout₁]

/-- **The monomial routine.** -/
theorem monoCom_run {WS : String} {S B n : ℕ} (ms : MonoSlots) (hv : ms.Valid n S)
    (a : Fin n → ℕ) (hd : ∀ i, a i < B) {σ : Env} (hS : Slots F r WS S B σ)
    (hone : val F r WS σ ms.ONE = 1) :
    ∃ τ : Env, Run B (monoCom M WS ms a) σ τ (monoCost M a) ∧
      Slots F r WS S B τ ∧
      val F r WS τ (ms.out n) = ∏ i, val F r WS σ (ms.X + i.val) ^ a i ∧
      (∀ s < S, s ≠ ms.A0 → s ≠ ms.A1 → s ≠ ms.T → val F r WS τ s = val F r WS σ s) ∧
      MonoFrame (r := r) σ τ ∧
      (∀ arr, arr ≠ r.mem → arr ≠ r.scratch → τ.arrs arr = σ.arrs arr) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hSB := hS.slots_word
  have hpos := hv.pos
  obtain ⟨τ₁, hrun₁, hval₁, hres₁⟩ :=
    slot_call F r M.copy_spec hS (.lit ms.ONE) (.lit 0) (.lit ms.A0)
      (evalB_lit (by have := hv.one; omega)) (evalB_lit (by omega))
      (evalB_lit (by have := hv.a0; omega)) trivial trivial trivial
      hv.one hpos hv.a0 hv.a0_one hv.a0_zero
  obtain ⟨τ₂, hrun₂, hS₂, hval₂, hoth₂, hvars₂, harr₂, hinp₂, hout₂⟩ :=
    monoSteps_run M ms hv a hd (List.finRange n) false τ₁ hres₁.slots
  have hx₁ : ∀ j : Fin n, val F r WS τ₁ (ms.X + j.val) = val F r WS σ (ms.X + j.val) := by
    intro j
    have hj : ms.X + j.val < S := by have := j.isLt; have := hv.fit; omega
    exact val_of_slice_eq (hres₁.others _ hj (hv.a0_x _ j.isLt).symm)
  refine ⟨τ₂, ?_, hS₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hrun₁.seq hrun₂
    refine h.mono ?_
    simp only [monoCost, Expr.size]
    omega
  · unfold MonoSlots.out
    have hlen : (List.finRange n).length = n := List.length_finRange
    rw [hlen] at hval₂
    rw [hval₂]
    simp only [MonoSlots.acc, Bool.false_eq_true, if_false]
    rw [hval₁, hone, one_mul, Fin.prod_univ_def]
    congr 1
    exact List.map_congr_left (fun j _ => by rw [hx₁ j])
  · intro s hs h0 h1 ht
    rw [hoth₂ s hs h0 h1 ht]
    exact val_of_slice_eq (hres₁.others s hs h0)
  · intro y hy h1 h2 h3 h4
    rw [hvars₂ y hy h1 h2 h3 h4, hres₁.vars y hy h1 h2 h3]
  · intro arr h1 h2
    rw [harr₂ arr h1 h2, hres₁.arrays arr h1 h2]
  · rw [hinp₂, hres₁.inp]
  · rw [hout₂, hres₁.out]

end Mathproof.Problem18ClaudeMonomialCom20261001
end

-- Module 1149/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeRowCom20261001
section
/-! # Evaluating one dense row on the coordinate slots

`rowCom M WS rs cb` computes `denseEval x c = ∑ k, (∏ i, x_i ^ a_k(i)) · c_k` for the dense row whose
coefficient `c_k` is in slot `cb + k` (`cb` an address expression over registers the routine does not
touch), the coordinates being in slots `rs.X + i`.  Static code over `boundedExponents n d`; each
step runs the monomial routine, multiplies by the coefficient into `rs.P` and adds into the other sum
slot (`rs.S0`/`rs.S1` alternate).  Lead module (Claude), 2026-10-02. -/

set_option autoImplicit false

namespace Mathproof.Problem18ClaudeRowCom20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18IMPFieldPresentation20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeFieldMacros20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ClaudeIMPAxpy20261001
open Mathproof.Problem18ClaudeSlotPow20261001
open Mathproof.Problem18ClaudeMonomialCom20261001
open Mathproof.Problem18DenseMonomialEnumeration20260930
open Mathproof.Problem18PolynomialCompression20261001

variable {K : Type} [Field K] [Fintype K] {F : FieldPresentation K} {r : FieldNames}
  (M : FieldMacros F r)

/-! ## Expressions over untouched registers -/

theorem evalB_congr_varsIn {B : ℕ} {l : List String} {σ τ : Env}
    (h : ∀ x ∈ l, τ.vars x = σ.vars x) :
    ∀ e : Expr, VarsIn l e → e.evalB B τ = e.evalB B σ
  | .lit _, _ => rfl
  | .var y, hy => by simp only [Expr.evalB]; rw [h y hy]
  | .get _ _, hf => hf.elim
  | .bin op e f, hef => by
    simp only [Expr.evalB]
    rw [evalB_congr_varsIn h e hef.1, evalB_congr_varsIn h f hef.2]

/-! ## The slots -/

/-- The slots of the row routine. -/
structure RowSlots extends MonoSlots where
  S0 : ℕ
  S1 : ℕ
  P : ℕ

/-- The sum slot of parity `b`. -/
def RowSlots.sum (rs : RowSlots) (b : Bool) : ℕ := if b then rs.S1 else rs.S0

/-- Validity of the row slots for `n` coordinates and a coefficient block `[cv, cv + box)`. -/
structure RowSlots.Valid (rs : RowSlots) (n S cv box : ℕ) : Prop where
  mono : rs.toMonoSlots.Valid n S
  s0 : rs.S0 < S
  s1 : rs.S1 < S
  p : rs.P < S
  cfit : cv + box ≤ S
  s0_s1 : rs.S0 ≠ rs.S1
  s0_zero : rs.S0 ≠ 0
  s1_zero : rs.S1 ≠ 0
  p_s0 : rs.P ≠ rs.S0
  p_s1 : rs.P ≠ rs.S1
  s0_a0 : rs.S0 ≠ rs.A0
  s0_a1 : rs.S0 ≠ rs.A1
  s0_t : rs.S0 ≠ rs.T
  s1_a0 : rs.S1 ≠ rs.A0
  s1_a1 : rs.S1 ≠ rs.A1
  s1_t : rs.S1 ≠ rs.T
  p_a0 : rs.P ≠ rs.A0
  p_a1 : rs.P ≠ rs.A1
  p_t : rs.P ≠ rs.T
  c_p : ∀ k < box, cv + k ≠ rs.P
  c_s0 : ∀ k < box, cv + k ≠ rs.S0
  c_s1 : ∀ k < box, cv + k ≠ rs.S1
  c_a0 : ∀ k < box, cv + k ≠ rs.A0
  c_a1 : ∀ k < box, cv + k ≠ rs.A1
  c_t : ∀ k < box, cv + k ≠ rs.T
  p_x : ∀ i < n, rs.P ≠ rs.X + i
  s0_x : ∀ i < n, rs.S0 ≠ rs.X + i
  s1_x : ∀ i < n, rs.S1 ≠ rs.X + i
  one_a0 : rs.ONE ≠ rs.A0
  one_a1 : rs.ONE ≠ rs.A1
  one_t : rs.ONE ≠ rs.T
  one_p : rs.ONE ≠ rs.P
  one_s0 : rs.ONE ≠ rs.S0
  one_s1 : rs.ONE ≠ rs.S1
  zero_a0 : (0 : ℕ) ≠ rs.A0
  zero_a1 : (0 : ℕ) ≠ rs.A1
  zero_t : (0 : ℕ) ≠ rs.T
  zero_p : (0 : ℕ) ≠ rs.P

/-! ## The program -/

/-- The exponent of monomial `k` as a function. -/
def expo {n : ℕ} (d : ℕ) (k : Fin (boundedExponents n d).length) : Fin n → ℕ :=
  fun i => (boundedExponents n d)[k.val] i

/-- The steps over a list of monomial indices, starting with sum parity `b`. -/
def rowSteps (WS : String) (rs : RowSlots) {n : ℕ} (d : ℕ) (cb : Expr) :
    List (Fin (boundedExponents n d).length) → Bool → Com
  | [], _ => .skip
  | k :: ks, b =>
    .seq (monoCom M WS rs.toMonoSlots (expo d k))
      (.seq (call r (addr r WS (.bin .add cb (.lit k.val))) (addr r WS (.lit (rs.out n)))
          (addr r WS (.lit rs.P)) M.mul)
        (.seq (call r (addr r WS (.lit (rs.sum b))) (addr r WS (.lit rs.P))
            (addr r WS (.lit (rs.sum (!b)))) M.add)
          (rowSteps WS rs d cb ks (!b))))

/-- Cost of one step. -/
def rowStepCost {n : ℕ} (d : ℕ) (cbsz : ℕ) (k : Fin (boundedExponents n d).length) : ℕ :=
  monoCost M (expo d k) + (19 + cbsz + M.costMul) + (18 + M.costPoint)

/-- Cost of the steps. -/
def rowStepsCost {n : ℕ} (d : ℕ) (cbsz : ℕ) : List (Fin (boundedExponents n d).length) → ℕ
  | [] => 1
  | k :: ks => rowStepCost M d cbsz k + rowStepsCost d cbsz ks

/-- The row routine: `S0 := 0`, then the steps over all monomials. -/
def rowCom (WS : String) (rs : RowSlots) (n d : ℕ) (cb : Expr) : Com :=
  .seq (call r (addr r WS (.lit 0)) (addr r WS (.lit 0)) (addr r WS (.lit rs.S0)) M.copy)
    (rowSteps M WS rs d cb (List.finRange (boundedExponents n d).length) false)

/-- Its cost. -/
def rowCost (n d : ℕ) (cbsz : ℕ) : ℕ :=
  18 + M.costPoint + rowStepsCost M d cbsz (List.finRange (boundedExponents n d).length)

/-- The slot receiving the row value. -/
def RowSlots.out (rs : RowSlots) (n d : ℕ) : ℕ := rs.sum (parity false (boundedExponents n d).length)

theorem sum_lt {rs : RowSlots} {n S cv box : ℕ} (hv : rs.Valid n S cv box) (b : Bool) :
    rs.sum b < S := by
  cases b <;> simp [RowSlots.sum, hv.s0, hv.s1]

theorem sum_ne_sum {rs : RowSlots} {n S cv box : ℕ} (hv : rs.Valid n S cv box) (b : Bool) :
    rs.sum (!b) ≠ rs.sum b := by
  cases b <;> simp [RowSlots.sum, hv.s0_s1, hv.s0_s1.symm]

theorem sum_ne_p {rs : RowSlots} {n S cv box : ℕ} (hv : rs.Valid n S cv box) (b : Bool) :
    rs.sum b ≠ rs.P := by
  cases b <;> simp [RowSlots.sum, hv.p_s0.symm, hv.p_s1.symm]

theorem sum_ne_a0 {rs : RowSlots} {n S cv box : ℕ} (hv : rs.Valid n S cv box) (b : Bool) :
    rs.sum b ≠ rs.A0 := by
  cases b <;> simp [RowSlots.sum, hv.s0_a0, hv.s1_a0]

theorem sum_ne_a1 {rs : RowSlots} {n S cv box : ℕ} (hv : rs.Valid n S cv box) (b : Bool) :
    rs.sum b ≠ rs.A1 := by
  cases b <;> simp [RowSlots.sum, hv.s0_a1, hv.s1_a1]

theorem sum_ne_t {rs : RowSlots} {n S cv box : ℕ} (hv : rs.Valid n S cv box) (b : Bool) :
    rs.sum b ≠ rs.T := by
  cases b <;> simp [RowSlots.sum, hv.s0_t, hv.s1_t]

theorem ne_sum_of {rs : RowSlots} {s : ℕ} (h0 : s ≠ rs.S0) (h1 : s ≠ rs.S1) (b : Bool) :
    s ≠ rs.sum b := by
  cases b <;> simp [RowSlots.sum, h0, h1]

theorem out_ne_p {rs : RowSlots} {n S cv box : ℕ} (hv : rs.Valid n S cv box) :
    rs.toMonoSlots.out n ≠ rs.P := by
  unfold MonoSlots.out
  cases parity false n <;> simp [MonoSlots.acc, hv.p_a0.symm, hv.p_a1.symm]

theorem out_lt {rs : RowSlots} {n S cv box : ℕ} (hv : rs.Valid n S cv box) :
    rs.toMonoSlots.out n < S := acc_lt hv.mono _

theorem expo_lt {n d B : ℕ} (hdB : d < B) (k : Fin (boundedExponents n d).length) (i : Fin n) :
    expo d k i < B := by
  unfold expo
  have := (mem_boundedExponents_iff _).mp (List.getElem_mem k.isLt) i
  omega

/-- The register frame of the row routine. -/
def RowFrame (σ τ : Env) : Prop :=
  ∀ y, y ∉ clobbered r → y ≠ r.aBase → y ≠ r.bBase → y ≠ r.outBase → y ≠ r.exp →
    τ.vars y = σ.vars y

theorem frame_vars {l : List String} (hl : ∀ x ∈ l, x ∉ regNames r) {σ τ : Env}
    (h : RowFrame (r := r) σ τ) : ∀ x ∈ l, τ.vars x = σ.vars x := by
  intro x hx
  have hx' := hl x hx
  refine h x (fun hc => hx' (clobbered_reg r x hc)) ?_ ?_ ?_ ?_ <;>
    (intro he; apply hx'; rw [he]; simp [regNames, scalarNames])

/-- The monomial value of index `k` at the coordinates of `σ`. -/
noncomputable def monoVal (F : FieldPresentation K) (r : FieldNames) (WS : String) (rs : RowSlots)
    {n : ℕ} (d : ℕ) (σ : Env) (k : Fin (boundedExponents n d).length) : K :=
  ∏ i, val F r WS σ (rs.X + i.val) ^ expo d k i

/-- **The steps.** -/
theorem rowSteps_run {WS : String} {S B n d cv : ℕ} (rs : RowSlots)
    (hv : rs.Valid n S cv (boundedExponents n d).length) (hdB : d < B)
    (cb : Expr) (l0 : List String) (hl0 : ∀ x ∈ l0, x ∉ regNames r) (hcbV : VarsIn l0 cb) :
    ∀ (l : List (Fin (boundedExponents n d).length)) (b : Bool) (σ : Env),
      Slots F r WS S B σ → cb.evalB B σ = some cv → val F r WS σ rs.ONE = 1 →
    ∃ τ : Env, Run B (rowSteps M WS rs d cb l b) σ τ (rowStepsCost M d cb.size l) ∧
      Slots F r WS S B τ ∧
      val F r WS τ (rs.sum (parity b l.length)) =
        val F r WS σ (rs.sum b) +
          (l.map fun k => val F r WS σ (cv + k.val) * monoVal F r WS rs d σ k).sum ∧
      (∀ s < S, s ≠ rs.A0 → s ≠ rs.A1 → s ≠ rs.T → s ≠ rs.P → s ≠ rs.S0 → s ≠ rs.S1 →
        val F r WS τ s = val F r WS σ s) ∧
      RowFrame (r := r) σ τ ∧
      (∀ arr, arr ≠ r.mem → arr ≠ r.scratch → τ.arrs arr = σ.arrs arr) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  intro l
  induction l with
  | nil =>
    intro b σ hS _ _
    refine ⟨σ, Run.skip, hS, ?_, fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl,
      fun _ _ _ => rfl, rfl, rfl⟩
    simp [parity]
  | cons k ks ih =>
    intro b σ hS hcb hone
    have hSB := hS.slots_word
    have hmono := hv.mono
    have hk := k.isLt
    have hck : cv + k.val < S := by have := hv.cfit; omega
    -- the monomial
    obtain ⟨τ₁, hrun₁, hS₁, hval₁, hoth₁, hvars₁, harr₁, hinp₁, hout₁⟩ :=
      monoCom_run M rs.toMonoSlots hmono (expo d k) (expo_lt hdB k) hS hone
    -- untouched values after the monomial
    have hc₁ : val F r WS τ₁ (cv + k.val) = val F r WS σ (cv + k.val) :=
      hoth₁ _ hck (hv.c_a0 _ hk) (hv.c_a1 _ hk) (hv.c_t _ hk)
    have hsum₁ : ∀ b', val F r WS τ₁ (rs.sum b') = val F r WS σ (rs.sum b') := fun b' =>
      hoth₁ _ (sum_lt hv b') (sum_ne_a0 hv b') (sum_ne_a1 hv b') (sum_ne_t hv b')
    have hcb₁ : cb.evalB B τ₁ = some cv := by
      rw [evalB_congr_varsIn (frame_vars hl0 hvars₁) cb hcbV]; exact hcb
    -- multiply by the coefficient into P
    have hcbk : (Expr.bin .add cb (.lit k.val)).evalB B τ₁ = some (cv + k.val) :=
      evalB_bin hcb₁ (evalB_lit (by omega)) (by change cv + k.val < B; omega)
    have hnoA : NoVar r.aBase (Expr.lit (rs.toMonoSlots.out n)) := trivial
    obtain ⟨τ₂, hrun₂, hval₂, hres₂⟩ :=
      slot_call F r M.mul_spec hS₁ (.bin .add cb (.lit k.val)) (.lit (rs.toMonoSlots.out n))
        (.lit rs.P) hcbk (evalB_lit (by have := out_lt hv; omega))
        (evalB_lit (by have := hv.p; omega)) hnoA trivial trivial
        hck (out_lt hv) hv.p (hv.c_p _ hk).symm (out_ne_p hv).symm
    -- add into the other sum slot
    obtain ⟨τ₃, hrun₃, hval₃, hres₃⟩ :=
      slot_call F r M.add_spec hres₂.slots (.lit (rs.sum b)) (.lit rs.P) (.lit (rs.sum (!b)))
        (evalB_lit (by have := sum_lt hv b; omega)) (evalB_lit (by have := hv.p; omega))
        (evalB_lit (by have := sum_lt hv (!b); omega)) trivial trivial trivial
        (sum_lt hv b) hv.p (sum_lt hv (!b)) (sum_ne_sum hv b) (sum_ne_p hv (!b))
    -- the frame so far
    have hframe₃ : RowFrame (r := r) σ τ₃ := by
      intro y hy h1 h2 h3 h4
      rw [hres₃.vars y hy h1 h2 h3, hres₂.vars y hy h1 h2 h3, hvars₁ y hy h1 h2 h3 h4]
    have hcb₃ : cb.evalB B τ₃ = some cv := by
      rw [evalB_congr_varsIn (frame_vars hl0 hframe₃) cb hcbV]; exact hcb
    have hone₃ : val F r WS τ₃ rs.ONE = 1 := by
      rw [val_of_slice_eq (hres₃.others _ hmono.one (ne_sum_of hv.one_s0 hv.one_s1 (!b))),
        val_of_slice_eq (hres₂.others _ hmono.one hv.one_p),
        hoth₁ _ hmono.one hv.one_a0 hv.one_a1 hv.one_t, hone]
    -- the remaining steps
    obtain ⟨τ₄, hrun₄, hS₄, hval₄, hoth₄, hvars₄, harr₄, hinp₄, hout₄⟩ :=
      ih (!b) τ₃ hres₃.slots hcb₃ hone₃
    -- values surviving the three calls
    have hsurv : ∀ s < S, s ≠ rs.A0 → s ≠ rs.A1 → s ≠ rs.T → s ≠ rs.P → s ≠ rs.S0 → s ≠ rs.S1 →
        val F r WS τ₃ s = val F r WS σ s := by
      intro s hs h0 h1 ht hp hs0 hs1
      rw [val_of_slice_eq (hres₃.others s hs (ne_sum_of hs0 hs1 (!b))),
        val_of_slice_eq (hres₂.others s hs hp), hoth₁ s hs h0 h1 ht]
    have hx₃ : ∀ j : Fin n, val F r WS τ₃ (rs.X + j.val) = val F r WS σ (rs.X + j.val) := by
      intro j
      have hj : rs.X + j.val < S := by have := j.isLt; have := hmono.fit; omega
      exact hsurv _ hj (hmono.a0_x _ j.isLt).symm (hmono.a1_x _ j.isLt).symm
        (hmono.t_x _ j.isLt).symm (hv.p_x _ j.isLt).symm (hv.s0_x _ j.isLt).symm
        (hv.s1_x _ j.isLt).symm
    have hmono₃ : ∀ k' : Fin (boundedExponents n d).length,
        monoVal F r WS rs d τ₃ k' = monoVal F r WS rs d σ k' := by
      intro k'
      unfold monoVal
      exact Finset.prod_congr rfl (fun i _ => by rw [hx₃ i])
    have hc₃ : ∀ k' : Fin (boundedExponents n d).length,
        val F r WS τ₃ (cv + k'.val) = val F r WS σ (cv + k'.val) := by
      intro k'
      have hk' := k'.isLt
      exact hsurv _ (by have := hv.cfit; omega) (hv.c_a0 _ hk') (hv.c_a1 _ hk') (hv.c_t _ hk')
        (hv.c_p _ hk') (hv.c_s0 _ hk') (hv.c_s1 _ hk')
    have hsum₂ : val F r WS τ₂ (rs.sum b) = val F r WS σ (rs.sum b) := by
      rw [val_of_slice_eq (hres₂.others _ (sum_lt hv b) (sum_ne_p hv b)), hsum₁]
    refine ⟨τ₄, ?_, hS₄, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := hrun₁.seq (hrun₂.seq (hrun₃.seq hrun₄))
      refine h.mono ?_
      simp only [rowStepsCost, rowStepCost, Expr.size]
      omega
    · rw [List.length_cons, flip_succ, hval₄, hval₃, hval₂, hval₁, hsum₂, hc₁,
        List.map_cons, List.sum_cons]
      rw [List.map_congr_left (fun k' _ => by rw [hc₃ k', hmono₃ k'])]
      unfold monoVal
      ring
    · intro s hs h0 h1 ht hp hs0 hs1
      rw [hoth₄ s hs h0 h1 ht hp hs0 hs1, hsurv s hs h0 h1 ht hp hs0 hs1]
    · intro y hy h1 h2 h3 h4
      rw [hvars₄ y hy h1 h2 h3 h4, hframe₃ y hy h1 h2 h3 h4]
    · intro arr h1 h2
      rw [harr₄ arr h1 h2, hres₃.arrays arr h1 h2, hres₂.arrays arr h1 h2, harr₁ arr h1 h2]
    · rw [hinp₄, hres₃.inp, hres₂.inp, hinp₁]
    · rw [hout₄, hres₃.out, hres₂.out, hout₁]

/-- **The row routine**: the value `denseEval x c` of the row with coefficients
`c k = val σ (cv + k)` at the coordinates `x i = val σ (rs.X + i)`. -/
theorem rowCom_run {WS : String} {S B n d cv : ℕ} (rs : RowSlots)
    (hv : rs.Valid n S cv (boundedExponents n d).length) (hdB : d < B)
    (cb : Expr) (l0 : List String) (hl0 : ∀ x ∈ l0, x ∉ regNames r) (hcbV : VarsIn l0 cb)
    {σ : Env} (hS : Slots F r WS S B σ) (hcb : cb.evalB B σ = some cv)
    (hone : val F r WS σ rs.ONE = 1) (hzero : val F r WS σ 0 = 0) :
    ∃ τ : Env, Run B (rowCom M WS rs n d cb) σ τ (rowCost M n d cb.size) ∧
      Slots F r WS S B τ ∧
      val F r WS τ (rs.out n d) =
        denseEval (fun i : Fin n => val F r WS σ (rs.X + i.val))
          (fun k : Fin (boundedExponents n d).length => val F r WS σ (cv + k.val)) ∧
      (∀ s < S, s ≠ rs.A0 → s ≠ rs.A1 → s ≠ rs.T → s ≠ rs.P → s ≠ rs.S0 → s ≠ rs.S1 →
        val F r WS τ s = val F r WS σ s) ∧
      RowFrame (r := r) σ τ ∧
      (∀ arr, arr ≠ r.mem → arr ≠ r.scratch → τ.arrs arr = σ.arrs arr) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hSB := hS.slots_word
  have hmono := hv.mono
  have hpos := hmono.pos
  -- S0 := 0
  obtain ⟨τ₁, hrun₁, hval₁, hres₁⟩ :=
    slot_call F r M.copy_spec hS (.lit 0) (.lit 0) (.lit rs.S0)
      (evalB_lit (by omega)) (evalB_lit (by omega)) (evalB_lit (by have := hv.s0; omega))
      trivial trivial trivial hpos hpos hv.s0 hv.s0_zero hv.s0_zero
  have hframe₁ : RowFrame (r := r) σ τ₁ := fun y hy h1 h2 h3 _ => hres₁.vars y hy h1 h2 h3
  have hcb₁ : cb.evalB B τ₁ = some cv := by
    rw [evalB_congr_varsIn (frame_vars hl0 hframe₁) cb hcbV]; exact hcb
  have hone₁ : val F r WS τ₁ rs.ONE = 1 := by
    rw [val_of_slice_eq (hres₁.others _ hmono.one hv.one_s0), hone]
  obtain ⟨τ₂, hrun₂, hS₂, hval₂, hoth₂, hvars₂, harr₂, hinp₂, hout₂⟩ :=
    rowSteps_run M rs hv hdB cb l0 hl0 hcbV (List.finRange _) false τ₁ hres₁.slots hcb₁ hone₁
  have hsurv₁ : ∀ s < S, s ≠ rs.S0 → val F r WS τ₁ s = val F r WS σ s :=
    fun s hs h0 => val_of_slice_eq (hres₁.others s hs h0)
  have hx₁ : ∀ j : Fin n, val F r WS τ₁ (rs.X + j.val) = val F r WS σ (rs.X + j.val) := by
    intro j
    have hj : rs.X + j.val < S := by have := j.isLt; have := hmono.fit; omega
    exact hsurv₁ _ hj (hv.s0_x _ j.isLt).symm
  have hc₁ : ∀ k : Fin (boundedExponents n d).length,
      val F r WS τ₁ (cv + k.val) = val F r WS σ (cv + k.val) := by
    intro k
    have hk := k.isLt
    exact hsurv₁ _ (by have := hv.cfit; omega) (hv.c_s0 _ hk)
  have hmono₁ : ∀ k : Fin (boundedExponents n d).length,
      monoVal F r WS rs d τ₁ k = monoVal F r WS rs d σ k := by
    intro k
    unfold monoVal
    exact Finset.prod_congr rfl (fun i _ => by rw [hx₁ i])
  refine ⟨τ₂, ?_, hS₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hrun₁.seq hrun₂
    refine h.mono ?_
    simp only [rowCost, Expr.size]
    omega
  · unfold RowSlots.out
    have hlen : (List.finRange (boundedExponents n d).length).length = (boundedExponents n d).length :=
      List.length_finRange
    rw [hlen] at hval₂
    rw [hval₂]
    simp only [RowSlots.sum, Bool.false_eq_true, if_false]
    rw [hval₁, hzero, zero_add]
    rw [List.map_congr_left (fun k _ => by rw [hc₁ k, hmono₁ k])]
    rw [denseEval, LinearMap.sum_apply, Fin.sum_univ_def]
    simp only [LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
    congr 1
    exact List.map_congr_left (fun k _ => by unfold monoVal expo; ring)
  · intro s hs h0 h1 ht hp hs0 hs1
    rw [hoth₂ s hs h0 h1 ht hp hs0 hs1, hsurv₁ s hs hs0]
  · intro y hy h1 h2 h3 h4
    rw [hvars₂ y hy h1 h2 h3 h4, hframe₁ y hy h1 h2 h3 h4]
  · intro arr h1 h2
    rw [harr₂ arr h1 h2, hres₁.arrays arr h1 h2]
  · rw [hinp₂, hres₁.inp]
  · rw [hout₂, hres₁.out]

end Mathproof.Problem18ClaudeRowCom20261001
end

-- Module 1150/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeRowsZeroCom20261001
section
/-! # Testing every loaded row at the current coordinates

`rowsZeroCom`: for `t < R`, evaluate input row `t` (coefficients in slots `inStart N t + k`, as in
`Loaded`) at the coordinates in slots `rs.X + i` by `rowCom`, compare with the zero slot, and clear
the register `zn.z` if the row is nonzero.  Afterwards `zn.z = 1` iff every row vanishes at the point,
i.e. iff `rowsZero x rows` of the counted reference.  Lead module (Claude), 2026-10-02. -/

set_option autoImplicit false

namespace Mathproof.Problem18ClaudeRowsZeroCom20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18IMPFieldPresentation20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeFieldMacros20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ClaudeIMPAxpy20261001
open Mathproof.Problem18ClaudeIMPLoad20261001
open Mathproof.Problem18ClaudeIMPCompress20261001
open Mathproof.Problem18ClaudeIMPLoaded20261001
open Mathproof.Problem18ClaudeSlotPow20261001
open Mathproof.Problem18ClaudeMonomialCom20261001
open Mathproof.Problem18ClaudeRowCom20261001
open Mathproof.Problem18ComponentParameters20261001
open Mathproof.Problem18MacaulayAlgorithm20260930
open Mathproof.Problem18PolynomialCompression20261001
open Mathproof.Problem18DenseMonomialEnumeration20260930

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {F : FieldPresentation K} {r : FieldNames}
  (M : FieldMacros F r)

/-! ## Names and slot discipline -/

/-- The two loop registers. -/
structure ZNames where
  t : String
  z : String

/-- The loop registers avoid the field registers and the workspace records. -/
structure ZNames.Valid (r : FieldNames) (q : RNames) (cn : CNames) (zn : ZNames) : Prop where
  t_reg : zn.t ∉ regNames r
  z_reg : zn.z ∉ regNames r
  t_z : zn.t ≠ zn.z
  t_WS : zn.t ≠ q.WS
  z_WS : zn.z ≠ q.WS
  t_N : zn.t ≠ q.N
  z_N : zn.z ≠ q.N
  t_R : zn.t ≠ cn.R
  z_R : zn.z ≠ cn.R

/-- All working slots lie below `lo` (the start of the input region). -/
structure RowBelow (rs : RowSlots) (n lo : ℕ) : Prop where
  x : rs.X + n ≤ lo
  a0 : rs.A0 < lo
  a1 : rs.A1 < lo
  t : rs.T < lo
  one : rs.ONE < lo
  s0 : rs.S0 < lo
  s1 : rs.S1 < lo
  p : rs.P < lo

/-- Pairwise distinctness of the working slots. -/
structure RowDistinct (rs : RowSlots) (n : ℕ) : Prop where
  a0_a1 : rs.A0 ≠ rs.A1
  t_a0 : rs.T ≠ rs.A0
  t_a1 : rs.T ≠ rs.A1
  t_zero : rs.T ≠ 0
  a0_zero : rs.A0 ≠ 0
  a1_zero : rs.A1 ≠ 0
  a0_one : rs.A0 ≠ rs.ONE
  t_x : ∀ i < n, rs.T ≠ rs.X + i
  a0_x : ∀ i < n, rs.A0 ≠ rs.X + i
  a1_x : ∀ i < n, rs.A1 ≠ rs.X + i
  s0_s1 : rs.S0 ≠ rs.S1
  s0_zero : rs.S0 ≠ 0
  s1_zero : rs.S1 ≠ 0
  p_s0 : rs.P ≠ rs.S0
  p_s1 : rs.P ≠ rs.S1
  s0_a0 : rs.S0 ≠ rs.A0
  s0_a1 : rs.S0 ≠ rs.A1
  s0_t : rs.S0 ≠ rs.T
  s1_a0 : rs.S1 ≠ rs.A0
  s1_a1 : rs.S1 ≠ rs.A1
  s1_t : rs.S1 ≠ rs.T
  p_a0 : rs.P ≠ rs.A0
  p_a1 : rs.P ≠ rs.A1
  p_t : rs.P ≠ rs.T
  p_x : ∀ i < n, rs.P ≠ rs.X + i
  s0_x : ∀ i < n, rs.S0 ≠ rs.X + i
  s1_x : ∀ i < n, rs.S1 ≠ rs.X + i
  one_a0 : rs.ONE ≠ rs.A0
  one_a1 : rs.ONE ≠ rs.A1
  one_t : rs.ONE ≠ rs.T
  one_p : rs.ONE ≠ rs.P
  one_s0 : rs.ONE ≠ rs.S0
  one_s1 : rs.ONE ≠ rs.S1
  zero_a0 : (0 : ℕ) ≠ rs.A0
  zero_a1 : (0 : ℕ) ≠ rs.A1
  zero_t : (0 : ℕ) ≠ rs.T
  zero_p : (0 : ℕ) ≠ rs.P

/-- Validity for a coefficient block at or above `lo`. -/
theorem valid_of_below {rs : RowSlots} {n lo S cv box : ℕ} (hd : RowDistinct rs n) (hb : RowBelow rs n lo)
    (hcv : lo ≤ cv) (hfit : cv + box ≤ S) : rs.Valid n S cv box where
  mono :=
    { fit := by have := hb.x; omega
      a0 := by have := hb.a0; omega
      a1 := by have := hb.a1; omega
      t := by have := hb.t; omega
      one := by have := hb.one; omega
      pos := by have := hb.a0; omega
      a0_a1 := hd.a0_a1
      t_a0 := hd.t_a0
      t_a1 := hd.t_a1
      t_zero := hd.t_zero
      a0_zero := hd.a0_zero
      a1_zero := hd.a1_zero
      a0_one := hd.a0_one
      t_x := hd.t_x
      a0_x := hd.a0_x
      a1_x := hd.a1_x }
  s0 := by have := hb.s0; omega
  s1 := by have := hb.s1; omega
  p := by have := hb.p; omega
  cfit := hfit
  s0_s1 := hd.s0_s1
  s0_zero := hd.s0_zero
  s1_zero := hd.s1_zero
  p_s0 := hd.p_s0
  p_s1 := hd.p_s1
  s0_a0 := hd.s0_a0
  s0_a1 := hd.s0_a1
  s0_t := hd.s0_t
  s1_a0 := hd.s1_a0
  s1_a1 := hd.s1_a1
  s1_t := hd.s1_t
  p_a0 := hd.p_a0
  p_a1 := hd.p_a1
  p_t := hd.p_t
  c_p := fun k _ => by have := hb.p; omega
  c_s0 := fun k _ => by have := hb.s0; omega
  c_s1 := fun k _ => by have := hb.s1; omega
  c_a0 := fun k _ => by have := hb.a0; omega
  c_a1 := fun k _ => by have := hb.a1; omega
  c_t := fun k _ => by have := hb.t; omega
  p_x := hd.p_x
  s0_x := hd.s0_x
  s1_x := hd.s1_x
  one_a0 := hd.one_a0
  one_a1 := hd.one_a1
  one_t := hd.one_t
  one_p := hd.one_p
  one_s0 := hd.one_s0
  one_s1 := hd.one_s1
  zero_a0 := hd.zero_a0
  zero_a1 := hd.zero_a1
  zero_t := hd.zero_t
  zero_p := hd.zero_p

theorem not_reg_frame {x : String} (hx : x ∉ regNames r) :
    x ∉ clobbered r ∧ x ≠ r.aBase ∧ x ≠ r.bBase ∧ x ≠ r.outBase ∧ x ≠ r.exp := by
  refine ⟨fun hc => hx (clobbered_reg r x hc), ?_, ?_, ?_, ?_⟩ <;>
    (intro he; apply hx; rw [he]; simp [regNames, scalarNames])

theorem evalB_var_eq {B : ℕ} {σ : Env} {x : String} {v : ℕ} (h : σ.vars x = v) (hv : v < B) :
    (Expr.var x).evalB B σ = some v := by
  have := evalB_var (σ := σ) (x := x) (by rw [h]; exact hv)
  rw [h] at this; exact this

/-! ## The program -/

/-- The coefficient address of row `t`: `inStart N t`. -/
def coeffBase (q : RNames) (zn : ZNames) : Expr := inBase q (.var zn.t)

theorem coeffBase_size (q : RNames) (zn : ZNames) : (coeffBase q zn).size = 15 := rfl

theorem coeffBase_varsIn (q : RNames) (zn : ZNames) : VarsIn [q.N, zn.t] (coeffBase q zn) := by
  simp [coeffBase, inBase, plus, nn, VarsIn]

/-- One row: evaluate, compare with zero, clear `z` if nonzero, advance `t`. -/
def rowBody (q : RNames) (zn : ZNames) (rs : RowSlots) (n d : ℕ) : Com :=
  .seq (rowCom M q.WS rs n d (coeffBase q zn))
    (.seq (call r (addr r q.WS (.lit (rs.out n d))) (addr r q.WS (.lit 0)) (addr r q.WS (.lit rs.P))
        M.eq)
      (.seq (.ite (.eq (.var r.flag) (.lit 0)) (.assign zn.z (.lit 0)) .skip)
        (.assign zn.t (.bin .add (.var zn.t) (.lit 1)))))

/-- Cost bound of one row. -/
def rowBodyCost (n d : ℕ) : ℕ := rowCost M n d 15 + M.costEq + 28

/-- The loop over the loaded rows. -/
def rowsZeroCom (q : RNames) (cn : CNames) (zn : ZNames) (rs : RowSlots) (n d : ℕ) : Com :=
  .seq (.assign zn.z (.lit 1)) (.seq (.assign zn.t (.lit 0))
    (.while (.lt (.var zn.t) (.var cn.R)) (rowBody M q zn rs n d)))

/-- Its cost bound for `R` rows. -/
def rowsZeroCost (n d R : ℕ) : ℕ := (rowBodyCost M n d + 4) * R + 8

/-! ## The loop invariant -/

/-- `1` iff every row of the list vanishes at `x`. -/
def zFlag {n d : ℕ} (x : Fin n → K) (l : List (DenseInput n d K)) : ℕ :=
  if ∀ v ∈ l, denseEval x (Problem18ArrayElimination20260929.read v) = 0 then 1 else 0

/-- The invariant after `i` rows. -/
structure Inv (F : FieldPresentation K) (r : FieldNames) (q : RNames) (cn : CNames) (zn : ZNames)
    (rs : RowSlots) {n d : ℕ}
    (rows : List (DenseInput n d K)) (S B : ℕ) (σ : Env) (x : Fin n → K) (i : ℕ) (τ : Env) :
    Prop where
  t : τ.vars zn.t = i
  slots : Slots F r q.WS S B τ
  N : τ.vars q.N = boxSize n d
  R : τ.vars cn.R = rows.length
  inputs : ∀ t (ht : t < rows.length) (k : Fin (boxSize n d)),
    val F r q.WS τ (inStart (boxSize n d) t + k.val) =
      Problem18ArrayElimination20260929.read (rows[t]'ht) k
  coords : ∀ j : Fin n, val F r q.WS τ (rs.X + j.val) = x j
  one : val F r q.WS τ rs.ONE = 1
  zero : val F r q.WS τ 0 = 0
  z : τ.vars zn.z = zFlag x (rows.take i)
  others : ∀ s < S, s ≠ rs.A0 → s ≠ rs.A1 → s ≠ rs.T → s ≠ rs.P → s ≠ rs.S0 → s ≠ rs.S1 →
    val F r q.WS τ s = val F r q.WS σ s
  vars : ∀ y, y ∉ clobbered r → y ≠ r.aBase → y ≠ r.bBase → y ≠ r.outBase → y ≠ r.exp →
    y ≠ zn.t → y ≠ zn.z → τ.vars y = σ.vars y
  arrays : ∀ arr, arr ≠ r.mem → arr ≠ r.scratch → τ.arrs arr = σ.arrs arr
  inp : τ.inp = σ.inp
  out : τ.out = σ.out

/-- **One iteration.** -/
theorem rowBody_step (q : RNames) (cn : CNames) (zn : ZNames) (rs : RowSlots) {n d : ℕ}
    (rows : List (DenseInput n d K)) {S B : ℕ} {σ : Env} (x : Fin n → K)
    (hq : q.Valid r) (hcn : cn.Valid r q) (hz : zn.Valid r q cn) (hd : RowDistinct rs n)
    (hb : RowBelow rs n (inStart (boxSize n d) 0)) (hdB : d < B)
    (hfitS : inStart (boxSize n d) rows.length ≤ S) (hRB : rows.length < B)
    {i : ℕ} {τ : Env} (hI : Inv F r q cn zn rs rows S B σ x i τ) (hi : i < rows.length) :
    ∃ τ₄ : Env, Run B (rowBody M q zn rs n d) τ τ₄ (rowBodyCost M n d) ∧
      Inv F r q cn zn rs rows S B σ x (i + 1) τ₄ := by
  set N := boxSize n d with hNdef
  have hS := hI.slots
  have hSB := hS.slots_word
  have hpos : 0 < S := by
    have := hb.a0; have := inStart_zero_le N rows.length; omega
  have hB1 : 1 < B := by omega
  have hNreg : q.N ∉ regNames r := hq.avoid _ (by simp [RNames.list])
  have hRreg : cn.R ∉ regNames r := hcn.avoid _ (by simp [CNames.list])
  have hNfr := not_reg_frame hNreg
  have hRfr := not_reg_frame hRreg
  have htfr := not_reg_frame hz.t_reg
  have hzfr := not_reg_frame hz.z_reg
  have hcv : inStart N 0 ≤ inStart N i := inStart_zero_le N i
  have hcfit : inStart N i + N ≤ S := (inStart_le hi).trans hfitS
  have hvalid := valid_of_below hd hb hcv hcfit
  -- the coefficient address
  have hcb : (coeffBase q zn).evalB B τ = some (inStart N i) := by
    unfold coeffBase
    exact evalB_inBase q (evalB_var_eq hI.t (by omega)) hI.N (by omega)
  have hl0 : ∀ y ∈ [q.N, zn.t], y ∉ regNames r := by
    intro y hy
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact hNreg
    · exact hz.t_reg
  -- 1. the row value
  obtain ⟨τ₁, hrun₁, hS₁, hval₁, hoth₁, hvars₁, harr₁, hinp₁, hout₁⟩ :=
    rowCom_run M rs hvalid hdB (coeffBase q zn) [q.N, zn.t] hl0 (coeffBase_varsIn q zn) hS hcb
      hI.one hI.zero
  have hrowval : val F r q.WS τ₁ (rs.out n d) =
      denseEval x (Problem18ArrayElimination20260929.read (rows[i]'hi)) := by
    rw [hval₁]
    have hx : (fun j : Fin n => val F r q.WS τ (rs.X + j.val)) = x := funext hI.coords
    have hcf : (fun k : Fin (boundedExponents n d).length => val F r q.WS τ (inStart N i + k.val)) =
        Problem18ArrayElimination20260929.read (rows[i]'hi) := funext (fun k => hI.inputs i hi k)
    rw [hx, hcf]
  -- 2. compare with zero
  have hzero₁ : val F r q.WS τ₁ 0 = 0 := by
    rw [hoth₁ 0 hpos hd.zero_a0 hd.zero_a1 hd.zero_t hd.zero_p hd.s0_zero.symm hd.s1_zero.symm]
    exact hI.zero
  have hout_lt : rs.out n d < S := sum_lt hvalid _
  obtain ⟨τ₂, hrun₂, hflag₂, hres₂⟩ :=
    slot_eq F r M.eq_spec hS₁ (.lit (rs.out n d)) (.lit 0) (.lit rs.P)
      (evalB_lit (by omega)) (evalB_lit (by omega)) (evalB_lit (by have := hvalid.p; omega))
      trivial trivial trivial hout_lt hpos hvalid.p (sum_ne_p hvalid _).symm hd.zero_p.symm
  rw [hrowval, hzero₁] at hflag₂
  -- 3. clear `z` if the row is nonzero
  have hfB : τ₂.vars r.flag < B := by rw [hflag₂]; split_ifs <;> omega
  have hc : (Cond.eq (.var r.flag) (.lit 0)).evalB B τ₂ = some (τ₂.vars r.flag == 0) :=
    evalB_condEq (evalB_var hfB) (evalB_lit (by omega))
  have hz₂ : τ₂.vars zn.z = τ.vars zn.z := by
    rw [hres₂.vars _ hzfr.1 hzfr.2.1 hzfr.2.2.1 hzfr.2.2.2.1, hvars₁ _ hzfr.1 hzfr.2.1 hzfr.2.2.1
      hzfr.2.2.2.1 hzfr.2.2.2.2]
  have ht₂ : τ₂.vars zn.t = i := by
    rw [hres₂.vars _ htfr.1 htfr.2.1 htfr.2.2.1 htfr.2.2.2.1, hvars₁ _ htfr.1 htfr.2.1 htfr.2.2.1
      htfr.2.2.2.1 htfr.2.2.2.2]
    exact hI.t
  have htake : rows.take (i + 1) = rows.take i ++ [rows[i]'hi] := by
    rw [List.take_succ, List.getElem?_eq_getElem hi]; rfl
  -- the state after the conditional
  obtain ⟨τ₃, hrun₃, hz₃, hv₃, hS₃, hval₃, ha₃, hi₃, ho₃⟩ : ∃ τ₃ : Env,
      Run B (.ite (.eq (.var r.flag) (.lit 0)) (.assign zn.z (.lit 0)) .skip) τ₂ τ₃ 6 ∧
      τ₃.vars zn.z = zFlag x (rows.take (i + 1)) ∧
      (∀ y, y ≠ zn.z → τ₃.vars y = τ₂.vars y) ∧ Slots F r q.WS S B τ₃ ∧
      (∀ s, val F r q.WS τ₃ s = val F r q.WS τ₂ s) ∧ τ₃.arrs = τ₂.arrs ∧ τ₃.inp = τ₂.inp ∧
        τ₃.out = τ₂.out := by
    by_cases hrow : denseEval x (Problem18ArrayElimination20260929.read (rows[i]'hi)) = 0
    · have hf : τ₂.vars r.flag = 1 := by rw [hflag₂, if_pos hrow]
      have hcf : (Cond.eq (.var r.flag) (.lit 0)).evalB B τ₂ = some false := by
        rw [hc, hf]; rfl
      refine ⟨τ₂, (Run.ite_false (c := .assign zn.z (.lit 0)) hcf Run.skip).mono (by
        simp only [Cond.size, Expr.size]; omega), ?_, fun _ _ => rfl, hres₂.slots, fun _ => rfl,
        rfl, rfl, rfl⟩
      rw [hz₂, hI.z]
      unfold zFlag
      have hiff : (∀ v ∈ rows.take (i + 1),
          denseEval x (Problem18ArrayElimination20260929.read v) = 0) ↔
          (∀ v ∈ rows.take i, denseEval x (Problem18ArrayElimination20260929.read v) = 0) := by
        rw [htake]
        simp only [List.mem_append, List.mem_singleton]
        constructor
        · intro h v hv; exact h v (Or.inl hv)
        · intro h v hv
          rcases hv with hv | rfl
          · exact h v hv
          · exact hrow
      simp only [hiff]
    · have hf : τ₂.vars r.flag = 0 := by rw [hflag₂, if_neg hrow]
      have hct : (Cond.eq (.var r.flag) (.lit 0)).evalB B τ₂ = some true := by
        rw [hc, hf]; rfl
      refine ⟨τ₂.setVar zn.z 0, (Run.ite_true (d := Com.skip) hct
        (Run.assign (evalB_lit (n := 0) (by omega)))).mono (by
          simp only [Cond.size, Expr.size]; omega), ?_, ?_,
        Slots.setVar F r hres₂.slots hz.z_reg hz.z_WS 0, fun s => val_setVar F r hz.z_WS _ _ _,
        rfl, rfl, rfl⟩
      · simp only [vars_setVar, if_true]
        unfold zFlag
        have hnot : ¬ (∀ v ∈ rows.take (i + 1),
            denseEval x (Problem18ArrayElimination20260929.read v) = 0) := by
          intro h
          apply hrow
          have hmem : rows[i]'hi ∈ rows.take (i + 1) := by
            rw [htake]; exact List.mem_append_right _ (List.mem_singleton_self _)
          exact h _ hmem
        rw [if_neg hnot]
      · intro y hy; simp only [vars_setVar, if_neg hy]
  -- 4. advance `t`
  have ht₃ : τ₃.vars zn.t = i := by rw [hv₃ _ hz.t_z, ht₂]
  have hrun₄ := Run.assign (B := B) (σ := τ₃) (x := zn.t)
    (evalB_bin (op := Bop.add) (evalB_var_eq ht₃ (by omega)) (evalB_lit hB1)
      (by show i + 1 < B; omega))
  -- values of the untouched slots through the four steps
  have hval_chain : ∀ s < S, s ≠ rs.A0 → s ≠ rs.A1 → s ≠ rs.T → s ≠ rs.P → s ≠ rs.S0 → s ≠ rs.S1 →
      val F r q.WS (τ₃.setVar zn.t (i + 1)) s = val F r q.WS τ s := by
    intro s hs h0 h1 ht hp hs0 hs1
    rw [val_setVar F r hz.t_WS, hval₃, hres₂.vals, hoth₁ s hs h0 h1 ht hp hs0 hs1]
  have hvar_chain : ∀ y, y ∉ clobbered r → y ≠ r.aBase → y ≠ r.bBase → y ≠ r.outBase →
      y ≠ r.exp → y ≠ zn.t → y ≠ zn.z → (τ₃.setVar zn.t (i + 1)).vars y = τ.vars y := by
    intro y hy h1 h2 h3 h4 h5 h6
    rw [vars_setVar, if_neg h5, hv₃ y h6, hres₂.vars y hy h1 h2 h3, hvars₁ y hy h1 h2 h3 h4]
  have hinput_slot : ∀ t' (ht' : t' < rows.length) (k : Fin N),
      inStart N t' + k.val < S ∧ inStart N t' + k.val ≠ rs.A0 ∧ inStart N t' + k.val ≠ rs.A1 ∧
      inStart N t' + k.val ≠ rs.T ∧ inStart N t' + k.val ≠ rs.P ∧ inStart N t' + k.val ≠ rs.S0 ∧
      inStart N t' + k.val ≠ rs.S1 := by
    intro t' ht' k
    have h1 := inStart_le (N := N) ht'
    have h2 := inStart_zero_le N t'
    have hk := k.isLt
    have := hb.a0; have := hb.a1; have := hb.t; have := hb.p; have := hb.s0; have := hb.s1
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  have hcoord_slot : ∀ j : Fin n, rs.X + j.val < S := by
    intro j
    have := j.isLt; have := hb.x; have := inStart_zero_le N rows.length
    omega
  refine ⟨τ₃.setVar zn.t (i + 1), ?_, ?_⟩
  · rw [coeffBase_size] at hrun₁
    have h := hrun₁.seq (hrun₂.seq (hrun₃.seq hrun₄))
    refine h.mono ?_
    simp only [rowBodyCost, Expr.size]
    omega
  · refine ⟨by simp [vars_setVar], Slots.setVar F r hS₃ hz.t_reg hz.t_WS _, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hvar_chain _ hNfr.1 hNfr.2.1 hNfr.2.2.1 hNfr.2.2.2.1 hNfr.2.2.2.2 hz.t_N.symm
        hz.z_N.symm]
      exact hI.N
    · rw [hvar_chain _ hRfr.1 hRfr.2.1 hRfr.2.2.1 hRfr.2.2.2.1 hRfr.2.2.2.2 hz.t_R.symm
        hz.z_R.symm]
      exact hI.R
    · intro t' ht' k
      obtain ⟨hs, h0, h1, ht, hp, hs0, hs1⟩ := hinput_slot t' ht' k
      rw [hval_chain _ hs h0 h1 ht hp hs0 hs1]
      exact hI.inputs t' ht' k
    · intro j
      rw [hval_chain _ (hcoord_slot j) (hd.a0_x _ j.isLt).symm (hd.a1_x _ j.isLt).symm
        (hd.t_x _ j.isLt).symm (hd.p_x _ j.isLt).symm (hd.s0_x _ j.isLt).symm
        (hd.s1_x _ j.isLt).symm]
      exact hI.coords j
    · rw [hval_chain _ hvalid.mono.one hd.one_a0 hd.one_a1 hd.one_t hd.one_p hd.one_s0 hd.one_s1]
      exact hI.one
    · rw [hval_chain _ hpos hd.zero_a0 hd.zero_a1 hd.zero_t hd.zero_p hd.s0_zero.symm
        hd.s1_zero.symm]
      exact hI.zero
    · rw [vars_setVar, if_neg hz.t_z.symm]
      exact hz₃
    · intro s hs h0 h1 ht hp hs0 hs1
      rw [hval_chain s hs h0 h1 ht hp hs0 hs1]
      exact hI.others s hs h0 h1 ht hp hs0 hs1
    · intro y hy h1 h2 h3 h4 h5 h6
      rw [hvar_chain y hy h1 h2 h3 h4 h5 h6]
      exact hI.vars y hy h1 h2 h3 h4 h5 h6
    · intro arr h1 h2
      show τ₃.arrs arr = σ.arrs arr
      rw [ha₃, hres₂.arrays, harr₁ arr h1 h2]
      exact hI.arrays arr h1 h2
    · show τ₃.inp = σ.inp
      rw [hi₃, hres₂.inp, hinp₁]; exact hI.inp
    · show τ₃.out = σ.out
      rw [ho₃, hres₂.out, hout₁]; exact hI.out

/-- **The loop.**  Ends in the invariant at `i = rows.length`. -/
theorem rowsZero_run (q : RNames) (cn : CNames) (zn : ZNames) (rs : RowSlots) {n d : ℕ}
    (rows : List (DenseInput n d K)) {S B : ℕ} {σ : Env}
    (hz : zn.Valid r q cn) (hd : RowDistinct rs n) (hb : RowBelow rs n (inStart (boxSize n d) 0))
    (hdB : d < B) (hL : Loaded F r q cn d rows σ) (hP : Pre F r q cn B S σ)
    (hone : val F r q.WS σ rs.ONE = 1) :
    ∃ τ : Env, Run B (rowsZeroCom M q cn zn rs n d) σ τ (rowsZeroCost M n d rows.length) ∧
      Inv F r q cn zn rs rows S B σ (fun j : Fin n => val F r q.WS σ (rs.X + j.val)) rows.length τ := by
  obtain ⟨hN, hR, hin⟩ := hL
  obtain ⟨hS, hz0, hq, hcn, hRB, hfit⟩ := hP
  rw [hN, hR] at hfit
  rw [hR] at hRB
  have hSB := hS.slots_word
  have hpos : 0 < S := by
    have := hb.a0; have := inStart_zero_le (boxSize n d) rows.length; omega
  have hB1 : 1 < B := by omega
  set R := rows.length with hRdef
  set x : Fin n → K := fun j => val F r q.WS σ (rs.X + j.val) with hxdef
  -- initialisation
  have h1 := Run.assign (B := B) (σ := σ) (x := zn.z) (evalB_lit (n := 1) hB1)
  have h2 := Run.assign (B := B) (σ := (σ.setVar zn.z 1)) (x := zn.t)
    (evalB_lit (n := 0) (by omega))
  set σ₂ := (σ.setVar zn.z 1).setVar zn.t 0 with hσ₂
  have hI0 : Inv F r q cn zn rs rows S B σ x 0 σ₂ := by
    refine ⟨by simp [σ₂, vars_setVar], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
    · exact Slots.setVar F r (Slots.setVar F r hS hz.z_reg hz.z_WS 1) hz.t_reg hz.t_WS 0
    · simp only [σ₂, vars_setVar, if_neg hz.t_N.symm, if_neg hz.z_N.symm]; exact hN
    · simp only [σ₂, vars_setVar, if_neg hz.t_R.symm, if_neg hz.z_R.symm]; exact hR
    · intro t ht k
      rw [val_setVar F r hz.t_WS, val_setVar F r hz.z_WS]; exact hin t ht k
    · intro j
      rw [val_setVar F r hz.t_WS, val_setVar F r hz.z_WS]
    · rw [val_setVar F r hz.t_WS, val_setVar F r hz.z_WS]; exact hone
    · rw [val_setVar F r hz.t_WS, val_setVar F r hz.z_WS]; exact hz0
    · simp [σ₂, vars_setVar, hz.t_z.symm, zFlag]
    · intro s _ _ _ _ _ _ _
      rw [val_setVar F r hz.t_WS, val_setVar F r hz.z_WS]
    · intro y _ _ _ _ _ h5 h6
      simp only [σ₂, vars_setVar, if_neg h5, if_neg h6]
    · intro arr _ _; rfl
  -- the loop
  let I : Env → Prop := fun τ => ∃ i, i ≤ R ∧ Inv F r q cn zn rs rows S B σ x i τ
  let V : Env → ℕ := fun τ => R - τ.vars zn.t
  have hdef : ∀ τ, I τ → ∃ v, (Cond.lt (.var zn.t) (.var cn.R)).evalB B τ = some v := by
    rintro τ ⟨i, hi, hI⟩
    exact ⟨_, evalB_condLt (evalB_var_eq hI.t (by omega)) (evalB_var_eq hI.R hRB)⟩
  have hstep : ∀ τ, I τ → (Cond.lt (.var zn.t) (.var cn.R)).evalB B τ = some true →
      ∃ τ', Run B (rowBody M q zn rs n d) τ τ' (rowBodyCost M n d) ∧ I τ' ∧ V τ' < V τ := by
    rintro τ ⟨i, hi, hI⟩ hc
    have hilt : i < R := by
      rw [evalB_condLt (evalB_var_eq hI.t (by omega)) (evalB_var_eq hI.R hRB)] at hc
      simpa using hc
    obtain ⟨τ', hrun, hI'⟩ :=
      rowBody_step M q cn zn rs rows x hq hcn hz hd hb hdB hfit hRB hI hilt
    refine ⟨τ', hrun, ⟨i + 1, hilt, hI'⟩, ?_⟩
    show R - τ'.vars zn.t < R - τ.vars zn.t
    rw [hI'.t, hI.t]; omega
  obtain ⟨τ, hrunW, ⟨i, hi, hI⟩, hfalse⟩ :=
    Run.while_count (B := B) (b := Cond.lt (.var zn.t) (.var cn.R)) (c := rowBody M q zn rs n d)
      I V (rowBodyCost M n d) hdef hstep ⟨0, Nat.zero_le _, hI0⟩
  have hie : i = R := by
    rw [evalB_condLt (evalB_var_eq hI.t (by omega)) (evalB_var_eq hI.R hRB)] at hfalse
    have : ¬ i < R := by simpa using hfalse
    omega
  have hV : V σ₂ = R := by
    show R - σ₂.vars zn.t = R
    simp [σ₂, vars_setVar]
  have hbsz : (Cond.lt (.var zn.t) (.var cn.R)).size = 3 := rfl
  have hco : 1 + 3 + rowBodyCost M n d = rowBodyCost M n d + 4 := by omega
  rw [hV, hbsz, hco] at hrunW
  refine ⟨τ, ?_, hie ▸ hI⟩
  have h := h1.seq (h2.seq hrunW)
  refine h.mono ?_
  simp only [rowsZeroCost, Expr.size]
  omega

/-- The final flag. -/
theorem rowsZero_flag (q : RNames) (cn : CNames) (zn : ZNames) (rs : RowSlots) {n d : ℕ}
    (rows : List (DenseInput n d K)) {S B : ℕ} {σ τ : Env} (x : Fin n → K)
    (hI : Inv F r q cn zn rs rows S B σ x rows.length τ) :
    τ.vars zn.z = zFlag x rows := by
  rw [hI.z, List.take_length]

end Mathproof.Problem18ClaudeRowsZeroCom20261001
end

-- Module 1151/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeDigitsCom20261001
section
/-! # Writing the base-`p` digits of a register into a slot

The first routine of the small-field enumeration program: given a register `m` holding a number
below `B`, write its base-`p` digits into the `e` cells of workspace slot `s` (least significant
digit first), so that the slot afterwards holds the coefficient vector `j ↦ (m / p^j) % p`.  A
counted loop over `k < e` with the invariant that the first `k` cells are written and the work
register holds `m / p^k`.  Lead module (Claude), 2026-10-02. -/

set_option autoImplicit false

namespace Mathproof.Problem18ClaudeDigitsCom20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18IMPFieldAddition20261001
open Mathproof.Problem18IMPFieldPresentation20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeFieldMacros20261001
open Mathproof.Problem18ClaudeIMPSlots20261001

variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K) (r : FieldNames)

/-- Remainder `w % p` as an expression: `w - p * (w / p)`. -/
def remExpr (w : String) : Expr :=
  .bin .sub (.var w) (.bin .mul (.var r.p) (.bin .div (.var w) (.var r.p)))

/-- One digit step: store the current remainder at cell `k` of the slot, divide, advance. -/
def digitBody (WS w k : String) (s : Expr) : Com :=
  .seq (.store r.mem (.bin .add (addr r WS s) (.var k)) (remExpr r w))
    (.seq (.assign w (.bin .div (.var w) (.var r.p))) (.assign k (.bin .add (.var k) (.lit 1))))

/-- Write the `len` lowest base-`p` digits of register `m` into the cells starting at slot `s`
(`len = r.e` fills one slot; `len = n * r.e` fills `n` consecutive slots). -/
def digitsCom (WS w k m : String) (s len : Expr) : Com :=
  .seq (.assign w (.var m)) (.seq (.assign k (.lit 0))
    (.while (.lt (.var k) len) (digitBody r WS w k s)))

/-- Cost bound of `digitsCom` writing `L` digits. -/
def digitsCost (sz lsz L : Nat) : Nat := (sz + lsz + 25) * L + lsz + 7

theorem remExpr_size (w : String) : (remExpr r w).size = 7 := rfl

theorem digitBody_size_bound (WS w k : String) (s : Expr) :
    1 + (Expr.bin .add (addr r WS s) (.var k)).size + (remExpr r w).size +
      (1 + (Expr.bin .div (.var w) (.var r.p)).size) +
      (1 + (Expr.bin .add (.var k) (.lit 1)).size) = s.size + 22 := by
  simp only [Expr.size, addr_size, remExpr_size]
  omega

/-- The state after `i` digit steps. -/
def digitState (σ : Env) (WS w k : String) (base mv p : Nat) (i : Nat) : Env :=
  { σ with
    vars := fun x => if x = k then i else if x = w then mv / p ^ i else σ.vars x
    arrs := fun a => if a = r.mem then writeValues (σ.arrs r.mem) base (fun j => mv / p ^ j % p) i
      else σ.arrs a }

theorem digitState_vars (σ : Env) (WS w k : String) (base mv p i : Nat) (x : String)
    (hk : x ≠ k) (hw : x ≠ w) : (digitState r σ WS w k base mv p i).vars x = σ.vars x := by
  simp [digitState, hk, hw]

theorem digitState_arrs (σ : Env) (WS w k : String) (base mv p i : Nat) (a : String)
    (ha : a ≠ r.mem) : (digitState r σ WS w k base mv p i).arrs a = σ.arrs a := by
  simp [digitState, ha]

theorem digitState_mem_length (σ : Env) (WS w k : String) (base mv p i : Nat) :
    ((digitState r σ WS w k base mv p i).arrs r.mem).length = (σ.arrs r.mem).length := by
  simp [digitState, writeValues_length]

theorem digitState_zero (σ : Env) (WS w k : String) (base mv p : Nat) :
    (σ.setVar w mv).setVar k 0 = digitState r σ WS w k base mv p 0 := by
  unfold digitState Env.setVar
  congr 1
  · funext x; split_ifs <;> simp_all
  · funext a; split_ifs <;> simp_all [writeValues]

theorem digitState_step (σ : Env) (WS w k : String) (base mv p i : Nat) (hwk : w ≠ k) :
    (((digitState r σ WS w k base mv p i).setArr r.mem (base + i) (mv / p ^ i % p)).setVar w
        (mv / p ^ i / p)).setVar k (i + 1) =
      digitState r σ WS w k base mv p (i + 1) := by
  unfold digitState Env.setArr Env.setVar
  congr 1
  · funext x; split_ifs <;> simp_all [pow_succ, Nat.div_div_eq_div_mul]
  · funext a; split_ifs <;> simp_all [writeValues]

/-- Evaluation of a register whose value is known. -/
theorem evalB_var_of {B : Nat} {σ : Env} {x : String} {v : Nat} (h : σ.vars x = v) (hv : v < B) :
    (Expr.var x).evalB B σ = some v := by
  have := evalB_var (σ := σ) (x := x) (by rw [h]; exact hv)
  rw [h] at this; exact this

/-- Main theorem: digits are written, nothing else changes. -/
theorem digitsCom_run {B : Nat} {σ : Env} (WS w k m : String) (s len : Expr) {sv L : Nat}
    (hs : ∀ τ : Env, (∀ x, x ≠ w → x ≠ k → τ.vars x = σ.vars x) → s.evalB B τ = some sv)
    (hlen : ∀ τ : Env, (∀ x, x ≠ w → x ≠ k → τ.vars x = σ.vars x) → len.evalB B τ = some L)
    (hp : σ.vars r.p = F.p) (he : σ.vars r.e = F.e)
    (hmv : σ.vars m < B)
    (hfit : σ.vars WS + sv * F.e + L ≤ (σ.arrs r.mem).length)
    (hmem : (σ.arrs r.mem).length < B) (hpB : F.p < B) (heB : F.e < B)
    (hwk : w ≠ k) (hwWS : w ≠ WS) (hkWS : k ≠ WS) (hwm : w ≠ m) (hkm : k ≠ m)
    (hwp : w ≠ r.p) (hkp : k ≠ r.p) (hwe : w ≠ r.e) (hke : k ≠ r.e) :
    ∃ τ : Env, Run B (digitsCom r WS w k m s len) σ τ (digitsCost s.size len.size L) ∧
      (∀ j < L, (τ.arrs r.mem).getD (σ.vars WS + sv * F.e + j) 0 = σ.vars m / F.p ^ j % F.p) ∧
      (∀ j < (σ.arrs r.mem).length,
        j < σ.vars WS + sv * F.e ∨ σ.vars WS + sv * F.e + L ≤ j →
          (τ.arrs r.mem).getD j 0 = (σ.arrs r.mem).getD j 0) ∧
      (∀ a, a ≠ r.mem → τ.arrs a = σ.arrs a) ∧
      (τ.arrs r.mem).length = (σ.arrs r.mem).length ∧
      (∀ x, x ≠ w → x ≠ k → τ.vars x = σ.vars x) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  classical
  set base := σ.vars WS + sv * F.e with hbase
  set mv := σ.vars m with hmvdef
  set p := F.p with hpdef
  set e := F.e with hedef
  have h1 : Run B (.assign w (.var m)) σ (σ.setVar w mv) 2 := by
    have := Run.assign (B := B) (σ := σ) (x := w) (evalB_var (x := m) hmv)
    simpa [Expr.size] using this
  have h2 : Run B (.assign k (.lit 0)) (σ.setVar w mv) (digitState r σ WS w k base mv p 0) 2 := by
    have := Run.assign (B := B) (σ := σ.setVar w mv) (x := k) (evalB_lit (n := 0) (by omega))
    rw [digitState_zero r σ WS w k base mv p] at this
    simpa [Expr.size] using this
  have hvars : ∀ i x, x ≠ w → x ≠ k →
      (digitState r σ WS w k base mv p i).vars x = σ.vars x :=
    fun i x hxw hxk => digitState_vars r σ WS w k base mv p i x hxk hxw
  have hmlen : ∀ i, ((digitState r σ WS w k base mv p i).arrs r.mem).length = (σ.arrs r.mem).length :=
    fun i => digitState_mem_length r σ WS w k base mv p i
  have harrs : ∀ i, (digitState r σ WS w k base mv p i).arrs r.mem =
      writeValues (σ.arrs r.mem) base (fun j => mv / p ^ j % p) i := by
    intro i; simp [digitState]
  have hWSv : ∀ i, (digitState r σ WS w k base mv p i).vars WS = σ.vars WS :=
    fun i => hvars i WS hwWS.symm hkWS.symm
  have hpv : ∀ i, (digitState r σ WS w k base mv p i).vars r.p = p :=
    fun i => by rw [hvars i r.p hwp.symm hkp.symm, hp]
  have hev : ∀ i, (digitState r σ WS w k base mv p i).vars r.e = e :=
    fun i => by rw [hvars i r.e hwe.symm hke.symm, he]
  have hkv : ∀ i, (digitState r σ WS w k base mv p i).vars k = i := fun i => by simp [digitState]
  have hwv : ∀ i, (digitState r σ WS w k base mv p i).vars w = mv / p ^ i :=
    fun i => by simp [digitState, hwk]
  have hbaseB : base + L ≤ (σ.arrs r.mem).length := hfit
  have hlenv : ∀ i, len.evalB B (digitState r σ WS w k base mv p i) = some L :=
    fun i => hlen _ (fun x hxw hxk => hvars i x hxw hxk)
  let I : Env → Prop := fun τ => ∃ i, i ≤ L ∧ τ = digitState r σ WS w k base mv p i
  let V : Env → Nat := fun τ => L - τ.vars k
  have hdef : ∀ τ, I τ → ∃ v, (Cond.lt (.var k) len).evalB B τ = some v := by
    rintro τ ⟨i, hi, rfl⟩
    exact ⟨_, evalB_condLt (evalB_var_of (hkv i) (by omega)) (hlenv i)⟩
  have hstep : ∀ τ, I τ → (Cond.lt (.var k) len).evalB B τ = some true →
      ∃ τ', Run B (digitBody r WS w k s) τ τ' (s.size + 22) ∧ I τ' ∧ V τ' < V τ := by
    rintro τ ⟨i, hi, rfl⟩ hc
    have hilt : i < L := by
      rw [evalB_condLt (evalB_var_of (hkv i) (by omega)) (hlenv i)] at hc
      simpa using hc
    have hwB : mv / p ^ i < B := lt_of_le_of_lt (Nat.div_le_self _ _) hmv
    have hsv : s.evalB B (digitState r σ WS w k base mv p i) = some sv :=
      hs _ (fun x hxw hxk => hvars i x hxw hxk)
    have hWS : (Expr.var WS).evalB B (digitState r σ WS w k base mv p i) = some (σ.vars WS) :=
      evalB_var_of (hWSv i) (by omega)
    have hee : (Expr.var r.e).evalB B (digitState r σ WS w k base mv p i) = some e :=
      evalB_var_of (hev i) heB
    have hmul : (Expr.bin .mul s (.var r.e)).evalB B (digitState r σ WS w k base mv p i) =
        some (sv * e) :=
      evalB_bin hsv hee (by change sv * e < B; omega)
    have haddr : (addr r WS s).evalB B (digitState r σ WS w k base mv p i) = some base := by
      unfold addr; exact evalB_bin hWS hmul (by change σ.vars WS + sv * e < B; omega)
    have hkk : (Expr.var k).evalB B (digitState r σ WS w k base mv p i) = some i :=
      evalB_var_of (hkv i) (by omega)
    have hidx : (Expr.bin .add (addr r WS s) (.var k)).evalB B (digitState r σ WS w k base mv p i) =
        some (base + i) :=
      evalB_bin haddr hkk (by change base + i < B; omega)
    have hww : (Expr.var w).evalB B (digitState r σ WS w k base mv p i) = some (mv / p ^ i) :=
      evalB_var_of (hwv i) hwB
    have hpp : (Expr.var r.p).evalB B (digitState r σ WS w k base mv p i) = some p :=
      evalB_var_of (hpv i) hpB
    have hdiv : (Expr.bin .div (.var w) (.var r.p)).evalB B (digitState r σ WS w k base mv p i) =
        some (mv / p ^ i / p) :=
      evalB_bin hww hpp (by change mv / p ^ i / p < B; exact lt_of_le_of_lt (Nat.div_le_self _ _) hwB)
    have hmulp : (Expr.bin .mul (.var r.p) (.bin .div (.var w) (.var r.p))).evalB B
        (digitState r σ WS w k base mv p i) = some (p * (mv / p ^ i / p)) :=
      evalB_bin hpp hdiv (by
        change p * (mv / p ^ i / p) < B
        exact lt_of_le_of_lt (Nat.mul_div_le _ _) hwB)
    have hmod := Nat.mod_add_div (mv / p ^ i) p
    have hsub : mv / p ^ i - p * (mv / p ^ i / p) = mv / p ^ i % p := by omega
    have hrem : (remExpr r w).evalB B (digitState r σ WS w k base mv p i) = some (mv / p ^ i % p) := by
      rw [← hsub]
      exact evalB_bin hww hmulp (by change mv / p ^ i - p * (mv / p ^ i / p) < B; omega)
    have hstore := Run.store (B := B) (σ := digitState r σ WS w k base mv p i) (a := r.mem) hidx hrem
      (by rw [hmlen]; omega)
    set τ₁ := (digitState r σ WS w k base mv p i).setArr r.mem (base + i) (mv / p ^ i % p) with hτ₁
    have hτ₁w : τ₁.vars w = mv / p ^ i := by simp [τ₁, Env.setArr, hwv]
    have hτ₁p : τ₁.vars r.p = p := by simp [τ₁, Env.setArr, hpv]
    have hdiv₁ : (Expr.bin .div (.var w) (.var r.p)).evalB B τ₁ = some (mv / p ^ i / p) := by
      have hw1 : (Expr.var w).evalB B τ₁ = some (mv / p ^ i) := evalB_var_of hτ₁w hwB
      have hp1 : (Expr.var r.p).evalB B τ₁ = some p := evalB_var_of hτ₁p hpB
      exact evalB_bin hw1 hp1 (by change mv / p ^ i / p < B; exact lt_of_le_of_lt (Nat.div_le_self _ _) hwB)
    have hassign1 := Run.assign (B := B) (σ := τ₁) (x := w) hdiv₁
    set τ₂ := τ₁.setVar w (mv / p ^ i / p) with hτ₂
    have hτ₂k : τ₂.vars k = i := by simp [τ₂, τ₁, Env.setVar, Env.setArr, hkv, Ne.symm hwk]
    have hadd₂ : (Expr.bin .add (.var k) (.lit 1)).evalB B τ₂ = some (i + 1) := by
      have hk2 : (Expr.var k).evalB B τ₂ = some i := evalB_var_of hτ₂k (by omega)
      exact evalB_bin hk2 (evalB_lit (by omega)) (by change i + 1 < B; omega)
    have hassign2 := Run.assign (B := B) (σ := τ₂) (x := k) hadd₂
    refine ⟨digitState r σ WS w k base mv p (i + 1), ?_, ⟨i + 1, hilt, rfl⟩, ?_⟩
    · have hrun := hstore.seq (hassign1.seq hassign2)
      have hst := digitState_step r σ WS w k base mv p i hwk
      simp only [τ₂, τ₁] at hrun
      rw [hst] at hrun
      refine hrun.mono ?_
      have := digitBody_size_bound r WS w k s
      omega
    · simp only [V, hkv]; omega
  have hI0 : I (digitState r σ WS w k base mv p 0) := ⟨0, Nat.zero_le _, rfl⟩
  obtain ⟨τ, hrunW, ⟨i, hi, rfl⟩, hfalse⟩ :=
    Run.while_count (B := B) (b := Cond.lt (.var k) len) (c := digitBody r WS w k s) I V
      (s.size + 22) hdef hstep hI0
  have hie : i = L := by
    rw [evalB_condLt (evalB_var_of (hkv i) (by omega)) (hlenv i)] at hfalse
    have : ¬ i < L := by simpa using hfalse
    omega
  have hbsz : (Cond.lt (.var k) len).size = len.size + 2 := by
    simp only [Cond.size, Expr.size]; omega
  have hV : V (digitState r σ WS w k base mv p 0) = L := by
    show L - (digitState r σ WS w k base mv p 0).vars k = L
    rw [hkv, Nat.sub_zero]
  rw [hbsz, hV] at hrunW
  have hco : 1 + (len.size + 2) + (s.size + 22) = s.size + len.size + 25 := by omega
  rw [hco] at hrunW
  refine ⟨digitState r σ WS w k base mv p i, ?_, ?_, ?_, ?_, hmlen i,
    fun x hxw hxk => hvars i x hxw hxk, rfl, rfl⟩
  · have hrun := h1.seq (h2.seq hrunW)
    refine hrun.mono ?_
    simp only [digitsCost]
    omega
  · intro j hj
    rw [harrs]
    exact writeValues_inside _ _ _ _ _ (by omega) (by omega)
  · intro j hj hside
    rw [harrs]
    exact writeValues_outside _ _ _ _ _ hj (by omega)
  · intro a ha
    exact digitState_arrs r σ WS w k base mv p i a ha

end Mathproof.Problem18ClaudeDigitsCom20261001
end

-- Module 1152/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeDigitsSlots20261001
section
/-! # Digits into consecutive slots: the coordinate vector of a counter

`digitsSlotsCom r WS w k m s cnt` writes the `cnt * e` lowest base-`p` digits of register `m` into
slots `s, …, s + cnt - 1` of the workspace.  Slot `s + i` then decodes to
`F.coordinate.symm (digitVec F m i)`, the `i`-th coordinate of the counter value `m` read as a
point of `k^cnt` in the enumeration order of `vector` (`digit F q m i j = (m / q^i % q / p^j) % p
= m / p^(i e + j) % p`).  The workspace invariant is preserved and every other slot is unchanged.
Lead module (Claude), 2026-10-02. -/

set_option autoImplicit false

namespace Mathproof.Problem18ClaudeDigitsSlots20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18IMPFieldAddition20261001
open Mathproof.Problem18IMPFieldPresentation20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeFieldMacros20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ClaudeDigitsCom20261001

variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K) (r : FieldNames)

/-- The `i`-th coordinate vector of the counter value `mv`. -/
def digitVec (mv i : Nat) : Fin F.e → Fin F.p :=
  fun j => ⟨mv / F.p ^ (i * F.e + j.val) % F.p, Nat.mod_lt _ F.prime.pos⟩

/-- The decoded coordinate of slot `s + i` after the digits are written. -/
noncomputable def digitCoord (mv i : Nat) : K := F.coordinate.symm (digitVec F mv i)

theorem decode_digitVec (mv i : Nat) :
    decode F (fun j => (digitVec F mv i j).val) = digitCoord F mv i := by
  unfold digitCoord
  have := (F.coordinate_spec (F.coordinate.symm (digitVec F mv i))).symm
  simpa [decode] using this

/-- Digits of register `m` into `cnt` consecutive slots starting at slot `s`. -/
def digitsSlotsCom (WS w k m : String) (s cnt : Nat) : Com :=
  digitsCom r WS w k m (.lit s) (.bin .mul (.lit cnt) (.var r.e))

/-- Its cost: `digitsCost 1 3 (cnt * e)`. -/
def digitsSlotsCost (cnt e : Nat) : Nat := digitsCost 1 3 (cnt * e)

theorem reg_ne_of_not_mem {x y : String} (hx : x ∉ regNames r) (hy : y ∈ regNames r) : y ≠ x :=
  fun h => hx (h ▸ hy)

theorem mem_regNames_e : r.e ∈ regNames r := by simp [regNames, scalarNames]
theorem mem_regNames_p : r.p ∈ regNames r := by simp [regNames, scalarNames]
theorem mem_regNames_modBase : r.modBase ∈ regNames r := by simp [regNames, scalarNames]
theorem mem_regNames_exp : r.exp ∈ regNames r := by simp [regNames, scalarNames]

/-- **Digits of a counter into slots.** -/
theorem digits_slots {WS w k m : String} {S B : Nat} {σ : Env} (hS : Slots F r WS S B σ)
    (hw : w ∉ regNames r) (hk : k ∉ regNames r) (hwWS : w ≠ WS) (hkWS : k ≠ WS) (hwk : w ≠ k)
    (hwm : w ≠ m) (hkm : k ≠ m) (s cnt : Nat) (hfit : s + cnt ≤ S) (hmv : σ.vars m < B) :
    ∃ τ : Env, Run B (digitsSlotsCom r WS w k m s cnt) σ τ (digitsSlotsCost cnt F.e) ∧
      Slots F r WS S B τ ∧
      (∀ i < cnt, val F r WS τ (s + i) = digitCoord F (σ.vars m) i) ∧
      (∀ t < S, (t < s ∨ s + cnt ≤ t) → val F r WS τ t = val F r WS σ t) ∧
      (∀ x, x ≠ w → x ≠ k → τ.vars x = σ.vars x) ∧
      (∀ a, a ≠ r.mem → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧ τ.out = σ.out := by
  classical
  have hb := hS.base
  have heB := e_lt F r hb
  have hSB := hS.slots_word
  have hlenB := hb.memory_word
  have hfitS := hS.fit
  have hwe : w ≠ r.e := (reg_ne_of_not_mem r hw (mem_regNames_e r)).symm
  have hwp : w ≠ r.p := (reg_ne_of_not_mem r hw (mem_regNames_p r)).symm
  have hwmod : r.modBase ≠ w := reg_ne_of_not_mem r hw (mem_regNames_modBase r)
  have hwx : r.exp ≠ w := reg_ne_of_not_mem r hw (mem_regNames_exp r)
  have hke : k ≠ r.e := (reg_ne_of_not_mem r hk (mem_regNames_e r)).symm
  have hkp : k ≠ r.p := (reg_ne_of_not_mem r hk (mem_regNames_p r)).symm
  have hkmod : r.modBase ≠ k := reg_ne_of_not_mem r hk (mem_regNames_modBase r)
  have hkx : r.exp ≠ k := reg_ne_of_not_mem r hk (mem_regNames_exp r)
  have hpB : F.p < B := by
    have h1 : F.p + 1 ≤ (F.p + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
    have h2 := hb.arithmetic_word
    omega
  have hsB : s < B := by omega
  have hcntB : cnt < B := by omega
  have hsse : s * F.e + cnt * F.e ≤ S * F.e := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hfit
  have hcB : cnt * F.e < B := by omega
  have hbfit : σ.vars WS + s * F.e + cnt * F.e ≤ (σ.arrs r.mem).length := by omega
  obtain ⟨τ, hrun, hin, hout, harr, hlen, hvars, hinp, houtp⟩ :=
    digitsCom_run F r WS w k m (.lit s) (.bin .mul (.lit cnt) (.var r.e)) (sv := s)
      (L := cnt * F.e) (fun _ _ => evalB_lit hsB)
      (fun τ hτ => evalB_bin (evalB_lit hcntB)
        (evalB_var_of (by rw [hτ r.e hwe.symm hke.symm]; exact hb.degree) heB) hcB)
      hb.prime hb.degree hmv hbfit hlenB hpB heB hwk hwWS hkWS hwm hkm hwp hkp hwe hke
  have hWS : τ.vars WS = σ.vars WS := hvars WS hwWS.symm hkWS.symm
  have hmod : τ.vars r.modBase = σ.vars r.modBase := hvars _ hwmod hkmod
  have hscr : τ.arrs r.scratch = σ.arrs r.scratch := harr _ hb.names.2.symm
  -- cells of slots outside `[s, s + cnt)` are untouched
  have hidx_lt : ∀ t, t < S → ∀ j : Fin F.e, σ.vars WS + t * F.e + j.val < (σ.arrs r.mem).length := by
    intro t ht j
    have := Nat.mul_le_mul_right F.e (Nat.succ_le_of_lt ht)
    rw [Nat.succ_mul] at this
    have := j.isLt
    omega
  have hside : ∀ t, (t < s ∨ s + cnt ≤ t) → ∀ j : Fin F.e,
      σ.vars WS + t * F.e + j.val < σ.vars WS + s * F.e ∨
        σ.vars WS + s * F.e + cnt * F.e ≤ σ.vars WS + t * F.e + j.val := by
    intro t ht j
    rcases ht with h | h
    · left
      have := Nat.mul_le_mul_right F.e (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at this
      have := j.isLt
      omega
    · right
      have := Nat.mul_le_mul_right F.e h
      rw [Nat.add_mul] at this
      omega
  have hcell_in : ∀ i, i < cnt → ∀ j : Fin F.e,
      (τ.arrs r.mem).getD (σ.vars WS + (s + i) * F.e + j.val) 0 = (digitVec F (σ.vars m) i j).val := by
    intro i hi j
    have hidx : σ.vars WS + (s + i) * F.e + j.val = σ.vars WS + s * F.e + (i * F.e + j.val) := by
      rw [Nat.add_mul]; omega
    have hlt : i * F.e + j.val < cnt * F.e := by
      have := Nat.mul_le_mul_right F.e (Nat.succ_le_of_lt hi)
      rw [Nat.succ_mul] at this
      have := j.isLt
      omega
    rw [hidx, hin _ hlt]
    rfl
  refine ⟨τ, hrun, ?_, ?_, ?_, hvars, harr, hinp, houtp⟩
  · -- the workspace invariant
    refine ⟨⟨hb.names, ?_, ?_, hb.arithmetic_word, hb.inverse_word, ?_, ?_, ?_, ?_, ?_, ?_,
      hb.priv⟩, hS.ws_reg, ?_, ?_, ?_, hSB⟩
    · rw [hvars _ hwe.symm hke.symm]; exact hb.degree
    · rw [hvars _ hwp.symm hkp.symm]; exact hb.prime
    · rw [hlen]; exact hb.memory_word
    · rw [hscr]; exact hb.scratch_word
    · rw [hscr]; exact hb.scratch_fit
    · rw [hmod, hlen]; exact hb.modulus_fit
    · intro i
      rw [hmod]
      have hfitm := hb.modulus_fit
      have hi := i.isLt
      rw [hout _ (by omega) ?_]
      · exact hb.modulus_value i
      · rcases hS.modulus_apart with h | h
        · left; omega
        · right; omega
    · rw [hvars _ hwx hkx]; exact hb.exp_word
    · rw [hWS, hlen]; exact hfitS
    · rw [hmod, hWS]; exact hS.modulus_apart
    · intro t ht j
      show (τ.arrs r.mem).getD (τ.vars WS + t * F.e + j.val) 0 < F.p
      rw [hWS]
      by_cases hin' : s ≤ t ∧ t < s + cnt
      · obtain ⟨h1, h2⟩ := hin'
        have ht' : t = s + (t - s) := by omega
        rw [ht', hcell_in (t - s) (by omega) j]
        exact (digitVec F (σ.vars m) (t - s) j).isLt
      · have hside' : t < s ∨ s + cnt ≤ t := by omega
        rw [hout _ (hidx_lt t ht j) (hside t hside' j)]
        have := hS.canon t ht j
        exact this
  · -- the written slots
    intro i hi
    unfold val
    have hslice : slice F τ r (τ.vars WS + (s + i) * F.e) = fun j => (digitVec F (σ.vars m) i j).val := by
      funext j
      unfold slice
      rw [hWS]
      exact hcell_in i hi j
    rw [hslice]
    exact decode_digitVec F (σ.vars m) i
  · -- the other slots
    intro t ht hside'
    unfold val
    congr 1
    funext j
    unfold slice
    rw [hWS]
    exact hout _ (hidx_lt t ht j) (hside t hside' j)

end Mathproof.Problem18ClaudeDigitsSlots20261001
end

-- Module 1153/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeDigitSurj20261001
section
/-! # The counter digits are the enumeration's coordinates

`digitCoord F t i = (vector F n t).1 i`: the slot written by the digit routine for counter value `t`
is exactly the `i`-th coordinate of the `t`-th point of the counted enumeration (`CountedFairSampling`),
because `(t / q^i % q / p^j) % p = t / p^(ie + j) % p` for `q = p^e`, `j < e`.  Hence the counter
loop over `t < (p^e)^n` visits every point of `k^n`, and the small-field decision of the reference
(`smallFieldDecide`) is the existence of a counter value at which every row vanishes.
Lead module (Claude), 2026-10-02. -/

set_option autoImplicit false

namespace Mathproof.Problem18ClaudeDigitSurj20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18CountedFairSampling20261001
open Mathproof.Problem18BoundaryFairTrial20261001
open Mathproof.Problem18SmallFieldEnumeration20261001
open Mathproof.Problem18BinaryPower20260930
open Mathproof.Problem18PolynomialCompression20261001
open Mathproof.Problem18MacaulayAlgorithm20260930
open Mathproof.Problem18ClaudeDigitsSlots20261001

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

/-- Reducing modulo `p^e` first does not change the digit `j < e`. -/
theorem mod_pow_div_mod (a p e j : ℕ) (hj : j < e) :
    a % p ^ e / p ^ j % p = a / p ^ j % p := by
  rw [← Nat.mod_mul_right_div_self (a % p ^ e) (p ^ j) p, ← Nat.mod_mul_right_div_self a (p ^ j) p,
    Nat.mod_mod_of_dvd]
  refine ⟨p ^ (e - j - 1), ?_⟩
  rw [mul_assoc, ← pow_succ', ← pow_add]
  congr 1
  omega

theorem digitCoord_eq_vector (n t : ℕ) (i : Fin n) :
    digitCoord F t i.val = (vector F n t).1 i := by
  unfold digitCoord vector
  simp only [Array.getElem_ofFn, Fin.eta, Equiv.symm_apply_apply, binaryPower_correct]
  congr 1
  funext j
  apply Fin.ext
  rw [digit_value]
  simp only [digitVec]
  rw [mod_pow_div_mod _ _ _ _ j.isLt, Nat.div_div_eq_div_mul, ← pow_mul, ← pow_add, mul_comm]

/-- Every point of `k^n` is visited by the counter below `(p^e)^n`. -/
theorem exists_counter (n : ℕ) (x : Fin n → K) :
    ∃ t < (F.p ^ F.e) ^ n, ∀ i : Fin n, digitCoord F t i.val = x i := by
  refine ⟨((vectorEquiv F n) x).val, ((vectorEquiv F n) x).isLt, fun i => ?_⟩
  rw [digitCoord_eq_vector, vector_value, Equiv.symm_apply_apply]

/-- The small-field decision as a counter search. -/
theorem smallFieldDecide_iff_counter {n d : ℕ} (rows : List (DenseInput n d K)) :
    (smallFieldDecide F rows).1 = true ↔
      ∃ t < (F.p ^ F.e) ^ n, ∀ v ∈ rows,
        denseEval (fun i : Fin n => digitCoord F t i.val) (Problem18ArrayElimination20260929.read v) = 0 := by
  rw [smallFieldDecide_correct]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨t, ht, hdig⟩ := exists_counter F n x
    refine ⟨t, ht, ?_⟩
    have : (fun i : Fin n => digitCoord F t i.val) = x := funext hdig
    rw [this]; exact hx
  · rintro ⟨t, _, h⟩
    exact ⟨_, h⟩

end Mathproof.Problem18ClaudeDigitSurj20261001
end

-- Module 1154/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeSmallLoop20261001
section
/-! # The enumeration loop of the small-field branch

`smallLoop`: for the counter `c < Q` (with `Q = (p^e)^n` in a register), write the base-`p` digits of
`c` into the coordinate slots, test every loaded row at that point (`rowsZeroCom`), and set the
answer register if all rows vanish.  The invariant records the answer as `ansFlag F rows i` (some
counter value below `i` is a common zero), which at `i = (p^e)^n` is exactly `smallFieldDecide`.
Lead module (Claude), 2026-10-02. -/

set_option autoImplicit false

namespace Mathproof.Problem18ClaudeSmallLoop20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18IMPFieldPresentation20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeFieldMacros20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ClaudeIMPAxpy20261001
open Mathproof.Problem18ClaudeIMPLoad20261001
open Mathproof.Problem18ClaudeIMPCompress20261001
open Mathproof.Problem18ClaudeIMPLoaded20261001
open Mathproof.Problem18ClaudeRowCom20261001
open Mathproof.Problem18ClaudeRowsZeroCom20261001
open Mathproof.Problem18ClaudeDigitsCom20261001
open Mathproof.Problem18ClaudeDigitsSlots20261001
open Mathproof.Problem18ClaudeDigitSurj20261001
open Mathproof.Problem18ComponentParameters20261001
open Mathproof.Problem18MacaulayAlgorithm20260930
open Mathproof.Problem18PolynomialCompression20261001
open Mathproof.Problem18SmallFieldEnumeration20261001

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {F : FieldPresentation K} {r : FieldNames}
  (M : FieldMacros F r)

/-! ## Names -/

/-- The registers of the enumeration loop. -/
structure SNames where
  c : String
  Q : String
  ans : String
  w : String
  k : String

/-- Validity of the loop registers against the field registers, the workspace records and the row
loop registers. -/
structure SNames.Valid (r : FieldNames) (q : RNames) (cn : CNames) (zn : ZNames) (sn : SNames) :
    Prop where
  c_reg : sn.c ∉ regNames r
  Q_reg : sn.Q ∉ regNames r
  ans_reg : sn.ans ∉ regNames r
  w_reg : sn.w ∉ regNames r
  k_reg : sn.k ∉ regNames r
  c_Q : sn.c ≠ sn.Q
  c_ans : sn.c ≠ sn.ans
  c_w : sn.c ≠ sn.w
  c_k : sn.c ≠ sn.k
  c_t : sn.c ≠ zn.t
  c_z : sn.c ≠ zn.z
  c_WS : sn.c ≠ q.WS
  c_N : sn.c ≠ q.N
  c_R : sn.c ≠ cn.R
  Q_ans : sn.Q ≠ sn.ans
  Q_w : sn.Q ≠ sn.w
  Q_k : sn.Q ≠ sn.k
  Q_t : sn.Q ≠ zn.t
  Q_z : sn.Q ≠ zn.z
  Q_WS : sn.Q ≠ q.WS
  Q_N : sn.Q ≠ q.N
  Q_R : sn.Q ≠ cn.R
  ans_w : sn.ans ≠ sn.w
  ans_k : sn.ans ≠ sn.k
  ans_t : sn.ans ≠ zn.t
  ans_z : sn.ans ≠ zn.z
  ans_WS : sn.ans ≠ q.WS
  ans_N : sn.ans ≠ q.N
  ans_R : sn.ans ≠ cn.R
  w_k : sn.w ≠ sn.k
  w_t : sn.w ≠ zn.t
  w_z : sn.w ≠ zn.z
  w_WS : sn.w ≠ q.WS
  w_N : sn.w ≠ q.N
  w_R : sn.w ≠ cn.R
  k_t : sn.k ≠ zn.t
  k_z : sn.k ≠ zn.z
  k_WS : sn.k ≠ q.WS
  k_N : sn.k ≠ q.N
  k_R : sn.k ≠ cn.R

/-- Extra slot conditions for the coordinate block `[X, X + n)`: it starts after slot `0` and
avoids the constant-one slot. -/
structure CoordBlock (rs : RowSlots) (n : ℕ) : Prop where
  x_pos : 0 < rs.X
  one_x : rs.ONE < rs.X ∨ rs.X + n ≤ rs.ONE

/-! ## The program -/

/-- One counter value: digits into the coordinate slots, all-rows test, answer update, advance. -/
def smallBody (q : RNames) (cn : CNames) (zn : ZNames) (sn : SNames) (rs : RowSlots) (n d : ℕ) :
    Com :=
  .seq (digitsSlotsCom r q.WS sn.w sn.k sn.c rs.X n)
    (.seq (rowsZeroCom M q cn zn rs n d)
      (.seq (.ite (.eq (.var zn.z) (.lit 1)) (.assign sn.ans (.lit 1)) .skip)
        (.assign sn.c (.bin .add (.var sn.c) (.lit 1)))))

/-- Cost bound of one counter value. -/
def smallBodyCost (n d R e : ℕ) : ℕ := digitsSlotsCost n e + rowsZeroCost M n d R + 10

/-- The loop over all counter values below `Q`. -/
def smallLoop (q : RNames) (cn : CNames) (zn : ZNames) (sn : SNames) (rs : RowSlots) (n d : ℕ) :
    Com :=
  .while (.lt (.var sn.c) (.var sn.Q)) (smallBody M q cn zn sn rs n d)

/-- Its cost bound for `Qv` counter values. -/
def smallLoopCost (n d R e Qv : ℕ) : ℕ := (smallBodyCost M n d R e + 4) * Qv + 4

/-! ## The answer flag -/

/-- The coordinates of counter value `t`. -/
noncomputable def coords (F : FieldPresentation K) (n t : ℕ) : Fin n → K :=
  fun j => digitCoord F t j.val

/-- `1` iff some counter value below `i` is a common zero of the rows. -/
noncomputable def ansFlag (F : FieldPresentation K) {n d : ℕ} (rows : List (DenseInput n d K))
    (i : ℕ) : ℕ :=
  if ∃ t < i, zFlag (coords F n t) rows = 1 then 1 else 0

theorem zFlag_eq_one_iff {n d : ℕ} (x : Fin n → K) (rows : List (DenseInput n d K)) :
    zFlag x rows = 1 ↔ ∀ v ∈ rows, denseEval x (Problem18ArrayElimination20260929.read v) = 0 := by
  unfold zFlag
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun h01 => absurd h01 (by norm_num), fun hp => absurd hp h⟩

theorem zFlag_le_one {n d : ℕ} (x : Fin n → K) (rows : List (DenseInput n d K)) :
    zFlag x rows ≤ 1 := by
  unfold zFlag; split_ifs <;> omega

theorem ansFlag_zero (F : FieldPresentation K) {n d : ℕ} (rows : List (DenseInput n d K)) :
    ansFlag F rows 0 = 0 := by
  simp [ansFlag]

theorem ansFlag_succ_of_hit (F : FieldPresentation K) {n d : ℕ} (rows : List (DenseInput n d K))
    (i : ℕ) (h : zFlag (coords F n i) rows = 1) : ansFlag F rows (i + 1) = 1 := by
  unfold ansFlag
  rw [if_pos ⟨i, Nat.lt_succ_self i, h⟩]

theorem ansFlag_succ_of_miss (F : FieldPresentation K) {n d : ℕ} (rows : List (DenseInput n d K))
    (i : ℕ) (h : zFlag (coords F n i) rows ≠ 1) : ansFlag F rows (i + 1) = ansFlag F rows i := by
  unfold ansFlag
  have : (∃ t < i + 1, zFlag (coords F n t) rows = 1) ↔ ∃ t < i, zFlag (coords F n t) rows = 1 := by
    constructor
    · rintro ⟨t, ht, hz⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
      · exact ⟨t, ht, hz⟩
      · exact absurd hz h
    · rintro ⟨t, ht, hz⟩
      exact ⟨t, Nat.lt_succ_of_lt ht, hz⟩
  simp only [this]

/-- **The final flag is the reference decision.** -/
theorem ansFlag_eq_smallFieldDecide (F : FieldPresentation K) {n d : ℕ}
    (rows : List (DenseInput n d K)) :
    ansFlag F rows ((F.p ^ F.e) ^ n) = if (smallFieldDecide F rows).1 then 1 else 0 := by
  unfold ansFlag
  have hiff : (∃ t < (F.p ^ F.e) ^ n, zFlag (coords F n t) rows = 1) ↔
      (smallFieldDecide F rows).1 = true := by
    rw [smallFieldDecide_iff_counter]
    constructor
    · rintro ⟨t, ht, hz⟩
      exact ⟨t, ht, (zFlag_eq_one_iff _ _).mp hz⟩
    · rintro ⟨t, ht, hz⟩
      exact ⟨t, ht, (zFlag_eq_one_iff _ _).mpr hz⟩
  by_cases hb : (smallFieldDecide F rows).1 = true
  · rw [if_pos (hiff.mpr hb), if_pos hb]
  · rw [if_neg (fun h => hb (hiff.mp h)), if_neg hb]

/-! ## The loop invariant -/

/-- The invariant after `i` counter values. -/
structure LoopInv (F : FieldPresentation K) (r : FieldNames) (q : RNames) (cn : CNames) (zn : ZNames)
    (sn : SNames) (rs : RowSlots) {n d : ℕ} (rows : List (DenseInput n d K)) (S B Qv : ℕ) (σ : Env)
    (i : ℕ) (τ : Env) : Prop where
  c : τ.vars sn.c = i
  slots : Slots F r q.WS S B τ
  N : τ.vars q.N = boxSize n d
  R : τ.vars cn.R = rows.length
  Q : τ.vars sn.Q = Qv
  inputs : ∀ t (ht : t < rows.length) (k : Fin (boxSize n d)),
    val F r q.WS τ (inStart (boxSize n d) t + k.val) =
      Problem18ArrayElimination20260929.read (rows[t]'ht) k
  one : val F r q.WS τ rs.ONE = 1
  zero : val F r q.WS τ 0 = 0
  ans : τ.vars sn.ans = ansFlag F rows i
  others : ∀ s < S, s ≠ rs.A0 → s ≠ rs.A1 → s ≠ rs.T → s ≠ rs.P → s ≠ rs.S0 → s ≠ rs.S1 →
    (s < rs.X ∨ rs.X + n ≤ s) → val F r q.WS τ s = val F r q.WS σ s
  vars : ∀ y, y ∉ clobbered r → y ≠ r.aBase → y ≠ r.bBase → y ≠ r.outBase → y ≠ r.exp →
    y ≠ zn.t → y ≠ zn.z → y ≠ sn.c → y ≠ sn.ans → y ≠ sn.w → y ≠ sn.k → τ.vars y = σ.vars y
  arrays : ∀ arr, arr ≠ r.mem → arr ≠ r.scratch → τ.arrs arr = σ.arrs arr
  inp : τ.inp = σ.inp
  out : τ.out = σ.out

theorem evalB_var_at {B : ℕ} {σ : Env} {x : String} {v : ℕ} (h : σ.vars x = v) (hv : v < B) :
    (Expr.var x).evalB B σ = some v := by
  have := evalB_var (σ := σ) (x := x) (by rw [h]; exact hv)
  rw [h] at this; exact this

/-- **One counter value.** -/
theorem smallBody_step (q : RNames) (cn : CNames) (zn : ZNames) (sn : SNames) (rs : RowSlots)
    {n d : ℕ} (rows : List (DenseInput n d K)) {S B Qv : ℕ} {σ : Env}
    (hq : q.Valid r) (hcn : cn.Valid r q) (hz : zn.Valid r q cn) (hsn : sn.Valid r q cn zn)
    (hd : RowDistinct rs n) (hb : RowBelow rs n (inStart (boxSize n d) 0)) (hcb : CoordBlock rs n)
    (hdB : d < B) (hfitS : inStart (boxSize n d) rows.length ≤ S) (hRB : rows.length < B)
    (hQB : Qv < B)
    {i : ℕ} {τ : Env} (hI : LoopInv F r q cn zn sn rs rows S B Qv σ i τ) (hi : i < Qv) :
    ∃ τ' : Env, Run B (smallBody M q cn zn sn rs n d) τ τ' (smallBodyCost M n d rows.length F.e) ∧
      LoopInv F r q cn zn sn rs rows S B Qv σ (i + 1) τ' := by
  set N := boxSize n d with hNdef
  have hS := hI.slots
  have hSB := hS.slots_word
  have hX0 := inStart_zero_le N rows.length
  have hpos : 0 < S := by have := hb.a0; omega
  have hB1 : 1 < B := by omega
  have hNreg : q.N ∉ regNames r := hq.avoid _ (by simp [RNames.list])
  have hRreg : cn.R ∉ regNames r := hcn.avoid _ (by simp [CNames.list])
  have hNfr := not_reg_frame hNreg
  have hRfr := not_reg_frame hRreg
  have hQfr := not_reg_frame hsn.Q_reg
  have hcfr := not_reg_frame hsn.c_reg
  have hansfr := not_reg_frame hsn.ans_reg
  have hXfit : rs.X + n ≤ S := by have := hb.x; omega
  -- 1. digits of the counter into the coordinate slots
  obtain ⟨τ₁, hrun₁, hS₁, hcoord₁, hoth₁, hvars₁, harr₁, hinp₁, hout₁⟩ :=
    digits_slots F r hS hsn.w_reg hsn.k_reg hsn.w_WS hsn.k_WS hsn.w_k hsn.c_w.symm hsn.c_k.symm
      rs.X n hXfit (by rw [hI.c]; omega)
  rw [hI.c] at hcoord₁
  have hv₁ : ∀ y, y ≠ sn.w → y ≠ sn.k → τ₁.vars y = τ.vars y := hvars₁
  -- a slot outside the coordinate block is untouched
  have hout_block : ∀ s, (s < rs.X ∨ rs.X + n ≤ s) → s < S → val F r q.WS τ₁ s = val F r q.WS τ s :=
    fun s hs hS' => hoth₁ s hS' hs
  have hinput_block : ∀ t (ht : t < rows.length) (k : Fin N),
      inStart N t + k.val < S ∧ (inStart N t + k.val < rs.X ∨ rs.X + n ≤ inStart N t + k.val) := by
    intro t ht k
    have h1 := inStart_le (N := N) ht
    have h2 := inStart_zero_le N t
    have hk := k.isLt
    have := hb.x
    exact ⟨by omega, Or.inr (by omega)⟩
  -- 2. the loaded-input and workspace preconditions for the row loop
  have hL₁ : Loaded F r q cn d rows τ₁ := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hv₁ _ hsn.w_N.symm hsn.k_N.symm]; exact hI.N
    · rw [hv₁ _ hsn.w_R.symm hsn.k_R.symm]; exact hI.R
    · intro t ht k
      obtain ⟨hs, hside⟩ := hinput_block t ht k
      rw [hout_block _ hside hs]
      exact hI.inputs t ht k
  have hP₁ : Pre F r q cn B S τ₁ := by
    refine ⟨hS₁, ?_, hq, hcn, ?_, ?_⟩
    · rw [hout_block 0 (Or.inl hcb.x_pos) hpos]; exact hI.zero
    · rw [hv₁ _ hsn.w_R.symm hsn.k_R.symm, hI.R]; exact hRB
    · rw [hv₁ _ hsn.w_N.symm hsn.k_N.symm, hv₁ _ hsn.w_R.symm hsn.k_R.symm, hI.N, hI.R]; exact hfitS
  have hone₁ : val F r q.WS τ₁ rs.ONE = 1 := by
    have hONE : rs.ONE < S := by have := hb.one; omega
    rw [hout_block _ hcb.one_x hONE]; exact hI.one
  -- 3. the all-rows test
  obtain ⟨τ₂, hrun₂, hJ⟩ := rowsZero_run M q cn zn rs rows hz hd hb hdB hL₁ hP₁ hone₁
  have hx : (fun j : Fin n => val F r q.WS τ₁ (rs.X + j.val)) = coords F n i := by
    funext j; exact hcoord₁ j.val j.isLt
  have hzflag : τ₂.vars zn.z = zFlag (coords F n i) rows := by
    rw [rowsZero_flag q cn zn rs rows _ hJ, hx]
  -- 4. the answer update
  have hzB : τ₂.vars zn.z < B := by rw [hzflag]; have := zFlag_le_one (coords F n i) rows; omega
  have hc : (Cond.eq (.var zn.z) (.lit 1)).evalB B τ₂ = some (τ₂.vars zn.z == 1) :=
    evalB_condEq (evalB_var hzB) (evalB_lit hB1)
  have hans₂ : τ₂.vars sn.ans = τ.vars sn.ans := by
    rw [hJ.vars _ hansfr.1 hansfr.2.1 hansfr.2.2.1 hansfr.2.2.2.1 hansfr.2.2.2.2 hsn.ans_t hsn.ans_z,
      hv₁ _ hsn.ans_w hsn.ans_k]
  obtain ⟨τ₃, hrun₃, hans₃, hv₃, hS₃, hval₃, ha₃, hi₃, ho₃⟩ : ∃ τ₃ : Env,
      Run B (.ite (.eq (.var zn.z) (.lit 1)) (.assign sn.ans (.lit 1)) .skip) τ₂ τ₃ 6 ∧
      τ₃.vars sn.ans = ansFlag F rows (i + 1) ∧
      (∀ y, y ≠ sn.ans → τ₃.vars y = τ₂.vars y) ∧ Slots F r q.WS S B τ₃ ∧
      (∀ s, val F r q.WS τ₃ s = val F r q.WS τ₂ s) ∧ τ₃.arrs = τ₂.arrs ∧ τ₃.inp = τ₂.inp ∧
        τ₃.out = τ₂.out := by
    by_cases hhit : zFlag (coords F n i) rows = 1
    · have hct : (Cond.eq (.var zn.z) (.lit 1)).evalB B τ₂ = some true := by
        rw [hc, hzflag, hhit]; rfl
      refine ⟨τ₂.setVar sn.ans 1, (Run.ite_true (d := Com.skip) hct
        (Run.assign (evalB_lit (n := 1) hB1))).mono (by simp only [Cond.size, Expr.size]; omega),
        ?_, ?_, Slots.setVar F r hJ.slots hsn.ans_reg hsn.ans_WS 1,
        fun s => val_setVar F r hsn.ans_WS _ _ _, rfl, rfl, rfl⟩
      · simp only [vars_setVar, if_true]
        rw [ansFlag_succ_of_hit F rows i hhit]
      · intro y hy; simp only [vars_setVar, if_neg hy]
    · have hz0 : zFlag (coords F n i) rows = 0 := by
        have := zFlag_le_one (coords F n i) rows; omega
      have hcf : (Cond.eq (.var zn.z) (.lit 1)).evalB B τ₂ = some false := by
        rw [hc, hzflag, hz0]; rfl
      refine ⟨τ₂, (Run.ite_false (c := .assign sn.ans (.lit 1)) hcf Run.skip).mono (by
        simp only [Cond.size, Expr.size]; omega), ?_, fun _ _ => rfl, hJ.slots, fun _ => rfl,
        rfl, rfl, rfl⟩
      rw [hans₂, hI.ans, ansFlag_succ_of_miss F rows i hhit]
  -- 5. advance the counter
  have hc₃ : τ₃.vars sn.c = i := by
    rw [hv₃ _ hsn.c_ans, hJ.vars _ hcfr.1 hcfr.2.1 hcfr.2.2.1 hcfr.2.2.2.1 hcfr.2.2.2.2 hsn.c_t
      hsn.c_z, hv₁ _ hsn.c_w hsn.c_k]
    exact hI.c
  have hrun₄ := Run.assign (B := B) (σ := τ₃) (x := sn.c)
    (evalB_bin (op := Bop.add) (evalB_var_at hc₃ (by omega)) (evalB_lit hB1)
      (by show i + 1 < B; omega))
  -- frames through the four steps
  have hvar_chain : ∀ y, y ∉ clobbered r → y ≠ r.aBase → y ≠ r.bBase → y ≠ r.outBase →
      y ≠ r.exp → y ≠ zn.t → y ≠ zn.z → y ≠ sn.c → y ≠ sn.ans → y ≠ sn.w → y ≠ sn.k →
      (τ₃.setVar sn.c (i + 1)).vars y = τ.vars y := by
    intro y hy h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    rw [vars_setVar, if_neg h7, hv₃ y h8, hJ.vars y hy h1 h2 h3 h4 h5 h6, hv₁ y h9 h10]
  have hval_chain : ∀ s < S, s ≠ rs.A0 → s ≠ rs.A1 → s ≠ rs.T → s ≠ rs.P → s ≠ rs.S0 → s ≠ rs.S1 →
      (s < rs.X ∨ rs.X + n ≤ s) → val F r q.WS (τ₃.setVar sn.c (i + 1)) s = val F r q.WS τ s := by
    intro s hs h0 h1 ht hp hs0 hs1 hside
    rw [val_setVar F r hsn.c_WS, hval₃, hJ.others s hs h0 h1 ht hp hs0 hs1, hout_block s hside hs]
  have hval_in : ∀ s < S, s ≠ rs.A0 → s ≠ rs.A1 → s ≠ rs.T → s ≠ rs.P → s ≠ rs.S0 → s ≠ rs.S1 →
      val F r q.WS (τ₃.setVar sn.c (i + 1)) s = val F r q.WS τ₁ s := by
    intro s hs h0 h1 ht hp hs0 hs1
    rw [val_setVar F r hsn.c_WS, hval₃, hJ.others s hs h0 h1 ht hp hs0 hs1]
  have hcoord_slot : ∀ j : Fin n, rs.X + j.val < S := by
    intro j; have := j.isLt; omega
  refine ⟨τ₃.setVar sn.c (i + 1), ?_, ?_⟩
  · have h := hrun₁.seq (hrun₂.seq (hrun₃.seq hrun₄))
    refine h.mono ?_
    simp only [smallBodyCost, Expr.size]
    omega
  · refine ⟨by simp [vars_setVar], Slots.setVar F r hS₃ hsn.c_reg hsn.c_WS _, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hvar_chain _ hNfr.1 hNfr.2.1 hNfr.2.2.1 hNfr.2.2.2.1 hNfr.2.2.2.2 hz.t_N.symm hz.z_N.symm
        hsn.c_N.symm hsn.ans_N.symm hsn.w_N.symm hsn.k_N.symm]
      exact hI.N
    · rw [hvar_chain _ hRfr.1 hRfr.2.1 hRfr.2.2.1 hRfr.2.2.2.1 hRfr.2.2.2.2 hz.t_R.symm hz.z_R.symm
        hsn.c_R.symm hsn.ans_R.symm hsn.w_R.symm hsn.k_R.symm]
      exact hI.R
    · rw [hvar_chain _ hQfr.1 hQfr.2.1 hQfr.2.2.1 hQfr.2.2.2.1 hQfr.2.2.2.2 hsn.Q_t hsn.Q_z
        hsn.c_Q.symm hsn.Q_ans hsn.Q_w hsn.Q_k]
      exact hI.Q
    · intro t ht k
      obtain ⟨hs, hside⟩ := hinput_block t ht k
      have h1 := inStart_zero_le N t
      have := hb.a0; have := hb.a1; have := hb.t; have := hb.p; have := hb.s0; have := hb.s1
      rw [hval_chain _ hs (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hside]
      exact hI.inputs t ht k
    · have hONE : rs.ONE < S := by have := hb.one; omega
      rw [hval_chain _ hONE hd.one_a0 hd.one_a1 hd.one_t hd.one_p hd.one_s0 hd.one_s1 hcb.one_x]
      exact hI.one
    · rw [hval_chain _ hpos hd.zero_a0 hd.zero_a1 hd.zero_t hd.zero_p hd.s0_zero.symm
        hd.s1_zero.symm (Or.inl hcb.x_pos)]
      exact hI.zero
    · rw [vars_setVar, if_neg hsn.c_ans.symm]
      exact hans₃
    · intro s hs h0 h1 ht hp hs0 hs1 hside
      rw [hval_chain s hs h0 h1 ht hp hs0 hs1 hside]
      exact hI.others s hs h0 h1 ht hp hs0 hs1 hside
    · intro y hy h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
      rw [hvar_chain y hy h1 h2 h3 h4 h5 h6 h7 h8 h9 h10]
      exact hI.vars y hy h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    · intro arr h1 h2
      show τ₃.arrs arr = σ.arrs arr
      rw [ha₃, hJ.arrays arr h1 h2, harr₁ arr h1]
      exact hI.arrays arr h1 h2
    · show τ₃.inp = σ.inp
      rw [hi₃, hJ.inp, hinp₁]; exact hI.inp
    · show τ₃.out = σ.out
      rw [ho₃, hJ.out, hout₁]; exact hI.out

/-- **The loop.**  From the invariant at `0` to the invariant at `Qv`. -/
theorem smallLoop_run (q : RNames) (cn : CNames) (zn : ZNames) (sn : SNames) (rs : RowSlots)
    {n d : ℕ} (rows : List (DenseInput n d K)) {S B Qv : ℕ} {σ σ₀ : Env}
    (hq : q.Valid r) (hcn : cn.Valid r q) (hz : zn.Valid r q cn) (hsn : sn.Valid r q cn zn)
    (hd : RowDistinct rs n) (hb : RowBelow rs n (inStart (boxSize n d) 0)) (hcb : CoordBlock rs n)
    (hdB : d < B) (hfitS : inStart (boxSize n d) rows.length ≤ S) (hRB : rows.length < B)
    (hQB : Qv < B) (hI0 : LoopInv F r q cn zn sn rs rows S B Qv σ 0 σ₀) :
    ∃ τ : Env, Run B (smallLoop M q cn zn sn rs n d) σ₀ τ
        (smallLoopCost M n d rows.length F.e Qv) ∧
      LoopInv F r q cn zn sn rs rows S B Qv σ Qv τ := by
  let I : Env → Prop := fun τ => ∃ i, i ≤ Qv ∧ LoopInv F r q cn zn sn rs rows S B Qv σ i τ
  let V : Env → ℕ := fun τ => Qv - τ.vars sn.c
  have hdef : ∀ τ, I τ → ∃ v, (Cond.lt (.var sn.c) (.var sn.Q)).evalB B τ = some v := by
    rintro τ ⟨i, hi, hI⟩
    exact ⟨_, evalB_condLt (evalB_var_at hI.c (by omega)) (evalB_var_at hI.Q hQB)⟩
  have hstep : ∀ τ, I τ → (Cond.lt (.var sn.c) (.var sn.Q)).evalB B τ = some true →
      ∃ τ', Run B (smallBody M q cn zn sn rs n d) τ τ' (smallBodyCost M n d rows.length F.e) ∧
        I τ' ∧ V τ' < V τ := by
    rintro τ ⟨i, hi, hI⟩ hc
    have hilt : i < Qv := by
      rw [evalB_condLt (evalB_var_at hI.c (by omega)) (evalB_var_at hI.Q hQB)] at hc
      simpa using hc
    obtain ⟨τ', hrun, hI'⟩ :=
      smallBody_step M q cn zn sn rs rows hq hcn hz hsn hd hb hcb hdB hfitS hRB hQB hI hilt
    refine ⟨τ', hrun, ⟨i + 1, hilt, hI'⟩, ?_⟩
    show Qv - τ'.vars sn.c < Qv - τ.vars sn.c
    rw [hI'.c, hI.c]; omega
  obtain ⟨τ, hrunW, ⟨i, hi, hI⟩, hfalse⟩ :=
    Run.while_count (B := B) (b := Cond.lt (.var sn.c) (.var sn.Q))
      (c := smallBody M q cn zn sn rs n d) I V (smallBodyCost M n d rows.length F.e) hdef hstep
      ⟨0, Nat.zero_le _, hI0⟩
  have hie : i = Qv := by
    rw [evalB_condLt (evalB_var_at hI.c (by omega)) (evalB_var_at hI.Q hQB)] at hfalse
    have : ¬ i < Qv := by simpa using hfalse
    omega
  have hV : V σ₀ = Qv := by
    show Qv - σ₀.vars sn.c = Qv
    rw [hI0.c, Nat.sub_zero]
  have hbsz : (Cond.lt (.var sn.c) (.var sn.Q)).size = 3 := rfl
  have hco : 1 + 3 + smallBodyCost M n d rows.length F.e = smallBodyCost M n d rows.length F.e + 4 := by
    omega
  rw [hV, hbsz, hco] at hrunW
  refine ⟨τ, ?_, hie ▸ hI⟩
  refine hrunW.mono ?_
  simp only [smallLoopCost]
  omega

end Mathproof.Problem18ClaudeSmallLoop20261001
end

-- Module 1166/1686: Mathproof.Meta.Problem18AffinePlaceSpecialization20261001
-- End of third-party portion.
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Actual specialization of regular affine coordinates at a rational place.
No chosen rational point or assumed specialization map is a premise.
-/
noncomputable section
namespace Mathproof.Problem18AffinePlaceSpecialization20261001
open FunctionField MvPolynomial
open Mathproof.Problem18RationalPlaceDescent20260930

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

def residueToBase (P : Place k F) (hP : P.degree = 1) : P.toValuationSubring →ₐ[k] k :=
  (AlgEquiv.ofBijective (Algebra.ofId k P.residueField)
    ⟨(algebraMap k P.residueField).injective, (degree_one_iff_surjective P).mp hP⟩).symm.toAlgHom.comp
      (IsScalarTower.toAlgHom k P.toValuationSubring P.residueField)

/-- One point simultaneously satisfies every polynomial relation of the coordinates. -/
theorem exists_affine_specialization {ι : Type*} (P : Place k F) (hP : P.degree = 1)
    (y : ι → F) (hy : ∀ i, y i ∈ P) :
    ∃ x : ι → k, ∀ f : MvPolynomial ι k, aeval y f = 0 → eval x f = 0 := by
  classical
  letI : IsScalarTower k P.toValuationSubring F := .of_algebraMap_eq fun _ => rfl
  let z : ι → P.toValuationSubring := fun i => ⟨y i, hy i⟩
  let r := residueToBase P hP
  let inc := IsScalarTower.toAlgHom k P.toValuationSubring F
  have he : inc.comp (aeval z) = aeval y := by
    ext i
    simp [inc, z]
  have hr : r.comp (aeval z) = aeval (fun i => r (z i)) := by
    ext i
    simp
  refine ⟨fun i => r (z i), ?_⟩
  intro f hf
  have hz : aeval z f = 0 := by
    apply Subtype.val_injective
    change inc (aeval z f) = inc 0
    rw [map_zero]
    change (inc.comp (aeval z)) f = 0
    rw [he]
    exact hf
  have hx := congrArg r hz
  rw [map_zero] at hx
  change (r.comp (aeval z)) f = 0 at hx
  rw [hr] at hx
  simpa only [MvPolynomial.aeval_eq_eval] using hx

/-- Specialization preserves the entire input system, including inconsistent constants. -/
theorem rational_point_of_regular_place {ι : Type*} (P : Place k F) (hP : P.degree = 1)
    (y : ι → F) (hy : ∀ i, y i ∈ P) (S : Set (MvPolynomial ι k))
    (hS : ∀ f ∈ S, aeval y f = 0) : ∃ x : ι → k, ∀ f ∈ S, eval x f = 0 := by
  obtain ⟨x, hx⟩ := exists_affine_specialization P hP y hy
  exact ⟨x, fun f hf => hx f (hS f hf)⟩

end Mathproof.Problem18AffinePlaceSpecialization20261001
end
end

-- Module 1167/1686: Mathproof.Meta.Problem18AffinePoleAvoidance20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Effective conversion of rational-place counts to affine rational solutions.
The exceptional set is the support of an actual effective pole divisor, and its
cardinality is proved bounded by that divisor's degree.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18AffinePoleAvoidance20261001
open FunctionField FunctionField.Chart MvPolynomial
open Mathproof.Problem18MonicFunctionFieldPoleBound20260930
open Mathproof.Problem18AffinePlaceSpecialization20261001
open scoped Polynomial RatFunc WithZero BigOperators

variable (k F : Type*) [Field k] [Field F]
variable [Algebra k F] [Algebra k[X] F] [Algebra k⟮X⟯ F]
  [IsScalarTower k k[X] F] [IsScalarTower k[X] k⟮X⟯ F]
  [_root_.FunctionField k F] [Algebra.IsSeparable k⟮X⟯ F]
  [FunctionField.IsFullConstantField k F]

theorem effective_support_card_le_degree (D : DivisorA k F) (hD : 0 ≤ D) :
    (D.support.card : ℤ) ≤ deg k F D := by
  classical
  calc
    (D.support.card : ℤ) = ∑ v ∈ D.support, (1 : ℤ) := by simp
    _ ≤ ∑ v ∈ D.support, D v * (placeDegree k F v : ℤ) := by
      apply Finset.sum_le_sum
      intro v hv
      have hc : 1 ≤ D v := by
        have hn := Finsupp.mem_support_iff.mp hv
        have hp := hD v
        change 0 ≤ D v at hp
        omega
      have hd : (1 : ℤ) ≤ placeDegree k F v := by
        exact_mod_cast placeDegree_pos k F v
      nlinarith
    _ = deg k F D := rfl

/-- Enough actual rational places leave one outside the actual pole support. -/
theorem exists_rational_chart_outside (D : DivisorA k F) (hD : 0 ≤ D)
    (hcount : deg k F D < (Nat.card {P : Place k F // P.degree = 1} : ℤ)) :
    ∃ v : PlaceA k F, placeDegree k F v = 1 ∧ v ∉ D.support := by
  classical
  by_contra h
  push_neg at h
  let f : {P : Place k F // P.degree = 1} → D.support := fun P =>
    ⟨(chartToPlace k F).symm P.val, h _ (by rw [placeDegree_eq, Equiv.apply_symm_apply]; exact P.property)⟩
  have hf : Function.Injective f := by
    intro P Q he
    apply Subtype.ext
    apply (chartToPlace k F).symm.injective
    exact congrArg Subtype.val he
  have hc : Nat.card {P : Place k F // P.degree = 1} ≤ D.support.card := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using Nat.card_le_card_of_injective f hf
  have hs := effective_support_card_le_degree k F D hD
  have hcZ : (Nat.card {P : Place k F // P.degree = 1} : ℤ) ≤ D.support.card := by
    exact_mod_cast hc
  omega

/-- A point of the normalization away from poles specializes every original equation. -/
theorem affine_point_of_pole_count {ι : Type*} (y : ι → F)
    (D : DivisorA k F) (hD : 0 ≤ D) (hy : ∀ i, polarDivisor k F (y i) ≤ D)
    (S : Set (MvPolynomial ι k)) (hS : ∀ f ∈ S, aeval y f = 0)
    (hcount : deg k F D < (Nat.card {P : Place k F // P.degree = 1} : ℤ)) :
    ∃ x : ι → k, ∀ f ∈ S, eval x f = 0 := by
  obtain ⟨v, hv, hout⟩ := exists_rational_chart_outside k F D hD hcount
  apply rational_point_of_regular_place (chartToPlace k F v)
    (by rwa [← placeDegree_eq]) y ?_ S hS
  intro i
  change y i ∈ (placeValuation k F v).valuationSubring
  rw [Valuation.mem_valuationSubring_iff]
  have hzero : D v = 0 := Finsupp.notMem_support_iff.mp hout
  calc
    placeValuation k F v (y i) ≤ WithZero.exp (polarDivisor k F (y i) v) :=
      valuation_le_exp_polar k F (y i) v
    _ ≤ WithZero.exp (D v) := WithZero.exp_le_exp.mpr (hy i v)
    _ = 1 := by rw [hzero, WithZero.exp_zero]

end Mathproof.Problem18AffinePoleAvoidance20261001
end
end

-- Module 1168/1686: Mathproof.Meta.Problem18NonmonicPoleBound20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Pole bounds from actual nonmonic equations. An original separating coordinate
need not make the affine coordinate ring integral over k[X]; the leading
coefficient's zeros must therefore be counted, not silently discarded. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18NonmonicPoleBound20261001
open FunctionField FunctionField.Chart
open Mathproof.Problem18MonicFunctionFieldPoleBound20260930
open scoped Polynomial RatFunc BigOperators WithZero

variable (k F : Type*) [Field k] [Field F]
variable [Algebra k F] [Algebra k[X] F] [Algebra k⟮X⟯ F]
  [IsScalarTower k k[X] F] [IsScalarTower k[X] k⟮X⟯ F]
  [_root_.FunctionField k F] [Algebra.IsSeparable k⟮X⟯ F]
  [FunctionField.IsFullConstantField k F]

theorem pole_degree_inverse (x : F) :
    deg k F (polarDivisor k F x⁻¹) = deg k F (polarDivisor k F x) := by
  classical
  by_cases hx : x = 0
  · simp [hx]
  have hu : Units.mk0 x⁻¹ (inv_ne_zero hx) = (Units.mk0 x hx)⁻¹ := by ext; rfl
  have hd : polarDivisor k F x⁻¹ = polarDivisor k F x +
      principalDivisorA k F (Additive.ofMul (Units.mk0 x hx)) := by
    unfold polarDivisor
    rw [dif_neg (inv_ne_zero hx), dif_neg hx, hu, ofMul_inv, map_neg]
    ext v
    simp only [Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply, Finsupp.add_apply]
    omega
  rw [hd, deg_add, deg_principalDivisorA_eq_zero, add_zero]

theorem polynomial_polar_bound (p : k[X]) (B : Nat) (hp : p.natDegree ≤ B) :
    polarDivisor k F (algebraMap k[X] F p) ≤ B • polarDivisor k F (XK k F) := by
  apply polar_le_of_valuation_bound k F _ _
    (nsmul_nonneg (polarDivisor_nonneg k F _) B)
  intro v
  exact polynomial_valuation_bound k F B p hp v

/-- The inverse leading coefficient contributes a genuine extra pole divisor. -/
theorem nonmonic_relation_polar_bound {h : Nat} (c : Fin h → k[X]) (a : k[X])
    (ha : a ≠ 0) (B : Nat) (hc : ∀ i, (c i).natDegree ≤ B) (y : F)
    (hroot : algebraMap k[X] F a * y^h +
      ∑ i : Fin h, algebraMap k[X] F (c i) * y^i.val = 0) :
    polarDivisor k F y ≤ B • polarDivisor k F (XK k F) +
      polarDivisor k F (algebraMap k[X] F a)⁻¹ := by
  let b := algebraMap k[X] F a
  have hb : b ≠ 0 := by
    simpa only [b, map_zero] using (FunctionField.algebraMap_injective k F).ne ha
  have hr : y^h + ∑ i : Fin h, (b⁻¹ * algebraMap k[X] F (c i)) * y^i.val = 0 := by
    calc
      _ = b⁻¹ * (b * y^h + ∑ i : Fin h, algebraMap k[X] F (c i) * y^i.val) := by
        rw [mul_add, Finset.mul_sum]
        simp only [← mul_assoc, inv_mul_cancel₀ hb, one_mul]
      _ = 0 := by rw [show b * y^h + _ = 0 from hroot, mul_zero]
  let D := B • polarDivisor k F (XK k F) + polarDivisor k F b⁻¹
  have hD : 0 ≤ D := add_nonneg
    (nsmul_nonneg (polarDivisor_nonneg k F _) B) (polarDivisor_nonneg k F _)
  apply polar_le_of_valuation_bound k F y D hD
  intro v
  apply valuation_root_le_of_monic_coefficient_bound (placeValuation k F v)
    (fun i => b⁻¹ * algebraMap k[X] F (c i)) y (WithZero.exp (D v)) ?_ ?_ hr
  · rw [← WithZero.exp_zero]
    exact WithZero.exp_le_exp.mpr (hD v)
  · intro i
    rw [map_mul]
    calc
      _ ≤ WithZero.exp (polarDivisor k F b⁻¹ v) *
          WithZero.exp ((B : ℤ) * polarDivisor k F (XK k F) v) :=
        mul_le_mul' (valuation_le_exp_polar k F b⁻¹ v)
          (polynomial_valuation_bound k F B (c i) (hc i) v)
      _ = WithZero.exp (D v) := by
        rw [← WithZero.exp_add]
        congr 1
        simp [D, add_comm]

/-- A nonmonic equation with all polynomial coefficients bounded by B gives
the explicit pole-degree bound 2 B [F:k(X)]. -/
theorem nonmonic_relation_pole_degree_bound {h : Nat} (c : Fin h → k[X]) (a : k[X])
    (ha : a ≠ 0) (B : Nat) (hc : ∀ i, (c i).natDegree ≤ B) (haB : a.natDegree ≤ B)
    (y : F) (hroot : algebraMap k[X] F a * y^h +
      ∑ i : Fin h, algebraMap k[X] F (c i) * y^i.val = 0) :
    deg k F (polarDivisor k F y) ≤ 2 * (B : ℤ) * Module.finrank k⟮X⟯ F := by
  have hy := deg_mono k F (nonmonic_relation_polar_bound k F c a ha B hc y hroot)
  have ha' := deg_mono k F (polynomial_polar_bound k F a B haB)
  rw [deg_add, deg_nsmul, deg_polarX_eq_finrank, pole_degree_inverse] at hy
  rw [deg_nsmul, deg_polarX_eq_finrank] at ha'
  linarith

/-- The genus estimate also accepts a nonmonic equation for an actual power-basis
generator; the leading-coefficient contribution accounts for the factor two. -/
theorem nonmonic_power_basis_genus_bound (pb : PowerBasis k⟮X⟯ F)
    {h : Nat} (c : Fin h → k[X]) (a : k[X]) (ha : a ≠ 0) (B : Nat)
    (hc : ∀ i, (c i).natDegree ≤ B) (haB : a.natDegree ≤ B)
    (hroot : algebraMap k[X] F a * pb.gen^h +
      ∑ i : Fin h, algebraMap k[X] F (c i) * pb.gen^i.val = 0) :
    (genus k F : ℤ) ≤ 2 * (B : ℤ) * (pb.dim : ℤ)^3 + 1 - pb.dim := by
  have hp := nonmonic_relation_pole_degree_bound k F c a ha B hc haB pb.gen hroot
  rw [pb.finrank] at hp
  have hg := Problem18FunctionFieldGenusBound20260930.genus_le_power_basis_pole_degree k F pb
  have hm := mul_le_mul_of_nonneg_left hp (sq_nonneg (pb.dim : ℤ))
  nlinarith

/-- Actual nonmonic relations and enough degree-one places give a common affine
zero. The exceptional set is the sum of the actual coordinate pole divisors. -/
theorem affine_point_of_nonmonic_relations {n : Nat} (y : Fin n → F)
    (h : Fin n → Nat) (c : (i : Fin n) → Fin (h i) → k[X]) (a : Fin n → k[X])
    (ha : ∀ i, a i ≠ 0) (B : Nat) (hc : ∀ i j, (c i j).natDegree ≤ B)
    (haB : ∀ i, (a i).natDegree ≤ B)
    (hy : ∀ i, algebraMap k[X] F (a i) * y i ^ h i +
      ∑ j : Fin (h i), algebraMap k[X] F (c i j) * y i ^ j.val = 0)
    (S : Set (MvPolynomial (Fin n) k)) (hS : ∀ f ∈ S, MvPolynomial.aeval y f = 0)
    (hcount : 2 * (n : ℤ) * B * Module.finrank k⟮X⟯ F <
      (Nat.card {P : Place k F // P.degree = 1} : ℤ)) :
    ∃ x : Fin n → k, ∀ f ∈ S, MvPolynomial.eval x f = 0 := by
  classical
  let D := ∑ i : Fin n, polarDivisor k F (y i)
  have hd : deg k F D ≤ 2 * (n : ℤ) * B * Module.finrank k⟮X⟯ F := by
    have hsum : ∀ s : Finset (Fin n),
        deg k F (∑ i ∈ s, polarDivisor k F (y i)) =
          ∑ i ∈ s, deg k F (polarDivisor k F (y i)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [deg_zero]
      | @insert i s hi ih => simp only [Finset.sum_insert hi, deg_add, ih]
    calc
      deg k F D = ∑ i : Fin n, deg k F (polarDivisor k F (y i)) := hsum _
      _ ≤ ∑ _i : Fin n, 2 * (B : ℤ) * Module.finrank k⟮X⟯ F :=
        Finset.sum_le_sum fun i _ =>
          nonmonic_relation_pole_degree_bound k F (c i) (a i) (ha i) B (hc i) (haB i) (y i) (hy i)
      _ = _ := by simp; ring
  apply Problem18AffinePoleAvoidance20261001.affine_point_of_pole_count k F y D
    (Finset.sum_nonneg fun i _ => polarDivisor_nonneg k F (y i)) ?_ S hS (hd.trans_lt hcount)
  intro i
  exact Finset.single_le_sum (fun j _ => polarDivisor_nonneg k F (y j)) (Finset.mem_univ i)

end Mathproof.Problem18NonmonicPoleBound20261001
end
end

-- Module 1169/1686: Mathproof.Meta.Problem18FrobeniusCoordinateDescent20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Constructive mathematical descent of finite coordinate subspaces.

No fixed basis, RREF oracle, trace division or Galois-descent axiom is assumed.
Select independent coordinate functionals, normalize their dual basis, and use
uniqueness of these normalized vectors to prove that every entry is fixed.
The existential basis is proof data, not a claimed executable algorithm.
-/
namespace Mathproof.Problem18FrobeniusCoordinateDescent20261001
open Module

universe u v
variable {ι : Type u} [Fintype ι] {L : Type v} [Field L]

def coordinate (W : Submodule L (ι → L)) (i : ι) : Module.Dual L W :=
  (LinearMap.proj i).comp W.subtype

@[simp] theorem coordinate_apply (W : Submodule L (ι → L)) (i : ι) (w : W) :
    coordinate W i w = w.val i := rfl

theorem coordinate_span (W : Submodule L (ι → L)) :
    Submodule.span L (Set.range (coordinate W)) = ⊤ := by
  classical
  let b := (Pi.basisFun L ι).dualBasis
  have heq : coordinate W = fun i => W.subtype.dualMap (b i) := by
    funext i
    ext w
    simp [coordinate, b, LinearMap.dualMap_apply, Module.Basis.dualBasis_apply]
  rw [heq]
  change Submodule.span L (Set.range (W.subtype.dualMap ∘ b)) = ⊤
  rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr (LinearMap.dualMap_surjective_of_injective W.injective_subtype)

/-- Some subset of the literal coordinates restricts to coordinates on W. -/
theorem exists_coordinate_equiv (W : Submodule L (ι → L)) :
    ∃ (κ : Type u) (a : κ → ι), Function.Injective a ∧
      ∃ e : W ≃ₗ[L] (κ → L), ∀ (w : W) (i : κ), e w i = w.val (a i) := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' L (coordinate W)
  letI : Finite κ := Finite.of_injective a ha
  letI : Fintype κ := Fintype.ofFinite κ
  let b : Module.Basis κ L (Module.Dual L W) := Module.Basis.mk hli (by
    rw [hspan, coordinate_span])
  let e : W ≃ₗ[L] (κ → L) := (Module.evalEquiv L W).trans b.dualBasis.equivFun
  refine ⟨κ, a, ha, e, ?_⟩
  intro w i
  change b.dualBasis.equivFun (Module.evalEquiv L W w) i = w.val (a i)
  rw [b.dualBasis_equivFun]
  change (b i) w = w.val (a i)
  simp [b, Module.Basis.mk_apply, Function.comp_def]

/-- Every stable finite-coordinate subspace has a basis of fixed vectors. -/
theorem exists_fixed_basis (W : Submodule L (ι → L)) (σ : L →+* L)
    (hW : ∀ w : W, (fun j => σ (w.val j)) ∈ W) :
    ∃ (κ : Type u) (_ : Finite κ) (b : Module.Basis κ L W),
      ∀ i j, σ ((b i).val j) = (b i).val j := by
  classical
  obtain ⟨κ, a, ha, e, he⟩ := exists_coordinate_equiv W
  letI : Finite κ := Finite.of_injective a ha
  letI : Fintype κ := Fintype.ofFinite κ
  let b : Module.Basis κ L W := (Pi.basisFun L κ).map e.symm
  have hb (i j : κ) : (b i).val (a j) = if i = j then 1 else 0 := by
    rw [← he]
    simp [b, Module.Basis.map_apply, Pi.basisFun_apply, Pi.single_apply, eq_comm]
  refine ⟨κ, inferInstance, b, ?_⟩
  intro i j
  let w : W := ⟨fun k => σ ((b i).val k), hW (b i)⟩
  have hw : w = b i := by
    apply e.injective
    funext k
    rw [he, he]
    change σ ((b i).val (a k)) = (b i).val (a k)
    rw [hb]
    split_ifs <;> simp
  exact congrArg (fun z : W => z.val j) hw

variable {K : Type*} [Field K] [Fintype K] [Algebra K L] [Algebra.IsAlgebraic K L]

end Mathproof.Problem18FrobeniusCoordinateDescent20261001
end

-- Module 1170/1686: Mathproof.Meta.Problem18FrobeniusPolynomialDescent20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Frobenius descent for actual finite-dimensional polynomial spaces.
The base-field polynomials have the same geometric span, so any degree bound
and ideal-membership property of the original space is preserved.
-/
namespace Mathproof.Problem18FrobeniusPolynomialDescent20261001
open Module MvPolynomial
open Mathproof.Problem18FrobeniusCoordinateDescent20261001

universe u v w
variable {σ : Type u} {K : Type v} {L : Type w}
variable [Field K] [Fintype K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]

noncomputable def coefficientsOn (s : Finset (σ →₀ Nat)) : MvPolynomial σ L →ₗ[L] (s → L) :=
  LinearMap.pi fun m => MvPolynomial.lcoeff L m.val

@[simp] theorem coefficientsOn_apply (s : Finset (σ →₀ Nat))
    (p : MvPolynomial σ L) (m : s) : coefficientsOn s p m = p.coeff m.val := rfl

theorem exists_basis_over_base_of_support (W : Submodule L (MvPolynomial σ L))
    (s : Finset (σ →₀ Nat)) (hs : ∀ p : W, p.val.support ⊆ s)
    (hW : ∀ p : W, MvPolynomial.map
      (FiniteField.frobeniusAlgEquivOfAlgebraic K L).toRingEquiv.toRingHom p.val ∈ W) :
    ∃ (κ : Type u) (_ : Finite κ) (b : Module.Basis κ L W),
      ∀ i, ∃ g : MvPolynomial σ K, MvPolynomial.map (algebraMap K L) g = (b i).val := by
  classical
  let f : W →ₗ[L] (s → L) := (coefficientsOn s).comp W.subtype
  have hf : Function.Injective f := by
    intro p q hpq
    apply Subtype.ext
    apply MvPolynomial.ext
    intro m
    by_cases hm : m ∈ s
    · exact congrFun hpq ⟨m, hm⟩
    · have hp : p.val.coeff m = 0 := notMem_support_iff.mp (fun h => hm (hs p h))
      have hq : q.val.coeff m = 0 := notMem_support_iff.mp (fun h => hm (hs q h))
      rw [hp, hq]
  let V := LinearMap.range f
  let e : W ≃ₗ[L] V := LinearEquiv.ofInjective f hf
  let τ := FiniteField.frobeniusAlgEquivOfAlgebraic K L
  have hV : ∀ z : V, (fun m => τ (z.val m)) ∈ V := by
    rintro ⟨z, p, hp⟩
    let p' : W := ⟨MvPolynomial.map τ.toRingEquiv.toRingHom p.val, hW p⟩
    refine ⟨p', ?_⟩
    funext m
    change (MvPolynomial.map τ.toRingEquiv.toRingHom p.val).coeff m.val = τ (z m)
    rw [coeff_map]
    exact congrArg τ (congrFun hp m)
  obtain ⟨κ, hκ, b, hb⟩ := exists_fixed_basis V τ.toRingEquiv.toRingHom hV
  let b' : Module.Basis κ L W := b.map e.symm
  refine ⟨κ, hκ, b', ?_⟩
  intro i
  have hfixed (m : σ →₀ Nat) : ((b' i).val.coeff m) ^ Fintype.card K = (b' i).val.coeff m := by
    by_cases hm : m ∈ s
    · have hcoord : (b' i).val.coeff m = (b i).val ⟨m, hm⟩ := by
        have h := congrArg (fun z : V => z.val ⟨m, hm⟩) (e.apply_symm_apply (b i))
        exact h
      rw [hcoord]
      exact hb i ⟨m, hm⟩
    · have hz : (b' i).val.coeff m = 0 := notMem_support_iff.mp (fun h => hm (hs (b' i) h))
      rw [hz]
      exact zero_pow (Fintype.card_ne_zero)
  apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
  intro c hc
  obtain ⟨m, hm, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
  exact Mathproof.Problem18ZeroDimFixedComponent20261001.pow_card_fixed_mem_range _ (hfixed m)

/-- A finite-dimensional polynomial space has one finite monomial support. -/
theorem exists_common_support (W : Submodule L (MvPolynomial σ L)) [Module.Finite L W] :
    ∃ s : Finset (σ →₀ Nat), ∀ p : W, p.val.support ⊆ s := by
  classical
  let b := Module.finBasis L W
  let s := Finset.univ.biUnion fun i => (b i).val.support
  have hspan : Submodule.span L (Set.range fun i => (b i).val) = W := by
    change Submodule.span L (Set.range (W.subtype ∘ b)) = W
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  have hle : W ≤ MvPolynomial.restrictSupport L (s : Set (σ →₀ Nat)) := by
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro p ⟨i, rfl⟩
    change (b i).val.support ⊆ s
    intro m hm
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hm⟩
  exact ⟨s, fun p => hle p.property⟩

/-- No extra descent premise: literal Frobenius stability is sufficient. -/
theorem exists_basis_over_base (W : Submodule L (MvPolynomial σ L)) [Module.Finite L W]
    (hW : ∀ p : W, MvPolynomial.map
      (FiniteField.frobeniusAlgEquivOfAlgebraic K L).toRingEquiv.toRingHom p.val ∈ W) :
    ∃ (κ : Type u) (_ : Finite κ) (b : Module.Basis κ L W),
      ∀ i, ∃ g : MvPolynomial σ K, MvPolynomial.map (algebraMap K L) g = (b i).val := by
  obtain ⟨s, hs⟩ := exists_common_support W
  exact exists_basis_over_base_of_support W s hs hW

end Mathproof.Problem18FrobeniusPolynomialDescent20261001
end

-- Module 1171/1686: Mathproof.Meta.Problem18FrobeniusIdealDescent20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Actual bounded equations over the base field for a Frobenius-stable ideal.
The theorem constructs equations, rather than assuming a descent service.
The degree is the supplied cut-out degree, not the degree of an unrelated parent.
-/
namespace Mathproof.Problem18FrobeniusIdealDescent20261001
open MvPolynomial Module
open Mathproof.Problem18FrobeniusPolynomialDescent20261001

universe u v w
variable {σ : Type u} [Finite σ] {K : Type v} {L : Type w}
variable [Field K] [Fintype K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]

omit [Finite σ] [Fintype K] [Algebra K L] [Algebra.IsAlgebraic K L] in
theorem totalDegree_map_field (f : K →+* L) (p : MvPolynomial σ K) :
    (MvPolynomial.map f p).totalDegree = p.totalDegree := by
  classical
  unfold MvPolynomial.totalDegree
  rw [MvPolynomial.support_map_of_injective _ f.injective]

/-- A finite family of base-field equations generates exactly the ideal generated
by all equations of the stable ideal up to the prescribed degree. -/
theorem exists_bounded_equations (I : Ideal (MvPolynomial σ L)) (D : Nat)
    (hI : ∀ p ∈ I, MvPolynomial.map
      (FiniteField.frobeniusAlgEquivOfAlgebraic K L).toRingEquiv.toRingHom p ∈ I) :
    ∃ gs : Finset (MvPolynomial σ K),
      (∀ g ∈ gs, g.totalDegree ≤ D ∧ MvPolynomial.map (algebraMap K L) g ∈ I) ∧
      Ideal.span (MvPolynomial.map (algebraMap K L) '' (gs : Set (MvPolynomial σ K))) =
        Ideal.span {p | p ∈ I ∧ p.totalDegree ≤ D} := by
  classical
  let W : Submodule L (MvPolynomial σ L) :=
    I.restrictScalars L ⊓ MvPolynomial.restrictTotalDegree σ L D
  have hW : ∀ p : W, MvPolynomial.map
      (FiniteField.frobeniusAlgEquivOfAlgebraic K L).toRingEquiv.toRingHom p.val ∈ W := by
    intro p
    refine ⟨hI p.val p.property.1, ?_⟩
    apply (MvPolynomial.mem_restrictTotalDegree σ D _).mpr
    rw [totalDegree_map_field]
    exact (MvPolynomial.mem_restrictTotalDegree σ D p.val).mp p.property.2
  obtain ⟨κ, hκ, b, hb⟩ := exists_basis_over_base W hW
  letI : Finite κ := hκ
  letI : Fintype κ := Fintype.ofFinite κ
  choose g hg using hb
  let gs : Finset (MvPolynomial σ K) := Finset.univ.image g
  let J := Ideal.span (MvPolynomial.map (algebraMap K L) '' (gs : Set (MvPolynomial σ K)))
  have hgs : ∀ f ∈ gs, f.totalDegree ≤ D ∧ MvPolynomial.map (algebraMap K L) f ∈ I := by
    intro f hf
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
    constructor
    · rw [← totalDegree_map_field (algebraMap K L), hg]
      exact (MvPolynomial.mem_restrictTotalDegree σ D (b i).val).mp (b i).property.2
    · rw [hg]
      exact (b i).property.1
  have hspan : Submodule.span L (Set.range fun i => (b i).val) = W := by
    change Submodule.span L (Set.range (W.subtype ∘ b)) = W
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  have hWJ : W ≤ J.restrictScalars L := by
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro p ⟨i, rfl⟩
    change (b i).val ∈ J
    rw [← hg i]
    apply Ideal.subset_span
    exact ⟨g i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, rfl⟩
  refine ⟨gs, hgs, le_antisymm ?_ ?_⟩
  · apply Ideal.span_le.mpr
    rintro p ⟨f, hf, rfl⟩
    apply Ideal.subset_span
    exact ⟨(hgs f hf).2, by rw [totalDegree_map_field]; exact (hgs f hf).1⟩
  · apply Ideal.span_le.mpr
    intro p hp
    apply hWJ
    exact ⟨hp.1, (MvPolynomial.mem_restrictTotalDegree σ D p).mpr hp.2⟩

/-- Ideal invariance under coefficient Frobenius supplies the stability premise. -/
theorem exists_bounded_equations_of_comap (I : Ideal (MvPolynomial σ L)) (D : Nat)
    (hI : I.comap (MvPolynomial.map
      (FiniteField.frobeniusAlgEquivOfAlgebraic K L).toRingEquiv.toRingHom) = I) :
    ∃ gs : Finset (MvPolynomial σ K),
      (∀ g ∈ gs, g.totalDegree ≤ D ∧ MvPolynomial.map (algebraMap K L) g ∈ I) ∧
      Ideal.span (MvPolynomial.map (algebraMap K L) '' (gs : Set (MvPolynomial σ K))) =
        Ideal.span {p | p ∈ I ∧ p.totalDegree ≤ D} := by
  apply exists_bounded_equations I D
  intro p hp
  have h : p ∈ I.comap (MvPolynomial.map
      (FiniteField.frobeniusAlgEquivOfAlgebraic K L).toRingEquiv.toRingHom) := by rwa [hI]
  exact h

end Mathproof.Problem18FrobeniusIdealDescent20261001
end

-- Module 1172/1686: Mathproof.Meta.Problem18ExactComponentDescent20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Exact ideal descent, not merely equality of reduced zero loci.
It constructs the geometrically integral coordinate ring of a fixed component. -/
noncomputable section
namespace Mathproof.Problem18ExactComponentDescent20261001
open MvPolynomial
open scoped TensorProduct
open Mathproof.Problem18FrobeniusIdealDescent20261001

variable {σ K L : Type*} [Finite σ] [Field K] [Fintype K] [Field L]
  [Algebra K L] [Algebra.IsAlgebraic K L]

/-- Every coefficient-Frobenius-stable ideal is the extension of its literal
contraction to the base field. No finite generating set is assumed. -/
theorem map_comap_eq (I : Ideal (MvPolynomial σ L))
    (hI : I.comap (MvPolynomial.map
      (FiniteField.frobeniusAlgEquivOfAlgebraic K L).toRingEquiv.toRingHom) = I) :
    (I.comap (MvPolynomial.map (algebraMap K L))).map
      (MvPolynomial.map (algebraMap K L)) = I := by
  apply le_antisymm Ideal.map_comap_le
  intro p hp
  obtain ⟨gs, hgs, heq⟩ := exists_bounded_equations_of_comap I p.totalDegree hI
  have hspan : p ∈ Ideal.span {f | f ∈ I ∧ f.totalDegree ≤ p.totalDegree} :=
    Ideal.subset_span ⟨hp, le_rfl⟩
  rw [← heq] at hspan
  apply (show Ideal.span (MvPolynomial.map (algebraMap K L) ''
      (gs : Set (MvPolynomial σ K))) ≤
      (I.comap (MvPolynomial.map (algebraMap K L))).map
        (MvPolynomial.map (algebraMap K L)) from ?_) hspan
  apply Ideal.span_le.mpr
  rintro f ⟨g, hg, rfl⟩
  exact Ideal.mem_map_of_mem _ (hgs g hg).2

/-- The tensor product of the descended coordinate ring is exactly the
geometric coordinate ring, with nilpotents and all ring operations preserved. -/
def coordinateBaseChangeEquiv (I : Ideal (MvPolynomial σ L))
    (hI : I.comap (MvPolynomial.map
      (FiniteField.frobeniusAlgEquivOfAlgebraic K L).toRingEquiv.toRingHom) = I) :
    (L ⊗[K] (MvPolynomial σ K ⧸ I.comap (MvPolynomial.map (algebraMap K L)))) ≃+*
      (MvPolynomial σ L ⧸ I) := by
  let Q := I.comap (MvPolynomial.map (algebraMap K L))
  let e := MvPolynomial.algebraTensorAlgEquiv (σ := σ) K L
  have hcomp : e.toRingEquiv.toRingHom.comp
      (Algebra.TensorProduct.includeRight : MvPolynomial σ K →ₐ[K]
        L ⊗[K] MvPolynomial σ K).toRingHom = MvPolynomial.map (algebraMap K L) := by
    refine RingHom.ext fun p => ?_
    change e ((1 : L) ⊗ₜ[K] p) = _
    simp [e, MvPolynomial.algebraTensorAlgEquiv_tmul]
  have heq : (Q.map (Algebra.TensorProduct.includeRight (R := K) (A := L))).map
      e.toRingEquiv.toRingHom = I := by
    change Ideal.map e.toRingEquiv.toRingHom
      (Ideal.map (Algebra.TensorProduct.includeRight (R := K) (A := L)).toRingHom Q) = I
    rw [Ideal.map_map, hcomp]
    exact map_comap_eq I hI
  exact (Algebra.TensorProduct.tensorQuotientEquiv (R := K) L
    (MvPolynomial σ K) L Q).toRingEquiv.trans
      (Ideal.quotientEquiv _ I e.toRingEquiv heq.symm)

/-- A fixed geometric prime yields a geometrically integral actual coordinate
ring over the finite base field. -/
theorem coordinate_tensor_domain (I : Ideal (MvPolynomial σ L)) [I.IsPrime]
    (hI : I.comap (MvPolynomial.map
      (FiniteField.frobeniusAlgEquivOfAlgebraic K L).toRingEquiv.toRingHom) = I) :
    IsDomain (L ⊗[K] (MvPolynomial σ K ⧸ I.comap
      (MvPolynomial.map (algebraMap K L)))) :=
  MulEquiv.isDomain _ (coordinateBaseChangeEquiv I hI).toMulEquiv

end Mathproof.Problem18ExactComponentDescent20261001
end
end

-- Module 1173/1686: Mathproof.Meta.Problem18GeometricFullConstants20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Geometric integrality supplies the full-constant-field hypothesis.
The proof constructs a scalar-retracting linear functional; no constant-field
descent or rational-point oracle is assumed. -/
noncomputable section
namespace Mathproof.Problem18GeometricFullConstants20261001
open scoped TensorProduct

variable {k L F : Type*} [Field k] [Field L] [Field F]
  [Algebra k L] [Algebra k F] [IsAlgClosed L]
  [IsDomain (L ⊗[k] F)]

include L

/-- A field whose extension to an algebraically closed field is a domain
has no new elements algebraic over its base. -/
theorem algebraic_eq_base (a : F) (ha : IsAlgebraic k a) :
    ∃ c : k, a = algebraMap k F c := by
  let S := L ⊗[k] F
  let inc : F →ₐ[k] S := Algebra.TensorProduct.includeRight
  have hint : IsIntegral L (inc a) := (ha.isIntegral.map inc).tower_top
  obtain ⟨c, hc⟩ :=
    (IsAlgClosed.algebraMap_bijective_of_isIntegral
      (k := L) (K := integralClosure L S)).2 ⟨inc a, hint⟩
  have hc' : algebraMap L S c = inc a := congrArg Subtype.val hc
  obtain ⟨ell, hell⟩ := Module.Projective.exists_dual_eq_one k (one_ne_zero : (1 : F) ≠ 0)
  let retract : S →ₗ[k] L :=
    (TensorProduct.rid k L).toLinearMap.comp (ell.lTensor L)
  have htmul : c ⊗ₜ[k] (1 : F) = (1 : L) ⊗ₜ[k] a := hc'
  have heq := congrArg retract htmul
  have hscalar : c = algebraMap k L (ell a) := by
    change (TensorProduct.rid k L) (c ⊗ₜ[k] ell 1) =
      (TensorProduct.rid k L) ((1 : L) ⊗ₜ[k] ell a) at heq
    simpa only [TensorProduct.rid_tmul, hell, one_smul, Algebra.smul_def,
      map_one, one_mul, mul_one] using heq
  refine ⟨ell a, inc.injective ?_⟩
  calc
    inc a = algebraMap L S c := hc'.symm
    _ = algebraMap k S (ell a) := by
      rw [hscalar, ← IsScalarTower.algebraMap_apply k L S]
    _ = inc (algebraMap k F (ell a)) := (inc.commutes _).symm

/-- Geometric integrality implies the exact full-constant-field class used
by the independently checked function-field point-count theorems. -/
theorem fullConstants : FunctionField.IsFullConstantField k F :=
  ⟨fun a ha => algebraic_eq_base (L := L) a ha⟩

end Mathproof.Problem18GeometricFullConstants20261001
end
end

-- Module 1174/1686: Mathproof.Meta.Problem18GeometricFractionField20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! Passing geometric integrality from an affine coordinate ring to its
actual fraction field, and hence proving its full-constant-field property. -/
noncomputable section
namespace Mathproof.Problem18GeometricFractionField20261001
open scoped TensorProduct nonZeroDivisors

variable {k L A F : Type*} [Field k] [Field L] [CommRing A] [IsDomain A] [Field F]
  [Algebra k L] [Algebra k A] [Algebra k F] [Algebra A F] [IsScalarTower k A F]
  [IsFractionRing A F] [IsDomain (L ⊗[k] A)]

include A

/-- Geometric integrality is preserved on passing to the fraction field. -/
theorem tensor_fraction_domain : IsDomain (L ⊗[k] F) := by
  let M : Submonoid (L ⊗[k] A) :=
    (nonZeroDivisors A).map (Algebra.TensorProduct.includeRight (R := k) (A := L))
  have hM : M ≤ nonZeroDivisors (L ⊗[k] A) := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := hx
    apply mem_nonZeroDivisors_of_ne_zero
    intro hzero
    have hinj := Algebra.TensorProduct.includeRight_injective
      (R := k) (A := L) (B := A) (algebraMap k L).injective
    have ha0 : a = 0 := hinj (by simpa using hzero)
    exact nonZeroDivisors.ne_zero ha ha0
  letI : IsDomain (Localization M) := IsLocalization.isDomain_localization hM
  let e : (L ⊗[k] F) ≃ₐ[L] Localization M :=
    IsLocalization.tensorProductEquivOfMapIncludeRight k L (nonZeroDivisors A) F
      (Localization M)
  exact MulEquiv.isDomain _ e.toRingEquiv.toMulEquiv

include L

/-- The coordinate-ring geometric-domain condition supplies full constants
for its function field; no separate constant-field hypothesis remains. -/
theorem fullConstants_of_coordinate_domain [IsAlgClosed L] :
    FunctionField.IsFullConstantField k F := by
  letI := tensor_fraction_domain (k := k) (L := L) (A := A) (F := F)
  exact Problem18GeometricFullConstants20261001.fullConstants (L := L)

end Mathproof.Problem18GeometricFractionField20261001
end
end

-- Module 1175/1686: Mathproof.Meta.Problem18FixedComponentCoordinateField20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! The actual coordinate field of a Frobenius-fixed geometric component.
Full constants and all original equations are proved for this literal field.
A separating rational-function chart and uniform bounds are separate obligations. -/
noncomputable section
namespace Mathproof.Problem18FixedComponentCoordinateField20261001
open MvPolynomial
open scoped TensorProduct

variable {σ K L : Type*} [Finite σ] [Field K] [Fintype K] [Field L]
  [Algebra K L] [Algebra.IsAlgebraic K L] [IsAlgClosed L]

abbrev descendedIdeal (P : Ideal (MvPolynomial σ L)) : Ideal (MvPolynomial σ K) :=
  P.comap (MvPolynomial.map (algebraMap K L))

abbrev CoordinateRing (P : Ideal (MvPolynomial σ L)) :=
  MvPolynomial σ K ⧸ descendedIdeal (K := K) P

abbrev CoordinateField (P : Ideal (MvPolynomial σ L)) [P.IsPrime] :=
  FractionRing (CoordinateRing (K := K) P)

def coordinate (P : Ideal (MvPolynomial σ L)) [P.IsPrime] (i : σ) :
    CoordinateField (K := K) P :=
  algebraMap (CoordinateRing (K := K) P) (CoordinateField (K := K) P)
    (Ideal.Quotient.mk (descendedIdeal (K := K) P) (X i))

/-- Geometric fixedness proves full constants in the actual constructed field. -/
theorem fullConstants (P : Ideal (MvPolynomial σ L)) [P.IsPrime]
    (hP : P.comap (MvPolynomial.map
      (FiniteField.frobeniusAlgEquivOfAlgebraic K L).toRingEquiv.toRingHom) = P) :
    FunctionField.IsFullConstantField K (CoordinateField (K := K) P) := by
  letI := Problem18ExactComponentDescent20261001.coordinate_tensor_domain P hP
  exact Problem18GeometricFractionField20261001.fullConstants_of_coordinate_domain
    (k := K) (L := L) (A := CoordinateRing (K := K) P)

/-- Evaluation of any equation is literally its image in the coordinate field. -/
theorem coordinate_aeval (P : Ideal (MvPolynomial σ L)) [P.IsPrime]
    (f : MvPolynomial σ K) :
    aeval (coordinate (K := K) P) f =
      algebraMap (CoordinateRing (K := K) P) (CoordinateField (K := K) P)
        (Ideal.Quotient.mk (descendedIdeal (K := K) P) f) := by
  let φ : MvPolynomial σ K →ₐ[K] CoordinateField (K := K) P :=
    (IsScalarTower.toAlgHom K (CoordinateRing (K := K) P) (CoordinateField (K := K) P)).comp
      (Ideal.Quotient.mkₐ K (descendedIdeal (K := K) P))
  have h : aeval (coordinate (K := K) P) = φ := by
    ext i
    simp [φ, coordinate]
  exact DFunLike.congr_fun h f

/-- All base-field equations lying on the original component hold simultaneously
in the constructed coordinate field, not just in an abstract model. -/
theorem coordinate_relation (P : Ideal (MvPolynomial σ L)) [P.IsPrime]
    (f : MvPolynomial σ K) (hf : MvPolynomial.map (algebraMap K L) f ∈ P) :
    aeval (coordinate (K := K) P) f = 0 := by
  have hmem : f ∈ descendedIdeal (K := K) P := hf
  rw [coordinate_aeval, Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]

end Mathproof.Problem18FixedComponentCoordinateField20261001
end
end

-- Module 1176/1686: Mathproof.Meta.Problem18SeparatingCurveCoordinate20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! A separating coordinate is constructed for every finitely generated
one-variable field over a perfect field. It is not an assumed curve-chart oracle.
This existence theorem alone does not supply uniform bounds on a chart. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18SeparatingCurveCoordinate20261001
open scoped IntermediateField

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
  [PerfectField k] [Algebra.EssFiniteType k F]

end Mathproof.Problem18SeparatingCurveCoordinate20261001
end
end

-- Module 1177/1686: Mathproof.Meta.Problem18FixedCurveSeparatingCoordinate20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! A separating coordinate in the literal function field of a fixed geometric
curve. Dimension is transported from the geometric prime, not assumed afresh
for the descended field. Quantitative chart bounds are not claimed here. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18FixedCurveSeparatingCoordinate20261001
open scoped TensorProduct nonZeroDivisors IntermediateField
open MvPolynomial
open Mathproof.Problem18FixedComponentCoordinateField20261001
open Mathproof.Problem18ExactComponentDescent20261001

universe u

/-- Taking fractions does not change transcendence degree. -/
theorem trdeg_fraction_eq {k A F : Type u} [Field k] [CommRing A] [IsDomain A] [Field F]
    [Algebra k A] [Algebra k F] [Algebra A F] [IsScalarTower k A F] [IsFractionRing A F] :
    Algebra.trdeg k F = Algebra.trdeg k A := by
  haveI : FaithfulSMul A F := (faithfulSMul_iff_algebraMap_injective A F).mpr
    (IsFractionRing.injective A F)
  haveI : Algebra.IsAlgebraic A F := IsLocalization.isAlgebraic F (nonZeroDivisors A)
  have h := trdeg_add_eq k A (A := F)
  simpa only [trdeg_eq_zero (R := A) (A := F), add_zero] using h.symm

/-- Algebraic scalar extension preserves dimension when the tensor ring is a domain. -/
theorem trdeg_algebraic_baseChange {k L A : Type u} [Field k] [Field L]
    [CommRing A] [IsDomain A] [Algebra k L] [Algebra k A] [Algebra.IsAlgebraic k L]
    [IsDomain (L ⊗[k] A)] :
    Algebra.trdeg L (L ⊗[k] A) = Algebra.trdeg k A := by
  letI : Algebra A (L ⊗[k] A) := Algebra.TensorProduct.rightAlgebra
  haveI : FaithfulSMul A (L ⊗[k] A) :=
    (faithfulSMul_iff_algebraMap_injective A (L ⊗[k] A)).mpr
      (Algebra.TensorProduct.includeRight_injective (algebraMap k L).injective)
  haveI : Algebra.IsIntegral A (L ⊗[k] A) := by
    constructor
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact isIntegral_zero
    | tmul l a =>
      have hl : IsIntegral A ((Algebra.TensorProduct.includeLeft (R := k) (S := k)
          (A := L) (B := A)) l) :=
        ((Algebra.IsAlgebraic.isAlgebraic (R := k) l).isIntegral.map
          (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := L) (B := A))).tower_top
      have ha : IsIntegral A (algebraMap A (L ⊗[k] A) a) := isIntegral_algebraMap
      change IsIntegral A ((1 : L) ⊗ₜ[k] a) at ha
      simpa [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.tmul_mul_tmul] using hl.mul ha
    | add x y hx hy => exact hx.add hy
  have hA := trdeg_add_eq k A (A := L ⊗[k] A)
  have hL := trdeg_add_eq k L (A := L ⊗[k] A)
  rw [trdeg_eq_zero (R := A) (A := L ⊗[k] A), add_zero] at hA
  rw [trdeg_eq_zero (R := k) (A := L), zero_add] at hL
  exact hL.trans hA.symm

variable {σ K L : Type u} [Finite σ] [Field K] [Fintype K] [Field L]
  [Algebra K L] [Algebra.IsAlgebraic K L] [IsAlgClosed L]

/-- Scalar-compatible version of the exact descended coordinate-ring equivalence. -/
def coordinateAlgEquiv (P : Ideal (MvPolynomial σ L))
    (hP : P.comap (MvPolynomial.map
      (FiniteField.frobeniusAlgEquivOfAlgebraic K L).toRingEquiv.toRingHom) = P) :
    (L ⊗[K] CoordinateRing (K := K) P) ≃ₐ[L] (MvPolynomial σ L ⧸ P) := by
  let Q := descendedIdeal (K := K) P
  let e := MvPolynomial.algebraTensorAlgEquiv (σ := σ) K L
  have hcomp : e.toRingEquiv.toRingHom.comp
      (Algebra.TensorProduct.includeRight : MvPolynomial σ K →ₐ[K]
        L ⊗[K] MvPolynomial σ K).toRingHom = MvPolynomial.map (algebraMap K L) := by
    refine RingHom.ext fun p => ?_
    change e ((1 : L) ⊗ₜ[K] p) = _
    simp [e, MvPolynomial.algebraTensorAlgEquiv_tmul]
  have heq : (Q.map (Algebra.TensorProduct.includeRight (R := K) (A := L))).map
      e.toRingEquiv.toRingHom = P := by
    change Ideal.map e.toRingEquiv.toRingHom
      (Ideal.map (Algebra.TensorProduct.includeRight (R := K) (A := L)).toRingHom Q) = P
    rw [Ideal.map_map, hcomp]
    exact map_comap_eq P hP
  exact (Algebra.TensorProduct.tensorQuotientEquiv (R := K) L
    (MvPolynomial σ K) L Q).trans (Ideal.quotientEquivAlg _ P e heq.symm)

/-- The actual coordinate field has exactly the dimension of the geometric component. -/
theorem coordinateField_trdeg (P : Ideal (MvPolynomial σ L)) [P.IsPrime]
    (hP : P.comap (MvPolynomial.map
      (FiniteField.frobeniusAlgEquivOfAlgebraic K L).toRingEquiv.toRingHom) = P) :
    Algebra.trdeg K (CoordinateField (K := K) P) =
      Algebra.trdeg L (MvPolynomial σ L ⧸ P) := by
  letI := coordinate_tensor_domain P hP
  calc
    Algebra.trdeg K (CoordinateField (K := K) P) =
        Algebra.trdeg K (CoordinateRing (K := K) P) := trdeg_fraction_eq
    _ = Algebra.trdeg L (L ⊗[K] CoordinateRing (K := K) P) :=
      trdeg_algebraic_baseChange.symm
    _ = Algebra.trdeg L (MvPolynomial σ L ⧸ P) := (coordinateAlgEquiv P hP).trdeg_eq

end Mathproof.Problem18FixedCurveSeparatingCoordinate20261001
end
end

-- Module 1178/1686: Mathproof.Meta.Problem18SeparatingGenerator20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! A separating transcendence basis can be selected from a prescribed finite
generating set over a perfect field. In dimension one, this gives an original
generator, not an unbounded rational expression. No numerical extension-degree
or genus bound is claimed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18SeparatingGenerator20261001
open IntermediateField
open scoped IntermediateField

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [PerfectField k]

theorem exists_separating_basis_subset (s : Finset F)
    (hgen : IntermediateField.adjoin k (s : Set F) = ⊤) :
    ∃ t : Finset F, t ⊆ s ∧ IsTranscendenceBasis k ((↑) : t → F) ∧
      Algebra.IsSeparable (IntermediateField.adjoin k (t : Set F)) F := by
  classical
  haveI : Algebra.IsAlgebraic (Algebra.adjoin k (s : Set F)) F := by
    rw [← isAlgebraic_adjoin_iff_top, hgen, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective topEquiv.surjective
  obtain ⟨t₀, hsub₀, hb₀⟩ := exists_isTranscendenceBasis_subset (R := k) (s : Set F)
  lift t₀ to Finset F using s.finite_toSet.subset hsub₀
  have hsub₀' : t₀ ⊆ s := hsub₀
  obtain _ | ⟨p, hp, hpk⟩ := CharP.exists' k
  · haveI : Algebra.IsAlgebraic (IntermediateField.adjoin k (t₀ : Set F)) F := by
      convert! hb₀.isAlgebraic_field <;> simp
    exact ⟨t₀, hsub₀', hb₀, inferInstance⟩
  haveI : ExpChar k p := .prime hp.out
  haveI : CharP F p := .of_ringHom_of_ne_zero (algebraMap k F) p hp.out.ne_zero
  have H : ∀ r : Finset F, LinearIndepOn k id (r : Set F) →
      LinearIndepOn k (· ^ p) (r : Set F) := by
    intro r hr
    apply hr.map_of_injective_injective (frobeniusEquiv k p).symm
      (frobenius F p).toAddMonoidHom <;>
      simp [frobenius, Algebra.smul_def, mul_pow, ← map_pow, frobeniusEquiv_symm_pow]
  let C : Finset (Finset F) := s.powerset.filter fun (t : Finset F) =>
    IsTranscendenceBasis k ((↑) : t → F)
  have hC : C.Nonempty := ⟨t₀,
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub₀', hb₀⟩⟩
  let cl := fun t : Finset F =>
    (separableClosure (IntermediateField.adjoin k (t : Set F)) F).restrictScalars k
  obtain ⟨t, ht, hmax⟩ := Finset.exists_maximalFor cl C hC
  obtain ⟨hts, htb⟩ : t ⊆ s ∧ IsTranscendenceBasis k ((↑) : t → F) := by
    simpa [C] using ht
  refine ⟨t, hts, htb, ?_⟩
  rw [← separableClosure.eq_top_iff, ← (restrictScalars_injective k).eq_iff,
    restrictScalars_top, eq_top_iff, ← hgen, adjoin_le_iff]
  intro x hxs
  by_contra hn
  have hxt : x ∉ (t : Set F) := fun h =>
    hn (le_restrictScalars_separableClosure _ (subset_adjoin _ _ h))
  obtain ⟨i, hi₁, hi₂⟩ :=
    exists_isTranscendenceBasis_and_isSeparable_of_linearIndepOn_pow'
      p hp.out (a := id) H (t : Set F) x htb hxt
  rw [Set.image_id] at hi₂
  let t' := (insert x t).erase i
  have ht' : (t' : Set F) = insert x (t : Set F) \ {i} := by
    ext z
    simp [t', and_comm]
  have hb' : IsTranscendenceBasis k ((↑) : t' → F) := by
    change IsTranscendenceBasis k (fun z : (t' : Set F) => (z : F))
    rw [ht']
    exact hi₁
  have hs' : t' ⊆ s := by
    intro z hz
    change z ∈ (t' : Set F) at hz
    rw [ht'] at hz
    have hz' : z ∈ insert x (t : Set F) := hz.1
    rcases hz' with rfl | hz'
    · exact hxs
    · exact hts hz'
  have hm' : t' ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs', hb'⟩
  have hle : cl t ≤ cl t' := by
    change (separableClosure (adjoin k (t : Set F)) F).restrictScalars k ≤
      (separableClosure (adjoin k (t' : Set F)) F).restrictScalars k
    rw [ht', separableClosure_le_separableClosure_iff, adjoin_le_iff]
    intro z hz
    obtain rfl | ne := eq_or_ne z i
    · exact hi₂
    · exact le_restrictScalars_separableClosure _ (subset_adjoin _ _ ⟨.inr hz, ne⟩)
  have hx' : x ∈ cl t' := by
    change IsSeparable (adjoin k (t' : Set F)) x
    rw [ht']
    obtain rfl | ne := eq_or_ne x i
    · exact hi₂
    · exact le_restrictScalars_separableClosure _ (subset_adjoin _ _ ⟨.inl rfl, ne⟩)
  exact hn (hmax hm' hle hx')

/-- A prescribed finite generating family for a one-variable function field
contains a separating coordinate. -/
theorem exists_separating_generator [Algebra.EssFiniteType k F]
    (s : Finset F) (hgen : IntermediateField.adjoin k (s : Set F) = ⊤)
    (hdim : Algebra.trdeg k F = 1) :
    ∃ t ∈ s, Transcendental k t ∧ FiniteDimensional k⟮t⟯ F ∧
      Algebra.IsSeparable k⟮t⟯ F := by
  classical
  obtain ⟨b, hbs, hb, hsep⟩ := exists_separating_basis_subset s hgen
  have hcard : b.card = 1 := by
    have hc := hb.cardinalMk_eq_trdeg
    rw [hdim, Cardinal.mk_fintype, Fintype.card_coe] at hc
    exact_mod_cast hc
  obtain ⟨t, rfl⟩ := Finset.card_eq_one.mp hcard
  have ht : Transcendental k t := hb.1.transcendental ⟨t, by simp⟩
  rw [Finset.coe_singleton] at hsep
  haveI : Algebra.IsSeparable k⟮t⟯ F := hsep
  haveI : Algebra.EssFiniteType k⟮t⟯ F := Algebra.EssFiniteType.of_comp k k⟮t⟯ F
  haveI : FiniteDimensional k⟮t⟯ F := Algebra.finite_of_essFiniteType_of_isAlgebraic
  exact ⟨t, hbs (by simp), ht, inferInstance, inferInstance⟩

end Mathproof.Problem18SeparatingGenerator20261001
end
end

-- Module 1179/1686: Mathproof.Meta.Problem18FixedCurveOriginalCoordinate20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! A separating coordinate among the original affine coordinates of a fixed
geometric curve. This avoids an uncontrolled rational-expression choice.
Uniform degree, pole and genus bounds remain distinct quantitative obligations. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18FixedCurveOriginalCoordinate20261001
open MvPolynomial IntermediateField
open scoped IntermediateField
open Mathproof.Problem18FixedComponentCoordinateField20261001
open Mathproof.Problem18FixedCurveSeparatingCoordinate20261001

universe u
variable {σ K L : Type u} [Finite σ] [Field K] [Fintype K] [Field L]
  [Algebra K L] [Algebra.IsAlgebraic K L] [IsAlgClosed L]

/-- The actual affine coordinates generate the literal coordinate fraction field. -/
theorem coordinate_adjoin_eq_top (P : Ideal (MvPolynomial σ L)) [P.IsPrime] :
    IntermediateField.adjoin K (Set.range (coordinate (K := K) P)) = ⊤ := by
  let E := IntermediateField.adjoin K (Set.range (coordinate (K := K) P))
  have heval : ∀ f : MvPolynomial σ K, aeval (coordinate (K := K) P) f ∈ E := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C c => simpa only [aeval_C] using E.algebraMap_mem c
    | add f g hf hg => simpa only [map_add] using E.add_mem hf hg
    | mul_X f i hf =>
      simpa only [map_mul, aeval_X] using E.mul_mem hf
        (IntermediateField.subset_adjoin K _ (Set.mem_range_self i))
  have hall : ∀ a : CoordinateRing (K := K) P,
      algebraMap (CoordinateRing (K := K) P) (CoordinateField (K := K) P) a ∈ E := by
    intro a
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← coordinate_aeval]
    exact heval f
  apply top_unique
  intro z _
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (CoordinateRing (K := K) P) z
  exact E.div_mem (hall a) (hall b)

/-- One of the input coordinate functions itself is a separating parameter. -/
theorem exists_original_separating_coordinate (P : Ideal (MvPolynomial σ L)) [P.IsPrime]
    (hP : P.comap (MvPolynomial.map
      (FiniteField.frobeniusAlgEquivOfAlgebraic K L).toRingEquiv.toRingHom) = P)
    (hdim : Algebra.trdeg L (MvPolynomial σ L ⧸ P) = 1) :
    ∃ i : σ, Transcendental K (coordinate (K := K) P i) ∧
      FiniteDimensional K⟮coordinate (K := K) P i⟯ (CoordinateField (K := K) P) ∧
      Algebra.IsSeparable K⟮coordinate (K := K) P i⟯ (CoordinateField (K := K) P) := by
  classical
  letI := Fintype.ofFinite σ
  let s := Finset.univ.image (coordinate (K := K) P)
  have hs : (s : Set (CoordinateField (K := K) P)) =
      Set.range (coordinate (K := K) P) := by simp [s]
  obtain ⟨t, ht, htrans, hfinite, hsep⟩ :=
    Problem18SeparatingGenerator20261001.exists_separating_generator s
      (by rw [hs]; exact coordinate_adjoin_eq_top P)
      ((coordinateField_trdeg P hP).trans hdim)
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ht
  exact ⟨i, htrans, hfinite, hsep⟩

end Mathproof.Problem18FixedCurveOriginalCoordinate20261001
end
end

-- Module 1180/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudePointBridge20261001
section
/-! # Point bridge (item 10 skeleton): pencil induction down to a curve

The large-field point-existence service of the assembly (`GeometryBackend.pointExistence`) is
derived here from three narrower contracts: a curve theorem (agent B), a pencil-section step
(Bertini B2 + the effective specialization layer + item-6 expressibility), and the descent of a
Frobenius-fixed component to equations over `K` (item 6).  Dimension zero is discharged by the
verified `Problem18ZeroDimFixedComponent`.  Lead module (Claude), 2026-10-02. -/

namespace Mathproof.Problem18ClaudePointBridge20261001
open MvPolynomial
open Mathproof.Problem18FrobeniusComponentCollision20260930
open Mathproof.Problem18ComponentCollisionRecursion20260930
open Mathproof.Problem18ClaudeSolverAssembly20261001
open Mathproof.Problem18ZeroDimFixedComponent20261001

variable {K : Type} [Field K] [DecidableEq K] [Fintype K]
variable (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] [Algebra.IsAlgebraic K L]

/-- Degree bound of a system. -/
def Bounded {n : Nat} (d : Nat) (fs : List (MvPolynomial (Fin n) K)) : Prop :=
  ∀ f ∈ fs, f.totalDegree ≤ d

/-- The geometric locus is irreducible (one minimal prime) of dimension `r`. -/
def IrredDim {n : Nat} (fs : List (MvPolynomial (Fin n) K)) (r : Nat) : Prop :=
  ∃ P : Ideal (MvPolynomial (Fin n) L),
    (geometricIdeal (L := L) (systemSet fs)).minimalPrimes = {P} ∧
    ringKrullDim (MvPolynomial (Fin n) L ⧸ P) = (r : WithBot ℕ∞)

/-- The unique component of a system over `K` is Frobenius-fixed. -/
theorem unique_component_fixed {n : Nat} (fs : List (MvPolynomial (Fin n) K))
    (P : Ideal (MvPolynomial (Fin n) L))
    (hP : (geometricIdeal (L := L) (systemSet fs)).minimalPrimes = {P}) :
    P.comap (coefficientAutomorphism (FiniteField.frobeniusAlgEquivOfAlgebraic K L)) = P := by
  have hmem : P ∈ (geometricIdeal (L := L) (systemSet fs)).minimalPrimes := by
    rw [hP]; exact Set.mem_singleton P
  have h := comap_minimalPrime (coefficientAutomorphism (FiniteField.frobeniusAlgEquivOfAlgebraic K L))
    (geometricIdeal_fixed (FiniteField.frobeniusAlgEquivOfAlgebraic K L) (systemSet fs)) hmem
  rw [hP] at h
  exact Set.mem_singleton_iff.mp h

/-! ## The bridge contract -/

/-- The three narrower services behind large-field point existence. -/
structure PointBridge (n d : Nat) where
  Qcurve : Nat
  Qpencil : Nat
  one_le_d : 1 ≤ d
  /-- Agent B: a geometrically irreducible curve has a rational point for `|K| > Qcurve`. -/
  curve_point : ∀ fs : List (MvPolynomial (Fin n) K), Bounded d fs → IrredDim L fs 1 →
    Qcurve < Fintype.card K → ∃ x : Fin n → K, ∀ f ∈ fs, eval x f = 0
  /-- B2 + effective specialization + item 6: a rational pencil member cuts an irreducible
  section of one dimension less. -/
  section_step : ∀ (fs : List (MvPolynomial (Fin n) K)) (r : Nat), Bounded d fs → 2 ≤ r →
    IrredDim L fs r → Qpencil < Fintype.card K →
    ∃ (i j : Fin n) (a b : K), IrredDim L (fs ++ [X i + C a * X j - C b]) (r - 1)
  /-- Item 6: a Frobenius-fixed component descends to equations over `K` whose rational
  solutions solve the parent system. -/
  descent : ∀ (fs : List (MvPolynomial (Fin n) K)), Bounded d fs → HasFixedComponent L fs →
    ∃ (gs : List (MvPolynomial (Fin n) K)) (r : Nat), Bounded d gs ∧ IrredDim L gs r ∧
      ∀ x : Fin n → K, (∀ g ∈ gs, eval x g = 0) → ∀ f ∈ fs, eval x f = 0

theorem bounded_append_linear {n d : Nat} (hd : 1 ≤ d) (fs : List (MvPolynomial (Fin n) K))
    (hfs : Bounded d fs) (i j : Fin n) (a b : K) :
    Bounded d (fs ++ [X i + C a * X j - C b]) := by
  intro f hf
  rcases List.mem_append.mp hf with hf | hf
  · exact hfs f hf
  · rw [List.mem_singleton] at hf
    subst hf
    calc (X i + C a * X j - C b).totalDegree
        ≤ max (X i + C a * X j).totalDegree (C b).totalDegree := totalDegree_sub _ _
      _ ≤ 1 := by
        apply max_le
        · calc (X i + C a * X j).totalDegree
              ≤ max (X i).totalDegree (C a * X j).totalDegree := totalDegree_add _ _
            _ ≤ 1 := by
              apply max_le
              · exact (totalDegree_X i).le
              · calc (C a * X j).totalDegree ≤ (C a).totalDegree + (X j).totalDegree :=
                    totalDegree_mul _ _
                  _ ≤ 0 + 1 := Nat.add_le_add (totalDegree_C a).le (totalDegree_X j).le
                  _ = 1 := by norm_num
        · exact (totalDegree_C b).le.trans (Nat.zero_le 1)
      _ ≤ d := hd

end Mathproof.Problem18ClaudePointBridge20261001
end

-- Module 1181/1686: Mathproof.Meta.Problem18Claude.Problem18BivariateZeroCount20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! # Zero count of a nonzero bivariate polynomial over a finite field (item 10 bridge)

A nonzero `P ∈ K[X][Y]` with outer degree `≤ D` and all coefficient degrees `≤ D` has at most
`2·D·|K|` zeros in `K × K`.  This is the only "Schwartz–Zippel" input the pencil specialization
(LEAD-BERTINI-PLAN §6) needs.  Lead module (Claude), 2026-10-01. -/

noncomputable section
namespace Mathproof.Problem18BivariateZeroCount20261001
open Polynomial

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Specialize the inner variable to `a`, leaving a polynomial in the outer variable. -/
def specialize (P : K[X][X]) (a : K) : K[X] := P.map (evalRingHom a)

/-- The zeros `(a, b)` with `P(a, b) = 0`. -/
def zeroSet (P : K[X][X]) : Finset (K × K) :=
  Finset.univ.filter fun ab => (specialize P ab.1).eval ab.2 = 0

theorem specialize_ne_zero (P : K[X][X]) (hP : P ≠ 0) (a : K)
    (ha : (P.leadingCoeff).eval a ≠ 0) : specialize P a ≠ 0 := by
  intro h
  apply ha
  have hc := congrArg (fun Q : K[X] => Q.coeff P.natDegree) h
  change (P.map (evalRingHom a)).coeff P.natDegree = (0 : K[X]).coeff P.natDegree at hc
  rw [coeff_map, coeff_natDegree, coeff_zero] at hc
  exact hc

theorem natDegree_specialize_le (P : K[X][X]) (a : K) :
    (specialize P a).natDegree ≤ P.natDegree :=
  natDegree_map_le

/-- The bad inner values: roots of the leading coefficient. -/
def badSet (P : K[X][X]) : Finset K := (P.leadingCoeff).roots.toFinset

theorem card_badSet_le (P : K[X][X]) (D : Nat) (hc : P.leadingCoeff.natDegree ≤ D) :
    (badSet P).card ≤ D :=
  (Multiset.toFinset_card_le _).trans ((card_roots' _).trans hc)

theorem zeroSet_subset (P : K[X][X]) (hP : P ≠ 0) :
    zeroSet P ⊆ (badSet P ×ˢ Finset.univ) ∪
      (Finset.univ \ badSet P).biUnion
        (fun a => ({a} : Finset K) ×ˢ (specialize P a).roots.toFinset) := by
  intro ab hab
  change ab ∈ Finset.univ.filter (fun ab : K × K => (specialize P ab.1).eval ab.2 = 0) at hab
  rw [Finset.mem_filter] at hab
  obtain ⟨-, hz⟩ := hab
  by_cases hb : ab.1 ∈ badSet P
  · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hb, Finset.mem_univ _⟩)
  · apply Finset.mem_union_right
    rw [Finset.mem_biUnion]
    refine ⟨ab.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩, ?_⟩
    rw [Finset.mem_product, Finset.mem_singleton, Multiset.mem_toFinset]
    refine ⟨rfl, ?_⟩
    have hlc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP
    have ha : (P.leadingCoeff).eval ab.1 ≠ 0 := by
      intro h
      apply hb
      change ab.1 ∈ (P.leadingCoeff).roots.toFinset
      rw [Multiset.mem_toFinset, mem_roots hlc]
      exact h
    rw [mem_roots (specialize_ne_zero P hP ab.1 ha)]
    exact hz

/-- Main count: at most `2·D·|K|` zeros. -/
theorem card_zeroSet_le (P : K[X][X]) (hP : P ≠ 0) (D : Nat)
    (hdeg : P.natDegree ≤ D) (hlead : P.leadingCoeff.natDegree ≤ D) :
    (zeroSet P).card ≤ 2 * D * Fintype.card K := by
  have h1 : (badSet P ×ˢ (Finset.univ : Finset K)).card ≤ D * Fintype.card K := by
    rw [Finset.card_product, Finset.card_univ]
    exact Nat.mul_le_mul_right _ (card_badSet_le P D hlead)
  have h2 : ((Finset.univ \ badSet P).biUnion
      (fun a => ({a} : Finset K) ×ˢ (specialize P a).roots.toFinset)).card ≤
        Fintype.card K * D := by
    calc _ ≤ ∑ a ∈ Finset.univ \ badSet P,
          (({a} : Finset K) ×ˢ (specialize P a).roots.toFinset).card := Finset.card_biUnion_le
      _ ≤ ∑ a ∈ Finset.univ \ badSet P, D := by
          apply Finset.sum_le_sum
          intro a _
          rw [Finset.card_product, Finset.card_singleton, one_mul]
          exact (Multiset.toFinset_card_le _).trans
            ((card_roots' _).trans ((natDegree_specialize_le P a).trans hdeg))
      _ ≤ ∑ _a ∈ (Finset.univ : Finset K), D := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset)
          intros; exact Nat.zero_le _
      _ = Fintype.card K * D := by simp [Finset.sum_const, Finset.card_univ]
  calc (zeroSet P).card ≤ _ := Finset.card_le_card (zeroSet_subset P hP)
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ D * Fintype.card K + Fintype.card K * D := Nat.add_le_add h1 h2
    _ = 2 * D * Fintype.card K := by ring

/-- Existence of a non-zero: if `|K| > 2·D` then some `(a, b)` is not a zero. -/
theorem exists_not_zero (P : K[X][X]) (hP : P ≠ 0) (D : Nat)
    (hdeg : P.natDegree ≤ D) (hlead : P.leadingCoeff.natDegree ≤ D)
    (hq : 2 * D < Fintype.card K) :
    ∃ ab : K × K, (specialize P ab.1).eval ab.2 ≠ 0 := by
  by_contra h
  push_neg at h
  have hall : zeroSet P = Finset.univ := by
    ext ab
    refine ⟨fun _ => Finset.mem_univ _, fun _ => ?_⟩
    change ab ∈ Finset.univ.filter (fun ab : K × K => (specialize P ab.1).eval ab.2 = 0)
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, h ab⟩
  have hcard := card_zeroSet_le P hP D hdeg hlead
  rw [hall, Finset.card_univ, Fintype.card_prod] at hcard
  have hpos : 0 < Fintype.card K := Fintype.card_pos
  nlinarith

end Mathproof.Problem18BivariateZeroCount20261001
end
end

-- Module 1182/1686: Mathproof.Meta.Problem18Claude.Problem18GenericPointSpecialization20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! # Generic-point specialization of eliminated clauses (item 10 bridge, effective part)

A clause of the item-8 eliminator with two distinguished parameter variables `(u, u₀)` is turned
into bivariate polynomials over the field by substituting the coefficient values.  If the clause
holds generically (all its equation polynomials vanish identically, all its inequation
polynomials are nonzero), then it holds at every rational `(a, b)` outside the zero set of one
nonzero polynomial of controlled degree; with `Problem18BivariateZeroCount` this gives a rational
`(a, b)` as soon as `|k| > 2·D`.  Lead module (Claude), 2026-10-01. -/

noncomputable section
namespace Mathproof.Problem18GenericPointSpecialization20261001
open Polynomial
open Mathproof.Problem18BoundedEncoding20260930
open Mathproof.Problem18SpecializationSafeElimination20261001
open Mathproof.Problem18QuantifierElimination20261001
open Mathproof.Problem18BivariateZeroCount20261001

variable {R k τ : Type*} [CommRing R] [Field k]

/-! ## Evaluation into an arbitrary commutative ring -/

/-- The template evaluation of `interpret`, available over any commutative ring. -/
def polyEval {K : Type*} [CommRing K] (f : R →+* K) (x : τ → K) : PolyExpr τ R → K
  | .const r => f r
  | .var i => x i
  | .add a b => polyEval f x a + polyEval f x b
  | .mul a b => polyEval f x a * polyEval f x b

theorem polyEval_eq_interpret {K : Type*} [Field K] (f : R →+* K) (x : τ → K)
    (p : PolyExpr τ R) : polyEval f x p = interpret f x p := by
  induction p with
  | const r => rfl
  | var i => rfl
  | add a b iha ihb => simp [polyEval, interpret, iha, ihb]
  | mul a b iha ihb => simp [polyEval, interpret, iha, ihb]

theorem polyEval_hom {K K' : Type*} [CommRing K] [CommRing K'] (φ : K →+* K')
    (f : R →+* K) (x : τ → K) (p : PolyExpr τ R) :
    polyEval (φ.comp f) (φ ∘ x) p = φ (polyEval f x p) := by
  induction p with
  | const r => simp [polyEval]
  | var i => simp [polyEval]
  | add a b iha ihb => simp [polyEval, iha, ihb]
  | mul a b iha ihb => simp [polyEval, iha, ihb]

/-! ## Symbolic bivariate interpretation -/

/-- Coefficient variables get their values, `u ↦ C X` (inner variable), `u₀ ↦ X` (outer). -/
def symbolicAssignment (c : τ → k) : τ ⊕ Fin 2 → k[X][X] :=
  Sum.elim (fun i => C (C (c i))) ![C X, X]

/-- Constants of the template, pushed into `k[X][X]`. -/
def symbolicConst (f : R →+* k) : R →+* k[X][X] := (C.comp C).comp f

def symbolic (f : R →+* k) (c : τ → k) (p : PolyExpr (τ ⊕ Fin 2) R) : k[X][X] :=
  polyEval (symbolicConst f) (symbolicAssignment c) p

/-- Evaluation at `(a, b)` as a ring homomorphism `k[X][X] → k`. -/
def evalPair (a b : k) : k[X][X] →+* k :=
  (evalRingHom b).comp (mapRingHom (evalRingHom a))

theorem evalPair_apply (a b : k) (Q : k[X][X]) :
    evalPair a b Q = (specialize Q a).eval b := rfl

theorem evalPair_comp_symbolicConst (f : R →+* k) (a b : k) :
    (evalPair a b).comp (symbolicConst f) = f := by
  ext r
  simp [evalPair, symbolicConst]

theorem evalPair_comp_symbolicAssignment (c : τ → k) (a b : k) :
    (evalPair a b) ∘ symbolicAssignment c = Sum.elim c ![a, b] := by
  funext i
  rcases i with i | i
  · simp [evalPair, symbolicAssignment]
  · fin_cases i <;> simp [evalPair, symbolicAssignment]

/-- The symbolic polynomial evaluated at `(a, b)` is the interpretation at `(c, a, b)`. -/
theorem symbolic_eval (f : R →+* k) (c : τ → k) (p : PolyExpr (τ ⊕ Fin 2) R) (a b : k) :
    (specialize (symbolic f c p) a).eval b = interpret f (Sum.elim c ![a, b]) p := by
  rw [← polyEval_eq_interpret, ← evalPair_apply, symbolic, ← polyEval_hom,
    evalPair_comp_symbolicConst, evalPair_comp_symbolicAssignment]

/-! ## Degree control -/

/-- Outer degree and every coefficient degree bounded by `D`. -/
def CoeffBound (D : Nat) (Q : k[X][X]) : Prop :=
  Q.natDegree ≤ D ∧ ∀ j, (Q.coeff j).natDegree ≤ D

theorem coeffBound_mono {D D' : Nat} (h : D ≤ D') {Q : k[X][X]} (hQ : CoeffBound D Q) :
    CoeffBound D' Q :=
  ⟨hQ.1.trans h, fun j => (hQ.2 j).trans h⟩

theorem coeffBound_C_C (v : k) : CoeffBound 0 (C (C v) : k[X][X]) := by
  refine ⟨by simp, fun j => ?_⟩
  rw [coeff_C]
  split_ifs <;> simp

theorem coeffBound_C_X : CoeffBound 1 (C X : k[X][X]) := by
  refine ⟨by simp, fun j => ?_⟩
  rw [coeff_C]
  split_ifs <;> simp

theorem coeffBound_X : CoeffBound 1 (X : k[X][X]) := by
  refine ⟨natDegree_X_le, fun j => ?_⟩
  rw [coeff_X]
  split_ifs <;> simp

theorem coeffBound_add {D₁ D₂ : Nat} {P Q : k[X][X]} (hP : CoeffBound D₁ P)
    (hQ : CoeffBound D₂ Q) : CoeffBound (max D₁ D₂) (P + Q) := by
  refine ⟨natDegree_add_le_of_degree_le (hP.1.trans (le_max_left _ _))
    (hQ.1.trans (le_max_right _ _)), fun j => ?_⟩
  rw [coeff_add]
  exact natDegree_add_le_of_degree_le ((hP.2 j).trans (le_max_left _ _))
    ((hQ.2 j).trans (le_max_right _ _))

theorem coeffBound_mul {D₁ D₂ : Nat} {P Q : k[X][X]} (hP : CoeffBound D₁ P)
    (hQ : CoeffBound D₂ Q) : CoeffBound (D₁ + D₂) (P * Q) := by
  refine ⟨natDegree_mul_le_of_le hP.1 hQ.1, fun j => ?_⟩
  rw [coeff_mul]
  apply natDegree_sum_le_of_forall_le
  intro ij _
  exact natDegree_mul_le_of_le (hP.2 ij.1) (hQ.2 ij.2)

theorem coeffBound_one : CoeffBound 0 (1 : k[X][X]) := by
  refine ⟨by simp, fun j => ?_⟩
  rw [coeff_one]
  split_ifs <;> simp

theorem coeffBound_prod (l : List (k[X][X])) (D : Nat) (h : ∀ Q ∈ l, CoeffBound D Q) :
    CoeffBound (l.length * D) l.prod := by
  induction l with
  | nil => simpa using coeffBound_one
  | cons Q l ih =>
    have hQ := h Q List.mem_cons_self
    have hl := ih (fun Q' hQ' => h Q' (List.mem_cons_of_mem Q hQ'))
    have := coeffBound_mul hQ hl
    simpa [List.length_cons, Nat.succ_mul, Nat.add_comm] using this

/-- The symbolic polynomial of a template of syntactic degree `≤ D` has all degrees `≤ D`. -/
theorem symbolic_coeffBound (f : R →+* k) (c : τ → k) (p : PolyExpr (τ ⊕ Fin 2) R) :
    CoeffBound p.degree (symbolic f c p) := by
  induction p with
  | const r =>
    simpa [symbolic, polyEval, symbolicConst, PolyExpr.degree] using coeffBound_C_C (f r)
  | var i =>
    rcases i with i | i
    · simpa [symbolic, polyEval, symbolicAssignment, PolyExpr.degree] using
        coeffBound_mono (Nat.zero_le 1) (coeffBound_C_C (c i))
    · fin_cases i
      · simpa [symbolic, polyEval, symbolicAssignment, PolyExpr.degree] using coeffBound_C_X
      · simpa [symbolic, polyEval, symbolicAssignment, PolyExpr.degree] using coeffBound_X
  | add a b iha ihb =>
    simpa [symbolic, polyEval, PolyExpr.degree] using coeffBound_add iha ihb
  | mul a b iha ihb =>
    simpa [symbolic, polyEval, PolyExpr.degree] using coeffBound_mul iha ihb

/-! ## Generic clauses specialize off a bounded hypersurface -/

/-- A clause holds generically: its equation polynomials vanish identically and its inequation
polynomials are nonzero as polynomials. -/
def GenericallyHolds (f : R →+* k) (c : τ → k) (cl : Clause (τ ⊕ Fin 2) R) : Prop :=
  ∀ l ∈ cl, if l.2 then symbolic f c l.1 = 0 else symbolic f c l.1 ≠ 0

/-- The product of the inequation polynomials of a clause. -/
def inequationProduct (f : R →+* k) (c : τ → k) (cl : Clause (τ ⊕ Fin 2) R) : k[X][X] :=
  ((cl.filter fun l => !l.2).map fun l => symbolic f c l.1).prod

theorem inequationProduct_ne_zero (f : R →+* k) (c : τ → k) (cl : Clause (τ ⊕ Fin 2) R)
    (h : GenericallyHolds f c cl) : inequationProduct f c cl ≠ 0 := by
  apply List.prod_ne_zero
  intro h0
  obtain ⟨l, hl, hl0⟩ := List.mem_map.mp h0
  have hmem := List.mem_filter.mp hl
  have hgen := h l hmem.1
  have hfalse : l.2 = false := by simpa using hmem.2
  rw [hfalse] at hgen
  simp only [Bool.false_eq_true, if_false] at hgen
  exact hgen hl0

theorem symbolic_dvd_inequationProduct (f : R →+* k) (c : τ → k) (cl : Clause (τ ⊕ Fin 2) R)
    (l : Literal (τ ⊕ Fin 2) R) (hl : l ∈ cl) (hfalse : l.2 = false) :
    symbolic f c l.1 ∣ inequationProduct f c cl := by
  apply List.dvd_prod
  apply List.mem_map.mpr
  exact ⟨l, List.mem_filter.mpr ⟨hl, by simp [hfalse]⟩, rfl⟩

theorem inequationProduct_coeffBound (f : R →+* k) (c : τ → k) (cl : Clause (τ ⊕ Fin 2) R)
    (D : Nat) (hD : ∀ l ∈ cl, l.1.degree ≤ D) :
    CoeffBound (cl.length * D) (inequationProduct f c cl) := by
  have h := coeffBound_prod ((cl.filter fun l => !l.2).map fun l => symbolic f c l.1) D (by
    intro Q hQ
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hQ
    exact coeffBound_mono (hD l (List.mem_filter.mp hl).1) (symbolic_coeffBound f c l.1))
  refine coeffBound_mono ?_ h
  rw [List.length_map]
  exact Nat.mul_le_mul_right _ (List.length_filter_le _ _)

/-- A generically holding clause holds at every rational `(a, b)` off its inequation hypersurface. -/
theorem clauseHolds_of_generic (f : R →+* k) (c : τ → k) (cl : Clause (τ ⊕ Fin 2) R)
    (h : GenericallyHolds f c cl) (a b : k)
    (hab : (specialize (inequationProduct f c cl) a).eval b ≠ 0) :
    clauseHolds f (Sum.elim c ![a, b]) cl := by
  intro l hl
  have hgen := h l hl
  unfold literalHolds
  rw [← symbolic_eval]
  by_cases hb : l.2 = true
  · rw [hb] at hgen ⊢
    simp only [if_true] at hgen ⊢
    rw [hgen]
    simp [specialize]
  · have hfalse : l.2 = false := by simpa using hb
    rw [hfalse]
    simp only [Bool.false_eq_true, if_false]
    intro h0
    apply hab
    obtain ⟨r, hr⟩ := symbolic_dvd_inequationProduct f c cl l hl hfalse
    rw [← evalPair_apply] at h0 ⊢
    rw [hr, map_mul, h0, zero_mul]

/-- Rational specialization: a generically holding clause has a rational instance once
`|k| > 2 · (clause length) · (template degree)`. -/
theorem exists_rational_instance [Fintype k] [DecidableEq k] (f : R →+* k) (c : τ → k)
    (cl : Clause (τ ⊕ Fin 2) R) (h : GenericallyHolds f c cl) (D : Nat)
    (hD : ∀ l ∈ cl, l.1.degree ≤ D) (hq : 2 * (cl.length * D) < Fintype.card k) :
    ∃ a b : k, clauseHolds f (Sum.elim c ![a, b]) cl := by
  have hB := inequationProduct_coeffBound f c cl D hD
  obtain ⟨ab, hab⟩ := exists_not_zero (inequationProduct f c cl)
    (inequationProduct_ne_zero f c cl h) (cl.length * D) hB.1 (hB.2 _) hq
  exact ⟨ab.1, ab.2, clauseHolds_of_generic f c cl h ab.1 ab.2 hab⟩

/-! ## The generic point: algebraically independent `(u, u₀)` detect `GenericallyHolds` -/

section Generic
variable {Ω : Type*} [Field Ω] [Algebra k Ω]

/-- Evaluation of a bivariate polynomial at `(u, u₀) ∈ Ω²`. -/
def genericEval (u u₀ : Ω) : k[X][X] →+* Ω :=
  (evalRingHom u₀).comp (mapRingHom (aeval u : k[X] →ₐ[k] Ω).toRingHom)

theorem genericEval_apply (u u₀ : Ω) (Q : k[X][X]) :
    genericEval u u₀ Q = Q.eval₂ (aeval u : k[X] →ₐ[k] Ω).toRingHom u₀ := by
  simp [genericEval, eval₂_map, eval_map]

theorem aeval_injective_of_transcendental (u : Ω) (hu : Transcendental k u) :
    Function.Injective (aeval u : k[X] →ₐ[k] Ω) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  exact (transcendental_iff.mp hu) p hp

/-- Injectivity at a generic point: `u` transcendental over `k` and `u₀` transcendental over `k[u]`. -/
theorem genericEval_injective (u u₀ : Ω) (hu : Transcendental k u)
    (hu₀ : Transcendental (aeval u : k[X] →ₐ[k] Ω).range u₀) :
    Function.Injective (genericEval (k := k) u u₀) := by
  rw [injective_iff_map_eq_zero]
  intro Q hQ
  by_contra hne
  let φ : k[X] →ₐ[k] (aeval u : k[X] →ₐ[k] Ω).range := (aeval u).rangeRestrict
  have hφ : Function.Injective φ := by
    intro p q hpq
    apply aeval_injective_of_transcendental u hu
    have := congrArg (Subtype.val) hpq
    simpa [φ] using this
  have hQ' : Q.map φ.toRingHom ≠ 0 := (Polynomial.map_ne_zero_iff (f := φ.toRingHom) hφ).mpr hne
  have hcomp : (algebraMap (aeval u : k[X] →ₐ[k] Ω).range Ω).comp φ.toRingHom =
      (aeval u : k[X] →ₐ[k] Ω).toRingHom := RingHom.ext fun p => rfl
  have key : (aeval (R := (aeval u : k[X] →ₐ[k] Ω).range) u₀) (Q.map φ.toRingHom) =
      genericEval u u₀ Q := by
    rw [aeval_def, eval₂_map, hcomp, genericEval_apply]
  have h0 : (aeval (R := (aeval u : k[X] →ₐ[k] Ω).range) u₀) (Q.map φ.toRingHom) = 0 := by
    rw [key]
    exact hQ
  exact hQ' ((transcendental_iff.mp hu₀) _ h0)

/-- Interpretation over `Ω` at `(c, u, u₀)` is the generic evaluation of the symbolic polynomial. -/
theorem symbolic_genericEval (f : R →+* k) (c : τ → k) (p : PolyExpr (τ ⊕ Fin 2) R) (u u₀ : Ω) :
    genericEval u u₀ (symbolic f c p) =
      interpret ((algebraMap k Ω).comp f) (Sum.elim (algebraMap k Ω ∘ c) ![u, u₀]) p := by
  rw [← polyEval_eq_interpret, symbolic, ← polyEval_hom]
  congr 1
  · ext r; simp [genericEval, symbolicConst]
  · funext i
    rcases i with i | i
    · simp [genericEval, symbolicAssignment]
    · fin_cases i <;> simp [genericEval, symbolicAssignment]

/-- A clause holds at a generic point iff it holds generically. -/
theorem clauseHolds_generic_iff (f : R →+* k) (c : τ → k) (cl : Clause (τ ⊕ Fin 2) R)
    (u u₀ : Ω) (hu : Transcendental k u)
    (hu₀ : Transcendental (aeval u : k[X] →ₐ[k] Ω).range u₀) :
    clauseHolds ((algebraMap k Ω).comp f) (Sum.elim (algebraMap k Ω ∘ c) ![u, u₀]) cl ↔
      GenericallyHolds f c cl := by
  have hinj := genericEval_injective (k := k) u u₀ hu hu₀
  unfold clauseHolds GenericallyHolds
  apply forall₂_congr
  intro l _
  unfold literalHolds
  rw [← symbolic_genericEval]
  by_cases hb : l.2 = true
  · rw [hb]
    simp only [if_true]
    exact ⟨fun h => hinj (by simpa using h), fun h => by rw [h, map_zero]⟩
  · have hfalse : l.2 = false := by simpa using hb
    rw [hfalse]
    simp only [Bool.false_eq_true, if_false]
    exact ⟨fun h h0 => h (by rw [h0, map_zero]), fun h h0 => h (hinj (by simpa using h0))⟩

end Generic

end Mathproof.Problem18GenericPointSpecialization20261001
end
end

-- Module 1183/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeSectionStep20261001
section
/-! # Section step glue (item 10): template semantics + generic irreducibility ⟹ `section_step`

Given (a) a fixed integer formula template whose eliminated clauses express "the pencil section
`x_i + a·x_j = b` of the system is irreducible of dimension `r − 1`" over every algebraically
closed field (item 6's expressibility), and (b) irreducibility of the section at a transcendental
pencil member (the Bertini B2 dictionary), the verified specialization layer produces a RATIONAL
pencil member with an irreducible section, i.e. the bridge's `section_step` field.
Lead module (Claude), 2026-10-02. -/

noncomputable section
namespace Mathproof.Problem18ClaudeSectionStep20261001
open Polynomial
open Mathproof.Problem18BoundedEncoding20260930
open Mathproof.Problem18SpecializationSafeElimination20261001
open Mathproof.Problem18QuantifierElimination20261001
open Mathproof.Problem18QuantifiedFormulaElimination20261001
open Mathproof.Problem18GenericPointSpecialization20261001
open Mathproof.Problem18ClaudePointBridge20261001
open Mathproof.Problem18ClaudeSolverAssembly20261001
open Mathproof.Problem18FrobeniusComponentCollision20260930

variable {K : Type} [Field K] [DecidableEq K] [Fintype K]

/-! ## Section systems and base change -/

/-- The section of `fs` by the pencil member `x_i + a·x_j = b`. -/
abbrev sectionSystem {n : Nat} {E : Type} [Field E] (fs : List (MvPolynomial (Fin n) E))
    (i j : Fin n) (a b : E) : List (MvPolynomial (Fin n) E) :=
  fs ++ [MvPolynomial.X i + MvPolynomial.C a * MvPolynomial.X j - MvPolynomial.C b]

theorem sectionSystem_map {n : Nat} {E F : Type} [Field E] [Field F] (φ : E →+* F)
    (fs : List (MvPolynomial (Fin n) E)) (i j : Fin n) (a b : E) :
    (sectionSystem fs i j a b).map (MvPolynomial.map φ) =
      sectionSystem (fs.map (MvPolynomial.map φ)) i j (φ a) (φ b) := by
  simp only [List.map_append, List.map_cons, List.map_nil, map_sub, map_add, map_mul,
    MvPolynomial.map_X, MvPolynomial.map_C]

/-- The geometric ideal of a `K`-system over `L` is the ideal generated by its image. -/
theorem geometricIdeal_map_eq {n : Nat} (L : Type) [Field L] [Algebra K L]
    (gs : List (MvPolynomial (Fin n) K)) :
    geometricIdeal (L := L) (systemSet gs) =
      geometricIdeal (K := L) (L := L) (systemSet (gs.map (MvPolynomial.map (algebraMap K L)))) := by
  unfold geometricIdeal
  congr 1
  ext g
  simp only [Set.mem_image, systemSet, Set.mem_setOf_eq, List.mem_map, Algebra.algebraMap_self,
    MvPolynomial.map_id]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨_, ⟨f, hf, rfl⟩, rfl⟩
  · rintro ⟨g', ⟨f, hf, rfl⟩, rfl⟩
    exact ⟨f, hf, rfl⟩

/-! ## Clause reindexing to the sum type of the specialization lemmas -/

theorem degree_reindex {σ τ : Type*} (u : σ → τ) (p : PolyExpr σ ℤ) :
    (reindex u p).degree = p.degree := by
  induction p <;> simp_all [reindex, PolyExpr.degree]

/-- Reindex a clause on `Fin (c₀ + 2)` so that the last two variables become the pencil pair. -/
abbrev toSumClause {c₀ : Nat} (cl : Clause (Fin (c₀ + 2)) ℤ) : Clause (Fin c₀ ⊕ Fin 2) ℤ :=
  cl.map fun l => (reindex (fun v => finSumFinEquiv.symm v) l.1, l.2)

theorem toSumClause_length {c₀ : Nat} (cl : Clause (Fin (c₀ + 2)) ℤ) :
    (toSumClause cl).length = cl.length := by simp

theorem clauseHolds_toSumClause {c₀ : Nat} {E : Type} [Field E] (x : Fin c₀ ⊕ Fin 2 → E)
    (cl : Clause (Fin (c₀ + 2)) ℤ) :
    clauseHolds (Int.castRingHom E) x (toSumClause cl) ↔
      clauseHolds (Int.castRingHom E) (x ∘ fun v => finSumFinEquiv.symm v) cl := by
  unfold clauseHolds
  simp only [toSumClause, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    literalHolds, interpret_reindex]

theorem toSumClause_degree {c₀ : Nat} (cl : Clause (Fin (c₀ + 2)) ℤ) (D : Nat)
    (h : ∀ l ∈ cl, l.1.degree ≤ D) : ∀ l ∈ toSumClause cl, l.1.degree ≤ D := by
  intro l hl
  obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
  simp only [degree_reindex]
  exact h l' hl'

/-- Clause truth transports along an injective field embedding of the assignment. -/
theorem clauseHolds_map {σ : Type*} {E F : Type} [Field E] [Field F] (φ : E →+* F)
    (x : σ → E) (cl : Clause σ ℤ) :
    clauseHolds (Int.castRingHom E) x cl ↔ clauseHolds (Int.castRingHom F) (φ ∘ x) cl := by
  unfold clauseHolds
  apply forall₂_congr
  intro l _
  unfold literalHolds
  have h : interpret (Int.castRingHom F) (φ ∘ x) l.1 = φ (interpret (Int.castRingHom E) x l.1) := by
    rw [← polyEval_eq_interpret, ← polyEval_eq_interpret, ← polyEval_hom]
    congr 1
    exact RingHom.ext_int _ _
  rw [h]
  by_cases hb : l.2 = true
  · rw [hb]
    simp only [if_true]
    exact ⟨fun h0 => by rw [h0, map_zero], fun h0 => φ.injective (by simpa using h0)⟩
  · have hfalse : l.2 = false := by simpa using hb
    rw [hfalse]
    simp only [Bool.false_eq_true, if_false]
    exact ⟨fun h0 h1 => h0 (φ.injective (by simpa using h1)), fun h0 h1 => h0 (by rw [h1, map_zero])⟩

/-! ## The template contract (item 6 expressibility) -/

/-- A fixed integer formula template expressing, over every algebraically closed field, that the
pencil section of a bounded system is irreducible of dimension `r − 1`. -/
structure SectionTemplate (L : Type) [Field L] [Algebra K L] (n d r c₀ : Nat) where
  /-- Coefficient encoding of a bounded system into the template's coefficient variables. -/
  encode : List (MvPolynomial (Fin n) K) → Fin c₀ → K
  template : Fin n → Fin n → Formula ℤ (c₀ + 2)
  degreeBound : Nat
  template_degree : ∀ (i j : Fin n), ∀ cl ∈ clauses (qe (template i j)), ∀ l ∈ cl,
    l.1.degree ≤ degreeBound
  clauseBound : Nat
  template_clauses : ∀ (i j : Fin n), ∀ cl ∈ clauses (qe (template i j)), cl.length ≤ clauseBound
  /-- Semantics over every algebraically closed `K`-algebra `E`: the template holds at
  `(encode fs, a, b)` iff the section over `E` is irreducible of dimension `r − 1`. -/
  semantics : ∀ (E : Type) [Field E] [Algebra K E] [IsAlgClosed E]
    (fs : List (MvPolynomial (Fin n) K)), Bounded d fs → ∀ (i j : Fin n) (a b : E),
    (template i j).Holds (Int.castRingHom E)
        ((Sum.elim (algebraMap K E ∘ encode fs) ![a, b]) ∘ fun v => finSumFinEquiv.symm v) ↔
      IrredDim (K := E) E (sectionSystem (fs.map (MvPolynomial.map (algebraMap K E))) i j a b) (r - 1)

/-! ## The glue theorem -/

end Mathproof.Problem18ClaudeSectionStep20261001
end
end

-- Module 1185/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudePointBridgeT20261001
section
/-! # Point bridge, transcendence-degree form (item 10)

Same induction as `Problem18ClaudePointBridge20261001`, but the component dimension is the exact
transcendence degree of the component's coordinate ring (agent A's `rk`), and the pencil step may
drop it by any positive amount; the induction is strong induction on that value.  Dimension zero is
discharged by the verified transcendence-degree lemma.  Lead module (Claude), 2026-10-02. -/

namespace Mathproof.Problem18ClaudePointBridgeT20261001
open MvPolynomial
open Mathproof.Problem18FrobeniusComponentCollision20260930
open Mathproof.Problem18ClaudeSolverAssembly20261001
open Mathproof.Problem18ClaudePointBridge20261001
open Mathproof.Problem18ClaudeSectionStep20261001
open Mathproof.Problem18ClaudeDimensionTrdeg20261001
open Mathproof.Problem18ZeroDimFixedComponent20261001

variable {K : Type} [Field K] [DecidableEq K] [Fintype K]
variable (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] [Algebra.IsAlgebraic K L]

/-- The geometric locus is irreducible with coordinate ring of transcendence degree exactly `t`. -/
def IrredDimT {n : Nat} (fs : List (MvPolynomial (Fin n) K)) (t : Nat) : Prop :=
  ∃ P : Ideal (MvPolynomial (Fin n) L),
    (geometricIdeal (L := L) (systemSet fs)).minimalPrimes = {P} ∧
    Algebra.trdeg L (MvPolynomial (Fin n) L ⧸ P) = (t : Cardinal)

/-- Transcendence degree zero: the unique fixed component is a rational point. -/
theorem rational_of_irredDimT_zero {n : Nat} (fs : List (MvPolynomial (Fin n) K))
    (h : IrredDimT L fs 0) : ∃ x : Fin n → K, ∀ f ∈ fs, eval x f = 0 := by
  obtain ⟨P, hP, hdim⟩ := h
  have hmem : P ∈ (geometricIdeal (L := L) (systemSet fs)).minimalPrimes := by
    rw [hP]; exact Set.mem_singleton P
  haveI : P.IsPrime := hmem.isPrime
  have hmax : P.IsMaximal := isMaximal_of_trdeg_eq_zero (k := L) P (by simpa using hdim)
  exact fixed_zero_dim_component_rational_point (systemSet fs) P hmem hmax
    (unique_component_fixed L fs P hP)

/-- The three narrower services behind large-field point existence (trdeg form). -/
structure PointBridgeT (n d : Nat) where
  Qcurve : Nat
  Qpencil : Nat
  /-- Degree of the descended equations (agent A: `descentDegree n d`). -/
  dDesc : Nat
  one_le_dDesc : 1 ≤ dDesc
  /-- Agent B: an irreducible curve (trdeg 1) has a rational point for `|K| > Qcurve`. -/
  curve_point : ∀ fs : List (MvPolynomial (Fin n) K), Bounded dDesc fs → IrredDimT L fs 1 →
    Qcurve < Fintype.card K → ∃ x : Fin n → K, ∀ f ∈ fs, eval x f = 0
  /-- Bertini + specialization: a rational pencil member cuts an irreducible section of
  strictly smaller transcendence degree. -/
  section_step : ∀ (fs : List (MvPolynomial (Fin n) K)) (t : Nat), Bounded dDesc fs → 2 ≤ t →
    IrredDimT L fs t → Qpencil < Fintype.card K →
    ∃ (i j : Fin n) (a b : K) (t' : Nat), t' < t ∧ IrredDimT L (sectionSystem fs i j a b) t'
  /-- Item 6: a Frobenius-fixed component descends to equations over `K`. -/
  descent : ∀ (fs : List (MvPolynomial (Fin n) K)), Bounded d fs → HasFixedComponent L fs →
    ∃ (gs : List (MvPolynomial (Fin n) K)) (t : Nat), Bounded dDesc gs ∧ IrredDimT L gs t ∧
      ∀ x : Fin n → K, (∀ g ∈ gs, eval x g = 0) → ∀ f ∈ fs, eval x f = 0

/-- Strong induction on the transcendence degree through coordinate pencils. -/
theorem rational_of_irredDimT {n d : Nat} (B : PointBridgeT (K := K) L n d)
    (hqc : B.Qcurve < Fintype.card K) (hqp : B.Qpencil < Fintype.card K) :
    ∀ (t : Nat) (fs : List (MvPolynomial (Fin n) K)), Bounded B.dDesc fs → IrredDimT L fs t →
      ∃ x : Fin n → K, ∀ f ∈ fs, eval x f = 0 := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro fs hb hirr
    match t with
    | 0 => exact rational_of_irredDimT_zero L fs hirr
    | 1 => exact B.curve_point fs hb hirr hqc
    | t + 2 =>
      obtain ⟨i, j, a, b, t', ht', hsec⟩ := B.section_step fs (t + 2) hb (by omega) hirr hqp
      obtain ⟨x, hx⟩ := ih t' ht' _ (bounded_append_linear B.one_le_dDesc fs hb i j a b) hsec
      exact ⟨x, fun f hf => hx f (List.mem_append_left _ hf)⟩

/-- The assembly's `pointExistence` field, derived from the trdeg bridge. -/
theorem pointExistence_of_bridgeT {n d : Nat} (B : PointBridgeT (K := K) L n d)
    (fs : List (MvPolynomial (Fin n) K)) (hb : Bounded d fs)
    (hq : max B.Qcurve B.Qpencil < Fintype.card K) (hfix : HasFixedComponent L fs) :
    ∃ x : Fin n → K, ∀ f ∈ fs, eval x f = 0 := by
  obtain ⟨gs, t, hgb, hirr, hsub⟩ := B.descent fs hb hfix
  obtain ⟨x, hx⟩ := rational_of_irredDimT L B (lt_of_le_of_lt (le_max_left _ _) hq)
    (lt_of_le_of_lt (le_max_right _ _) hq) t gs hgb hirr
  exact ⟨x, hsub x hx⟩

end Mathproof.Problem18ClaudePointBridgeT20261001
end

-- Module 1186/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeTranscendentalChart20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! # The chart of a transcendental element

For `t ∈ F` transcendental over `K`, the map `K(X) → F`, `X ↦ t` (through Mathlib's
`RatFunc.algEquivOfTranscendental : K(X) ≃ₐ[K] K⟮t⟯`) and the instances a function-field chart
needs: `Algebra K[X] F`, `Algebra K(X) F`, the three scalar towers, `FunctionField K F` and
separability over `K(X)` when `F / K⟮t⟯` is finite and separable, and `[F : K(X)] = [F : K⟮t⟯]`.

Every statement is prefixed by `letI := chartAlg t ht; letI := chartPolyAlg t ht`, so a consumer
that installs the same two `letI`s gets these facts with literally the same instance terms and no
instance search through the chart.  Claude lane, 2026-10-02. -/

noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 40000

namespace Mathproof.Problem18ClaudeTranscendentalChart20261001

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (t : F) (ht : Transcendental K t)

/-- `K(X) → F`, `X ↦ t`, through `K(X) ≃ K⟮t⟯ ⊆ F`. -/
def chartHom : RatFunc K →+* F :=
  (IntermediateField.adjoin K {t}).val.toRingHom.comp
    (RatFunc.algEquivOfTranscendental t ht).toAlgHom.toRingHom

/-- The chart algebra `K(X) → F`. -/
def chartAlg : Algebra (RatFunc K) F := (chartHom t ht).toAlgebra

/-- The chart algebra `K[X] → F`. -/
def chartPolyAlg : Algebra (Polynomial K) F :=
  ((chartHom t ht).comp (algebraMap (Polynomial K) (RatFunc K))).toAlgebra

theorem chartHom_poly (p : Polynomial K) :
    chartHom t ht (algebraMap (Polynomial K) (RatFunc K) p) = Polynomial.aeval t p := by
  change (IntermediateField.adjoin K {t}).val
      (RatFunc.algEquivOfTranscendental t ht (algebraMap (Polynomial K) (RatFunc K) p)) = _
  rw [RatFunc.algEquivOfTranscendental_algebraMap, ← Polynomial.aeval_algHom_apply]
  rfl

theorem chart_poly_apply (p : Polynomial K) :
    letI := chartPolyAlg t ht
    algebraMap (Polynomial K) F p = Polynomial.aeval t p :=
  chartHom_poly t ht p

theorem chart_X :
    letI := chartAlg t ht
    algebraMap (RatFunc K) F RatFunc.X = t := by
  show ((RatFunc.algEquivOfTranscendental t ht RatFunc.X : IntermediateField.adjoin K {t}) : F) = t
  exact RatFunc.algEquivOfTranscendental_X t ht

theorem chart_tower_poly_rat :
    letI := chartAlg t ht
    letI := chartPolyAlg t ht
    IsScalarTower (Polynomial K) (RatFunc K) F :=
  letI := chartAlg t ht
  letI := chartPolyAlg t ht
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem chart_tower_const_poly :
    letI := chartPolyAlg t ht
    IsScalarTower K (Polynomial K) F := by
  letI := chartPolyAlg t ht
  refine IsScalarTower.of_algebraMap_eq fun c => ?_
  rw [chart_poly_apply t ht, Polynomial.algebraMap_eq, Polynomial.aeval_C]

theorem chart_tower_const_rat :
    letI := chartAlg t ht
    IsScalarTower K (RatFunc K) F := by
  letI := chartAlg t ht
  refine IsScalarTower.of_algebraMap_eq fun c => ?_
  change _ = (IntermediateField.adjoin K {t}).val
    (RatFunc.algEquivOfTranscendental t ht (algebraMap K (RatFunc K) c))
  rw [AlgEquiv.commutes, AlgHom.commutes]

section Transfer
variable [FiniteDimensional (IntermediateField.adjoin K {t}) F]

/-- The auxiliary `K(X)`-algebra structure on `K⟮t⟯`. -/
def ratAdjoinAlg : Algebra (RatFunc K) (IntermediateField.adjoin K {t}) :=
  (RatFunc.algEquivOfTranscendental t ht).toAlgHom.toRingHom.toAlgebra

theorem chart_functionField :
    letI := chartAlg t ht
    _root_.FunctionField K F := by
  letI := chartAlg t ht
  letI := ratAdjoinAlg t ht
  haveI : IsScalarTower (RatFunc K) (IntermediateField.adjoin K {t}) F :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Module.Finite (RatFunc K) (IntermediateField.adjoin K {t}) :=
    Module.Finite.of_surjective (Algebra.linearMap (RatFunc K) (IntermediateField.adjoin K {t}))
      (RatFunc.algEquivOfTranscendental t ht).surjective
  exact Module.Finite.trans (IntermediateField.adjoin K {t}) F

/-- `K(X) ≃ K⟮t⟯` as `K(X)`-algebras. -/
def ratAdjoinEquiv :
    letI := ratAdjoinAlg t ht
    RatFunc K ≃ₐ[RatFunc K] IntermediateField.adjoin K {t} :=
  letI := ratAdjoinAlg t ht
  AlgEquiv.ofRingEquiv (f := (RatFunc.algEquivOfTranscendental t ht).toRingEquiv) (fun _ => rfl)

theorem chart_finrank :
    letI := chartAlg t ht
    Module.finrank (RatFunc K) F = Module.finrank (IntermediateField.adjoin K {t}) F := by
  letI := chartAlg t ht
  letI := ratAdjoinAlg t ht
  haveI : IsScalarTower (RatFunc K) (IntermediateField.adjoin K {t}) F :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  rw [← Module.finrank_mul_finrank (RatFunc K) (IntermediateField.adjoin K {t}) F,
    ← (ratAdjoinEquiv t ht).toLinearEquiv.finrank_eq, Module.finrank_self, one_mul]

theorem chart_separable [Algebra.IsSeparable (IntermediateField.adjoin K {t}) F] :
    letI := chartAlg t ht
    Algebra.IsSeparable (RatFunc K) F := by
  letI := chartAlg t ht
  letI := ratAdjoinAlg t ht
  haveI : IsScalarTower (RatFunc K) (IntermediateField.adjoin K {t}) F :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.IsSeparable (RatFunc K) (IntermediateField.adjoin K {t}) :=
    AlgEquiv.Algebra.isSeparable (ratAdjoinEquiv t ht)
  exact Algebra.IsSeparable.trans (RatFunc K) (IntermediateField.adjoin K {t}) F

/-- `F = K(t, z)` makes `z` a generator of `F` as a `K(X)`-algebra. -/
theorem chart_adjoin_eq_top (z : F) (hz : IntermediateField.adjoin K {t, z} = ⊤) :
    letI := chartAlg t ht
    Algebra.adjoin (RatFunc K) {z} = ⊤ := by
  letI := chartAlg t ht
  haveI := chart_tower_const_rat t ht
  haveI := chart_functionField t ht
  have hIF : IntermediateField.adjoin (RatFunc K) {z} = ⊤ := by
    apply (IntermediateField.restrictScalars_eq_top_iff (K := K)).mp
    rw [← top_le_iff, ← hz, IntermediateField.adjoin_le_iff]
    intro w hw
    rcases hw with rfl | hw
    · rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars, ← chart_X w ht]
      exact IntermediateField.algebraMap_mem _ _
    · rw [Set.mem_singleton_iff] at hw
      rw [hw, SetLike.mem_coe, IntermediateField.mem_restrictScalars]
      exact IntermediateField.mem_adjoin_simple_self _ _
  have hzint : IsIntegral (RatFunc K) z := Algebra.IsIntegral.isIntegral z
  exact (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic hzint.isAlgebraic).mp hIF

end Transfer

end Mathproof.Problem18ClaudeTranscendentalChart20261001
end
end

-- Module 1187/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeCurveInputs20261001
section
/-! # Curve case of item 10: the exact remaining inputs

`curvePoint_of_inputs` proves the `curve_point` field of the point bridge,

  `∀ fs, Bounded dd fs → IrredDimT L fs 1 → Qc < |K| → ∃ x, ∀ f ∈ fs, eval x f = 0`,

from verified modules only, with the remaining facts as explicit hypotheses:

* (H1) `WeilLower K`: the Weil lower bound for degree-one places (agent B's `degree_one_lower`);
* (H2) `CoordRelations`: nonmonic relations of the coordinates over `K[t]`, coefficient degree
  `≤ B` and degree `≤ Dg` in the coordinate;
* (H3) `CoordDegree`: `[F : K(t)] ≤ Dg`;
* (H4) `PrimitiveRelation`: a primitive element of `F = K(t, z)` with a bounded nonmonic relation.

H2–H4 are stated without any chart, through `Polynomial.aeval t` and `IntermediateField.adjoin`,
for every coordinate `t` of the component that is transcendental over `K`.  The chart
`K(X) → F, X ↦ t` and all its instances are constructed here (`chartHom`), and the numerical
side condition is discharged by an explicit `Qc`.  Claude lane, 2026-10-02. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 40000

namespace Mathproof.Problem18ClaudeCurveInputs20261001
open MvPolynomial FunctionField FunctionField.Chart
open Mathproof.Problem18FixedComponentCoordinateField20261001
open Mathproof.Problem18FrobeniusComponentCollision20260930
open Mathproof.Problem18ClaudeSolverAssembly20261001
open Mathproof.Problem18ClaudePointBridge20261001
open Mathproof.Problem18ClaudePointBridgeT20261001
open Mathproof.Problem18ClaudeTranscendentalChart20261001

/-! ## The remaining inputs -/

section Inputs
variable (K : Type) [Field K] [Fintype K]

/-- (H1) The Weil lower bound for degree-one places, for every function field over `K` with a
separating chart and full constants (the type of agent B's `degree_one_lower`). -/
def WeilLower : Prop :=
  ∀ (F : Type) [Field F] [Algebra K F] [Algebra (Polynomial K) F] [Algebra (RatFunc K) F]
    [IsScalarTower K (Polynomial K) F] [IsScalarTower (Polynomial K) (RatFunc K) F]
    [_root_.FunctionField K F] [Algebra.IsSeparable (RatFunc K) F]
    [FunctionField.IsFullConstantField K F],
    (Nat.card K : ℝ) + 1 - 2 * (genus K F : ℝ) * Real.sqrt (Nat.card K) ≤
      (Nat.card {P : Place K F // P.degree = 1} : ℝ)

/-- A nonmonic relation `a(t) y^h + Σ_{k<h} c_k(t) y^k = 0` with `a ≠ 0` and all coefficient
degrees at most `B`. -/
def NonmonicRelation {F : Type*} [Field F] [Algebra K F] (B : ℕ) (t y : F) : Prop :=
  ∃ (h : ℕ) (c : Fin h → Polynomial K) (a : Polynomial K), a ≠ 0 ∧ a.natDegree ≤ B ∧
    (∀ k, (c k).natDegree ≤ B) ∧
    Polynomial.aeval t a * y ^ h + ∑ k : Fin h, Polynomial.aeval t (c k) * y ^ k.val = 0

/-- A nonmonic relation as above of degree `h ≤ D` in `y`. -/
def BoundedRelation {F : Type*} [Field F] [Algebra K F] (B D : ℕ) (t y : F) : Prop :=
  ∃ (h : ℕ), h ≤ D ∧ ∃ (c : Fin h → Polynomial K) (a : Polynomial K), a ≠ 0 ∧
    a.natDegree ≤ B ∧ (∀ k, (c k).natDegree ≤ B) ∧
    Polynomial.aeval t a * y ^ h + ∑ k : Fin h, Polynomial.aeval t (c k) * y ^ k.val = 0

/-- `[F : K⟮t⟯]`, stated on an arbitrary field so that no instance search runs on a concrete `F`. -/
def degOver {F : Type*} [Field F] [Algebra K F] (t : F) : ℕ :=
  Module.finrank (IntermediateField.adjoin K {t}) F

/-- `F = K(t, z)`. -/
def GeneratesWith {F : Type*} [Field F] [Algebra K F] (t z : F) : Prop :=
  IntermediateField.adjoin K {t, z} = ⊤

variable {K} {L : Type} [Field L] [Algebra K L] [IsAlgClosed L] [Algebra.IsAlgebraic K L]

/-- The quantifier prefix shared by H2–H4: a bounded system whose geometric locus is an
irreducible curve with component `P`, and a coordinate `t = y i` transcendental over `K`. -/
def ForCurveCoordinates (n dd : ℕ)
    (Φ : ∀ (P : Ideal (MvPolynomial (Fin n) L)) [P.IsPrime], Fin n → Prop) : Prop :=
  ∀ (fs : List (MvPolynomial (Fin n) K)), Bounded dd fs →
    ∀ (P : Ideal (MvPolynomial (Fin n) L)) [P.IsPrime],
      (geometricIdeal (L := L) (systemSet fs)).minimalPrimes = {P} →
      Algebra.trdeg L (MvPolynomial (Fin n) L ⧸ P) = 1 →
      ∀ i : Fin n, Transcendental K (coordinate (K := K) P i) → Φ P i

/-- (H2) Every coordinate satisfies a nonmonic relation over `K[t]` of coefficient degree `≤ B`
and degree `≤ Dg` in the coordinate. -/
def CoordRelations (n dd B Dg : ℕ) : Prop :=
  ForCurveCoordinates (K := K) (L := L) n dd fun P _ i =>
    ∀ j, BoundedRelation K B Dg (coordinate (K := K) P i) (coordinate (K := K) P j)

/-- (H3) The function field has degree at most `Dg` over `K(t)`. -/
def CoordDegree (n dd Dg : ℕ) : Prop :=
  ForCurveCoordinates (K := K) (L := L) n dd fun P _ i =>
    degOver K (coordinate (K := K) P i) ≤ Dg

end Inputs

/-! ## The point on a function field with a separating coordinate -/

section Core
variable {K : Type} [Field K] [Fintype K]

theorem point_of_separating_coordinate (F : Type) [Field F] [Algebra K F]
    [FunctionField.IsFullConstantField K F] {n : ℕ} (y : Fin n → F) (i : Fin n)
    (ht : Transcendental K (y i))
    [FiniteDimensional (IntermediateField.adjoin K {y i}) F]
    [Algebra.IsSeparable (IntermediateField.adjoin K {y i}) F]
    (B Bz Dg : ℕ) (hrel : ∀ j, BoundedRelation K B Dg (y i) (y j))
    (hdeg : degOver K (y i) ≤ Dg)
    (hprim : ∃ z : F, GeneratesWith K (y i) z ∧ NonmonicRelation K Bz (y i) z)
    (hW : WeilLower K)
    (hnum : (2 * n * B * Dg : ℝ) <
      (Nat.card K : ℝ) + 1 - 2 * ((2 * Bz * Dg ^ 3 : ℕ) : ℝ) * Real.sqrt (Nat.card K))
    (S : Set (MvPolynomial (Fin n) K)) (hS : ∀ f ∈ S, aeval y f = 0) :
    ∃ x : Fin n → K, ∀ f ∈ S, eval x f = 0 := by
  classical
  -- the chart `K(X) → F`, `X ↦ y i`, with all instances supplied explicitly
  letI := chartAlg (y i) ht
  letI := chartPolyAlg (y i) ht
  haveI := chart_tower_poly_rat (y i) ht
  haveI := chart_tower_const_poly (y i) ht
  haveI := chart_functionField (y i) ht
  haveI := chart_separable (y i) ht
  have hpoly : ∀ p : Polynomial K, algebraMap (Polynomial K) F p = Polynomial.aeval (y i) p :=
    chart_poly_apply (y i) ht
  have hfr : Module.finrank (RatFunc K) F = degOver K (y i) := chart_finrank (y i) ht
  -- the coordinate relations in chart form
  choose h _hhD c a ha haB hc hroot using hrel
  have hy : ∀ j, algebraMap (Polynomial K) F (a j) * y j ^ h j +
      ∑ k : Fin (h j), algebraMap (Polynomial K) F (c j k) * y j ^ k.val = 0 := by
    intro j
    simp only [hpoly]
    exact hroot j
  -- the genus bound from the primitive element
  obtain ⟨z, hzgen, hz, cz, az, haz, hazB, hcz, hzroot⟩ := hprim
  have hadj : Algebra.adjoin (RatFunc K) {z} = ⊤ := chart_adjoin_eq_top (y i) ht z hzgen
  have hzint : IsIntegral (RatFunc K) z := Algebra.IsIntegral.isIntegral z
  let pb : PowerBasis (RatFunc K) F := PowerBasis.ofAdjoinEqTop hzint hadj
  have hzroot' : algebraMap (Polynomial K) F az * pb.gen ^ hz +
      ∑ k : Fin hz, algebraMap (Polynomial K) F (cz k) * pb.gen ^ k.val = 0 := by
    simp only [hpoly]
    exact hzroot
  have hgen := Problem18NonmonicPoleBound20261001.nonmonic_power_basis_genus_bound K F pb cz az
    haz Bz hcz hazB hzroot'
  have hdim : pb.dim ≤ Dg := by
    rw [← pb.finrank, hfr]
    exact hdeg
  have hdim1 : 1 ≤ pb.dim := pb.dim_pos
  have hgenus : (genus K F : ℤ) ≤ 2 * Bz * Dg ^ 3 := by
    have h3 : (pb.dim : ℤ) ^ 3 ≤ (Dg : ℤ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast hdim) 3
    have h1 : (1 : ℤ) ≤ pb.dim := by exact_mod_cast hdim1
    have hB : (0 : ℤ) ≤ 2 * Bz := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h3 hB]
  have hgenusR : (genus K F : ℝ) ≤ ((2 * Bz * Dg ^ 3 : ℕ) : ℝ) := by
    have : (genus K F : ℤ) ≤ ((2 * Bz * Dg ^ 3 : ℕ) : ℤ) := by push_cast; exact hgenus
    exact_mod_cast this
  -- the place count
  have hWF := hW F
  have hcountR : (2 * n * B * Module.finrank (RatFunc K) F : ℝ) <
      (Nat.card {P : Place K F // P.degree = 1} : ℝ) := by
    have hfrD : (Module.finrank (RatFunc K) F : ℝ) ≤ Dg := by
      rw [hfr]; exact_mod_cast hdeg
    have hsq := Real.sqrt_nonneg (Nat.card K : ℝ)
    have h1 : (2 * n * B * Module.finrank (RatFunc K) F : ℝ) ≤ 2 * n * B * Dg := by
      have : (0 : ℝ) ≤ 2 * n * B := by positivity
      exact mul_le_mul_of_nonneg_left hfrD this
    have h2 : 2 * (genus K F : ℝ) * Real.sqrt (Nat.card K) ≤
        2 * ((2 * Bz * Dg ^ 3 : ℕ) : ℝ) * Real.sqrt (Nat.card K) := by
      have := mul_le_mul_of_nonneg_right hgenusR hsq
      linarith
    linarith
  have hcount : 2 * (n : ℤ) * B * Module.finrank (RatFunc K) F <
      (Nat.card {P : Place K F // P.degree = 1} : ℤ) := by
    have : 2 * n * B * Module.finrank (RatFunc K) F <
        Nat.card {P : Place K F // P.degree = 1} := by
      exact_mod_cast hcountR
    exact_mod_cast this
  exact Problem18NonmonicPoleBound20261001.affine_point_of_nonmonic_relations K F y h c a ha B hc
    haB hy S hS hcount

end Core

/-! ## The numerical side condition -/

/-- An explicit field-size threshold for the curve case. -/
def curveQc (n B Bz Dg : ℕ) : ℕ := (2 * n * B * Dg + 4 * Bz * Dg ^ 3 + 1) ^ 2

theorem curveQc_spec (n B Bz Dg q : ℕ) (hq : curveQc n B Bz Dg < q) :
    (2 * n * B * Dg : ℝ) < (q : ℝ) + 1 - 2 * ((2 * Bz * Dg ^ 3 : ℕ) : ℝ) * Real.sqrt q := by
  have hq' : ((2 * n * B * Dg + 4 * Bz * Dg ^ 3 + 1 : ℝ)) ^ 2 < (q : ℝ) := by
    have h2 : (((2 * n * B * Dg + 4 * Bz * Dg ^ 3 + 1) ^ 2 : ℕ) : ℝ) < (q : ℝ) := by
      exact_mod_cast hq
    push_cast at h2
    exact h2
  have hs2 : Real.sqrt (q : ℝ) ^ 2 = q := Real.sq_sqrt (Nat.cast_nonneg q)
  have hs0 : 0 ≤ Real.sqrt (q : ℝ) := Real.sqrt_nonneg _
  have hM : (2 * n * B * Dg + 4 * Bz * Dg ^ 3 + 1 : ℝ) < Real.sqrt q :=
    (Real.lt_sqrt (by positivity)).mpr hq'
  have ha0 : (0 : ℝ) ≤ 2 * n * B * Dg := by positivity
  have hb0 : (0 : ℝ) ≤ 4 * Bz * Dg ^ 3 := by positivity
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hM.le hs0]

/-! ## The `curve_point` field -/

section Assembly
variable {K : Type} [Field K] [DecidableEq K] [Fintype K]

end Assembly

end Mathproof.Problem18ClaudeCurveInputs20261001
end
end

-- Module 1188/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeCharpolyDegree20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-! # Coefficient degrees of a characteristic polynomial over `K[t]`

For a square matrix `M` over `K[t]` whose entries have degree `≤ D`, the coefficient of `X^(N-m)`
in `charpoly M` has degree `≤ m·D`.  Proof: give `t^a X^b` the weight `a + D·b`; the entries of
`X·I − M` have weight `≤ D`, so every term of the determinant expansion has weight `≤ N·D`.
Claude lane, 2026-10-02. -/

noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 40000

namespace Mathproof.Problem18ClaudeCharpolyDegree20261001
open Polynomial

variable {K : Type*} [CommRing K]

/-- Weighted degree `≤ w` for the weight `deg_t + D·deg_X`; zero coefficients are free. -/
def WDeg (D w : ℕ) (p : Polynomial (Polynomial K)) : Prop :=
  ∀ k, (p.coeff k).natDegree + D * k ≤ w ∨ p.coeff k = 0

/-- The disjunctive bound is preserved by sums. -/
theorem bound_add {c w : ℕ} {a b : Polynomial K}
    (ha : a.natDegree + c ≤ w ∨ a = 0) (hb : b.natDegree + c ≤ w ∨ b = 0) :
    (a + b).natDegree + c ≤ w ∨ a + b = 0 := by
  rcases ha with ha | rfl
  · rcases hb with hb | rfl
    · left
      have := Polynomial.natDegree_add_le a b
      omega
    · left; simpa using ha
  · simpa using hb

theorem bound_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial K) {c w : ℕ}
    (h : ∀ i ∈ s, (f i).natDegree + c ≤ w ∨ f i = 0) :
    (∑ i ∈ s, f i).natDegree + c ≤ w ∨ ∑ i ∈ s, f i = 0 :=
  Finset.sum_induction f (fun x => x.natDegree + c ≤ w ∨ x = 0)
    (fun _ _ ha hb => bound_add ha hb) (Or.inr rfl) h

theorem WDeg.zero (D w : ℕ) : WDeg (K := K) D w 0 := fun k => Or.inr (by simp)

theorem WDeg.add {D w : ℕ} {p q : Polynomial (Polynomial K)} (hp : WDeg D w p)
    (hq : WDeg D w q) : WDeg D w (p + q) := fun k => by
  rw [Polynomial.coeff_add]
  exact bound_add (hp k) (hq k)

theorem WDeg.neg {D w : ℕ} {p : Polynomial (Polynomial K)} (hp : WDeg D w p) :
    WDeg D w (-p) := fun k => by
  rw [Polynomial.coeff_neg, Polynomial.natDegree_neg, neg_eq_zero]
  exact hp k

theorem WDeg.sub {D w : ℕ} {p q : Polynomial (Polynomial K)} (hp : WDeg D w p)
    (hq : WDeg D w q) : WDeg D w (p - q) := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg

theorem WDeg.mono {D w w' : ℕ} {p : Polynomial (Polynomial K)} (hp : WDeg D w p)
    (hw : w ≤ w') : WDeg D w' p := fun k => (hp k).imp (fun h => h.trans hw) id

theorem WDeg.mul {D w w' : ℕ} {p q : Polynomial (Polynomial K)} (hp : WDeg D w p)
    (hq : WDeg D w' q) : WDeg D (w + w') (p * q) := fun k => by
  rw [Polynomial.coeff_mul]
  apply bound_sum
  intro x hx
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rcases hp x.1 with h1 | h1
  · rcases hq x.2 with h2 | h2
    · left
      have hm := Polynomial.natDegree_mul_le (p := p.coeff x.1) (q := q.coeff x.2)
      have hk : D * k = D * x.1 + D * x.2 := by rw [← hx, mul_add]
      omega
    · right; rw [h2, mul_zero]
  · right; rw [h1, zero_mul]

theorem WDeg.X (D : ℕ) : WDeg (K := K) D D Polynomial.X := fun k => by
  rw [Polynomial.coeff_X]
  split_ifs with h
  · left; subst h; simp
  · right; rfl

theorem WDeg.C {D : ℕ} {a : Polynomial K} (ha : a.natDegree ≤ D) :
    WDeg D D (Polynomial.C a) := fun k => by
  rw [Polynomial.coeff_C]
  split_ifs with h
  · left; subst h; simpa using ha
  · right; rfl

theorem WDeg.one (D : ℕ) : WDeg (K := K) D 0 1 := fun k => by
  rw [Polynomial.coeff_one]
  split_ifs with h
  · left; subst h; simp
  · right; rfl

theorem WDeg.prod {ι : Type*} (s : Finset ι) (f : ι → Polynomial (Polynomial K)) {D w : ℕ}
    (h : ∀ i ∈ s, WDeg D w (f i)) : WDeg D (s.card * w) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using WDeg.one (K := K) D
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    exact (h i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem WDeg.sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial (Polynomial K)) {D w : ℕ}
    (h : ∀ i ∈ s, WDeg D w (f i)) : WDeg D w (∑ i ∈ s, f i) :=
  Finset.sum_induction f (WDeg D w) (fun _ _ ha hb => ha.add hb) (WDeg.zero D w) h

theorem WDeg.units_smul {D w : ℕ} {p : Polynomial (Polynomial K)} (hp : WDeg D w p) (u : ℤˣ) :
    WDeg D w (u • p) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using hp
  · simpa using hp.neg

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem charmatrix_wdeg (M : Matrix ι ι (Polynomial K)) {D : ℕ}
    (hM : ∀ i j, (M i j).natDegree ≤ D) (i j : ι) :
    WDeg D D (Matrix.charmatrix M i j) := by
  rw [Matrix.charmatrix_apply]
  by_cases h : i = j
  · subst h
    rw [Matrix.diagonal_apply_eq]
    exact (WDeg.X D).sub (WDeg.C (hM i i))
  · rw [Matrix.diagonal_apply_ne _ h, zero_sub]
    exact (WDeg.C (hM i j)).neg

theorem charpoly_wdeg (M : Matrix ι ι (Polynomial K)) {D : ℕ}
    (hM : ∀ i j, (M i j).natDegree ≤ D) : WDeg D (Fintype.card ι * D) M.charpoly := by
  rw [Matrix.charpoly, Matrix.det_apply]
  apply WDeg.sum
  intro σ _
  apply WDeg.units_smul
  have h := WDeg.prod (Finset.univ : Finset ι)
    (fun i => Matrix.charmatrix M (σ i) i) (fun i _ => charmatrix_wdeg M hM (σ i) i)
  simpa [Finset.card_univ] using h

/-- The same bound indexed by the exponent: `deg coeff_k ≤ (N - k)·D`. -/
theorem charpoly_coeff_natDegree_le' (M : Matrix ι ι (Polynomial K)) {D : ℕ}
    (hM : ∀ i j, (M i j).natDegree ≤ D) (k : ℕ) :
    (M.charpoly.coeff k).natDegree ≤ (Fintype.card ι - k) * D := by
  rcases charpoly_wdeg M hM k with h | h
  · have : D * k + (Fintype.card ι - k) * D ≥ Fintype.card ι * D := by
      rw [mul_comm D k, ← add_mul]
      exact Nat.mul_le_mul_right D (by omega)
    omega
  · rw [h, Polynomial.natDegree_zero]
    exact Nat.zero_le _

end Mathproof.Problem18ClaudeCharpolyDegree20261001
end
end

