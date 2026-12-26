/-
Copyright (c) 2026 David Ganz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported to the module system in 2026. For third-party work see NOTICE.
-/
module
public import TI.M0601

@[expose] public section
set_option linter.all false

-- Module 726/1686: Mathproof.Meta.Problem18EliminationWords20260929
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring SemiRingCat.instSemiringObjForgetRingHomCarrier AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Problem18EliminationWords20260929
open Problem18Elimination20260929 Problem18ArrayElimination20260929
open Problem18EliminationRecord20260929 Problem18ComputableWordCore20260929
variable {K : Type*} [Field K] [DecidableEq K] {m n : ℕ}

def encoding : Matrix (Fin n) (Fin n) K ≃ₗ[K] (Fin (n * n) → K) :=
  matrixEncoding (Equiv.refl _) (Equiv.refl _)
def pack (A : Matrix (Fin n) (Fin n) K) : Vector K (n * n) :=
  Vector.ofFn (encoding A)
def unpack (v : Vector K (n * n)) : Matrix (Fin n) (Fin n) K := encoding.symm (read v)
@[simp] theorem read_pack (A : Matrix (Fin n) (Fin n) K) : read (pack A) = encoding A :=
  read_ofFn _
@[simp] theorem unpack_pack (A : Matrix (Fin n) (Fin n) K) : unpack (pack A) = A := by
  simp [unpack]

end Problem18EliminationWords20260929
end

-- Module 758/1686: Mathproof.Meta.Problem18IMPConcreteElimination20261001
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace Mathproof.Problem18IMPConcreteElimination20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeFieldMacros20261001 Problem18ClaudeFieldMacrosInstancePow20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001
open Problem18ClaudeIMPReduce20261001 Problem18ClaudeIMPCompress20261001
open Problem18ClaudeIMPLoad20261001 Problem18ClaudeIMPPivot20261001
open Problem18PolynomialCompression20261001
open Problem18Elimination20260929 Problem18ArrayElimination20260929

noncomputable section
def anchorPresentation_m0757 : FieldPresentation (ZMod 2) :=
  Classical.choice (Problem18FieldPresentation20260930.exists_fieldPresentation (ZMod 2))

/-- Static syntax instantiated once. The dummy field supplies only erased
semantic proofs: the following equalities identify the literal same code for
all supplied fields and presentations. No arithmetic oracle is an input. -/
def compressProgram (q : RNames) (cn : CNames) : Com :=
  compressCom (fieldMacros anchorPresentation_m0757) q cn

def reduceProgram (q : RNames) : Com :=
  reduceLoop (fieldMacros anchorPresentation_m0757) q

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem compressProgram_eq (q : RNames) (cn : CNames) :
    compressProgram q cn=compressCom (fieldMacros F) q cn := rfl

theorem reduceProgram_eq (q : RNames) :
    reduceProgram q=reduceLoop (fieldMacros F) q := rfl

/-- Native compression specialized to the actual field implementation and a
single presentation-independent program. It outputs both a basis and its rank. -/
theorem compress_run_concrete (q : RNames) (hq : q.Valid canonical) (cn : CNames)
    (hc : cn.Valid canonical q) {B Sn : Nat} {σ : Env}
    (hS : Slots F canonical q.WS Sn B σ) {N : Nat} (rows : List (Vector K N))
    (hN : σ.vars q.N=N) (hR : σ.vars cn.R=rows.length)
    (hfit : inStart N rows.length≤Sn) (hz : val F canonical q.WS σ 0=0)
    (hRB : rows.length<B)
    (hin : ∀t (ht:t< rows.length) (k:Fin N),
      val F canonical q.WS σ (inStart N t+k.val)=read (rows[t]'ht) k) :
    ∃τ,Run B (compressProgram q cn) σ τ
        (compressCost (fieldMacros F) q cn N rows.length) ∧
      Slots F canonical q.WS Sn B τ ∧
      τ.vars cn.cc=Module.finrank K (rowSpan (K:=K) (rows.map read)) ∧
      (compress rows).1=chosenOf (val F canonical q.WS τ) N (τ.vars cn.cc) ∧
      (∀ s < Sn, (s = 0 ∨ inStart N 0 ≤ s) → val F canonical q.WS τ s = val F canonical q.WS σ s) ∧
      (∀x,x∉regNames canonical→x∉movingC q cn→τ.vars x=σ.vars x) ∧
      (∀a,a≠canonical.mem→a≠canonical.scratch→τ.arrs a=σ.arrs a) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨τ,hr,hs,hrank,hbasis,hmem,hvars,harrays,hi,ho⟩:=
    compress_run (fieldMacros F) q hq cn hc hS rows hN hR hfit hz hRB hin
  refine ⟨τ,?_,hs,hrank.trans (compress_finrank rows),hbasis,hmem,hvars,harrays,hi,ho⟩
  simpa only [compressProgram_eq F] using hr

/-- Exact matrix rank at every rank and in empty dimensions. The input columns
are the same dense vectors used by the verified functional matrixRank call. -/
theorem matrix_rank_run (q : RNames) (hq : q.Valid canonical) (cn : CNames)
    (hc : cn.Valid canonical q) {B Sn m n : Nat} {σ : Env}
    (hS : Slots F canonical q.WS Sn B σ) (A : Matrix (Fin m) (Fin n) K)
    (hN : σ.vars q.N=m) (hR : σ.vars cn.R=n)
    (hfit : inStart m n≤Sn) (hz : val F canonical q.WS σ 0=0) (hnB:n<B)
    (hin : ∀j:Fin n,∀i:Fin m,
      val F canonical q.WS σ (inStart m j.val+i.val)=A i j) :
    ∃τ,Run B (compressProgram q cn) σ τ (compressCost (fieldMacros F) q cn m n) ∧
      Slots F canonical q.WS Sn B τ ∧ τ.vars cn.cc=A.rank ∧
      (∀x,x∉regNames canonical→x∉movingC q cn→τ.vars x=σ.vars x) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  let rs : List (Vector K m):=(List.finRange n).map (fun j=>Vector.ofFn (fun i=>A i j))
  have hlen : rs.length=n := by simp [rs]
  have hin' : ∀t (ht:t< rs.length) (i:Fin m),
      val F canonical q.WS σ (inStart m t+i.val)=read (rs[t]'ht) i := by
    intro t ht i
    simpa [rs,read_ofFn] using hin ⟨t,by simpa [hlen] using ht⟩ i
  obtain ⟨τ,hr,hs,hc',hbasis,hmem,hvars,harrays,hi,ho⟩:=
    compress_run (fieldMacros F) q hq cn hc hS rs hN (by simpa [hlen] using hR)
      (by simpa [hlen] using hfit) hz (by simpa [hlen] using hnB) hin'
  refine ⟨τ,?_,hs,?_,hvars,hi,ho⟩
  · simpa only [compressProgram_eq F,hlen] using hr
  · exact hc'.trans (matrixRank_correct A)

/-- The existing augmented Gaussian reduction is used literally; arbitrary
coordinate counts and singular rows are covered by its original semantics. -/
theorem reduce_run_concrete (q : RNames) (hq : q.Valid canonical)
    {B Sn : Nat} {σ : Env} (hS : Slots F canonical q.WS Sn B σ)
    {N n c : Nat} (hN : σ.vars q.N=N) (hn : σ.vars q.n=n) (hc : σ.vars q.c=c)
    (hnN:n≤N) (hfit : rowStart N c≤Sn) (hz : val F canonical q.WS σ 0=0) (hcB:c<B) :
    ∃τ,Run B (reduceProgram q) σ τ (reduceCost (fieldMacros F) q N n c) ∧
      Slots F canonical q.WS Sn B τ ∧
      rowVec (val F canonical q.WS τ) 5 N=
        reduce (List.finRange n) (observe (Fin.castLE hnN))
          (restRows (val F canonical q.WS σ) N c 0) (rowVec (val F canonical q.WS σ) 5 N) ∧
      (∀ s < Sn, (s = 0 ∨ rowStart N c ≤ s) → val F canonical q.WS τ s = val F canonical q.WS σ s) ∧
      (∀x,x∉regNames canonical→x∉q.moving→τ.vars x=σ.vars x) ∧
      (∀a,a≠canonical.mem→a≠canonical.scratch→τ.arrs a=σ.arrs a) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  simpa only [reduceProgram_eq F] using
    reduce_run (fieldMacros F) q hq hS hN hn hc hnN hfit hz hcB

end
end Mathproof.Problem18IMPConcreteElimination20261001
end

-- Module 759/1686: Mathproof.Meta.Problem18IMPSpanMembership20261001
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Mathproof.Problem18IMPSpanMembership20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeFieldMacros20261001 Problem18ClaudeFieldMacrosInstancePow20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPAxpy20261001
open Problem18ClaudeIMPReduce20261001 Problem18ClaudeIMPPivot20261001
open Problem18ClaudeIMPZero20261001 Problem18IMPConcreteElimination20261001
open Problem18Elimination20260929 Problem18ArrayElimination20260929
noncomputable section
def basePresentation : FieldPresentation (ZMod 2) :=
  Classical.choice (Problem18FieldPresentation20260930.exists_fieldPresentation (ZMod 2))

def zeroProgram (q : RNames) (z k : String) : Com :=
  zeroTest (fieldMacros basePresentation) q z k

def program (q : RNames) (z k : String) : Com :=
  .seq (reduceProgram q) (zeroProgram q z k)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : FieldPresentation K)

theorem zeroProgram_eq (q : RNames) (z k : String) :
    zeroProgram q z k=zeroTest (fieldMacros F) q z k := rfl

theorem dimension_not_moving (q : RNames) (hq : q.Valid canonical) : q.N∉q.moving := by
  have h:=hq.nodup
  simp only [RNames.list,List.nodup_cons] at h
  intro hm
  apply h.2.1
  simp only [RNames.moving,List.mem_cons,List.not_mem_nil,or_false] at hm ⊢
  tauto

/-- Literal Gaussian membership test with flag zero for membership. It covers
dependent/zero rows and empty coordinate spaces and assumes no arithmetic code. -/
theorem program_run (q : RNames) (hq : q.Valid canonical) (z k : String)
    (hzS:z∉regNames canonical) (hkS:k∉regNames canonical) (hzk:z≠k)
    (hzW:z≠q.WS) (hkW:k≠q.WS) (hzN:z≠q.N) (hkN:k≠q.N)
    {B Sn N c : Nat} {σ : Env} (hS : Slots F canonical q.WS Sn B σ)
    (hN:σ.vars q.N=N) (hn:σ.vars q.n=N) (hc:σ.vars q.c=c)
    (hfit:rowStart N c≤Sn) (hz:val F canonical q.WS σ 0=0) (hcB:c<B) :
    ∃τ,Run B (program q z k) σ τ
        (reduceCost (fieldMacros F) q N N c+zeroCost (fieldMacros F) N) ∧
      Slots F canonical q.WS Sn B τ ∧ τ.vars z≤1 ∧
      (τ.vars z=0 ↔ rowVec (val F canonical q.WS σ) 5 N∈
        rowSpan (K:=K) (restRows (val F canonical q.WS σ) N c 0)) ∧
      (∀a,a≠canonical.mem→a≠canonical.scratch→τ.arrs a=σ.arrs a) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨ξ,hr,hξ,hvalue,hmem,hvars,harrays,hi,ho⟩:=
    reduce_run_concrete F q hq hS hN hn hc (le_refl N) hfit hz hcB
  have hNS:q.N∉regNames canonical:=hq.avoid _ (by simp [RNames.list])
  have hNξ:ξ.vars q.N=N := (hvars _ hNS (dimension_not_moving q hq)).trans hN
  have hf:5+N≤Sn:=by unfold rowStart at hfit; omega
  have hzξ:val F canonical q.WS ξ 0=0 := by
    rw [hmem 0 (by omega) (Or.inl rfl),hz]
  obtain ⟨τ,hr',hτ,hv',hvrs,hflag,hbound,harr',hi',ho'⟩:=
    zero_run (fieldMacros F) q hq z k hzS hkS hzk hzW hkW hzN hkN hξ hNξ hf hzξ
  have hzero:τ.vars z=0 ↔ rowVec (val F canonical q.WS ξ) 5 N=0 := by
    constructor
    · intro hh
      funext i
      by_contra hne
      have he:=hflag.mpr ⟨i.val,i.isLt,hne⟩
      omega
    · intro hh
      by_contra hnz
      have he:τ.vars z=1:=by omega
      obtain ⟨i,hi,hne⟩:=hflag.mp he
      apply hne
      exact congrFun hh ⟨i,hi⟩
  have hp : observe (Fin.castLE (le_refl N))=(LinearMap.id : (Fin N→K)→ₗ[K](Fin N→K)) := by
    ext x i
    rfl
  have hcriterion:=reduce_eq_zero_iff (List.finRange N) (by intro i; simp)
    (observe (Fin.castLE (le_refl N))) (restRows (val F canonical q.WS σ) N c 0)
    (rowVec (val F canonical q.WS σ) 5 N)
  have hcriterion' : rowVec (val F canonical q.WS ξ) 5 N=0 ↔
      rowVec (val F canonical q.WS σ) 5 N∈rowSpan (K:=K) (restRows (val F canonical q.WS σ) N c 0) := by
    rw [hvalue]
    simpa only [hp,LinearMap.id_apply,Submodule.map_id] using hcriterion
  refine ⟨τ,?_,hτ,hbound,hzero.trans hcriterion',?_,hi'.trans hi,ho'.trans ho⟩
  · simpa only [program,zeroProgram_eq F] using hr.seq hr'
  · intro a hm hs
    exact (harr' a hm hs).trans (harrays a hm hs)

/-- Exact functional spanCheck call-site refinement of the static native program.
The only representation premises identify the supplied input cells. -/
theorem spanCheck_run (q : RNames) (hq : q.Valid canonical) (z k : String)
    (hzS:z∉regNames canonical) (hkS:k∉regNames canonical) (hzk:z≠k)
    (hzW:z≠q.WS) (hkW:k≠q.WS) (hzN:z≠q.N) (hkN:k≠q.N)
    {B Sn N : Nat} {σ : Env} (hS : Slots F canonical q.WS Sn B σ)
    (rows : List (Vector K N)) (x : Vector K N)
    (hN:σ.vars q.N=N) (hn:σ.vars q.n=N) (hc:σ.vars q.c=rows.length)
    (hfit:rowStart N rows.length≤Sn) (hz:val F canonical q.WS σ 0=0)
    (hcB:rows.length<B)
    (hrows:restRows (val F canonical q.WS σ) N rows.length 0=rows.map read)
    (hx:rowVec (val F canonical q.WS σ) 5 N=read x) :
    ∃τ,Run B (program q z k) σ τ
        (reduceCost (fieldMacros F) q N N rows.length+zeroCost (fieldMacros F) N) ∧
      Slots F canonical q.WS Sn B τ ∧ τ.vars z≤1 ∧
      (τ.vars z=0 ↔ (spanCheck rows x).1=true) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨τ,hr,hs,hb,hf,_,hi,ho⟩:=program_run F q hq z k hzS hkS hzk
    hzW hkW hzN hkN hS hN hn hc hfit hz hcB
  refine ⟨τ,hr,hs,hb,?_,hi,ho⟩
  rw [hrows,hx] at hf
  exact hf.trans (spanCheck_iff rows x).symm

/-- The exact matrix-span Boolean called by the root algebra-closure search. -/
theorem matrixSpanCheck_run (q : RNames) (hq : q.Valid canonical) (z k : String)
    (hzS:z∉regNames canonical) (hkS:k∉regNames canonical) (hzk:z≠k)
    (hzW:z≠q.WS) (hkW:k≠q.WS) (hzN:z≠q.N) (hkN:k≠q.N)
    {B Sn n : Nat} {σ : Env} (hS : Slots F canonical q.WS Sn B σ)
    (ms : List (Matrix (Fin n) (Fin n) K)) (M : Matrix (Fin n) (Fin n) K)
    (hN:σ.vars q.N=n*n) (hn:σ.vars q.n=n*n) (hc:σ.vars q.c=ms.length)
    (hfit:rowStart (n*n) ms.length≤Sn) (hz:val F canonical q.WS σ 0=0)
    (hcB:ms.length<B)
    (hrows:restRows (val F canonical q.WS σ) (n*n) ms.length 0=
      ms.map Problem18MatrixSpanCheck20261001.flattenLinear)
    (hx:rowVec (val F canonical q.WS σ) 5 (n*n)=
      Problem18MatrixSpanCheck20261001.flattenLinear M) :
    ∃τ,Run B (program q z k) σ τ
        (reduceCost (fieldMacros F) q (n*n) (n*n) ms.length+zeroCost (fieldMacros F) (n*n)) ∧
      Slots F canonical q.WS Sn B τ ∧ τ.vars z≤1 ∧
      (τ.vars z=0 ↔ (Problem18MatrixSpanCheck20261001.matrixSpanCheck ms M).1=true) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hh:=spanCheck_run F q hq z k hzS hkS hzk hzW hkW hzN hkN hS
    (ms.map Problem18MatrixSpanCheck20261001.flatten)
    (Problem18MatrixSpanCheck20261001.flatten M) hN hn
    (by simpa using hc) (by simpa using hfit) hz (by simpa using hcB)
    (by simpa only [List.length_map,List.map_map,Function.comp_def,
      Problem18MatrixSpanCheck20261001.read_flatten] using hrows)
    (by simpa only [Problem18MatrixSpanCheck20261001.read_flatten] using hx)
  simpa only [List.length_map,Problem18MatrixSpanCheck20261001.matrixSpanCheck] using hh

end
end Mathproof.Problem18IMPSpanMembership20261001
end

-- Module 760/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeIMPCostBounds20261001
section
/-!
# Polynomial bounds on the routine costs

`CostBound M W`: every macro cost of `M` used by the routines is at most `W`, and `1 ≤ W`.
Under it each routine cost is at most a constant times `W` times a polynomial in the sizes; for
compression, `compressCost M q cn N R ≤ 2100 * W * (N + 1) ^ 3 * (R + 1)`.
-/

set_option autoImplicit false

namespace Mathproof.Problem18ClaudeIMPCostBounds20261001

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18IMPFieldPresentation20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeFieldMacros20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ClaudeIMPAxpy20261001
open Mathproof.Problem18ClaudeIMPCopy20261001
open Mathproof.Problem18ClaudeIMPPivot20261001
open Mathproof.Problem18ClaudeIMPZero20261001
open Mathproof.Problem18ClaudeIMPElim20261001
open Mathproof.Problem18ClaudeIMPReduce20261001
open Mathproof.Problem18ClaudeIMPLoad20261001
open Mathproof.Problem18ClaudeIMPCompress20261001

variable {K : Type} [Field K] [Fintype K] {F : FieldPresentation K} {r : FieldNames}

/-- A uniform bound on the macro costs. -/
structure CostBound (M : FieldMacros F r) (W : ℕ) : Prop where
  one : 1 ≤ W
  point : M.costPoint ≤ W
  mul : M.costMul ≤ W
  inv : M.costInv ≤ W
  eq : M.costEq ≤ W

variable {M : FieldMacros F r} {W : ℕ}

theorem copyCost_le (hW : CostBound M W) (D S : Expr) (hD : D.size ≤ 40) (hS : S.size ≤ 40)
    (N : ℕ) : copyCost M D S N ≤ 200 * W * (N + 1) := by
  have h1 := hW.one; have h2 := hW.point
  have hs : 4 + copyStep M D S ≤ 155 * W := by unfold copyStep; omega
  have := Nat.mul_le_mul_right N hs
  unfold copyCost
  nlinarith

theorem axpyCost_le (hW : CostBound M W) (D S : Expr) (hD : D.size ≤ 40) (hS : S.size ≤ 40)
    (N : ℕ) : axpyCost M D S N ≤ 300 * W * (N + 1) := by
  have h1 := hW.one; have h2 := hW.point; have h3 := hW.mul
  have hs : 4 + axpyStep M D S ≤ 237 * W := by unfold axpyStep; omega
  have := Nat.mul_le_mul_right N hs
  unfold axpyCost
  nlinarith

theorem pivotCost_le (hW : CostBound M W) (n : ℕ) : pivotCost M n ≤ 60 * W * (n + 1) := by
  have h1 := hW.one; have h2 := hW.eq
  have hs : 44 + M.costEq ≤ 45 * W := by omega
  have := Nat.mul_le_mul_right n hs
  unfold pivotCost
  nlinarith

theorem zeroCost_le (hW : CostBound M W) (n : ℕ) : zeroCost M n ≤ 50 * W * (n + 1) := by
  have h1 := hW.one; have h2 := hW.eq
  have hs : 40 + M.costEq ≤ 41 * W := by omega
  have := Nat.mul_le_mul_right n hs
  unfold zeroCost
  nlinarith

theorem elimCost_le (hW : CostBound M W) (q : RNames) (N c : ℕ) :
    elimCost M q N c ≤ 1000 * W * (N + 1) * (c + 1) := by
  have h1 := hW.one; have h2 := hW.mul; have h3 := hW.inv
  have a1 := axpyCost_le hW (rowBase q (.var q.w)) (rowBase q (.var q.u)) (by
    simp [rowBase, plus, Expr.size]) (by simp [rowBase, plus, Expr.size]) N
  have a2 := axpyCost_le hW (.lit 5) (rowBase q (.var q.u)) (by simp [Expr.size])
    (by simp [rowBase, plus, Expr.size]) N
  have hs : 60 + M.costMul + axpyCost M (rowBase q (.var q.w)) (rowBase q (.var q.u)) N ≤
      361 * W * (N + 1) := by nlinarith
  have := Nat.mul_le_mul_right c hs
  unfold elimCost
  nlinarith

theorem stepCost_le (hW : CostBound M W) (q : RNames) (N n c : ℕ) (hn : n ≤ N) :
    stepCost M q N n c ≤ 1100 * W * (N + 1) * (c + 1) := by
  have h1 := hW.one
  have p := pivotCost_le hW n
  have e := elimCost_le hW q N c
  have : W * (n + 1) ≤ W * (N + 1) * (c + 1) := by
    calc W * (n + 1) ≤ W * (N + 1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ W * (N + 1) * (c + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have : 1 ≤ W * (N + 1) * (c + 1) := by
    have := Nat.mul_le_mul (Nat.mul_le_mul h1 (Nat.le_add_left 1 N)) (Nat.le_add_left 1 c)
    simpa using this
  unfold stepCost
  nlinarith

theorem reduceCost_le (hW : CostBound M W) (q : RNames) (N n c : ℕ) (hn : n ≤ N) :
    reduceCost M q N n c ≤ 1200 * W * (N + 1) * (c + 1) ^ 2 := by
  have h1 := hW.one
  have s := stepCost_le hW q N n c hn
  have hs : 4 + stepCost M q N n c ≤ 1104 * W * (N + 1) * (c + 1) := by
    have : 1 ≤ W * (N + 1) * (c + 1) := by
      have := Nat.mul_le_mul (Nat.mul_le_mul h1 (Nat.le_add_left 1 N)) (Nat.le_add_left 1 c)
      simpa using this
    nlinarith
  have := Nat.mul_le_mul_right c hs
  have : 1 ≤ W * (N + 1) * (c + 1) ^ 2 := by
    have := Nat.mul_le_mul (Nat.mul_le_mul h1 (Nat.le_add_left 1 N))
      (Nat.one_le_pow 2 (c + 1) (by omega))
    simpa using this
  unfold reduceCost
  nlinarith

theorem loadCost_le (hW : CostBound M W) (q : RNames) (cc : String) (N : ℕ) :
    loadCost M q cc N N ≤ 220 * W * (N + 1) ^ 2 := by
  have h1 := hW.one
  have c1 := copyCost_le hW (rowBase q (.var q.u)) (stBase q (revIdx q cc))
    (by simp [rowBase, plus, Expr.size]) (by simp [stBase, revIdx, nn, plus, Expr.size]) N
  have hs : 4 + loadStep M q cc N ≤ 208 * W * (N + 1) := by
    unfold loadStep; nlinarith
  have := Nat.mul_le_mul_right N hs
  unfold loadCost
  nlinarith

theorem candCost_le (hW : CostBound M W) (q : RNames) (cn : CNames) (N : ℕ) :
    candCost M q cn N ≤ 2000 * (W * (N + 1) ^ 3) := by
  have h1 := hW.one
  have l := loadCost_le hW q cn.cc N
  have c1 := copyCost_le hW (.lit 5) (inBase q (.var cn.t)) (by simp [Expr.size])
    (by simp [inBase, nn, plus, Expr.size]) N
  have c2 := copyCost_le hW (stBase q (.var cn.cc)) (inBase q (.var cn.t))
    (by simp [stBase, nn, plus, Expr.size]) (by simp [inBase, nn, plus, Expr.size]) N
  have rd := reduceCost_le hW q N N N le_rfl
  have z := zeroCost_le hW N
  have hN : 1 ≤ N + 1 := by omega
  have p2 : (N + 1) ^ 2 ≤ (N + 1) ^ 3 := Nat.pow_le_pow_right hN (by omega)
  have p1 : (N + 1) ≤ (N + 1) ^ 3 := by
    calc N + 1 = (N + 1) ^ 1 := (pow_one _).symm
      _ ≤ (N + 1) ^ 3 := Nat.pow_le_pow_right hN (by omega)
  have p0 : 1 ≤ (N + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have e1 : W * (N + 1) ≤ W * (N + 1) ^ 3 := Nat.mul_le_mul_left _ p1
  have e2 : W * (N + 1) ^ 2 ≤ W * (N + 1) ^ 3 := Nat.mul_le_mul_left _ p2
  have e0 : 1 ≤ W * (N + 1) ^ 3 := Nat.mul_le_mul h1 p0
  have l' : loadCost M q cn.cc N N ≤ 220 * (W * (N + 1) ^ 3) := by
    have : 220 * W * (N + 1) ^ 2 = 220 * (W * (N + 1) ^ 2) := by ring
    omega
  have c1' : copyCost M (.lit 5) (inBase q (.var cn.t)) N ≤ 200 * (W * (N + 1) ^ 3) := by
    have : 200 * W * (N + 1) = 200 * (W * (N + 1)) := by ring
    omega
  have c2' : copyCost M (stBase q (.var cn.cc)) (inBase q (.var cn.t)) N ≤
      200 * (W * (N + 1) ^ 3) := by
    have : 200 * W * (N + 1) = 200 * (W * (N + 1)) := by ring
    omega
  have rd' : reduceCost M q N N N ≤ 1200 * (W * (N + 1) ^ 3) := by
    have : 1200 * W * (N + 1) * (N + 1) ^ 2 = 1200 * (W * (N + 1) ^ 3) := by ring
    omega
  have z' : zeroCost M N ≤ 50 * (W * (N + 1) ^ 3) := by
    have : 50 * W * (N + 1) = 50 * (W * (N + 1)) := by ring
    omega
  unfold candCost
  omega

/-- **Compression is polynomial.** -/
theorem compressCost_le (hW : CostBound M W) (q : RNames) (cn : CNames) (N R : ℕ) :
    compressCost M q cn N R ≤ 2100 * W * (N + 1) ^ 3 * (R + 1) := by
  have h1 := hW.one
  have c := candCost_le hW q cn N
  have e0 : 1 ≤ W * (N + 1) ^ 3 := by
    have := Nat.mul_le_mul h1 (Nat.one_le_pow 3 (N + 1) (by omega)); simpa using this
  obtain ⟨A, hA⟩ : ∃ A, W * (N + 1) ^ 3 = A := ⟨_, rfl⟩
  rw [hA] at c e0
  have hs : 4 + candCost M q cn N ≤ 2004 * A := by omega
  have h2 := Nat.mul_le_mul_right R hs
  have h3 : 2100 * W * (N + 1) ^ 3 * (R + 1) = 2100 * (A * R) + 2100 * A := by
    rw [← hA]; ring
  have h4 : 2004 * A * R = 2004 * (A * R) := by ring
  unfold compressCost
  rw [h3]
  omega

end Mathproof.Problem18ClaudeIMPCostBounds20261001
end

-- Module 761/1686: Mathproof.Meta.Problem18IMPConcreteEliminationBounds20261001
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18IMPConcreteEliminationBounds20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18ClaudeFieldMacrosInstancePow20261001 Problem18ClaudeIMPCostBounds20261001
open Problem18ClaudeIMPSlots20261001 Problem18ClaudeIMPReduce20261001
open Problem18ClaudeIMPCompress20261001 Problem18ClaudeIMPZero20261001
open Problem18ClaudeIMPLoad20261001 Problem18ClaudeIMPAxpy20261001 Problem18ClaudeIMPPivot20261001
open Problem18IMPConcreteElimination20261001
variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

/-- A literal polynomial in the presentation parameters bounds all used
macros; it is derived from the concrete implementation, not supplied. -/
def macroBudget : Nat := 1+2000*(F.e+1)+10000*(F.e+1)^2+
  1000000*(F.e+1)^2*(F.e*(F.p.size+1)+1)

theorem concrete_costBound : CostBound (fieldMacros F) (macroBudget F) := by
  constructor
  · unfold macroBudget; omega
  · change 1000*(F.e+1)≤ macroBudget F
    unfold macroBudget; omega
  · change 10000*(F.e+1)^2≤ macroBudget F
    unfold macroBudget; omega
  · change 1000000*(F.e+1)^2*(F.e*(F.p.size+1)+1)≤ macroBudget F
    unfold macroBudget; omega
  · change 1000*(F.e+1)≤ macroBudget F
    unfold macroBudget; omega

theorem compress_cost (q : RNames) (cn : CNames) (N R : Nat) :
    compressCost (fieldMacros F) q cn N R ≤
      2100*macroBudget F*(N+1)^3*(R+1) :=
  compressCost_le (concrete_costBound F) q cn N R

theorem reduce_cost (q : RNames) (N n c : Nat) (hn : n≤N) :
    reduceCost (fieldMacros F) q N n c ≤
      1200*macroBudget F*(N+1)*(c+1)^2 :=
  reduceCost_le (concrete_costBound F) q N n c hn

theorem membership_cost (q : RNames) (N c : Nat) :
    reduceCost (fieldMacros F) q N N c+zeroCost (fieldMacros F) N ≤
      1250*macroBudget F*(N+1)*(c+1)^2 := by
  have hr:=reduce_cost F q N N c (le_refl N)
  have hz:=zeroCost_le (concrete_costBound F) N
  have hc:1≤(c+1)^2:=Nat.one_le_pow _ _ (by omega)
  have hh:=Nat.mul_le_mul_left (50*macroBudget F*(N+1)) hc
  nlinarith

/-- All-rank matrix elimination with an implementation-derived polynomial
operation bound, including empty matrices. -/
theorem matrix_rank_run_polynomial [DecidableEq K] (q : RNames)
    (hq : q.Valid canonical) (cn : CNames) (hc : cn.Valid canonical q)
    {B Sn m n : Nat} {σ : Env} (hS : Slots F canonical q.WS Sn B σ)
    (A : Matrix (Fin m) (Fin n) K) (hN : σ.vars q.N=m) (hR : σ.vars cn.R=n)
    (hfit : inStart m n≤Sn) (hz : val F canonical q.WS σ 0=0) (hnB:n<B)
    (hin : ∀j:Fin n,∀i:Fin m,
      val F canonical q.WS σ (inStart m j.val+i.val)=A i j) :
    ∃τ,Run B (compressProgram q cn) σ τ (2100*macroBudget F*(m+1)^3*(n+1)) ∧
      Slots F canonical q.WS Sn B τ ∧ τ.vars cn.cc=A.rank ∧
      (∀x,x∉Problem18ClaudeIMPSlots20261001.regNames canonical→
        x∉movingC q cn→τ.vars x=σ.vars x) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨τ,hr,hs,hv,hfr,hi,ho⟩:=matrix_rank_run F q hq cn hc hS A hN hR hfit hz hnB hin
  exact ⟨τ,hr.mono (compress_cost F q cn m n),hs,hv,hfr,hi,ho⟩

/-- Exact root span test with concrete polynomial Run bound, rather than an
abstract count attached to an uncompiled Gaussian function. -/
theorem matrix_span_run_polynomial [DecidableEq K] (q : RNames)
    (hq : q.Valid canonical) (z k : String)
    (hzS:z∉Problem18ClaudeIMPSlots20261001.regNames canonical)
    (hkS:k∉Problem18ClaudeIMPSlots20261001.regNames canonical) (hzk:z≠k)
    (hzW:z≠q.WS) (hkW:k≠q.WS) (hzN:z≠q.N) (hkN:k≠q.N)
    {B Sn n : Nat} {σ : Env} (hS : Slots F canonical q.WS Sn B σ)
    (ms : List (Matrix (Fin n) (Fin n) K)) (A : Matrix (Fin n) (Fin n) K)
    (hN:σ.vars q.N=n*n) (hn:σ.vars q.n=n*n) (hc:σ.vars q.c=ms.length)
    (hfit:rowStart (n*n) ms.length≤Sn) (hz:val F canonical q.WS σ 0=0)
    (hcB:ms.length<B)
    (hrows:restRows (val F canonical q.WS σ) (n*n) ms.length 0=
      ms.map Problem18MatrixSpanCheck20261001.flattenLinear)
    (hx:rowVec (val F canonical q.WS σ) 5 (n*n)=
      Problem18MatrixSpanCheck20261001.flattenLinear A) :
    ∃τ,Run B (Problem18IMPSpanMembership20261001.program q z k) σ τ
        (1250*macroBudget F*(n*n+1)*(ms.length+1)^2) ∧
      Slots F canonical q.WS Sn B τ ∧ τ.vars z≤1 ∧
      (τ.vars z=0 ↔ (Problem18MatrixSpanCheck20261001.matrixSpanCheck ms A).1=true) ∧
      τ.inp=σ.inp ∧ τ.out=σ.out := by
  obtain ⟨τ,hr,hs,hb,hf,hi,ho⟩:=Problem18IMPSpanMembership20261001.matrixSpanCheck_run
    F q hq z k hzS hkS hzk hzW hkW hzN hkN hS ms A hN hn hc hfit hz hcB hrows hx
  exact ⟨τ,hr.mono (membership_cost F q (n*n) ms.length),hs,hb,hf,hi,ho⟩
end Mathproof.Problem18IMPConcreteEliminationBounds20261001
end

-- Module 769/1686: Mathproof.Meta.Problem18IMPMatrixProductIteration20261001
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
namespace Mathproof.Problem18IMPMatrixProductIteration20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldCalls20261001
open Problem18IMPFieldCircuit20261001 Problem18IMPFieldPresentation20261001
open Problem18IMPMatrixFieldCall20261001 Problem18IMPMatrixDot20261001
open Problem18IMPMatrixProductLoop20261001 Problem18IMPMatrixProductStep20261001
open Problem18IMPMatrixProductExecution20261001
variable {K : Type} [Field K] (F : FieldPresentation K)

def stepCost (e n : Nat) : Nat := (38+10000*(e+1)^2+2000*(e+1))*n+2000*(e+1)+100

theorem output_fit_at {B : Nat} {σ : Env} (h : LoopInput F B σ)
    (u : Nat) (hu:u<σ.vars total) : Fits F σ (σ.vars savedOut+F.e*u) := by
  have hh:=(h.layout u hu).output_fit
  simpa [outputAddress,Env.setVar,outputIndex,savedOut] using hh

theorem output_work_at {B : Nat} {σ : Env} (h : LoopInput F B σ)
    (u : Nat) (hu:u<σ.vars total) (x : String) (hx:x∈[acc,prod,next]) :
    Disjoint F (σ.vars savedOut+F.e*u) (σ.vars x) := by
  have hh:=(h.layout u hu).output_work x hx
  have ex: (σ.setVar outputIndex u).vars x=σ.vars x:=
    Problem18IMPMatrixProductExecution20261001.frame_register
      (frame_setCounter σ u) x (by simp only [protectedRegisters,List.mem_cons,List.not_mem_nil,or_false] at hx ⊢; tauto)
  rw [ex] at hh
  simpa [outputAddress,Env.setVar,outputIndex,savedOut] using hh

/-- One actual outer iteration preserves all previous entries and all original
input coefficients. The program and field arithmetic are concrete suppliers. -/
theorem iteration_run {B : Nat} {σ ρ : Env} (h : LoopInput F B σ)
    (hρ : Problem18IMPMatrixProductExecution20261001.Invariant F B σ ρ)
    (hi : ρ.vars outputIndex<σ.vars total) :
    ∃τ,Run B Problem18IMPMatrixProductLoop20261001.body ρ τ (stepCost F.e (σ.vars count)) ∧
      Problem18IMPMatrixProductExecution20261001.Invariant F B σ τ ∧
      τ.vars outputIndex=ρ.vars outputIndex+1 := by
  let t:=ρ.vars outputIndex
  have regs:=Problem18IMPMatrixProductExecution20261001.frame_register hρ.frame
  have hinput:=input_transport F (h.layout t hi) hρ.valid
    (frame_leftCounter hρ.frame t) (by simp [t])
  obtain ⟨τ,hr,hτ,he,hvalue,hcells⟩:=Problem18IMPMatrixProductStep20261001.body_run F hinput
  have hf:=body_frame hr
  have hft:=Problem18IMPMatrixProductExecution20261001.frame_trans hρ.frame hf
  have eo:outputAddress F ρ (ρ.vars outputIndex)=σ.vars savedOut+F.e*t := by
    simp only [outputAddress,regs savedOut (by simp [protectedRegisters]),t]
  have ew (x:String) (hx:x∈[acc,prod,next]) : ρ.vars x=σ.vars x:=
    regs x (by simp only [protectedRegisters,List.mem_cons,List.not_mem_nil,or_false] at hx ⊢; tauto)
  have hentry : productEntry F ρ (ρ.vars savedA) (ρ.vars savedB) (ρ.vars columns) (ρ.vars count) t=
      productEntry F σ (σ.vars savedA) (σ.vars savedB) (σ.vars columns) (σ.vars count) t := by
    rw [regs savedA (by simp [protectedRegisters]),regs savedB (by simp [protectedRegisters]),
      regs columns (by simp [protectedRegisters]),regs count (by simp [protectedRegisters])]
    exact productEntry_preserved F h hρ.memory t hi
  have hout : decode F (slice F τ canonical (σ.vars savedOut+F.e*t))=
      productEntry F σ (σ.vars savedA) (σ.vars savedB) (σ.vars columns) (σ.vars count) t := by
    rw [eo] at hvalue
    exact hvalue.trans hentry
  refine ⟨τ,?_,⟨hτ,hft,?_,?_,?_⟩,he⟩
  · simpa only [stepCost,regs count (by simp [protectedRegisters])] using hr
  · intro j hj ho
    apply (hcells j (by rw [hρ.frame.2.2.1];exact hj) ?_ ?_).trans (hρ.memory j hj ho)
    · rw [eo]
      have ht:=Nat.mul_le_mul_left F.e (Nat.succ_le_of_lt hi)
      simp only [Nat.mul_succ] at ht
      change F.e*t+F.e≤F.e*σ.vars total at ht
      rcases ho.1 with hh|hh <;> omega
    · intro x hx
      rw [ew x hx]
      exact ho.2 x hx
  · rw [he]
    omega
  · intro u hu
    rw [he] at hu
    by_cases hut:u=t
    · subst u; exact hout
    have hut':u<t:=by dsimp [t] at *;omega
    have huN:u<σ.vars total:=hut'.trans hi
    have heq:slice F τ canonical (σ.vars savedOut+F.e*u)=
        slice F ρ canonical (σ.vars savedOut+F.e*u) := by
      funext i
      have hfit:=output_fit_at F h u huN
      have hii:=i.isLt
      apply hcells
      · rw [hρ.frame.2.2.1]
        unfold Fits at hfit
        omega
      · rw [eo]
        have hmul:=Nat.mul_le_mul_left F.e (Nat.succ_le_of_lt hut')
        simp only [Nat.mul_succ] at hmul
        exact Or.inl (by omega)
      · intro x hx
        rw [ew x hx]
        have hh:=output_work_at F h u huN x hx
        rcases hh with hh|hh <;> omega
    rw [heq]
    exact hρ.values u hut'

/-- The complete literal output loop; the zero-entry case is covered by the
same code and proof. Initialization/restoration is a separate fixed prefix. -/
theorem loop_run {B : Nat} {σ : Env} (h : LoopInput F B σ) :
    ∃τ,Run B (.while (.lt (.var outputIndex) (.var total))
      Problem18IMPMatrixProductLoop20261001.body) σ τ
      ((stepCost F.e (σ.vars count)+4)*σ.vars total+4) ∧
      Problem18IMPMatrixProductExecution20261001.Invariant F B σ τ ∧
      τ.vars outputIndex=σ.vars total := by
  let I:=Problem18IMPMatrixProductExecution20261001.Invariant F B σ
  let V:=fun τ:Env=>σ.vars total-τ.vars outputIndex
  have hdef : ∀τ,I τ→∃v,(Cond.lt (.var outputIndex) (.var total)).evalB B τ=some v := by
    intro τ ht
    have he:=Problem18IMPMatrixProductExecution20261001.frame_register ht.frame total (by simp [protectedRegisters])
    exact evalB_condLt_vars (ht.progress.trans_lt h.bound) (by rw [he];exact h.bound)
  have hstep : ∀ρ,I ρ→(Cond.lt (.var outputIndex) (.var total)).evalB B ρ=some true→
      ∃τ,Run B Problem18IMPMatrixProductLoop20261001.body ρ τ (stepCost F.e (σ.vars count)) ∧ I τ ∧ V τ<V ρ := by
    intro ρ ht hh
    have he:=Problem18IMPMatrixProductExecution20261001.frame_register ht.frame total (by simp [protectedRegisters])
    have hb:=evalB_condLt
      (evalB_var (ht.progress.trans_lt h.bound) : (Expr.var outputIndex).evalB B ρ=some (ρ.vars outputIndex))
      (evalB_var (by rw [he];exact h.bound) : (Expr.var total).evalB B ρ=some (ρ.vars total))
    rw [hh,he] at hb
    have hi:ρ.vars outputIndex<σ.vars total:=by simpa using hb.symm
    obtain ⟨τ,hr,hτ,hinc⟩:=iteration_run F h ht hi
    refine ⟨τ,hr,hτ,?_⟩
    dsimp [V]
    rw [hinc]
    omega
  have hstart:I σ:=⟨h.valid,Problem18IMPMatrixProductExecution20261001.frame_refl σ,
    fun _ _ _=>rfl,by rw [h.start];omega,by intro t ht;rw [h.start] at ht;omega⟩
  obtain ⟨τ,hr,hτ,hfalse⟩:=Run.while_count I V _ hdef hstep hstart
  have he:=Problem18IMPMatrixProductExecution20261001.frame_register hτ.frame total (by simp [protectedRegisters])
  have hb:=evalB_condLt
    (evalB_var (hτ.progress.trans_lt h.bound) : (Expr.var outputIndex).evalB B τ=some (τ.vars outputIndex))
    (evalB_var (by rw [he];exact h.bound) : (Expr.var total).evalB B τ=some (τ.vars total))
  rw [hfalse,he] at hb
  have hn:¬τ.vars outputIndex<σ.vars total:=by simpa using hb.symm
  refine ⟨τ,?_,hτ,by have hp:=hτ.progress;omega⟩
  convert hr using 1 <;> simp only [V,h.start,Nat.sub_zero,Cond.size,Expr.size] <;> ring

end Mathproof.Problem18IMPMatrixProductIteration20261001
end

-- Module 770/1686: Mathproof.Meta.Problem18IMPMatrixProductInitialization20261001
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
namespace Mathproof.Problem18IMPMatrixProductInitialization20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldCalls20261001
open Problem18IMPFieldCircuit20261001 Problem18IMPFieldPresentation20261001
open Problem18IMPMatrixDot20261001 Problem18IMPMatrixProductLoop20261001
open Problem18IMPMatrixProductExecution20261001
variable {K : Type} [Field K] (F : FieldPresentation K)

def prefixCommands : List Com := [
  .assign savedA (.var canonical.aBase),
  .assign savedB (.var canonical.bBase),
  .assign savedOut (.var canonical.outBase),
  .assign acc (.var workBase),
  .assign prod (offset workBase (.lit 1)),
  .assign next (offset workBase (.lit 2)),
  .assign strideA (.lit 1),
  .assign strideB (.var columns),
  .assign total (.mul (.var rows) (.var columns)),
  .assign outputIndex (.lit 0)]

def initialized (σ : Env) : Env :=
  ((((((((((σ.setVar savedA (σ.vars canonical.aBase)).setVar savedB (σ.vars canonical.bBase)).setVar
    savedOut (σ.vars canonical.outBase)).setVar acc (σ.vars workBase)).setVar
    prod (σ.vars workBase+F.e)).setVar next (σ.vars workBase+2*F.e)).setVar strideA 1).setVar
    strideB (σ.vars columns)).setVar total (σ.vars rows*σ.vars columns)).setVar outputIndex 0)

/-- The prefix is executed, not postulated; only literal word-range checks
are premises. A supplied tail Run is ordinary sequential composition. -/
theorem prefix_run {B c : Nat} {σ τ : Env} (tail : Com)
    (he : σ.vars canonical.e=F.e)
    (ha : σ.vars canonical.aBase<B) (hb : σ.vars canonical.bBase<B)
    (ho : σ.vars canonical.outBase<B) (hw : σ.vars workBase+2*F.e<B)
    (hm : σ.vars rows<B) (hn : σ.vars columns<B)
    (hmn : σ.vars rows*σ.vars columns<B)
    (ht : Run B tail (initialized F σ) τ c) :
    Run B (prefixCommands.foldr Com.seq tail) σ τ (70+c) := by
  change σ.vars "P18.e"=F.e at he
  change σ.vars "P18.aBase"<B at ha
  change σ.vars "P18.bBase"<B at hb
  change σ.vars "P18.outBase"<B at ho
  change σ.vars "P18.workBase"+2*F.e<B at hw
  change σ.vars "P18.rows"<B at hm
  change σ.vars "P18.cols"<B at hn
  change σ.vars "P18.rows"*σ.vars "P18.cols"<B at hmn
  have hepos:=F.degree_pos
  have h0:0<B:=by omega
  have h1:1<B:=by omega
  have h2:2<B:=by omega
  have hed:F.e<B:=by omega
  have he2:F.e*2<B:=by omega
  have hw0:σ.vars "P18.workBase"<B:=by omega
  have hw1:σ.vars "P18.workBase"+F.e<B:=by omega
  have hw2:σ.vars "P18.workBase"+F.e*2<B:=by omega
  let s1:=(σ).setVar savedA (σ.vars canonical.aBase)
  have h1e : ((.var canonical.aBase) : Expr).evalB B σ=some (σ.vars canonical.aBase) := by
    simp [Expr.evalB,Expr.add,Expr.mul,fit,Bop.apply,Env.setVar,canonical,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,workBase,rows,columns,offset,he,ha,hb,ho,hm,hn,hmn,h0,h1,h2,hed,he2,hw0,hw1,hw2,Nat.mul_comm]
  let s2:=(s1).setVar savedB (σ.vars canonical.bBase)
  have h2e : ((.var canonical.bBase) : Expr).evalB B s1=some (σ.vars canonical.bBase) := by
    simp [s1,Expr.evalB,Expr.add,Expr.mul,fit,Bop.apply,Env.setVar,canonical,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,workBase,rows,columns,offset,he,ha,hb,ho,hm,hn,hmn,h0,h1,h2,hed,he2,hw0,hw1,hw2,Nat.mul_comm]
  let s3:=(s2).setVar savedOut (σ.vars canonical.outBase)
  have h3e : ((.var canonical.outBase) : Expr).evalB B s2=some (σ.vars canonical.outBase) := by
    simp [s1,s2,Expr.evalB,Expr.add,Expr.mul,fit,Bop.apply,Env.setVar,canonical,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,workBase,rows,columns,offset,he,ha,hb,ho,hm,hn,hmn,h0,h1,h2,hed,he2,hw0,hw1,hw2,Nat.mul_comm]
  let s4:=(s3).setVar acc (σ.vars workBase)
  have h4e : ((.var workBase) : Expr).evalB B s3=some (σ.vars workBase) := by
    simp [s1,s2,s3,Expr.evalB,Expr.add,Expr.mul,fit,Bop.apply,Env.setVar,canonical,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,workBase,rows,columns,offset,he,ha,hb,ho,hm,hn,hmn,h0,h1,h2,hed,he2,hw0,hw1,hw2,Nat.mul_comm]
  let s5:=(s4).setVar prod (σ.vars workBase+F.e)
  have h5e : ((offset workBase (.lit 1)) : Expr).evalB B s4=some (σ.vars workBase+F.e) := by
    simp [s1,s2,s3,s4,Expr.evalB,Expr.add,Expr.mul,fit,Bop.apply,Env.setVar,canonical,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,workBase,rows,columns,offset,he,ha,hb,ho,hm,hn,hmn,h0,h1,h2,hed,he2,hw0,hw1,hw2,Nat.mul_comm]
  let s6:=(s5).setVar next (σ.vars workBase+2*F.e)
  have h6e : ((offset workBase (.lit 2)) : Expr).evalB B s5=some (σ.vars workBase+2*F.e) := by
    simp [s1,s2,s3,s4,s5,Expr.evalB,Expr.add,Expr.mul,fit,Bop.apply,Env.setVar,canonical,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,workBase,rows,columns,offset,he,ha,hb,ho,hm,hn,hmn,h0,h1,h2,hed,he2,hw0,hw1,hw2,Nat.mul_comm]
  let s7:=(s6).setVar strideA (1)
  have h7e : ((.lit 1) : Expr).evalB B s6=some (1) := by
    simp [s1,s2,s3,s4,s5,s6,Expr.evalB,Expr.add,Expr.mul,fit,Bop.apply,Env.setVar,canonical,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,workBase,rows,columns,offset,he,ha,hb,ho,hm,hn,hmn,h0,h1,h2,hed,he2,hw0,hw1,hw2,Nat.mul_comm]
  let s8:=(s7).setVar strideB (σ.vars columns)
  have h8e : ((.var columns) : Expr).evalB B s7=some (σ.vars columns) := by
    simp [s1,s2,s3,s4,s5,s6,s7,Expr.evalB,Expr.add,Expr.mul,fit,Bop.apply,Env.setVar,canonical,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,workBase,rows,columns,offset,he,ha,hb,ho,hm,hn,hmn,h0,h1,h2,hed,he2,hw0,hw1,hw2,Nat.mul_comm]
  let s9:=(s8).setVar total (σ.vars rows*σ.vars columns)
  have h9e : ((.mul (.var rows) (.var columns)) : Expr).evalB B s8=some (σ.vars rows*σ.vars columns) := by
    simp [s1,s2,s3,s4,s5,s6,s7,s8,Expr.evalB,Expr.add,Expr.mul,fit,Bop.apply,Env.setVar,canonical,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,workBase,rows,columns,offset,he,ha,hb,ho,hm,hn,hmn,h0,h1,h2,hed,he2,hw0,hw1,hw2,Nat.mul_comm]
    simpa only [Nat.mul_comm] using hmn
  let s10:=(s9).setVar outputIndex (0)
  have h10e : ((.lit 0) : Expr).evalB B s9=some (0) := by
    simp [s1,s2,s3,s4,s5,s6,s7,s8,s9,Expr.evalB,Expr.add,Expr.mul,fit,Bop.apply,Env.setVar,canonical,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,workBase,rows,columns,offset,he,ha,hb,ho,hm,hn,hmn,h0,h1,h2,hed,he2,hw0,hw1,hw2,Nat.mul_comm]
  have htail : Run B tail s10 τ c := ht
  exact (((Run.assign (x:=savedA) h1e).seq ((Run.assign (x:=savedB) h2e).seq ((Run.assign (x:=savedOut) h3e).seq ((Run.assign (x:=acc) h4e).seq ((Run.assign (x:=prod) h5e).seq ((Run.assign (x:=next) h6e).seq ((Run.assign (x:=strideA) h7e).seq ((Run.assign (x:=strideB) h8e).seq ((Run.assign (x:=total) h9e).seq ((Run.assign (x:=outputIndex) h10e).seq htail))))))))))).mono (by simp only [Expr.size,offset]; omega)

def restore : Com := chain [
  .assign canonical.aBase (.var savedA),
  .assign canonical.bBase (.var savedB),
  .assign canonical.outBase (.var savedOut)]

def restored (σ : Env) : Env :=
  ((σ.setVar canonical.aBase (σ.vars savedA)).setVar canonical.bBase (σ.vars savedB)).setVar
    canonical.outBase (σ.vars savedOut)

theorem restore_run {B : Nat} (σ : Env)
    (ha:σ.vars savedA<B) (hb:σ.vars savedB<B) (ho:σ.vars savedOut<B) :
    Run B restore σ (restored σ) 7 := by
  have ea: (Expr.var savedA).evalB B σ=some (σ.vars savedA):=evalB_var ha
  have eb: (Expr.var savedB).evalB B (σ.setVar canonical.aBase (σ.vars savedA))=some (σ.vars savedB) := by
    simpa [Expr.evalB,Env.setVar,savedA,savedB,canonical] using (evalB_var hb : (Expr.var savedB).evalB B σ=some (σ.vars savedB))
  have eo: (Expr.var savedOut).evalB B
      ((σ.setVar canonical.aBase (σ.vars savedA)).setVar canonical.bBase (σ.vars savedB))=some (σ.vars savedOut) := by
    simpa [Expr.evalB,Env.setVar,savedA,savedB,savedOut,canonical] using (evalB_var ho : (Expr.var savedOut).evalB B σ=some (σ.vars savedOut))
  exact ((Run.assign (x:=canonical.aBase) ea).seq
    ((Run.assign (x:=canonical.bBase) eb).seq
    ((Run.assign (x:=canonical.outBase) eo).seq (Run.skip (B:=B))))).mono (by simp [Expr.size])

end Mathproof.Problem18IMPMatrixProductInitialization20261001
end

-- Module 771/1686: Mathproof.Meta.Problem18IMPMatrixProduct20261001
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
namespace Mathproof.Problem18IMPMatrixProduct20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPFieldCalls20261001
open Problem18IMPFieldCircuit20261001 Problem18IMPFieldPresentation20261001
open Problem18IMPMatrixDot20261001 Problem18IMPMatrixProductLoop20261001
open Problem18IMPMatrixProductExecution20261001 Problem18IMPMatrixProductIteration20261001
open Problem18IMPMatrixProductInitialization20261001
variable {K : Type} [Field K] (F : FieldPresentation K)

/-- Actual row-major multiplication, including initialization, all output
entries, and restoration of the public argument registers. -/
theorem routine_run {B : Nat} {σ : Env}
    (he : σ.vars canonical.e=F.e)
    (ha : σ.vars canonical.aBase<B) (hb : σ.vars canonical.bBase<B)
    (ho : σ.vars canonical.outBase<B) (hw : σ.vars workBase+2*F.e<B)
    (hm : σ.vars rows<B) (hn : σ.vars columns<B)
    (hmn : σ.vars rows*σ.vars columns<B)
    (h : LoopInput F B (initialized F σ)) :
    ∃τ,Run B Problem18IMPMatrixProductLoop20261001.routine σ τ
      (cost F.e (σ.vars rows) (σ.vars count) (σ.vars columns)) ∧
      ValidMemory F B τ ∧
      τ.vars canonical.aBase=σ.vars canonical.aBase ∧
      τ.vars canonical.bBase=σ.vars canonical.bBase ∧
      τ.vars canonical.outBase=σ.vars canonical.outBase ∧
      Problem18IMPMatrixMemory20261001.matrix F τ (σ.vars canonical.outBase)
        (σ.vars rows) (σ.vars columns)=
      Problem18IMPMatrixMemory20261001.matrix F σ (σ.vars canonical.aBase)
        (σ.vars rows) (σ.vars count)*
      Problem18IMPMatrixMemory20261001.matrix F σ (σ.vars canonical.bBase)
        (σ.vars count) (σ.vars columns) := by
  obtain ⟨ρ,hr,hρ,hend⟩:=loop_run F h
  have regs:=Problem18IMPMatrixProductExecution20261001.frame_register hρ.frame
  have ea:ρ.vars savedA=σ.vars canonical.aBase:=by
    simpa [initialized,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,canonical]
      using regs savedA (by simp [protectedRegisters])
  have eb:ρ.vars savedB=σ.vars canonical.bBase:=by
    simpa [initialized,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,canonical]
      using regs savedB (by simp [protectedRegisters])
  have eo:ρ.vars savedOut=σ.vars canonical.outBase:=by
    simpa [initialized,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,canonical]
      using regs savedOut (by simp [protectedRegisters])
  have hrest:=restore_run ρ (by rw [ea];exact ha) (by rw [eb];exact hb) (by rw [eo];exact ho)
  have hall:=prefix_run F
    (.seq (.while (.lt (.var outputIndex) (.var total)) Problem18IMPMatrixProductLoop20261001.body) restore)
    he ha hb ho hw hm hn hmn (hr.seq hrest)
  have hc : (initialized F σ).vars count=σ.vars count := by
    simp [initialized,count,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex]
  have hsz : (initialized F σ).vars total=σ.vars rows*σ.vars columns := by
    simp [initialized,total,outputIndex]
  have hv1:=validMemory_setVar F hρ.valid canonical.aBase (ρ.vars savedA)
    (by decide) (by decide) (by decide)
  have hv2:=validMemory_setVar F hv1 canonical.bBase (ρ.vars savedB)
    (by decide) (by decide) (by decide)
  have hv3:=validMemory_setVar F hv2 canonical.outBase (ρ.vars savedOut)
    (by decide) (by decide) (by decide)
  refine ⟨restored ρ,?_,hv3,?_,?_,?_,?_⟩
  · apply hall.mono
    simp only [hc,hsz,cost,stepCost]
    nlinarith
  · simpa [restored,canonical] using ea
  · simpa [restored,canonical] using eb
  · simpa [restored] using eo
  · ext i j
    have hij:=Problem18IMPMatrixMemory20261001.index_lt i j
    have ht:i.val*σ.vars columns+j.val<ρ.vars outputIndex := by
      rw [hend]
      simpa [initialized,total,outputIndex] using hij
    have hv:=hρ.values (i.val*σ.vars columns+j.val) ht
    have hp:0<σ.vars columns:=Nat.zero_lt_of_lt j.isLt
    have hd:(i.val*σ.vars columns+j.val)/σ.vars columns=i.val:=by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt j.isLt]
      simp
    have hmod:(i.val*σ.vars columns+j.val)%σ.vars columns=j.val:=
      Nat.mul_add_mod_of_lt j.isLt
    change decode F (slice F ρ canonical
      (σ.vars canonical.outBase+F.e*(i.val*σ.vars columns+j.val))) =
      productEntry F σ (σ.vars canonical.aBase) (σ.vars canonical.bBase)
        (σ.vars columns) (σ.vars count) (i.val*σ.vars columns+j.val) at hv
    unfold productEntry at hv
    rw [hd,hmod] at hv
    have hs (a : Nat) : slice F (restored ρ) canonical a=slice F ρ canonical a := rfl
    simpa only [hs,Problem18IMPMatrixMemory20261001.matrix,
      Problem18IMPMatrixMemory20261001.address,Matrix.mul_apply,
      ←Fin.sum_univ_eq_sum_range] using hv

end Mathproof.Problem18IMPMatrixProduct20261001
end

-- Module 772/1686: Mathproof.Meta.Problem18IMPMatrixProductFrame20261001
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18IMPMatrixProductFrame20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPrimitives20261001 Problem18IMPMatrixDot20261001
open Problem18IMPMatrixProductLoop20261001 Problem18IMPMatrixProductExecution20261001
open Problem18IMPMatrixProductIteration20261001 Problem18IMPMatrixProductInitialization20261001
variable {K : Type} [Field K] (F : FieldPresentation K)

/-- Every cell outside the output block and the three work elements is preserved
by the actual multiplication program. The supplied Run is the same concrete
program certified by `IMPMatrixProduct.routine_run`, not an abstract primitive. -/
theorem routine_memory_frame {B t : Nat} {σ τ : Env}
    (he : σ.vars canonical.e=F.e)
    (ha : σ.vars canonical.aBase<B) (hb : σ.vars canonical.bBase<B)
    (ho : σ.vars canonical.outBase<B) (hw : σ.vars workBase+2*F.e<B)
    (hm : σ.vars rows<B) (hn : σ.vars columns<B)
    (hmn : σ.vars rows*σ.vars columns<B)
    (h : LoopInput F B (initialized F σ))
    (hrun : Run B Problem18IMPMatrixProductLoop20261001.routine σ τ t)
    (j : Nat) (hj : j<(σ.arrs canonical.mem).length)
    (hout : j<σ.vars canonical.outBase ∨
      σ.vars canonical.outBase+F.e*(σ.vars rows*σ.vars columns)≤j)
    (hwork : j<σ.vars workBase ∨ σ.vars workBase+3*F.e≤j) :
    (τ.arrs canonical.mem).getD j 0=(σ.arrs canonical.mem).getD j 0 := by
  obtain ⟨ρ,hr,hρ,hend⟩:=loop_run F h
  have regs:=Problem18IMPMatrixProductExecution20261001.frame_register hρ.frame
  have ea:ρ.vars savedA=σ.vars canonical.aBase:=by
    simpa [initialized,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,canonical]
      using regs savedA (by simp [protectedRegisters])
  have eb:ρ.vars savedB=σ.vars canonical.bBase:=by
    simpa [initialized,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,canonical]
      using regs savedB (by simp [protectedRegisters])
  have eo:ρ.vars savedOut=σ.vars canonical.outBase:=by
    simpa [initialized,savedA,savedB,savedOut,acc,prod,next,strideA,strideB,total,outputIndex,canonical]
      using regs savedOut (by simp [protectedRegisters])
  have hrest:=restore_run ρ (by rw [ea];exact ha) (by rw [eb];exact hb) (by rw [eo];exact ho)
  have hall:=prefix_run F
    (.seq (.while (.lt (.var outputIndex) (.var total)) Problem18IMPMatrixProductLoop20261001.body) restore)
    he ha hb ho hw hm hn hmn (hr.seq hrest)
  have hsame:τ=restored ρ:=by
    obtain ⟨k,hk,hks⟩:=hrun.bigStep
    obtain ⟨l,hl,hls⟩:=hall.bigStep
    exact (hks.unique hls).1
  rw [hsame]
  change (ρ.arrs canonical.mem).getD j 0=_
  apply hρ.memory j hj
  constructor
  · simpa [initialized,savedOut,total,outputIndex,acc,prod,next,strideA,strideB] using hout
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    all_goals
      simp [initialized,Env.setVar,acc,prod,next,strideA,strideB,total,outputIndex,savedA,savedB,savedOut]
      rcases hwork with hh|hh
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)

end Mathproof.Problem18IMPMatrixProductFrame20261001
end

-- Module 779/1686: Mathproof.Meta.Problem18IMPSlotsMemory20261001
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Mathproof.Problem18IMPSlotsMemory20261001
open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Problem18AllFormatRoot20260930 Problem18IMPFieldLayout20261001
open Problem18IMPFieldPresentation20261001 Problem18IMPFieldPrimitives20261001
open Problem18IMPFieldAddition20261001 Problem18ClaudeIMPSlots20261001
variable {K : Type} [Field K] [Fintype K] (F : FieldPresentation K)

def program : Com := .store canonical.mem (.var canonical.e) (.lit 0)
def normalized (σ : Env) : Env := σ.setArr canonical.mem F.e 0

private theorem outside {σ : Env} {i : ℕ} (hi : i<(σ.arrs canonical.mem).length) (he : F.e≠i) :
    ((normalized F σ).arrs canonical.mem).getD i 0=(σ.arrs canonical.mem).getD i 0 := by
  simp only [normalized,arrs_setArr,if_true]
  exact getD_set_other _ _ _ _ hi he

private theorem workspace_slice {WS : String} {Sn B : ℕ} {σ : Env}
    (hS : Slots F canonical WS Sn B σ) (hws : σ.vars WS=F.e+1)
    (s : ℕ) (hs : s<Sn) :
    slice F (normalized F σ) canonical ((normalized F σ).vars WS+s*F.e)=
      slice F σ canonical (σ.vars WS+s*F.e) := by
  funext i
  change ((normalized F σ).arrs canonical.mem).getD (σ.vars WS+s*F.e+i.val) 0=_
  apply outside F
  · have hi:=i.isLt
    have hmul:=Nat.mul_le_mul_right F.e (show s+1≤Sn by omega)
    have hf:=hS.fit
    rw [hws] at hf ⊢
    nlinarith
  · rw [hws]
    omega

private theorem base_normalized {WS : String} {Sn B : ℕ} {σ : Env}
    (hS : Slots F canonical WS Sn B σ) (hm : σ.vars canonical.modBase=0) :
    Base F canonical B (normalized F σ) := by
  have hb:=hS.base
  refine ⟨hb.names,hb.degree,hb.prime,hb.arithmetic_word,hb.inverse_word,?_,?_,?_,?_,?_,hb.exp_word,hb.priv⟩
  · simpa [normalized] using hb.memory_word
  · simpa [normalized,canonical] using hb.scratch_word
  · simpa [normalized,canonical] using hb.scratch_fit
  · simpa [normalized] using hb.modulus_fit
  · intro i
    change ((normalized F σ).arrs canonical.mem).getD (σ.vars canonical.modBase+i.val) 0=_
    rw [outside F (by have hi:=i.isLt; have hh:=hb.modulus_fit; omega)
      (by rw [hm]; have hi:=i.isLt; omega)]
    exact hb.modulus_value i

private theorem slots_normalized {WS : String} {Sn B : ℕ} {σ : Env}
    (hS : Slots F canonical WS Sn B σ) (hm : σ.vars canonical.modBase=0)
    (hws : σ.vars WS=F.e+1) : Slots F canonical WS Sn B (normalized F σ) := by
  refine ⟨base_normalized F hS hm,hS.ws_reg,?_,hS.modulus_apart,?_,hS.slots_word⟩
  · simpa [normalized] using hS.fit
  · intro s hs
    rw [workspace_slice F hS hws s hs]
    exact hS.canon s hs

private theorem coefficients_normalized {WS : String} {Sn B : ℕ} {σ : Env}
    (hS : Slots F canonical WS Sn B σ) (hm : σ.vars canonical.modBase=0)
    (hws : σ.vars WS=F.e+1)
    (hlen : (σ.arrs canonical.mem).length=F.e+1+Sn*F.e) :
    ∀j<((normalized F σ).arrs canonical.mem).length,
      ((normalized F σ).arrs canonical.mem).getD j 0<F.p := by
  intro j hj
  have hj' : j<(σ.arrs canonical.mem).length := by simpa [normalized] using hj
  by_cases hlt : j<F.e
  · rw [outside F hj' (by omega)]
    have he:=hS.base.modulus_value ⟨j,hlt⟩
    rw [hm,Nat.zero_add] at he
    rw [he]
    exact (F.modulus ⟨j,hlt⟩).isLt
  · by_cases heq : j=F.e
    · subst j
      simp only [normalized,arrs_setArr,if_true]
      rw [getD_set_same _ _ _ hj']
      exact F.prime.pos
    · rw [outside F hj' (by omega)]
      let t := j-(F.e+1)
      have ht : t<Sn*F.e := by rw [hlen] at hj'; dsimp [t]; omega
      have hs : t/F.e<Sn := (Nat.div_lt_iff_lt_mul F.degree_pos).mpr ht
      have hi : t%F.e<F.e := Nat.mod_lt _ F.degree_pos
      have hc:=hS.canon (t/F.e) hs ⟨t%F.e,hi⟩
      change (σ.arrs canonical.mem).getD (σ.vars WS+(t/F.e)*F.e+t%F.e) 0<F.p at hc
      have hd:=Nat.mod_add_div t F.e
      have haddr : σ.vars WS+(t/F.e)*F.e+t%F.e=j := by
        rw [hws]
        calc F.e+1+(t/F.e)*F.e+t%F.e = F.e+1+(t%F.e+F.e*(t/F.e)) := by ring
             _ = F.e+1+t := by rw [Nat.mod_add_div]
             _ = j := by dsimp [t]; omega
      rwa [haddr] at hc

/-- One literal store closes the gap between the Gaussian slot ABI and the
matrix product's whole-memory invariant, preserving every decoded workspace
value. The extra cell is outside the actual Fin e modulus coefficients. -/
theorem reset_run {WS : String} {Sn B : ℕ} {σ : Env}
    (hS : Slots F canonical WS Sn B σ) (hm : σ.vars canonical.modBase=0)
    (hws : σ.vars WS=F.e+1)
    (hlen : (σ.arrs canonical.mem).length=F.e+1+Sn*F.e) :
    ∃τ, Run B program σ τ 3 ∧ ValidMemory F B τ ∧ Slots F canonical WS Sn B τ ∧
      (∀s<Sn,val F canonical WS τ s=val F canonical WS σ s) ∧
      (∀x,τ.vars x=σ.vars x) ∧ τ.inp=σ.inp ∧ τ.out=σ.out := by
  have hb:=hS.base
  have he : F.e<B := by have hh:=hb.memory_word; rw [hlen] at hh; omega
  have hp : 0<B := by omega
  have hr : Run B program σ (normalized F σ) 3 := by
    apply Run.store
    · rw [←hb.degree]; exact evalB_var (by rw [hb.degree]; exact he)
    · exact evalB_lit hp
    · rw [hlen]; omega
  have hs:=slots_normalized F hS hm hws
  refine ⟨normalized F σ,hr,?_,hs,?_,fun _=>rfl,rfl,rfl⟩
  · refine ⟨hb.degree,hb.prime,hb.arithmetic_word,hb.inverse_word,?_,?_,?_,?_,?_,
      coefficients_normalized F hS hm hws hlen⟩
    · simpa [normalized] using hb.memory_word
    · simpa [normalized,canonical] using hb.scratch_word
    · have hh:=hb.scratch_fit
      simpa [normalized,canonical] using (show 5*F.e≤(σ.arrs canonical.scratch).length by omega)
    · have hh:=hs.base.modulus_fit
      omega
    · intro i
      exact hs.base.modulus_value i
  · intro s hs'
    unfold val
    rw [workspace_slice F hS hws s hs']

/-- Conversely a concrete global memory invariant immediately supplies slot
canonicity; all remaining premises are the literal caller allocation/ABI facts. -/
theorem slots_of_valid {WS : String} {Sn B : ℕ} {σ : Env}
    (hv : ValidMemory F B σ) (hb : Base F canonical B σ)
    (hWS : WS∉regNames canonical)
    (hfit : σ.vars WS+Sn*F.e≤(σ.arrs canonical.mem).length)
    (hmod : σ.vars canonical.modBase+F.e+1≤σ.vars WS ∨
      σ.vars WS+Sn*F.e≤σ.vars canonical.modBase) (hword : Sn<B) :
    Slots F canonical WS Sn B σ := by
  refine ⟨hb,hWS,hfit,hmod,?_,hword⟩
  intro s hs
  apply hv.slice_canonical
  have hh:=Nat.mul_le_mul_right F.e (show s+1≤Sn by omega)
  unfold Fits
  nlinarith

end Mathproof.Problem18IMPSlotsMemory20261001
end

-- Module 786/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeIMPChosenPrefix20261002
section
/-!
# Copying the chosen prefix

`chosenCom` copies the stored rows `c-1, …, 0` (newest first, `stStart N (c-1-u)`) to the input
rows `u = 0, …, c-1` (`inStart N u`), one `copyLoop` per row.  `chosen_run`: the input rows then
hold `chosenOf (val σ) N c`.  `chosen_run_canonical` is the instance for the actual field
presentation and the canonical field macros.  Lead module (Claude), 2026-10-02.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Mathproof.Problem18ClaudeIMPChosenPrefix20261002

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18IMPFieldPresentation20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeFieldMacros20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ClaudeIMPAxpy20261001
open Mathproof.Problem18ClaudeIMPCopy20261001
open Mathproof.Problem18ClaudeIMPPivot20261001
open Mathproof.Problem18ClaudeIMPLoad20261001
open Mathproof.Problem18ClaudeIMPCompress20261001
open Problem18ArrayElimination20260929

theorem inStart_succ (N u : ℕ) : inStart N (u + 1) = inStart N u + N := by
  unfold inStart; ring

theorem inStart_mono {N u v : ℕ} (h : u ≤ v) : inStart N u ≤ inStart N v := by
  unfold inStart; have := Nat.mul_le_mul_right N h; omega

theorem stStart_below {N s : ℕ} (h : s + 1 ≤ N) : stStart N s + N ≤ inStart N 0 := by
  unfold stStart inStart; have := Nat.mul_le_mul_right N h; rw [Nat.succ_mul] at this; omega

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {F : FieldPresentation K}
  {r : FieldNames}

def srcIdx (cc t : String) : Expr := .bin .sub (.bin .sub (.var cc) (.lit 1)) (.var t)

def chosenBody (M : FieldMacros F r) (q : RNames) (cc t src dst : String) : Com :=
  .seq (.assign src (stBase q (srcIdx cc t)))
    (.seq (.assign dst (inBase q (.var t)))
      (.seq (copyLoop M q (.var dst) (.var src)) (.assign t (plus (.var t) (.lit 1)))))

/-- Copy the chosen rows, newest first, to the input rows. -/
def chosenCom (M : FieldMacros F r) (q : RNames) (cc t src dst : String) : Com :=
  .seq (.assign t (.lit 0)) (.while (.lt (.var t) (.var cc)) (chosenBody M q cc t src dst))

def chosenStep (M : FieldMacros F r) (q : RNames) (cc t src dst : String) (N : ℕ) : ℕ :=
  (1 + (stBase q (srcIdx cc t)).size) + ((1 + (inBase q (.var t)).size) +
    (copyCost M (.var dst) (.var src) N + (1 + (plus (.var t) (.lit 1)).size)))

def chosenCost (M : FieldMacros F r) (q : RNames) (cc t src dst : String) (N c : ℕ) : ℕ :=
  2 + ((4 + chosenStep M q cc t src dst N) * c + 4)

/-- **The chosen prefix.** -/
theorem chosen_run (M : FieldMacros F r) (q : RNames) (hq : q.Valid r) (cc t src dst : String)
    (hfr : ∀ x ∈ [cc, t, src, dst], x ∉ regNames r ∧ x ≠ q.WS ∧ x ∉ q.list)
    (hnd : [cc, t, src, dst].Nodup) {B Sn N c : ℕ} {σ : Env} (hS : Slots F r q.WS Sn B σ)
    (hN : σ.vars q.N = N) (hcc : σ.vars cc = c) (hcN : c ≤ N) (hfit : inStart N c ≤ Sn) :
    ∃ τ, Run B (chosenCom M q cc t src dst) σ τ (chosenCost M q cc t src dst N c) ∧
      Slots F r q.WS Sn B τ ∧
      (∀ u (hu : u < c), ∀ k : Fin N, val F r q.WS τ (inStart N u + k.val) =
        read ((chosenOf (val F r q.WS σ) N c)[u]'(by simp [chosenOf]; exact hu)) k) ∧
      (∀ s < Sn, (s < inStart N 0 ∨ inStart N c ≤ s) → val F r q.WS τ s = val F r q.WS σ s) ∧
      τ.vars q.N = N ∧ τ.vars cc = c ∧
      (∀ x, x ∉ regNames r → x ≠ q.j → x ≠ t → x ≠ src → x ≠ dst → τ.vars x = σ.vars x) ∧
      (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧
      τ.out = σ.out := by
  have hSB := hS.slots_word
  obtain ⟨⟨ccS, ccW, ccQ⟩, ⟨tS, tW, tQ⟩, ⟨srcS, srcW, srcQ⟩, ⟨dstS, dstW, dstQ⟩⟩ :
      (cc ∉ regNames r ∧ cc ≠ q.WS ∧ cc ∉ q.list) ∧ (t ∉ regNames r ∧ t ≠ q.WS ∧ t ∉ q.list) ∧
      (src ∉ regNames r ∧ src ≠ q.WS ∧ src ∉ q.list) ∧
      (dst ∉ regNames r ∧ dst ≠ q.WS ∧ dst ∉ q.list) :=
    ⟨hfr cc (by simp), hfr t (by simp), hfr src (by simp), hfr dst (by simp)⟩
  have hd : cc ≠ t ∧ cc ≠ src ∧ cc ≠ dst ∧ t ≠ src ∧ t ≠ dst ∧ src ≠ dst := by
    simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
      not_or] at hnd
    tauto
  obtain ⟨dct, dcs, dcd, dts, dtd, dsd⟩ := hd
  have nq : ∀ {x y : String}, y ∈ q.list → x ∉ q.list → x ≠ y := fun hy hx e => hx (e ▸ hy)
  have tN : t ≠ q.N := nq q.N_mem tQ
  have sN : src ≠ q.N := nq q.N_mem srcQ
  have dN : dst ≠ q.N := nq q.N_mem dstQ
  have cJ : cc ≠ q.j := nq q.j_mem ccQ
  have tJ : t ≠ q.j := nq q.j_mem tQ
  have sJ : src ≠ q.j := nq q.j_mem srcQ
  have dJ : dst ≠ q.j := nq q.j_mem dstQ
  have NS : q.N ∉ regNames r := hq.2 _ q.N_mem
  have NJ : q.N ≠ q.j := hq.ne_of (by intro h; simp [RNames.list, h])
  have hc0 : inStart N 0 ≤ inStart N c := inStart_mono (Nat.zero_le _)
  have hNin : N ≤ inStart N 0 := by unfold inStart rowStart; omega
  let I : Env → Prop := fun τ =>
    Slots F r q.WS Sn B τ ∧ τ.vars t ≤ c ∧
    (∀ x, x ∉ regNames r → x ≠ q.j → x ≠ t → x ≠ src → x ≠ dst → τ.vars x = σ.vars x) ∧
    (∀ u < τ.vars t, ∀ k < N,
      val F r q.WS τ (inStart N u + k) = val F r q.WS σ (stStart N (c - 1 - u) + k)) ∧
    (∀ s < Sn, (s < inStart N 0 ∨ inStart N (τ.vars t) ≤ s) →
      val F r q.WS τ s = val F r q.WS σ s) ∧
    (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧ τ.out = σ.out
  have hIN : ∀ τ, I τ → τ.vars q.N = N := fun τ h => by
    rw [h.2.2.1 q.N NS NJ (Ne.symm tN) (Ne.symm sN) (Ne.symm dN)]; exact hN
  have hIc : ∀ τ, I τ → τ.vars cc = c := fun τ h => by
    rw [h.2.2.1 cc ccS cJ dct dcs dcd]; exact hcc
  have hI0 : I (σ.setVar t 0) := by
    refine ⟨Slots.setVar F r hS tS tW 0, by simp, ?_, ?_, ?_, fun _ _ _ => rfl, rfl, rfl⟩
    · intro x _ _ hxt _ _; simp only [vars_setVar, if_neg hxt]
    · intro u hu; simp at hu
    · intro s _ _; exact val_setVar F r tW σ 0 s
  have hcond : ∀ τ, I τ →
      (Cond.lt (.var t) (.var cc)).evalB B τ = some (decide (τ.vars t < c)) := fun τ h => by
    have e := evalB_condLt (B := B) (evalB_var (x := t) (σ := τ) (by have := h.2.1; omega))
      (evalB_var (x := cc) (σ := τ) (by rw [hIc τ h]; omega))
    rw [hIc τ h] at e; exact e
  have hstep : ∀ τ, I τ → (Cond.lt (.var t) (.var cc)).evalB B τ = some true →
      ∃ τ', Run B (chosenBody M q cc t src dst) τ τ' (chosenStep M q cc t src dst N) ∧ I τ' ∧
        c - τ'.vars t < c - τ.vars t := by
    intro τ hτ hc
    rw [hcond τ hτ] at hc
    simp only [Option.some.injEq, decide_eq_true_eq] at hc
    have hτN := hIN τ hτ
    have hτc := hIc τ hτ
    obtain ⟨hSτ, hle, hfix, hrows, hkeep, harr, hinp, hout⟩ := hτ
    set u := τ.vars t with hu
    have hsb := stStart_below (N := N) (s := c - 1 - u) (by omega)
    have hdu := inStart_mono (N := N) (show u + 1 ≤ c by omega)
    have hdu' := inStart_succ N u
    have hu0 := inStart_mono (N := N) (Nat.zero_le u)
    -- src := stStart N (c-1-u)
    have esi : (srcIdx cc t).evalB B τ = some (c - 1 - u) := by
      unfold srcIdx
      have e1 : (Expr.bin .sub (.var cc) (.lit 1)).evalB B τ = some (c - 1) :=
        evalB_bin (by rw [← hτc]; exact evalB_var (by rw [hτc]; omega)) (evalB_lit (by omega))
          (by change c - 1 < B; omega)
      exact evalB_bin e1 (evalB_var (by omega)) (by change c - 1 - u < B; omega)
    have r1 := Run.assign (x := src) (evalB_stBase q esi hτN (by omega))
    set τa := τ.setVar src (stStart N (c - 1 - u)) with hτa
    have hat : τa.vars t = u := by rw [hτa, vars_setVar, if_neg dts]
    have haN : τa.vars q.N = N := by rw [hτa, vars_setVar, if_neg (Ne.symm sN)]; exact hτN
    -- dst := inStart N u
    have et : (Expr.var t).evalB B τa = some u := by
      rw [← hat]; exact evalB_var (by rw [hat]; omega)
    have r2 := Run.assign (x := dst) (evalB_inBase q et haN (by omega))
    set τb := τa.setVar dst (inStart N u) with hτb
    have hbN : τb.vars q.N = N := by rw [hτb, vars_setVar, if_neg (Ne.symm dN)]; exact haN
    have hbd : τb.vars dst = inStart N u := by rw [hτb, vars_setVar, if_pos rfl]
    have hbs : τb.vars src = stStart N (c - 1 - u) := by
      rw [hτb, vars_setVar, if_neg dsd, hτa, vars_setVar, if_pos rfl]
    have hSb : Slots F r q.WS Sn B τb :=
      Slots.setVar F r (Slots.setVar F r hSτ srcS srcW _) dstS dstW _
    have hvalb : ∀ s, val F r q.WS τb s = val F r q.WS τ s := fun s => by
      rw [hτb, val_setVar F r dstW, hτa, val_setVar F r srcW]
    -- the row copy
    obtain ⟨τc, r3, hSc, hcp, hoth, hfixc, hjc, harrc, hinpc, houtc⟩ :=
      copy_run M q hq [dst, src] (by simp [dstS, dJ, srcS, sJ]) (.var dst) (.var src)
        (by simp [VarsIn]) (by simp [VarsIn]) hSb
        (show (Expr.var dst).evalB B τb = some (inStart N u) from by
          rw [← hbd]; exact evalB_var (by rw [hbd]; omega))
        (show (Expr.var src).evalB B τb = some (stStart N (c - 1 - u)) from by
          rw [← hbs]; exact evalB_var (by rw [hbs]; omega)) hbN (by omega) (by omega)
        (Or.inr (by omega))
    have hct : τc.vars t = u := by rw [hfixc t tS tJ, hτb, vars_setVar, if_neg dtd, hat]
    -- t := t + 1
    have r4 := Run.assign (x := t) (e := plus (.var t) (.lit 1)) (σ := τc)
      (evalB_bin (show (Expr.var t).evalB B τc = some u from by
          rw [← hct]; exact evalB_var (by rw [hct]; omega)) (evalB_lit (by omega))
        (by change u + 1 < B; omega))
    refine ⟨τc.setVar t (u + 1), r1.seq (r2.seq (r3.seq r4)),
      ⟨Slots.setVar F r hSc tS tW _, by simp only [vars_setVar, if_true]; omega, ?_, ?_, ?_, ?_,
        ?_, ?_⟩, by simp only [vars_setVar, if_true]; omega⟩
    · intro x hx hxj hxt hxs hxd
      simp only [vars_setVar, if_neg hxt]
      rw [hfixc x hx hxj, hτb, vars_setVar, if_neg hxd, hτa, vars_setVar, if_neg hxs]
      exact hfix x hx hxj hxt hxs hxd
    · intro u' hu' k hk
      simp only [vars_setVar, if_true] at hu'
      rw [val_setVar F r tW]
      by_cases he : u' = u
      · subst he
        rw [hcp k hk, hvalb, hkeep _ (by omega) (Or.inl (by omega))]
      · have hlt := inStart_mono (N := N) (show u' + 1 ≤ u by omega)
        rw [inStart_succ] at hlt
        rw [hoth _ (by omega) (Or.inl (by omega)), hvalb]
        exact hrows u' (by omega) k hk
    · intro s hs hso
      simp only [vars_setVar, if_true] at hso
      have hso' : s < inStart N u ∨ inStart N u + N ≤ s := by
        rcases hso with h | h
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      rw [val_setVar F r tW, hoth s hs hso', hvalb]
      exact hkeep s hs (by rcases hso with h | h
                           · exact Or.inl h
                           · exact Or.inr (by omega))
    · intro a h1 h2
      simp only [arrs_setVar]; rw [harrc a h1 h2, hτb, arrs_setVar, hτa, arrs_setVar]
      exact harr a h1 h2
    · simp only [inp_setVar]; rw [hinpc, hτb, inp_setVar, hτa, inp_setVar]; exact hinp
    · simp only [out_setVar]; rw [houtc, hτb, out_setVar, hτa, out_setVar]; exact hout
  obtain ⟨τf, hrf, hIf, hcf⟩ := Run.while_count I (fun τ => c - τ.vars t)
    (chosenStep M q cc t src dst N) (fun τ h => ⟨_, hcond τ h⟩) hstep hI0
  have hcf' := hcf
  rw [hcond τf hIf] at hcf'
  have hfN := hIN τf hIf
  have hfc := hIc τf hIf
  obtain ⟨hSf, hjf, hfixf, hrowsf, hkeepf, harrf, hinpf, houtf⟩ := hIf
  have htf : τf.vars t = c := by
    simp only [Option.some.injEq, decide_eq_false_iff_not, not_lt] at hcf'
    omega
  refine ⟨τf, ?_, hSf, ?_, ?_, hfN, hfc, hfixf, harrf, hinpf, houtf⟩
  · refine ((Run.assign (x := t) (evalB_lit (σ := σ) (by omega : 0 < B))).seq hrf).mono ?_
    simp only [vars_setVar, if_true, Nat.sub_zero]
    have e1 : (Expr.lit 0).size = 1 := rfl
    have e2 : (Cond.lt (Expr.var t) (Expr.var cc)).size = 3 := rfl
    rw [e1, e2]; apply le_of_eq; unfold chosenCost; ring
  · intro u hu k
    rw [hrowsf u (by omega) k.val k.isLt]
    simp [chosenOf, Problem18ArrayElimination20260929.read, rowVec, List.getElem_reverse]
  · intro s hs hso
    exact hkeepf s hs (by rw [htf]; exact hso)

/-- **The chosen prefix for the actual field presentation and the canonical macros.** -/
theorem chosen_run_canonical (q : RNames) (hq : q.Valid canonical) (cc t src dst : String)
    (hfr : ∀ x ∈ [cc, t, src, dst], x ∉ regNames canonical ∧ x ≠ q.WS ∧ x ∉ q.list)
    (hnd : [cc, t, src, dst].Nodup) {B Sn N c : ℕ} {σ : Env}
    (hS : Slots F canonical q.WS Sn B σ)
    (hN : σ.vars q.N = N) (hcc : σ.vars cc = c) (hcN : c ≤ N) (hfit : inStart N c ≤ Sn) :
    ∃ τ, Run B (chosenCom (Problem18ClaudeFieldMacrosInstancePow20261001.fieldMacros F) q cc t
          src dst) σ τ
        (chosenCost (Problem18ClaudeFieldMacrosInstancePow20261001.fieldMacros F) q cc t src dst
          N c) ∧
      Slots F canonical q.WS Sn B τ ∧
      (∀ u (hu : u < c), ∀ k : Fin N, val F canonical q.WS τ (inStart N u + k.val) =
        read ((chosenOf (val F canonical q.WS σ) N c)[u]'(by simp [chosenOf]; exact hu)) k) ∧
      (∀ s < Sn, (s < inStart N 0 ∨ inStart N c ≤ s) →
        val F canonical q.WS τ s = val F canonical q.WS σ s) ∧
      τ.vars q.N = N ∧ τ.vars cc = c ∧
      (∀ x, x ∉ regNames canonical → x ≠ q.j → x ≠ t → x ≠ src → x ≠ dst →
        τ.vars x = σ.vars x) ∧
      (∀ a, a ≠ canonical.mem → a ≠ canonical.scratch → τ.arrs a = σ.arrs a) ∧
      τ.inp = σ.inp ∧ τ.out = σ.out :=
  chosen_run _ q hq cc t src dst hfr hnd hS hN hcc hcN hfit

end Mathproof.Problem18ClaudeIMPChosenPrefix20261002
end

-- Module 790/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeIMPNormalizedBanks20261001
section
/-!
# The normalized trial banks

For `A : Matrix (Fin n) (Fin m) K` stored column-major in the work region (`A t i` at slot
`5 + i·n + t`), `normBanksCom` writes, for every `j < m`, the bank at `(j+1)·L`
(`N = n+1+m`, `L = 5+N+m·N`): scratch slots `0..4` zero, query `e_n` in slots `5..5+N`, and row
`i` at `5+N+i·N` equal to `A(·,i) ‖ δ(i,j) ‖ e_i`.  One constant slot `oneSlot = 5 + n·m` holds `1`;
every bank is one static gather from the work region.  Lead module (Claude), 2026-10-01.
-/

set_option autoImplicit false

namespace Mathproof.Problem18ClaudeIMPNormalizedBanks20261001

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18IMPFieldPresentation20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeFieldMacros20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ClaudeIMPAxpy20261001
open Mathproof.Problem18ClaudeIMPGather20261001
open Mathproof.Problem18ClaudeIMPConst20261001

/-! ## The layout and the static tables -/

def bankN (n m : ℕ) : ℕ := n + 1 + m
def bankL (n m : ℕ) : ℕ := 5 + bankN n m + m * bankN n m

theorem divmod_row {N i t : ℕ} (ht : t < N) : (i * N + t) / N = i ∧ (i * N + t) % N = t := by
  have hN : 0 < N := by omega
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt ht, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]

/-! ## The program -/

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {F : FieldPresentation K}
  {r : FieldNames}

end Mathproof.Problem18ClaudeIMPNormalizedBanks20261001
end

-- Module 812/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeIMPFrobRow20261001
section
/-!
# The Frobenius row as a program

`frobeniusRow B D i r` (item 9) is the dense row of `r(X_i) - X_i` over `boundedExponents n B`.
Entry `a` is `r_j` when the exponent `a` is `j·e_i` with `j < D` (and `0` otherwise), minus `1`
at the exponent `e_i` (`frobeniusRow_read`).  `frobRowCom` writes it with one static gather of the
residue vector through the table `frobTbl`; when `e_i` lies in the box it then loads `1` into the
temporary slot `T1`, puts `O[p] - T1` into `T2` and copies it back to `O[p]`, `p = axisPos`.

`frobRow_run`: every output slot holds the corresponding entry of `frobeniusRow`.
Lead module (Claude), 2026-10-01.
-/

set_option autoImplicit false

namespace Mathproof.Problem18ClaudeIMPFrobRow20261001

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18IMPFieldPresentation20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeFieldMacros20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ClaudeIMPAxpy20261001
open Mathproof.Problem18ClaudeIMPGather20261001
open Mathproof.Problem18ClaudeIMPConst20261001
open Mathproof.Problem18ClaudeIMPResidue20261001
open Mathproof.Problem18ClaudeIMPFrobenius20261001
open Mathproof.Problem18FiniteParameterDecision20261001
open Mathproof.Problem18FiniteLocusRecognition20260930
open Mathproof.Problem18MacaulayAlgorithm20260930 (DenseInput)
open Mathproof.Problem18DenseMonomialEnumeration20260930
open Mathproof.Meta.Problem18BoundedControlledDicksonEnumeration20260930
open Mathproof.Problem18ExpressionCoefficientBackend20261001 (boundedExponents_nodup)
open Problem18ArrayElimination20260929

/-! ## The row, entrywise -/

/-- The exponent `j·e_i`. -/
def axisExp {n : ℕ} (i : Fin n) (j : ℕ) : FinExponent n :=
  functionToExponent (fun t => if t = i then j else 0)

theorem axisExp_self {n : ℕ} (i : Fin n) (j : ℕ) : axisExp i j i = j := by
  simp [axisExp, functionToExponent]

/-- Gather table: entry `a` selects `r_{a i}` when `a = (a i)·e_i` and `a i < D`. -/
def frobTbl (n B D : ℕ) (i : Fin n) : List (Option ℕ) :=
  (boundedExponents n B).map fun a => if a = axisExp i (a i) ∧ a i < D then some (a i) else none

theorem frobTbl_length (n B D : ℕ) (i : Fin n) :
    (frobTbl n B D i).length = (boundedExponents n B).length := by
  simp [frobTbl]

theorem frobTbl_lt {n B D : ℕ} {i : Fin n} {j : ℕ} (h : some j ∈ frobTbl n B D i) : j < D := by
  obtain ⟨e, _, hje⟩ := List.mem_map.mp h
  split_ifs at hje with hc
  cases hje; exact hc.2

/-- Position of `e_i` (the list length when `e_i` is not in the box, i.e. when `B = 0`). -/
def axisPos (n B : ℕ) (i : Fin n) : ℕ := (boundedExponents n B).idxOf (axisExp i 1)

theorem getElem_eq_iff_idxOf {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup) (x : α)
    {a : ℕ} (ha : a < l.length) : l[a] = x ↔ a = l.idxOf x := by
  constructor
  · intro h
    have hm : x ∈ l := h ▸ List.getElem_mem ha
    have hlt : l.idxOf x < l.length := List.idxOf_lt_length_iff.mpr hm
    have h2 : l[l.idxOf x] = l[a] := by rw [List.getElem_idxOf hlt, h]
    exact (hnd.getElem_inj_iff.mp h2).symm
  · intro h
    subst h
    exact List.getElem_idxOf ha

theorem sum_axis {K : Type} [Field K] [DecidableEq K] {n D : ℕ} (i : Fin n) (r : Vector K D)
    (e : FinExponent n) :
    (∑ j ∈ Finset.range D, vget r j * (if e = axisExp i j then (1 : K) else 0)) =
      if e = axisExp i (e i) ∧ e i < D then vget r (e i) else 0 := by
  by_cases h : e = axisExp i (e i) ∧ e i < D
  · rw [if_pos h, Finset.sum_eq_single (e i)]
    · rw [if_pos h.1, mul_one]
    · intro j _ hj
      have : e ≠ axisExp i j := fun he => hj (by rw [he, axisExp_self])
      rw [if_neg this, mul_zero]
    · intro hn; exact absurd (Finset.mem_range.mpr h.2) hn
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun j hj => ?_
    have : e ≠ axisExp i j := by
      intro he
      have hj' : e i = j := by rw [he, axisExp_self]
      exact h ⟨by rw [hj']; exact he, by rw [hj']; exact Finset.mem_range.mp hj⟩
    rw [if_neg this, mul_zero]

theorem read_powerRow {K : Type} [Field K] [DecidableEq K] {n : ℕ} (B : ℕ) (i : Fin n) (j : ℕ)
    (a : Fin (boundedExponents n B).length) :
    read (powerRow (K := K) B i j) a =
      if (boundedExponents n B)[a.val] = axisExp i j then 1 else 0 := by
  rw [powerRow, read_ofFn]
  exact if_congr Iff.rfl rfl rfl

/-- The value a table entry selects from the residue vector. -/
def rval {K : Type} [Field K] {D : ℕ} (r : Vector K D) : Option ℕ → K
  | some j => vget r j
  | none => 0

/-- **Entries of the Frobenius row.** -/
theorem frobeniusRow_read {K : Type} [Field K] [DecidableEq K] {n : ℕ} (B D : ℕ) (i : Fin n)
    (r : Vector K D) (a : Fin (boundedExponents n B).length) :
    read (frobeniusRow B D i r) a =
      rval r ((frobTbl n B D i)[a.val]'(by rw [frobTbl_length]; exact a.isLt)) -
        (if a.val = axisPos n B i then 1 else 0) := by
  rw [frobeniusRow, frobeniusRowCounted, countedOfFn_fst, read_ofFn]
  simp only [rowEntryLoop_value, read_powerRow, sum_axis]
  congr 1
  · simp only [frobTbl, List.getElem_map]
    split_ifs <;> rfl
  · have hiff := getElem_eq_iff_idxOf (boundedExponents_nodup n B) (axisExp i 1) a.isLt
    by_cases h : a.val = axisPos n B i
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

/-! ## The program -/

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {F : FieldPresentation K}
  {r : FieldNames}

/-- `O[p] := O[p] - 1`, with `1` loaded into `T1` and the difference staged in `T2`. -/
def subOneAt (M : FieldMacros F r) (q : RNames) (ci : String) (O T1 T2 : Expr) (p : ℕ) : Com :=
  .seq (constLoad r q ci T1 1)
    (.seq (mcall r q M.sub (plus O (.lit p)) T1 T2) (mcall r q M.copy T2 T2 (plus O (.lit p))))

/-- The Frobenius row of the residue vector at `Rr`, written from `O`. -/
def frobRowCom (M : FieldMacros F r) (q : RNames) (ci : String) (Rr O T1 T2 : Expr)
    {n : ℕ} (Bdeg D : ℕ) (i : Fin n) : Com :=
  .seq (gatherCom M q Rr O (frobTbl n Bdeg D i) 0)
    (if axisPos n Bdeg i < (boundedExponents n Bdeg).length then
      subOneAt M q ci O T1 T2 (axisPos n Bdeg i) else .skip)

def frobRowCost (M : FieldMacros F r) (Rr O T1 T2 : Expr) (n Bdeg : ℕ) : ℕ :=
  gatherCost M Rr O (boundedExponents n Bdeg).length +
    (constCost T1 F.e + ((15 + (O.size + 2) + T1.size + T2.size + M.costPoint) +
      (15 + T2.size + T2.size + (O.size + 2) + M.costPoint)))

/-- **The Frobenius row.** -/
theorem frobRow_run (M : FieldMacros F r) (q : RNames) (ci : String) (l : List String)
    (hciS : ci ∉ regNames r) (hciW : ci ≠ q.WS) (hl : ∀ x ∈ l, x ∉ regNames r ∧ x ≠ ci)
    (Rr O T1 T2 : Expr) (hRp : VarsIn l Rr) (hOp : VarsIn l O) (hT1p : VarsIn l T1)
    (hT2p : VarsIn l T2) {n : ℕ} (Bdeg D : ℕ) (i : Fin n) (rv : Vector K D)
    {Sn Bw ra ov t1 t2 : ℕ} {σ : Env} (hS : Slots F r q.WS Sn Bw σ)
    (hRv : Rr.evalB Bw σ = some ra) (hOv : O.evalB Bw σ = some ov)
    (hT1v : T1.evalB Bw σ = some t1) (hT2v : T2.evalB Bw σ = some t2)
    (hz : val F r q.WS σ 0 = 0) (hres : SlotVec (val F r q.WS σ) ra rv)
    (hRO : ra + D ≤ ov) (ht1 : 1 ≤ t1) (ht12 : t1 < t2) (ht2 : t2 < ov)
    (hfit : ov + (boundedExponents n Bdeg).length ≤ Sn) :
    ∃ τ, Run Bw (frobRowCom M q ci Rr O T1 T2 Bdeg D i) σ τ
        (frobRowCost M Rr O T1 T2 n Bdeg) ∧
      Slots F r q.WS Sn Bw τ ∧
      (∀ a (ha : a < (boundedExponents n Bdeg).length),
        val F r q.WS τ (ov + a) = read (frobeniusRow Bdeg D i rv) ⟨a, ha⟩) ∧
      (∀ s < Sn, (s < ov ∨ ov + (boundedExponents n Bdeg).length ≤ s) → s ≠ t1 → s ≠ t2 →
        val F r q.WS τ s = val F r q.WS σ s) ∧
      val F r q.WS τ 0 = 0 ∧
      (∀ x, x ∉ regNames r → x ≠ ci → τ.vars x = σ.vars x) ∧
      (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧
      τ.out = σ.out := by
  have hSB := hS.slots_word
  have hlA : ∀ e, VarsIn l e → NoVar r.aBase e := fun e he =>
    noVar_of_varsIn (fun h => (hl _ h).1 (by simp [regNames, scalarNames])) e he
  have hlB : ∀ e, VarsIn l e → NoVar r.bBase e := fun e he =>
    noVar_of_varsIn (fun h => (hl _ h).1 (by simp [regNames, scalarNames])) e he
  have hlen := frobTbl_length n Bdeg D i
  have hl1 : ∀ x ∈ l, x ∉ regNames r := fun x hx => (hl x hx).1
  have hev : ∀ (τ : Env) (e : Expr) (v : ℕ), VarsIn l e → e.evalB Bw σ = some v →
      (∀ x, x ∉ regNames r → x ≠ ci → τ.vars x = σ.vars x) → e.evalB Bw τ = some v :=
    fun τ e v he hv h => by
      rw [evalB_congr_varsIn (fun x hx => h x (hl x hx).1 (hl x hx).2) e he]; exact hv
  -- 1. the gather
  obtain ⟨τ1, r1, hS1, hg1, hk1, hfix1, harr1, hinp1, hout1⟩ :=
    gather_run M q l hl1 Rr O hRp hOp (frobTbl n Bdeg D i) 0 σ hS hRv hOv hz (by omega)
      (by rw [hlen]; omega)
      (by
        intro j hj
        have hjD := frobTbl_lt hj
        rw [hlen]
        exact ⟨by omega, Or.inl (by omega)⟩)
  have hfix1' : ∀ x, x ∉ regNames r → x ≠ ci → τ1.vars x = σ.vars x :=
    fun x hx _ => hfix1 x hx
  have hgv : ∀ a (ha : a < (boundedExponents n Bdeg).length),
      val F r q.WS τ1 (ov + a) =
        rval rv ((frobTbl n Bdeg D i)[a]'(by rw [hlen]; exact ha)) := by
    intro a ha
    have h := hg1 a (by rw [hlen]; exact ha)
    rw [Nat.add_zero] at h
    rw [h]
    generalize hT : (frobTbl n Bdeg D i)[a]'(by rw [hlen]; exact ha) = t
    cases t with
    | none => rfl
    | some j =>
      have hjD : j < D := frobTbl_lt (hT ▸ List.getElem_mem _)
      change val F r q.WS σ (ra + j) = vget rv j
      rw [hres j hjD]
      simp [vget, hjD]
  have hk1' : ∀ s < Sn, (s < ov ∨ ov + (boundedExponents n Bdeg).length ≤ s) →
      val F r q.WS τ1 s = val F r q.WS σ s := fun s hs ho => hk1 s hs (by rw [hlen]; simpa using ho)
  by_cases hp : axisPos n Bdeg i < (boundedExponents n Bdeg).length
  · have hcom : frobRowCom M q ci Rr O T1 T2 Bdeg D i =
        .seq (gatherCom M q Rr O (frobTbl n Bdeg D i) 0)
          (subOneAt M q ci O T1 T2 (axisPos n Bdeg i)) := by
      simp only [frobRowCom, if_pos hp]
    set p := axisPos n Bdeg i with hpdef
    have hOpv : ∀ τ : Env, (∀ x, x ∉ regNames r → x ≠ ci → τ.vars x = σ.vars x) →
        (plus O (.lit p)).evalB Bw τ = some (ov + p) := fun τ h => by
      unfold plus
      exact evalB_bin (hev τ O ov hOp hOv h) (evalB_lit (by omega)) (by change ov + p < Bw; omega)
    -- 2. `T1 := 1`
    obtain ⟨τc, rc, hSc, hvc, hkc, hfixc, harrc, hinpc, houtc⟩ :=
      const_run q ci hciS hciW l (fun x hx => (hl x hx).2) T1 hT1p hS1
        (hev τ1 T1 t1 hT1p hT1v hfix1') (by omega) (v := 1) (by have := F.prime.two_le; omega)
    have hfixc' : ∀ x, x ∉ regNames r → x ≠ ci → τc.vars x = σ.vars x :=
      fun x hx hxc => (hfixc x hxc).trans (hfix1 x hx)
    -- 3. `T2 := O[p] - T1`
    obtain ⟨τ2, r2, hv2, hc2⟩ := slot_call F r M.sub_spec hSc (plus O (.lit p)) T1 T2
      (hOpv τc hfixc') (hev τc T1 t1 hT1p hT1v hfixc') (hev τc T2 t2 hT2p hT2v hfixc')
      (hlA T1 hT1p) (hlA T2 hT2p) (hlB T2 hT2p) (by omega) (by omega) (by omega) (by omega)
      (by omega)
    have hfix2 : ∀ x, x ∉ regNames r → x ≠ ci → τ2.vars x = σ.vars x :=
      fun x hx hxc => (call_regs_all hc2 x hx).trans (hfixc' x hx hxc)
    -- 4. `O[p] := T2`
    obtain ⟨τ3, r3, hv3, hc3⟩ := slot_call F r M.copy_spec hc2.slots T2 T2 (plus O (.lit p))
      (hev τ2 T2 t2 hT2p hT2v hfix2) (hev τ2 T2 t2 hT2p hT2v hfix2) (hOpv τ2 hfix2)
      (hlA T2 hT2p) ⟨hlA O hOp, trivial⟩ ⟨hlB O hOp, trivial⟩ (by omega) (by omega) (by omega)
      (by omega) (by omega)
    have hfix3 : ∀ x, x ∉ regNames r → x ≠ ci → τ3.vars x = σ.vars x :=
      fun x hx hxc => (call_regs_all hc3 x hx).trans (hfix2 x hx hxc)
    have hframe : ∀ s < Sn, (s < ov ∨ ov + (boundedExponents n Bdeg).length ≤ s) → s ≠ t1 →
        s ≠ t2 → val F r q.WS τ3 s = val F r q.WS σ s := by
      intro s hs hso h1 h2
      have hsp : s ≠ ov + p := by rcases hso with h | h <;> omega
      rw [call_val hc3 hs hsp, call_val hc2 hs h2, hkc s hs h1, hk1' s hs hso]
    refine ⟨τ3, ?_, hc3.slots, ?_, hframe, ?_, hfix3, ?_, ?_, ?_⟩
    · have h := r1.seq (rc.seq (r2.seq r3))
      rw [hcom]
      refine h.mono ?_
      rw [hlen]
      have e1 : (plus O (Expr.lit p)).size = O.size + 2 := rfl
      simp only [e1, Expr.size, frobRowCost]
      omega
    · intro a ha
      rw [frobeniusRow_read]
      by_cases hap : a = p
      · subst hap
        rw [if_pos rfl, hv3, hv2, hvc, hkc _ (by omega) (by omega), hgv _ ha, Nat.cast_one]
      · rw [if_neg hap, sub_zero, call_val hc3 (by omega) (by omega),
          call_val hc2 (by omega) (by omega), hkc _ (by omega) (by omega), hgv a ha]
    · rw [hframe 0 (by omega) (Or.inl (by omega)) (by omega) (by omega)]; exact hz
    · intro a h1 h2
      rw [hc3.arrays a h1 h2, hc2.arrays a h1 h2, harrc a h1, harr1 a h1 h2]
    · rw [hc3.inp, hc2.inp, hinpc, hinp1]
    · rw [hc3.out, hc2.out, houtc, hout1]
  · -- `e_i` is not in the box (`Bdeg = 0`)
    refine ⟨τ1, ?_, hS1, ?_, fun s hs hso _ _ => hk1' s hs hso, ?_, hfix1', harr1, hinp1, hout1⟩
    · have h := r1.seq (Run.skip (σ := τ1))
      simp only [frobRowCom, if_neg hp]
      refine h.mono ?_
      rw [hlen]; unfold frobRowCost; omega
    · intro a ha
      rw [frobeniusRow_read, if_neg (by omega), sub_zero, hgv a ha]
    · rw [hk1' 0 (by omega) (Or.inl (by omega))]; exact hz

/-! ## Loading the low coefficients `-c_{R+j}` -/

/-- One negated copy `C[ci] := -Src[ci]`, then `ci := ci + 1`. -/
def negBody (M : FieldMacros F r) (q : RNames) (ci : String) (Src C : Expr) : Com :=
  .seq (mcall r q M.neg (plus Src (.var ci)) (plus Src (.var ci)) (plus C (.var ci)))
    (.assign ci (plus (.var ci) (.lit 1)))

/-- `C[j] := -Src[j]` for `j < D`. -/
def negLoadCom (M : FieldMacros F r) (q : RNames) (ci : String) (Src C : Expr) (D : ℕ) : Com :=
  .seq (.assign ci (.lit 0)) (.while (.lt (.var ci) (.lit D)) (negBody M q ci Src C))

def negStep (M : FieldMacros F r) (Src C : Expr) : ℕ :=
  30 + C.size + 2 * Src.size + M.costPoint

def negLoadCost (M : FieldMacros F r) (Src C : Expr) (D : ℕ) : ℕ :=
  2 + (4 + negStep M Src C) * D + 4

theorem negLoad_run (M : FieldMacros F r) (q : RNames) (ci : String) (l : List String)
    (hci : ci ∉ regNames r) (hciW : ci ≠ q.WS) (hl : ∀ x ∈ l, x ∉ regNames r ∧ x ≠ ci)
    (Src C : Expr) (hsp : VarsIn l Src) (hdp : VarsIn l C) (D : ℕ)
    {B Sn : ℕ} {σ : Env} (hS : Slots F r q.WS Sn B σ) {sv dv : ℕ}
    (hsv : Src.evalB B σ = some sv) (hdv : C.evalB B σ = some dv)
    (hsd : sv + D ≤ dv) (hdfit : dv + D ≤ Sn) :
    ∃ τ, Run B (negLoadCom M q ci Src C D) σ τ (negLoadCost M Src C D) ∧
      Slots F r q.WS Sn B τ ∧
      (∀ j < D, val F r q.WS τ (dv + j) = - val F r q.WS σ (sv + j)) ∧
      (∀ s < Sn, (s < dv ∨ dv + D ≤ s) → val F r q.WS τ s = val F r q.WS σ s) ∧
      (∀ x, x ∉ regNames r → x ≠ ci → τ.vars x = σ.vars x) ∧
      (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧
      τ.out = σ.out := by
  have hSB := hS.slots_word
  have hcA : ci ≠ r.aBase := fun h => hci (by rw [h]; simp [regNames, scalarNames])
  have hcB : ci ≠ r.bBase := fun h => hci (by rw [h]; simp [regNames, scalarNames])
  have hDB : D < B := by omega
  have hlA : ∀ e, VarsIn l e → NoVar r.aBase e := fun e he =>
    noVar_of_varsIn (fun h => (hl _ h).1 (by simp [regNames, scalarNames])) e he
  have hlB : ∀ e, VarsIn l e → NoVar r.bBase e := fun e he =>
    noVar_of_varsIn (fun h => (hl _ h).1 (by simp [regNames, scalarNames])) e he
  have toL : ∀ τ : Env, (∀ x, x ∉ regNames r → x ≠ ci → τ.vars x = σ.vars x) →
      ∀ x ∈ l, τ.vars x = σ.vars x := fun τ h x hx => h x (hl x hx).1 (hl x hx).2
  let I : Env → Prop := fun τ =>
    Slots F r q.WS Sn B τ ∧ τ.vars ci ≤ D ∧
    (∀ x, x ∉ regNames r → x ≠ ci → τ.vars x = σ.vars x) ∧
    (∀ k < D, val F r q.WS τ (dv + k) =
      if k < τ.vars ci then - val F r q.WS σ (sv + k) else val F r q.WS σ (dv + k)) ∧
    (∀ s < Sn, (s < dv ∨ dv + D ≤ s) → val F r q.WS τ s = val F r q.WS σ s) ∧
    (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧ τ.out = σ.out
  have hI0 : I (σ.setVar ci 0) := by
    refine ⟨Slots.setVar F r hS hci hciW 0, by simp, ?_, ?_, ?_, fun _ _ _ => rfl, rfl, rfl⟩
    · intro x _ hxc; simp only [vars_setVar, if_neg hxc]
    · intro k _
      simp only [vars_setVar, if_true, Nat.not_lt_zero, if_false]
      exact val_setVar F r hciW σ 0 _
    · intro s _ _; exact val_setVar F r hciW σ 0 s
  have hcond : ∀ τ, I τ →
      (Cond.lt (.var ci) (.lit D)).evalB B τ = some (decide (τ.vars ci < D)) := fun τ hτ =>
    evalB_condLt (evalB_var (by have := hτ.2.1; omega)) (evalB_lit hDB)
  have hdef : ∀ τ, I τ → ∃ v, (Cond.lt (.var ci) (.lit D)).evalB B τ = some v :=
    fun τ hτ => ⟨_, hcond τ hτ⟩
  have hstep : ∀ τ, I τ → (Cond.lt (.var ci) (.lit D)).evalB B τ = some true →
      ∃ τ', Run B (negBody M q ci Src C) τ τ' (negStep M Src C) ∧ I τ' ∧
        D - τ'.vars ci < D - τ.vars ci := by
    intro τ hτ hc
    rw [hcond τ hτ] at hc
    simp only [Option.some.injEq, decide_eq_true_eq] at hc
    obtain ⟨hSτ, hjle, hfix, hdst, hfr, harr, hinp, hout⟩ := hτ
    have hDτ : C.evalB B τ = some dv := by
      rw [evalB_congr_varsIn (toL τ hfix) C hdp]; exact hdv
    have hSτv : Src.evalB B τ = some sv := by
      rw [evalB_congr_varsIn (toL τ hfix) Src hsp]; exact hsv
    obtain ⟨τ1, hr1, hv1, hc1⟩ := slot_call F r M.neg_spec hSτ (plus Src (.var ci))
      (plus Src (.var ci)) (plus C (.var ci)) (evalB_plus_var hSτv rfl (by omega))
      (evalB_plus_var hSτv rfl (by omega)) (evalB_plus_var hDτ rfl (by omega))
      ⟨hlA Src hsp, hcA⟩ ⟨hlA C hdp, hcA⟩ ⟨hlB C hdp, hcB⟩ (by omega) (by omega) (by omega)
      (by omega) (by omega)
    have hj1 : τ1.vars ci = τ.vars ci := call_regs_all hc1 ci hci
    have hinc : (plus (.var ci) (.lit 1)).evalB B τ1 = some (τ.vars ci + 1) := by
      unfold plus
      exact evalB_bin (by rw [← hj1]; exact evalB_var (by rw [hj1]; omega)) (evalB_lit (by omega))
        (by change τ.vars ci + 1 < B; omega)
    refine ⟨τ1.setVar ci (τ.vars ci + 1), ?_, ⟨Slots.setVar F r hc1.slots hci hciW _, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · refine (hr1.seq (Run.assign hinc)).mono ?_
      have e1 : (plus Src (Expr.var ci)).size = Src.size + 2 := rfl
      have e2 : (plus C (Expr.var ci)).size = C.size + 2 := rfl
      have e3 : (plus (Expr.var ci) (Expr.lit 1)).size = 3 := rfl
      rw [e1, e2, e3]; unfold negStep; omega
    · simp only [vars_setVar, if_true]; omega
    · intro x hx hxc
      simp only [vars_setVar, if_neg hxc]
      rw [call_regs_all hc1 x hx]; exact hfix x hx hxc
    · intro m hm
      rw [val_setVar F r hciW]
      simp only [vars_setVar, if_true]
      by_cases hmk : m = τ.vars ci
      · rw [hmk, if_pos (Nat.lt_succ_self _), hv1, hfr _ (by omega) (Or.inl (by omega))]
      · rw [call_val hc1 (by omega) (by omega : dv + m ≠ dv + τ.vars ci), hdst m hm]
        by_cases hlt : m < τ.vars ci
        · rw [if_pos hlt, if_pos (by omega)]
        · rw [if_neg hlt, if_neg (by omega)]
    · intro s hs hout'
      have hne : s ≠ dv + τ.vars ci := by rcases hout' with h | h <;> omega
      rw [val_setVar F r hciW, call_val hc1 hs hne]
      exact hfr s hs hout'
    · intro a h1 h2
      simp only [arrs_setVar]; rw [hc1.arrays a h1 h2]; exact harr a h1 h2
    · simp only [inp_setVar]; rw [hc1.inp]; exact hinp
    · simp only [out_setVar]; rw [hc1.out]; exact hout
    · simp only [vars_setVar, if_true]; omega
  obtain ⟨τf, hrf, hIf, hcf⟩ := Run.while_count I (fun τ => D - τ.vars ci)
    (negStep M Src C) hdef hstep hI0
  have hcf' := hcf
  rw [hcond τf hIf] at hcf'
  obtain ⟨hSf, hjf, hfixf, hdstf, hfrf, harrf, hinpf, houtf⟩ := hIf
  have hjeq : τf.vars ci = D := by
    simp only [Option.some.injEq, decide_eq_false_iff_not, not_lt] at hcf'
    omega
  refine ⟨τf, ?_, hSf, ?_, hfrf, hfixf, harrf, hinpf, houtf⟩
  · refine ((Run.assign (x := ci) (evalB_lit (σ := σ) (by omega : 0 < B))).seq hrf).mono ?_
    simp only [vars_setVar, if_true, Nat.sub_zero]
    have e1 : (Expr.lit 0).size = 1 := rfl
    have e2 : (Cond.lt (Expr.var ci) (Expr.lit D)).size = 3 := rfl
    rw [e1, e2]; unfold negLoadCost; ring_nf; try omega
  · intro k hk; rw [hdstf k hk, if_pos (by omega)]

/-! ## Coefficients, Frobenius residue, Frobenius row -/

theorem lowCoefficients_getElem (D R : ℕ) {nC : ℕ} (c : Vector K nC) {j : ℕ} (hj : j < D) :
    (lowCoefficients D R c).1[j] = - vget c (R + j) := by
  simp [lowCoefficients, countedOfFn_fst]

/-- Load `-c_{R+j}`, compute `X^Q mod m` (verified `frobCom`), write the Frobenius row. -/
def frobRowFullCom (M : FieldMacros F r) (q : RNames) (fn : FNames) (qr : String)
    (Src C Xv A S X1 X2 O T1 T2 : Expr) {n : ℕ} (Bdeg D : ℕ) (i : Fin n) : Com :=
  .seq (negLoadCom M q fn.ci Src C D)
    (.seq (frobCom M q fn qr C Xv A S X1 X2 D) (frobRowCom M q fn.ci A O T1 T2 Bdeg D i))

def frobRowFullCost (M : FieldMacros F r) (Src C Xv A S X1 X2 O T1 T2 : Expr) (n Bdeg D sz : ℕ) :
    ℕ :=
  negLoadCost M Src C D + (frobCost M C Xv A S X1 X2 D sz + frobRowCost M A O T1 T2 n Bdeg)

/-- **The Frobenius row from the certificate coefficients.** -/
theorem frobRowFull_run (M : FieldMacros F r) (q : RNames) (hq : q.Valid r) (fn : FNames)
    (hfn : fn.Valid r q) (qr : String)
    (hqr : qr ∉ regNames r ∧ qr ≠ q.j ∧ qr ≠ q.N ∧ qr ∉ fn.list) (l : List String)
    (hl : ∀ x ∈ l, x ∉ regNames r ∧ x ≠ q.j ∧ x ≠ q.N ∧ x ∉ fn.list)
    (Src C Xv A S X1 X2 O T1 T2 : Expr) (hSrc : VarsIn l Src) (hC : VarsIn l C)
    (hXv : VarsIn l Xv) (hA : VarsIn l A) (hSe : VarsIn l S) (hX1 : VarsIn l X1)
    (hX2 : VarsIn l X2) (hO : VarsIn l O) (hT1 : VarsIn l T1) (hT2 : VarsIn l T2)
    {n : ℕ} (Bdeg D R : ℕ) (i : Fin n) {nC : ℕ} (c : Vector K nC)
    {Bw Sn sv cv xv av s0 x1 x2 ov t1 t2 : ℕ} {σ : Env} (hS : Slots F r q.WS Sn Bw σ)
    (esv : Src.evalB Bw σ = some sv) (ecv : C.evalB Bw σ = some cv)
    (exv : Xv.evalB Bw σ = some xv) (eav : A.evalB Bw σ = some av)
    (es0 : S.evalB Bw σ = some s0) (ex1 : X1.evalB Bw σ = some x1)
    (ex2 : X2.evalB Bw σ = some x2) (eov : O.evalB Bw σ = some ov)
    (et1 : T1.evalB Bw σ = some t1) (et2 : T2.evalB Bw σ = some t2)
    (hz : val F r q.WS σ 0 = 0) (hD : 1 ≤ D)
    (hcoef : ∀ j < D, val F r q.WS σ (sv + j) = vget c (R + j))
    {Q : ℕ} (hQ : σ.vars qr = Q) (hQB : Q < Bw)
    (hsc : sv + D ≤ cv) (h5 : 5 ≤ cv) (hcx : cv + D ≤ xv) (hxa : xv + D ≤ av)
    (has : av + D ≤ s0) (hs1 : s0 + D ≤ x1) (h12 : x1 + D ≤ x2) (h2o : x2 + D ≤ ov)
    (ht1 : 1 ≤ t1) (ht12 : t1 < t2) (ht2 : t2 < ov)
    (hfit : ov + (boundedExponents n Bdeg).length ≤ Sn) :
    ∃ τ, Run Bw (frobRowFullCom M q fn qr Src C Xv A S X1 X2 O T1 T2 Bdeg D i) σ τ
        (frobRowFullCost M Src C Xv A S X1 X2 O T1 T2 n Bdeg D (Nat.size Q)) ∧
      Slots F r q.WS Sn Bw τ ∧
      (∀ a (ha : a < (boundedExponents n Bdeg).length),
        val F r q.WS τ (ov + a) =
          read (frobeniusRow Bdeg D i (frobeniusResidue (lowCoefficients D R c).1 Q).1) ⟨a, ha⟩) ∧
      (∀ s < Sn, s ≠ 1 → s ≠ 2 → s ≠ 3 → s ≠ 4 → s ≠ t1 → s ≠ t2 →
        (s < cv ∨ ov + (boundedExponents n Bdeg).length ≤ s) →
        val F r q.WS τ s = val F r q.WS σ s) ∧
      val F r q.WS τ 0 = 0 ∧
      (∀ x, x ∉ regNames r → x ≠ q.j → x ≠ q.N → x ∉ fn.list → τ.vars x = σ.vars x) ∧
      (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧
      τ.out = σ.out := by
  have hSB := hS.slots_word
  have hciL : fn.ci ∈ fn.list := fn.mem 2 (by omega)
  have hciS : fn.ci ∉ regNames r := hfn.reg _ hciL
  have hciW : fn.ci ≠ q.WS := hfn.ws _ hciL
  have hlc : ∀ x ∈ l, x ∉ regNames r ∧ x ≠ fn.ci :=
    fun x hx => ⟨(hl x hx).1, fun e => (hl x hx).2.2.2 (e ▸ hciL)⟩
  -- 1. the coefficients
  obtain ⟨τ1, r1, hS1, hv1, hk1, hfix1, harr1, hinp1, hout1⟩ :=
    negLoad_run M q fn.ci l hciS hciW hlc Src C hSrc hC D hS esv ecv hsc (by omega)
  have hev1 : ∀ (E : Expr) (v : ℕ), VarsIn l E → E.evalB Bw σ = some v → E.evalB Bw τ1 = some v :=
    fun E v hE h => by
      rw [evalB_congr_varsIn (fun x hx => hfix1 x (hlc x hx).1 (hlc x hx).2) E hE]; exact h
  have hcs : SlotVec (val F r q.WS τ1) cv (lowCoefficients D R c).1 := by
    intro j hj
    rw [hv1 j hj, hcoef j hj, lowCoefficients_getElem D R c hj]
  have hz1 : val F r q.WS τ1 0 = 0 := by rw [hk1 0 (by omega) (Or.inl (by omega))]; exact hz
  have hQ1 : τ1.vars qr = Q := by
    rw [hfix1 qr hqr.1 (fun e => hqr.2.2.2 (e ▸ hciL))]; exact hQ
  -- 2. the Frobenius residue
  obtain ⟨τ2, r2, hS2, hres2, hk2, hfix2, harr2, hinp2, hout2⟩ :=
    frob_run M q hq fn hfn qr hqr l hl C Xv A S X1 X2 hC hXv hA hSe hX1 hX2 hS1
      (hev1 C cv hC ecv) (hev1 Xv xv hXv exv) (hev1 A av hA eav) (hev1 S s0 hSe es0)
      (hev1 X1 x1 hX1 ex1) (hev1 X2 x2 hX2 ex2) hD hz1 h5 hcx hxa has hs1 h12 (by omega)
      hQ1 hQB (lowCoefficients D R c).1 hcs
  have hfix12 : ∀ x, x ∉ regNames r → x ≠ q.j → x ≠ q.N → x ∉ fn.list →
      τ2.vars x = σ.vars x := fun x hx hj hN hf =>
    (hfix2 x hx hj hN hf).trans (hfix1 x hx (fun e => hf (e ▸ hciL)))
  have hev2 : ∀ (E : Expr) (v : ℕ), VarsIn l E → E.evalB Bw σ = some v → E.evalB Bw τ2 = some v :=
    fun E v hE h => by
      rw [evalB_congr_varsIn (fun x hx => hfix12 x (hl x hx).1 (hl x hx).2.1 (hl x hx).2.2.1
        (hl x hx).2.2.2) E hE]; exact h
  have hz2 : val F r q.WS τ2 0 = 0 := by
    rw [hk2 0 (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
    exact hz1
  -- 3. the row
  obtain ⟨τ3, r3, hS3, hrow, hk3, hz3, hfix3, harr3, hinp3, hout3⟩ :=
    frobRow_run M q fn.ci l hciS hciW hlc A O T1 T2 hA hO hT1 hT2 Bdeg D i
      (frobeniusResidue (lowCoefficients D R c).1 Q).1 hS2 (hev2 A av hA eav) (hev2 O ov hO eov)
      (hev2 T1 t1 hT1 et1) (hev2 T2 t2 hT2 et2) hz2 hres2 (by omega) ht1 ht12 ht2 hfit
  refine ⟨τ3, (r1.seq (r2.seq r3)).mono le_rfl, hS3, hrow, ?_, hz3, ?_, ?_, ?_, ?_⟩
  · intro s hs h1 h2 h3 h4 hst1 hst2 hso
    have hk : val F r q.WS τ2 s = val F r q.WS σ s := by
      rcases hso with h | h
      · rw [hk2 s hs h1 h2 h3 h4 (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega)), hk1 s hs (Or.inl h)]
      · rw [hk2 s hs h1 h2 h3 h4 (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
          (Or.inr (by omega)) (Or.inr (by omega)), hk1 s hs (Or.inr (by omega))]
    have hso' : s < ov ∨ ov + (boundedExponents n Bdeg).length ≤ s := by
      rcases hso with h | h
      · exact Or.inl (by omega)
      · exact Or.inr h
    rw [hk3 s hs hso' hst1 hst2, hk]
  · intro x hx hj hN hf
    rw [hfix3 x hx (fun e => hf (e ▸ hciL)), hfix12 x hx hj hN hf]
  · intro a h1 h2; rw [harr3 a h1 h2, harr2 a h1 h2, harr1 a h1 h2]
  · rw [hinp3, hinp2, hinp1]
  · rw [hout3, hout2, hout1]

/-- The row of the audited item-9 step is the Frobenius row of the eliminant coefficients. -/
theorem coordinateStep_row {n : ℕ} (Q d : ℕ) (vs : List (DenseInput n d K)) (i : Fin n) :
    (coordinateStep Q d vs i).2.1 =
      frobeniusRow (frobeniusDegree n d) (eliminantDegree n d) i
        (frobeniusResidue (eliminantCoefficients d vs i) Q).1 := rfl

end Mathproof.Problem18ClaudeIMPFrobRow20261001
end

-- Module 829/1686: Mathproof.Meta.Problem18Claude.Problem18FixedComponentTest20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
/-!
# Item 6, part 3: rational parameters are exactly the Frobenius-fixed components

For a system over a finite field `K` with algebraically closed algebraic extension `L`, some
canonical component parameter is `K`-rational if and only if some geometric component is
individually fixed by the Frobenius coefficient automorphism.
-/

namespace Mathproof.Problem18FixedComponentTest20261001

open MvPolynomial
open Mathproof.Problem18DenseMonomialEnumeration20260930
open Mathproof.Problem18PolynomialCompression20261001
open Mathproof.Problem18ProjectionDegree20261001
open Mathproof.Problem18ComponentParameters20261001
open Mathproof.Problem18ComponentParametersGeom20261001
open Mathproof.Problem18FrobeniusComponentCollision20260930

section Frobenius

variable {K : Type*} [Field K] [Fintype K]
variable {L : Type*} [Field L] [Algebra K L] [IsAlgClosed L] [Algebra.IsAlgebraic K L]

theorem coefficientAutomorphism_boxPoly (g : L ≃ₐ[K] L) (n E : ℕ) (v : Fin (boxSize n E) → L) :
    coefficientAutomorphism g (boxPoly n E v) = boxPoly n E (fun j => g (v j)) := by
  rw [coefficientAutomorphism, MvPolynomial.mapEquiv_apply]
  exact boxPoly_map (g : L →+* L) n E v

/-- The geometric ideal of a `K`-system of box polynomials is spanned by the lifted rows. -/
theorem geometricIdeal_rowSys {s : ℕ} (n d : ℕ) (F : Fin s → Fin (boxSize n d) → K) :
    geometricIdeal (L := L) (Set.range fun r => boxPoly n d (F r)) =
      Ideal.span (rowSys n d (fun r j => algebraMap K L (F r j)) :
        Set (MvPolynomial (Fin n) L)) := by
  rw [geometricIdeal, coe_rowSys]
  congr 1
  ext f
  simp only [Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
    exact ⟨r, (boxPoly_map (algebraMap K L) n d (F r)).symm⟩
  · rintro ⟨r, rfl⟩
    exact ⟨_, ⟨r, rfl⟩, boxPoly_map (algebraMap K L) n d (F r)⟩

/-- **Rational parameters ⟺ fixed components.** -/
theorem rational_param_iff_fixed {s : ℕ} (n d : ℕ) (F : Fin s → Fin (boxSize n d) → K)
    (hF : ∀ r, (boxPoly n d (fun j => algebraMap K L (F r j))).totalDegree ≤ d) :
    (∃ (k : ℕ) (S : Fin k → Fin (boxSize n (cpE n d)))
        (U : Fin k → Fin (boxSize n (cpE n d)) → K),
        IsP n d (fun r j => algebraMap K L (F r j)) S (fun i j => algebraMap K L (U i j))) ↔
      ∃ P ∈ (geometricIdeal (L := L) (Set.range fun r => boxPoly n d (F r))).minimalPrimes,
        P.comap (coefficientAutomorphism (FiniteField.frobeniusAlgEquivOfAlgebraic K L)) = P := by
  set σ := coefficientAutomorphism (N := n) (FiniteField.frobeniusAlgEquivOfAlgebraic K L) with hσ
  rw [geometricIdeal_rowSys]
  constructor
  · rintro ⟨k, S, U, hU⟩
    refine ⟨_, isParam_component n d _ S _ hU, ?_⟩
    rw [Ideal.comap_radical]
    congr 1
    rw [coe_rowSys]
    apply span_comap_fixed
    rintro _ ⟨i, rfl⟩
    rw [hσ, coefficientAutomorphism_boxPoly]
    congr 1
    funext j
    exact (FiniteField.frobeniusAlgEquivOfAlgebraic K L).commutes (U i j)
  · rintro ⟨P, hP, hfix⟩
    obtain ⟨k, S, U, hU, -, hUP, hred⟩ := component_param n d _ hF P hP
    have hσP : ∀ f, σ f ∈ P ↔ f ∈ P := by
      intro f
      conv_rhs => rw [← hfix]
      rfl
    have hfixU : ∀ i j, (FiniteField.frobeniusAlgEquivOfAlgebraic K L) (U i j) = U i j := by
      intro i j
      have hmem : boxPoly n (cpE n d)
          (fun t => (FiniteField.frobeniusAlgEquivOfAlgebraic K L) (U i t)) ∈ P := by
        rw [← coefficientAutomorphism_boxPoly, ← hσ, hσP]
        exact hUP i
      rw [hred _ hmem j]
      have hS : ∀ t, (FiniteField.frobeniusAlgEquivOfAlgebraic K L) (U i (S t)) =
          if i = t then 1 else 0 := by
        intro t
        rw [hU.1 i t]
        split_ifs <;> simp
      simp only [hS, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have hrat : ∀ i j, ∃ c : K, algebraMap K L c = U i j := by
      intro i j
      apply Mathproof.Problem18ZeroDimFixedComponent20261001.pow_card_fixed_mem_range
      have := hfixU i j
      rwa [FiniteField.coe_frobeniusAlgEquivOfAlgebraic] at this
    choose UK hUK using hrat
    refine ⟨k, S, UK, ?_⟩
    have hfun : (fun i j => algebraMap K L (UK i j)) = U := by
      funext i j
      exact hUK i j
    rw [hfun]
    exact hU

end Frobenius

/-! ### Clause systems -/

section Clauses

open Mathproof.Problem18BoundedEncoding20260930
open Mathproof.Problem18SpecializationSafeElimination20261001
open Mathproof.Problem18QuantifierElimination20261001
open Mathproof.Problem18QuantifiedFormulaElimination20261001

theorem interpret_map {σ F G : Type*} [Field F] [Field G] (g : F →+* G) (x : σ → F)
    (p : PolyExpr σ ℤ) :
    interpret (Int.castRingHom G) (fun i => g (x i)) p = g (interpret (Int.castRingHom F) x p) := by
  induction p with
  | const c => simp [interpret]
  | var i => simp [interpret]
  | add a b ha hb => simp [interpret, ha, hb]
  | mul a b ha hb => simp [interpret, ha, hb]

theorem clauseHolds_map {σ F G : Type*} [Field F] [Field G] (g : F →+* G) (x : σ → F)
    (c : Clause σ ℤ) :
    clauseHolds (Int.castRingHom G) (fun i => g (x i)) c ↔ clauseHolds (Int.castRingHom F) x c := by
  simp only [clauseHolds, literalHolds, interpret_map]
  refine forall₂_congr fun l _ => ?_
  split_ifs
  · exact map_eq_zero_iff g g.injective
  · exact not_congr (map_eq_zero_iff g g.injective)

theorem degree_reindex {σ τ : Type*} (u : σ → τ) (p : PolyExpr σ ℤ) :
    (reindex u p).degree = p.degree := by
  induction p with
  | const c => rfl
  | var i => rfl
  | add a b ha hb => simp [reindex, PolyExpr.degree, ha, hb]
  | mul a b ha hb => simp [reindex, PolyExpr.degree, ha, hb]

/-- Splitting the template variables into data and unknowns, the inverse variable last. -/
def splitVar {c0 m : ℕ} : Fin (c0 + m) ⊕ Unit → Fin c0 ⊕ Fin (m + 1)
  | .inl i => Fin.addCases (fun a => .inl a) (fun b => .inr (Fin.castSucc b)) i
  | .inr _ => .inr (Fin.last m)

/-- The closed polynomial system of a clause. -/
def sysExprs {c0 m : ℕ} (c : Clause (Fin (c0 + m)) ℤ) : List (PolyExpr (Fin c0 ⊕ Fin (m + 1)) ℤ) :=
  (equationExpressions c).map (reindex splitVar)

/-- Its degree. -/
def clauseDeg {c0 m : ℕ} (c : Clause (Fin (c0 + m)) ℤ) : ℕ := maxDegree (equationExpressions c)

theorem sysExprs_degree {c0 m : ℕ} (c : Clause (Fin (c0 + m)) ℤ) :
    ∀ p ∈ sysExprs c, p.degree ≤ clauseDeg c := by
  intro p hp
  simp only [sysExprs, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  rw [degree_reindex]
  exact degree_le_maxDegree _ q hq

theorem elim_splitVar {F : Type*} {c0 m : ℕ} (x : Fin c0 → F) (y : Fin (m + 1) → F) :
    (fun i => Sum.elim x y (splitVar i)) =
      Sum.elim (Fin.append x (Fin.init y)) (fun _ : Unit => y (Fin.last m)) := by
  funext i
  rcases i with i | u
  · induction i using Fin.addCases with
    | left a => simp [splitVar, Fin.append_left]
    | right b => simp [splitVar, Fin.append_right, Fin.init]
  · rfl

/-- The closed system vanishes exactly at (clause solution, inverse of the inequation product). -/
theorem sysExprs_zero_iff {F : Type*} [Field F] {c0 m : ℕ} (c : Clause (Fin (c0 + m)) ℤ)
    (x : Fin c0 → F) (y : Fin (m + 1) → F) :
    (∀ p ∈ sysExprs c, interpret (Int.castRingHom F) (Sum.elim x y) p = 0) ↔
      clauseHolds (Int.castRingHom F) (Fin.append x (Fin.init y)) c ∧
      y (Fin.last m) * interpret (Int.castRingHom F) (Fin.append x (Fin.init y))
        (exprProduct (nonzeroExpressions c)) = 1 := by
  have h := equationExpressions_correct (Int.castRingHom F) (Fin.append x (Fin.init y))
    (y (Fin.last m)) c
  rw [clauseHolds_product]
  constructor
  · intro hall
    have hall' : ∀ p ∈ equationExpressions c, interpret (Int.castRingHom F)
        (Sum.elim (Fin.append x (Fin.init y)) fun _ => y (Fin.last m)) p = 0 := by
      intro p hp
      have := hall _ (List.mem_map_of_mem (f := reindex splitVar) hp)
      rwa [interpret_reindex, Function.comp_def, elim_splitVar] at this
    obtain ⟨hz, hprod⟩ := h.mp hall'
    refine ⟨⟨hz, ?_⟩, hprod⟩
    intro h0
    rw [h0, mul_zero] at hprod
    exact zero_ne_one hprod
  · rintro ⟨⟨hz, _⟩, hprod⟩ p hp
    simp only [sysExprs, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    rw [interpret_reindex, Function.comp_def, elim_splitVar]
    exact h.mpr ⟨hz, hprod⟩ q hq

theorem exists_sys_zero_iff {F : Type*} [Field F] {c0 m : ℕ} (c : Clause (Fin (c0 + m)) ℤ)
    (x : Fin c0 → F) :
    (∃ y : Fin (m + 1) → F, ∀ p ∈ sysExprs c, interpret (Int.castRingHom F) (Sum.elim x y) p = 0) ↔
      ∃ u : Fin m → F, clauseHolds (Int.castRingHom F) (Fin.append x u) c := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨Fin.init y, ((sysExprs_zero_iff c x y).mp hy).1⟩
  · rintro ⟨u, hu⟩
    have hne := ((clauseHolds_product _ _ c).mp hu).2
    refine ⟨Fin.snoc u (interpret (Int.castRingHom F) (Fin.append x u)
      (exprProduct (nonzeroExpressions c)))⁻¹, ?_⟩
    rw [sysExprs_zero_iff]
    simp only [Fin.init_snoc, Fin.snoc_last]
    exact ⟨hu, inv_mul_cancel₀ hne⟩

end Clauses

/-! ### Running one clause -/

section ClauseRun

open Mathproof.Problem18BoundedEncoding20260930
open Mathproof.Problem18SpecializationSafeElimination20261001
open Mathproof.Problem18QuantifierElimination20261001
open Mathproof.Problem18QuantifiedFormulaElimination20261001
open Mathproof.Problem18ExpressionCoefficientBackend20261001
open Mathproof.Problem18FiniteParameterDecision20261001
open Mathproof.Problem18MacaulayAlgorithm20260930
open Mathproof.LibraryBridges.Claude.GroebnerNormalForms_20260908 (generatedIdeal)

variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]

/-- Dense rows of the clause system at data `a`, with their evaluation counts. -/
def clauseRows {c0 m : ℕ} (c : Clause (Fin (c0 + m)) ℤ) (a : Fin c0 → K) :
    List (DenseInput (m + 1) (clauseDeg c) K × ℕ) :=
  (sysExprs c).map fun p => evaluateTemplate (Int.castRingHom K) a p (clauseDeg c)

/-- Decide whether the clause has a rational solution. -/
def clauseRun {c0 m : ℕ} (c : Clause (Fin (c0 + m)) ℤ) (a : Fin c0 → K) : Bool × ℕ :=
  let evs := clauseRows c a
  let r := finiteRationalDecide (Fintype.card K) (clauseDeg c) (evs.map Prod.fst)
  (r.1, (evs.map Prod.snd).sum + r.2)

/-- The polynomials represented by those rows. -/
noncomputable def clausePolys {c0 m : ℕ} (c : Clause (Fin (c0 + m)) ℤ) (a : Fin c0 → K) :
    List (MvPolynomial (Fin (m + 1)) K) :=
  (sysExprs c).map fun p => sparsePolynomial (Int.castRingHom K) a (expand id p)

theorem clauseRows_valid {c0 m : ℕ} (c : Clause (Fin (c0 + m)) ℤ) (a : Fin c0 → K) :
    List.Forall₂ (ValidDenseInput (clauseDeg c)) ((clauseRows c a).map Prod.fst)
      (clausePolys c a) := by
  simp only [clauseRows, clausePolys, List.map_map, List.forall₂_map_left_iff,
    List.forall₂_map_right_iff, Function.comp_apply, List.forall₂_same]
  intro p hp
  exact evaluateTemplate_valid _ _ _ _ fun b hb =>
    (expand_bound id p b hb).trans (sysExprs_degree c p hp)

theorem eval_clausePoly {c0 m : ℕ} (a : Fin c0 → K) (p : PolyExpr (Fin c0 ⊕ Fin (m + 1)) ℤ)
    (y : Fin (m + 1) → K) :
    eval y (sparsePolynomial (Int.castRingHom K) a (expand id p)) =
      interpret (Int.castRingHom K) (Sum.elim a y) p := by
  rw [expand_eval]
  rfl

theorem map_sparsePolynomial {L : Type*} [Field L] (g : K →+* L) {σ : Type*} {N : ℕ}
    (a : σ → K) (s : Sparse N σ ℤ) :
    MvPolynomial.map g (sparsePolynomial (Int.castRingHom K) a s) =
      sparsePolynomial (Int.castRingHom L) (fun i => g (a i)) s := by
  simp only [sparsePolynomial, map_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro b _
  simp only [Function.comp_apply, map_monomial, interpret_map]

theorem aeval_clausePoly {L : Type*} [Field L] [Algebra K L] {c0 m : ℕ} (a : Fin c0 → K)
    (p : PolyExpr (Fin c0 ⊕ Fin (m + 1)) ℤ) (z : Fin (m + 1) → L) :
    aeval z (sparsePolynomial (Int.castRingHom K) a (expand id p)) =
      interpret (Int.castRingHom L) (Sum.elim (fun i => algebraMap K L (a i)) z) p := by
  rw [MvPolynomial.aeval_def, ← MvPolynomial.eval_map, map_sparsePolynomial, expand_eval]
  rfl

/-- **Finiteness of the clause locus** from finiteness of the template's geometric locus. -/
theorem clause_locus_finite {L : Type*} [Field L] [Algebra K L] [IsAlgClosed L]
    {c0 m : ℕ} (φ : Formula ℤ (c0 + m)) (c : Clause (Fin (c0 + m)) ℤ) (hc : c ∈ clauses (qe φ))
    (a : Fin c0 → K)
    (hB : {u : Fin m → L | φ.Holds (Int.castRingHom L)
      (Fin.append (fun i => algebraMap K L (a i)) u)}.Finite) :
    (zeroLocus L (generatedIdeal ((clausePolys c a).toFinset :
      Set (MvPolynomial (Fin (m + 1)) K)))).Finite := by
  classical
  set aL : Fin c0 → L := fun i => algebraMap K L (a i) with haL
  refine (hB.image fun u => Fin.snoc u (interpret (Int.castRingHom L) (Fin.append aL u)
    (exprProduct (nonzeroExpressions c)))⁻¹).subset ?_
  intro z hz
  rw [mem_zeroLocus_iff] at hz
  have hsys : ∀ p ∈ sysExprs c, interpret (Int.castRingHom L) (Sum.elim aL z) p = 0 := by
    intro p hp
    rw [← aeval_clausePoly]
    apply hz
    apply Ideal.subset_span
    simp only [Finset.mem_coe, List.mem_toFinset, clausePolys, List.mem_map]
    exact ⟨p, hp, rfl⟩
  obtain ⟨hcl, hprod⟩ := (sysExprs_zero_iff c aL z).mp hsys
  refine ⟨Fin.init z, ?_, ?_⟩
  · show φ.Holds (Int.castRingHom L) (Fin.append aL (Fin.init z))
    rw [← qe_correct, ← clauses_correct]
    exact ⟨c, hc, hcl⟩
  · simp only
    rw [← eq_inv_of_mul_eq_one_left hprod]
    exact Fin.snoc_init_self z

/-- **Clause decision.** -/
theorem clauseRun_correct {L : Type*} [Field L] [Algebra K L] [IsAlgClosed L]
    [Algebra.IsAlgebraic K L] {c0 m : ℕ} (c : Clause (Fin (c0 + m)) ℤ) (a : Fin c0 → K)
    (hfin : (zeroLocus L (generatedIdeal ((clausePolys c a).toFinset :
      Set (MvPolynomial (Fin (m + 1)) K)))).Finite) :
    (clauseRun c a).1 = true ↔ ∃ u : Fin m → K, clauseHolds (Int.castRingHom K) (Fin.append a u) c := by
  show (finiteRationalDecide (Fintype.card K) (clauseDeg c)
    ((clauseRows c a).map Prod.fst)).1 = true ↔ _
  rw [finiteRationalDecide_correct (L := L) _ _ rfl _ _ (clauseRows_valid c a) hfin,
    ← exists_sys_zero_iff]
  refine exists_congr fun y => ?_
  simp only [clausePolys, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    eval_clausePoly]

theorem clauseRun_cost {c0 m : ℕ} (c : Clause (Fin (c0 + m)) ℤ) (a : Fin c0 → K) :
    (clauseRun c a).2 ≤ ((sysExprs c).map fun p => templateCost p (clauseDeg c)).sum +
      decisionConstant (m + 1) (clauseDeg c) (sysExprs c).length *
        (Nat.size (Fintype.card K) + 1) := by
  show ((clauseRows c a).map Prod.snd).sum + (finiteRationalDecide (Fintype.card K) (clauseDeg c)
    ((clauseRows c a).map Prod.fst)).2 ≤ _
  have h1 : ((clauseRows c a).map Prod.snd).sum =
      ((sysExprs c).map fun p => templateCost p (clauseDeg c)).sum := by
    simp only [clauseRows, List.map_map, Function.comp_def, evaluateTemplate_cost]
  rw [h1]
  refine Nat.add_le_add_left (finiteRationalDecide_cost_card _ _ _ ?_) _
  simp [clauseRows]

end ClauseRun

/-! ### The fixed-component test -/

section FixedTest

open Mathproof.Problem18BoundedEncoding20260930
open Mathproof.Problem18SpecializationSafeElimination20261001
open Mathproof.Problem18QuantifierElimination20261001
open Mathproof.Problem18QuantifiedFormulaElimination20261001
open Mathproof.Problem18ExpressionCoefficientBackend20261001
open Mathproof.Problem18FiniteParameterDecision20261001
open Mathproof.Problem18MacaulayAlgorithm20260930
open Problem18ArrayElimination20260929 Problem18Elimination20260929

/-- All functions `Fin k → Fin c`, as an explicit list. -/
def allFuns (c : ℕ) : (k : ℕ) → List (Fin k → Fin c)
  | 0 => [Fin.elim0]
  | k+1 => (allFuns c k).flatMap fun f => (List.finRange c).map fun a => Fin.cons a f

theorem mem_allFuns (c : ℕ) : ∀ (k : ℕ) (f : Fin k → Fin c), f ∈ allFuns c k := by
  intro k
  induction k with
  | zero =>
    intro f
    simp only [allFuns, List.mem_singleton]
    funext i
    exact i.elim0
  | succ k ih =>
    intro f
    simp only [allFuns, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
    exact ⟨Fin.tail f, ih _, f 0, Fin.cons_self_tail f⟩

/-- All pivot lists of length at most `c`. -/
def patterns (c : ℕ) : List (Σ k : ℕ, Fin k → Fin c) :=
  (List.range (c + 1)).flatMap fun k => (allFuns c k).map fun S => ⟨k, S⟩

theorem mem_patterns {c k : ℕ} (S : Fin k → Fin c) (hk : k ≤ c) :
    (⟨k, S⟩ : Σ k : ℕ, Fin k → Fin c) ∈ patterns c := by
  simp only [patterns, List.mem_flatMap, List.mem_range, List.mem_map]
  exact ⟨k, by omega, S, mem_allFuns c k S, rfl⟩

/-- The parameter template of a pattern for systems of degree `d` with `boxSize n d` rows. -/
@[irreducible]
def template (n d : ℕ) (pat : Σ k : ℕ, Fin k → Fin (boxSize n (cpE n d))) :
    Formula ℤ (boxSize n d * boxSize n d + pat.1 * boxSize n (cpE n d)) :=
  psi n d (cpE n d) (cpT n d) (cpD n d) (boxSize n d) pat.2

/-- Flatten a coefficient matrix. -/
def flatData {L : Type*} {s c : ℕ} (F : Fin s → Fin c → L) : Fin (s * c) → L :=
  fun t => F (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2

theorem unflat_flatData {L : Type*} {s c : ℕ} (F : Fin s → Fin c → L) : unflat (flatData F) = F := by
  funext r j
  simp only [unflat, flatData, Equiv.symm_apply_apply]

theorem unflat_injective {L : Type*} {s c : ℕ} : Function.Injective (unflat : (Fin (s * c) → L) → _) := by
  intro u v h
  funext t
  have := congrFun (congrFun h (finProdFinEquiv.symm t).1) (finProdFinEquiv.symm t).2
  simp only [unflat, Prod.mk.eta, Equiv.apply_symm_apply] at this
  exact this

theorem append_map {F G : Type*} (g : F → G) {a b : ℕ} (x : Fin a → F) (y : Fin b → F) :
    (fun i => g (Fin.append x y i)) = Fin.append (fun i => g (x i)) (fun i => g (y i)) := by
  funext i
  induction i using Fin.addCases with
  | left i => simp [Fin.append_left]
  | right i => simp [Fin.append_right]

theorem pivots_injective {L : Type*} [Field L] {s k : ℕ} (n d E T D : ℕ)
    (F : Fin s → Fin (boxSize n d) → L) (S : Fin k → Fin (boxSize n E))
    (U : Fin k → Fin (boxSize n E) → L) (h : IsParam n d E T D F S U) : Function.Injective S := by
  intro j j' hjj
  have h1 := h.1 j j
  have h2 := h.1 j j'
  rw [← hjj, h1] at h2
  by_contra hne
  rw [if_neg hne, if_pos rfl] at h2
  exact one_ne_zero h2

variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]

/-- Decide whether some clause of the pattern's eliminated template has a rational solution. -/
def patternRun (n d : ℕ) (pat : Σ k : ℕ, Fin k → Fin (boxSize n (cpE n d)))
    (a : Fin (boxSize n d * boxSize n d) → K) : Bool × ℕ :=
  let rs := (clauses (qe (template n d pat))).map fun c => clauseRun c a
  (rs.any (·.1), (rs.map (·.2)).sum)

/-- The data matrix of the compressed rows, padded by zero rows. -/
def rowData (n d : ℕ) (rows : List (DenseInput n d K)) :
    Fin (boxSize n d) → Fin (boxSize n d) → K :=
  fun r j => read ((compress rows).1.getD r (Vector.ofFn fun _ => 0)) j

/-- **The fixed-component test** (items 6 + 9). -/
def fixedTest (n d : ℕ) (rows : List (DenseInput n d K)) : Bool × ℕ :=
  let comp := compress rows
  let a := flatData (rowData n d rows)
  let rs := (patterns (boxSize n (cpE n d))).map fun pat => patternRun n d pat a
  (rs.any (·.1), comp.2 + (rs.map (·.2)).sum)

set_option maxHeartbeats 1000000 in
theorem patternRun_correct {L : Type*} [Field L] [Algebra K L] [IsAlgClosed L]
    [Algebra.IsAlgebraic K L] (n d : ℕ) (pat : Σ k : ℕ, Fin k → Fin (boxSize n (cpE n d)))
    (FK : Fin (boxSize n d) → Fin (boxSize n d) → K) :
    (patternRun n d pat (flatData FK)).1 = true ↔
      ∃ U : Fin pat.1 → Fin (boxSize n (cpE n d)) → K,
        IsP n d (fun r j => algebraMap K L (FK r j)) pat.2 (fun i j => algebraMap K L (U i j)) := by
  classical
  set aL : Fin (boxSize n d * boxSize n d) → L := fun t => algebraMap K L (flatData FK t) with haL
  have hunflat : unflat aL = fun r j => algebraMap K L (FK r j) := by
    funext r j
    simp only [haL, unflat, flatData, Equiv.symm_apply_apply]
  have hholds : ∀ u : Fin (pat.1 * boxSize n (cpE n d)) → L,
      (template n d pat).Holds (Int.castRingHom L) (Fin.append aL u) ↔
        IsP n d (fun r j => algebraMap K L (FK r j)) pat.2 (unflat u) := by
    intro u
    rw [template, holds_psi, hunflat]
  have hB : {u : Fin (pat.1 * boxSize n (cpE n d)) → L |
      (template n d pat).Holds (Int.castRingHom L) (Fin.append aL u)}.Finite := by
    simp only [hholds]
    exact (isParam_finite n d _ pat.2).preimage unflat_injective.injOn
  show ((clauses (qe (template n d pat))).map fun c => clauseRun c (flatData FK)).any (·.1) = true ↔ _
  rw [List.any_eq_true]
  simp only [List.mem_map, exists_exists_and_eq_and]
  constructor
  · rintro ⟨c, hc, hrun⟩
    rw [clauseRun_correct (L := L) c _ (clause_locus_finite _ c hc _ hB)] at hrun
    obtain ⟨u, hu⟩ := hrun
    refine ⟨unflat u, ?_⟩
    have hL : (template n d pat).Holds (Int.castRingHom L)
        (Fin.append aL (fun i => algebraMap K L (u i))) := by
      rw [← qe_clauses_correct, haL, ← append_map]
      exact ⟨c, hc, (clauseHolds_map (algebraMap K L) _ c).mpr hu⟩
    rw [hholds] at hL
    exact hL
  · rintro ⟨U, hU⟩
    have hL : (template n d pat).Holds (Int.castRingHom L)
        (Fin.append aL (fun i => algebraMap K L (flatData U i))) := by
      rw [hholds]
      have : unflat (fun i => algebraMap K L (flatData U i)) = fun i j => algebraMap K L (U i j) := by
        funext i j
        simp only [unflat, flatData, Equiv.symm_apply_apply]
      rw [this]
      exact hU
    rw [← qe_clauses_correct, haL, ← append_map] at hL
    obtain ⟨c, hc, hcl⟩ := hL
    refine ⟨c, hc, ?_⟩
    rw [clauseRun_correct (L := L) c _ (clause_locus_finite _ c hc _ hB)]
    exact ⟨flatData U, (clauseHolds_map (algebraMap K L) _ c).mp hcl⟩

end FixedTest

/-! ### Correctness and cost of the fixed-component test -/

section Contract

open Mathproof.Problem18BoundedEncoding20260930
open Mathproof.Problem18QuantifierElimination20261001
open Mathproof.Problem18QuantifiedFormulaElimination20261001
open Mathproof.Problem18ExpressionCoefficientBackend20261001
open Mathproof.Problem18FiniteParameterDecision20261001
open Mathproof.Problem18MacaulayAlgorithm20260930
open Problem18ArrayElimination20260929 Problem18Elimination20260929

variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]

theorem boxPoly_read_valid {n d : ℕ} (v : DenseInput n d K) (f : MvPolynomial (Fin n) K)
    (hv : ValidDenseInput d v f) : boxPoly n d (read v) = f := by
  have hread : read v = fun j => f.coeff ((boundedExponents n d)[j.val]) := by
    funext j
    exact hv.2 j
  rw [hread]
  exact boxPoly_coeffs n d f fun _ ha => bounded_support_mem f hv.1 ha

theorem forall2_mem {n d : ℕ} {rows : List (DenseInput n d K)} {fs : List (MvPolynomial (Fin n) K)}
    (h : List.Forall₂ (ValidDenseInput d) rows fs) :
    ∀ f, f ∈ fs ↔ ∃ v ∈ rows, boxPoly n d (read v) = f := by
  induction h with
  | nil => simp
  | cons hv _ ih =>
    intro f
    simp only [List.mem_cons, exists_eq_or_imp, ih]
    rw [boxPoly_read_valid _ _ hv]
    exact or_congr eq_comm Iff.rfl

theorem valid_of_mem {n d : ℕ} {rows : List (DenseInput n d K)} {fs : List (MvPolynomial (Fin n) K)}
    (h : List.Forall₂ (ValidDenseInput d) rows fs) :
    ∀ v ∈ rows, ∃ f, ValidDenseInput d v f := by
  induction h with
  | nil => simp
  | cons hv _ ih =>
    intro v hv'
    rcases List.mem_cons.mp hv' with rfl | hv'
    · exact ⟨_, hv⟩
    · exact ih v hv'

theorem span_boxPoly_span {n d : ℕ} (X : Set (Fin (boxSize n d) → K)) :
    Ideal.span (boxPoly n d '' (Submodule.span K X : Set _)) = Ideal.span (boxPoly n d '' X) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨w, hw, rfl⟩
    have h1 : boxLin n d w ∈ Submodule.span K (boxLin n d '' X) := by
      rw [← Submodule.map_span]
      exact Submodule.mem_map_of_mem hw
    have h2 : Submodule.span K (boxLin n d '' X) ≤
        (Ideal.span (boxPoly n d '' X)).restrictScalars K := by
      rw [Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      exact Ideal.subset_span ⟨x, hx, rfl⟩
    exact h2 h1
  · exact Ideal.span_mono (Set.image_mono Submodule.subset_span)

theorem compress_mem {N : ℕ} (rows : List (Vector K N)) (v : Vector K N)
    (hv : v ∈ (compress rows).1) : v ∈ rows :=
  (selectedRows_mem [] rows v hv).resolve_left (by simp)

theorem rowData_of_lt (n d : ℕ) (rows : List (DenseInput n d K)) (r : Fin (boxSize n d))
    (hr : r.val < (compress rows).1.length) :
    rowData n d rows r = Problem18ArrayElimination20260929.read ((compress rows).1[r.val]) := by
  funext j
  simp only [rowData, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]

theorem rowData_of_ge (n d : ℕ) (rows : List (DenseInput n d K)) (r : Fin (boxSize n d))
    (hr : ¬ r.val < (compress rows).1.length) : rowData n d rows r = 0 := by
  funext j
  simp only [rowData, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hr),
    Option.getD_none]
  simp [Problem18ArrayElimination20260929.read]

theorem boxPoly_zero (n d : ℕ) : boxPoly n d (0 : Fin (boxSize n d) → K) = 0 := by
  simp [boxPoly]

theorem rowData_span (n d : ℕ) (rows : List (DenseInput n d K)) :
    Ideal.span (Set.range fun r => boxPoly n d (rowData n d rows r)) =
      Ideal.span (boxPoly n d '' {w | w ∈ (compress rows).1.map Problem18ArrayElimination20260929.read}) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨r, rfl⟩
    show boxPoly n d (rowData n d rows r) ∈ _
    by_cases hr : r.val < (compress rows).1.length
    · apply Ideal.subset_span
      refine ⟨Problem18ArrayElimination20260929.read ((compress rows).1[r.val]),
        List.mem_map_of_mem (List.getElem_mem hr), ?_⟩
      rw [rowData_of_lt n d rows r hr]
    · rw [rowData_of_ge n d rows r hr, boxPoly_zero]
      exact Ideal.zero_mem _
  · rw [Ideal.span_le]
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    have hlen : (compress rows).1.length ≤ boxSize n d := compress_length rows
    apply Ideal.subset_span
    refine ⟨⟨i, by omega⟩, ?_⟩
    show boxPoly n d (rowData n d rows ⟨i, _⟩) = _
    rw [rowData_of_lt n d rows ⟨i, by omega⟩ hi]

theorem rowData_ideal (n d : ℕ) (rows : List (DenseInput n d K)) (fs : List (MvPolynomial (Fin n) K))
    (h : List.Forall₂ (ValidDenseInput d) rows fs) :
    Ideal.span {f | f ∈ fs} = Ideal.span (Set.range fun r => boxPoly n d (rowData n d rows r)) := by
  rw [rowData_span]
  have hfs : {f | f ∈ fs} = boxPoly n d '' {w | w ∈ rows.map Problem18ArrayElimination20260929.read} := by
    ext f
    simp only [Set.mem_setOf_eq, forall2_mem h, Set.mem_image, List.mem_map]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨Problem18ArrayElimination20260929.read v, ⟨v, hv, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨v, hv, rfl⟩
  rw [hfs, ← span_boxPoly_span]
  conv_rhs => rw [← span_boxPoly_span]
  have hs := compress_span rows
  simp only [rowSpan] at hs
  rw [hs]

theorem rowData_degree {L : Type*} [Field L] [Algebra K L] (n d : ℕ) (rows : List (DenseInput n d K))
    (fs : List (MvPolynomial (Fin n) K)) (h : List.Forall₂ (ValidDenseInput d) rows fs)
    (r : Fin (boxSize n d)) :
    (boxPoly n d (fun j => algebraMap K L (rowData n d rows r j))).totalDegree ≤ d := by
  rw [← boxPoly_map]
  refine (Finset.sup_mono (support_map_subset _ _)).trans ?_
  by_cases hr : r.val < (compress rows).1.length
  · have hmem := compress_mem rows _ (List.getElem_mem hr)
    obtain ⟨f, hf⟩ := valid_of_mem h _ hmem
    rw [rowData_of_lt n d rows r hr, boxPoly_read_valid _ _ hf]
    exact hf.1
  · rw [rowData_of_ge n d rows r hr, boxPoly_zero]
    simp

theorem geometricIdeal_eq_of_span {L : Type*} [Field L] [Algebra K L] {n : ℕ}
    (A B : Set (MvPolynomial (Fin n) K)) (h : Ideal.span A = Ideal.span B) :
    geometricIdeal (L := L) A = geometricIdeal (L := L) B := by
  rw [geometricIdeal, geometricIdeal, ← Ideal.map_span, ← Ideal.map_span, h]

/-- **Correctness of the fixed-component test.** -/
theorem fixedTest_correct {L : Type*} [Field L] [Algebra K L] [IsAlgClosed L]
    [Algebra.IsAlgebraic K L] (n d : ℕ) (rows : List (DenseInput n d K))
    (fs : List (MvPolynomial (Fin n) K)) (h : List.Forall₂ (ValidDenseInput d) rows fs) :
    (fixedTest n d rows).1 = true ↔
      ∃ P ∈ (geometricIdeal (L := L) {f | f ∈ fs}).minimalPrimes,
        P.comap (coefficientAutomorphism (FiniteField.frobeniusAlgEquivOfAlgebraic K L)) = P := by
  rw [geometricIdeal_eq_of_span _ _ (rowData_ideal n d rows fs h),
    ← rational_param_iff_fixed n d (rowData n d rows) (rowData_degree n d rows fs h)]
  show ((patterns (boxSize n (cpE n d))).map fun pat =>
      patternRun n d pat (flatData (rowData n d rows))).any (·.1) = true ↔ _
  rw [List.any_eq_true]
  simp only [List.mem_map, exists_exists_and_eq_and]
  constructor
  · rintro ⟨pat, _, hrun⟩
    obtain ⟨U, hU⟩ := (patternRun_correct (L := L) n d pat _).mp hrun
    exact ⟨pat.1, pat.2, U, hU⟩
  · rintro ⟨k, S, U, hU⟩
    have hk : k ≤ boxSize n (cpE n d) := by
      have := Fintype.card_le_of_injective S (pivots_injective _ _ _ _ _ _ S _ hU)
      simpa using this
    exact ⟨⟨k, S⟩, mem_patterns S hk, (patternRun_correct (L := L) n d ⟨k, S⟩ _).mpr ⟨U, hU⟩⟩

/-- Data-independent cost constant of one clause. -/
def clauseConst {c0 m : ℕ} (c : Clause (Fin (c0 + m)) ℤ) : ℕ :=
  ((sysExprs c).map fun p => templateCost p (clauseDeg c)).sum +
    decisionConstant (m + 1) (clauseDeg c) (sysExprs c).length

/-- Data-independent cost constant of one pattern. -/
def patternConst (n d : ℕ) (pat : Σ k : ℕ, Fin k → Fin (boxSize n (cpE n d))) : ℕ :=
  ((clauses (qe (template n d pat))).map clauseConst).sum

/-- Data-independent cost constant of the whole test. -/
def fixedConst (n d : ℕ) : ℕ := ((patterns (boxSize n (cpE n d))).map (patternConst n d)).sum

/-- The cost budget: compression plus a format constant. -/
def fixedBudget (n d r : ℕ) : ℕ := r * testBudget (boxSize n d) + fixedConst n d

theorem fixedBudget_mono (n d r r' : ℕ) (h : r ≤ r') : fixedBudget n d r ≤ fixedBudget n d r' :=
  Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _

theorem clauseRun_cost_le {c0 m : ℕ} (c : Clause (Fin (c0 + m)) ℤ) (a : Fin c0 → K) :
    (clauseRun c a).2 ≤ clauseConst c * (Nat.size (Fintype.card K) + 1) := by
  refine (clauseRun_cost c a).trans ?_
  rw [clauseConst, Nat.add_mul]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) _

theorem patternRun_cost (n d : ℕ) (pat : Σ k : ℕ, Fin k → Fin (boxSize n (cpE n d)))
    (a : Fin (boxSize n d * boxSize n d) → K) :
    (patternRun n d pat a).2 ≤ patternConst n d pat * (Nat.size (Fintype.card K) + 1) := by
  show (((clauses (qe (template n d pat))).map fun c => clauseRun c a).map (·.2)).sum ≤ _
  rw [patternConst, ← List.sum_map_mul_right, List.map_map]
  exact List.sum_le_sum fun c _ => clauseRun_cost_le c a

/-- **Cost of the fixed-component test.** -/
theorem fixedTest_cost (n d : ℕ) (rows : List (DenseInput n d K)) :
    (fixedTest n d rows).2 ≤ fixedBudget n d rows.length * (Nat.size (Fintype.card K) + 1) := by
  show (compress rows).2 + (((patterns (boxSize n (cpE n d))).map fun pat =>
      patternRun n d pat (flatData (rowData n d rows))).map (·.2)).sum ≤ _
  rw [fixedBudget, Nat.add_mul]
  refine Nat.add_le_add ?_ ?_
  · refine (compress_cost rows).trans ?_
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  · rw [fixedConst, ← List.sum_map_mul_right, List.map_map]
    exact List.sum_le_sum fun pat _ => patternRun_cost n d pat _

end Contract

end Mathproof.Problem18FixedComponentTest20261001
end

-- Module 830/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeIMPClauseLoad20261001
section
/-!
# Loading the dense rows of a clause system

`clauseLoadCom M q ci X T O L d ps u₀` evaluates, for the static template list `ps`, the dense
coefficient rows `templateRows p d` on the data slots `xv + i` (`X ↦ xv`) and writes row `u` to
the slots `ov + (u₀ + u) * L + j`, `j < L = (boundedExponents n d).length` (`O ↦ ov`).  Every
row reuses the scratch region `[tv, tv + D)` (`T ↦ tv`).  The code does not depend on the field
presentation: integer constants are reduced modulo the run-time register `p` (`polyExpr_run`).

* `clauseLoad_run`: row `u` is `(evaluateTemplate (Int.castRingHom K) x ps[u] d).1` with
  `x i = val σ (xv + i)`; the data slots and everything outside the scratch and output regions
  are preserved.
* `clauseRows_run`: for a clause `cl` and data `a` loaded at `xv`, row `u` is
  `(clauseRows cl a)[u].1`.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Mathproof.Problem18ClaudeIMPClauseLoad20261001

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18IMPFieldPresentation20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeFieldMacros20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ClaudeIMPAxpy20261001
open Mathproof.Problem18ClaudePolyExprCom20261001
open Mathproof.Problem18BoundedEncoding20260930 (PolyExpr)
open Mathproof.Problem18SpecializationSafeElimination20261001 (interpret)
open Mathproof.Problem18QuantifierElimination20261001 (interpretVector Clause)
open Mathproof.Problem18ExpressionCoefficientBackend20261001
open Mathproof.Problem18DenseMonomialEnumeration20260930
open Problem18ArrayElimination20260929

variable {K : Type} [Field K] [Fintype K] {F : FieldPresentation K} {r : FieldNames}

section Load
variable {c0 n : ℕ}

/-- The coefficient expressions of one template row. -/
def rowExprs (p : PolyExpr (Fin c0 ⊕ Fin n) ℤ) (d : ℕ) : List (PolyExpr (Fin c0) ℤ) :=
  (templateRows p d).toList

theorem rowExprs_length (p : PolyExpr (Fin c0 ⊕ Fin n) ℤ) (d : ℕ) :
    (rowExprs p d).length = (boundedExponents n d).length := by
  simp [rowExprs]

/-- The static loader. -/
def clauseLoadCom (M : FieldMacros F r) (q : RNames) (ci : String) (X T O : Expr) (L d : ℕ) :
    List (PolyExpr (Fin c0 ⊕ Fin n) ℤ) → ℕ → Com
  | [], _ => .skip
  | p :: ps, u => .seq (polyVecCom M q ci X T (plus O (.lit (u * L))) (rowExprs p d))
      (clauseLoadCom M q ci X T O L d ps (u + 1))

/-- Its cost: a static sum over the coefficient expressions, independent of the state. -/
def clauseLoadCost (M : FieldMacros F r) (X T O : Expr) (L d : ℕ) :
    List (PolyExpr (Fin c0 ⊕ Fin n) ℤ) → ℕ → ℕ
  | [], _ => 1
  | p :: ps, u => polyVecCost M X T (plus O (.lit (u * L))) (rowExprs p d) +
      clauseLoadCost M X T O L d ps (u + 1)

/-- Entry `j` of an evaluated template. -/
theorem read_evaluateTemplate (x : Fin c0 → K) (p : PolyExpr (Fin c0 ⊕ Fin n) ℤ) (d : ℕ)
    (j : Fin (boundedExponents n d).length) :
    read (evaluateTemplate (Int.castRingHom K) x p d).1 j =
      interpret (Int.castRingHom K) x ((rowExprs p d)[j.val]'(by
        rw [rowExprs_length]; exact j.isLt)) := by
  rw [evaluateTemplate, evaluateVector_value]
  simp only [interpretVector]
  unfold Problem18ArrayElimination20260929.read
  simp [rowExprs]

/-- **Loading the rows of a template list.**  `L` is the row length
`(boundedExponents n d).length`. -/
theorem clauseLoad_run (M : FieldMacros F r) (q : RNames) (ci : String)
    (hciS : ci ∉ regNames r) (hciW : ci ≠ q.WS) (X T O : Expr) (l : List String)
    (hl : ∀ x ∈ l, x ∉ regNames r ∧ x ≠ ci) (hXp : VarsIn l X) (hTp : VarsIn l T)
    (hOp : VarsIn l O) (d L : ℕ) (hLd : (boundedExponents n d).length = L)
    {B Sn xv tv ov D : ℕ} (hxt : xv + c0 ≤ tv) (hto : tv + D ≤ ov) :
    ∀ (ps : List (PolyExpr (Fin c0 ⊕ Fin n) ℤ)) (u₀ : ℕ) (σ : Env),
      Slots F r q.WS Sn B σ → X.evalB B σ = some xv → T.evalB B σ = some tv →
      O.evalB B σ = some ov → ov + (u₀ + ps.length) * L ≤ Sn →
      (∀ p ∈ ps, ∀ e ∈ rowExprs p d, polyDepth e ≤ D ∧ constBound e < B) →
      ∃ τ, Run B (clauseLoadCom M q ci X T O L d ps u₀) σ τ
          (clauseLoadCost M X T O L d ps u₀) ∧
        Slots F r q.WS Sn B τ ∧
        (∀ u (hu : u < ps.length) (j : Fin (boundedExponents n d).length),
          val F r q.WS τ (ov + (u₀ + u) * L + j.val) =
            read (evaluateTemplate (Int.castRingHom K) (fun i => val F r q.WS σ (xv + i.val))
              ps[u] d).1 j) ∧
        (∀ s < Sn, (s < tv ∨ tv + D ≤ s) →
          (s < ov + u₀ * L ∨ ov + (u₀ + ps.length) * L ≤ s) →
          val F r q.WS τ s = val F r q.WS σ s) ∧
        (∀ x, x ∉ regNames r → x ≠ ci → τ.vars x = σ.vars x) ∧
        (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧
        τ.out = σ.out := by
  intro ps
  induction ps with
  | nil =>
    intro u₀ σ hS _ _ _ _ _
    refine ⟨σ, Run.skip.mono (by simp [clauseLoadCost]), hS, fun u hu => by simp at hu,
      fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    intro u₀ σ hS hX hT hO hfit hb
    have hSB := hS.slots_word
    simp only [List.length_cons] at hfit
    have hm : (u₀ + (ps.length + 1)) * L = u₀ * L + L + ps.length * L := by ring
    have hm1 : (u₀ + 1) * L = u₀ * L + L := by ring
    have hlen : (rowExprs p d).length = L := by rw [rowExprs_length, hLd]
    have hO' : (plus O (.lit (u₀ * L))).evalB B σ = some (ov + u₀ * L) := by
      unfold plus
      exact evalB_bin hO (evalB_lit (by omega)) (by change ov + u₀ * L < B; omega)
    obtain ⟨τ1, hr1, hS1, hv1, hf1, hx1, har1, hi1, ho1⟩ :=
      polyVec_run M q ci hciS hciW X T l hl hXp hTp (D := D) (by omega) (by omega)
        (fun i hi j hj => by omega) (rowExprs p d) (plus O (.lit (u₀ * L))) (ov + u₀ * L) σ
        ⟨hOp, trivial⟩ hS hX hO' hT (by rw [hlen]; omega)
        (fun i hi j hj => by omega) (fun k hk j hj => by omega)
        (fun e he => hb p List.mem_cons_self e he)
    rw [hlen] at hf1
    have hcong : ∀ E : Expr, VarsIn l E → E.evalB B τ1 = E.evalB B σ := fun E hE =>
      evalB_congr_varsIn (fun x hx => hx1 x (hl x hx).1 (hl x hx).2) E hE
    have hxv1 : ∀ i : Fin c0, val F r q.WS τ1 (xv + i.val) = val F r q.WS σ (xv + i.val) :=
      fun i => hf1 _ (by have := i.isLt; omega) (Or.inl (by have := i.isLt; omega))
        (Or.inl (by have := i.isLt; omega))
    obtain ⟨τ, hr, hS', hvals, hf, hxx, har, hi, ho⟩ :=
      ih (u₀ + 1) τ1 hS1 (by rw [hcong X hXp]; exact hX) (by rw [hcong T hTp]; exact hT)
        (by rw [hcong O hOp]; exact hO)
        (by rw [show u₀ + 1 + ps.length = u₀ + (ps.length + 1) by omega]; exact hfit)
        (fun q' hq e he => hb q' (List.mem_cons_of_mem _ hq) e he)
    have hdata : (fun i : Fin c0 => val F r q.WS τ1 (xv + i.val)) =
        fun i => val F r q.WS σ (xv + i.val) := funext hxv1
    refine ⟨τ, (hr1.seq hr).mono ?_, hS', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [clauseLoadCost]; omega
    · intro u hu j
      cases u with
      | zero =>
        have hjL : j.val < L := hLd ▸ j.isLt
        have hidx : ov + (u₀ + 0) * L + j.val = ov + u₀ * L + j.val := by simp
        rw [hidx, hf _ (by omega) (Or.inr (by omega)) (Or.inl (by omega))]
        rw [hv1 j.val (by rw [hlen]; exact hjL), read_evaluateTemplate]
        rfl
      | succ u =>
        have := hvals u (by simpa using hu) j
        rw [show u₀ + 1 + u = u₀ + (u + 1) by omega, hdata] at this
        rw [this]
        rfl
    · intro s hs h1 h2
      simp only [List.length_cons] at h2
      rw [hf s hs h1 (by
        rcases h2 with h | h
        · left; omega
        · right; rw [show u₀ + 1 + ps.length = u₀ + (ps.length + 1) by omega]; exact h),
        hf1 s hs (by
        rcases h2 with h | h
        · left; omega
        · right; omega) h1]
    · intro x hx hxc; rw [hxx x hx hxc, hx1 x hx hxc]
    · intro a h1 h2; rw [har a h1 h2, har1 a h1 h2]
    · rw [hi, hi1]
    · rw [ho, ho1]

end Load

open Mathproof.Problem18FixedComponentTest20261001 (clauseRows sysExprs clauseDeg)
open Mathproof.Problem18FiniteParameterDecision20261001
open Mathproof.Meta.Problem18BoundedControlledDicksonEnumeration20260930

variable [DecidableEq K]

/-- **The dense rows of a clause system**, evaluated at the data `a` held in the slots
`xv + i`: row `u` of `clauseRows cl a` lands at `ov + u * L`. -/
theorem clauseRows_run {c0 m : ℕ} (M : FieldMacros F r) (q : RNames) (ci : String)
    (hciS : ci ∉ regNames r) (hciW : ci ≠ q.WS) (X T O : Expr) (l : List String)
    (hl : ∀ x ∈ l, x ∉ regNames r ∧ x ≠ ci) (hXp : VarsIn l X) (hTp : VarsIn l T)
    (hOp : VarsIn l O) (cl : Clause (Fin (c0 + m)) ℤ) (a : Fin c0 → K)
    {B Sn xv tv ov D : ℕ} {σ : Env} (hxt : xv + c0 ≤ tv) (hto : tv + D ≤ ov)
    (hS : Slots F r q.WS Sn B σ) (hX : X.evalB B σ = some xv) (hT : T.evalB B σ = some tv)
    (hO : O.evalB B σ = some ov)
    (hfit : ov + (sysExprs cl).length * (boundedExponents (m + 1) (clauseDeg cl)).length ≤ Sn)
    (hb : ∀ p ∈ sysExprs cl, ∀ e ∈ rowExprs p (clauseDeg cl), polyDepth e ≤ D ∧ constBound e < B)
    (ha : ∀ i : Fin c0, val F r q.WS σ (xv + i.val) = a i) :
    ∃ τ, Run B (clauseLoadCom M q ci X T O (boundedExponents (m + 1) (clauseDeg cl)).length
          (clauseDeg cl) (sysExprs cl) 0) σ τ
        (clauseLoadCost M X T O (boundedExponents (m + 1) (clauseDeg cl)).length (clauseDeg cl)
          (sysExprs cl) 0) ∧
      Slots F r q.WS Sn B τ ∧
      (∀ u (hu : u < (clauseRows cl a).length)
        (j : Fin (boundedExponents (m + 1) (clauseDeg cl)).length),
        val F r q.WS τ (ov + u * (boundedExponents (m + 1) (clauseDeg cl)).length + j.val) =
          read ((clauseRows cl a)[u]'hu).1 j) ∧
      (∀ s < Sn, (s < tv ∨ tv + D ≤ s) →
        (s < ov ∨ ov + (sysExprs cl).length * (boundedExponents (m + 1) (clauseDeg cl)).length ≤ s) →
        val F r q.WS τ s = val F r q.WS σ s) ∧
      (∀ x, x ∉ regNames r → x ≠ ci → τ.vars x = σ.vars x) ∧
      (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧
      τ.out = σ.out := by
  obtain ⟨τ, hr, hS', hv, hf, hx, har, hi, ho⟩ :=
    clauseLoad_run M q ci hciS hciW X T O l hl hXp hTp hOp (clauseDeg cl) _ rfl hxt hto
      (sysExprs cl) 0 σ hS hX hT hO (by simpa using hfit) hb
  have hdata : (fun i : Fin c0 => val F r q.WS σ (xv + i.val)) = a := funext ha
  refine ⟨τ, hr, hS', ?_, ?_, hx, har, hi, ho⟩
  · intro u hu j
    have hu' : u < (sysExprs cl).length := by simpa [clauseRows] using hu
    have := hv u hu' j
    rw [Nat.zero_add, hdata] at this
    rw [this]
    simp [clauseRows, List.getElem_map]
  · intro s hs h1 h2
    exact hf s hs h1 (by simpa using h2)

end Mathproof.Problem18ClaudeIMPClauseLoad20261001
end

-- Module 831/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeIMPMacaulayMath20261001
section
/-!
# Static tables of the Macaulay shifts

`shiftTbl n d E a` lists, for every exponent `b` of the box of degree `d + E`, the position in the
degree-`d` box of `b - a` when `a ≤ b` and `b - a` lies in that box, and `none` otherwise.
`shiftedRow_gval`: gathering an input row through this table yields exactly `shiftedRow`.
`macaulayRows_getElemOpt`: row `t * mc + j` of `macaulayRows` is the `j`-th shift of input row `t`.
-/

set_option autoImplicit false

namespace Mathproof.Problem18ClaudeIMPMacaulayMath20261001

open Mathproof.Problem18MacaulayAlgorithm20260930
open Mathproof.Problem18DenseMonomialEnumeration20260930
open Mathproof.Meta.Problem18BoundedControlledDicksonEnumeration20260930
open Problem18ArrayElimination20260929
open Mathproof.Problem18ClaudeIMPGather20261001
open Mathproof.Problem18ClaudeIMPPivot20261001
open Mathproof.Problem18ClaudeIMPReduce20261001

/-- The static gather table of the shift by `a`. -/
def shiftTbl (n d E : ℕ) (a : FinExponent n) : List (Option ℕ) :=
  (boundedExponents n (d + E)).map fun b =>
    if a ≤ b then
      (if (boundedExponents n d).idxOf (subtractExponent b a) < (boundedExponents n d).length then
        some ((boundedExponents n d).idxOf (subtractExponent b a)) else none)
    else none

theorem shiftTbl_length (n d E : ℕ) (a : FinExponent n) :
    (shiftTbl n d E a).length = (boundedExponents n (d + E)).length := by
  simp [shiftTbl]

theorem shiftTbl_some_lt {n d E : ℕ} {a : FinExponent n} {k : ℕ} (h : some k ∈ shiftTbl n d E a) :
    k < (boundedExponents n d).length := by
  simp only [shiftTbl, List.mem_map] at h
  obtain ⟨b, _, hb⟩ := h
  split_ifs at hb with h1 h2
  · cases hb; exact h2

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- **Gathering through the table is the shift.** -/
theorem shiftedRow_gval {n d E : ℕ} (v : DenseInput n d K) (a : FinExponent n) (g : ℕ → K)
    (sv : ℕ) (hg : ∀ k (hk : k < (boundedExponents n d).length), g (sv + k) = read v ⟨k, hk⟩)
    (i : Fin (boundedExponents n (d + E)).length) :
    read (shiftedRow d (d + E) v a) i =
      gval g sv ((shiftTbl n d E a)[i.val]'(by rw [shiftTbl_length]; exact i.isLt)) := by
  simp only [shiftedRow, read_ofFn, shiftTbl, List.getElem_map]
  split_ifs with h1 h2
  · simp only [gval, inputCoefficient, dif_pos h2]
    rw [hg _ h2]; rfl
  · simp only [gval, inputCoefficient, dif_neg h2]
  · rfl

/-- Indexing a flat map with blocks of equal length. -/
theorem getElemOpt_flatMap_uniform {α β : Type*} (f : α → List β) (k : ℕ)
    (hk : ∀ x, (f x).length = k) :
    ∀ (l : List α) (t j : ℕ), j < k →
      (l.flatMap f)[t * k + j]? = (l[t]?).bind fun x => (f x)[j]?
  | [], t, j, _ => by simp
  | x :: l, t, j, hj => by
    rw [List.flatMap_cons]
    cases t with
    | zero =>
      rw [Nat.zero_mul, Nat.zero_add, List.getElem?_append_left (by rw [hk]; exact hj)]
      simp
    | succ t =>
      rw [List.getElem?_append_right (by rw [hk]; nlinarith), hk,
        show (t + 1) * k + j - k = t * k + j by rw [Nat.succ_mul]; omega]
      rw [getElemOpt_flatMap_uniform f k hk l t j hj]
      simp

omit [Fintype K] [DecidableEq K] in
/-- Row `t * mc + j` of the Macaulay rows. -/
theorem macaulayRows_getElemOpt {n d E : ℕ} (vs : List (DenseInput n d K)) (t j : ℕ)
    (hj : j < (multiplierExponents n E).length) :
    (macaulayRows d E vs)[t * (multiplierExponents n E).length + j]? =
      (vs[t]?).bind fun v => ((multiplierExponents n E).map (shiftedRow d (d + E) v))[j]? := by
  unfold macaulayRows
  exact getElemOpt_flatMap_uniform _ _ (fun x => by simp) vs t j hj

/-- Slot rows holding a list of rows. -/
theorem restRows_of_rows {L : ℕ} (g : ℕ → K) (rows : List (Vector K L))
    (h : ∀ u (hu : u < rows.length) (i : Fin L), g (rowStart L u + i.val) = read rows[u] i) :
    restRows g L rows.length 0 = rows.map read := by
  rw [restRows_zero]
  apply List.ext_getElem
  · simp
  · intro t h1 _
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range]
    funext i
    exact h t h1 i

end Mathproof.Problem18ClaudeIMPMacaulayMath20261001
end

-- Module 832/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeIMPMacaulay20261001
section
/-!
# The Macaulay rows as a program

For the static format `(n, d, E)`, `macLoop` reads `R` dense input rows of length
`Ld = (boundedExponents n d).length` (stride `Ld` from slot `inB`) and writes
`macaulayRows d E vs` into the work rows `rowAt ov L u`, `L = (boundedExponents n (d + E)).length`,
`u < R * mc`, `mc = (multiplierExponents n E).length`.  Each shift is a static gather.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Mathproof.Problem18ClaudeIMPMacaulay20261001

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18IMPFieldPresentation20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeFieldMacros20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ClaudeIMPAxpy20261001
open Mathproof.Problem18ClaudeIMPPivot20261001
open Mathproof.Problem18ClaudeIMPElim20261001
open Mathproof.Problem18ClaudeIMPGather20261001
open Mathproof.Problem18ClaudeIMPMacaulayMath20261001
open Mathproof.Problem18MacaulayAlgorithm20260930
open Mathproof.Problem18DenseMonomialEnumeration20260930
open Mathproof.Meta.Problem18BoundedControlledDicksonEnumeration20260930
open Problem18ArrayElimination20260929

/-- Registers of the Macaulay loop. -/
structure MNames where
  t : String
  R : String
  inB : String
  oB : String

def MNames.list (mn : MNames) : List String := [mn.t, mn.R, mn.inB, mn.oB]

structure MNames.Valid (r : FieldNames) (q : RNames) (mn : MNames) : Prop where
  nodup : (q.list ++ mn.list).Nodup
  avoid : ∀ x ∈ mn.list, x ∉ regNames r

theorem MNames.Valid.ne_of {r : FieldNames} {q : RNames} {mn : MNames} (h : mn.Valid r q)
    {x y : String} (hxy : x = y → ¬ (q.list ++ mn.list).Nodup) : x ≠ y := fun e => hxy e h.1

/-- The static sizes. -/
def lenD (n d : ℕ) : ℕ := (boundedExponents n d).length
def lenL (n d E : ℕ) : ℕ := (boundedExponents n (d + E)).length
def lenM (n E : ℕ) : ℕ := (multiplierExponents n E).length

theorem shiftTbl_length_L (n d E : ℕ) (a : FinExponent n) :
    (shiftTbl n d E a).length = lenL n d E := shiftTbl_length n d E a

/-- Output row `u` of width `L` from slot `ov`. -/
def rowAt (ov L u : ℕ) : ℕ := ov + u * L

theorem rowAt_lt {ov L u w : ℕ} (h : u < w) : rowAt ov L u + L ≤ rowAt ov L w := by
  unfold rowAt
  have := Nat.mul_le_mul_right L (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at this; omega

theorem rowAt_mono {ov L u w : ℕ} (h : u ≤ w) : rowAt ov L u ≤ rowAt ov L w := by
  unfold rowAt
  have := Nat.mul_le_mul_right L h; omega

theorem rowAt_zero (ov L : ℕ) : rowAt ov L 0 = ov := by simp [rowAt]

/-- Input row `t`. -/
def macSrc (mn : MNames) (Ld : ℕ) : Expr := plus (.var mn.inB) (.bin .mul (.var mn.t) (.lit Ld))

/-- Work row `t * mc + j`. -/
def macDst (mn : MNames) (L mc j : ℕ) : Expr :=
  plus (.var mn.oB) (.bin .mul (plus (.bin .mul (.var mn.t) (.lit mc)) (.lit j)) (.lit L))

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {F : FieldPresentation K} {r : FieldNames}

/-- The shifts of one input row. -/
def macGathers (M : FieldMacros F r) (q : RNames) (mn : MNames) (n d E : ℕ) :
    List (FinExponent n) → ℕ → Com
  | [], _ => .skip
  | a :: as, j => .seq (gatherCom M q (macSrc mn (lenD n d)) (macDst mn (lenL n d E) (lenM n E) j)
      (shiftTbl n d E a) 0) (macGathers M q mn n d E as (j + 1))

def macBody (M : FieldMacros F r) (q : RNames) (mn : MNames) (n d E : ℕ) : Com :=
  .seq (macGathers M q mn n d E (multiplierExponents n E) 0)
    (.assign mn.t (plus (.var mn.t) (.lit 1)))

/-- All Macaulay rows. -/
def macLoop (M : FieldMacros F r) (q : RNames) (mn : MNames) (n d E : ℕ) : Com :=
  .seq (.assign mn.t (.lit 0)) (.while (.lt (.var mn.t) (.var mn.R)) (macBody M q mn n d E))

def macGStep (M : FieldMacros F r) (mn : MNames) (n d E : ℕ) : ℕ :=
  gatherCost M (macSrc mn (lenD n d)) (macDst mn (lenL n d E) (lenM n E) 0) (lenL n d E)

def macStep (M : FieldMacros F r) (mn : MNames) (n d E : ℕ) : ℕ :=
  (lenM n E * macGStep M mn n d E + 1) + 4

def macCost (M : FieldMacros F r) (mn : MNames) (n d E R : ℕ) : ℕ :=
  2 + (4 + macStep M mn n d E) * R + 4

theorem gatherCost_macDst (M : FieldMacros F r) (mn : MNames) (n d E j : ℕ) :
    gatherCost M (macSrc mn (lenD n d)) (macDst mn (lenL n d E) (lenM n E) j) (lenL n d E) =
      macGStep M mn n d E := rfl

theorem evalB_macSrc {B : ℕ} {σ : Env} (mn : MNames) {Ld iv tv : ℕ} (hi : σ.vars mn.inB = iv)
    (ht : σ.vars mn.t = tv) (hlt : iv + tv * Ld < B) (htB : tv < B) (hLB : Ld < B) :
    (macSrc mn Ld).evalB B σ = some (iv + tv * Ld) := by
  unfold macSrc plus
  have h1 : (Expr.var mn.inB).evalB B σ = some iv := by rw [← hi]; exact evalB_var (by omega)
  have h2 : (Expr.var mn.t).evalB B σ = some tv := by rw [← ht]; exact evalB_var (by omega)
  have h3 : (Expr.bin .mul (.var mn.t) (.lit Ld)).evalB B σ = some (tv * Ld) :=
    evalB_bin h2 (evalB_lit hLB) (by change tv * Ld < B; omega)
  exact evalB_bin h1 h3 (by change iv + tv * Ld < B; exact hlt)

theorem evalB_macDst {B : ℕ} {σ : Env} (mn : MNames) {ov L mc j tv : ℕ} (ht : σ.vars mn.t = tv)
    (ho : σ.vars mn.oB = ov)
    (hlt : rowAt ov L (tv * mc + j) < B) (htB : tv < B) (hmB : mc < B) (hjB : j < B)
    (hLB : L < B) (hL1 : 1 ≤ L) :
    (macDst mn L mc j).evalB B σ = some (rowAt ov L (tv * mc + j)) := by
  unfold macDst plus rowAt at *
  have h2 : (Expr.var mn.t).evalB B σ = some tv := by rw [← ht]; exact evalB_var (by omega)
  have h3 : (Expr.bin .mul (.var mn.t) (.lit mc)).evalB B σ = some (tv * mc) :=
    evalB_bin h2 (evalB_lit hmB) (by change tv * mc < B; have := Nat.le_mul_of_pos_right (tv * mc + j) hL1; omega)
  have h4 : (Expr.bin .add (Expr.bin .mul (.var mn.t) (.lit mc)) (.lit j)).evalB B σ =
      some (tv * mc + j) :=
    evalB_bin h3 (evalB_lit hjB) (by change tv * mc + j < B; have := Nat.le_mul_of_pos_right (tv * mc + j) hL1; omega)
  have h5 : (Expr.bin .mul (Expr.bin .add (Expr.bin .mul (.var mn.t) (.lit mc)) (.lit j))
      (.lit L)).evalB B σ = some ((tv * mc + j) * L) :=
    evalB_bin h4 (evalB_lit (by omega)) (by change (tv * mc + j) * L < B; omega)
  have h1 : (Expr.var mn.oB).evalB B σ = some ov := by rw [← ho]; exact evalB_var (by omega)
  exact evalB_bin h1 h5 (by change ov + (tv * mc + j) * L < B; omega)

theorem drop_cons_eq {α : Type*} {l : List α} {j : ℕ} {a : α} {as : List α}
    (h : a :: as = l.drop j) : ∃ hj : j < l.length, a = l[j] ∧ as = l.drop (j + 1) := by
  have hj : j < l.length := by
    by_contra hj
    rw [List.drop_eq_nil_of_le (by omega)] at h
    exact List.cons_ne_nil _ _ h
  rw [List.drop_eq_getElem_cons hj] at h
  obtain ⟨h1, h2⟩ := List.cons.inj h
  exact ⟨hj, h1, h2⟩

/-- **The shifts of one input row.** -/
theorem macGathers_run (M : FieldMacros F r) (q : RNames) (mn : MNames) (hmn : mn.Valid r q)
    (n d E : ℕ) (v : DenseInput n d K) {B Sn tv iv ov : ℕ} (hov : 1 ≤ ov)
    (hSB' : lenL n d E < B) (hmB : lenM n E < B) (hLdB : lenD n d < B) (htB : tv < B)
    (hsrcB : rowAt ov (lenL n d E) (tv * lenM n E + lenM n E) ≤ iv + tv * lenD n d)
    (hinS : iv + tv * lenD n d + lenD n d ≤ Sn) :
    ∀ (as : List (FinExponent n)) (j : ℕ) (σ : Env), as = (multiplierExponents n E).drop j →
      j ≤ lenM n E → Slots F r q.WS Sn B σ → σ.vars mn.t = tv → σ.vars mn.inB = iv →
      σ.vars mn.oB = ov → val F r q.WS σ 0 = 0 →
      (∀ k (hk : k < lenD n d), val F r q.WS σ (iv + tv * lenD n d + k) = read v ⟨k, hk⟩) →
      ∃ τ, Run B (macGathers M q mn n d E as j) σ τ (as.length * macGStep M mn n d E + 1) ∧
        Slots F r q.WS Sn B τ ∧
        (∀ j' (hj' : j' < lenM n E), j ≤ j' → ∀ i : Fin (lenL n d E),
          val F r q.WS τ (rowAt ov (lenL n d E) (tv * lenM n E + j') + i.val) =
            read (shiftedRow d (d + E) v ((multiplierExponents n E)[j']'hj')) i) ∧
        (∀ s < Sn, (s < rowAt ov (lenL n d E) (tv * lenM n E + j) ∨
          rowAt ov (lenL n d E) (tv * lenM n E + lenM n E) ≤ s) →
            val F r q.WS τ s = val F r q.WS σ s) ∧
        (∀ x, x ∉ regNames r → τ.vars x = σ.vars x) ∧
        (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧
        τ.out = σ.out := by
  set L := lenL n d E with hL
  set mc := lenM n E with hmc
  set Ld := lenD n d with hLd
  have hLdef : (boundedExponents n (d + E)).length = L := rfl
  have hmcdef : (multiplierExponents n E).length = mc := rfl
  have hLddef : (boundedExponents n d).length = Ld := rfl
  have hL1 : 1 ≤ L := by rw [← hLdef, boundedExponents_length]; exact Nat.one_le_pow _ _ (by omega)
  have htS : mn.t ∉ regNames r := hmn.avoid _ (by simp [MNames.list])
  have hiS : mn.inB ∉ regNames r := hmn.avoid _ (by simp [MNames.list])
  have hoS : mn.oB ∉ regNames r := hmn.avoid _ (by simp [MNames.list])
  have hl : ∀ x ∈ [mn.t, mn.inB, mn.oB], x ∉ regNames r := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact htS
    · exact hiS
    · exact hoS
  have hsp : VarsIn [mn.t, mn.inB, mn.oB] (macSrc mn Ld) := by simp [VarsIn, macSrc, plus]
  intro as
  induction as with
  | nil =>
    intro j σ hdrop hj hS _ _ _ _ _
    have hjm : mc ≤ j := by
      by_contra h
      have hl' : (multiplierExponents n E).length = mc := rfl
      have : (multiplierExponents n E).drop j ≠ [] := by
        rw [Ne, List.drop_eq_nil_iff]; omega
      exact this hdrop.symm
    refine ⟨σ, Run.skip.mono (by simp), hS, fun j' hj' hjj' => by omega,
      fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
  | cons a as ih =>
    intro j σ hdrop hj hS ht hi ho hz hin
    try simp only [← hL, ← hmc, ← hLd]
    obtain ⟨hjl, ha, has⟩ := drop_cons_eq hdrop
    have hjm : j < mc := hjl
    have hSB := hS.slots_word
    have hr1 : rowAt ov L (tv * mc + j) + L ≤ rowAt ov L (tv * mc + mc) := rowAt_lt (by omega)
    have hdp : VarsIn [mn.t, mn.inB, mn.oB] (macDst mn L mc j) := by simp [VarsIn, macDst, plus]
    have hsv := evalB_macSrc (B := B) (Ld := Ld) mn hi ht (by omega) htB hLdB
    have hdv := evalB_macDst (B := B) (L := L) (mc := mc) (j := j) mn ht ho (by omega) htB hmB
      (by omega) hSB' hL1
    have h5 : 1 ≤ rowAt ov L (tv * mc + j) := by unfold rowAt; omega
    obtain ⟨τ1, hr1', hS1, hv1, hfr1, hreg1, harr1, hinp1, hout1⟩ :=
      gather_run M q [mn.t, mn.inB, mn.oB] hl (macSrc mn Ld) (macDst mn L mc j) hsp hdp
        (shiftTbl n d E a) 0 σ hS hsv hdv hz (by omega)
        (by rw [shiftTbl_length_L, ← hL]; omega)
        (fun k hk => by
          have := shiftTbl_some_lt hk
          rw [shiftTbl_length_L, ← hL]
          constructor
          · omega
          · right; omega)
    rw [shiftTbl_length_L, ← hL] at hfr1
    have ht1 : τ1.vars mn.t = tv := by rw [hreg1 _ htS, ht]
    have hi1 : τ1.vars mn.inB = iv := by rw [hreg1 _ hiS, hi]
    have hz1 : val F r q.WS τ1 0 = 0 := by rw [hfr1 0 (by omega) (Or.inl (by omega))]; exact hz
    have hin1 : ∀ k (hk : k < Ld), val F r q.WS τ1 (iv + tv * Ld + k) = read v ⟨k, hk⟩ := by
      intro k hk
      rw [hfr1 _ (by omega) (Or.inr (by omega))]; exact hin k hk
    obtain ⟨τ, hr, hSτ, hrows, hfr, hregs, harr, hinp, hout⟩ :=
      ih (j + 1) τ1 has (by omega) hS1 ht1 hi1 (by rw [hreg1 _ hoS, ho]) hz1 hin1
    simp only [← hL, ← hmc, ← hLd] at hrows hfr
    refine ⟨τ, ?_, hSτ, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine (hr1'.seq hr).mono ?_
      rw [shiftTbl_length_L, ← hL, gatherCost_macDst]
      simp only [List.length_cons]
      nlinarith
    · intro j' hj' hjj' i
      rcases Nat.lt_or_ge j j' with hlt | hge
      · exact hrows j' hj' hlt i
      · have hjj : j' = j := by omega
        subst hjj
        have hlt' : rowAt ov L (tv * mc + j') + L ≤ rowAt ov L (tv * mc + (j' + 1)) :=
          rowAt_lt (by omega)
        rw [hfr _ (by have := i.isLt; omega) (Or.inl (by have := i.isLt; omega))]
        have := hv1 i.val (by rw [shiftTbl_length_L]; exact i.isLt)
        rw [Nat.add_zero] at this
        rw [this, ha]
        exact (shiftedRow_gval v _ (val F r q.WS σ) (iv + tv * Ld) hin i).symm
    · intro s hs hs'
      have hlt' : rowAt ov L (tv * mc + j) + L ≤ rowAt ov L (tv * mc + (j + 1)) :=
        rowAt_lt (by omega)
      rw [hfr s hs (by omega), hfr1 s hs (by omega)]
    · intro x hx; rw [hregs x hx, hreg1 x hx]
    · intro a h1 h2; rw [harr a h1 h2, harr1 a h1 h2]
    · rw [hinp, hinp1]
    · rw [hout, hout1]

theorem macaulayRows_getElem_eq {n d E : ℕ} (vs : List (DenseInput n d K))
    (t j : ℕ) (ht : t < vs.length) (hj : j < lenM n E)
    (hu : t * lenM n E + j < (macaulayRows d E vs).length) :
    (macaulayRows d E vs)[t * lenM n E + j] =
      shiftedRow d (d + E) vs[t] ((multiplierExponents n E)[j]'hj) := by
  have h := macaulayRows_getElemOpt (E := E) vs t j hj
  rw [List.getElem?_eq_getElem ht] at h
  simp only [Option.bind_some, List.getElem?_map, List.getElem?_eq_getElem hj,
    Option.map_some] at h
  exact (List.getElem?_eq_some_iff.mp h).2

theorem macaulayRows_getElem_at {n d E : ℕ} (vs : List (DenseInput n d K)) (t j u : ℕ)
    (ht : t < vs.length) (hj : j < lenM n E) (hu : u < (macaulayRows d E vs).length)
    (he : t * lenM n E + j = u) :
    (macaulayRows d E vs)[u] = shiftedRow d (d + E) vs[t] ((multiplierExponents n E)[j]'hj) := by
  subst he
  exact macaulayRows_getElem_eq vs t j ht hj hu

/-- **The Macaulay rows.** -/
theorem mac_run (M : FieldMacros F r) (q : RNames) (mn : MNames) (hmn : mn.Valid r q)
    (n d E : ℕ) (vs : List (DenseInput n d K)) {B Sn iv ov : ℕ} {σ : Env}
    (hS : Slots F r q.WS Sn B σ) (hz : val F r q.WS σ 0 = 0)
    (hR : σ.vars mn.R = vs.length) (hi : σ.vars mn.inB = iv) (ho : σ.vars mn.oB = ov) (hov : 1 ≤ ov)
    (hlay : rowAt ov (lenL n d E) (vs.length * lenM n E) ≤ iv)
    (hfit : iv + vs.length * lenD n d ≤ Sn)
    (hRB : vs.length < B) (hmB : lenM n E < B) (hLdB : lenD n d < B) (hLB : lenL n d E < B)
    (hin : ∀ t (ht : t < vs.length) k (hk : k < lenD n d),
      val F r q.WS σ (iv + t * lenD n d + k) = read vs[t] ⟨k, hk⟩) :
    ∃ τ, Run B (macLoop M q mn n d E) σ τ (macCost M mn n d E vs.length) ∧
      Slots F r q.WS Sn B τ ∧
      (∀ u (hu : u < (macaulayRows d E vs).length) (i : Fin (lenL n d E)),
        val F r q.WS τ (rowAt ov (lenL n d E) u + i.val) = read (macaulayRows d E vs)[u] i) ∧
      (∀ s < Sn, (s < rowAt ov (lenL n d E) 0 ∨ rowAt ov (lenL n d E) (vs.length * lenM n E) ≤ s) →
        val F r q.WS τ s = val F r q.WS σ s) ∧
      (∀ x, x ∉ regNames r → x ≠ mn.t → τ.vars x = σ.vars x) ∧
      (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧
      τ.out = σ.out := by
  set L := lenL n d E with hL
  set mc := lenM n E with hmc
  set Ld := lenD n d with hLd
  have hLdef : (boundedExponents n (d + E)).length = L := rfl
  have hmcdef : (multiplierExponents n E).length = mc := rfl
  have hLddef : (boundedExponents n d).length = Ld := rfl
  have hL1 : 1 ≤ L := by rw [← hLdef, boundedExponents_length]; exact Nat.one_le_pow _ _ (by omega)
  set R := vs.length with hRdef
  have hSB := hS.slots_word
  have htS : mn.t ∉ regNames r := hmn.avoid _ (by simp [MNames.list])
  have htW : mn.t ≠ q.WS := hmn.ne_of (by intro h; simp [RNames.list, MNames.list, h])
  have hRt : mn.R ≠ mn.t := hmn.ne_of (by intro h; simp [RNames.list, MNames.list, h])
  have hRS : mn.R ∉ regNames r := hmn.avoid _ (by simp [MNames.list])
  have hit : mn.inB ≠ mn.t := hmn.ne_of (by intro h; simp [RNames.list, MNames.list, h])
  have hiS : mn.inB ∉ regNames r := hmn.avoid _ (by simp [MNames.list])
  have hr0 : rowAt ov L 0 ≤ rowAt ov L (R * mc) := rowAt_mono (Nat.zero_le _)
  have hr0' : rowAt ov L 0 = ov := rowAt_zero ov L
  have hoS : mn.oB ∉ regNames r := hmn.avoid _ (by simp [MNames.list])
  have hot : mn.oB ≠ mn.t := hmn.ne_of (by intro h; simp [RNames.list, MNames.list, h])
  let I : Env → Prop := fun τ =>
    Slots F r q.WS Sn B τ ∧ τ.vars mn.t ≤ R ∧
    (∀ x, x ∉ regNames r → x ≠ mn.t → τ.vars x = σ.vars x) ∧
    (∀ t' (htR : t' < R), t' < τ.vars mn.t → ∀ j (hj : j < mc) (i : Fin L),
      val F r q.WS τ (rowAt ov L (t' * mc + j) + i.val) =
        read (shiftedRow d (d + E) (vs[t']'htR) ((multiplierExponents n E)[j]'hj)) i) ∧
    (∀ s < Sn, (s < rowAt ov L 0 ∨ rowAt ov L (τ.vars mn.t * mc) ≤ s) →
      val F r q.WS τ s = val F r q.WS σ s) ∧
    (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧ τ.out = σ.out
  have hI0 : I (σ.setVar mn.t 0) := by
    refine ⟨Slots.setVar F r hS htS htW 0, by simp, ?_, ?_, ?_, fun _ _ _ => rfl, rfl, rfl⟩
    · intro x _ hx; simp only [vars_setVar, if_neg hx]
    · intro t' _ ht'; simp at ht'
    · intro s _ _; exact val_setVar F r htW σ 0 s
  have hRτ : ∀ τ, I τ → τ.vars mn.R = R := fun τ hτ => by rw [hτ.2.2.1 _ hRS hRt, hR]
  have hdef : ∀ τ, I τ → ∃ b, (Cond.lt (.var mn.t) (.var mn.R)).evalB B τ = some b := by
    intro τ hτ
    exact evalB_condLt_vars (by have := hτ.2.1; omega) (by rw [hRτ τ hτ]; omega)
  have hstep : ∀ τ, I τ → (Cond.lt (.var mn.t) (.var mn.R)).evalB B τ = some true →
      ∃ τ', Run B (macBody M q mn n d E) τ τ' (macStep M mn n d E) ∧ I τ' ∧
        R - τ'.vars mn.t < R - τ.vars mn.t := by
    intro τ hτ hc
    have hRτ' := hRτ τ hτ
    obtain ⟨hSτ, hle, hregs, hrows, hfr, harr, hinp, hout⟩ := hτ
    obtain ⟨tv, htv⟩ : ∃ tv, τ.vars mn.t = tv := ⟨_, rfl⟩
    rw [htv] at hle hrows hfr
    have htR : tv < R := by
      rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by rw [hRτ']; omega))] at hc
      simp only [Option.some.injEq, decide_eq_true_eq] at hc
      rw [hRτ', htv] at hc; exact hc
    have hmul : tv * mc + mc ≤ R * mc := by
      have := Nat.mul_le_mul_right mc (Nat.succ_le_of_lt htR)
      rw [Nat.succ_mul] at this; exact this
    have hmulD : tv * Ld + Ld ≤ R * Ld := by
      have := Nat.mul_le_mul_right Ld (Nat.succ_le_of_lt htR)
      rw [Nat.succ_mul] at this; exact this
    have hrA : rowAt ov L (tv * mc + mc) ≤ rowAt ov L (R * mc) := rowAt_mono hmul
    have hrB : rowAt ov L (tv * mc) ≤ rowAt ov L (tv * mc + mc) :=
      rowAt_mono (Nat.le_add_right _ _)
    have hiτ : τ.vars mn.inB = iv := by rw [hregs _ hiS hit, hi]
    have hoτ : τ.vars mn.oB = ov := by rw [hregs _ hoS hot, ho]
    obtain ⟨τ1, hr1, hS1, hrows1, hfr1, hreg1, harr1, hinp1, hout1⟩ :=
      macGathers_run M q mn hmn n d E (vs[tv]'htR) (B := B) (Sn := Sn) (tv := tv) (iv := iv) (ov := ov) hov
        hLB hmB hLdB (by omega) (by simp only [← hL, ← hmc, ← hLd]; omega)
        (by simp only [← hL, ← hmc, ← hLd]; omega)
        (multiplierExponents n E) 0 τ (by simp) (Nat.zero_le _) hSτ htv hiτ hoτ
        (by rw [hfr 0 (by omega) (Or.inl (by omega))]; exact hz)
        (fun k hk => by
          simp only [← hL, ← hmc, ← hLd] at hk ⊢
          rw [hfr _ (by omega) (Or.inr (by omega))]; exact hin tv htR k hk)
    simp only [← hL, ← hmc, ← hLd, Nat.add_zero] at hrows1 hfr1
    have ht1 : τ1.vars mn.t = tv := by rw [hreg1 _ htS, htv]
    have hinc : (plus (.var mn.t) (.lit 1)).evalB B τ1 = some (tv + 1) := by
      unfold plus
      rw [← ht1]
      exact evalB_bin (evalB_var (by rw [ht1]; omega)) (evalB_lit (by omega))
        (by change τ1.vars mn.t + 1 < B; rw [ht1]; omega)
    refine ⟨τ1.setVar mn.t (tv + 1), ?_, ⟨Slots.setVar F r hS1 htS htW _, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_⟩, ?_⟩
    · refine (hr1.seq (Run.assign hinc)).mono ?_
      unfold macStep
      simp only [plus, Expr.size]
      have : (multiplierExponents n E).length = mc := rfl
      rw [this] <;> omega
    · simp only [vars_setVar, if_true]; omega
    · intro x hx hxt
      simp only [vars_setVar, if_neg hxt]
      rw [hreg1 x hx]; exact hregs x hx hxt
    · intro t' htR' ht' j hj i
      simp only [vars_setVar, if_true] at ht'
      rw [val_setVar F r htW]
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with ht' | ht'
      · have hlt : t' * mc + j < tv * mc := by
          have := Nat.mul_le_mul_right mc (Nat.succ_le_of_lt ht')
          rw [Nat.succ_mul] at this; omega
        have hr' : rowAt ov L (t' * mc + j) + L ≤ rowAt ov L (tv * mc) := rowAt_lt hlt
        rw [hfr1 _ (by omega) (Or.inl (by omega))]
        exact hrows t' htR' ht' j hj i
      · subst ht'
        exact hrows1 j hj (Nat.zero_le _) i
    · intro s hs hs'
      simp only [vars_setVar, if_true] at hs'
      have hsucc : (tv + 1) * mc = tv * mc + mc := Nat.succ_mul tv mc
      rw [hsucc] at hs'
      rw [val_setVar F r htW, hfr1 s hs (by
        rcases hs' with h | h
        · left; have : rowAt ov L 0 ≤ rowAt ov L (tv * mc) := rowAt_mono (Nat.zero_le _)
          omega
        · right; exact h)]
      exact hfr s hs (by
        rcases hs' with h | h
        · left; exact h
        · right; omega)
    · intro a h1 h2; simp only [arrs_setVar]; rw [harr1 a h1 h2]; exact harr a h1 h2
    · simp only [inp_setVar]; rw [hinp1]; exact hinp
    · simp only [out_setVar]; rw [hout1]; exact hout
    · simp only [vars_setVar, if_true]; omega
  obtain ⟨τw, hrw, hIw, hcw⟩ := Run.while_count I (fun τ => R - τ.vars mn.t)
    (macStep M mn n d E) hdef hstep hI0
  have hRw := hRτ τw hIw
  obtain ⟨hSw, hle, hregs, hrows, hfr, harr, hinp, hout⟩ := hIw
  have hteq : τw.vars mn.t = R := by
    rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by rw [hRw]; omega))] at hcw
    simp only [Option.some.injEq, decide_eq_false_iff_not, not_lt] at hcw
    rw [hRw] at hcw; omega
  rw [hteq] at hrows hfr
  refine ⟨τw, ?_, hSw, ?_, hfr, hregs, harr, hinp, hout⟩
  · refine ((Run.assign (x := mn.t) (evalB_lit (σ := σ) (B := B) (by omega : 0 < B))).seq
      hrw).mono ?_
    simp only [vars_setVar, eq_self_iff_true, if_true, ite_true, Nat.sub_zero]
    have e2 : (Cond.lt (Expr.var mn.t) (Expr.var mn.R)).size = 3 := rfl
    rw [e2]; simp only [Expr.size]; unfold macCost; ring_nf; try omega
  · intro u hu i
    have hlen : (macaulayRows d E vs).length = R * mc := macaulayRows_length d E vs
    have hmc0 : 0 < mc := by
      rcases Nat.eq_zero_or_pos mc with h | h
      · rw [hlen, h, Nat.mul_zero] at hu; omega
      · exact h
    have hdm := Nat.div_add_mod' u mc
    have ht' : u / mc < R := by
      rw [Nat.div_lt_iff_lt_mul hmc0]; omega
    have hj' : u % mc < mc := Nat.mod_lt _ hmc0
    have key := hrows (u / mc) ht' ht' (u % mc) hj' i
    rw [hdm] at key
    rw [key]
    congr 1
    exact (macaulayRows_getElem_at (E := E) vs (u / mc) (u % mc) u ht' hj' hu hdm).symm

end Mathproof.Problem18ClaudeIMPMacaulay20261001
end

-- Module 833/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeIMPRowGather20261001
section
/-!
# Row-wise static gathers

`rgLoop M q mn Ls tbl` runs, for each of the `R` source rows (stride `Ls` from slot `inB`), the
static gather `tbl` into the output row `t` (stride `tbl.length` from slot `oB`).
`rg_run` states the result entrywise through `gval`; `targetRow` (re-embedding a dense row into a
larger box) is the instance `targetTbl`, see `target_run`.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Mathproof.Problem18ClaudeIMPRowGather20261001

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18IMPFieldPresentation20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeFieldMacros20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ClaudeIMPAxpy20261001
open Mathproof.Problem18ClaudeIMPGather20261001
open Mathproof.Problem18ClaudeIMPMacaulay20261001
open Mathproof.Problem18MacaulayAlgorithm20260930
open Mathproof.Problem18DenseMonomialEnumeration20260930
open Mathproof.Meta.Problem18BoundedControlledDicksonEnumeration20260930
open Mathproof.Problem18EffectiveEliminationBackend20261001
open Problem18ArrayElimination20260929

/-- Output row `t` of width `Lo` from slot `oB`. -/
def rgDst (mn : MNames) (Lo : ℕ) : Expr := plus (.var mn.oB) (.bin .mul (.var mn.t) (.lit Lo))

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {F : FieldPresentation K}
  {r : FieldNames}

def rgBody (M : FieldMacros F r) (q : RNames) (mn : MNames) (Ls : ℕ) (tbl : List (Option ℕ)) :
    Com :=
  .seq (gatherCom M q (macSrc mn Ls) (rgDst mn tbl.length) tbl 0)
    (.assign mn.t (plus (.var mn.t) (.lit 1)))

def rgLoop (M : FieldMacros F r) (q : RNames) (mn : MNames) (Ls : ℕ) (tbl : List (Option ℕ)) :
    Com :=
  .seq (.assign mn.t (.lit 0)) (.while (.lt (.var mn.t) (.var mn.R)) (rgBody M q mn Ls tbl))

def rgStep (M : FieldMacros F r) (mn : MNames) (Ls : ℕ) (tbl : List (Option ℕ)) : ℕ :=
  gatherCost M (macSrc mn Ls) (rgDst mn tbl.length) tbl.length + 4

def rgCost (M : FieldMacros F r) (mn : MNames) (Ls : ℕ) (tbl : List (Option ℕ)) (R : ℕ) : ℕ :=
  2 + (4 + rgStep M mn Ls tbl) * R + 4

theorem evalB_rgDst {B : ℕ} {σ : Env} (mn : MNames) {ov Lo tv : ℕ} (ht : σ.vars mn.t = tv)
    (ho : σ.vars mn.oB = ov) (hlt : ov + tv * Lo < B) (htB : tv < B) (hLB : Lo < B)
    (hL1 : 1 ≤ Lo) :
    (rgDst mn Lo).evalB B σ = some (ov + tv * Lo) := by
  unfold rgDst plus
  have h1 : (Expr.var mn.oB).evalB B σ = some ov := by rw [← ho]; exact evalB_var (by omega)
  have h2 : (Expr.var mn.t).evalB B σ = some tv := by rw [← ht]; exact evalB_var (by omega)
  have h3 : (Expr.bin .mul (.var mn.t) (.lit Lo)).evalB B σ = some (tv * Lo) :=
    evalB_bin h2 (evalB_lit hLB) (by change tv * Lo < B; omega)
  exact evalB_bin h1 h3 (by change ov + tv * Lo < B; exact hlt)

theorem gval_congr {g1 g2 : ℕ → K} {sv : ℕ} {o : Option ℕ}
    (h : ∀ k, o = some k → g1 (sv + k) = g2 (sv + k)) : gval g1 sv o = gval g2 sv o := by
  cases o with
  | none => rfl
  | some k => exact h k rfl

/-- **Row-wise gathers.** -/
theorem rg_run (M : FieldMacros F r) (q : RNames) (mn : MNames) (hmn : mn.Valid r q) (Ls : ℕ)
    (tbl : List (Option ℕ)) (htbl : ∀ k, some k ∈ tbl → k < Ls) (hL1 : 1 ≤ tbl.length)
    {B Sn iv ov R : ℕ} {σ : Env} (hS : Slots F r q.WS Sn B σ) (hz : val F r q.WS σ 0 = 0)
    (hR : σ.vars mn.R = R) (hi : σ.vars mn.inB = iv) (ho : σ.vars mn.oB = ov) (hov : 1 ≤ ov)
    (hlay : ov + R * tbl.length ≤ iv) (hfit : iv + R * Ls ≤ Sn)
    (hRB : R < B) (hLsB : Ls < B) (hLoB : tbl.length < B) :
    ∃ τ, Run B (rgLoop M q mn Ls tbl) σ τ (rgCost M mn Ls tbl R) ∧ Slots F r q.WS Sn B τ ∧
      (∀ u < R, ∀ j (hj : j < tbl.length),
        val F r q.WS τ (ov + u * tbl.length + j) = gval (val F r q.WS σ) (iv + u * Ls) tbl[j]) ∧
      (∀ s < Sn, (s < ov ∨ ov + R * tbl.length ≤ s) → val F r q.WS τ s = val F r q.WS σ s) ∧
      (∀ x, x ∉ regNames r → x ≠ mn.t → τ.vars x = σ.vars x) ∧
      (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧
      τ.out = σ.out := by
  have hSB := hS.slots_word
  have htS : mn.t ∉ regNames r := hmn.avoid _ (by simp [MNames.list])
  have htW : mn.t ≠ q.WS := hmn.ne_of (by intro h; simp [RNames.list, MNames.list, h])
  have hRt : mn.R ≠ mn.t := hmn.ne_of (by intro h; simp [RNames.list, MNames.list, h])
  have hRS : mn.R ∉ regNames r := hmn.avoid _ (by simp [MNames.list])
  have hit : mn.inB ≠ mn.t := hmn.ne_of (by intro h; simp [RNames.list, MNames.list, h])
  have hiS : mn.inB ∉ regNames r := hmn.avoid _ (by simp [MNames.list])
  have hoS : mn.oB ∉ regNames r := hmn.avoid _ (by simp [MNames.list])
  have hot : mn.oB ≠ mn.t := hmn.ne_of (by intro h; simp [RNames.list, MNames.list, h])
  have hl : ∀ x ∈ [mn.t, mn.inB, mn.oB], x ∉ regNames r := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact htS
    · exact hiS
    · exact hoS
  have hsp : VarsIn [mn.t, mn.inB, mn.oB] (macSrc mn Ls) := by simp [VarsIn, macSrc, plus]
  have hdp : VarsIn [mn.t, mn.inB, mn.oB] (rgDst mn tbl.length) := by simp [VarsIn, rgDst, plus]
  let I : Env → Prop := fun τ =>
    Slots F r q.WS Sn B τ ∧ τ.vars mn.t ≤ R ∧
    (∀ x, x ∉ regNames r → x ≠ mn.t → τ.vars x = σ.vars x) ∧
    (∀ u < τ.vars mn.t, ∀ j (hj : j < tbl.length),
      val F r q.WS τ (ov + u * tbl.length + j) = gval (val F r q.WS σ) (iv + u * Ls) (tbl[j]'hj)) ∧
    (∀ s < Sn, (s < ov ∨ ov + τ.vars mn.t * tbl.length ≤ s) → val F r q.WS τ s = val F r q.WS σ s) ∧
    (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧ τ.out = σ.out
  have hI0 : I (σ.setVar mn.t 0) := by
    refine ⟨Slots.setVar F r hS htS htW 0, by simp, ?_, ?_, ?_, fun _ _ _ => rfl, rfl, rfl⟩
    · intro x _ hx; simp only [vars_setVar, if_neg hx]
    · intro u hu; simp at hu
    · intro s _ _; exact val_setVar F r htW σ 0 s
  have hRτ : ∀ τ, I τ → τ.vars mn.R = R := fun τ hτ => by rw [hτ.2.2.1 _ hRS hRt, hR]
  have hdef : ∀ τ, I τ → ∃ b, (Cond.lt (.var mn.t) (.var mn.R)).evalB B τ = some b := by
    intro τ hτ
    exact evalB_condLt_vars (by have := hτ.2.1; omega) (by rw [hRτ τ hτ]; omega)
  have hstep : ∀ τ, I τ → (Cond.lt (.var mn.t) (.var mn.R)).evalB B τ = some true →
      ∃ τ', Run B (rgBody M q mn Ls tbl) τ τ' (rgStep M mn Ls tbl) ∧ I τ' ∧
        R - τ'.vars mn.t < R - τ.vars mn.t := by
    intro τ hτ hc
    have hRτ' := hRτ τ hτ
    obtain ⟨hSτ, hle, hregs, hrows, hfr, harr, hinp, hout⟩ := hτ
    obtain ⟨tv, htv⟩ : ∃ tv, τ.vars mn.t = tv := ⟨_, rfl⟩
    rw [htv] at hle hrows hfr
    have htR : tv < R := by
      rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by rw [hRτ']; omega))] at hc
      simp only [Option.some.injEq, decide_eq_true_eq] at hc
      rw [hRτ', htv] at hc; exact hc
    have hmulO : tv * tbl.length + tbl.length ≤ R * tbl.length := by
      have := Nat.mul_le_mul_right tbl.length (Nat.succ_le_of_lt htR)
      rw [Nat.succ_mul] at this; exact this
    have hmulS : tv * Ls + Ls ≤ R * Ls := by
      have := Nat.mul_le_mul_right Ls (Nat.succ_le_of_lt htR)
      rw [Nat.succ_mul] at this; exact this
    have hiτ : τ.vars mn.inB = iv := by rw [hregs _ hiS hit, hi]
    have hoτ : τ.vars mn.oB = ov := by rw [hregs _ hoS hot, ho]
    have hsv := evalB_macSrc (B := B) (Ld := Ls) mn hiτ htv (by omega) (by omega) hLsB
    have hdv := evalB_rgDst (B := B) (Lo := tbl.length) mn htv hoτ (by omega) (by omega) hLoB hL1
    obtain ⟨τ1, hr1, hS1, hv1, hfr1, hreg1, harr1, hinp1, hout1⟩ :=
      gather_run M q [mn.t, mn.inB, mn.oB] hl (macSrc mn Ls) (rgDst mn tbl.length) hsp hdp tbl 0 τ hSτ hsv
        hdv (by rw [hfr 0 (by omega) (Or.inl (by omega))]; exact hz) (by omega)
        (by omega)
        (fun k hk => by
          have := htbl k hk
          constructor
          · omega
          · right; omega)
    have ht1 : τ1.vars mn.t = tv := by rw [hreg1 _ htS, htv]
    have hinc : (plus (.var mn.t) (.lit 1)).evalB B τ1 = some (tv + 1) := by
      unfold plus
      rw [← ht1]
      exact evalB_bin (evalB_var (by rw [ht1]; omega)) (evalB_lit (by omega))
        (by change τ1.vars mn.t + 1 < B; rw [ht1]; omega)
    refine ⟨τ1.setVar mn.t (tv + 1), ?_, ⟨Slots.setVar F r hS1 htS htW _, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_⟩, ?_⟩
    · refine (hr1.seq (Run.assign hinc)).mono ?_
      unfold rgStep
      simp only [plus, Expr.size]
      omega
    · simp only [vars_setVar, if_true]; omega
    · intro x hx hxt
      simp only [vars_setVar, if_neg hxt]
      rw [hreg1 x hx]; exact hregs x hx hxt
    · intro u hu j hj
      simp only [vars_setVar, if_true] at hu
      rw [val_setVar F r htW]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu | hu
      · have hlt : u * tbl.length + tbl.length ≤ tv * tbl.length := by
          have := Nat.mul_le_mul_right tbl.length (Nat.succ_le_of_lt hu)
          rw [Nat.succ_mul] at this; exact this
        rw [hfr1 _ (by omega) (Or.inl (by omega))]
        exact hrows u hu j hj
      · subst hu
        have := hv1 j hj
        rw [Nat.add_zero] at this
        rw [this]
        apply gval_congr
        intro k hk
        have := htbl k (by rw [← hk]; exact List.getElem_mem _)
        exact hfr _ (by omega) (Or.inr (by omega))
    · intro s hs hs'
      simp only [vars_setVar, if_true] at hs'
      have hsucc : (tv + 1) * tbl.length = tv * tbl.length + tbl.length := Nat.succ_mul tv tbl.length
      rw [hsucc] at hs'
      rw [val_setVar F r htW, hfr1 s hs (by omega)]
      exact hfr s hs (by omega)
    · intro a h1 h2; simp only [arrs_setVar]; rw [harr1 a h1 h2]; exact harr a h1 h2
    · simp only [inp_setVar]; rw [hinp1]; exact hinp
    · simp only [out_setVar]; rw [hout1]; exact hout
    · simp only [vars_setVar, if_true]; omega
  obtain ⟨τw, hrw, hIw, hcw⟩ := Run.while_count I (fun τ => R - τ.vars mn.t)
    (rgStep M mn Ls tbl) hdef hstep hI0
  have hRw := hRτ τw hIw
  obtain ⟨hSw, hle, hregs, hrows, hfr, harr, hinp, hout⟩ := hIw
  have hteq : τw.vars mn.t = R := by
    rw [evalB_condLt (evalB_var (by omega)) (evalB_var (by rw [hRw]; omega))] at hcw
    simp only [Option.some.injEq, decide_eq_false_iff_not, not_lt] at hcw
    rw [hRw] at hcw; omega
  rw [hteq] at hrows hfr
  refine ⟨τw, ?_, hSw, fun u hu j hj => hrows u hu j hj, hfr, hregs, harr, hinp, hout⟩
  refine ((Run.assign (x := mn.t) (evalB_lit (σ := σ) (B := B) (by omega : 0 < B))).seq
    hrw).mono ?_
  have h0 : (σ.setVar mn.t 0).vars mn.t = 0 := by simp
  have e1 : (Expr.lit 0).size = 1 := rfl
  have e2 : (Cond.lt (Expr.var mn.t) (Expr.var mn.R)).size = 3 := rfl
  rw [h0, Nat.sub_zero, e1, e2, show (1 : ℕ) + 3 = 4 from rfl]
  unfold rgCost
  omega

/-! ### Re-embedding rows into a larger box -/

/-- The static table of `targetRow t Bd`. -/
def targetTbl (n t Bd : ℕ) : List (Option ℕ) :=
  (boundedExponents n Bd).map fun b =>
    if (boundedExponents n t).idxOf b < (boundedExponents n t).length then
      some ((boundedExponents n t).idxOf b) else none

theorem targetTbl_length (n t Bd : ℕ) : (targetTbl n t Bd).length = (boundedExponents n Bd).length := by
  simp [targetTbl]

theorem targetTbl_some_lt {n t Bd k : ℕ} (h : some k ∈ targetTbl n t Bd) :
    k < (boundedExponents n t).length := by
  simp only [targetTbl, List.mem_map] at h
  obtain ⟨b, _, hb⟩ := h
  split_ifs at hb with h1
  · cases hb; exact h1

theorem targetRow_gval {n t Bd : ℕ} (v : DenseInput n t K) (g : ℕ → K) (sv : ℕ)
    (hg : ∀ k (hk : k < (boundedExponents n t).length), g (sv + k) = read v ⟨k, hk⟩)
    (i : Fin (boundedExponents n Bd).length) :
    read (targetRow t Bd v) i =
      gval g sv ((targetTbl n t Bd)[i.val]'(by rw [targetTbl_length]; exact i.isLt)) := by
  simp only [targetRow, read_ofFn, targetTbl, List.getElem_map]
  split_ifs with h
  · simp only [gval, inputCoefficient, dif_pos h]
    rw [hg _ h]; rfl
  · simp only [gval, inputCoefficient, dif_neg h]

/-- **Re-embedding loaded rows into a larger box.**  Row `u` of `vs` (stride
`(boundedExponents n t).length` from `iv`) becomes `targetRow t Bd vs[u]` at
`ov + u * (boundedExponents n Bd).length`; entry `j` is the coefficient of
`(boundedExponents n Bd)[j]`. -/
theorem target_run (M : FieldMacros F r) (q : RNames) (mn : MNames) (hmn : mn.Valid r q)
    (n t Bd : ℕ) (vs : List (DenseInput n t K)) {B Sn iv ov : ℕ} {σ : Env}
    (hS : Slots F r q.WS Sn B σ) (hz : val F r q.WS σ 0 = 0)
    (hR : σ.vars mn.R = vs.length) (hi : σ.vars mn.inB = iv) (ho : σ.vars mn.oB = ov)
    (hov : 1 ≤ ov) (hlay : ov + vs.length * (boundedExponents n Bd).length ≤ iv)
    (hfit : iv + vs.length * (boundedExponents n t).length ≤ Sn)
    (hRB : vs.length < B) (hLsB : (boundedExponents n t).length < B)
    (hLoB : (boundedExponents n Bd).length < B)
    (hin : ∀ u (hu : u < vs.length) k (hk : k < (boundedExponents n t).length),
      val F r q.WS σ (iv + u * (boundedExponents n t).length + k) = read vs[u] ⟨k, hk⟩) :
    ∃ τ, Run B (rgLoop M q mn (boundedExponents n t).length (targetTbl n t Bd)) σ τ
        (rgCost M mn (boundedExponents n t).length (targetTbl n t Bd) vs.length) ∧
      Slots F r q.WS Sn B τ ∧
      (∀ u (hu : u < vs.length) (j : Fin (boundedExponents n Bd).length),
        val F r q.WS τ (ov + u * (boundedExponents n Bd).length + j.val) =
          read (targetRow t Bd vs[u]) j) ∧
      (∀ s < Sn, (s < ov ∨ ov + vs.length * (boundedExponents n Bd).length ≤ s) →
        val F r q.WS τ s = val F r q.WS σ s) ∧
      (∀ x, x ∉ regNames r → x ≠ mn.t → τ.vars x = σ.vars x) ∧
      (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧
      τ.out = σ.out := by
  have hlen := targetTbl_length n t Bd
  have hL1 : 1 ≤ (targetTbl n t Bd).length := by
    rw [hlen, boundedExponents_length]; exact Nat.one_le_pow _ _ (by omega)
  obtain ⟨τ, hr, hSτ, hv, hfr, hreg, harr, hinp, hout⟩ :=
    rg_run M q mn hmn (boundedExponents n t).length (targetTbl n t Bd)
      (fun k hk => targetTbl_some_lt hk) hL1 hS hz hR hi ho hov (by rw [hlen]; exact hlay) hfit
      hRB hLsB (by rw [hlen]; exact hLoB)
  refine ⟨τ, hr, hSτ, ?_, ?_, hreg, harr, hinp, hout⟩
  · intro u hu j
    have h1 := hv u hu j.val (by rw [hlen]; exact j.isLt)
    have hidx : ov + u * (boundedExponents n Bd).length + j.val =
        ov + u * (targetTbl n t Bd).length + j.val := by rw [hlen]
    rw [hidx, h1, targetRow_gval vs[u] (val F r q.WS σ) (iv + u * (boundedExponents n t).length)
      (fun k hk => hin u hu k hk) j]
  · intro s hs h
    exact hfr s hs (by rw [hlen]; exact h)

end Mathproof.Problem18ClaudeIMPRowGather20261001
end

-- Module 834/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeIMPConsts20261001
section
/-!
# Static constant rows

`constsCom r q ci dst vals i₀` is straight-line code writing the small constants `vals` into the
slots `dst + i₀ + t`.
-/

set_option autoImplicit false

namespace Mathproof.Problem18ClaudeIMPConsts20261001

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18IMPFieldPresentation20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeFieldMacros20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ClaudeIMPAxpy20261001
open Mathproof.Problem18ClaudeIMPConst20261001

variable {K : Type} [Field K] [Fintype K] {F : FieldPresentation K} {r : FieldNames}

def constsCom (r : FieldNames) (q : RNames) (ci : String) (dst : Expr) : List ℕ → ℕ → Com
  | [], _ => .skip
  | v :: vs, i => .seq (constLoad r q ci (plus dst (.lit i)) v) (constsCom r q ci dst vs (i + 1))

def constsCost (dst : Expr) (e L : ℕ) : ℕ := L * constCost (plus dst (.lit 0)) e + 1

theorem constCost_lit (dst : Expr) (i e : ℕ) :
    constCost (plus dst (.lit i)) e = constCost (plus dst (.lit 0)) e := rfl

/-- **Static constants.** -/
theorem consts_run (q : RNames) (ci : String) (hciS : ci ∉ regNames r) (hciW : ci ≠ q.WS)
    (l : List String) (hl : ∀ x ∈ l, x ≠ ci) (dst : Expr) (hdp : VarsIn l dst) {B Sn dv : ℕ} :
    ∀ (vals : List ℕ) (i₀ : ℕ) (σ : Env), Slots F r q.WS Sn B σ → dst.evalB B σ = some dv →
      dv + i₀ + vals.length ≤ Sn → (∀ v ∈ vals, v < F.p) →
      ∃ τ, Run B (constsCom r q ci dst vals i₀) σ τ (constsCost dst F.e vals.length) ∧
        Slots F r q.WS Sn B τ ∧
        (∀ t (ht : t < vals.length), val F r q.WS τ (dv + i₀ + t) = ((vals[t] : ℕ) : K)) ∧
        (∀ s < Sn, (s < dv + i₀ ∨ dv + i₀ + vals.length ≤ s) →
          val F r q.WS τ s = val F r q.WS σ s) ∧
        (∀ x, x ≠ ci → τ.vars x = σ.vars x) ∧
        (∀ a, a ≠ r.mem → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧ τ.out = σ.out := by
  intro vals
  induction vals with
  | nil =>
    intro i₀ σ hS _ _ _
    exact ⟨σ, Run.skip.mono (by simp [constsCost]), hS, fun t ht => by simp at ht,
      fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons v vs ih =>
    intro i₀ σ hS hdv hfit hp
    have hSB := hS.slots_word
    simp only [List.length_cons] at hfit
    have hpe : (plus dst (.lit i₀)).evalB B σ = some (dv + i₀) := by
      unfold plus; exact evalB_bin hdv (evalB_lit (by omega)) (by change dv + i₀ < B; omega)
    obtain ⟨τ1, hr1, hS1, hv1, ho1, hreg1, harr1, hinp1, hout1⟩ :=
      const_run (F := F) q ci hciS hciW l hl (plus dst (.lit i₀)) ⟨hdp, trivial⟩ hS hpe
        (by omega) (hp v (by simp))
    have hdv1 : dst.evalB B τ1 = some dv := by
      rw [evalB_congr_varsIn (fun x hx => hreg1 x (hl x hx)) dst hdp]; exact hdv
    obtain ⟨τ, hr, hSτ, hvals, hfr, hregs, harr, hinp, hout⟩ :=
      ih (i₀ + 1) τ1 hS1 hdv1 (by omega) (fun w hw => hp w (List.mem_cons_of_mem _ hw))
    refine ⟨τ, ?_, hSτ, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine (hr1.seq hr).mono ?_
      rw [constCost_lit]
      unfold constsCost
      simp only [List.length_cons]
      nlinarith
    · intro t ht
      cases t with
      | zero =>
        rw [hfr _ (by omega) (Or.inl (by omega)), Nat.add_zero, hv1]
        simp
      | succ t =>
        rw [show dv + i₀ + (t + 1) = dv + (i₀ + 1) + t by omega, hvals t (by simpa using ht)]
        simp
    · intro s hs hs'
      simp only [List.length_cons] at hs'
      rw [hfr s hs (by omega), ho1 s hs (by omega)]
    · intro x hx; rw [hregs x hx, hreg1 x hx]
    · intro a h1; rw [harr a h1, harr1 a h1]
    · rw [hinp, hinp1]
    · rw [hout, hout1]

end Mathproof.Problem18ClaudeIMPConsts20261001
end

-- Module 835/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeIMPGeometric20261001
section
/-!
# Geometric feasibility as a program

`geoCom M q gn n d` builds the Macaulay rows of the dense input rows (stride `lenD n d` from slot
`inB`) at the uniform shift `E = 2 d 2^(controlledDepth n d)`, writes `constantRow` into slots
`5, …`, reduces, and zero-tests the residual into register `z`.

`geo_run`: `z = 1` exactly when `(geometricFeasible d vs).1`.
-/

set_option autoImplicit false
set_option maxHeartbeats 8000000

namespace Mathproof.Problem18ClaudeIMPGeometric20261001

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18IMPFieldPresentation20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeFieldMacros20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ClaudeIMPAxpy20261001
open Mathproof.Problem18ClaudeIMPPivot20261001
open Mathproof.Problem18ClaudeIMPElim20261001
open Mathproof.Problem18ClaudeIMPReduce20261001
open Mathproof.Problem18ClaudeIMPZero20261001
open Mathproof.Problem18ClaudeIMPConsts20261001
open Mathproof.Problem18ClaudeIMPMacaulayMath20261001
open Mathproof.Problem18ClaudeIMPMacaulay20261001
open Mathproof.Problem18MacaulayAlgorithm20260930
open Mathproof.Problem18GeometricEmptinessAlgorithm20260930
open Mathproof.Problem18DenseMonomialEnumeration20260930
open Mathproof.Meta.Problem18BoundedControlledDicksonEnumeration20260930
open Problem18ArrayElimination20260929 Problem18Elimination20260929

/-- The uniform Macaulay shift. -/
def geoE (n d : ℕ) : ℕ := 2 * d * 2 ^ (controlledDepth n d)

/-- The constant row as small naturals. -/
def constTbl (n B : ℕ) : List ℕ := (boundedExponents n B).map fun b => if b = 0 then 1 else 0

/-- Registers: the Macaulay loop's and the zero test's. -/
structure GNames where
  t : String
  R : String
  inB : String
  oB : String
  z : String
  k : String

def GNames.list (gn : GNames) : List String := [gn.t, gn.R, gn.inB, gn.oB, gn.z, gn.k]

def GNames.mn (gn : GNames) : MNames := ⟨gn.t, gn.R, gn.inB, gn.oB⟩

structure GNames.Valid (r : FieldNames) (q : RNames) (gn : GNames) : Prop where
  nodup : (q.list ++ gn.list).Nodup
  avoid : ∀ x ∈ gn.list, x ∉ regNames r

theorem GNames.Valid.ne_of {r : FieldNames} {q : RNames} {gn : GNames} (h : gn.Valid r q)
    {x y : String} (hxy : x = y → ¬ (q.list ++ gn.list).Nodup) : x ≠ y := fun e => hxy e h.1

theorem GNames.Valid.mn {r : FieldNames} {q : RNames} {gn : GNames} (h : gn.Valid r q) :
    gn.mn.Valid r q := by
  refine ⟨?_, ?_⟩
  · have := h.nodup
    simp only [GNames.list, MNames.list, GNames.mn] at this ⊢
    have hs : (q.list ++ [gn.t, gn.R, gn.inB, gn.oB]).Sublist
        (q.list ++ [gn.t, gn.R, gn.inB, gn.oB, gn.z, gn.k]) :=
      List.Sublist.append_left (by simp) _
    exact this.sublist hs
  · intro x hx
    exact h.avoid x (by simp only [MNames.list, GNames.mn, List.mem_cons] at hx; simp [GNames.list]; tauto)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {F : FieldPresentation K}
  {r : FieldNames}

/-- The feasibility routine. -/
def geoCom (M : FieldMacros F r) (q : RNames) (gn : GNames) (n d : ℕ) : Com :=
  .seq (.assign gn.oB (.lit (5 + lenL n d (geoE n d))))
  (.seq (macLoop M q gn.mn n d (geoE n d))
  (.seq (constsCom r q gn.t (.lit 5) (constTbl n (d + geoE n d)) 0)
  (.seq (.assign q.N (.lit (lenL n d (geoE n d))))
  (.seq (.assign q.n (.lit (lenL n d (geoE n d))))
  (.seq (.assign q.c (.bin .mul (.var gn.R) (.lit (lenM n (geoE n d)))))
  (.seq (reduceLoop M q)
    (zeroTest M q gn.z gn.k)))))))

def geoCost (M : FieldMacros F r) (q : RNames) (gn : GNames) (n d e R : ℕ) : ℕ :=
  2 + macCost M gn.mn n d (geoE n d) R + constsCost (.lit 5) e (lenL n d (geoE n d)) + 2 + 2 + 4 +
    reduceCost M q (lenL n d (geoE n d)) (lenL n d (geoE n d)) (R * lenM n (geoE n d)) +
    zeroCost M (lenL n d (geoE n d))

/-- The registers the routine changes. -/
def geoMoving (q : RNames) (gn : GNames) : List String :=
  [q.N, q.n, q.c, q.u, q.w, q.j, q.i, q.pv, q.f, gn.t, gn.oB, gn.z, gn.k]

theorem castLE_refl_id (N : ℕ) : (Fin.castLE (le_refl N) : Fin N → Fin N) = id := by
  funext i; rfl

/-- **Geometric feasibility.** -/
theorem geo_run (M : FieldMacros F r) (q : RNames) (hq : q.Valid r) (gn : GNames)
    (hg : gn.Valid r q) (n d : ℕ) (vs : List (DenseInput n d K)) {B Sn iv : ℕ} {σ : Env}
    (hS : Slots F r q.WS Sn B σ) (hz : val F r q.WS σ 0 = 0)
    (hR : σ.vars gn.R = vs.length) (hi : σ.vars gn.inB = iv)
    (hlay : rowStart (lenL n d (geoE n d)) (vs.length * lenM n (geoE n d)) ≤ iv)
    (hfit : iv + vs.length * lenD n d ≤ Sn)
    (hRB : vs.length < B) (hmB : lenM n (geoE n d) < B) (hLdB : lenD n d < B)
    (hin : ∀ t (ht : t < vs.length) k (hk : k < lenD n d),
      val F r q.WS σ (iv + t * lenD n d + k) = read vs[t] ⟨k, hk⟩) :
    ∃ τ, Run B (geoCom M q gn n d) σ τ (geoCost M q gn n d F.e vs.length) ∧
      Slots F r q.WS Sn B τ ∧
      (τ.vars gn.z = 1 ↔ (geometricFeasible d vs).1 = true) ∧ τ.vars gn.z ≤ 1 ∧
      (∀ s < Sn, (s = 0 ∨ rowStart (lenL n d (geoE n d)) (vs.length * lenM n (geoE n d)) ≤ s) →
        val F r q.WS τ s = val F r q.WS σ s) ∧
      (∀ y, y ∉ regNames r → y ∉ geoMoving q gn → τ.vars y = σ.vars y) ∧
      (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧
      τ.out = σ.out := by
  set E := geoE n d with hE
  set L := lenL n d E with hL
  set mc := lenM n E with hmc
  set R := vs.length with hRdef
  have hSB := hS.slots_word
  have hr0 : rowStart L 0 ≤ rowStart L (R * mc) := rowStart_mono (Nat.zero_le _)
  have hr0' : rowStart L 0 = 5 + L := by unfold rowStart; omega
  have hp2 := F.prime.two_le
  -- names
  have htS : gn.t ∉ regNames r := hg.avoid _ (by simp [GNames.list])
  have hzS : gn.z ∉ regNames r := hg.avoid _ (by simp [GNames.list])
  have hkS : gn.k ∉ regNames r := hg.avoid _ (by simp [GNames.list])
  have hRS : gn.R ∉ regNames r := hg.avoid _ (by simp [GNames.list])
  have rNS : q.N ∉ regNames r := hq.2 _ (by simp [RNames.list])
  have rnS : q.n ∉ regNames r := hq.2 _ (by simp [RNames.list])
  have rcS : q.c ∉ regNames r := hq.2 _ (by simp [RNames.list])
  have htW : gn.t ≠ q.WS := hg.ne_of (by intro h; simp [RNames.list, GNames.list, h])
  have nNW : q.N ≠ q.WS := hg.ne_of (by intro h; simp [RNames.list, GNames.list, h])
  have nnW : q.n ≠ q.WS := hg.ne_of (by intro h; simp [RNames.list, GNames.list, h])
  have ncW : q.c ≠ q.WS := hg.ne_of (by intro h; simp [RNames.list, GNames.list, h])
  have nzk : gn.z ≠ gn.k := hg.ne_of (by intro h; simp [RNames.list, GNames.list, h])
  have nzW : gn.z ≠ q.WS := hg.ne_of (by intro h; simp [RNames.list, GNames.list, h])
  have nkW : gn.k ≠ q.WS := hg.ne_of (by intro h; simp [RNames.list, GNames.list, h])
  have nzN : gn.z ≠ q.N := hg.ne_of (by intro h; simp [RNames.list, GNames.list, h])
  have nkN : gn.k ≠ q.N := hg.ne_of (by intro h; simp [RNames.list, GNames.list, h])
  have nRt : gn.R ≠ gn.t := hg.ne_of (by intro h; simp [RNames.list, GNames.list, h])
  have nNn : q.N ≠ q.n := hq.ne_of (by intro h; simp [RNames.list, h])
  have nNc : q.N ≠ q.c := hq.ne_of (by intro h; simp [RNames.list, h])
  have nnc : q.n ≠ q.c := hq.ne_of (by intro h; simp [RNames.list, h])
  have hmov : ∀ y, y ∉ geoMoving q gn → y ≠ q.N ∧ y ≠ q.n ∧ y ≠ q.c ∧ y ≠ q.u ∧ y ≠ q.w ∧
      y ≠ q.j ∧ y ≠ q.i ∧ y ≠ q.pv ∧ y ≠ q.f ∧ y ≠ gn.t ∧ y ≠ gn.oB ∧ y ≠ gn.z ∧ y ≠ gn.k := by
    intro y hy
    simp only [geoMoving, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    exact hy
  -- phase 0: the output base
  have hoS : gn.oB ∉ regNames r := hg.avoid _ (by simp [GNames.list])
  have hoW : gn.oB ≠ q.WS := hg.ne_of (by intro h; simp [RNames.list, GNames.list, h])
  have nRo : gn.R ≠ gn.oB := hg.ne_of (by intro h; simp [RNames.list, GNames.list, h])
  have nio : gn.inB ≠ gn.oB := hg.ne_of (by intro h; simp [RNames.list, GNames.list, h])
  have hra : ∀ u, rowAt (5 + L) L u = rowStart L u := fun u => by unfold rowAt rowStart; omega
  have hLB : L < B := by omega
  set σ0 := σ.setVar gn.oB (5 + L) with hσ0
  have hS0 : Slots F r q.WS Sn B σ0 := Slots.setVar F r hS hoS hoW _
  have hv0 : ∀ s, val F r q.WS σ0 s = val F r q.WS σ s := fun s => val_setVar F r hoW σ _ s
  -- phase 1: Macaulay rows
  obtain ⟨τ1, hr1, hS1, hrows1, hfr1, hreg1, harr1, hinp1, hout1⟩ :=
    mac_run (ov := 5 + L) M q gn.mn hg.mn n d E vs hS0 (by rw [hv0]; exact hz)
      (by show σ0.vars gn.R = _; rw [hσ0, vars_setVar, if_neg nRo]; exact hR)
      (by show σ0.vars gn.inB = _; rw [hσ0, vars_setVar, if_neg nio]; exact hi)
      (by show σ0.vars gn.oB = _; rw [hσ0, vars_setVar, if_pos rfl]) (by omega) (by rw [hra]; exact hlay) hfit hRB hmB hLdB hLB
      (fun t ht k hk => by rw [hv0]; exact hin t ht k hk)
  simp only [← hL, ← hmc, ← hRdef, GNames.mn] at hrows1 hfr1 hreg1
  simp only [hra] at hrows1 hfr1
  -- phase 2: the constant row
  have hcv : ∀ v ∈ constTbl n (d + E), v < F.p := by
    intro v hv
    simp only [constTbl, List.mem_map] at hv
    obtain ⟨b, _, rfl⟩ := hv
    split_ifs <;> omega
  have hclen : (constTbl n (d + E)).length = L := by simp [constTbl, hL, lenL]
  obtain ⟨τ2, hr2, hS2, hv2, hfr2, hreg2, harr2, hinp2, hout2⟩ :=
    consts_run (F := F) q gn.t htS htW [] (by simp) (.lit 5) trivial (constTbl n (d + E)) 0 τ1 hS1
      (evalB_lit (by omega)) (by rw [hclen]; omega) hcv
  rw [hclen] at hfr2
  -- phase 3: registers
  have hRτ2 : τ2.vars gn.R = R := by
    rw [hreg2 _ nRt, hreg1 _ hRS nRt, hσ0, vars_setVar, if_neg nRo, hR]
  have hmcB : R * mc < B := by
    have hL1 : 1 ≤ L := by rw [hL, lenL, boundedExponents_length]; exact Nat.one_le_pow _ _ (by omega)
    have := Nat.le_mul_of_pos_right (R * mc) hL1
    have : R * mc ≤ rowStart L (R * mc) := by unfold rowStart; omega
    omega
  have eRm : (Expr.bin .mul (.var gn.R) (.lit mc)).evalB B ((τ2.setVar q.N L).setVar q.n L) =
      some (R * mc) := by
    have h1 : ((τ2.setVar q.N L).setVar q.n L).vars gn.R = R := by
      simp only [vars_setVar]
      rw [if_neg (hg.ne_of (by intro h; simp [RNames.list, GNames.list, h])),
        if_neg (hg.ne_of (by intro h; simp [RNames.list, GNames.list, h])), hRτ2]
    exact evalB_bin (by rw [← h1]; exact evalB_var (by rw [h1]; omega)) (evalB_lit hmB)
      (by change R * mc < B; exact hmcB)
  set σ3 := ((τ2.setVar q.N L).setVar q.n L).setVar q.c (R * mc) with hσ3
  have hS3 : Slots F r q.WS Sn B σ3 :=
    Slots.setVar F r (Slots.setVar F r (Slots.setVar F r hS2 rNS nNW _) rnS nnW _) rcS ncW _
  have hv3 : ∀ s, val F r q.WS σ3 s = val F r q.WS τ2 s := fun s => by
    rw [hσ3, val_setVar F r ncW, val_setVar F r nnW, val_setVar F r nNW]
  have hN3 : σ3.vars q.N = L := by simp [hσ3, nNn, nNc]
  have hn3 : σ3.vars q.n = L := by simp [hσ3, nnc]
  have hc3 : σ3.vars q.c = R * mc := by simp [hσ3]
  have hz3 : val F r q.WS σ3 0 = 0 := by
    rw [hv3, hfr2 0 (by omega) (Or.inl (by omega)), hfr1 0 (by omega) (Or.inl (by omega)), hv0]
    exact hz
  -- phase 4: reduction
  obtain ⟨τ4, hr4, hS4, hred4, hfr4, hreg4, harr4, hinp4, hout4⟩ :=
    reduce_run M q hq hS3 hN3 hn3 hc3 (le_refl L) (by omega) hz3 hmcB
  have hlenM : (macaulayRows d E vs).length = R * mc := macaulayRows_length d E vs
  have hrest : restRows (val F r q.WS σ3) L (R * mc) 0 = (macaulayRows d E vs).map read := by
    rw [← hlenM]
    apply restRows_of_rows
    intro u hu i
    have hlt : rowStart L u + L ≤ rowStart L (R * mc) := rowStart_lt (hlenM ▸ hu)
    have hge : rowStart L 0 ≤ rowStart L u := rowStart_mono (Nat.zero_le _)
    rw [hv3, hfr2 _ (by omega) (Or.inr (by have := i.isLt; omega))]
    exact hrows1 u hu i
  have hquery : rowVec (val F r q.WS σ3) 5 L = read (constantRow (K := K) n (d + E)) := by
    funext i
    simp only [rowVec, constantRow, read_ofFn]
    rw [hv3, show 5 + i.val = 5 + 0 + i.val by omega, hv2 i.val (by rw [hclen]; exact i.isLt)]
    simp only [constTbl, List.getElem_map]
    split_ifs <;> simp
  have hres : rowVec (val F r q.WS τ4) 5 L =
      reduce (List.finRange L) (observe id) ((macaulayRows d E vs).map read)
        (read (constantRow (K := K) n (d + E))) := by
    rw [hred4, hrest, hquery, castLE_refl_id]
    try rfl
  -- phase 5: the zero test
  have hNmov : q.N ∉ q.moving := by
    simp only [RNames.moving, List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact hq.ne_of (by intro h; simp [RNames.list, h])
  have hN4 : τ4.vars q.N = L := by
    rw [hreg4 q.N rNS hNmov, hN3]
  have hz4 : val F r q.WS τ4 0 = 0 := by rw [hfr4 0 (by omega) (Or.inl rfl)]; exact hz3
  obtain ⟨τ5, hr5, hS5, hv5, hreg5, hzt5, hzle5, harr5, hinp5, hout5⟩ :=
    zero_run M q hq gn.z gn.k hzS hkS nzk nzW nkW nzN nkN hS4 hN4 (by omega) hz4
  refine ⟨τ5, ?_, hS5, ?_, hzle5, ?_, ?_, ?_, ?_, ?_⟩
  · -- cost
    have h3a : Run B (.assign q.N (.lit L)) τ2 (τ2.setVar q.N L) 2 :=
      Run.assign (evalB_lit (by omega))
    have h3b : Run B (.assign q.n (.lit L)) (τ2.setVar q.N L) ((τ2.setVar q.N L).setVar q.n L) 2 :=
      Run.assign (evalB_lit (by omega))
    have h3c : Run B (.assign q.c (.bin .mul (.var gn.R) (.lit mc)))
        ((τ2.setVar q.N L).setVar q.n L) σ3 4 := Run.assign eRm
    have h0 : Run B (.assign gn.oB (.lit (5 + L))) σ σ0 2 := Run.assign (evalB_lit (by omega))
    refine (h0.seq (hr1.seq (hr2.seq (h3a.seq (h3b.seq (h3c.seq (hr4.seq hr5))))))).mono ?_
    rw [hclen]
    change _ ≤ geoCost M q gn n d F.e R
    unfold geoCost
    simp only [← hE, ← hL, ← hmc, ← hRdef] at *
    omega
  · -- the answer
    show τ5.vars gn.z = 1 ↔
      (!(spanCheck (macaulayRows d E vs) (constantRow (K := K) n (d + E))).1) = true
    simp only [spanCheck, reduceArray_read, Bool.not_eq_true', decide_eq_false_iff_not]
    rw [hzt5]
    change (∃ m < L, val F r q.WS τ4 (5 + m) ≠ 0) ↔ ¬ (reduce (List.finRange L) (observe id)
      ((macaulayRows d E vs).map read) (read (constantRow (K := K) n (d + E)))) = 0
    rw [← hres]
    constructor
    · rintro ⟨m, hm, hne⟩ h0
      apply hne
      have := congrFun h0 ⟨m, hm⟩
      exact this
    · intro hne
      by_contra hall
      push_neg at hall
      apply hne
      funext i
      have := hall i.val i.isLt
      exact this
  · -- slots kept
    intro s hs hs'
    rw [hv5, hfr4 s hs (by
      rcases hs' with h | h
      · exact Or.inl h
      · exact Or.inr h), hv3, hfr2 s hs (by
      rcases hs' with h | h
      · left; omega
      · right; omega), hfr1 s hs (by
      rcases hs' with h | h
      · left; omega
      · right; exact h), hv0]
  · intro y hy hym
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h10', h11, h12⟩ := hmov y hym
    rw [hreg5 y hy h11 h12, hreg4 y hy (by
      simp only [RNames.moving, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨h4, h5, h6, h7, h8, h9⟩)]
    simp only [hσ3, vars_setVar, if_neg h1, if_neg h2, if_neg h3]
    rw [hreg2 y h10, hreg1 y hy h10, hσ0, vars_setVar, if_neg h10']
  · intro a h1 h2
    rw [harr5 a h1 h2, harr4 a h1 h2, hσ3]
    simp only [arrs_setVar]
    rw [harr2 a h1, harr1 a h1 h2, hσ0, arrs_setVar]
  · rw [hinp5, hinp4, hσ3]; simp only [inp_setVar]; rw [hinp2, hinp1, hσ0, inp_setVar]
  · rw [hout5, hout4, hσ3]; simp only [out_setVar]; rw [hout2, hout1, hσ0, out_setVar]

end Mathproof.Problem18ClaudeIMPGeometric20261001
end

-- Module 836/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeIMPLoaded20261001
section
/-!
# Loaded input and the workspace precondition

`Loaded F r q cn d rows σ`: the registers `q.N`, `cn.R` hold the row length `boxSize n d` and the
row count, and every input slot `inStart N t + k` decodes to coefficient `k` of row `t`.
`Pre F r q cn B S σ`: the slot workspace invariant of size `S`, slot `0` holds zero, the register
records are valid, `R < B`, and the input region fits.  `compress_of_loaded` restates
`compress_run` under these two predicates.
-/

set_option autoImplicit false

namespace Mathproof.Problem18ClaudeIMPLoaded20261001

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18IMPFieldPresentation20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeFieldMacros20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ClaudeIMPAxpy20261001
open Mathproof.Problem18ClaudeIMPLoad20261001
open Mathproof.Problem18ClaudeIMPCompress20261001
open Mathproof.Problem18ComponentParameters20261001
open Mathproof.Problem18MacaulayAlgorithm20260930
open Mathproof.Problem18PolynomialCompression20261001

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- The input rows are loaded at `inStart`. -/
def Loaded (F : FieldPresentation K) (r : FieldNames) (q : RNames) (cn : CNames) {n : ℕ}
    (d : ℕ) (rows : List (DenseInput n d K)) (σ : Env) : Prop :=
  σ.vars q.N = boxSize n d ∧ σ.vars cn.R = rows.length ∧
    ∀ t (ht : t < rows.length) (k : Fin (boxSize n d)),
      val F r q.WS σ (inStart (boxSize n d) t + k.val) =
        Problem18ArrayElimination20260929.read (rows[t]'ht) k

/-- The workspace precondition. -/
def Pre (F : FieldPresentation K) (r : FieldNames) (q : RNames) (cn : CNames) (B S : ℕ)
    (σ : Env) : Prop :=
  Slots F r q.WS S B σ ∧ val F r q.WS σ 0 = 0 ∧ q.Valid r ∧ cn.Valid r q ∧
    σ.vars cn.R < B ∧ inStart (σ.vars q.N) (σ.vars cn.R) ≤ S

/-- **Compression from loaded input.** -/
theorem compress_of_loaded {F : FieldPresentation K} {r : FieldNames} (M : FieldMacros F r)
    (q : RNames) (cn : CNames) {n : ℕ} (d : ℕ) (rows : List (DenseInput n d K)) {B S : ℕ}
    {σ : Env} (hL : Loaded F r q cn d rows σ) (hP : Pre F r q cn B S σ) :
    ∃ τ, Run B (compressCom M q cn) σ τ (compressCost M q cn (boxSize n d) rows.length) ∧
      Slots F r q.WS S B τ ∧ τ.vars cn.cc = (compress rows).1.length ∧
      (compress rows).1 = chosenOf (val F r q.WS τ) (boxSize n d) (τ.vars cn.cc) ∧
      (∀ s < S, (s = 0 ∨ inStart (boxSize n d) 0 ≤ s) → val F r q.WS τ s = val F r q.WS σ s) ∧
      (∀ x, x ∉ regNames r → x ∉ movingC q cn → τ.vars x = σ.vars x) ∧
      (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧
      τ.out = σ.out := by
  obtain ⟨hN, hR, hin⟩ := hL
  obtain ⟨hS, hz, hq, hc, hRB, hfit⟩ := hP
  rw [hN, hR] at hfit
  rw [hR] at hRB
  exact compress_run M q hq cn hc hS rows hN hR hfit hz hRB hin

end Mathproof.Problem18ClaudeIMPLoaded20261001
end

-- Module 837/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeIMPFeas20261001
section
/-!
# The unit-ideal test on loaded input

`feasCom` copies the loaded input rows (stride `N = boxSize n d` from `inStart N 0`) to the slot
`H = rowStart L (R·mc)` above the Macaulay work area, runs `geoCom` on the copy, copies the rows
back (the geometric routine only keeps slot `0` and the slots from `H` on), restores `q.N := N`,
and moves the zero-test bit to `flag`.

`feas_run`: the run within `feasCost`, `flag` is the feasibility bit, `Loaded`, `Slots` and
`val 0 = 0` are kept, and only the listed registers move.
Lead module (Claude), 2026-10-01.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Mathproof.Problem18ClaudeIMPFeas20261001

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18IMPFieldPresentation20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeFieldMacros20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ClaudeIMPAxpy20261001
open Mathproof.Problem18ClaudeIMPPivot20261001
open Mathproof.Problem18ClaudeIMPCopy20261001
open Mathproof.Problem18ClaudeIMPReduce20261001
open Mathproof.Problem18ClaudeIMPZero20261001
open Mathproof.Problem18ClaudeIMPConsts20261001
open Mathproof.Problem18ClaudeIMPLoad20261001
open Mathproof.Problem18ClaudeIMPCompress20261001
open Mathproof.Problem18ClaudeIMPLoaded20261001
open Mathproof.Problem18ClaudeIMPMacaulay20261001
open Mathproof.Problem18ClaudeIMPGeometric20261001
open Mathproof.Problem18ComponentParameters20261001
open Mathproof.Problem18MacaulayAlgorithm20260930
open Mathproof.Problem18GeometricEmptinessAlgorithm20260930
open Mathproof.Problem18DenseMonomialEnumeration20260930

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {F : FieldPresentation K}
  {r : FieldNames}

theorem boxSize_eq_lenD (n d : ℕ) : boxSize n d = lenD n d := rfl

def feasCost (M : FieldMacros F r) (q : RNames) (gn : GNames) (n d e R : ℕ) : ℕ :=
  8 + (4 + (copyCost M (.var gn.inB) (.lit (inStart (boxSize n d) 0)) (R * boxSize n d) +
    (2 + (geoCost M q gn n d e R + (4 +
      (copyCost M (.lit (inStart (boxSize n d) 0)) (.var gn.inB) (R * boxSize n d) + (2 + 2)))))))

theorem copyCost_mono (M : FieldMacros F r) (D S : Expr) {a b : ℕ} (h : a ≤ b) :
    copyCost M D S a ≤ copyCost M D S b := by
  unfold copyCost
  have := Nat.mul_le_mul_left (4 + copyStep M D S) h
  omega

theorem geoCost_mono (M : FieldMacros F r) (q : RNames) (gn : GNames) (n d e : ℕ) {a b : ℕ}
    (h : a ≤ b) : geoCost M q gn n d e a ≤ geoCost M q gn n d e b := by
  unfold geoCost macCost
  have h1 := Nat.mul_le_mul_left (4 + macStep M gn.mn n d (geoE n d)) h
  have h2 := reduceCost_mono M q (lenL n d (geoE n d)) (lenL n d (geoE n d))
    (Nat.mul_le_mul_right (lenM n (geoE n d)) h)
  omega

theorem feasCost_mono (M : FieldMacros F r) (q : RNames) (gn : GNames) (n d e : ℕ) {a b : ℕ}
    (h : a ≤ b) : feasCost M q gn n d e a ≤ feasCost M q gn n d e b := by
  unfold feasCost
  have hN := Nat.mul_le_mul_right (boxSize n d) h
  have h1 := copyCost_mono M (.var gn.inB) (.lit (inStart (boxSize n d) 0)) hN
  have h2 := copyCost_mono M (.lit (inStart (boxSize n d) 0)) (.var gn.inB) hN
  have h3 := geoCost_mono M q gn n d e h
  omega

end Mathproof.Problem18ClaudeIMPFeas20261001
end

-- Module 838/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeCodeCongruence20261001
section
/-! # Presentation-independent program syntax of the solver helpers

Every helper program is parametrised by a macro package `M : FieldMacros F r`, but its *code*
depends on `M` only through the eight macro programs.  `CodeEq M₁ M₂` says those eight programs
coincide; the congruence theorems below then show that each helper produces literally the same
`Com` for `M₁` and `M₂`.  Since the concrete package `fieldMacros F` has field-independent code
(`fieldMacros_codeEq`), the compiled program of every helper is the same `Com` for every
presentation `F` — the "static dummy presentation" statement, for all `F` at once.  Recursive
helpers (static lists, expression trees) are handled by structural induction.
Lead module (Claude), 2026-10-02. -/

set_option autoImplicit false

namespace Mathproof.Problem18ClaudeCodeCongruence20261001
open Lax13Proofs.Imp
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeFieldMacros20261001
open Mathproof.Problem18ClaudeFieldMacrosInstancePow20261001
open Mathproof.Problem18ClaudeIMPAxpy20261001
open Mathproof.Problem18ClaudeIMPCopy20261001
open Mathproof.Problem18ClaudeIMPGather20261001
open Mathproof.Problem18ClaudeIMPMulX20261001
open Mathproof.Problem18ClaudeIMPResidue20261001
open Mathproof.Problem18ClaudeIMPFrobenius20261001
open Mathproof.Problem18ClaudeIMPFrobRow20261001
open Mathproof.Problem18ClaudePolyExprCom20261001
open Mathproof.Problem18ClaudeIMPClauseLoad20261001
open Mathproof.Problem18ClaudeIMPMacaulay20261001
open Mathproof.Problem18ClaudeIMPRowGather20261001
open Mathproof.Problem18ClaudeIMPPivot20261001
open Mathproof.Problem18ClaudeIMPElim20261001
open Mathproof.Problem18ClaudeIMPReduce20261001
open Mathproof.Problem18ClaudeIMPZero20261001
open Mathproof.Problem18ClaudeIMPGeometric20261001
open Mathproof.Problem18ClaudeIMPFeas20261001
open Mathproof.Problem18ClaudeIMPCompress20261001
open Mathproof.Problem18BoundedEncoding20260930 (PolyExpr)
open Mathproof.Meta.Problem18BoundedControlledDicksonEnumeration20260930 (FinExponent)

variable {K₁ K₂ : Type} [Field K₁] [Fintype K₁] [Field K₂] [Fintype K₂]
  {F₁ : FieldPresentation K₁} {F₂ : FieldPresentation K₂} {r : FieldNames}

/-- Two macro packages with the same eight programs. -/
structure CodeEq (M₁ : FieldMacros F₁ r) (M₂ : FieldMacros F₂ r) : Prop where
  copy : M₁.copy = M₂.copy
  add : M₁.add = M₂.add
  neg : M₁.neg = M₂.neg
  sub : M₁.sub = M₂.sub
  mul : M₁.mul = M₂.mul
  inv : M₁.inv = M₂.inv
  pow : M₁.pow = M₂.pow
  eq : M₁.eq = M₂.eq

/-- The concrete packages of any two presentations have the same code. -/
theorem fieldMacros_codeEq (F₁ : FieldPresentation K₁) (F₂ : FieldPresentation K₂) :
    CodeEq (fieldMacros F₁) (fieldMacros F₂) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

variable {M₁ : FieldMacros F₁ r} {M₂ : FieldMacros F₂ r} (hc : CodeEq M₁ M₂)
include hc

/-! ## Slot-level building blocks -/

theorem gatherCom_congr (q : RNames) (src dst : Expr) :
    ∀ (tbl : List (Option ℕ)) (i : ℕ), gatherCom M₁ q src dst tbl i = gatherCom M₂ q src dst tbl i := by
  intro tbl
  induction tbl with
  | nil => intro i; rfl
  | cons o os ih => intro i; simp only [gatherCom, hc.copy, ih]

theorem copyBody_congr (q : RNames) (D S : Expr) : copyBody M₁ q D S = copyBody M₂ q D S := by
  simp only [copyBody, hc.copy]

theorem copyLoop_congr (q : RNames) (D S : Expr) : copyLoop M₁ q D S = copyLoop M₂ q D S := by
  simp only [copyLoop, copyBody_congr hc]

theorem axpyBody_congr (q : RNames) (D S : Expr) : axpyBody M₁ q D S = axpyBody M₂ q D S := by
  simp only [axpyBody, hc.mul, hc.sub, hc.copy]

theorem axpyLoop_congr (q : RNames) (D S : Expr) : axpyLoop M₁ q D S = axpyLoop M₂ q D S := by
  simp only [axpyLoop, axpyBody_congr hc]

theorem mulXBody_congr (q : RNames) (j : String) (C W O : Expr) (D T : ℕ) :
    mulXBody M₁ q j C W O D T = mulXBody M₂ q j C W O D T := by
  simp only [mulXBody, hc.mul, hc.sub]

theorem mulXCom_congr (q : RNames) (j : String) (C W O : Expr) (D T : ℕ) :
    mulXCom M₁ q j C W O D T = mulXCom M₂ q j C W O D T := by
  simp only [mulXCom, hc.mul, hc.sub, mulXBody_congr hc]

theorem mulModBody_congr (q : RNames) (mj xj : String) (C Qe A X1 X2 : Expr) (D : ℕ) :
    mulModBody M₁ q mj xj C Qe A X1 X2 D = mulModBody M₂ q mj xj C Qe A X1 X2 D := by
  simp only [mulModBody, hc.neg, axpyLoop_congr hc, mulXCom_congr hc, copyLoop_congr hc]

theorem mulModCom_congr (q : RNames) (mj xj : String) (C P Qe A X1 X2 : Expr) (D : ℕ) :
    mulModCom M₁ q mj xj C P Qe A X1 X2 D = mulModCom M₂ q mj xj C P Qe A X1 X2 D := by
  simp only [mulModCom, gatherCom_congr hc, copyLoop_congr hc, mulModBody_congr hc]

/-! ## The Frobenius residue and row -/

theorem oneCom_congr (q : RNames) (ci : String) (A : Expr) (D : ℕ) :
    oneCom M₁ q ci A D = oneCom M₂ q ci A D := by
  simp only [oneCom, gatherCom_congr hc]

theorem sqmulCom_congr (q : RNames) (fn : FNames) (C Xv A S X1 X2 : Expr) (D : ℕ) :
    sqmulCom M₁ q fn C Xv A S X1 X2 D = sqmulCom M₂ q fn C Xv A S X1 X2 D := by
  simp only [sqmulCom, mulModCom_congr hc, copyLoop_congr hc]

theorem stepBody_congr (q : RNames) (fn : FNames) (qr : String) (C Xv A S X1 X2 : Expr) (D : ℕ) :
    Problem18ClaudeIMPFrobenius20261001.stepBody M₁ q fn qr C Xv A S X1 X2 D =
      Problem18ClaudeIMPFrobenius20261001.stepBody M₂ q fn qr C Xv A S X1 X2 D := by
  simp only [Problem18ClaudeIMPFrobenius20261001.stepBody, sqmulCom_congr hc]

theorem loopCom_congr (q : RNames) (fn : FNames) (qr : String) (C Xv A S X1 X2 : Expr) (D : ℕ) :
    loopCom M₁ q fn qr C Xv A S X1 X2 D = loopCom M₂ q fn qr C Xv A S X1 X2 D := by
  simp only [loopCom, stepBody_congr hc]

theorem frobCom_congr (q : RNames) (fn : FNames) (qr : String) (C Xv A S X1 X2 : Expr) (D : ℕ) :
    frobCom M₁ q fn qr C Xv A S X1 X2 D = frobCom M₂ q fn qr C Xv A S X1 X2 D := by
  simp only [frobCom, oneCom_congr hc, mulXCom_congr hc, loopCom_congr hc]

theorem subOneAt_congr (q : RNames) (ci : String) (O T1 T2 : Expr) (p : ℕ) :
    subOneAt M₁ q ci O T1 T2 p = subOneAt M₂ q ci O T1 T2 p := by
  simp only [subOneAt, hc.sub, hc.copy]

theorem frobRowCom_congr (q : RNames) (ci : String) (Rr O T1 T2 : Expr) {n : ℕ} (Bdeg D : ℕ)
    (i : Fin n) : frobRowCom M₁ q ci Rr O T1 T2 Bdeg D i = frobRowCom M₂ q ci Rr O T1 T2 Bdeg D i := by
  simp only [frobRowCom, gatherCom_congr hc, subOneAt_congr hc]

theorem negBody_congr (q : RNames) (ci : String) (Src C : Expr) :
    negBody M₁ q ci Src C = negBody M₂ q ci Src C := by
  simp only [negBody, hc.neg]

theorem negLoadCom_congr (q : RNames) (ci : String) (Src C : Expr) (D : ℕ) :
    negLoadCom M₁ q ci Src C D = negLoadCom M₂ q ci Src C D := by
  simp only [negLoadCom, negBody_congr hc]

/-- **The Frobenius-row helper has presentation-independent code.** -/
theorem frobRowFullCom_congr (q : RNames) (fn : FNames) (qr : String)
    (Src C Xv A S X1 X2 O T1 T2 : Expr) {n : ℕ} (Bdeg D : ℕ) (i : Fin n) :
    frobRowFullCom M₁ q fn qr Src C Xv A S X1 X2 O T1 T2 Bdeg D i =
      frobRowFullCom M₂ q fn qr Src C Xv A S X1 X2 O T1 T2 Bdeg D i := by
  simp only [frobRowFullCom, negLoadCom_congr hc, frobCom_congr hc, frobRowCom_congr hc]

/-! ## Clause templates -/

theorem opCode_congr {c : ℕ} (q : RNames) (ci : String) (X T : Expr) :
    ∀ (e : PolyExpr (Fin c) ℤ) (k : ℕ), opCode M₁ q ci X T e k = opCode M₂ q ci X T e k := by
  intro e
  induction e with
  | var _ => intro k; rfl
  | const _ => intro k; rfl
  | add a b iha ihb => intro k; simp only [opCode, iha, ihb, hc.add]
  | mul a b iha ihb => intro k; simp only [opCode, iha, ihb, hc.mul]

theorem polyExprCom_congr {c : ℕ} (q : RNames) (ci : String) (X O T : Expr)
    (e : PolyExpr (Fin c) ℤ) : polyExprCom M₁ q ci X O T e = polyExprCom M₂ q ci X O T e := by
  simp only [polyExprCom, opCode_congr hc, hc.copy]

theorem polyVecCom_congr {c : ℕ} (q : RNames) (ci : String) (X T : Expr) :
    ∀ (O : Expr) (v : List (PolyExpr (Fin c) ℤ)),
      polyVecCom M₁ q ci X T O v = polyVecCom M₂ q ci X T O v := by
  intro O v
  induction v generalizing O with
  | nil => rfl
  | cons e v ih => simp only [polyVecCom, polyExprCom_congr hc, ih]

/-- **The clause-loading helper has presentation-independent code.** -/
theorem clauseLoadCom_congr {c0 n : ℕ} (q : RNames) (ci : String) (X T O : Expr) (L d : ℕ) :
    ∀ (ps : List (PolyExpr (Fin c0 ⊕ Fin n) ℤ)) (u : ℕ),
      clauseLoadCom M₁ q ci X T O L d ps u = clauseLoadCom M₂ q ci X T O L d ps u := by
  intro ps
  induction ps with
  | nil => intro u; rfl
  | cons p ps ih => intro u; simp only [clauseLoadCom, polyVecCom_congr hc, ih]

/-! ## Row gathers and Macaulay rows -/

theorem rgBody_congr (q : RNames) (mn : MNames) (Ls : ℕ) (tbl : List (Option ℕ)) :
    rgBody M₁ q mn Ls tbl = rgBody M₂ q mn Ls tbl := by
  simp only [rgBody, gatherCom_congr hc]

/-- **The row-gather helper has presentation-independent code.** -/
theorem rgLoop_congr (q : RNames) (mn : MNames) (Ls : ℕ) (tbl : List (Option ℕ)) :
    rgLoop M₁ q mn Ls tbl = rgLoop M₂ q mn Ls tbl := by
  simp only [rgLoop, rgBody_congr hc]

theorem macGathers_congr (q : RNames) (mn : MNames) (n d E : ℕ) :
    ∀ (as : List (FinExponent n)) (j : ℕ),
      macGathers M₁ q mn n d E as j = macGathers M₂ q mn n d E as j := by
  intro as
  induction as with
  | nil => intro j; rfl
  | cons a as ih => intro j; simp only [macGathers, gatherCom_congr hc, ih]

theorem macBody_congr (q : RNames) (mn : MNames) (n d E : ℕ) :
    macBody M₁ q mn n d E = macBody M₂ q mn n d E := by
  simp only [macBody, macGathers_congr hc]

theorem macLoop_congr (q : RNames) (mn : MNames) (n d E : ℕ) :
    macLoop M₁ q mn n d E = macLoop M₂ q mn n d E := by
  simp only [macLoop, macBody_congr hc]

/-! ## Elimination, unit-ideal test, feasibility routine -/

theorem pivotBody_congr (q : RNames) : pivotBody M₁ q = pivotBody M₂ q := by
  simp only [pivotBody, hc.eq]

theorem pivotLoop_congr (q : RNames) : pivotLoop M₁ q = pivotLoop M₂ q := by
  simp only [pivotLoop, pivotBody_congr hc]

theorem rowElimBody_congr (q : RNames) : rowElimBody M₁ q = rowElimBody M₂ q := by
  simp only [rowElimBody, hc.copy, hc.mul, hc.sub, hc.inv, hc.add, hc.neg, hc.eq, hc.pow,
    axpyLoop_congr hc, copyLoop_congr hc]

theorem elimPhase_congr (q : RNames) : elimPhase M₁ q = elimPhase M₂ q := by
  simp only [elimPhase, rowElimBody_congr hc, hc.copy, hc.mul, hc.sub, hc.inv, hc.add, hc.neg,
    hc.eq, hc.pow, axpyLoop_congr hc, copyLoop_congr hc]

theorem reduceStep_congr (q : RNames) :
    Problem18ClaudeIMPReduce20261001.stepBody M₁ q = Problem18ClaudeIMPReduce20261001.stepBody M₂ q := by
  simp only [Problem18ClaudeIMPReduce20261001.stepBody, pivotLoop_congr hc, elimPhase_congr hc]

theorem reduceLoop_congr (q : RNames) : reduceLoop M₁ q = reduceLoop M₂ q := by
  simp only [reduceLoop, reduceStep_congr hc]

theorem zeroBody_congr (q : RNames) (z k : String) : zeroBody M₁ q z k = zeroBody M₂ q z k := by
  simp only [zeroBody, hc.eq]

theorem zeroTest_congr (q : RNames) (z k : String) : zeroTest M₁ q z k = zeroTest M₂ q z k := by
  simp only [zeroTest, zeroBody_congr hc]

/-- **The unit-ideal test has presentation-independent code.** -/
theorem geoCom_congr (q : RNames) (gn : GNames) (n d : ℕ) : geoCom M₁ q gn n d = geoCom M₂ q gn n d := by
  simp only [geoCom, macLoop_congr hc, reduceLoop_congr hc, zeroTest_congr hc]

omit hc

/-! ## The concrete package: one literal program for every presentation -/

section Concrete
variable (F₁ : FieldPresentation K₁) (F₂ : FieldPresentation K₂)

theorem frobRowFullCom_uniform (q : RNames) (fn : FNames) (qr : String)
    (Src C Xv A S X1 X2 O T1 T2 : Expr) {n : ℕ} (Bdeg D : ℕ) (i : Fin n) :
    frobRowFullCom (fieldMacros F₁) q fn qr Src C Xv A S X1 X2 O T1 T2 Bdeg D i =
      frobRowFullCom (fieldMacros F₂) q fn qr Src C Xv A S X1 X2 O T1 T2 Bdeg D i :=
  frobRowFullCom_congr (fieldMacros_codeEq F₁ F₂) q fn qr Src C Xv A S X1 X2 O T1 T2 Bdeg D i

theorem clauseLoadCom_uniform {c0 n : ℕ} (q : RNames) (ci : String) (X T O : Expr) (L d : ℕ)
    (ps : List (PolyExpr (Fin c0 ⊕ Fin n) ℤ)) (u : ℕ) :
    clauseLoadCom (fieldMacros F₁) q ci X T O L d ps u =
      clauseLoadCom (fieldMacros F₂) q ci X T O L d ps u :=
  clauseLoadCom_congr (fieldMacros_codeEq F₁ F₂) q ci X T O L d ps u

theorem rgLoop_uniform (q : RNames) (mn : MNames) (Ls : ℕ) (tbl : List (Option ℕ)) :
    rgLoop (fieldMacros F₁) q mn Ls tbl = rgLoop (fieldMacros F₂) q mn Ls tbl :=
  rgLoop_congr (fieldMacros_codeEq F₁ F₂) q mn Ls tbl

theorem geoCom_uniform (q : RNames) (gn : GNames) (n d : ℕ) :
    geoCom (fieldMacros F₁) q gn n d = geoCom (fieldMacros F₂) q gn n d :=
  geoCom_congr (fieldMacros_codeEq F₁ F₂) q gn n d

end Concrete

end Mathproof.Problem18ClaudeCodeCongruence20261001
end

-- Module 840/1686: Mathproof.Meta.Problem18EliminationKernelWitness20261001
section
attribute [-instance] FunLike.toDecidableEq CommSemiRingCat.FilteredColimits.colimitCommSemiring AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instBialgebra Bialgebra.toAlgebra
namespace Mathproof.Problem18EliminationKernelWitness20261001
open scoped BigOperators
open Matrix Problem18EliminationCoordinates20260929 Problem18ArrayElimination20260929
variable {K : Type*} [Field K] [DecidableEq K] {n m : ℕ}

/-- Column constraints for Ax=0 and x_j=1, with no scalar enumeration. -/
def columns (A : Matrix (Fin n) (Fin m) K) (j i : Fin m) : Fin (n+1)→K :=
  Fin.addCases (fun r=>A r i) (fun _ : Fin 1=>if i=j then 1 else 0)

def target : Fin (n+1)→K := Fin.addCases 0 (fun _ : Fin 1=>1)

def test (A : Matrix (Fin n) (Fin m) K) (j : Fin m) : Bool :=
  (spanCheck ((List.finRange m).map (fun i=>Vector.ofFn (columns A j i)))
    (Vector.ofFn target)).1

def candidate (A : Matrix (Fin n) (Fin m) K) (j : Fin m) : Fin m→K :=
  read (coordinates (columns A j) target)

theorem test_iff (A : Matrix (Fin n) (Fin m) K) (j : Fin m) :
    test A j=true ↔ target∈Submodule.span K (Set.range (columns A j)) := by
  rw [test,spanCheck_iff]
  simp only [read_ofFn,Problem18Elimination20260929.rowSpan,List.map_map,Function.comp_def]
  have he : {v | v∈(List.finRange m).map (columns A j)}=Set.range (columns A j) := by
    ext y
    simp
  rw [he]

theorem constraints_sum (A : Matrix (Fin n) (Fin m) K) (j : Fin m) (x : Fin m→K) :
    ∑i,x i • columns A j i=target ↔ A.mulVec x=0 ∧ x j=1 := by
  constructor
  · intro h
    constructor
    · funext r
      have he:=congrArg (fun v=>v (Fin.castAdd 1 r)) h
      simpa [columns,target,Matrix.mulVec,dotProduct,mul_comm] using he
    · have he:=congrArg (fun v=>v (Fin.natAdd n (0:Fin 1))) h
      simpa [columns,target] using he
  · rintro ⟨hA,hj⟩
    funext r
    refine Fin.addCases ?_ ?_ r
    · intro r
      have he:=congrFun hA r
      simpa [columns,target,Matrix.mulVec,dotProduct,mul_comm] using he
    · intro r
      simp [columns,target,hj]

theorem candidate_correct (A : Matrix (Fin n) (Fin m) K) (j : Fin m)
    (h : test A j=true) : A.mulVec (candidate A j)=0 ∧ candidate A j j=1 :=
  (constraints_sum A j _).mp (coordinates_solution _ _ ((test_iff A j).mp h))

theorem test_complete (A : Matrix (Fin n) (Fin m) K) (j : Fin m) (x : Fin m→K)
    (hA : A.mulVec x=0) (hj : x j=1) : test A j=true := by
  apply (test_iff A j).mpr
  rw [←(constraints_sum A j x).mpr ⟨hA,hj⟩]
  exact Submodule.sum_mem _ (fun i _=>Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩))

def witness (A : Matrix (Fin n) (Fin m) K) : Option (Fin m→K) :=
  ((List.finRange m).find? (test A)).map (candidate A)

theorem witness_some (A : Matrix (Fin n) (Fin m) K) (x : Fin m→K)
    (h : witness A=some x) : x≠0 ∧ A.mulVec x=0 := by
  obtain ⟨j,hj,hx⟩:=Option.map_eq_some_iff.mp h
  have hc:=candidate_correct A j (List.find?_some hj)
  subst x
  refine ⟨?_,hc.1⟩
  intro hz
  have he:=congrFun hz j
  rw [hc.2] at he
  exact one_ne_zero he

theorem witness_exists (A : Matrix (Fin n) (Fin m) K) (x : Fin m→K)
    (hx : x≠0) (hA : A.mulVec x=0) : ∃y,witness A=some y := by
  have hj : ∃j,x j≠0 := by
    by_contra h
    apply hx
    funext j
    simpa using not_exists.mp h j
  obtain ⟨j,hj⟩:=hj
  have hn : A.mulVec ((x j)⁻¹ • x)=0 := by rw [Matrix.mulVec_smul,hA,smul_zero]
  have hv : ((x j)⁻¹ • x) j=1 := by simp [hj]
  have ht:=test_complete A j ((x j)⁻¹ • x) hn hv
  cases hf : (List.finRange m).find? (test A) with
  | none =>
    have hh:=List.find?_eq_none.mp hf j (List.mem_finRange j)
    simp [ht] at hh
  | some k => exact ⟨candidate A k,by simp [witness,hf]⟩

theorem witness_none_iff (A : Matrix (Fin n) (Fin m) K) :
    witness A=none ↔ ∀x,A.mulVec x=0 → x=0 := by
  constructor
  · intro hn x hx
    by_contra hz
    obtain ⟨y,hy⟩:=witness_exists A x hz hx
    rw [hn] at hy
    contradiction
  · intro h
    cases hw : witness A with
    | none => rfl
    | some x => exact False.elim ((witness_some A x hw).1 (h x (witness_some A x hw).2))
end Mathproof.Problem18EliminationKernelWitness20261001
end

-- Module 841/1686: Mathproof.Meta.Problem18OrderedRecovery20260930
section
set_option maxHeartbeats 400000

namespace Problem18OrderedRecovery20260930
open Matrix
open Problem18IntertwinerLine20260930
variable {K i ι : Type*} [Field K] [Fintype i] [DecidableEq i] [Nonempty i]

theorem matrix_intertwiner_isUnit (S T : ι → Matrix i i K) (X : Matrix i i K)
    (hX0 : X ≠ 0) (hgen : Algebra.adjoin K (Set.range S) = ⊤)
    (hX : ∀ j, X * S j = T j * X) : IsUnit X := by
  let e : Matrix i i K ≃ₐ[K] Module.End K (i → K) := Matrix.toLinAlgEquiv'
  have hg : Algebra.adjoin K (Set.range (fun j => e (S j))) = ⊤ := by
    have hr : Set.range (fun j => e (S j)) = e '' Set.range S := by
      ext y
      simp
    rw [hr]
    calc
      Algebra.adjoin K (e '' Set.range S) = (Algebra.adjoin K (Set.range S)).map e.toAlgHom :=
        (e.toAlgHom.map_adjoin (Set.range S)).symm
      _ = (⊤ : Subalgebra K (Matrix i i K)).map e.toAlgHom :=
        congrArg (fun A : Subalgebra K (Matrix i i K) => A.map e.toAlgHom) hgen
      _ = ⊤ := (Algebra.map_top e.toAlgHom).trans
        ((AlgHom.range_eq_top e.toAlgHom).mpr e.surjective)
  have hn : e X ≠ 0 := by
    intro h
    apply hX0
    apply e.injective
    simpa using h
  have hu := intertwiner_isUnit (fun j => e (S j)) (fun j => e (T j))
    (e X) hn hg (fun j => by simpa using congrArg e (hX j))
  have hback : IsUnit (e.symm (e X)) := hu.map e.symm.toMonoidHom
  rwa [e.symm_apply_apply] at hback

theorem intertwiner_line (S T : ι → Matrix i i K) (X Y : Matrix i i K)
    (hX0 : X ≠ 0) (hgen : Algebra.adjoin K (Set.range S) = ⊤)
    (hX : ∀ j, X * S j = T j * X) (hY : ∀ j, Y * S j = T j * Y) :
    ∃ c : K, Y = c • X := by
  have hu := matrix_intertwiner_isUnit S T X hX0 hgen hX
  have hd := X.isUnit_iff_isUnit_det.mp hu
  have hi (j : ι) : X⁻¹ * T j = S j * X⁻¹ := by
    have h := congrArg (fun M : Matrix i i K => X⁻¹ * M * X⁻¹) (hX j)
    simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul X hd, Matrix.one_mul,
      Matrix.mul_nonsing_inv_cancel_right X (X⁻¹ * T j) hd] using h.symm
  obtain ⟨c, hc⟩ := FiniteFieldOrthogonalUnitaryTI.scalar_of_generates
    (Set.range S) (X⁻¹ * Y) hgen (by
      rintro _ ⟨j, rfl⟩
      rw [Matrix.mul_assoc, hY j, ← Matrix.mul_assoc, hi j, Matrix.mul_assoc])
  refine ⟨c, ?_⟩
  have h := congrArg (fun M : Matrix i i K => X * M) hc
  simpa only [Matrix.mul_nonsing_inv_cancel_left X Y hd, Matrix.mul_smul,
    Matrix.mul_one] using h

section Star
variable [StarRing K]

theorem ordered_scalar_gram (S T : ι → Matrix i i K) (mate : ι → ι)
    (hS : ∀ j, (S (mate j))ᴴ = S j) (hT : ∀ j, (T (mate j))ᴴ = T j)
    (hgen : Algebra.adjoin K (Set.range S) = ⊤)
    (X : Matrix i i K) (hX0 : X ≠ 0) (hX : ∀ j, X * S j = T j * X) :
    ∃ d : K, d ≠ 0 ∧ star d = d ∧ Xᴴ * X = d • (1 : Matrix i i K) := by
  obtain ⟨d, hd⟩ := matched_adjoint_scalar_gram S T mate hS hT hgen X hX
  have hu := matrix_intertwiner_isUnit S T X hX0 hgen hX
  have hdet := X.isUnit_iff_isUnit_det.mp hu
  have hd0 : d ≠ 0 := by
    intro hz
    have hg : (Xᴴ * X).det ≠ 0 := by
      rw [Matrix.det_mul, Matrix.det_conjTranspose]
      exact mul_ne_zero (star_ne_zero.mpr hdet.ne_zero) hdet.ne_zero
    simp [hd, hz] at hg
  refine ⟨d, hd0, ?_, hd⟩
  have h := congrArg Matrix.conjTranspose hd
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one] at h
  rw [hd] at h
  obtain ⟨j⟩ := ‹Nonempty i›
  have he := congrArg (fun M : Matrix i i K => M j j) h
  simpa using he.symm

end Star
end Problem18OrderedRecovery20260930
end

-- Module 842/1686: Mathproof.Meta.Problem18ExecutableIntertwiner20261001
section
namespace Mathproof.Problem18ExecutableIntertwiner20261001
open Matrix Problem18EliminationWords20260929
variable {K : Type*} [Field K] [DecidableEq K] {n m : ℕ}

/-- Linear equations XS_j=T_jX in the canonical finite matrix coordinates. -/
def equationMap (S T : Fin m→Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin n) K→ₗ[K](Fin (m*(n*n))→K) where
  toFun X t :=
    let sj:=finProdFinEquiv.symm t
    let ij:=finProdFinEquiv.symm sj.2
    (X*S sj.1-T sj.1*X) ij.1 ij.2
  map_add' X Y := by
    funext t
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.sub_apply,Matrix.add_apply,Pi.add_apply]
    ring
  map_smul' c X := by
    funext t
    simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.sub_apply,Matrix.smul_apply,Pi.smul_apply,
      smul_eq_mul,RingHom.id_apply]
    ring

def equationMatrix (S T : Fin m→Matrix (Fin n) (Fin n) K) :
    Matrix (Fin (m*(n*n))) (Fin (n*n)) K :=
  LinearMap.toMatrix' ((equationMap S T).comp encoding.symm.toLinearMap)

theorem equationMap_zero_iff (S T : Fin m→Matrix (Fin n) (Fin n) K)
    (X : Matrix (Fin n) (Fin n) K) :
    equationMap S T X=0 ↔ ∀j,X*S j=T j*X := by
  constructor
  · intro h j
    apply sub_eq_zero.mp
    ext i k
    have he:=congrFun h (finProdFinEquiv (j,finProdFinEquiv (i,k)))
    simpa only [equationMap,LinearMap.coe_mk,AddHom.coe_mk,Equiv.symm_apply_apply,
      Pi.zero_apply,Matrix.zero_apply] using he
  · intro h
    funext t
    simp only [equationMap,LinearMap.coe_mk,AddHom.coe_mk,h,sub_self,Matrix.zero_apply,
      Pi.zero_apply]

theorem equationMatrix_zero_iff (S T : Fin m→Matrix (Fin n) (Fin n) K)
    (x : Fin (n*n)→K) :
    (equationMatrix S T).mulVec x=0 ↔ ∀j,encoding.symm x*S j=T j*encoding.symm x := by
  rw [equationMatrix,LinearMap.toMatrix'_mulVec]
  exact equationMap_zero_iff S T _

/-- At most n² normalized linear systems, with deterministic Gaussian recovery. -/
def intertwiner (S T : Fin m→Matrix (Fin n) (Fin n) K) :
    Option (Matrix (Fin n) (Fin n) K) :=
  (Problem18EliminationKernelWitness20261001.witness (equationMatrix S T)).map encoding.symm

theorem intertwiner_some (S T : Fin m→Matrix (Fin n) (Fin n) K)
    (X : Matrix (Fin n) (Fin n) K) (h : intertwiner S T=some X) :
    X≠0 ∧ ∀j,X*S j=T j*X := by
  obtain ⟨x,hx,rfl⟩:=Option.map_eq_some_iff.mp h
  have hh:=Problem18EliminationKernelWitness20261001.witness_some _ x hx
  refine ⟨?_,(equationMatrix_zero_iff S T x).mp hh.2⟩
  intro hz
  apply hh.1
  exact encoding.symm.injective (hz.trans (map_zero _).symm)

theorem intertwiner_none_iff (S T : Fin m→Matrix (Fin n) (Fin n) K) :
    intertwiner S T=none ↔ ∀X,(∀j,X*S j=T j*X) → X=0 := by
  rw [intertwiner,Option.map_eq_none_iff,
    Problem18EliminationKernelWitness20261001.witness_none_iff]
  constructor
  · intro h X hx
    have he:=h (encoding X) ((equationMatrix_zero_iff S T _).mpr (by simpa using hx))
    exact encoding.injective (he.trans (map_zero _).symm)
  · intro h x hx
    have he:=h (encoding.symm x) ((equationMatrix_zero_iff S T x).mp hx)
    exact encoding.symm.injective (he.trans (map_zero _).symm)

/-- A returned solution for a generating source is invertible, without a determinant search. -/
theorem intertwiner_isUnit [Nonempty (Fin n)] (S T : Fin m→Matrix (Fin n) (Fin n) K)
    (hgen : Algebra.adjoin K (Set.range S)=⊤) (X : Matrix (Fin n) (Fin n) K)
    (h : intertwiner S T=some X) : IsUnit X :=
  Problem18OrderedRecovery20260930.matrix_intertwiner_isUnit S T X
    (intertwiner_some S T X h).1 hgen (intertwiner_some S T X h).2
end Mathproof.Problem18ExecutableIntertwiner20261001
end

-- Module 843/1686: Mathproof.Meta.Problem18IMPIntertwinerEquationEntries20261002
section
set_option backward.isDefEq.respectTransparency false
namespace Mathproof.Problem18IMPIntertwinerEquationEntries20261002
open Matrix Problem18EliminationWords20260929 Problem18EliminationRecord20260929
open Problem18ExecutableIntertwiner20261001
variable {K : Type*} [Field K] [DecidableEq K] {n m : ℕ}

theorem encoding_single (u v : Fin n) :
    encoding.symm (Pi.single (finProdFinEquiv (u,v)) (1:K))=Matrix.single u v 1 := by
  ext a b
  change (Pi.single (finProdFinEquiv (u,v)) (1:K) : Fin (n*n) → K) (finProdFinEquiv (a,b))=Matrix.single u v 1 a b
  simp [Pi.single_apply,Matrix.single,finProdFinEquiv.injective.eq_iff,eq_comm]

/-- Literal dense equation entries; both index encodings are the exact ones
used by the certified functional and native intertwiner controllers. -/
theorem equationMatrix_entry (S T : Fin m → Matrix (Fin n) (Fin n) K)
    (j : Fin m) (a b u v : Fin n) :
    equationMatrix S T (finProdFinEquiv (j,finProdFinEquiv (a,b))) (finProdFinEquiv (u,v)) =
      (if a=u then S j v b else 0)-(if b=v then T j a u else 0) := by
  rw [equationMatrix,LinearMap.toMatrix'_apply,LinearMap.comp_apply]
  change equationMap S T (encoding.symm (Pi.single (finProdFinEquiv (u,v)) (1:K)))
    (finProdFinEquiv (j,finProdFinEquiv (a,b)))=_
  rw [encoding_single]
  simp only [equationMap,LinearMap.coe_mk,AddHom.coe_mk,Equiv.symm_apply_apply,Matrix.sub_apply]
  by_cases ha : a=u <;> by_cases hb : b=v
  · subst a; subst b; simp
  · subst a; simp [hb]
  · subst b; simp [ha]
  · simp [ha,hb]

end Mathproof.Problem18IMPIntertwinerEquationEntries20261002
end

-- Module 844/1686: Mathproof.Meta.Problem18Claude.Problem18ClaudeIMPIntertwinerEquations20261002
section
/-!
# Loading the intertwiner equation matrix

`eqCom M q w` writes the dense equation matrix of the generator matrices `S j`, `T j`
(`j < m`, `n × n`, stored at `sB + j n² + a n + b` and `tB + j n² + a n + b`) column-major at
`aB + (u n + v) · (m n²) + (j n² + a n + b)`.  One bounded loop over the flat output index `t`
decodes `(u, v, j, a, b)` by division and subtraction, copies `S[j,v,b]` (if `a = u`) or zero into
slot `1`, `T[j,a,u]` (if `b = v`) or zero into slot `2`, and subtracts them into the output slot.
No field element is enumerated.  `eq_run` identifies the output with `equationMatrix` through the
audited `equationMatrix_entry`.
-/

set_option autoImplicit false
set_option maxHeartbeats 8000000

namespace Mathproof.Problem18ClaudeIMPIntertwinerEquations20261002

open Lax13Proofs.Imp Lax13Proofs.Reasoning
open Mathproof.Problem18IMPFieldLayout20261001
open Mathproof.Problem18IMPFieldPresentation20261001
open Mathproof.Problem18AllFormatRoot20260930
open Mathproof.Problem18ClaudeFieldMacros20261001
open Mathproof.Problem18ClaudeIMPSlots20261001
open Mathproof.Problem18ClaudeIMPAxpy20261001
open Problem18ExecutableIntertwiner20261001 (equationMatrix)
open Mathproof.Problem18IMPIntertwinerEquationEntries20261002 (equationMatrix_entry)

/-! ### Index arithmetic -/

def dC (n m t : ℕ) : ℕ := t / (m * (n * n))
def dR (n m t : ℕ) : ℕ := t - dC n m t * (m * (n * n))
def dU (n m t : ℕ) : ℕ := dC n m t / n
def dV (n m t : ℕ) : ℕ := dC n m t - dU n m t * n
def dJ (n m t : ℕ) : ℕ := dR n m t / (n * n)
def dW (n m t : ℕ) : ℕ := dR n m t - dJ n m t * (n * n)
def dA (n m t : ℕ) : ℕ := dW n m t / n
def dB (n m t : ℕ) : ℕ := dW n m t - dA n m t * n

theorem sub_div_mul (t R : ℕ) : t - t / R * R = t % R := by
  have h := Nat.div_add_mod t R; rw [Nat.mul_comm] at h; omega

theorem pair_div {x y R : ℕ} (hy : y < R) : (x * R + y) / R = x := by
  have hR : 0 < R := by omega
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hR, Nat.div_eq_of_lt hy, Nat.zero_add]

theorem pair_sub {x y R : ℕ} (hy : y < R) : (x * R + y) - (x * R + y) / R * R = y := by
  rw [pair_div hy]; omega

theorem lt_mul_of {x y k K : ℕ} (hx : x < K) (hy : y < k) : x * k + y < K * k := by
  have := Nat.mul_le_mul_right k (Nat.succ_le_of_lt hx)
  rw [Nat.succ_mul] at this; omega

/-- **Decoding a flat index.** -/
theorem decode {n m t : ℕ} (ht : t < n * n * (m * (n * n))) :
    dU n m t < n ∧ dV n m t < n ∧ dJ n m t < m ∧ dA n m t < n ∧ dB n m t < n ∧
    t = (dU n m t * n + dV n m t) * (m * (n * n)) +
      (dJ n m t * (n * n) + dA n m t * n + dB n m t) := by
  have hRpos : 0 < m * (n * n) := by
    rcases Nat.eq_zero_or_pos (m * (n * n)) with h | h
    · rw [h, Nat.mul_zero] at ht; omega
    · exact h
  have hnn : 0 < n * n := Nat.pos_of_mul_pos_left hRpos
  have hn : 0 < n := Nat.pos_of_mul_pos_left hnn
  have hC : dC n m t < n * n := by unfold dC; rw [Nat.div_lt_iff_lt_mul hRpos]; exact ht
  have hRr : dR n m t = t % (m * (n * n)) := by unfold dR dC; rw [sub_div_mul]
  have hRlt : dR n m t < m * (n * n) := by rw [hRr]; exact Nat.mod_lt _ hRpos
  have hU : dU n m t < n := by unfold dU; rw [Nat.div_lt_iff_lt_mul hn]; exact hC
  have hV : dV n m t = dC n m t % n := by unfold dV dU; rw [sub_div_mul]
  have hJ : dJ n m t < m := by unfold dJ; rw [Nat.div_lt_iff_lt_mul hnn]; exact hRlt
  have hW : dW n m t = dR n m t % (n * n) := by unfold dW dJ; rw [sub_div_mul]
  have hWlt : dW n m t < n * n := by rw [hW]; exact Nat.mod_lt _ hnn
  have hA : dA n m t < n := by unfold dA; rw [Nat.div_lt_iff_lt_mul hn]; exact hWlt
  have hB : dB n m t = dW n m t % n := by unfold dB dA; rw [sub_div_mul]
  refine ⟨hU, by rw [hV]; exact Nat.mod_lt _ hn, hJ, hA, by rw [hB]; exact Nat.mod_lt _ hn, ?_⟩
  have e1 : t = dC n m t * (m * (n * n)) + dR n m t := by
    have := Nat.div_add_mod t (m * (n * n)); rw [hRr]; unfold dC; rw [Nat.mul_comm]; omega
  have e2 : dC n m t = dU n m t * n + dV n m t := by
    have := Nat.div_add_mod (dC n m t) n; rw [hV]; unfold dU; rw [Nat.mul_comm]; omega
  have e3 : dR n m t = dJ n m t * (n * n) + dW n m t := by
    have := Nat.div_add_mod (dR n m t) (n * n); rw [hW]; unfold dJ; rw [Nat.mul_comm]; omega
  have e4 : dW n m t = dA n m t * n + dB n m t := by
    have := Nat.div_add_mod (dW n m t) n; rw [hB]; unfold dA; rw [Nat.mul_comm]; omega
  obtain ⟨C, hCe⟩ : ∃ C, dC n m t = C := ⟨_, rfl⟩
  obtain ⟨Rr, hRe⟩ : ∃ Rr, dR n m t = Rr := ⟨_, rfl⟩
  obtain ⟨U, hUe⟩ : ∃ U, dU n m t = U := ⟨_, rfl⟩
  obtain ⟨V, hVe⟩ : ∃ V, dV n m t = V := ⟨_, rfl⟩
  obtain ⟨J, hJe⟩ : ∃ J, dJ n m t = J := ⟨_, rfl⟩
  obtain ⟨W, hWe⟩ : ∃ W, dW n m t = W := ⟨_, rfl⟩
  obtain ⟨A, hAe⟩ : ∃ A, dA n m t = A := ⟨_, rfl⟩
  obtain ⟨Bv, hBe⟩ : ∃ Bv, dB n m t = Bv := ⟨_, rfl⟩
  rw [hCe, hRe] at e1
  rw [hCe, hUe, hVe] at e2
  rw [hRe, hJe, hWe] at e3
  rw [hWe, hAe, hBe] at e4
  rw [hUe, hVe, hJe, hAe, hBe]
  rw [e1, e2, e3, e4]; ring

/-- **Encoding then decoding.** -/
theorem encode {n m u v j a b : ℕ} (hu : u < n) (hv : v < n) (hj : j < m) (ha : a < n)
    (hb : b < n) :
    (u * n + v) * (m * (n * n)) + (j * (n * n) + a * n + b) < n * n * (m * (n * n)) ∧
    dU n m ((u * n + v) * (m * (n * n)) + (j * (n * n) + a * n + b)) = u ∧
    dV n m ((u * n + v) * (m * (n * n)) + (j * (n * n) + a * n + b)) = v ∧
    dJ n m ((u * n + v) * (m * (n * n)) + (j * (n * n) + a * n + b)) = j ∧
    dA n m ((u * n + v) * (m * (n * n)) + (j * (n * n) + a * n + b)) = a ∧
    dB n m ((u * n + v) * (m * (n * n)) + (j * (n * n) + a * n + b)) = b := by
  have hab : a * n + b < n * n := lt_mul_of ha hb
  have hy : j * (n * n) + (a * n + b) < m * (n * n) := lt_mul_of hj hab
  have hx : u * n + v < n * n := lt_mul_of hu hv
  have hya : j * (n * n) + a * n + b = j * (n * n) + (a * n + b) := by ring
  rw [hya]
  have hC : dC n m ((u * n + v) * (m * (n * n)) + (j * (n * n) + (a * n + b))) = u * n + v := by
    unfold dC; exact pair_div hy
  have hR : dR n m ((u * n + v) * (m * (n * n)) + (j * (n * n) + (a * n + b))) =
      j * (n * n) + (a * n + b) := by
    unfold dR; rw [hC]; have := pair_sub (x := u * n + v) hy; rw [pair_div hy] at this; exact this
  have hU : dU n m ((u * n + v) * (m * (n * n)) + (j * (n * n) + (a * n + b))) = u := by
    unfold dU; rw [hC]; exact pair_div hv
  have hV : dV n m ((u * n + v) * (m * (n * n)) + (j * (n * n) + (a * n + b))) = v := by
    unfold dV; rw [hU, hC]; omega
  have hJ : dJ n m ((u * n + v) * (m * (n * n)) + (j * (n * n) + (a * n + b))) = j := by
    unfold dJ; rw [hR]; exact pair_div hab
  have hW : dW n m ((u * n + v) * (m * (n * n)) + (j * (n * n) + (a * n + b))) = a * n + b := by
    unfold dW; rw [hJ, hR]; omega
  have hA : dA n m ((u * n + v) * (m * (n * n)) + (j * (n * n) + (a * n + b))) = a := by
    unfold dA; rw [hW]; exact pair_div hb
  have hB : dB n m ((u * n + v) * (m * (n * n)) + (j * (n * n) + (a * n + b))) = b := by
    unfold dB; rw [hA, hW]; omega
  exact ⟨lt_mul_of hx hy, hU, hV, hJ, hA, hB⟩

/-! ### The program -/

/-- Registers: dimensions, base pointers and the flat counter. -/
structure IWNames where
  n : String
  m : String
  sB : String
  tB : String
  aB : String
  t : String

def IWNames.list (w : IWNames) : List String := [w.n, w.m, w.sB, w.tB, w.aB, w.t]

structure IWNames.Valid (r : FieldNames) (q : RNames) (w : IWNames) : Prop where
  nodup : (q.WS :: w.list).Nodup
  avoid : ∀ x ∈ w.list, x ∉ regNames r

theorem IWNames.Valid.ne_of {r : FieldNames} {q : RNames} {w : IWNames} (h : w.Valid r q)
    {x y : String} (hxy : x = y → ¬ (q.WS :: w.list).Nodup) : x ≠ y := fun e => hxy e h.1

def nnE (w : IWNames) : Expr := .bin .mul (.var w.n) (.var w.n)
def RE (w : IWNames) : Expr := .bin .mul (.var w.m) (nnE w)
def NE (w : IWNames) : Expr := .bin .mul (nnE w) (RE w)
def cE (w : IWNames) : Expr := .bin .div (.var w.t) (RE w)
def rrE (w : IWNames) : Expr := .bin .sub (.var w.t) (.bin .mul (cE w) (RE w))
def uE (w : IWNames) : Expr := .bin .div (cE w) (.var w.n)
def vE (w : IWNames) : Expr := .bin .sub (cE w) (.bin .mul (uE w) (.var w.n))
def jE (w : IWNames) : Expr := .bin .div (rrE w) (nnE w)
def wE (w : IWNames) : Expr := .bin .sub (rrE w) (.bin .mul (jE w) (nnE w))
def aE (w : IWNames) : Expr := .bin .div (wE w) (.var w.n)
def bE (w : IWNames) : Expr := .bin .sub (wE w) (.bin .mul (aE w) (.var w.n))
def SA (w : IWNames) : Expr :=
  plus (plus (plus (.var w.sB) (.bin .mul (jE w) (nnE w))) (.bin .mul (vE w) (.var w.n))) (bE w)
def TA (w : IWNames) : Expr :=
  plus (plus (plus (.var w.tB) (.bin .mul (jE w) (nnE w))) (.bin .mul (aE w) (.var w.n))) (uE w)
def OA (w : IWNames) : Expr := plus (.var w.aB) (.var w.t)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {F : FieldPresentation K}
  {r : FieldNames}

/-- Copy slot `X` into slot `k` when the condition holds, zero (slot `0`) otherwise. -/
def condCopy (M : FieldMacros F r) (q : RNames) (c : Cond) (X : Expr) (k : ℕ) : Com :=
  .ite c (mcall r q M.copy X X (.lit k)) (mcall r q M.copy (.lit 0) (.lit 0) (.lit k))

def eqBody (M : FieldMacros F r) (q : RNames) (w : IWNames) : Com :=
  .seq (condCopy M q (.eq (aE w) (uE w)) (SA w) 1)
    (.seq (condCopy M q (.eq (bE w) (vE w)) (TA w) 2)
      (.seq (mcall r q M.sub (.lit 1) (.lit 2) (OA w))
        (.assign w.t (plus (.var w.t) (.lit 1)))))

/-- **The equation loader.** -/
def eqCom (M : FieldMacros F r) (q : RNames) (w : IWNames) : Com :=
  .seq (.assign w.t (.lit 0)) (.while (.lt (.var w.t) (NE w)) (eqBody M q w))

def eqStep (M : FieldMacros F r) : ℕ := 1000 + 3 * M.costPoint

/-- The cost: linear in the number `N = n² · m n²` of output entries. -/
def eqCost (M : FieldMacros F r) (N : ℕ) : ℕ := 2 + (100 + eqStep M) * N + 100

theorem cond_copy_run (M : FieldMacros F r) (q : RNames) (c : Cond) (X : Expr) (k : ℕ)
    {B Sn : ℕ} {τ : Env} (hS : Slots F r q.WS Sn B τ) (hz : val F r q.WS τ 0 = 0) {xv : ℕ}
    (bb : Bool) (hc : c.evalB B τ = some bb) (hX : X.evalB B τ = some xv)
    (hXa : NoVar r.aBase X) (hxS : xv < Sn) (hk : k < Sn) (hk0 : k ≠ 0) (hkx : k ≠ xv) :
    ∃ τ', Run B (condCopy M q c X k) τ τ' (1 + c.size + (18 + 2 * X.size + M.costPoint)) ∧
      val F r q.WS τ' k = (if bb then val F r q.WS τ xv else 0) ∧
      CallResult F r q.WS Sn B τ τ' k := by
  have hSB := hS.slots_word
  cases bb with
  | true =>
    obtain ⟨τ', hr, hv, hcr⟩ := slot_call F r M.copy_spec hS X X (.lit k) hX hX
      (evalB_lit (by omega)) hXa trivial trivial hxS hxS hk hkx hkx
    refine ⟨τ', (Run.ite_true hc hr).mono ?_, by rw [hv]; rfl, hcr⟩
    simp only [Expr.size]; omega
  | false =>
    obtain ⟨τ', hr, hv, hcr⟩ := slot_call F r M.copy_spec hS (.lit 0) (.lit 0) (.lit k)
      (evalB_lit (by omega)) (evalB_lit (by omega)) (evalB_lit (by omega)) trivial trivial trivial
      (by omega) (by omega) hk hk0 hk0
    refine ⟨τ', (Run.ite_false hc hr).mono ?_, by rw [hv]; exact hz, hcr⟩
    have : 1 ≤ X.size := by cases X <;> simp [Expr.size]
    simp only [Expr.size]; omega

/-- Evaluation of the decoding expressions. -/
theorem evals (w : IWNames) {B : ℕ} {σ : Env} {n m t sb tb ab : ℕ}
    (hn : σ.vars w.n = n) (hm : σ.vars w.m = m) (ht : σ.vars w.t = t) (hs : σ.vars w.sB = sb)
    (htb : σ.vars w.tB = tb) (ha : σ.vars w.aB = ab) (htN : t < n * n * (m * (n * n)))
    (hnB : n < B) (hmB : m < B) (hnnB : n * n < B) (hRB : m * (n * n) < B)
    (hsB : sb + m * (n * n) < B) (htbB : tb + m * (n * n) < B)
    (haB : ab + n * n * (m * (n * n)) < B) :
    (aE w).evalB B σ = some (dA n m t) ∧ (uE w).evalB B σ = some (dU n m t) ∧
    (bE w).evalB B σ = some (dB n m t) ∧ (vE w).evalB B σ = some (dV n m t) ∧
    (SA w).evalB B σ = some (sb + dJ n m t * (n * n) + dV n m t * n + dB n m t) ∧
    (TA w).evalB B σ = some (tb + dJ n m t * (n * n) + dA n m t * n + dU n m t) ∧
    (OA w).evalB B σ = some (ab + t) := by
  obtain ⟨hU, hV, hJ, hA, hBb, -⟩ := decode htN
  have tB : t < B := by omega
  have en : (Expr.var w.n).evalB B σ = some n := by rw [← hn]; exact evalB_var (by omega)
  have em : (Expr.var w.m).evalB B σ = some m := by rw [← hm]; exact evalB_var (by omega)
  have et : (Expr.var w.t).evalB B σ = some t := by rw [← ht]; exact evalB_var (by omega)
  have es : (Expr.var w.sB).evalB B σ = some sb := by rw [← hs]; exact evalB_var (by omega)
  have etb : (Expr.var w.tB).evalB B σ = some tb := by rw [← htb]; exact evalB_var (by omega)
  have ea : (Expr.var w.aB).evalB B σ = some ab := by rw [← ha]; exact evalB_var (by omega)
  have hnn : (nnE w).evalB B σ = some (n * n) := evalB_bin en en hnnB
  have hR : (RE w).evalB B σ = some (m * (n * n)) := evalB_bin em hnn hRB
  have hCt : dC n m t ≤ t := Nat.div_le_self _ _
  have hCR : dC n m t * (m * (n * n)) ≤ t := Nat.div_mul_le_self _ _
  have hRt : dR n m t ≤ t := Nat.sub_le _ _
  have hUC : dU n m t * n ≤ dC n m t := Nat.div_mul_le_self _ _
  have hUt : dU n m t ≤ dC n m t := Nat.div_le_self _ _
  have hVt : dV n m t ≤ dC n m t := Nat.sub_le _ _
  have hJR : dJ n m t * (n * n) ≤ dR n m t := Nat.div_mul_le_self _ _
  have hJt : dJ n m t ≤ dR n m t := Nat.div_le_self _ _
  have hWt : dW n m t ≤ dR n m t := Nat.sub_le _ _
  have hAW : dA n m t * n ≤ dW n m t := Nat.div_mul_le_self _ _
  have hAt : dA n m t ≤ dW n m t := Nat.div_le_self _ _
  have hBt : dB n m t ≤ dW n m t := Nat.sub_le _ _
  have hc : (cE w).evalB B σ = some (dC n m t) := evalB_bin et hR (by change dC n m t < B; omega)
  have hcr : (Expr.bin .mul (cE w) (RE w)).evalB B σ = some (dC n m t * (m * (n * n))) :=
    evalB_bin hc hR (by change dC n m t * (m * (n * n)) < B; omega)
  have hrr : (rrE w).evalB B σ = some (dR n m t) :=
    evalB_bin et hcr (by change dR n m t < B; omega)
  have hu : (uE w).evalB B σ = some (dU n m t) := evalB_bin hc en (by change dU n m t < B; omega)
  have hun : (Expr.bin .mul (uE w) (.var w.n)).evalB B σ = some (dU n m t * n) :=
    evalB_bin hu en (by change dU n m t * n < B; omega)
  have hv : (vE w).evalB B σ = some (dV n m t) := evalB_bin hc hun (by change dV n m t < B; omega)
  have hj : (jE w).evalB B σ = some (dJ n m t) := evalB_bin hrr hnn (by change dJ n m t < B; omega)
  have hjn : (Expr.bin .mul (jE w) (nnE w)).evalB B σ = some (dJ n m t * (n * n)) :=
    evalB_bin hj hnn (by change dJ n m t * (n * n) < B; omega)
  have hw : (wE w).evalB B σ = some (dW n m t) := evalB_bin hrr hjn (by change dW n m t < B; omega)
  have ha' : (aE w).evalB B σ = some (dA n m t) := evalB_bin hw en (by change dA n m t < B; omega)
  have han : (Expr.bin .mul (aE w) (.var w.n)).evalB B σ = some (dA n m t * n) :=
    evalB_bin ha' en (by change dA n m t * n < B; omega)
  have hb : (bE w).evalB B σ = some (dB n m t) := evalB_bin hw han (by change dB n m t < B; omega)
  have hvn : (Expr.bin .mul (vE w) (.var w.n)).evalB B σ = some (dV n m t * n) := by
    have := lt_mul_of hV hBb
    exact evalB_bin hv en (by change dV n m t * n < B; omega)
  have hS1 : dJ n m t * (n * n) + (dV n m t * n + dB n m t) < m * (n * n) :=
    lt_mul_of hJ (lt_mul_of hV hBb)
  have hT1 : dJ n m t * (n * n) + (dA n m t * n + dU n m t) < m * (n * n) :=
    lt_mul_of hJ (lt_mul_of hA hU)
  refine ⟨ha', hu, hb, hv, ?_, ?_, ?_⟩
  · unfold SA plus
    have h1 := evalB_bin (op := .add) es hjn (by change sb + dJ n m t * (n * n) < B; omega)
    have h2 := evalB_bin (op := .add) h1 hvn
      (by change sb + dJ n m t * (n * n) + dV n m t * n < B; omega)
    exact evalB_bin h2 hb (by change sb + dJ n m t * (n * n) + dV n m t * n + dB n m t < B; omega)
  · unfold TA plus
    have h1 := evalB_bin (op := .add) etb hjn (by change tb + dJ n m t * (n * n) < B; omega)
    have h2 := evalB_bin (op := .add) h1 han
      (by change tb + dJ n m t * (n * n) + dA n m t * n < B; omega)
    exact evalB_bin h2 hu (by change tb + dJ n m t * (n * n) + dA n m t * n + dU n m t < B; omega)
  · unfold OA plus
    exact evalB_bin ea et (by change ab + t < B; omega)

/-- The entry written at flat index `t`. -/
def entryE (g : ℕ → K) (n m sb tb t : ℕ) : K :=
  (if dA n m t = dU n m t then g (sb + dJ n m t * (n * n) + dV n m t * n + dB n m t) else 0) -
    (if dB n m t = dV n m t then g (tb + dJ n m t * (n * n) + dA n m t * n + dU n m t) else 0)

/-- **The equation matrix, written column-major.** -/
theorem eq_run (M : FieldMacros F r) (q : RNames) (w : IWNames) (hw : w.Valid r q)
    {B Sn n m sb tb ab : ℕ} {σ : Env} (hS : Slots F r q.WS Sn B σ)
    (hz : val F r q.WS σ 0 = 0)
    (hn : σ.vars w.n = n) (hm : σ.vars w.m = m) (hs : σ.vars w.sB = sb)
    (htb : σ.vars w.tB = tb) (ha : σ.vars w.aB = ab)
    (hnB : n < B) (hmB : m < B) (hnn : n * n ≤ Sn)
    (hs3 : 3 ≤ sb) (ht3 : 3 ≤ tb) (ha3 : 3 ≤ ab)
    (hsS : sb + m * (n * n) ≤ Sn) (htS : tb + m * (n * n) ≤ Sn)
    (haS : ab + n * n * (m * (n * n)) ≤ Sn)
    (hSo : ab + n * n * (m * (n * n)) ≤ sb ∨ sb + m * (n * n) ≤ ab)
    (hTo : ab + n * n * (m * (n * n)) ≤ tb ∨ tb + m * (n * n) ≤ ab)
    (S T : Fin m → Matrix (Fin n) (Fin n) K)
    (hSv : ∀ (j : Fin m) (a b : Fin n),
      val F r q.WS σ (sb + j.val * (n * n) + a.val * n + b.val) = S j a b)
    (hTv : ∀ (j : Fin m) (a b : Fin n),
      val F r q.WS σ (tb + j.val * (n * n) + a.val * n + b.val) = T j a b) :
    ∃ τ, Run B (eqCom M q w) σ τ (eqCost M (n * n * (m * (n * n)))) ∧
      Slots F r q.WS Sn B τ ∧
      (∀ (j : Fin m) (a b u v : Fin n),
        val F r q.WS τ (ab + (u.val * n + v.val) * (m * (n * n)) +
          (j.val * (n * n) + a.val * n + b.val)) =
        equationMatrix S T (finProdFinEquiv (j, finProdFinEquiv (a, b)))
          (finProdFinEquiv (u, v))) ∧
      (∀ s < Sn, s ≠ 1 → s ≠ 2 → (s < ab ∨ ab + n * n * (m * (n * n)) ≤ s) →
        val F r q.WS τ s = val F r q.WS σ s) ∧
      (∀ x, x ∉ regNames r → x ≠ w.t → τ.vars x = σ.vars x) ∧
      (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧
      τ.out = σ.out := by
  set N := n * n * (m * (n * n)) with hN
  have hSB := hS.slots_word
  have hwl : ∀ x ∈ w.list, x ∉ regNames r := hw.avoid
  have rt : w.t ∉ regNames r := hwl _ (by simp [IWNames.list])
  have dtW : w.t ≠ q.WS := hw.ne_of (by intro h; simp [IWNames.list, h])
  have dnt : w.n ≠ w.t := hw.ne_of (by intro h; simp [IWNames.list, h])
  have dmt : w.m ≠ w.t := hw.ne_of (by intro h; simp [IWNames.list, h])
  have dst : w.sB ≠ w.t := hw.ne_of (by intro h; simp [IWNames.list, h])
  have dtt : w.tB ≠ w.t := hw.ne_of (by intro h; simp [IWNames.list, h])
  have dat : w.aB ≠ w.t := hw.ne_of (by intro h; simp [IWNames.list, h])
  have rn : w.n ∉ regNames r := hwl _ (by simp [IWNames.list])
  have rm : w.m ∉ regNames r := hwl _ (by simp [IWNames.list])
  have rs : w.sB ∉ regNames r := hwl _ (by simp [IWNames.list])
  have rtb : w.tB ∉ regNames r := hwl _ (by simp [IWNames.list])
  have ra : w.aB ∉ regNames r := hwl _ (by simp [IWNames.list])
  have hnoA : r.aBase ∉ w.list := fun h => hwl _ h (by simp [regNames, scalarNames])
  have hnoB : r.bBase ∉ w.list := fun h => hwl _ h (by simp [regNames, scalarNames])
  have vSA : VarsIn w.list (SA w) := by
    simp [VarsIn, SA, plus, jE, rrE, cE, RE, nnE, vE, uE, bE, wE, aE, IWNames.list]
  have vTA : VarsIn w.list (TA w) := by
    simp [VarsIn, TA, plus, jE, rrE, cE, RE, nnE, uE, wE, aE, IWNames.list]
  have vOA : VarsIn w.list (OA w) := by simp [VarsIn, OA, plus, IWNames.list]
  have hnnB : n * n < B := by omega
  have hRB : m * (n * n) < B := by omega
  let I : Env → Prop := fun τ =>
    Slots F r q.WS Sn B τ ∧ τ.vars w.t ≤ N ∧
    (∀ x, x ∉ regNames r → x ≠ w.t → τ.vars x = σ.vars x) ∧
    (∀ s < τ.vars w.t, val F r q.WS τ (ab + s) = entryE (val F r q.WS σ) n m sb tb s) ∧
    (∀ s < Sn, s ≠ 1 → s ≠ 2 → (s < ab ∨ ab + τ.vars w.t ≤ s) →
      val F r q.WS τ s = val F r q.WS σ s) ∧
    (∀ a, a ≠ r.mem → a ≠ r.scratch → τ.arrs a = σ.arrs a) ∧ τ.inp = σ.inp ∧ τ.out = σ.out
  have hI0 : I (σ.setVar w.t 0) := by
    refine ⟨Slots.setVar F r hS rt dtW 0, by simp, ?_, ?_, ?_, fun _ _ _ => rfl, rfl, rfl⟩
    · intro x _ hx; simp only [vars_setVar, if_neg hx]
    · intro s hs'; simp at hs'
    · intro s _ _ _ _; exact val_setVar F r dtW σ 0 s
  have regs : ∀ τ, I τ → τ.vars w.n = n ∧ τ.vars w.m = m ∧ τ.vars w.sB = sb ∧
      τ.vars w.tB = tb ∧ τ.vars w.aB = ab := fun τ hτ =>
    ⟨by rw [hτ.2.2.1 _ rn dnt, hn], by rw [hτ.2.2.1 _ rm dmt, hm],
      by rw [hτ.2.2.1 _ rs dst, hs], by rw [hτ.2.2.1 _ rtb dtt, htb],
      by rw [hτ.2.2.1 _ ra dat, ha]⟩
  have hNE : ∀ τ, I τ → (NE w).evalB B τ = some N := by
    intro τ hτ
    obtain ⟨h1, h2, -, -, -⟩ := regs τ hτ
    have en : (Expr.var w.n).evalB B τ = some n := by rw [← h1]; exact evalB_var (by omega)
    have em : (Expr.var w.m).evalB B τ = some m := by rw [← h2]; exact evalB_var (by omega)
    exact evalB_bin (evalB_bin en en hnnB) (evalB_bin em (evalB_bin en en hnnB) hRB)
      (by change n * n * (m * (n * n)) < B; omega)
  have hdef : ∀ τ, I τ → ∃ b, (Cond.lt (.var w.t) (NE w)).evalB B τ = some b := by
    intro τ hτ
    exact ⟨_, evalB_condLt (evalB_var (by have := hτ.2.1; omega)) (hNE τ hτ)⟩
  have hstep : ∀ τ, I τ → (Cond.lt (.var w.t) (NE w)).evalB B τ = some true →
      ∃ τ', Run B (eqBody M q w) τ τ' (eqStep M) ∧ I τ' ∧
        N - τ'.vars w.t < N - τ.vars w.t := by
    intro τ hτ hc
    obtain ⟨rn', rm', rs', rtb', ra'⟩ := regs τ hτ
    have hNτ := hNE τ hτ
    obtain ⟨hSτ, hle, hregs, hdone, hfr, harr, hinp, hout⟩ := hτ
    obtain ⟨tv, htv⟩ : ∃ tv, τ.vars w.t = tv := ⟨_, rfl⟩
    rw [htv] at hle hdone hfr
    have htN : tv < N := by
      rw [evalB_condLt (evalB_var (by omega)) hNτ, htv] at hc
      simpa using hc
    obtain ⟨hU, hV, hJ, hA, hBb, -⟩ := decode htN
    have hS1 := lt_mul_of hJ (lt_mul_of hV hBb)
    have hT1 := lt_mul_of hJ (lt_mul_of hA hU)
    set sa := sb + dJ n m tv * (n * n) + dV n m tv * n + dB n m tv with hsa
    set ta := tb + dJ n m tv * (n * n) + dA n m tv * n + dU n m tv with hta
    obtain ⟨eA, eU, eB, eV, eS, eT, eO⟩ := evals w rn' rm' htv rs' rtb' ra' htN hnB hmB hnnB hRB
      (by omega) (by omega) (by omega)
    have hz' : val F r q.WS τ 0 = 0 := by
      rw [hfr 0 (by omega) (by omega) (by omega) (Or.inl (by omega))]; exact hz
    -- slot 1
    obtain ⟨τ1, hr1, hv1, hc1⟩ := cond_copy_run M q (.eq (aE w) (uE w)) (SA w) 1 hSτ hz'
      (dA n m tv == dU n m tv) (evalB_condEq eA eU) eS (noVar_of_varsIn hnoA _ vSA)
      (by omega) (by omega) (by omega) (by omega)
    have hreg1 : ∀ x, x ∉ regNames r → τ1.vars x = τ.vars x := call_regs_all hc1
    obtain ⟨eA1, eU1, eB1, eV1, eS1, eT1, eO1⟩ := evals (σ := τ1) w (by rw [hreg1 _ rn, rn'])
      (by rw [hreg1 _ rm, rm']) (by rw [hreg1 _ rt, htv]) (by rw [hreg1 _ rs, rs'])
      (by rw [hreg1 _ rtb, rtb']) (by rw [hreg1 _ ra, ra']) htN hnB hmB hnnB hRB
      (by omega) (by omega) (by omega)
    have hz1 : val F r q.WS τ1 0 = 0 := by rw [call_val hc1 (s := 0) (by omega) (by omega)]; exact hz'
    -- slot 2
    obtain ⟨τ2, hr2, hv2, hc2⟩ := cond_copy_run M q (.eq (bE w) (vE w)) (TA w) 2 hc1.slots hz1
      (dB n m tv == dV n m tv) (evalB_condEq eB1 eV1) eT1 (noVar_of_varsIn hnoA _ vTA)
      (by omega) (by omega) (by omega) (by omega)
    have hreg2 : ∀ x, x ∉ regNames r → τ2.vars x = τ1.vars x := call_regs_all hc2
    have eO2 : (OA w).evalB B τ2 = some (ab + tv) := by
      rw [evalB_congr_varsIn (fun x hx => hreg2 x (hwl x hx)) _ vOA]; exact eO1
    -- the subtraction
    obtain ⟨τ3, hr3, hv3, hc3⟩ := slot_call F r M.sub_spec hc2.slots (.lit 1) (.lit 2) (OA w)
      (evalB_lit (by omega)) (evalB_lit (by omega)) eO2 trivial
      (noVar_of_varsIn hnoA _ vOA) (noVar_of_varsIn hnoB _ vOA) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    have hreg3 : ∀ x, x ∉ regNames r → τ3.vars x = τ2.vars x := call_regs_all hc3
    have ht3 : τ3.vars w.t = tv := by rw [hreg3 _ rt, hreg2 _ rt, hreg1 _ rt, htv]
    have hinc : (plus (.var w.t) (.lit 1)).evalB B τ3 = some (tv + 1) := by
      unfold plus
      rw [← ht3]
      exact evalB_bin (evalB_var (by rw [ht3]; omega)) (evalB_lit (by omega))
        (by change τ3.vars w.t + 1 < B; rw [ht3]; omega)
    -- the new entry
    have hsaσ : val F r q.WS τ sa = val F r q.WS σ sa :=
      hfr sa (by omega) (by omega) (by omega) (by rcases hSo with h | h <;> [right; left] <;> omega)
    have htaσ : val F r q.WS τ ta = val F r q.WS σ ta :=
      hfr ta (by omega) (by omega) (by omega) (by rcases hTo with h | h <;> [right; left] <;> omega)
    have hnew : val F r q.WS τ3 (ab + tv) = entryE (val F r q.WS σ) n m sb tb tv := by
      rw [hv3, call_val hc2 (s := 1) (by omega) (by omega), hv1, hv2,
        call_val hc1 (s := ta) (by omega) (by omega), hsaσ, htaσ]
      unfold entryE
      simp only [beq_iff_eq]
      rfl
    have hv' : ∀ s, val F r q.WS (τ3.setVar w.t (tv + 1)) s = val F r q.WS τ3 s :=
      fun s => val_setVar F r dtW τ3 _ s
    refine ⟨τ3.setVar w.t (tv + 1), ?_, ⟨Slots.setVar F r hc3.slots rt dtW _, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_⟩, ?_⟩
    · refine (hr1.seq (hr2.seq (hr3.seq (Run.assign hinc)))).mono ?_
      unfold eqStep
      simp only [Expr.size, Cond.size, aE, uE, bE, vE, wE, jE, rrE, cE, RE, nnE, SA, TA, OA, plus]
      omega
    · simp only [vars_setVar, if_true]; omega
    · intro x hx hxt
      simp only [vars_setVar, if_neg hxt]
      rw [hreg3 x hx, hreg2 x hx, hreg1 x hx]; exact hregs x hx hxt
    · intro s hs'
      simp only [vars_setVar, if_true] at hs'
      rw [hv']
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs' with hs' | hs'
      · rw [call_val hc3 (s := ab + s) (by omega) (by omega),
          call_val hc2 (s := ab + s) (by omega) (by omega),
          call_val hc1 (s := ab + s) (by omega) (by omega)]
        exact hdone s hs'
      · rw [hs']; exact hnew
    · intro s hs h1 h2 h3
      simp only [vars_setVar, if_true] at h3
      rw [hv', call_val hc3 hs (by omega), call_val hc2 hs h2, call_val hc1 hs h1]
      exact hfr s hs h1 h2 (by omega)
    · intro a h1 h2
      simp only [arrs_setVar]
      rw [hc3.arrays a h1 h2, hc2.arrays a h1 h2, hc1.arrays a h1 h2]; exact harr a h1 h2
    · simp only [inp_setVar]; rw [hc3.inp, hc2.inp, hc1.inp]; exact hinp
    · simp only [out_setVar]; rw [hc3.out, hc2.out, hc1.out]; exact hout
    · simp only [vars_setVar, if_true]; omega
  obtain ⟨τw, hrw, hIw, hcw⟩ := Run.while_count I (fun τ => N - τ.vars w.t) (eqStep M)
    hdef hstep hI0
  have hNw := hNE τw hIw
  obtain ⟨hSw, hle, hregs, hdone, hfr, harr, hinp, hout⟩ := hIw
  have hteq : τw.vars w.t = N := by
    rw [evalB_condLt (evalB_var (by omega)) hNw] at hcw
    simp only [Option.some.injEq, decide_eq_false_iff_not, not_lt] at hcw
    omega
  rw [hteq] at hdone hfr
  refine ⟨τw, ?_, hSw, ?_, fun s hs h1 h2 h3 => hfr s hs h1 h2 h3, hregs, harr, hinp, hout⟩
  · refine ((Run.assign (x := w.t) (evalB_lit (σ := σ) (B := B) (by omega : 0 < B))).seq
      hrw).mono ?_
    have h0 : (σ.setVar w.t 0).vars w.t = 0 := by simp
    rw [h0, Nat.sub_zero]
    have hcs : (Cond.lt (Expr.var w.t) (NE w)).size ≤ 99 := by
      simp only [Cond.size, Expr.size, NE, RE, nnE]; omega
    have := Nat.mul_le_mul_right N
      (show 1 + (Cond.lt (Expr.var w.t) (NE w)).size + eqStep M ≤ 100 + eqStep M by omega)
    unfold eqCost
    simp only [Expr.size]
    omega
  · intro j a b u v
    obtain ⟨hlt, eU, eV, eJ, eA, eB⟩ := encode u.isLt v.isLt j.isLt a.isLt b.isLt
    rw [Nat.add_assoc ab, hdone _ hlt, equationMatrix_entry]
    unfold entryE
    rw [eU, eV, eJ, eA, eB]
    have e1 : sb + j.val * (n * n) + v.val * n + b.val = sb + j.val * (n * n) + v.val * n + b.val :=
      rfl
    rw [hSv j v b, hTv j a u]
    by_cases hau : a = u <;> by_cases hbv : b = v
    · subst hau; subst hbv; simp
    · subst hau; simp [hbv, Fin.val_eq_val]
    · subst hbv; simp [hau, Fin.val_eq_val]
    · simp [hau, hbv, Fin.val_eq_val]

end Mathproof.Problem18ClaudeIMPIntertwinerEquations20261002
end

